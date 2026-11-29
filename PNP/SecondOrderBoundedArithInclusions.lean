/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 / MIT license as described in the file LICENSE.
-/
import PNP.SecondOrderBoundedArithCalculi

/-!
# Cook–Nguyen Syntactic Theory Inclusions (`V⁰ ⊆ VTC⁰`, `VNC¹ ⊆ V¹`) & 4-to-2 CSA `BFV` Engine

This module establishes the syntactic inclusions `V⁰ ⊆ VTC⁰` (`v0_to_vtc0`) and `VNC¹ ⊆ V¹`
(`v1_derives_bfv`, `vnc1_to_v1`) across the Cook–Nguyen (2010, Chapters V–IX) two-sorted
bounded-arithmetic calculi, together with the binary-heap subtree partition (`inHeapForm`),
symbolic bit-vector shape algebra (`SameBVEnv`), and the 4-to-2 carry-save adder `BFVSpec`
(`csaBFVSpec`) and tap/gate evaluators consumed in `PNP.SecondOrderBoundedArithHierarchy` to
complete `VTC⁰ ⊆ VNC¹`, `VTC⁰` counting (`Parity`, `Majority`, `PHP`), complexity-class
witnessing, and reverse-mathematics collapses.
-/

namespace PNP.SecondOrderBoundedArith

open PNP.ParisWilkieAC0FregeIndependence

/-! ## Section 1: Syntactic Theory Inclusions (`V⁰ ⊆ VTC⁰ ⊆ VNC¹ ⊆ V¹`) -/

/-- Syntactic inclusion of `V0CalcProof` (`SecondOrderProof .v0`) into any theory `T`. -/
def v0Calc_to_theory (T : BoundArithTheory) {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    V0CalcProof L Γ Δ → SecondOrderProof T L Γ Δ
  | .ofV0 π => .ofV0 π
  | .ofV0Ext π => .ofV0Ext π
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p π => .weakLen p (v0Calc_to_theory T π)
  | .weakL φ π => .weakL φ (v0Calc_to_theory T π)
  | .weakR δ π => .weakR δ (v0Calc_to_theory T π)
  | .contrL φ π => .contrL φ (v0Calc_to_theory T π)
  | .contrR δ π => .contrR δ (v0Calc_to_theory T π)
  | .exchL φ ψ π => .exchL φ ψ (v0Calc_to_theory T π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (v0Calc_to_theory T π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (v0Calc_to_theory T π)
  | .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (v0Calc_to_theory T π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (v0Calc_to_theory T p1) (v0Calc_to_theory T p2)
  | .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2 =>
      .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ (v0Calc_to_theory T p1) (v0Calc_to_theory T p2)
  | .numOnesAx hT .. => by cases hT
  | .bfvAx hT .. => by cases hT
  | .indSigmaB1 hT .. => by cases hT

/-- Syntactic embedding `V0SigmaB1Proof → SecondOrderProof T` into every Cook–Nguyen theory `T`. -/
def v0SigmaB1_to_theory (T : BoundArithTheory) {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    V0SigmaB1Proof L Γ Δ → SecondOrderProof T L Γ Δ
  | .ofV0 π => .ofV0 π
  | .weakL φ π => .weakL φ (v0SigmaB1_to_theory T π)
  | .weakR δ π => .weakR δ (v0SigmaB1_to_theory T π)
  | .contrL φ π => .contrL φ (v0SigmaB1_to_theory T π)
  | .contrR δ π => .contrR δ (v0SigmaB1_to_theory T π)
  | .exchL φ ψ π => .exchL φ ψ (v0SigmaB1_to_theory T π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (v0SigmaB1_to_theory T π)
  | .comp _ Y i t θ htY hθY hi => .comp Y t θ i hi htY hθY
  | .exStrR Y F φ π => .exStrR Y F.lenTerm φ F rfl (v0SigmaB1_to_theory T π)
  | .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (v0SigmaB1_to_theory T p1) (v0SigmaB1_to_theory T p2)
  | .cutSigmaB1 Y t ψ htY hLY hΓY hΔY p1 p2 =>
      .cutSigmaB1 Y Y t ψ hLY htY hΓY hΔY (Or.inl rfl)
        (v0SigmaB1_to_theory T p1)
        ((sigmaB0RenameStr_self Y ψ).symm ▸ v0SigmaB1_to_theory T p2)

/-- **Syntactic Inclusion `V⁰ ⊆ VTC⁰`:** every `V0SigmaB1Proof` translates directly into `VTC0Proof`. -/
def v0_to_vtc0 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    V0SigmaB1Proof L Γ Δ → VTC0Proof L Γ Δ :=
  v0SigmaB1_to_theory .vtc0

/-! ### 1.1: Syntactic Inclusion `VNC¹ ⊆ V¹` (`BFV` from `MCV` / `Σ^B_1-IND`) -/

/-- Upper bound on all string variables occurring in a `BFVSpec`. -/
def BFVSpec.maxStrVar (spec : BFVSpec) : Nat :=
  max (max (numTermMaxStrVar spec.aTerm) (max (numTermMaxStrVar spec.wTerm) (sigmaB0MaxStrVar spec.leaf)))
    (max (max (sigmaB0MaxStrVar spec.g0) (max (sigmaB0MaxStrVar spec.g1) (sigmaB0MaxStrVar spec.g2)))
      ((List.finRange 7).foldr (fun r acc => max (sigmaB0MaxStrVar (spec.sel r)) acc) 0))

/-- Any string variable strictly above `spec.maxStrVar` does not occur in `spec`. -/
theorem BFVSpec.hasStrVar_of_gt (spec : BFVSpec) {Y : Nat} (hY : spec.maxStrVar < Y) :
    spec.hasStrVar Y = false := by
  dsimp only [BFVSpec.maxStrVar] at hY
  dsimp only [BFVSpec.hasStrVar]
  simp only [Bool.or_eq_false_iff, List.any_eq_false]
  refine ⟨⟨⟨⟨⟨⟨numTerm_hasStrVar_of_gt spec.aTerm (by omega),
    numTerm_hasStrVar_of_gt spec.wTerm (by omega)⟩,
    sigmaB0_hasStrVar_of_gt spec.leaf (by omega)⟩,
    sigmaB0_hasStrVar_of_gt spec.g0 (by omega)⟩,
    sigmaB0_hasStrVar_of_gt spec.g1 (by omega)⟩,
    sigmaB0_hasStrVar_of_gt spec.g2 (by omega)⟩, fun r hr => ?_⟩
  have hfold : ∀ (l : List (Fin 7)) (r : Fin 7), r ∈ l →
      sigmaB0MaxStrVar (spec.sel r) ≤ l.foldr (fun q acc => max (sigmaB0MaxStrVar (spec.sel q)) acc) 0 := by
    intro l; induction l with
    | nil => intro _ h; cases h
    | cons a l ih =>
        intro r hr; dsimp only [List.foldr]
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih r hr') (Nat.le_max_right _ _)
  have hrlt : sigmaB0MaxStrVar (spec.sel r) < Y := Nat.lt_of_le_of_lt (hfold _ r hr) (by omega)
  rw [sigmaB0_hasStrVar_of_gt (spec.sel r) hrlt]; decide
private theorem bfvTapForm_hasStrVar (spec : BFVSpec) (W Z : Nat) (r : Fin 7)
    (hZ : spec.hasStrVar Z = false) (hne : W ≠ Z) : (bfvTapForm spec W r).hasStrVar Z = false := by
  dsimp only [BFVSpec.hasStrVar] at hZ
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hZ
  have hsel : (spec.sel r).hasStrVar Z = false := Bool.eq_false_iff.mpr (hZ.2 r (List.mem_finRange r))
  have hW : spec.wTerm.hasStrVar Z = false := hZ.1.1.1.1.1.2
  dsimp only [bfvTapForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  have hsub := sigmaB0Form_hasStrVar_substNum Z spec.dVar
    (.var (max (max spec.mVar (max spec.jVar spec.dVar))
      (max spec.wTerm.maxVar (spec.sel r).maxVar) + 1)) (spec.sel r) hsel rfl
  rw [hW, hsel, hsub]; simp [hne]
private theorem bfvForm_hasStrVar (spec : BFVSpec) (W Z : Nat)
    (hZ : spec.hasStrVar Z = false) (hne : W ≠ Z) : (bfvForm spec W).hasStrVar Z = false := by
  dsimp only [BFVSpec.hasStrVar] at hZ
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hZ
  have ha := hZ.1.1.1.1.1.1; have hw := hZ.1.1.1.1.1.2; have hl := hZ.1.1.1.1.2
  have hg0 := hZ.1.1.1.2; have hg1 := hZ.1.1.2; have hg2 := hZ.1.2
  have hnode : (bfvNodeForm spec W).hasStrVar Z = false :=
    bfvGateForm_hasStrVar Z _ _ _ _ _ _ _ _ _ _
      ⟨hg0, hg1, hg2,
       bfvTapForm_hasStrVar spec W Z 0 (by simp [BFVSpec.hasStrVar, ha, hw, hl, hg0, hg1, hg2, hZ.2]) hne,
       bfvTapForm_hasStrVar spec W Z 1 (by simp [BFVSpec.hasStrVar, ha, hw, hl, hg0, hg1, hg2, hZ.2]) hne,
       bfvTapForm_hasStrVar spec W Z 2 (by simp [BFVSpec.hasStrVar, ha, hw, hl, hg0, hg1, hg2, hZ.2]) hne,
       bfvTapForm_hasStrVar spec W Z 3 (by simp [BFVSpec.hasStrVar, ha, hw, hl, hg0, hg1, hg2, hZ.2]) hne,
       bfvTapForm_hasStrVar spec W Z 4 (by simp [BFVSpec.hasStrVar, ha, hw, hl, hg0, hg1, hg2, hZ.2]) hne,
       bfvTapForm_hasStrVar spec W Z 5 (by simp [BFVSpec.hasStrVar, ha, hw, hl, hg0, hg1, hg2, hZ.2]) hne,
       bfvTapForm_hasStrVar spec W Z 6 (by simp [BFVSpec.hasStrVar, ha, hw, hl, hg0, hg1, hg2, hZ.2]) hne⟩
  dsimp only [bfvForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [ha, hw, hl, hnode, hne]

private theorem sigmaB0RenameStr_propSchema' (Y Z : Nat) (env : Nat → SigmaB0Form) :
    ∀ p : PropSchema, sigmaB0RenameStr Y Z (p.toSigmaB0 env) =
      p.toSigmaB0 (fun i => sigmaB0RenameStr Y Z (env i))
  | .const _ => rfl
  | .atom _ => rfl
  | .neg a => congrArg SigmaB0Form.neg (sigmaB0RenameStr_propSchema' Y Z env a)
  | .and a b =>
      congrArg₂ SigmaB0Form.and
        (sigmaB0RenameStr_propSchema' Y Z env a) (sigmaB0RenameStr_propSchema' Y Z env b)
  | .or a b =>
      congrArg₂ SigmaB0Form.or
        (sigmaB0RenameStr_propSchema' Y Z env a) (sigmaB0RenameStr_propSchema' Y Z env b)
  | .imp a b =>
      congrArg₂ (fun x y => SigmaB0Form.or (.neg x) y)
        (sigmaB0RenameStr_propSchema' Y Z env a) (sigmaB0RenameStr_propSchema' Y Z env b)
  | .iff a b => by
      dsimp only [PropSchema.toSigmaB0, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema' Y Z env a, sigmaB0RenameStr_propSchema' Y Z env b]
  | .xorS a b => by
      dsimp only [PropSchema.toSigmaB0, SigmaB0Form.xorForm, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema' Y Z env a, sigmaB0RenameStr_propSchema' Y Z env b]
  | .majS a b c => by
      dsimp only [PropSchema.toSigmaB0, majForm, SigmaB0Form.xorForm, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema' Y Z env a, sigmaB0RenameStr_propSchema' Y Z env b,
        sigmaB0RenameStr_propSchema' Y Z env c]

private theorem sigmaB0RenameStr_bfvForm (spec : BFVSpec) (Y Z : Nat)
    (hY : spec.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (bfvForm spec Y) = bfvForm spec Z := by
  dsimp only [BFVSpec.hasStrVar] at hY
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hY
  have ha := hY.1.1.1.1.1.1; have hw := hY.1.1.1.1.1.2; have hl := hY.1.1.1.1.2
  have hg0 := hY.1.1.1.2; have hg1 := hY.1.1.2; have hg2 := hY.1.2
  have htap : ∀ r : Fin 7, sigmaB0RenameStr Y Z (bfvTapForm spec Y r) = bfvTapForm spec Z r := fun r => by
    have hsel : (spec.sel r).hasStrVar Y = false := Bool.eq_false_iff.mpr (hY.2 r (List.mem_finRange r))
    have hsub := sigmaB0Form_hasStrVar_substNum Y spec.dVar
      (.var (max (max spec.mVar (max spec.jVar spec.dVar))
        (max spec.wTerm.maxVar (spec.sel r).maxVar) + 1)) (spec.sel r) hsel rfl
    dsimp only [bfvTapForm, sigmaB0RenameStr, numTermRenameStr]
    rw [numTermRenameStr_unused Y Z spec.wTerm hw,
      sigmaB0RenameStr_unused Y Z (spec.sel r) hsel,
      sigmaB0RenameStr_unused Y Z _ hsub]
    simp
  have hnode : sigmaB0RenameStr Y Z (bfvNodeForm spec Y) = bfvNodeForm spec Z := by
    dsimp only [bfvNodeForm, bfvGateForm]
    rw [sigmaB0RenameStr_propSchema']
    congr 1; funext i
    match i with
    | 0 => exact sigmaB0RenameStr_unused Y Z spec.g0 hg0
    | 1 => exact sigmaB0RenameStr_unused Y Z spec.g1 hg1
    | 2 => exact sigmaB0RenameStr_unused Y Z spec.g2 hg2
    | 3 => exact htap 0 | 4 => exact htap 1 | 5 => exact htap 2 | 6 => exact htap 3
    | 7 => exact htap 4 | 8 => exact htap 5 | 9 => exact htap 6
    | _ + 10 => rfl
  dsimp only [bfvForm, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr]
  rw [numTermRenameStr_unused Y Z spec.aTerm ha, numTermRenameStr_unused Y Z spec.wTerm hw,
    sigmaB0RenameStr_unused Y Z spec.leaf hl, hnode]
  simp

private theorem evalSub_congr (s₁ s₂ : Nat → NumTerm) (ρ L : Nat → Nat) :
    ∀ (t : NumTerm), (∀ y ≤ t.maxVar, (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
      evalSub s₁ ρ L t = evalSub s₂ ρ L t
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var x, h => h x (Nat.le_refl x)
  | .add a b, h => congrArg₂ (· + ·)
      (evalSub_congr s₁ s₂ ρ L a fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (evalSub_congr s₁ s₂ ρ L b fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .mul a b, h => congrArg₂ (· * ·)
      (evalSub_congr s₁ s₂ ρ L a fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (evalSub_congr s₁ s₂ ρ L b fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))

/-- Transitivity of `SameArithShapeEnv` across an intermediate formula `φ₂` and environment `s₂`. -/
theorem sameArithShapeEnv_trans {A : List SigmaB0Form} {φ₁ φ₂ φ₃ : SigmaB0Form}
    {s₁ s₂ s₃ : Nat → NumTerm}
    (h1 : SameArithShapeEnv A s₁ s₂ φ₁ φ₂) (h2 : SameArithShapeEnv A s₂ s₃ φ₂ φ₃) :
    SameArithShapeEnv A s₁ s₃ φ₁ φ₃ := by
  induction φ₁ generalizing φ₂ φ₃ s₁ s₂ s₃ with
  | eq _ _ | le _ _ | lt _ _ =>
      cases φ₂ <;> try exact False.elim h1
      cases φ₃ <;> try exact False.elim h2
      exact fun ρ L hA => (h1 ρ L hA).trans (h2 ρ L hA)
  | mem _ _ =>
      cases φ₂ <;> try exact False.elim h1
      cases φ₃ <;> try exact False.elim h2
      exact ⟨h1.1.trans h2.1, fun ρ L hA => (h1.2 ρ L hA).trans (h2.2 ρ L hA)⟩
  | const _ =>
      cases φ₂ <;> try exact False.elim h1
      cases φ₃ <;> try exact False.elim h2
      exact h1.trans h2
  | neg _ ih =>
      cases φ₂ <;> try exact False.elim h1
      cases φ₃ <;> try exact False.elim h2
      exact ih h1 h2
  | and _ _ iha ihb | or _ _ iha ihb =>
      cases φ₂ <;> try exact False.elim h1
      cases φ₃ <;> try exact False.elim h2
      exact ⟨iha h1.1 h2.1, ihb h1.2 h2.2⟩
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      cases φ₂ <;> try exact False.elim h1
      cases φ₃ <;> try exact False.elim h2
      exact ⟨fun ρ L hA => (h1.1 ρ L hA).trans (h2.1 ρ L hA), fun u => ih (h1.2 u) (h2.2 u)⟩

private theorem sameArithShapeEnv_substVar_env {A : List SigmaB0Form} (x m : Nat) (ψ : SigmaB0Form)
    (s : Nat → NumTerm) :
    SameArithShapeEnv A (updateEnv s x (s m)) s ψ (ψ.substNum x (.var m)) := by
  let tm := s m
  have hterm : ∀ (s' : Nat → NumTerm) (hm' : s' m = tm) (t : NumTerm) (ρ L : Nat → Nat),
      evalSub (updateEnv s' x tm) ρ L t = evalSub s' ρ L (t.substNum x (.var m)) := by
    intro s' hm' t ρ L; induction t with
    | zero | one | len _ => rfl
    | var z =>
        dsimp only [NumTerm.substNum, evalSub, NumTerm.evalLen]
        by_cases hz : z = x
        · subst hz; simp [updateEnv, hm']
        · simp [updateEnv, hz]
    | add a b iha ihb => exact congrArg₂ (· + ·) iha ihb
    | mul a b iha ihb => exact congrArg₂ (· * ·) iha ihb
  have hfreshen : ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (nx : Nat) (s₁ s₂ : Nat → NumTerm),
      (∀ y ≤ φ.maxVar, ren y < nx) →
      (∀ y ≤ φ.maxVar, s₁ y = s₂ (ren y)) →
      SameArithShapeEnv A s₁ s₂ φ (φ.freshen ren nx).1 := by
    intro φ; induction φ with
    | eq a b | le a b | lt a b =>
        intro ren _ s₁ s₂ _ hs ρ L _
        have ha : evalSub s₁ ρ L a = evalSub s₂ ρ L (a.mapVar ren) :=
          (NumTerm.evalLen_mapVar ren (fun z => (s₁ z).evalLen ρ L)
            (fun z => (s₂ z).evalLen ρ L) L a
            (fun y hy => by rw [hs y (Nat.le_trans hy (Nat.le_max_left _ _))])).symm
        have hb : evalSub s₁ ρ L b = evalSub s₂ ρ L (b.mapVar ren) :=
          (NumTerm.evalLen_mapVar ren (fun z => (s₁ z).evalLen ρ L)
            (fun z => (s₂ z).evalLen ρ L) L b
            (fun y hy => by rw [hs y (Nat.le_trans hy (Nat.le_max_right _ _))])).symm
        rw [ha, hb]
    | mem a _ =>
        intro ren _ s₁ s₂ _ hs
        exact ⟨rfl, fun ρ L _ => (NumTerm.evalLen_mapVar ren (fun z => (s₁ z).evalLen ρ L)
          (fun z => (s₂ z).evalLen ρ L) L a (fun y hy => by rw [hs y hy])).symm⟩
    | const _ => intro _ _ _ _ _ _; trivial
    | neg a iha => intro ren nx s₁ s₂ hn hs; exact iha ren nx s₁ s₂ hn hs
    | and a b iha ihb | or a b iha ihb =>
        intro ren nx s₁ s₂ hn hs
        have hle := a.freshen_le_snd ren nx
        exact ⟨iha ren nx s₁ s₂ (fun y hy => hn y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun y hy => hs y (Nat.le_trans hy (Nat.le_max_left _ _))),
          ihb ren (a.freshen ren nx).2 s₁ s₂
            (fun y hy => Nat.lt_of_lt_of_le (hn y (Nat.le_trans hy (Nat.le_max_right _ _))) hle)
            (fun y hy => hs y (Nat.le_trans hy (Nat.le_max_right _ _)))⟩
    | bAll y b a iha | bEx y b a iha =>
        intro ren nx s₁ s₂ hn hs
        refine ⟨fun ρ L _ => (NumTerm.evalLen_mapVar ren (fun z => (s₁ z).evalLen ρ L)
            (fun z => (s₂ z).evalLen ρ L) L b (fun z hz => by
              rw [hs z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))])).symm,
          fun u => iha (updateEnv ren y nx) (nx + 1)
            (updateEnv s₁ y u) (updateEnv s₂ nx u) ?_ ?_⟩
        · intro z hz
          by_cases hzy : z = y
          · subst hzy; rw [updateEnv_same]; exact Nat.lt_succ_self nx
          · rw [updateEnv_ne _ _ hzy]
            exact Nat.lt_succ_of_lt
              (hn z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
        · intro z hz
          by_cases hzy : z = y
          · subst hzy; simp [updateEnv]
          · have hlt := hn z
              (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            rw [updateEnv_ne _ _ hzy, updateEnv_ne _ _ hzy, updateEnv_ne _ _ (Nat.ne_of_lt hlt)]
            exact hs z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hcomb : ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (nx : Nat) (s₁ s₂ : Nat → NumTerm),
      (∀ y ≤ φ.maxVar, ren y < nx) →
      m < nx →
      s₂ m = tm →
      (∀ y ≤ φ.maxVar, s₁ y = updateEnv s₂ x tm (ren y)) →
      SameArithShapeEnv A s₁ s₂ φ ((φ.freshen ren nx).1.substNumRaw x (.var m)) := by
    intro φ; induction φ with
    | eq a b | le a b | lt a b =>
        intro ren _ s₁ s₂ _ _ hm₂ hs ρ L _
        have ha : evalSub s₁ ρ L a = evalSub s₂ ρ L ((a.mapVar ren).substNum x (.var m)) := by
          rw [← hterm s₂ hm₂ (a.mapVar ren) ρ L]
          exact (NumTerm.evalLen_mapVar ren (fun z => (s₁ z).evalLen ρ L)
            (fun z => (updateEnv s₂ x tm z).evalLen ρ L) L a
            (fun y hy => by rw [hs y (Nat.le_trans hy (Nat.le_max_left _ _))])).symm
        have hb : evalSub s₁ ρ L b = evalSub s₂ ρ L ((b.mapVar ren).substNum x (.var m)) := by
          rw [← hterm s₂ hm₂ (b.mapVar ren) ρ L]
          exact (NumTerm.evalLen_mapVar ren (fun z => (s₁ z).evalLen ρ L)
            (fun z => (updateEnv s₂ x tm z).evalLen ρ L) L b
            (fun y hy => by rw [hs y (Nat.le_trans hy (Nat.le_max_right _ _))])).symm
        rw [ha, hb]
    | mem a _ =>
        intro ren _ s₁ s₂ _ _ hm₂ hs
        refine ⟨rfl, fun ρ L _ => ?_⟩
        rw [← hterm s₂ hm₂ (a.mapVar ren) ρ L]
        exact (NumTerm.evalLen_mapVar ren (fun z => (s₁ z).evalLen ρ L)
          (fun z => (updateEnv s₂ x tm z).evalLen ρ L) L a (fun y hy => by rw [hs y hy])).symm
    | const _ => intro _ _ _ _ _ _ _ _; trivial
    | neg a iha => intro ren nx s₁ s₂ hn hnx hm₂ hs; exact iha ren nx s₁ s₂ hn hnx hm₂ hs
    | and a b iha ihb | or a b iha ihb =>
        intro ren nx s₁ s₂ hn hnx hm₂ hs
        have hle := a.freshen_le_snd ren nx
        exact ⟨iha ren nx s₁ s₂ (fun y hy => hn y (Nat.le_trans hy (Nat.le_max_left _ _)))
            hnx hm₂ (fun y hy => hs y (Nat.le_trans hy (Nat.le_max_left _ _))),
          ihb ren (a.freshen ren nx).2 s₁ s₂
            (fun y hy => Nat.lt_of_lt_of_le (hn y (Nat.le_trans hy (Nat.le_max_right _ _))) hle)
            (Nat.lt_of_lt_of_le hnx hle) hm₂
            (fun y hy => hs y (Nat.le_trans hy (Nat.le_max_right _ _)))⟩
    | bAll y b a iha | bEx y b a iha =>
        intro ren nx s₁ s₂ hn hnx hm₂ hs
        have hb_eq : ∀ ρ L, satArithList A ρ L →
            evalSub s₁ ρ L b = evalSub s₂ ρ L ((b.mapVar ren).substNum x (.var m)) := fun ρ L _ => by
          rw [← hterm s₂ hm₂ (b.mapVar ren) ρ L]
          exact (NumTerm.evalLen_mapVar ren (fun z => (s₁ z).evalLen ρ L)
            (fun z => (updateEnv s₂ x tm z).evalLen ρ L) L b (fun z hz => by
              rw [hs z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))])).symm
        dsimp only [SigmaB0Form.freshen, SigmaB0Form.substNumRaw]
        by_cases hnx_x : nx = x
        · subst hnx_x; simp only [↓reduceIte]
          refine ⟨hb_eq, fun u => hfreshen a (updateEnv ren y nx) (nx + 1)
            (updateEnv s₁ y u) (updateEnv s₂ nx u) ?_ ?_⟩
          · intro z hz
            by_cases hzy : z = y
            · subst hzy; rw [updateEnv_same]; exact Nat.lt_succ_self nx
            · rw [updateEnv_ne _ _ hzy]
              exact Nat.lt_succ_of_lt
                (hn z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          · intro z hz
            by_cases hzy : z = y
            · subst hzy; simp [updateEnv]
            · have hlt := hn z
                (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
              have hren_ne : ren z ≠ nx := Nat.ne_of_lt hlt
              rw [updateEnv_ne _ _ hzy, updateEnv_ne _ _ hzy, updateEnv_ne _ _ hren_ne]
              have hprev := hs z
                (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
              rwa [updateEnv_ne _ _ hren_ne] at hprev
        · simp only [hnx_x, ↓reduceIte]
          refine ⟨hb_eq, fun u => iha (updateEnv ren y nx) (nx + 1)
            (updateEnv s₁ y u) (updateEnv s₂ nx u) ?_ (by omega)
            (by rw [updateEnv_ne _ _ (by omega : m ≠ nx), hm₂]) ?_⟩
          · intro z hz
            by_cases hzy : z = y
            · subst hzy; rw [updateEnv_same]; exact Nat.lt_succ_self nx
            · rw [updateEnv_ne _ _ hzy]
              exact Nat.lt_succ_of_lt
                (hn z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          · intro z hz
            by_cases hzy : z = y
            · subst hzy; simp [updateEnv, hnx_x]
            · have hlt := hn z
                (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
              have hren_ne : ren z ≠ nx := Nat.ne_of_lt hlt
              rw [updateEnv_ne _ _ hzy, updateEnv_ne _ _ hzy]
              by_cases hrx : ren z = x
              · have hprev := hs z
                  (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
                rw [hrx, updateEnv_same] at hprev ⊢
                exact hprev
              · rw [updateEnv_ne _ _ hrx, updateEnv_ne _ _ hren_ne]
                have hprev := hs z
                  (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
                rwa [updateEnv_ne _ _ hrx] at hprev
  let next := max ψ.maxVar (NumTerm.var m).maxVar + 1
  exact hcomb ψ id next (updateEnv s x tm) s
    (fun y hy => by dsimp only [id, next, NumTerm.maxVar]; omega)
    (by dsimp only [next, NumTerm.maxVar]; omega) rfl (fun _ _ => rfl)

/-- General substitution-shape theorem under arbitrary ambient environments `s`: whenever
`s m = .var m`, substituting `.var m` for `x` on the right matches updating `s` at `x ↦ .var m`
on the left. -/
theorem sameArithShapeEnv_substNum_env {A : List SigmaB0Form} (x m : Nat) (ψ : SigmaB0Form)
    (s : Nat → NumTerm) (hm : s m = .var m) :
    SameArithShapeEnv A (updateEnv s x (.var m)) s ψ (ψ.substNum x (.var m)) := by
  have h := sameArithShapeEnv_substVar_env (A := A) x m ψ s; rwa [hm] at h

/-- Simultaneous two-variable substitution shape under an ambient environment `s`: when
`x₁ ≠ x₂`, `v₁ ≠ x₂`, `s v₁ = .var v₁`, and `s v₂ = .var v₂`, updating `s` at `x₁ ↦ .var v₁`
and `x₂ ↦ .var v₂` matches `((ψ.substNum x₁ (.var v₁)).substNum x₂ (.var v₂))`. -/
theorem sameArithShapeEnv_substNum2_env {A : List SigmaB0Form} {x₁ x₂ v₁ v₂ : Nat}
    (hx : x₁ ≠ x₂) (hv : v₁ ≠ x₂) (ψ : SigmaB0Form) (s : Nat → NumTerm)
    (hs1 : s v₁ = .var v₁) (hs2 : s v₂ = .var v₂) :
    SameArithShapeEnv A
      (updateEnv (updateEnv s x₁ (.var v₁)) x₂ (.var v₂))
      s ψ ((ψ.substNum x₁ (.var v₁)).substNum x₂ (.var v₂)) := by
  have hswap : updateEnv (updateEnv s x₁ (.var v₁)) x₂ (.var v₂) =
      updateEnv (updateEnv s x₂ (.var v₂)) x₁ (.var v₁) := by
    funext z; by_cases hz1 : z = x₁
    · subst hz1; simp [updateEnv, hx]
    · by_cases hz2 : z = x₂ <;> simp [updateEnv, hz1, hz2, Ne.symm hx]
  rw [hswap]
  exact sameArithShapeEnv_trans
    (sameArithShapeEnv_substNum_env x₁ v₁ ψ (updateEnv s x₂ (.var v₂))
      (by simp [updateEnv, hv, hs1]))
    (sameArithShapeEnv_substNum_env x₂ v₂ (ψ.substNum x₁ (.var v₁)) s hs2)

/-- `V⁰` proves bounded natural-number subtraction: `a ≤ b ⊢ ∃ u < b + 1, b = a + u`. -/
def v0_sub_exists (a b : NumTerm) :
    let u := max a.maxVar b.maxVar + 1
    V0ExtProof [.le a b] [.bEx u (.add b .one) (.eq b (.add a (.var u)))] := by
  let base := max a.maxVar b.maxVar
  let mkPred (t : NumTerm) : SigmaB0Form :=
    let u := max base t.maxVar + 1
    .imp (.le a t) (.bEx u (.add t .one) (.eq t (.add a (.var u))))
  let P : TermPredForm :=
    { boundVar := base + 3
      pred := mkPred
      pred_maxVar := fun t => by
        dsimp only [mkPred, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
      pred_shape := fun C s₁ s₂ t₁ t₂ hf ht => by
        let u1 := max base t₁.maxVar + 1; let u2 := max base t₂.maxVar + 1
        have ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L a = evalSub s₂ ρ L a := fun ρ L hC =>
          evalSub_congr s₁ s₂ ρ L a fun y hy =>
            hf y (by dsimp only [base]; omega) ρ L hC
        refine ⟨fun ρ L hC => by
            have h1 := ha ρ L hC; have h2 := ht ρ L hC
            dsimp only [evalSub] at h1 h2 ⊢; rw [h1, h2],
          ⟨fun ρ L hC => by
            have h2 := ht ρ L hC
            dsimp only [evalSub, NumTerm.evalLen] at h2 ⊢; rw [h2], fun su => ?_⟩⟩
        intro ρ L hC
        have ht1 : evalSub (updateEnv s₁ u1 su) ρ L t₁ = evalSub s₁ ρ L t₁ :=
          evalSub_congr _ s₁ ρ L t₁ fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [u1]; omega)]
        have ht2 : evalSub (updateEnv s₂ u2 su) ρ L t₂ = evalSub s₂ ρ L t₂ :=
          evalSub_congr _ s₂ ρ L t₂ fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [u2]; omega)]
        have ha1 : evalSub (updateEnv s₁ u1 su) ρ L a = evalSub s₁ ρ L a :=
          evalSub_congr _ s₁ ρ L a fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [u1, base]; omega)]
        have ha2 : evalSub (updateEnv s₂ u2 su) ρ L a = evalSub s₂ ρ L a :=
          evalSub_congr _ s₂ ρ L a fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [u2, base]; omega)]
        have h1 := ha ρ L hC; have h2 := ht ρ L hC
        dsimp only [evalSub, NumTerm.evalLen] at ht1 ht2 ha1 ha2 h1 h2 ⊢
        rw [ht1, ht2, ha1, ha2, h1, h2]; simp [updateEnv] }
  have hind : V0ExtProof [] [P.pred b] :=
    v0IndPred P [] [] b
      (by
        dsimp only [P, mkPred]
        let u0 := max base NumTerm.zero.maxVar + 1
        exact v0ImpR _ _
          (v0BExWit u0 (.add .zero .one) .zero _ (.eq .zero (.add a .zero))
            (fun ρ L _ => by
              have ha0 : evalSub (updateEnv NumTerm.var u0 .zero) ρ L a = evalSub NumTerm.var ρ L a :=
                evalSub_congr _ NumTerm.var ρ L a fun y hy => by
                  rw [updateEnv_ne _ _ (by dsimp only [u0, base]; omega)]
              dsimp only [evalSub, NumTerm.evalLen, u0] at ha0 ⊢; rw [ha0]; simp [updateEnv])
            (v0W (v0ArithTrue (.lt .zero (.add .zero .one)) rfl fun _ _ => by
              simp [satArithAtom, NumTerm.evalLen]) (by v0mem) (by v0mem))
            (v0Arith1 (.le a .zero) (.eq .zero (.add a .zero)) rfl rfl fun ρ L h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)))
      (fun z _ => by
        dsimp only [P, mkPred]
        let uz0 := max base (NumTerm.var z).maxVar + 1
        let uz1 := max base (NumTerm.add (.var z) .one).maxVar + 1
        have hnez0 : z ≠ uz0 := by dsimp only [uz0, NumTerm.maxVar]; omega
        have hnez1 : z ≠ uz1 := by dsimp only [uz1, NumTerm.maxVar]; omega
        refine v0ImpR _ _ (v0ArithOr (.le a (.var z)) (.lt (.var z) a) rfl rfl
          (fun ρ L => by
            dsimp only [satArithAtom, NumTerm.evalLen]
            by_cases h : a.evalLen ρ L ≤ ρ z
            · left; exact decide_eq_true h
            · right; exact decide_eq_true (by omega))
          (by
            let ex0 : SigmaB0Form := .bEx uz0 (.add (.var z) .one) (.eq (.var z) (.add a (.var uz0)))
            refine v0Cut1 ex0
              (v0ImpElim (.le a (.var z)) ex0
                (v0W (.ax (.imp (.le a (.var z)) ex0)) (by v0mem) (by v0mem))
                (v0W (.ax (.le a (.var z))) (by v0mem) (by v0mem))) ?_
            refine v0BExElim uz0 (.add (.var z) .one) _
              (fun u => .eq (.var z) (.add a (.var u)))
              (fun u _ => fun ρ L _ => by
                have ha0 : evalSub (updateEnv NumTerm.var uz0 (.var u)) ρ L a = evalSub NumTerm.var ρ L a :=
                  evalSub_congr _ NumTerm.var ρ L a fun y hy => by
                    rw [updateEnv_ne _ _ (by dsimp only [uz0, base]; omega)]
                dsimp only [evalSub, NumTerm.evalLen, uz0] at ha0 hnez0 ⊢
                rw [ha0, updateEnv_ne _ _ hnez0]; simp [updateEnv])
              (fun u _ =>
                v0BExWit uz1 (.add (.add (.var z) .one) .one) (.add (.var u) .one) _
                  (.eq (.add (.var z) .one) (.add a (.add (.var u) .one)))
                  (fun ρ L _ => by
                    have ha0 : evalSub (updateEnv NumTerm.var uz1 (.add (.var u) .one)) ρ L a =
                        evalSub NumTerm.var ρ L a :=
                      evalSub_congr _ NumTerm.var ρ L a fun y hy => by
                        rw [updateEnv_ne _ _ (by dsimp only [uz1, base]; omega)]
                    dsimp only [evalSub, NumTerm.evalLen, uz1] at ha0 hnez1 ⊢
                    rw [ha0, updateEnv_ne _ _ hnez1]; simp [updateEnv])
                  (v0Arith1 (.lt (.var u) (.add (.var z) .one))
                    (.lt (.add (.var u) .one) (.add (.add (.var z) .one) .one)) rfl rfl
                    fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                  (v0Arith1 (.eq (.var z) (.add a (.var u)))
                    (.eq (.add (.var z) .one) (.add a (.add (.var u) .one))) rfl rfl
                    fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)))
          (v0BExWit uz1 (.add (.add (.var z) .one) .one) .zero _
            (.eq (.add (.var z) .one) (.add a .zero))
            (fun ρ L _ => by
              have ha0 : evalSub (updateEnv NumTerm.var uz1 .zero) ρ L a = evalSub NumTerm.var ρ L a :=
                evalSub_congr _ NumTerm.var ρ L a fun y hy => by
                  rw [updateEnv_ne _ _ (by dsimp only [uz1, base]; omega)]
              dsimp only [evalSub, NumTerm.evalLen, uz1] at ha0 hnez1 ⊢
              rw [ha0, updateEnv_ne _ _ hnez1]; simp [updateEnv])
            (v0W (v0ArithTrue (.lt .zero (.add (.add (.var z) .one) .one)) rfl fun _ _ => by
              simp [satArithAtom, NumTerm.evalLen]) (by v0mem) (by v0mem))
            (v0Arith2 (.le a (.add (.var z) .one)) (.lt (.var z) a)
              (.eq (.add (.var z) .one) (.add a .zero)) rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega))))
  have hmax : max base b.maxVar + 1 = max a.maxVar b.maxVar + 1 := by dsimp only [base]; omega
  have hImp : V0ExtProof [] [mkPred b] := hind
  dsimp only [mkPred] at hImp; rw [hmax] at hImp
  exact v0ImpElim _ _ (v0W hImp (by v0mem) (by v0mem)) (v0W (.ax (.le a b)) (by v0mem) (by v0mem))


/-- Division-remainder uniqueness in `V⁰`: `m₁ * W + j₁ = m₂ * W + j₂` with `j₁, j₂ < W`
implies `m₁ = m₂ ∧ j₁ = j₂`. -/
def v0_divMod_unique (m1 j1 m2 j2 W : NumTerm) :
    V0ExtProof [.lt j1 W, .lt j2 W, .eq (.add (.mul m1 W) j1) (.add (.mul m2 W) j2)]
      [.and (.eq m1 m2) (.eq j1 j2)] :=
  .andR _ _
    (v0Arith3 (.lt j1 W) (.lt j2 W) (.eq (.add (.mul m1 W) j1) (.add (.mul m2 W) j2)) (.eq m1 m2)
      rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
        set v1 := m1.evalLen ρ L; set r1 := j1.evalLen ρ L
        set v2 := m2.evalLen ρ L; set r2 := j2.evalLen ρ L
        set w := W.evalLen ρ L
        by_cases hlt1 : v1 < v2
        · have hm := Nat.mul_le_mul_right w (show v1 + 1 ≤ v2 by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
        · by_cases hlt2 : v2 < v1
          · have hm := Nat.mul_le_mul_right w (show v2 + 1 ≤ v1 by omega)
            rw [Nat.add_mul, Nat.one_mul] at hm; omega
          · omega)
    (v0Arith3 (.lt j1 W) (.lt j2 W) (.eq (.add (.mul m1 W) j1) (.add (.mul m2 W) j2)) (.eq j1 j2)
      rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
        set v1 := m1.evalLen ρ L; set r1 := j1.evalLen ρ L
        set v2 := m2.evalLen ρ L; set r2 := j2.evalLen ρ L
        set w := W.evalLen ρ L
        have heqm : v1 = v2 := by
          by_cases hlt1 : v1 < v2
          · have hm := Nat.mul_le_mul_right w (show v1 + 1 ≤ v2 by omega)
            rw [Nat.add_mul, Nat.one_mul] at hm; omega
          · by_cases hlt2 : v2 < v1
            · have hm := Nat.mul_le_mul_right w (show v2 + 1 ≤ v1 by omega)
              rw [Nat.add_mul, Nat.one_mul] at hm; omega
            · omega
        rw [heqm] at h3; omega)

private def v0_cellIdx_lt (m j twoA W : NumTerm) :
    V0ExtProof [.lt m twoA, .lt j W] [.lt (.add (.mul m W) j) (.mul twoA W)] :=
  v0Arith2 (.lt m twoA) (.lt j W) (.lt (.add (.mul m W) j) (.mul twoA W))
    rfl rfl rfl fun ρ L h1 h2 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
      have hm := Nat.mul_le_mul_right (W.evalLen ρ L) (show m.evalLen ρ L + 1 ≤ twoA.evalLen ρ L by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm; omega

/-- Biconditional string-membership congruence in `V⁰` from `t₁ = t₂`. -/
def v0_memCong_iff (t₁ t₂ : NumTerm) (U : Nat) :
    V0ExtProof [.eq t₁ t₂] [(SigmaB0Form.mem t₁ U).iff (.mem t₂ U)] :=
  .andR _ _
    (v0ImpR _ _ (v0W (.basicMemCong t₁ t₂ U) (by v0mem) (by v0mem)))
    (v0ImpR _ _ (v0Cut1 (.eq t₂ t₁)
      (v0Arith1 (.eq t₁ t₂) (.eq t₂ t₁) rfl rfl fun ρ L h => by
        dsimp only [satArithAtomP] at h ⊢; exact h.symm)
      (v0W (.basicMemCong t₂ t₁ U) (by v0mem) (by v0mem))))

private theorem evalSub_var_id (t : NumTerm) (ρ L : Nat → Nat) :
    evalSub NumTerm.var ρ L t = t.evalLen ρ L := rfl

/-- Evaluating `t` after updating a variable `x > t.maxVar` leaves `t.evalLen` unchanged. -/
theorem evalSub_upd1_fresh {t : NumTerm} (x : Nat) (hx : t.maxVar < x)
    (s : NumTerm) (ρ L : Nat → Nat) :
    evalSub (updateEnv NumTerm.var x s) ρ L t = t.evalLen ρ L :=
  evalSub_congr _ NumTerm.var ρ L t fun y hy => by rw [updateEnv_ne _ _ (by omega)]

private theorem evalSub_upd2_fresh {t : NumTerm} (x₁ x₂ : Nat)
    (h1 : t.maxVar < x₁) (h2 : t.maxVar < x₂) (s₁ s₂ : NumTerm) (ρ L : Nat → Nat) :
    evalSub (updateEnv (updateEnv NumTerm.var x₁ s₁) x₂ s₂) ρ L t = t.evalLen ρ L :=
  evalSub_congr _ NumTerm.var ρ L t fun y hy => by
    rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]

private theorem evalSub_upd3_fresh {t : NumTerm} (x₁ x₂ x₃ : Nat)
    (h1 : t.maxVar < x₁) (h2 : t.maxVar < x₂) (h3 : t.maxVar < x₃)
    (s₁ s₂ s₃ : NumTerm) (ρ L : Nat → Nat) :
    evalSub (updateEnv (updateEnv (updateEnv NumTerm.var x₁ s₁) x₂ s₂) x₃ s₃) ρ L t =
      t.evalLen ρ L :=
  evalSub_congr _ NumTerm.var ρ L t fun y hy => by
    rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]

/-- Extracts `g < m` from a bounded-quantifier freshness bound without unfolding `f`. -/
theorem lt_of_bQuant_fresh {b f g d m : Nat} (h : max b (max f (max g d)) < m) : g < m := by
  omega

private theorem updateEnv_swap {α : Type} (f : Nat → α) {x₁ x₂ : Nat} (hne : x₁ ≠ x₂)
    (v₁ v₂ : α) :
    updateEnv (updateEnv f x₁ v₁) x₂ v₂ = updateEnv (updateEnv f x₂ v₂) x₁ v₁ := by
  funext z
  by_cases hz1 : z = x₁
  · subst hz1; simp [updateEnv, hne]
  · by_cases hz2 : z = x₂ <;> simp [updateEnv, hz1, hz2, Ne.symm hne]

/-- Doubled leaf count `2 * spec.aTerm` of a `BFVSpec`. -/
abbrev bfvTwoA (spec : BFVSpec) : NumTerm := .add spec.aTerm spec.aTerm
/-- Doubled per-node bit-width `2 * spec.wTerm` of a `BFVSpec`. -/
abbrev bfvTwoW (spec : BFVSpec) : NumTerm := .add spec.wTerm spec.wTerm
/-- Flat bit index `m * spec.wTerm + j` of bit `j` inside tree node `m`. -/
abbrev bfvCellIdx (spec : BFVSpec) (m j : Nat) : NumTerm :=
  .add (.mul (.var m) spec.wTerm) (.var j)
/-- Substitutes `(spec.mVar, spec.jVar) ↦ (.var m, .var j)` into `ψ`. -/
abbrev bfvSubMJ (spec : BFVSpec) (m j : Nat) (ψ : SigmaB0Form) : SigmaB0Form :=
  (ψ.substNum spec.mVar (.var m)).substNum spec.jVar (.var j)
/-- Fresh inner comparison variable for `bfvTapForm` at tap `r`. -/
abbrev bfvDTap (spec : BFVSpec) (r : Fin 7) : Nat :=
  max (max spec.mVar (max spec.jVar spec.dVar)) (max spec.wTerm.maxVar (spec.sel r).maxVar) + 1
/-- Maximum numeric variable across all seven `bfvTapForm` formulas of `spec`. -/
def bfvTapMax (spec : BFVSpec) : Nat :=
  (List.finRange 7).foldr (fun r acc => max (bfvTapForm spec 0 r).maxVar acc) 0
/-- Fast syntactic upper bound on all numeric variables in `bfvForm spec`, avoiding `whnf` on `bfvGateSchema`. -/
def bfvBMax (spec : BFVSpec) : Nat :=
  max (bfvTapMax spec)
    (max (max spec.leaf.maxVar (max spec.g0.maxVar (max spec.g1.maxVar spec.g2.maxVar)))
      (max spec.mVar (max spec.jVar (max spec.dVar (max spec.aTerm.maxVar spec.wTerm.maxVar)))))

/-- Component bounds dominated by `bfvBMax spec`. -/
theorem bfvBMax_props (spec : BFVSpec) :
    spec.mVar ≤ bfvBMax spec ∧ spec.jVar ≤ bfvBMax spec ∧ spec.dVar ≤ bfvBMax spec ∧
    spec.aTerm.maxVar ≤ bfvBMax spec ∧ spec.wTerm.maxVar ≤ bfvBMax spec := by
  dsimp only [bfvBMax]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem bfvTapMax_le (spec : BFVSpec) (r : Fin 7) :
    (bfvTapForm spec 0 r).maxVar ≤ bfvTapMax spec := by
  have hfold : ∀ l : List (Fin 7), r ∈ l →
      (bfvTapForm spec 0 r).maxVar ≤ l.foldr (fun q acc => max (bfvTapForm spec 0 q).maxVar acc) 0 := by
    intro l hl; induction l with
    | nil => cases hl
    | cons a l ih =>
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih hl') (Nat.le_max_right _ _)
  exact hfold _ (List.mem_finRange r)

private theorem bfvDTap_le (spec : BFVSpec) (r : Fin 7) : bfvDTap spec r ≤ bfvBMax spec := by
  have htap : bfvDTap spec r ≤ (bfvTapForm spec 0 r).maxVar := by
    dsimp only [bfvTapForm, bfvDTap, SigmaB0Form.maxVar]; omega
  exact Nat.le_trans htap (Nat.le_trans (bfvTapMax_le spec r) (Nat.le_max_left _ _))

/-- Instantiation of `bfvTapForm spec U r` at numeric variables `(m, j)`. -/
abbrev bfvTapMJ (spec : BFVSpec) (U m j : Nat) (r : Fin 7) : SigmaB0Form :=
  let d' := bfvDTap spec r
  let cIdx := .add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var spec.dVar)
  .bEx spec.dVar (bfvTwoW spec)
    (.and (bfvSubMJ spec m j (spec.sel r))
      (.and (.bAll d' (.var spec.dVar)
          (.neg (bfvSubMJ spec m j ((spec.sel r).substNum spec.dVar (.var d')))))
        (.mem cIdx U)))

/-- Instantiation of `bfvNodeForm spec U` at numeric variables `(m, j)`. -/
def bfvNodeMJ (spec : BFVSpec) (U m j : Nat) : SigmaB0Form :=
  bfvGateForm (bfvSubMJ spec m j spec.g0) (bfvSubMJ spec m j spec.g1) (bfvSubMJ spec m j spec.g2)
    (bfvTapMJ spec U m j 0) (bfvTapMJ spec U m j 1) (bfvTapMJ spec U m j 2) (bfvTapMJ spec U m j 3)
    (bfvTapMJ spec U m j 4) (bfvTapMJ spec U m j 5) (bfvTapMJ spec U m j 6)

private abbrev bfvClause (spec : BFVSpec) (U : Nat) : SigmaB0Form :=
  let idx := bfvCellIdx spec spec.mVar spec.jVar
  .and (.imp (.le spec.aTerm (.var spec.mVar)) (.iff (.mem idx U) spec.leaf))
    (.imp (.and (.lt .zero (.var spec.mVar)) (.lt (.var spec.mVar) spec.aTerm))
      (.iff (.mem idx U) (bfvNodeForm spec U)))

/-- Instantiation of the per-bit `bfvForm` clause of `spec` at `(m, j)`. -/
abbrev bfvClauseMJ (spec : BFVSpec) (U m j : Nat) : SigmaB0Form :=
  let idx := bfvCellIdx spec m j
  .and (.imp (.le spec.aTerm (.var m)) (.iff (.mem idx U) (bfvSubMJ spec m j spec.leaf)))
    (.imp (.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm))
      (.iff (.mem idx U) (bfvNodeMJ spec U m j)))

private abbrev bfvPref (spec : BFVSpec) (U : Nat) (kTerm : NumTerm) : SigmaB0Form :=
  .bAll spec.mVar (bfvTwoA spec) (.bAll spec.jVar spec.wTerm
    (.imp (.le (bfvTwoA spec) (.add (.var spec.mVar) kTerm)) (bfvClause spec U)))

private theorem propSchema_maxVar_le (e : Nat → SigmaB0Form) (B : Nat) (he : ∀ k, (e k).maxVar ≤ B) :
    ∀ p : PropSchema, (p.toSigmaB0 e).maxVar ≤ B
  | .const _ => Nat.zero_le B
  | .atom k => he k
  | .neg a => propSchema_maxVar_le e B he a
  | .and a b | .or a b | .imp a b =>
      Nat.max_le.mpr ⟨propSchema_maxVar_le e B he a, propSchema_maxVar_le e B he b⟩
  | .iff a b =>
      let ha := propSchema_maxVar_le e B he a; let hb := propSchema_maxVar_le e B he b
      Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨ha, hb⟩, Nat.max_le.mpr ⟨hb, ha⟩⟩
  | .xorS a b =>
      let ha := propSchema_maxVar_le e B he a; let hb := propSchema_maxVar_le e B he b
      Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨ha, hb⟩, Nat.max_le.mpr ⟨ha, hb⟩⟩
  | .majS a b c =>
      let ha := propSchema_maxVar_le e B he a
      let hb := propSchema_maxVar_le e B he b
      let hc := propSchema_maxVar_le e B he c
      Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨ha, hb⟩,
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨ha, hb⟩, Nat.max_le.mpr ⟨ha, hb⟩⟩, hc⟩⟩

private theorem bfvNodeForm_maxVar_le (spec : BFVSpec) (U : Nat) :
    (bfvNodeForm spec U).maxVar ≤ bfvBMax spec := by
  dsimp only [bfvNodeForm, bfvGateForm]
  refine propSchema_maxVar_le _ (bfvBMax spec) (fun k => ?_) bfvGateSchema
  match k with
  | 0 =>
      dsimp only [v0EnvOf, List.getD, List.getElem?_cons_zero, Option.getD_some, bfvBMax]; omega
  | 1 =>
      dsimp only [v0EnvOf, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, bfvBMax]; omega
  | 2 =>
      dsimp only [v0EnvOf, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, bfvBMax]; omega
  | 3 => exact Nat.le_trans (bfvTapMax_le spec 0) (Nat.le_max_left _ _)
  | 4 => exact Nat.le_trans (bfvTapMax_le spec 1) (Nat.le_max_left _ _)
  | 5 => exact Nat.le_trans (bfvTapMax_le spec 2) (Nat.le_max_left _ _)
  | 6 => exact Nat.le_trans (bfvTapMax_le spec 3) (Nat.le_max_left _ _)
  | 7 => exact Nat.le_trans (bfvTapMax_le spec 4) (Nat.le_max_left _ _)
  | 8 => exact Nat.le_trans (bfvTapMax_le spec 5) (Nat.le_max_left _ _)
  | 9 => exact Nat.le_trans (bfvTapMax_le spec 6) (Nat.le_max_left _ _)
  | _ + 10 =>
      dsimp only [v0EnvOf, List.getD, List.getElem?_cons_succ, List.getElem?_nil,
        Option.getD_none, SigmaB0Form.maxVar]
      exact Nat.zero_le _

private theorem bfvClause_maxVar_le (spec : BFVSpec) (U : Nat) :
    (bfvClause spec U).maxVar ≤ bfvBMax spec := by
  have hbp := bfvBMax_props spec
  have hl : spec.leaf.maxVar ≤ bfvBMax spec := by dsimp only [bfvBMax]; omega
  have hidx : (bfvCellIdx spec spec.mVar spec.jVar).maxVar ≤ bfvBMax spec := by
    dsimp only [bfvCellIdx, NumTerm.maxVar]; omega
  have ha_m : max spec.aTerm.maxVar spec.mVar ≤ bfvBMax spec := by omega
  have h0_m : max 0 spec.mVar ≤ bfvBMax spec := by omega
  have hm_a : max spec.mVar spec.aTerm.maxVar ≤ bfvBMax spec := by omega
  have hn := bfvNodeForm_maxVar_le spec U
  dsimp only [bfvClause, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
  exact Nat.max_le.mpr
    ⟨Nat.max_le.mpr ⟨ha_m, Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hidx, hl⟩, Nat.max_le.mpr ⟨hl, hidx⟩⟩⟩,
     Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h0_m, hm_a⟩,
       Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hidx, hn⟩, Nat.max_le.mpr ⟨hn, hidx⟩⟩⟩⟩

private theorem bfvNodeMJ_shape (spec : BFVSpec) {A : List SigmaB0Form} (U m j : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    SameArithShapeEnv A
      (updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j))
      NumTerm.var (bfvNodeForm spec U) (bfvNodeMJ spec U m j) := by
  have hbp := bfvBMax_props spec
  have hmj := spec.vars_distinct.1; have hmd := spec.vars_distinct.2.1; have hjd := spec.vars_distinct.2.2
  have haF := spec.aTerm_fresh; have hwF := spec.wTerm_fresh
  have hm_ne_jVar : m ≠ spec.jVar := by omega
  have hm_ne_dVar : m ≠ spec.dVar := by omega
  have hj_ne_dVar : j ≠ spec.dVar := by omega
  let sMJ := updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j)
  have hw_eq : ∀ ρ L, evalSub sMJ ρ L spec.wTerm = spec.wTerm.evalLen ρ L := fun ρ L =>
    evalSub_upd2_fresh spec.mVar spec.jVar (by omega) (by omega) (.var m) (.var j) ρ L
  have hsMJ_m : sMJ spec.mVar = .var m := by dsimp only [sMJ]; rw [updateEnv_ne _ _ hmj, updateEnv_same]
  have htap : ∀ r : Fin 7, SameArithShapeEnv A sMJ NumTerm.var
      (bfvTapForm spec U r) (bfvTapMJ spec U m j r) := by
    intro r
    have hd'_le := bfvDTap_le spec r
    have hm_ne_d' : m ≠ bfvDTap spec r := by omega
    have hj_ne_d' : j ≠ bfvDTap spec r := by omega
    refine ⟨fun ρ L _ => by
        have hw := hw_eq ρ L
        dsimp only [bfvTwoW, evalSub, NumTerm.evalLen] at hw ⊢; rw [hw],
      fun sd => ?_⟩
    have hswapD : updateEnv sMJ spec.dVar sd =
        updateEnv (updateEnv (updateEnv NumTerm.var spec.dVar sd) spec.mVar (.var m)) spec.jVar (.var j) := by
      funext y; dsimp only [sMJ]
      by_cases hyd : y = spec.dVar
      · subst hyd; simp [updateEnv, Ne.symm hjd, Ne.symm hmd]
      · by_cases hyj : y = spec.jVar
        · subst hyj; simp [updateEnv, hyd]
        · by_cases hym : y = spec.mVar
          · subst hym; simp [updateEnv, hyd, hyj]
          · simp [updateEnv, hyd, hyj, hym]
    refine ⟨?_, ?_, rfl, fun ρ L _ => ?_⟩
    · rw [hswapD]
      exact sameArithShapeEnv_substNum2_env hmj hm_ne_jVar (spec.sel r)
        (updateEnv NumTerm.var spec.dVar sd)
        (by simp [updateEnv, hm_ne_dVar]) (by simp [updateEnv, hj_ne_dVar])
    · refine ⟨fun _ _ _ => by simp [evalSub, updateEnv], fun sd' => ?_⟩
      have hswapD' : updateEnv (updateEnv sMJ spec.dVar sd) (bfvDTap spec r) sd' =
          updateEnv (updateEnv (updateEnv (updateEnv NumTerm.var spec.dVar sd) (bfvDTap spec r) sd')
            spec.mVar (.var m)) spec.jVar (.var j) := by
        have hmv_d' : spec.mVar ≠ bfvDTap spec r := by dsimp only [bfvDTap]; omega
        have hjv_d' : spec.jVar ≠ bfvDTap spec r := by dsimp only [bfvDTap]; omega
        funext y; dsimp only [sMJ]
        by_cases hyd' : y = bfvDTap spec r
        · subst hyd'; simp [updateEnv, Ne.symm hjv_d', Ne.symm hmv_d']
        · by_cases hyd : y = spec.dVar
          · subst hyd; simp [updateEnv, hyd', Ne.symm hjd, Ne.symm hmd]
          · by_cases hyj : y = spec.jVar
            · subst hyj; simp [updateEnv, hyd', hyd]
            · by_cases hym : y = spec.mVar
              · subst hym; simp [updateEnv, hyd', hyd, hyj]
              · simp [updateEnv, hyd', hyd, hyj, hym]
      change SameArithShapeEnv A
        (updateEnv (updateEnv sMJ spec.dVar sd) (bfvDTap spec r) sd')
        (updateEnv (updateEnv NumTerm.var spec.dVar sd) (bfvDTap spec r) sd')
        ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r)))
        (bfvSubMJ spec m j ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r))))
      rw [hswapD']
      exact sameArithShapeEnv_substNum2_env hmj hm_ne_jVar
        ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r)))
        (updateEnv (updateEnv NumTerm.var spec.dVar sd) (bfvDTap spec r) sd')
        (by simp [updateEnv, hm_ne_d', hm_ne_dVar])
        (by simp [updateEnv, hj_ne_d', hj_ne_dVar])
    · have hw_d := evalSub_upd3_fresh spec.mVar spec.jVar spec.dVar (t := spec.wTerm)
        (by omega) (by omega) (by omega) (.var m) (.var j) sd ρ L
      have hw_r := evalSub_upd1_fresh spec.dVar (t := spec.wTerm) (by omega) sd ρ L
      have hm_d : updateEnv sMJ spec.dVar sd spec.mVar = .var m := by
        rw [updateEnv_ne _ _ hmd]; exact hsMJ_m
      have hm_r : updateEnv NumTerm.var spec.dVar sd m = .var m := updateEnv_ne _ _ hm_ne_dVar
      dsimp only [evalSub, NumTerm.evalLen] at hw_d hw_r ⊢
      rw [hm_d, hm_r, hw_d, hw_r]; simp [updateEnv]
  dsimp only [bfvNodeForm, bfvNodeMJ, bfvGateForm]
  exact sameArithShapeEnv_propSchema A sMJ NumTerm.var _ _ (fun k =>
    match k with
    | 0 => sameArithShapeEnv_substNum2_env hmj hm_ne_jVar spec.g0 NumTerm.var rfl rfl
    | 1 => sameArithShapeEnv_substNum2_env hmj hm_ne_jVar spec.g1 NumTerm.var rfl rfl
    | 2 => sameArithShapeEnv_substNum2_env hmj hm_ne_jVar spec.g2 NumTerm.var rfl rfl
    | 3 => htap 0 | 4 => htap 1 | 5 => htap 2 | 6 => htap 3
    | 7 => htap 4 | 8 => htap 5 | 9 => htap 6
    | _ + 10 => by
        dsimp only [v0EnvOf, List.getD, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none]
        rfl) bfvGateSchema

private theorem bfvClauseMJ_shape (spec : BFVSpec) {A : List SigmaB0Form} (U m j : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    SameArithShapeEnv A
      (updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j))
      NumTerm.var (bfvClause spec U) (bfvClauseMJ spec U m j) := by
  have hbp := bfvBMax_props spec
  have hmj := spec.vars_distinct.1; have haF := spec.aTerm_fresh; have hwF := spec.wTerm_fresh
  have hm_ne_jVar : m ≠ spec.jVar := by omega
  let sMJ := updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j)
  have ha_eq : ∀ ρ L, evalSub sMJ ρ L spec.aTerm = spec.aTerm.evalLen ρ L := fun ρ L =>
    evalSub_upd2_fresh spec.mVar spec.jVar (by omega) (by omega) (.var m) (.var j) ρ L
  have hw_eq : ∀ ρ L, evalSub sMJ ρ L spec.wTerm = spec.wTerm.evalLen ρ L := fun ρ L =>
    evalSub_upd2_fresh spec.mVar spec.jVar (by omega) (by omega) (.var m) (.var j) ρ L
  have hsMJ_m : updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j) spec.mVar =
      .var m := by rw [updateEnv_ne _ _ hmj, updateEnv_same]
  have hsMJ_j : updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j) spec.jVar =
      .var j := updateEnv_same _ _ _
  have hidx : ∀ ρ L, evalSub sMJ ρ L (bfvCellIdx spec spec.mVar spec.jVar) =
      evalSub NumTerm.var ρ L (bfvCellIdx spec m j) := fun ρ L => by
    have hw := hw_eq ρ L
    dsimp only [bfvCellIdx, evalSub, NumTerm.evalLen, sMJ] at hw ⊢
    rw [hsMJ_m, hsMJ_j, hw]; rfl
  have hnode := bfvNodeMJ_shape spec (A := A) U m j hm hj
  have hmem : SameArithShapeEnv A sMJ NumTerm.var
      (.mem (bfvCellIdx spec spec.mVar spec.jVar) U) (.mem (bfvCellIdx spec m j) U) :=
    ⟨rfl, fun ρ L _ => hidx ρ L⟩
  have hleaf : SameArithShapeEnv A sMJ NumTerm.var spec.leaf (bfvSubMJ spec m j spec.leaf) :=
    sameArithShapeEnv_substNum2_env hmj hm_ne_jVar spec.leaf NumTerm.var rfl rfl
  exact ⟨⟨fun ρ L _ => by
      have ha := ha_eq ρ L
      dsimp only [evalSub, NumTerm.evalLen, sMJ] at ha ⊢; rw [hsMJ_m, ha]; rfl,
    ⟨⟨hmem, hleaf⟩, ⟨hleaf, hmem⟩⟩⟩,
    ⟨⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen, sMJ]; rw [hsMJ_m]; rfl,
      fun ρ L _ => by
        have ha := ha_eq ρ L
        dsimp only [evalSub, NumTerm.evalLen, sMJ] at ha ⊢; rw [hsMJ_m, ha]; rfl⟩,
     ⟨⟨hmem, hnode⟩, ⟨hnode, hmem⟩⟩⟩⟩

private theorem bfvClauseM_to_MJ (spec : BFVSpec) {A : List SigmaB0Form} (U m j : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    SameArithShapeEnv A (updateEnv NumTerm.var spec.jVar (.var j)) NumTerm.var
      ((bfvClause spec U).substNum spec.mVar (.var m)) (bfvClauseMJ spec U m j) := by
  have hbp := bfvBMax_props spec; have hmj := spec.vars_distinct.1
  have hm_ne_jVar : m ≠ spec.jVar := by omega
  have h1 : SameArithShapeEnv A
      (updateEnv (updateEnv NumTerm.var spec.jVar (.var j)) spec.mVar (.var m))
      (updateEnv NumTerm.var spec.jVar (.var j))
      (bfvClause spec U) ((bfvClause spec U).substNum spec.mVar (.var m)) :=
    sameArithShapeEnv_substNum_env spec.mVar m (bfvClause spec U)
      (updateEnv NumTerm.var spec.jVar (.var j)) (by simp [updateEnv, hm_ne_jVar])
  rw [updateEnv_swap NumTerm.var (Ne.symm hmj)] at h1
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1) (bfvClauseMJ_shape spec U m j hm hj)

private theorem bfvPref_renameStr (spec : BFVSpec) (Y U x : Nat) (hY : spec.hasStrVar Y = false) :
    sigmaB0RenameStr Y U (bfvPref spec Y (.var x)) = bfvPref spec U (.var x) := by
  have hren := sigmaB0RenameStr_bfvForm spec Y U hY
  dsimp only [bfvForm, SigmaB0Form.imp, sigmaB0RenameStr] at hren
  injection hren with _ _ hren1; injection hren1 with _ _ hren2
  dsimp only [BFVSpec.hasStrVar] at hY; simp only [Bool.or_eq_false_iff] at hY
  have ha := hY.1.1.1.1.1.1; have hw := hY.1.1.1.1.1.2
  dsimp only [numTermRenameStr] at hren2
  rw [numTermRenameStr_unused Y U spec.aTerm ha] at hren2
  dsimp only [bfvPref, bfvTwoA, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr]
  rw [numTermRenameStr_unused Y U spec.aTerm ha, numTermRenameStr_unused Y U spec.wTerm hw, hren2]
  rfl

private theorem bfvPref_shape (spec : BFVSpec) (U x : Nat) (hx : bfvBMax spec < x) (t : NumTerm)
    (ht : ∀ sm sj ρ L,
      evalSub (updateEnv (updateEnv NumTerm.var spec.mVar sm) spec.jVar sj) ρ L t = t.evalLen ρ L) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x t) NumTerm.var
      (bfvPref spec U (.var x)) (bfvPref spec U t) := by
  have hbp := bfvBMax_props spec
  have hmj := spec.vars_distinct.1; have haF := spec.aTerm_fresh; have hwF := spec.wTerm_fresh
  have htwoA_m : (bfvTwoA spec).maxVar = spec.aTerm.maxVar := by dsimp only [bfvTwoA, NumTerm.maxVar]; omega
  refine ⟨fun ρ L _ => evalSub_upd1_fresh x (by rw [htwoA_m]; omega) t ρ L,
    fun sm => ⟨fun ρ L _ => by
        rw [evalSub_upd2_fresh x spec.mVar (by omega) (by omega) t sm ρ L,
            evalSub_upd1_fresh spec.mVar (by omega) sm ρ L],
      fun sj => ⟨?_, ?_⟩⟩⟩
  · intro ρ L _
    have ha1 := evalSub_upd3_fresh x spec.mVar spec.jVar (t := bfvTwoA spec)
      (by rw [htwoA_m]; omega) (by rw [htwoA_m]; omega) (by rw [htwoA_m]; omega) t sm sj ρ L
    have ha2 := evalSub_upd2_fresh spec.mVar spec.jVar (t := bfvTwoA spec)
      (by rw [htwoA_m]; omega) (by rw [htwoA_m]; omega) sm sj ρ L
    have hx1 : updateEnv (updateEnv (updateEnv NumTerm.var x t) spec.mVar sm) spec.jVar sj x = t := by
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]
    have hm1 : updateEnv (updateEnv (updateEnv NumTerm.var x t) spec.mVar sm) spec.jVar sj spec.mVar = sm := by
      rw [updateEnv_ne _ _ hmj, updateEnv_same]
    have hm2 : updateEnv (updateEnv NumTerm.var spec.mVar sm) spec.jVar sj spec.mVar = sm := by
      rw [updateEnv_ne _ _ hmj, updateEnv_same]
    have ht2 := ht sm sj ρ L
    dsimp only [evalSub, NumTerm.evalLen] at ha1 ha2 ht2 ⊢
    rw [ha1, ha2, hx1, hm1, hm2, ht2]
  · exact sameArithShapeEnv_self [] (bfvClause spec U) _ _ fun y hy _ _ _ => by
      have hy_b : y ≤ bfvBMax spec := Nat.le_trans hy (bfvClause_maxVar_le spec U)
      by_cases hyj : y = spec.jVar
      · subst hyj; simp [updateEnv]
      · by_cases hym : y = spec.mVar
        · subst hym; simp [updateEnv, hyj]
        · rw [updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym, updateEnv_ne _ _ (by omega : y ≠ x),
              updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym]

private theorem bfvPref_hasStrVar (spec : BFVSpec) (U V x : Nat)
    (hV : spec.hasStrVar V = false) (hne : U ≠ V) :
    (bfvPref spec U (.var x)).hasStrVar V = false := by
  have hbfv := bfvForm_hasStrVar spec U V hV hne
  dsimp only [bfvForm, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar] at hbfv
  simp only [Bool.or_eq_false_iff] at hbfv
  dsimp only [bfvPref, bfvClause, bfvCellIdx, bfvTwoA, SigmaB0Form.imp,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hbfv.1, hbfv.2.1, hbfv.2.2]

private def bfvIntroPref (spec : BFVSpec) (Γ₀ : List SigmaB0Form) (U : Nat) (kTerm : NumTerm)
    (hk_eval : ∀ sm sj ρ L,
      evalSub (updateEnv (updateEnv NumTerm.var spec.mVar sm) spec.jVar sj) ρ L kTerm =
        kTerm.evalLen ρ L)
    (hbody : ∀ m j : Nat, bfvBMax spec < m → m < j →
      V0ExtProof (.le (bfvTwoA spec) (.add (.var m) kTerm) :: .lt (.var j) spec.wTerm ::
          .lt (.var m) (bfvTwoA spec) :: Γ₀) [bfvClauseMJ spec U m j]) :
    V0ExtProof Γ₀ [bfvPref spec U kTerm] := by
  have hbp := bfvBMax_props spec
  have hmj := spec.vars_distinct.1; have haF := spec.aTerm_fresh; have hwF := spec.wTerm_fresh
  have htwoA_m : (bfvTwoA spec).maxVar = spec.aTerm.maxVar := by dsimp only [bfvTwoA, NumTerm.maxVar]; omega
  let guardB := SigmaB0Form.eq (.var (bfvBMax spec)) (.var (bfvBMax spec))
  refine v0Cut1 guardB
    (v0W (v0ArithTrue guardB rfl fun _ _ => by simp [satArithAtom, guardB]) (by v0mem) (by v0mem)) ?_
  let bodyM (m : Nat) : SigmaB0Form :=
    .bAll spec.jVar spec.wTerm (.imp (.le (bfvTwoA spec) (.add (.var m) kTerm))
      ((bfvClause spec U).substNum spec.mVar (.var m)))
  exact v0BAllIntro spec.mVar (bfvTwoA spec) _ bodyM
    (fun m hm => by
      have hg := lt_of_bQuant_fresh hm
      have hm_b : bfvBMax spec < m := by
        dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg; omega
      have hm_j : m ≠ spec.jVar := by omega
      refine ⟨fun ρ L _ => evalSub_upd1_fresh spec.mVar (by omega) (.var m) ρ L,
        fun sj => ⟨fun ρ L _ => ?_, ?_⟩⟩
      · have ha1 := evalSub_upd2_fresh spec.mVar spec.jVar (t := bfvTwoA spec)
          (by rw [htwoA_m]; omega) (by rw [htwoA_m]; omega) (.var m) sj ρ L
        have ha2 := evalSub_upd1_fresh spec.jVar (t := bfvTwoA spec) (by rw [htwoA_m]; omega) sj ρ L
        have hk1 := hk_eval (.var m) sj ρ L
        have hk2' : evalSub (updateEnv NumTerm.var spec.jVar sj) ρ L kTerm = kTerm.evalLen ρ L := by
          rw [← hk_eval (.var spec.mVar) sj ρ L]; congr 1; funext z
          by_cases hz : z = spec.jVar
          · subst hz; simp [updateEnv]
          · by_cases hzm : z = spec.mVar <;> simp [updateEnv, hz, hzm]
        dsimp only [evalSub, NumTerm.evalLen] at ha1 ha2 hk1 hk2' ⊢
        rw [ha1, ha2, hk1, hk2', updateEnv_ne _ _ hmj, updateEnv_same, updateEnv_ne _ _ hm_j]
      · rw [updateEnv_swap NumTerm.var hmj]
        exact sameArithShapeEnv_substNum_env spec.mVar m (bfvClause spec U)
          (updateEnv NumTerm.var spec.jVar sj) (by simp [updateEnv, hm_j]))
    (fun m hm => by
      have hg := lt_of_bQuant_fresh hm
      have hm_b : bfvBMax spec < m := by
        dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg; omega
      have hm_j : m ≠ spec.jVar := by omega
      exact v0BAllIntro spec.jVar spec.wTerm _
        (fun j => .imp (.le (bfvTwoA spec) (.add (.var m) kTerm)) (bfvClauseMJ spec U m j))
        (fun j hj => by
          have hgj := lt_of_bQuant_fresh hj
          have hj_m : m < j := by
            dsimp only [listMaxVar, SigmaB0Form.maxVar, NumTerm.maxVar] at hgj; omega
          refine ⟨fun ρ L _ => ?_, bfvClauseM_to_MJ spec U m j hm_b (Nat.lt_trans hm_b hj_m)⟩
          have ha2 := evalSub_upd1_fresh spec.jVar (t := bfvTwoA spec) (by rw [htwoA_m]; omega) (.var j) ρ L
          have hk2' : evalSub (updateEnv NumTerm.var spec.jVar (.var j)) ρ L kTerm = kTerm.evalLen ρ L := by
            rw [← hk_eval (.var spec.mVar) (.var j) ρ L]; congr 1; funext z
            by_cases hz : z = spec.jVar
            · subst hz; simp [updateEnv]
            · by_cases hzm : z = spec.mVar <;> simp [updateEnv, hz, hzm]
          dsimp only [evalSub, NumTerm.evalLen] at ha2 hk2' ⊢
          rw [ha2, hk2', updateEnv_ne _ _ hm_j]; rfl)
        (fun j hj => by
          have hgj := lt_of_bQuant_fresh hj
          have hj_m : m < j := by
            dsimp only [listMaxVar, SigmaB0Form.maxVar, NumTerm.maxVar] at hgj; omega
          exact v0ImpR _ _ (v0W (hbody m j hm_b hj_m) (by v0mem) (by v0mem))))

private def bfvUsePref (spec : BFVSpec) (U : Nat) (kTerm : NumTerm)
    (hk_eval : ∀ sm sj ρ L,
      evalSub (updateEnv (updateEnv NumTerm.var spec.mVar sm) spec.jVar sj) ρ L kTerm =
        kTerm.evalLen ρ L)
    (m j : Nat) (hm_b : bfvBMax spec < m) (hj_b : bfvBMax spec < j) :
    V0ExtProof [bfvPref spec U kTerm, .lt (.var m) (bfvTwoA spec), .lt (.var j) spec.wTerm,
      .le (bfvTwoA spec) (.add (.var m) kTerm)] [bfvClauseMJ spec U m j] := by
  have hbp := bfvBMax_props spec
  have hmj := spec.vars_distinct.1; have haF := spec.aTerm_fresh; have hwF := spec.wTerm_fresh
  have htwoA_m : (bfvTwoA spec).maxVar = spec.aTerm.maxVar := by dsimp only [bfvTwoA, NumTerm.maxVar]; omega
  have hm_j : m ≠ spec.jVar := by omega
  let stepM : SigmaB0Form :=
    .bAll spec.jVar spec.wTerm (.imp (.le (bfvTwoA spec) (.add (.var m) kTerm))
      ((bfvClause spec U).substNum spec.mVar (.var m)))
  refine v0BAllUse spec.mVar (bfvTwoA spec) (.var m) _ stepM
    ⟨fun ρ L _ => evalSub_upd1_fresh spec.mVar (by omega) (.var m) ρ L,
      fun sj => ⟨fun ρ L _ => by
        have ha1 := evalSub_upd2_fresh spec.mVar spec.jVar (t := bfvTwoA spec)
          (by rw [htwoA_m]; omega) (by rw [htwoA_m]; omega) (.var m) sj ρ L
        have ha2 := evalSub_upd1_fresh spec.jVar (t := bfvTwoA spec) (by rw [htwoA_m]; omega) sj ρ L
        have hk1 := hk_eval (.var m) sj ρ L
        have hk2' : evalSub (updateEnv NumTerm.var spec.jVar sj) ρ L kTerm = kTerm.evalLen ρ L := by
          rw [← hk_eval (.var spec.mVar) sj ρ L]; congr 1; funext z
          by_cases hz : z = spec.jVar
          · subst hz; simp [updateEnv]
          · by_cases hzm : z = spec.mVar <;> simp [updateEnv, hz, hzm]
        dsimp only [evalSub, NumTerm.evalLen] at ha1 ha2 hk1 hk2' ⊢
        rw [ha1, ha2, hk1, hk2', updateEnv_ne _ _ hmj, updateEnv_same, updateEnv_ne _ _ hm_j],
      by
        rw [updateEnv_swap NumTerm.var hmj]
        exact sameArithShapeEnv_substNum_env spec.mVar m (bfvClause spec U)
          (updateEnv NumTerm.var spec.jVar sj) (by simp [updateEnv, hm_j])⟩⟩
    (v0W (.ax (.lt (.var m) (bfvTwoA spec))) (by v0mem) (by v0mem)) ?_
  refine v0BAllUse spec.jVar spec.wTerm (.var j) _
    (.imp (.le (bfvTwoA spec) (.add (.var m) kTerm)) (bfvClauseMJ spec U m j))
    ⟨fun ρ L _ => by
        have ha2 := evalSub_upd1_fresh spec.jVar (t := bfvTwoA spec) (by rw [htwoA_m]; omega) (.var j) ρ L
        have hk2' : evalSub (updateEnv NumTerm.var spec.jVar (.var j)) ρ L kTerm = kTerm.evalLen ρ L := by
          rw [← hk_eval (.var spec.mVar) (.var j) ρ L]; congr 1; funext z
          by_cases hz : z = spec.jVar
          · subst hz; simp [updateEnv]
          · by_cases hzm : z = spec.mVar <;> simp [updateEnv, hz, hzm]
        dsimp only [evalSub, NumTerm.evalLen] at ha2 hk2' ⊢
        rw [ha2, hk2', updateEnv_ne _ _ hm_j]; rfl,
      bfvClauseM_to_MJ spec U m j hm_b hj_b⟩
    (v0W (.ax (.lt (.var j) spec.wTerm)) (by v0mem) (by v0mem)) ?_
  exact v0ImpElim _ _ (v0W (.ax _) (by v0mem) (by v0mem))
    (v0W (.ax (.le (bfvTwoA spec) (.add (.var m) kTerm))) (by v0mem) (by v0mem))

private abbrev bfvValRaw (spec : BFVSpec) (Z x : Nat) : SigmaB0Form :=
  .or (.and (.le (bfvTwoA spec) (.add (.var spec.mVar) (.var x)))
        (.mem (bfvCellIdx spec spec.mVar spec.jVar) Z))
    (.and (.eq (.add (.add (.var spec.mVar) (.var x)) .one) (bfvTwoA spec))
      (.or (.and (.le spec.aTerm (.var spec.mVar)) spec.leaf)
        (.and (.and (.lt .zero (.var spec.mVar)) (.lt (.var spec.mVar) spec.aTerm))
          (bfvNodeForm spec Z))))

private theorem bfvValRaw_maxVar_le (spec : BFVSpec) (Z x : Nat) :
    (bfvValRaw spec Z x).maxVar ≤ max (bfvBMax spec) x := by
  have hbp := bfvBMax_props spec
  have hl : spec.leaf.maxVar ≤ max (bfvBMax spec) x :=
    Nat.le_trans (by dsimp only [bfvBMax]; omega) (Nat.le_max_left _ _)
  have hn : (bfvNodeForm spec Z).maxVar ≤ max (bfvBMax spec) x :=
    Nat.le_trans (bfvNodeForm_maxVar_le spec Z) (Nat.le_max_left _ _)
  dsimp only [bfvValRaw, bfvCellIdx, bfvTwoA, SigmaB0Form.maxVar, NumTerm.maxVar]
  refine Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨?_, ?_⟩⟩⟩
  · exact Nat.max_le.mpr ⟨by omega, hl⟩
  · exact Nat.max_le.mpr ⟨by omega, hn⟩

private abbrev bfvValAt (spec : BFVSpec) (Z x m j : Nat) : SigmaB0Form :=
  .or (.and (.le (bfvTwoA spec) (.add (.var m) (.var x))) (.mem (bfvCellIdx spec m j) Z))
    (.and (.eq (.add (.add (.var m) (.var x)) .one) (bfvTwoA spec))
      (.or (.and (.le spec.aTerm (.var m)) (bfvSubMJ spec m j spec.leaf))
        (.and (.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm)) (bfvNodeMJ spec Z m j))))

private abbrev bfvPsiW (spec : BFVSpec) (Z x idxVar : Nat) : SigmaB0Form :=
  .bEx spec.mVar (bfvTwoA spec) (.bEx spec.jVar spec.wTerm
    (.and (.eq (.var idxVar) (bfvCellIdx spec spec.mVar spec.jVar)) (bfvValRaw spec Z x)))

private abbrev bfvDefW (spec : BFVSpec) (W Z x idxVar : Nat) : SigmaB0Form :=
  .bAll idxVar spec.lenTerm (.iff (.mem (.var idxVar) W) (bfvPsiW spec Z x idxVar))

private theorem bfvValRaw_to_at (spec : BFVSpec) {A : List SigmaB0Form} (Z x m j : Nat)
    (hx : bfvBMax spec < x) (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    SameArithShapeEnv A
      (updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j))
      NumTerm.var (bfvValRaw spec Z x) (bfvValAt spec Z x m j) := by
  have hbp := bfvBMax_props spec
  have hmj := spec.vars_distinct.1; have haF := spec.aTerm_fresh; have hwF := spec.wTerm_fresh
  have hm_j : m ≠ spec.jVar := by omega
  let sMJ := updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j)
  have ha_eq : ∀ ρ L, evalSub sMJ ρ L spec.aTerm = spec.aTerm.evalLen ρ L := fun ρ L =>
    evalSub_upd2_fresh spec.mVar spec.jVar (by omega) (by omega) (.var m) (.var j) ρ L
  have hw_eq : ∀ ρ L, evalSub sMJ ρ L spec.wTerm = spec.wTerm.evalLen ρ L := fun ρ L =>
    evalSub_upd2_fresh spec.mVar spec.jVar (by omega) (by omega) (.var m) (.var j) ρ L
  have hsMJ_m : updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j) spec.mVar =
      .var m := by rw [updateEnv_ne _ _ hmj, updateEnv_same]
  have hsMJ_j : updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j) spec.jVar =
      .var j := updateEnv_same _ _ _
  have hsMJ_x : updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j) x = .var x := by
    rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  exact ⟨⟨fun ρ L _ => by
      have ha := ha_eq ρ L
      dsimp only [bfvTwoA, evalSub, NumTerm.evalLen, sMJ] at ha ⊢
      rw [ha, hsMJ_m, hsMJ_x]; rfl,
    ⟨rfl, fun ρ L _ => by
      have hw := hw_eq ρ L
      dsimp only [bfvCellIdx, evalSub, NumTerm.evalLen, sMJ] at hw ⊢
      rw [hsMJ_m, hsMJ_j, hw]; rfl⟩⟩,
    ⟨fun ρ L _ => by
      have ha := ha_eq ρ L
      dsimp only [bfvTwoA, evalSub, NumTerm.evalLen, sMJ] at ha ⊢
      rw [ha, hsMJ_m, hsMJ_x]; rfl,
     ⟨⟨fun ρ L _ => by
         have ha := ha_eq ρ L
         dsimp only [evalSub, NumTerm.evalLen, sMJ] at ha ⊢; rw [ha, hsMJ_m]; rfl,
       sameArithShapeEnv_substNum2_env hmj hm_j spec.leaf NumTerm.var rfl rfl⟩,
      ⟨⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen, sMJ]; rw [hsMJ_m]; rfl,
        fun ρ L _ => by
          have ha := ha_eq ρ L
          dsimp only [evalSub, NumTerm.evalLen, sMJ] at ha ⊢; rw [ha, hsMJ_m]; rfl⟩,
       bfvNodeMJ_shape spec Z m j hm hj⟩⟩⟩⟩

private theorem bfvValM_to_at (spec : BFVSpec) {A : List SigmaB0Form} (Z x m j : Nat)
    (hx : bfvBMax spec < x) (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    SameArithShapeEnv A (updateEnv NumTerm.var spec.jVar (.var j)) NumTerm.var
      ((bfvValRaw spec Z x).substNum spec.mVar (.var m)) (bfvValAt spec Z x m j) := by
  have hbp := bfvBMax_props spec; have hmj := spec.vars_distinct.1
  have hm_j : m ≠ spec.jVar := by omega
  have h1 := sameArithShapeEnv_substNum_env (A := A) spec.mVar m (bfvValRaw spec Z x)
    (updateEnv NumTerm.var spec.jVar (.var j)) (by simp [updateEnv, hm_j])
  rw [updateEnv_swap NumTerm.var (Ne.symm hmj)] at h1
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1) (bfvValRaw_to_at spec Z x m j hx hm hj)

private def bfvVal_eq (spec : BFVSpec) (Z x m1 j1 m2 j2 : Nat)
    (hx : bfvBMax spec < x) (hm1 : bfvBMax spec < m1) (hj1 : bfvBMax spec < j1)
    (hm2 : bfvBMax spec < m2) (hj2 : bfvBMax spec < j2) :
    V0ExtProof [.eq (.var m1) (.var m2), .eq (.var j1) (.var j2), bfvValAt spec Z x m1 j1]
      [bfvValAt spec Z x m2 j2] := by
  let A := [SigmaB0Form.eq (.var m1) (.var m2), .eq (.var j1) (.var j2)]
  let s1 := updateEnv (updateEnv NumTerm.var spec.mVar (.var m1)) spec.jVar (.var j1)
  let s2 := updateEnv (updateEnv NumTerm.var spec.mVar (.var m2)) spec.jVar (.var j2)
  have hmid : SameArithShapeEnv A s1 s2 (bfvValRaw spec Z x) (bfvValRaw spec Z x) :=
    sameArithShapeEnv_self A (bfvValRaw spec Z x) s1 s2 fun y _ ρ L hA => by
      have he1 := of_decide_eq_true (hA _ List.mem_cons_self)
      have he2 := of_decide_eq_true (hA _ (List.mem_cons_of_mem _ List.mem_cons_self))
      dsimp only [satArithAtom, NumTerm.evalLen] at he1 he2
      dsimp only [s1, s2]
      by_cases hyj : y = spec.jVar
      · subst hyj; rw [updateEnv_same, updateEnv_same]; exact he2
      · by_cases hym : y = spec.mVar
        · subst hym; rw [updateEnv_ne _ _ hyj, updateEnv_ne _ _ hyj, updateEnv_same, updateEnv_same]
          exact he1
        · rw [updateEnv_ne _ _ hyj, updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym, updateEnv_ne _ _ hym]
  have hsh := sameArithShapeEnv_trans
    (sameArithShapeEnv_symm' _ _ _ _ (bfvValRaw_to_at spec (A := A) Z x m1 j1 hx hm1 hj1))
    (sameArithShapeEnv_trans hmid (bfvValRaw_to_at spec (A := A) Z x m2 j2 hx hm2 hj2))
  exact v0W (v0ShapeEqCond A (by dsimp only [A]; v0mem)
      (bfvValAt spec Z x m1 j1) (bfvValAt spec Z x m2 j2) hsh).1
    (by dsimp only [A]; v0mem) (by v0mem)

private def bfvWAt (spec : BFVSpec) (W Z x idxVar m j : Nat) (Γs : List SigmaB0Form)
    (hDefIn : bfvDefW spec W Z x idxVar ∈ Γs)
    (hx : bfvBMax spec < x) (hidx : x < idxVar)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    V0ExtProof (.lt (.var m) (bfvTwoA spec) :: .lt (.var j) spec.wTerm :: Γs)
      [(SigmaB0Form.mem (bfvCellIdx spec m j) W).iff (bfvValAt spec Z x m j)] := by
  have hbp := bfvBMax_props spec
  have hmj := spec.vars_distinct.1; have haF := spec.aTerm_fresh; have hwF := spec.wTerm_fresh
  have htwoA_m : (bfvTwoA spec).maxVar = spec.aTerm.maxVar := by dsimp only [bfvTwoA, NumTerm.maxVar]; omega
  let exForm : SigmaB0Form :=
    .bEx spec.mVar (bfvTwoA spec) (.bEx spec.jVar spec.wTerm
      (.and (.eq (bfvCellIdx spec m j) (bfvCellIdx spec spec.mVar spec.jVar)) (bfvValRaw spec Z x)))
  have hExMShape : ∀ m1 : Nat, bfvBMax spec < m1 →
      SameArithShapeEnv [] (updateEnv NumTerm.var spec.mVar (.var m1)) NumTerm.var
        (.bEx spec.jVar spec.wTerm
          (.and (.eq (bfvCellIdx spec m j) (bfvCellIdx spec spec.mVar spec.jVar)) (bfvValRaw spec Z x)))
        (.bEx spec.jVar spec.wTerm (.and (.eq (bfvCellIdx spec m j) (bfvCellIdx spec m1 spec.jVar))
          ((bfvValRaw spec Z x).substNum spec.mVar (.var m1)))) := fun m1 hm1 => by
    have hm1_j : m1 ≠ spec.jVar := by omega
    refine ⟨fun ρ L _ => evalSub_upd1_fresh spec.mVar (by omega) (.var m1) ρ L,
      fun sj => ⟨fun ρ L _ => ?_, ?_⟩⟩
    · have hw1 := evalSub_upd2_fresh spec.mVar spec.jVar (t := spec.wTerm)
        (by omega) (by omega) (.var m1) sj ρ L
      have hw2 := evalSub_upd1_fresh spec.jVar (t := spec.wTerm) (by omega) sj ρ L
      dsimp only [bfvCellIdx, evalSub, NumTerm.evalLen] at hw1 hw2 ⊢
      simp only [hw1, hw2, updateEnv_ne _ _ (by omega : m ≠ spec.jVar),
        updateEnv_ne _ _ (by omega : m ≠ spec.mVar),
        updateEnv_ne _ _ (by omega : j ≠ spec.jVar),
        updateEnv_ne _ _ (by omega : j ≠ spec.mVar),
        updateEnv_ne _ _ hmj, updateEnv_same, updateEnv_ne _ _ hm1_j]
    · rw [updateEnv_swap NumTerm.var hmj]
      exact sameArithShapeEnv_substNum_env spec.mVar m1 (bfvValRaw spec Z x)
        (updateEnv NumTerm.var spec.jVar sj) (by simp [updateEnv, hm1_j])
  have hDefCell : V0ExtProof (.lt (.var m) (bfvTwoA spec) :: .lt (.var j) spec.wTerm :: Γs)
      [(SigmaB0Form.mem (bfvCellIdx spec m j) W).iff exForm] := by
    have hshIdx : SameArithShapeEnv [] (updateEnv NumTerm.var idxVar (bfvCellIdx spec m j)) NumTerm.var
        (.iff (.mem (.var idxVar) W) (bfvPsiW spec Z x idxVar))
        (.iff (.mem (bfvCellIdx spec m j) W) exForm) := by
      have hmem : SameArithShapeEnv [] (updateEnv NumTerm.var idxVar (bfvCellIdx spec m j)) NumTerm.var
          (.mem (.var idxVar) W) (.mem (bfvCellIdx spec m j) W) :=
        ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv]⟩
      have hex : SameArithShapeEnv [] (updateEnv NumTerm.var idxVar (bfvCellIdx spec m j)) NumTerm.var
          (bfvPsiW spec Z x idxVar) exForm := by
        refine ⟨fun ρ L _ => evalSub_upd1_fresh idxVar (by rw [htwoA_m]; omega) (bfvCellIdx spec m j) ρ L,
          fun sm => ⟨fun ρ L _ => by
              rw [evalSub_upd2_fresh idxVar spec.mVar (by omega) (by omega) (bfvCellIdx spec m j) sm ρ L,
                  evalSub_upd1_fresh spec.mVar (by omega) sm ρ L],
            fun sj => ⟨fun ρ L _ => ?_, ?_⟩⟩⟩
        · have hw1 := evalSub_upd3_fresh idxVar spec.mVar spec.jVar (t := spec.wTerm)
            (by omega) (by omega) (by omega) (bfvCellIdx spec m j) sm sj ρ L
          have hw2 := evalSub_upd2_fresh spec.mVar spec.jVar (t := spec.wTerm)
            (by omega) (by omega) sm sj ρ L
          have hidx1 : updateEnv
              (updateEnv (updateEnv NumTerm.var idxVar (bfvCellIdx spec m j)) spec.mVar sm)
              spec.jVar sj idxVar = bfvCellIdx spec m j := by
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]
          dsimp only [bfvCellIdx, evalSub, NumTerm.evalLen] at hw1 hw2 ⊢
          simp only [hidx1, hw1, hw2, updateEnv_ne _ _ (by omega : m ≠ spec.jVar),
            updateEnv_ne _ _ (by omega : m ≠ spec.mVar),
            updateEnv_ne _ _ (by omega : j ≠ spec.jVar),
            updateEnv_ne _ _ (by omega : j ≠ spec.mVar),
            updateEnv_ne _ _ hmj, updateEnv_same, bfvCellIdx, NumTerm.evalLen]
        · exact sameArithShapeEnv_self [] (bfvValRaw spec Z x) _ _ fun y hy _ _ _ => by
            have hy_le : y ≤ max (bfvBMax spec) x := Nat.le_trans hy (bfvValRaw_maxVar_le spec Z x)
            have hy_lt : y < idxVar := by omega
            by_cases hyj : y = spec.jVar
            · subst hyj; simp [updateEnv]
            · by_cases hym : y = spec.mVar
              · subst hym; simp [updateEnv, hyj]
              · rw [updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym,
                    updateEnv_ne _ _ (Nat.ne_of_lt hy_lt),
                    updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym]
      exact ⟨⟨hmem, hex⟩, ⟨hex, hmem⟩⟩
    exact v0Cut1 (.lt (bfvCellIdx spec m j) spec.lenTerm)
      (v0W (v0_cellIdx_lt (.var m) (.var j) (bfvTwoA spec) spec.wTerm)
        (by v0mem) (by dsimp only [BFVSpec.lenTerm]; v0mem))
      (v0W (Γ := bfvDefW spec W Z x idxVar :: [.lt (bfvCellIdx spec m j) spec.lenTerm])
        (Δ := [(SigmaB0Form.mem (bfvCellIdx spec m j) W).iff exForm])
        (v0BAllUse idxVar spec.lenTerm (bfvCellIdx spec m j) _
          (.iff (.mem (bfvCellIdx spec m j) W) exForm) hshIdx
          (v0W (.ax (.lt (bfvCellIdx spec m j) spec.lenTerm)) (by v0mem) (by v0mem))
          (v0W (.ax (.iff (.mem (bfvCellIdx spec m j) W) exForm)) (by v0mem) (by v0mem)))
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hrest
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hDefIn))
          · rcases List.mem_singleton.mp hrest with rfl; exact List.mem_cons_self)
        (by v0mem))
  have hexIff : V0ExtProof [.lt (.var m) (bfvTwoA spec), .lt (.var j) spec.wTerm]
      [exForm.iff (bfvValAt spec Z x m j)] := by
    let guardB := SigmaB0Form.eq (.var (bfvBMax spec)) (.var (bfvBMax spec))
    refine v0Cut1 guardB
      (v0W (v0ArithTrue guardB rfl fun _ _ => by simp [satArithAtom, guardB]) (by v0mem) (by v0mem)) ?_
    refine .andR _ _ (v0ImpR _ _ ?_) (v0ImpR _ _ ?_)
    · refine v0BExElim spec.mVar (bfvTwoA spec) _
        (fun m1 => .bEx spec.jVar spec.wTerm
          (.and (.eq (bfvCellIdx spec m j) (bfvCellIdx spec m1 spec.jVar))
            ((bfvValRaw spec Z x).substNum spec.mVar (.var m1))))
        (fun m1 hm1 => by
          have hg := lt_of_bQuant_fresh hm1
          exact hExMShape m1 (by
            dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg; omega))
        (fun m1 hm1 => by
          have hg := lt_of_bQuant_fresh hm1
          have hm1_b : bfvBMax spec < m1 := by
            dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg; omega
          exact v0SwapL _ _ (v0BExElim
            (Γ := .lt (.var m1) (bfvTwoA spec) :: guardB ::
              [.lt (.var m) (bfvTwoA spec), .lt (.var j) spec.wTerm])
            (Δ := [bfvValAt spec Z x m j])
            spec.jVar spec.wTerm
            (.and (.eq (bfvCellIdx spec m j) (bfvCellIdx spec m1 spec.jVar))
              ((bfvValRaw spec Z x).substNum spec.mVar (.var m1)))
            (fun j1 => .and (.eq (bfvCellIdx spec m j) (bfvCellIdx spec m1 j1)) (bfvValAt spec Z x m1 j1))
            (fun j1 hj1 => by
              have hgj := lt_of_bQuant_fresh hj1
              have hj1_b : bfvBMax spec < j1 := by
                dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hgj; omega
              refine ⟨fun ρ L _ => ?_, bfvValM_to_at spec Z x m1 j1 hx hm1_b hj1_b⟩
              have hw1 := evalSub_upd1_fresh spec.jVar (t := spec.wTerm) (by omega) (.var j1) ρ L
              dsimp only [bfvCellIdx, evalSub, NumTerm.evalLen] at hw1 ⊢
              rw [hw1, updateEnv_ne _ _ (by omega : m ≠ spec.jVar),
                  updateEnv_ne _ _ (by omega : j ≠ spec.jVar),
                  updateEnv_ne _ _ (by omega : m1 ≠ spec.jVar), updateEnv_same]; rfl)
            (fun j1 hj1 => by
              have hgj := lt_of_bQuant_fresh hj1
              have hj1_b : bfvBMax spec < j1 := by
                dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hgj; omega
              exact v0SwapL _ _ (v0AndL _ _
                (v0Cut1 (.and (.eq (.var m) (.var m1)) (.eq (.var j) (.var j1)))
                  (v0W (v0_divMod_unique (.var m) (.var j) (.var m1) (.var j1) spec.wTerm)
                    (by v0mem) (by v0mem))
                  (v0AndL _ _
                    (v0Cut1 (.eq (.var m1) (.var m))
                      (v0Arith1 (.eq (.var m) (.var m1)) (.eq (.var m1) (.var m)) rfl rfl
                        fun ρ L h => by dsimp only [satArithAtomP] at h ⊢; exact h.symm)
                      (v0Cut1 (.eq (.var j1) (.var j))
                        (v0Arith1 (.eq (.var j) (.var j1)) (.eq (.var j1) (.var j)) rfl rfl
                          fun ρ L h => by dsimp only [satArithAtomP] at h ⊢; exact h.symm)
                        (v0W (bfvVal_eq spec Z x m1 j1 m j hx hm1_b hj1_b hm hj)
                          (by v0mem) (by v0mem))))))))))
    · refine v0BExWit spec.mVar (bfvTwoA spec) (.var m) _
        (.bEx spec.jVar spec.wTerm
          (.and (.eq (bfvCellIdx spec m j) (bfvCellIdx spec m spec.jVar))
            ((bfvValRaw spec Z x).substNum spec.mVar (.var m))))
        (hExMShape m hm)
        (v0W (.ax (.lt (.var m) (bfvTwoA spec))) (by v0mem) (by v0mem)) ?_
      exact v0BExWit spec.jVar spec.wTerm (.var j) _
        (.and (.eq (bfvCellIdx spec m j) (bfvCellIdx spec m j)) (bfvValAt spec Z x m j))
        ⟨fun ρ L _ => by
          have hw1 := evalSub_upd1_fresh spec.jVar (t := spec.wTerm) (by omega) (.var j) ρ L
          dsimp only [bfvCellIdx, evalSub, NumTerm.evalLen] at hw1 ⊢
          rw [hw1, updateEnv_ne _ _ (by omega : m ≠ spec.jVar),
              updateEnv_ne _ _ (by omega : j ≠ spec.jVar), updateEnv_same]; rfl,
         bfvValM_to_at spec Z x m j hx hm hj⟩
        (v0W (.ax (.lt (.var j) spec.wTerm)) (by v0mem) (by v0mem))
        (.andR _ _
          (v0W (v0ArithTrue (.eq (bfvCellIdx spec m j) (bfvCellIdx spec m j)) rfl
            fun _ _ => by simp [satArithAtom]) (by v0mem) (by v0mem))
          (v0W (.ax (bfvValAt spec Z x m j)) (by v0mem) (by v0mem)))
  exact v0Cut1 _ hDefCell
    (v0Cut1 _ (v0W hexIff (by v0mem) (by v0mem))
      (v0W (buildV0ExtTT (v0EnvOf [.mem (bfvCellIdx spec m j) W, exForm, bfvValAt spec Z x m j]) 3
        [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] rfl)
        (by v0mem) (by v0mem)))

private def bfvAgreeOld (spec : BFVSpec) (W Z x idxVar m j : Nat) (Γs : List SigmaB0Form)
    (hDefIn : bfvDefW spec W Z x idxVar ∈ Γs)
    (hx : bfvBMax spec < x) (hidx : x < idxVar)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    V0ExtProof (.le (bfvTwoA spec) (.add (.var m) (.var x)) :: .lt (.var m) (bfvTwoA spec) ::
        .lt (.var j) spec.wTerm :: Γs)
      [(SigmaB0Form.mem (bfvCellIdx spec m j) W).iff (.mem (bfvCellIdx spec m j) Z)] :=
  v0Cut1 _ (v0W (bfvWAt spec W Z x idxVar m j Γs hDefIn hx hidx hm hj) (by v0mem) (by v0mem))
    (v0Cut1 (.neg (.eq (.add (.add (.var m) (.var x)) .one) (bfvTwoA spec)))
      (.negR _ (v0ArithBot2 (.le (bfvTwoA spec) (.add (.var m) (.var x)))
        (.eq (.add (.add (.var m) (.var x)) .one) (bfvTwoA spec)) rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega))
      (v0W (buildV0ExtTT
        (v0EnvOf [.mem (bfvCellIdx spec m j) W, .le (bfvTwoA spec) (.add (.var m) (.var x)),
          .mem (bfvCellIdx spec m j) Z, .eq (.add (.add (.var m) (.var x)) .one) (bfvTwoA spec),
          .or (.and (.le spec.aTerm (.var m)) (bfvSubMJ spec m j spec.leaf))
            (.and (.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm)) (bfvNodeMJ spec Z m j))]) 5
        [.iff (.atom 0) (.or (.and (.atom 1) (.atom 2)) (.and (.atom 3) (.atom 4))),
         .atom 1, .neg (.atom 3)]
        [.iff (.atom 0) (.atom 2)] rfl) (by v0mem) (by v0mem)))

private def bfvAgreeChild (spec : BFVSpec) (W Z x idxVar m d : Nat) (Γs : List SigmaB0Form)
    (hDefIn : bfvDefW spec W Z x idxVar ∈ Γs)
    (hx : bfvBMax spec < x) (hidx : x < idxVar)
    (hm : bfvBMax spec < m) (hd : bfvBMax spec < d) :
    V0ExtProof (.lt (.var d) (bfvTwoW spec) :: .lt .zero (.var m) :: .lt (.var m) spec.aTerm ::
        .le (bfvTwoA spec) (.add (.var m) (.add (.var x) .one)) :: Γs)
      [(SigmaB0Form.mem (.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var d)) W).iff
       (.mem (.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var d)) Z)] := by
  have hbp := bfvBMax_props spec
  let cTerm := NumTerm.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var d)
  have hViaCell : ∀ (tM : NumTerm) (j2 : Nat), bfvBMax spec < j2 → (tM.maxVar ≤ m) →
      V0ExtProof [.lt (.var d) (bfvTwoW spec), .lt .zero (.var m), .lt (.var m) spec.aTerm,
        .le (bfvTwoA spec) (.add (.var m) (.add (.var x) .one)), .lt (.var j2) spec.wTerm,
        .eq cTerm (.add (.mul tM spec.wTerm) (.var j2))]
        [.and (.lt tM (bfvTwoA spec)) (.le (bfvTwoA spec) (.add tM (.var x)))] →
      V0ExtProof (.lt (.var j2) spec.wTerm :: .eq cTerm (.add (.mul tM spec.wTerm) (.var j2)) ::
        .lt (.var d) (bfvTwoW spec) :: .lt .zero (.var m) :: .lt (.var m) spec.aTerm ::
        .le (bfvTwoA spec) (.add (.var m) (.add (.var x) .one)) :: Γs)
        [(SigmaB0Form.mem cTerm W).iff (.mem cTerm Z)] := by
    intro tM j2 hj2 htM hBnd
    let uVar := max (bfvBMax spec) (max m (max d j2)) + 1
    have hexM2 : V0ExtProof [.lt tM (bfvTwoA spec)] [.bEx uVar (bfvTwoA spec) (.eq (.var uVar) tM)] :=
      v0BExWit uVar (bfvTwoA spec) tM _ (.eq tM tM)
        (fun ρ L _ => by
          have ht1 := evalSub_upd1_fresh uVar (t := tM) (by dsimp only [uVar]; omega) tM ρ L
          dsimp only [evalSub, NumTerm.evalLen] at ht1 ⊢
          rw [updateEnv_same, ht1])
        (v0W (.ax (.lt tM (bfvTwoA spec))) (by v0mem) (by v0mem))
        (v0W (v0ArithTrue (.eq tM tM) rfl fun _ _ => by simp [satArithAtom]) (by v0mem) (by v0mem))
    refine v0Cut1 (.and (.lt tM (bfvTwoA spec)) (.le (bfvTwoA spec) (.add tM (.var x))))
      (v0W hBnd (by v0mem) (by v0mem)) (v0AndL _ _ ?_)
    refine v0Cut1 (.bEx uVar (bfvTwoA spec) (.eq (.var uVar) tM))
      (v0W hexM2 (by v0mem) (by v0mem)) ?_
    refine v0BExElim uVar (bfvTwoA spec) _ (fun m2 => .eq (.var m2) tM)
      (fun m2 _ => fun ρ L _ => by
        have ht1 := evalSub_upd1_fresh uVar (t := tM) (by dsimp only [uVar]; omega) (.var m2) ρ L
        dsimp only [evalSub, NumTerm.evalLen] at ht1 ⊢
        rw [updateEnv_same, ht1]; rfl)
      (fun m2 hm2 => by
        have hg := lt_of_bQuant_fresh hm2
        have hm2_b : bfvBMax spec < m2 := by
          dsimp only [listMaxVar, SigmaB0Form.maxVar, NumTerm.maxVar] at hg; omega
        exact v0Cut1 (.lt (.var m2) (bfvTwoA spec))
          (v0Arith2 (.eq (.var m2) tM) (.lt tM (bfvTwoA spec))
            (.lt (.var m2) (bfvTwoA spec)) rfl rfl rfl fun ρ L h1 h2 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (v0Cut1 (.le (bfvTwoA spec) (.add (.var m2) (.var x)))
            (v0Arith2 (.eq (.var m2) tM) (.le (bfvTwoA spec) (.add tM (.var x)))
              (.le (bfvTwoA spec) (.add (.var m2) (.var x))) rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (v0Cut1 (.eq cTerm (bfvCellIdx spec m2 j2))
            (v0Arith2 (.eq cTerm (.add (.mul tM spec.wTerm) (.var j2))) (.eq (.var m2) tM)
              (.eq cTerm (bfvCellIdx spec m2 j2)) rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [bfvCellIdx, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                rw [h1, h2])
            (v0Cut1 _ (v0W (v0_memCong_iff cTerm (bfvCellIdx spec m2 j2) W) (by v0mem) (by v0mem))
              (v0Cut1 _ (v0W (v0_memCong_iff cTerm (bfvCellIdx spec m2 j2) Z) (by v0mem) (by v0mem))
                (v0Cut1 _ (v0W (bfvAgreeOld spec W Z x idxVar m2 j2 Γs hDefIn hx hidx hm2_b hj2)
                    (by
                      intro φ hφ; simp only [List.mem_cons] at hφ ⊢
                      rcases hφ with rfl | rfl | rfl | hG
                      · simp
                      · simp
                      · simp
                      · simp [hG])
                    (by v0mem))
                  (v0W (buildV0ExtTT
                    (v0EnvOf [.mem cTerm W, .mem (bfvCellIdx spec m2 j2) W,
                      .mem cTerm Z, .mem (bfvCellIdx spec m2 j2) Z]) 4
                    [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3), .iff (.atom 1) (.atom 3)]
                    [.iff (.atom 0) (.atom 2)] rfl) (by v0mem) (by v0mem))))))))
  refine v0ArithOr (.lt (.var d) spec.wTerm) (.le spec.wTerm (.var d)) rfl rfl
    (fun ρ L => by
      dsimp only [satArithAtom, NumTerm.evalLen]
      by_cases h : ρ d < spec.wTerm.evalLen ρ L
      · left; exact decide_eq_true h
      · right; exact decide_eq_true (by omega))
    (v0Cut1 (.eq cTerm (.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var d)))
      (v0W (v0ArithTrue (.eq cTerm (.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var d))) rfl
        fun _ _ => by simp [cTerm, satArithAtom]) (by v0mem) (by v0mem))
      (v0W (hViaCell (.add (.var m) (.var m)) d hd (by simp [NumTerm.maxVar])
        (.andR _ _
          (v0Arith1 (.lt (.var m) spec.aTerm) (.lt (.add (.var m) (.var m)) (bfvTwoA spec)) rfl rfl
            fun ρ L h1 => by dsimp only [bfvTwoA, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (v0Arith2 (.lt .zero (.var m)) (.le (bfvTwoA spec) (.add (.var m) (.add (.var x) .one)))
            (.le (bfvTwoA spec) (.add (.add (.var m) (.var m)) (.var x))) rfl rfl rfl fun ρ L h1 h2 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)))
        (by v0mem) (by v0mem)))
    (by
      let uSub := max spec.wTerm.maxVar (NumTerm.var d).maxVar + 1
      refine v0Cut1 (.bEx uSub (.add (.var d) .one) (.eq (.var d) (.add spec.wTerm (.var uSub))))
        (v0W (v0_sub_exists spec.wTerm (.var d)) (by v0mem) (by v0mem)) ?_
      refine v0BExElim uSub (.add (.var d) .one) _
        (fun j2 => .eq (.var d) (.add spec.wTerm (.var j2)))
        (fun j2 _ => fun ρ L _ => by
          have hw1 := evalSub_upd1_fresh uSub (t := spec.wTerm) (by dsimp only [uSub]; omega) (.var j2) ρ L
          have hd_ne : d ≠ uSub := by dsimp only [uSub, NumTerm.maxVar]; omega
          dsimp only [evalSub, NumTerm.evalLen] at hw1 ⊢
          rw [hw1, updateEnv_ne _ _ hd_ne, updateEnv_same]; rfl)
        (fun j2 hj2 => by
          have hg := lt_of_bQuant_fresh hj2
          have hj2_b : bfvBMax spec < j2 := by
            dsimp only [listMaxVar, SigmaB0Form.maxVar, NumTerm.maxVar] at hg; omega
          exact v0Cut1 (.lt (.var j2) spec.wTerm)
            (v0Arith2 (.lt (.var d) (bfvTwoW spec)) (.eq (.var d) (.add spec.wTerm (.var j2)))
              (.lt (.var j2) spec.wTerm) rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [bfvTwoW, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
            (v0Cut1 (.eq cTerm (.add (.mul (.add (.add (.var m) (.var m)) .one) spec.wTerm) (.var j2)))
              (v0Arith1 (.eq (.var d) (.add spec.wTerm (.var j2)))
                (.eq cTerm (.add (.mul (.add (.add (.var m) (.var m)) .one) spec.wTerm) (.var j2)))
                rfl rfl fun ρ L h1 => by
                  dsimp only [cTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢
                  rw [h1]; simp only [Nat.add_mul, Nat.one_mul]; omega)
              (v0W (hViaCell (.add (.add (.var m) (.var m)) .one) j2 hj2_b
                (by simp [NumTerm.maxVar])
                (.andR _ _
                  (v0Arith1 (.lt (.var m) spec.aTerm)
                    (.lt (.add (.add (.var m) (.var m)) .one) (bfvTwoA spec)) rfl rfl fun ρ L h1 => by
                      dsimp only [bfvTwoA, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                  (v0Arith2 (.lt .zero (.var m)) (.le (bfvTwoA spec) (.add (.var m) (.add (.var x) .one)))
                    (.le (bfvTwoA spec) (.add (.add (.add (.var m) (.var m)) .one) (.var x))) rfl rfl rfl
                    fun ρ L h1 h2 => by
                      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)))
                (by v0mem) (by v0mem)))))

private def bfvNodeCong (spec : BFVSpec) (W Z x idxVar m j : Nat) (Γs : List SigmaB0Form)
    (hDefIn : bfvDefW spec W Z x idxVar ∈ Γs)
    (hx : bfvBMax spec < x) (hidx : x < idxVar)
    (hm : bfvBMax spec < m) (_hj : bfvBMax spec < j) :
    V0ExtProof (.lt .zero (.var m) :: .lt (.var m) spec.aTerm ::
        .le (bfvTwoA spec) (.add (.var m) (.add (.var x) .one)) :: Γs)
      [(bfvNodeMJ spec W m j).iff (bfvNodeMJ spec Z m j)] := by
  have hbp := bfvBMax_props spec; have hwF := spec.wTerm_fresh
  let Γn := SigmaB0Form.lt .zero (.var m) :: .lt (.var m) spec.aTerm ::
    .le (bfvTwoA spec) (.add (.var m) (.add (.var x) .one)) :: Γs
  have hTapCong : ∀ r : Fin 7, V0ExtProof Γn [(bfvTapMJ spec W m j r).iff (bfvTapMJ spec Z m j r)] :=
    fun r => by
      let A1 := bfvSubMJ spec m j (spec.sel r)
      let B1 := SigmaB0Form.bAll (bfvDTap spec r) (.var spec.dVar)
        (.neg (bfvSubMJ spec m j ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r)))))
      let cIdxD (dv : Nat) := NumTerm.add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var dv)
      let guardB := SigmaB0Form.eq (.var (bfvBMax spec)) (.var (bfvBMax spec))
      refine v0Cut1 guardB
        (v0W (v0ArithTrue guardB rfl fun _ _ => by simp [satArithAtom, guardB]) (by v0mem) (by v0mem)) ?_
      have hshTap : ∀ (U d : Nat),
          SameArithShapeEnv [] (updateEnv NumTerm.var spec.dVar (.var d)) NumTerm.var
            (.and A1 (.and B1 (.mem (cIdxD spec.dVar) U)))
            (.and (A1.substNum spec.dVar (.var d))
              (.and (B1.substNum spec.dVar (.var d)) (.mem (cIdxD d) U))) := fun U d =>
        ⟨sameArithShapeEnv_to_substNum spec.dVar (.var d) A1,
          ⟨sameArithShapeEnv_to_substNum spec.dVar (.var d) B1,
           ⟨rfl, fun ρ L _ => by
             have hw1 := evalSub_upd1_fresh spec.dVar (t := spec.wTerm) (by omega) (.var d) ρ L
             dsimp only [cIdxD, evalSub, NumTerm.evalLen] at hw1 ⊢
             rw [hw1, updateEnv_ne _ _ (by omega : m ≠ spec.dVar), updateEnv_same]; rfl⟩⟩⟩
      exact v0BExIffCong spec.dVar (bfvTwoW spec)
        (.and A1 (.and B1 (.mem (cIdxD spec.dVar) W)))
        (.and A1 (.and B1 (.mem (cIdxD spec.dVar) Z)))
        (fun d => .and (A1.substNum spec.dVar (.var d))
          (.and (B1.substNum spec.dVar (.var d)) (.mem (cIdxD d) W)))
        (fun d => .and (A1.substNum spec.dVar (.var d))
          (.and (B1.substNum spec.dVar (.var d)) (.mem (cIdxD d) Z)))
        (fun d _ => hshTap W d) (fun d _ => hshTap Z d)
        (fun d hd => by
          have hd_b : bfvBMax spec < d := by
            have h1 : listMaxVar (guardB :: Γn) < d := by omega
            dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at h1; omega
          exact v0Cut1 ((SigmaB0Form.mem (cIdxD d) W).iff (.mem (cIdxD d) Z))
            (v0W (bfvAgreeChild spec W Z x idxVar m d Γs hDefIn hx hidx hm hd_b)
              (by dsimp only [Γn]; v0mem) (by v0mem))
            (v0W (buildV0ExtTT (v0EnvOf [A1.substNum spec.dVar (.var d),
                B1.substNum spec.dVar (.var d), .mem (cIdxD d) W, .mem (cIdxD d) Z]) 4
              [.iff (.atom 2) (.atom 3)]
              [.iff (.and (.atom 0) (.and (.atom 1) (.atom 2)))
                    (.and (.atom 0) (.and (.atom 1) (.atom 3)))] rfl)
              (by v0mem) (by v0mem)))
  have hrefl : ∀ ψ : SigmaB0Form, V0ExtProof Γn [ψ.iff ψ] := fun ψ =>
    v0W (buildV0ExtTT (v0EnvOf [ψ]) 1 [] [.iff (.atom 0) (.atom 0)] rfl) (by v0mem) (by v0mem)
  let g0m := bfvSubMJ spec m j spec.g0
  let g1m := bfvSubMJ spec m j spec.g1
  let g2m := bfvSubMJ spec m j spec.g2
  let envW := v0EnvOf [g0m, g1m, g2m, bfvTapMJ spec W m j 0, bfvTapMJ spec W m j 1,
    bfvTapMJ spec W m j 2, bfvTapMJ spec W m j 3, bfvTapMJ spec W m j 4,
    bfvTapMJ spec W m j 5, bfvTapMJ spec W m j 6]
  let envZ := v0EnvOf [g0m, g1m, g2m, bfvTapMJ spec Z m j 0, bfvTapMJ spec Z m j 1,
    bfvTapMJ spec Z m j 2, bfvTapMJ spec Z m j 3, bfvTapMJ spec Z m j 4,
    bfvTapMJ spec Z m j 5, bfvTapMJ spec Z m j 6]
  exact v0PropIffCong envW envZ Γn (fun k =>
    match k with
    | 0 | 1 | 2 => hrefl _
    | 3 => hTapCong 0 | 4 => hTapCong 1 | 5 => hTapCong 2 | 6 => hTapCong 3
    | 7 => hTapCong 4 | 8 => hTapCong 5 | 9 => hTapCong 6
    | _ + 10 => by dsimp only [envW, envZ, v0EnvOf]; exact hrefl _) bfvGateSchema

private def bfvStepV0 (spec : BFVSpec) (W Z x idxVar : Nat)
    (hx : bfvBMax spec < x) (hidx : x < idxVar) :
    V0ExtProof [bfvDefW spec W Z x idxVar, .lt (.var x) (bfvTwoA spec), bfvPref spec Z (.var x)]
      [bfvPref spec W (.add (.var x) .one)] := by
  have hbp := bfvBMax_props spec
  let Γs : List SigmaB0Form :=
    [bfvDefW spec W Z x idxVar, .lt (.var x) (bfvTwoA spec), bfvPref spec Z (.var x)]
  have hDefIn : bfvDefW spec W Z x idxVar ∈ Γs := List.mem_cons_self
  have hx_eval : ∀ sm sj ρ L,
      evalSub (updateEnv (updateEnv NumTerm.var spec.mVar sm) spec.jVar sj) ρ L (.var x) =
        (NumTerm.var x).evalLen ρ L := fun sm sj ρ L => by
    dsimp only [evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ (by omega : x ≠ spec.jVar), updateEnv_ne _ _ (by omega : x ≠ spec.mVar)]; rfl
  have hx1_eval : ∀ sm sj ρ L,
      evalSub (updateEnv (updateEnv NumTerm.var spec.mVar sm) spec.jVar sj) ρ L (.add (.var x) .one) =
        (NumTerm.add (.var x) .one).evalLen ρ L := fun sm sj ρ L => by
    dsimp only [evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ (by omega : x ≠ spec.jVar), updateEnv_ne _ _ (by omega : x ≠ spec.mVar)]; rfl
  refine bfvIntroPref spec Γs W (.add (.var x) .one) hx1_eval fun m j hm hj_m => ?_
  have hj : bfvBMax spec < j := Nat.lt_trans hm hj_m
  have hImpNode : V0ExtProof (.lt (.var m) (bfvTwoA spec) :: .lt (.var j) spec.wTerm ::
      .le (bfvTwoA spec) (.add (.var m) (.add (.var x) .one)) :: Γs)
      [.imp (.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm))
        ((bfvNodeMJ spec W m j).iff (bfvNodeMJ spec Z m j))] :=
    v0ImpR _ _ (v0AndL _ _ (v0W (bfvNodeCong spec W Z x idxVar m j Γs hDefIn hx hidx hm hj)
      (by v0mem) (by v0mem)))
  refine v0Cut1 _ (v0W (bfvWAt spec W Z x idxVar m j Γs hDefIn hx hidx hm hj) (by v0mem) (by v0mem))
    (v0Cut1 _ (v0W hImpNode (by v0mem) (by v0mem)) ?_)
  refine v0ArithOr (.le (bfvTwoA spec) (.add (.var m) (.var x)))
    (.lt (.add (.var m) (.var x)) (bfvTwoA spec)) rfl rfl
    (fun ρ L => by
      dsimp only [bfvTwoA, satArithAtom, NumTerm.evalLen]
      by_cases h : spec.aTerm.evalLen ρ L + spec.aTerm.evalLen ρ L ≤ ρ m + ρ x
      · left; exact decide_eq_true h
      · right; exact decide_eq_true (by omega))
    (v0Cut1 _ (v0W (bfvUsePref spec Z (.var x) hx_eval m j hm hj)
        (by dsimp only [Γs]; v0mem) (by v0mem))
      (v0Cut1 _ (v0W (bfvAgreeOld spec W Z x idxVar m j Γs hDefIn hx hidx hm hj)
          (by v0mem) (by v0mem))
        (v0W (buildV0ExtTT
          (v0EnvOf [.le spec.aTerm (.var m), .and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm),
            .mem (bfvCellIdx spec m j) W, .mem (bfvCellIdx spec m j) Z,
            bfvSubMJ spec m j spec.leaf, bfvNodeMJ spec W m j, bfvNodeMJ spec Z m j]) 7
          [.and (.imp (.atom 0) (.iff (.atom 3) (.atom 4)))
                (.imp (.atom 1) (.iff (.atom 3) (.atom 6))),
           .iff (.atom 2) (.atom 3),
           .imp (.atom 1) (.iff (.atom 5) (.atom 6))]
          [.and (.imp (.atom 0) (.iff (.atom 2) (.atom 4)))
                (.imp (.atom 1) (.iff (.atom 2) (.atom 5)))] rfl)
          (by v0mem) (by v0mem))))
    (v0Cut1 (.eq (.add (.add (.var m) (.var x)) .one) (bfvTwoA spec))
      (v0Arith2 (.lt (.add (.var m) (.var x)) (bfvTwoA spec))
        (.le (bfvTwoA spec) (.add (.var m) (.add (.var x) .one)))
        (.eq (.add (.add (.var m) (.var x)) .one) (bfvTwoA spec)) rfl rfl rfl
        fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (v0Cut1 (.neg (.le (bfvTwoA spec) (.add (.var m) (.var x))))
        (.negR _ (v0ArithBot2 (.lt (.add (.var m) (.var x)) (bfvTwoA spec))
          (.le (bfvTwoA spec) (.add (.var m) (.var x))) rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega))
        (v0Cut1 (.neg (.and (.le spec.aTerm (.var m))
            (.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm))))
          (.negR _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
            (v0ArithBot2 (.le spec.aTerm (.var m)) (.lt (.var m) spec.aTerm) rfl rfl
              fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)))))
          (v0W (buildV0ExtTT
            (v0EnvOf [.mem (bfvCellIdx spec m j) W, .le (bfvTwoA spec) (.add (.var m) (.var x)),
              .mem (bfvCellIdx spec m j) Z, .eq (.add (.add (.var m) (.var x)) .one) (bfvTwoA spec),
              .le spec.aTerm (.var m), bfvSubMJ spec m j spec.leaf,
              .and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm),
              bfvNodeMJ spec Z m j, bfvNodeMJ spec W m j]) 9
            [.iff (.atom 0) (.or (.and (.atom 1) (.atom 2))
              (.and (.atom 3) (.or (.and (.atom 4) (.atom 5)) (.and (.atom 6) (.atom 7))))),
             .neg (.atom 1), .atom 3, .neg (.and (.atom 4) (.atom 6)),
             .imp (.atom 6) (.iff (.atom 8) (.atom 7))]
            [.and (.imp (.atom 4) (.iff (.atom 0) (.atom 5)))
                  (.imp (.atom 6) (.iff (.atom 0) (.atom 8)))] rfl)
            (by v0mem) (by v0mem)))))

/-- **Syntactic Derivation of `BFV` from `Σ^B_1-IND` in `V¹`:**
evaluates a balanced binary-tree formula `spec : BFVSpec` bottom-up across node indices
`m = 2 * a - 1, ..., 0` via `indSigmaB1` and `Σ^B_0`-Comprehension. -/
def v1_derives_bfv {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (spec : BFVSpec) (Y : Nat) (hY : spec.hasStrVar Y = false) :
    V1Proof L Γ (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ) := by
  refine soLiftSingleton L Γ Δ ?_
  have hbp := bfvBMax_props spec
  have haF := spec.aTerm_fresh
  have hYparts : spec.aTerm.hasStrVar Y = false ∧ spec.wTerm.hasStrVar Y = false := by
    dsimp only [BFVSpec.hasStrVar] at hY; simp only [Bool.or_eq_false_iff] at hY
    exact ⟨hY.1.1.1.1.1.1, hY.1.1.1.1.1.2⟩
  have hY_twoA : (bfvTwoA spec).hasStrVar Y = false := by
    dsimp only [bfvTwoA, NumTerm.hasStrVar]; simp [hYparts.1]
  let Z := max Y spec.maxStrVar + 1
  let W := Z + 1
  have hZY : Z ≠ Y := by omega
  have hWY : W ≠ Y := by omega
  have hWZ : W ≠ Z := by omega
  have hZ_spec : spec.hasStrVar Z = false := spec.hasStrVar_of_gt (by omega)
  have hW_spec : spec.hasStrVar W = false := spec.hasStrVar_of_gt (by omega)
  have hZ_len : spec.lenTerm.hasStrVar Z = false := by
    dsimp only [BFVSpec.hasStrVar] at hZ_spec; simp only [Bool.or_eq_false_iff] at hZ_spec
    dsimp only [BFVSpec.lenTerm, NumTerm.hasStrVar]; simp [hZ_spec.1.1.1.1.1.1, hZ_spec.1.1.1.1.1.2]
  have hW_len : spec.lenTerm.hasStrVar W = false := by
    dsimp only [BFVSpec.hasStrVar] at hW_spec; simp only [Bool.or_eq_false_iff] at hW_spec
    dsimp only [BFVSpec.lenTerm, NumTerm.hasStrVar]; simp [hW_spec.1.1.1.1.1.1, hW_spec.1.1.1.1.1.2]
  have hZ_twoA : (bfvTwoA spec).hasStrVar Z = false := by
    dsimp only [BFVSpec.hasStrVar] at hZ_spec; simp only [Bool.or_eq_false_iff] at hZ_spec
    dsimp only [bfvTwoA, NumTerm.hasStrVar]; simp [hZ_spec.1.1.1.1.1.1]
  have hW_twoA : (bfvTwoA spec).hasStrVar W = false := by
    dsimp only [BFVSpec.hasStrVar] at hW_spec; simp only [Bool.or_eq_false_iff] at hW_spec
    dsimp only [bfvTwoA, NumTerm.hasStrVar]; simp [hW_spec.1.1.1.1.1.1]
  let x := bfvBMax spec + 2
  let idxVar := x + 1
  have hx : bfvBMax spec < x := by omega
  let φ : SigmaB0Form := bfvPref spec Y (.var x)
  have hind : V1Proof [] [] [.bExStr Y spec.lenTerm (φ.substNum x (bfvTwoA spec))] := by
    refine .indSigmaB1 rfl x (bfvTwoA spec) spec.lenTerm Y Z φ
      (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim)
      (fun _ h => (List.not_mem_nil h).elim)
      (by dsimp only [bfvTwoA, NumTerm.maxVar, x]; omega)
      (by dsimp only [BFVSpec.lenTerm, NumTerm.maxVar, x]; omega)
      (fun _ h => (List.not_mem_nil h).elim) hZ_twoA hZ_len
      (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim)
      (Or.inr (bfvPref_hasStrVar spec Y Z x hZ_spec (Ne.symm hZY))) hY_twoA ?_ ?_
    · let j0 := spec.lenTerm.maxVar + 1
      refine .cutSigmaB1 W W spec.lenTerm (.bAll j0 spec.lenTerm (.iff (.mem (.var j0) W) (.const false)))
        (fun _ h => (List.not_mem_nil h).elim) hW_len (fun _ h => (List.not_mem_nil h).elim)
        (fun δ hδ => by
          rcases List.mem_singleton.mp hδ with rfl
          have hsubW := sigmaB0Form_hasStrVar_substNum W x .zero φ
            (bfvPref_hasStrVar spec Y W x hW_spec (Ne.symm hWY)) rfl
          dsimp only [SigmaB1Form.hasStrVar]; simp [Ne.symm hWY, hW_len, hsubW])
        (Or.inl rfl)
        (.comp W spec.lenTerm (.const false) j0 (by dsimp only [j0]; omega) hW_len rfl) ?_
      refine .exStrRename Y W spec.lenTerm (φ.substNum x .zero) List.mem_cons_self ?_
      rw [sigmaB0RenameStr_substNum, bfvPref_renameStr spec Y W x hY]
      dsimp only [numTermRenameStr]
      refine soV0ExtSingle (v0Cut1 (bfvPref spec W .zero) ?_
        (v0W (v0SubstShape x .zero (bfvPref spec W (.var x)) (bfvPref spec W .zero)
          (bfvPref_shape spec W x hx .zero fun _ _ _ _ => rfl)).2 (by v0mem) (by v0mem)))
      exact bfvIntroPref spec _ W .zero (fun _ _ _ _ => rfl) fun m _ _ _ =>
        v0ArithBot2 (.lt (.var m) (bfvTwoA spec)) (.le (bfvTwoA spec) (.add (.var m) .zero))
          rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega
    · rw [bfvPref_renameStr spec Y Z x hY]
      have hW_ψW : (bfvPsiW spec Z x idxVar).hasStrVar W = false := by
        have hbfv := bfvForm_hasStrVar spec Z W hW_spec (Ne.symm hWZ)
        dsimp only [bfvForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar,
          NumTerm.hasStrVar] at hbfv
        simp only [Bool.or_eq_false_iff] at hbfv
        dsimp only [bfvPsiW, bfvValRaw, bfvCellIdx, bfvTwoA, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        simp [hbfv.1, hbfv.2.1, hbfv.2.2, Ne.symm hWZ]
      refine .cutSigmaB1 W W spec.lenTerm (bfvDefW spec W Z x idxVar)
        (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨Ne.symm hWZ, hW_len⟩)
        hW_len
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | h1
          · dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; exact hW_twoA
          · rcases List.mem_singleton.mp h1 with rfl
            exact bfvPref_hasStrVar spec Z W x hW_spec (Ne.symm hWZ))
        (fun δ hδ => by
          rcases List.mem_singleton.mp hδ with rfl
          have hsubW := sigmaB0Form_hasStrVar_substNum W x (.add (.var x) .one) φ
            (bfvPref_hasStrVar spec Y W x hW_spec (Ne.symm hWY)) rfl
          dsimp only [SigmaB1Form.hasStrVar]; simp [Ne.symm hWY, hW_len, hsubW])
        (Or.inl rfl)
        (.comp W spec.lenTerm (bfvPsiW spec Z x idxVar) idxVar
          (by dsimp only [BFVSpec.lenTerm, NumTerm.maxVar, idxVar, x]; omega)
          hW_len hW_ψW) ?_
      rw [sigmaB0RenameStr_self]
      refine .exStrRename Y W spec.lenTerm (φ.substNum x (.add (.var x) .one)) List.mem_cons_self ?_
      rw [sigmaB0RenameStr_substNum, bfvPref_renameStr spec Y W x hY]
      dsimp only [numTermRenameStr]
      have hx1_eval : ∀ sm sj ρ L,
          evalSub (updateEnv (updateEnv NumTerm.var spec.mVar sm) spec.jVar sj) ρ L
            (.add (.var x) .one) = (NumTerm.add (.var x) .one).evalLen ρ L := fun sm sj ρ L => by
        dsimp only [evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by omega : x ≠ spec.jVar), updateEnv_ne _ _ (by omega : x ≠ spec.mVar)]; rfl
      exact soV0ExtSingle (v0Cut1 (bfvPref spec W (.add (.var x) .one))
        (bfvStepV0 spec W Z x idxVar hx (by omega))
        (v0W (v0SubstShape x (.add (.var x) .one) (bfvPref spec W (.var x))
          (bfvPref spec W (.add (.var x) .one))
          (bfvPref_shape spec W x hx (.add (.var x) .one) hx1_eval)).2 (by v0mem) (by v0mem)))
  refine .cutSigmaB1 Y Z spec.lenTerm (φ.substNum x (bfvTwoA spec))
    (fun _ h => (List.not_mem_nil h).elim) hZ_len (fun _ h => (List.not_mem_nil h).elim)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [Ne.symm hZY, hZ_len, bfvForm_hasStrVar spec Y Z hZ_spec (Ne.symm hZY)])
    (Or.inr (sigmaB0Form_hasStrVar_substNum Z x (bfvTwoA spec) φ
      (bfvPref_hasStrVar spec Y Z x hZ_spec (Ne.symm hZY)) hZ_twoA))
    (.exchR (Δ₁ := []) _ _ (.weakR _ hind)) ?_
  rw [sigmaB0RenameStr_substNum, bfvPref_renameStr spec Y Z x hY,
      numTermRenameStr_unused Y Z (bfvTwoA spec) hY_twoA]
  refine .exStrRename Y Z spec.lenTerm (bfvForm spec Y) List.mem_cons_self ?_
  rw [sigmaB0RenameStr_bfvForm spec Y Z hY]
  have htwoA_eval : ∀ sm sj ρ L,
      evalSub (updateEnv (updateEnv NumTerm.var spec.mVar sm) spec.jVar sj) ρ L (bfvTwoA spec) =
        (bfvTwoA spec).evalLen ρ L := fun sm sj ρ L =>
    evalSub_upd2_fresh spec.mVar spec.jVar (by dsimp only [bfvTwoA, NumTerm.maxVar]; omega)
      (by dsimp only [bfvTwoA, NumTerm.maxVar]; omega) sm sj ρ L
  let guardB := SigmaB0Form.eq (.var (bfvBMax spec)) (.var (bfvBMax spec))
  have hToBfv : V0ExtProof [guardB, bfvPref spec Z (bfvTwoA spec)] [bfvForm spec Z] := by
    change V0ExtProof [guardB, bfvPref spec Z (bfvTwoA spec)]
      [.bAll spec.mVar (bfvTwoA spec) (.bAll spec.jVar spec.wTerm (bfvClause spec Z))]
    refine v0BAllIntro (Γ := [guardB, bfvPref spec Z (bfvTwoA spec)]) (Δ := [])
      spec.mVar (bfvTwoA spec) (.bAll spec.jVar spec.wTerm (bfvClause spec Z))
      (fun m => .bAll spec.jVar spec.wTerm ((bfvClause spec Z).substNum spec.mVar (.var m)))
      (fun m hm => by
        have hg := lt_of_bQuant_fresh hm
        have hm_b : bfvBMax spec < m := by
          dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg; omega
        refine ⟨fun ρ L _ => evalSub_upd1_fresh spec.mVar (by have := spec.wTerm_fresh; omega) (.var m) ρ L,
          fun sj => ?_⟩
        rw [updateEnv_swap NumTerm.var spec.vars_distinct.1]
        exact sameArithShapeEnv_substNum_env spec.mVar m (bfvClause spec Z)
          (updateEnv NumTerm.var spec.jVar sj) (by simp [updateEnv, show m ≠ spec.jVar by omega]))
      (fun m hm => by
        have hg := lt_of_bQuant_fresh hm
        have hm_b : bfvBMax spec < m := by
          dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg; omega
        exact v0BAllIntro spec.jVar spec.wTerm ((bfvClause spec Z).substNum spec.mVar (.var m))
          (fun j => bfvClauseMJ spec Z m j)
          (fun j hj => by
            have hgj := lt_of_bQuant_fresh hj
            exact bfvClauseM_to_MJ spec Z m j hm_b
              (by dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hgj; omega))
          (fun j hj => by
            have hgj := lt_of_bQuant_fresh hj
            have hj_b : bfvBMax spec < j := by
              dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hgj; omega
            exact v0Cut1 (.le (bfvTwoA spec) (.add (.var m) (bfvTwoA spec)))
              (v0W (v0ArithTrue (.le (bfvTwoA spec) (.add (.var m) (bfvTwoA spec))) rfl fun _ _ => by
                dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))
                (by v0mem) (by v0mem))
              (v0W (bfvUsePref spec Z (bfvTwoA spec) htwoA_eval m j hm_b hj_b)
                (by v0mem) (by v0mem))))
  exact soV0ExtSingle (v0Cut1 (bfvPref spec Z (bfvTwoA spec))
    (v0W (v0SubstShape x (bfvTwoA spec) (bfvPref spec Z (.var x)) (bfvPref spec Z (bfvTwoA spec))
      (bfvPref_shape spec Z x hx (bfvTwoA spec) htwoA_eval)).1 (by v0mem) (by v0mem))
    (v0Cut1 guardB
      (v0W (v0ArithTrue guardB rfl fun _ _ => by simp [satArithAtom, guardB]) (by v0mem) (by v0mem))
      (v0W hToBfv (by v0mem) (by v0mem))))

/-- **Syntactic Inclusion `VNC¹ ⊆ V¹`:** every `VNC1Proof` translates directly into `V1Proof` by
replacing each `BFV` axiom instance with `v1_derives_bfv`. -/
def vnc1_to_v1 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    VNC1Proof L Γ Δ → V1Proof L Γ Δ
  | .ofV0 π => .ofV0 π
  | .ofV0Ext π => .ofV0Ext π
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p π => .weakLen p (vnc1_to_v1 π)
  | .weakL φ π => .weakL φ (vnc1_to_v1 π)
  | .weakR δ π => .weakR δ (vnc1_to_v1 π)
  | .contrL φ π => .contrL φ (vnc1_to_v1 π)
  | .contrR δ π => .contrR δ (vnc1_to_v1 π)
  | .exchL φ ψ π => .exchL φ ψ (vnc1_to_v1 π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (vnc1_to_v1 π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (vnc1_to_v1 π)
  | .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (vnc1_to_v1 π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (vnc1_to_v1 p1) (vnc1_to_v1 p2)
  | .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2 =>
      .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ (vnc1_to_v1 p1) (vnc1_to_v1 p2)
  | .numOnesAx hT .. => by cases hT
  | .bfvAx _ spec Y hY => v1_derives_bfv spec Y hY
  | .indSigmaB1 hT .. => by cases hT

/-! ### 1.2: Syntactic Inclusion `VTC⁰ ⊆ VNC¹` (`NUMONES` via 4-to-2 CSA `BFV` Tree) -/

private def v0_pow2_one : V0ExtProof [] [pow2PropForm .one] := by
  let d0 := NumTerm.one.maxVar + 1
  refine v0Cut1 (.lt .zero .one)
    (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
    (v0Cut1 _ (v0W (v0_pow2_bracket .one) (by v0mem) (by v0mem)) ?_)
  exact v0BExElim d0 (.add .one .one) _
    (fun d => .and (pow2PropForm (.var d)) (.and (.le (.var d) .one) (.lt .one (.add (.var d) (.var d)))))
    (fun d _ =>
      ⟨sameArithShapeEnv_pow2 [] (updateEnv NumTerm.var d0 (.var d)) NumTerm.var (.var d0) (.var d)
         (fun _ _ _ => by dsimp only [d0]; simp [evalSub, updateEnv]),
       ⟨fun _ _ _ => by dsimp only [d0]; simp [evalSub, updateEnv],
        fun _ _ _ => by dsimp only [d0]; simp [evalSub, updateEnv]⟩⟩)
    (fun d _ => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
      (v0Cut1 (.eq (.var d) .one)
        (v0Arith2 (.lt (.var d) (.add .one .one)) (.lt .one (.add (.var d) (.var d)))
          (.eq (.var d) .one) rfl rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (v0W (v0ShapeEqCond [.eq (.var d) .one] (by v0mem) (pow2PropForm (.var d)) (pow2PropForm .one)
          (sameArithShapeEnv_pow2 _ _ _ _ _ fun ρ L hC => by
            have h1 := of_decide_eq_true (hC _ List.mem_cons_self)
            dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h1 ⊢; exact h1)).1
          (by v0mem) (by v0mem)))))))

/-- Binary-heap subtree membership `inHeapForm aTerm mTerm vTerm`: holds iff leaf `vTerm` lies in
the binary-heap subtree rooted at `mTerm`, i.e., `∃ d < 2 * a + 1, pow2(d) ∧ m * d ≤ v < (m + 1) * d`. -/
def inHeapForm (aTerm mTerm vTerm : NumTerm) : SigmaB0Form :=
  let d := max aTerm.maxVar (max mTerm.maxVar vTerm.maxVar) + 1
  let bnd := .add (.add aTerm aTerm) .one
  .bEx d bnd
    (.and (pow2PropForm (.var d))
      (.and (.le (.mul mTerm (.var d)) vTerm)
            (.lt vTerm (.mul (.add mTerm .one) (.var d)))))

private theorem inHeapForm_maxVar_le (aTerm mTerm vTerm : NumTerm) :
    (inHeapForm aTerm mTerm vTerm).maxVar ≤ max aTerm.maxVar (max mTerm.maxVar vTerm.maxVar) + 5 := by
  have hp := pow2PropForm_maxVar_le (.var (max aTerm.maxVar (max mTerm.maxVar vTerm.maxVar) + 1))
  dsimp only [inHeapForm, SigmaB0Form.maxVar, NumTerm.maxVar] at hp ⊢
  omega

private theorem sameArithShapeEnv_inHeap (C : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ m₁ m₂ v₁ v₂ : NumTerm)
    (ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv C s₁ s₂ (inHeapForm a₁ m₁ v₁) (inHeapForm a₂ m₂ v₂) := by
  let d1 := max a₁.maxVar (max m₁.maxVar v₁.maxVar) + 1
  let d2 := max a₂.maxVar (max m₂.maxVar v₂.maxVar) + 1
  refine ⟨fun ρ L hC => by
      have h := ha ρ L hC
      dsimp only [evalSub, NumTerm.evalLen] at h ⊢; rw [h],
    fun sd => ?_⟩
  have hm_d : ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ d1 sd) ρ L m₁ = evalSub (updateEnv s₂ d2 sd) ρ L m₂ := fun ρ L hC => by
    rw [evalSub_congr _ s₁ ρ L m₁ (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d1]; omega)]),
        evalSub_congr _ s₂ ρ L m₂ (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d2]; omega)])]
    exact hm ρ L hC
  have hv_d : ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ d1 sd) ρ L v₁ = evalSub (updateEnv s₂ d2 sd) ρ L v₂ := fun ρ L hC => by
    rw [evalSub_congr _ s₁ ρ L v₁ (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d1]; omega)]),
        evalSub_congr _ s₂ ρ L v₂ (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d2]; omega)])]
    exact hv ρ L hC
  exact ⟨sameArithShapeEnv_pow2 C _ _ (.var d1) (.var d2)
      (fun _ _ _ => by dsimp only [d1, d2]; simp [evalSub, updateEnv]),
    ⟨fun ρ L hC => by
       have hm' := hm_d ρ L hC; have hv' := hv_d ρ L hC
       dsimp only [d1, d2, evalSub, NumTerm.evalLen] at hm' hv' ⊢
       rw [hm', hv', updateEnv_same, updateEnv_same],
     fun ρ L hC => by
       have hm' := hm_d ρ L hC; have hv' := hv_d ρ L hC
       dsimp only [d1, d2, evalSub, NumTerm.evalLen] at hm' hv' ⊢
       rw [hm', hv', updateEnv_same, updateEnv_same]⟩⟩

private def v0InHeapWit {Γ Δ : List SigmaB0Form} (aTerm mTerm vTerm dTerm : NumTerm)
    (hdlt : V0ExtProof Γ (.lt dTerm (.add (.add aTerm aTerm) .one) :: Δ))
    (hpow : V0ExtProof Γ (pow2PropForm dTerm :: Δ))
    (hle : V0ExtProof Γ (.le (.mul mTerm dTerm) vTerm :: Δ))
    (hlt : V0ExtProof Γ (.lt vTerm (.mul (.add mTerm .one) dTerm) :: Δ)) :
    V0ExtProof Γ (inHeapForm aTerm mTerm vTerm :: Δ) := by
  let d0 := max aTerm.maxVar (max mTerm.maxVar vTerm.maxVar) + 1
  exact v0BExWit d0 (.add (.add aTerm aTerm) .one) dTerm _
    (.and (pow2PropForm dTerm)
      (.and (.le (.mul mTerm dTerm) vTerm) (.lt vTerm (.mul (.add mTerm .one) dTerm))))
    ⟨sameArithShapeEnv_pow2 [] (updateEnv NumTerm.var d0 dTerm) NumTerm.var (.var d0) dTerm
       (fun _ _ _ => by simp [evalSub, updateEnv]),
     ⟨fun ρ L _ => by
        have hm := evalSub_upd1_fresh d0 (t := mTerm) (by dsimp only [d0]; omega) dTerm ρ L
        have hv := evalSub_upd1_fresh d0 (t := vTerm) (by dsimp only [d0]; omega) dTerm ρ L
        dsimp only [evalSub, NumTerm.evalLen] at hm hv ⊢; rw [hm, hv, updateEnv_same],
      fun ρ L _ => by
        have hm := evalSub_upd1_fresh d0 (t := mTerm) (by dsimp only [d0]; omega) dTerm ρ L
        have hv := evalSub_upd1_fresh d0 (t := vTerm) (by dsimp only [d0]; omega) dTerm ρ L
        dsimp only [evalSub, NumTerm.evalLen] at hm hv ⊢; rw [hm, hv, updateEnv_same]⟩⟩
    hdlt (.andR _ _ hpow (.andR _ _ hle hlt))

private def v0InHeapElim {Γ Δ : List SigmaB0Form} (aTerm mTerm vTerm : NumTerm)
    (hbody : ∀ d : Nat,
      max aTerm.maxVar (max mTerm.maxVar (max vTerm.maxVar (max (listMaxVar Γ) (listMaxVar Δ)))) < d →
      V0ExtProof (.lt (.var d) (.add (.add aTerm aTerm) .one) ::
        pow2PropForm (.var d) :: .le (.mul mTerm (.var d)) vTerm ::
        .lt vTerm (.mul (.add mTerm .one) (.var d)) :: Γ) Δ) :
    V0ExtProof (inHeapForm aTerm mTerm vTerm :: Γ) Δ := by
  let d0 := max aTerm.maxVar (max mTerm.maxVar vTerm.maxVar) + 1
  let guardM := SigmaB0Form.eq (.var d0) (.var d0)
  refine v0Cut1 guardM
    (v0W (v0ArithTrue guardM rfl fun _ _ => by simp [satArithAtom, guardM]) (by v0mem) (by v0mem))
    (v0SwapL _ _ ?_)
  exact v0BExElim d0 (.add (.add aTerm aTerm) .one) _
    (fun d => .and (pow2PropForm (.var d))
      (.and (.le (.mul mTerm (.var d)) vTerm) (.lt vTerm (.mul (.add mTerm .one) (.var d)))))
    (fun d _ =>
      ⟨sameArithShapeEnv_pow2 [] (updateEnv NumTerm.var d0 (.var d)) NumTerm.var (.var d0) (.var d)
         (fun _ _ _ => by simp [evalSub, updateEnv]),
       ⟨fun ρ L _ => by
          have hm := evalSub_upd1_fresh d0 (t := mTerm) (by dsimp only [d0]; omega) (.var d) ρ L
          have hv := evalSub_upd1_fresh d0 (t := vTerm) (by dsimp only [d0]; omega) (.var d) ρ L
          dsimp only [evalSub, NumTerm.evalLen] at hm hv ⊢; rw [hm, hv, updateEnv_same]; rfl,
        fun ρ L _ => by
          have hm := evalSub_upd1_fresh d0 (t := mTerm) (by dsimp only [d0]; omega) (.var d) ρ L
          have hv := evalSub_upd1_fresh d0 (t := vTerm) (by dsimp only [d0]; omega) (.var d) ρ L
          dsimp only [evalSub, NumTerm.evalLen] at hm hv ⊢; rw [hm, hv, updateEnv_same]; rfl⟩⟩)
    (fun d hd => by
      have hg1 : listMaxVar (guardM :: Γ) < d := lt_of_bQuant_fresh hd
      have hg2 : listMaxVar Δ < d :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hd
      have hd_gt : max aTerm.maxVar (max mTerm.maxVar
          (max vTerm.maxVar (max (listMaxVar Γ) (listMaxVar Δ)))) < d := by
        dsimp only [listMaxVar, guardM, SigmaB0Form.maxVar, NumTerm.maxVar, d0] at hg1
        omega
      exact v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
        (v0W (hbody d hd_gt)
          (by
            intro φ hφ; simp only [List.mem_cons] at hφ ⊢
            rcases hφ with rfl | rfl | rfl | rfl | hG
            · simp
            · simp
            · simp
            · simp
            · simp [hG])
          (fun _ h => h))))))

/-- Leaf characterization of `inHeapForm` in `V⁰`: for `a ≤ m < 2 * a` and `a ≤ v < 2 * a`,
`inHeapForm a m v ↔ m = v`. -/
def v0_inHeap_leaf (aTerm mTerm vTerm : NumTerm) :
    V0ExtProof [.le aTerm mTerm, .lt mTerm (.add aTerm aTerm),
      .le aTerm vTerm, .lt vTerm (.add aTerm aTerm)]
      [(inHeapForm aTerm mTerm vTerm).iff (.eq mTerm vTerm)] := by
  refine .andR _ _ (v0ImpR _ _ ?_) (v0ImpR _ _ ?_)
  · exact v0InHeapElim aTerm mTerm vTerm fun d _ =>
      v0ArithOr (.le (.var d) .one) (.lt .one (.var d)) rfl rfl
        (fun ρ _ => by
          dsimp only [satArithAtom, NumTerm.evalLen]
          by_cases h : ρ d ≤ 1
          · left; exact decide_eq_true h
          · right; exact decide_eq_true (by omega))
        (by
          have hpos : V0ExtProof [pow2PropForm (.var d)] [.lt .zero (.var d)] :=
            v0AndL _ _ (v0W (.ax (.lt .zero (.var d))) (by v0mem) (by v0mem))
          refine v0Cut1 (.lt .zero (.var d)) (v0W hpos (by v0mem) (by v0mem)) ?_
          refine v0Cut1 (.eq (.var d) .one)
            (v0Arith2 (.lt .zero (.var d)) (.le (.var d) .one) (.eq (.var d) .one)
              rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
          exact v0Arith3 (.eq (.var d) .one) (.le (.mul mTerm (.var d)) vTerm)
            (.lt vTerm (.mul (.add mTerm .one) (.var d))) (.eq mTerm vTerm) rfl rfl rfl rfl
            fun ρ L h1 h2 h3 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
              rw [h1, Nat.mul_one] at h2 h3; omega)
        (by
          refine v0Cut1 _ (v0W (v0_pow2_self_even (.var d)) (by v0mem) (by v0mem)) ?_
          let h0 := (NumTerm.var d).maxVar + 1
          have hne : d ≠ h0 := by simp [h0, NumTerm.maxVar]
          exact v0BExElim h0 (.add (.var d) .one) _
            (fun u => .and (.eq (.add (.var u) (.var u)) (.var d)) (pow2PropForm (.var u)))
            (fun u _ =>
              ⟨fun _ _ _ => by dsimp only [h0] at hne ⊢; simp [evalSub, updateEnv_ne _ _ hne],
               sameArithShapeEnv_pow2 [] (updateEnv NumTerm.var h0 (.var u)) NumTerm.var (.var h0) (.var u)
                 (fun _ _ _ => by dsimp only [h0]; simp [evalSub, updateEnv])⟩)
            (fun u _ => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
              (v0Cut1 (.le (.add aTerm aTerm) (.mul mTerm (.var d)))
                (v0Arith3 (.le aTerm mTerm) (.lt .zero (.var u)) (.eq (.add (.var u) (.var u)) (.var d))
                  (.le (.add aTerm aTerm) (.mul mTerm (.var d))) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                    dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
                    have hd2 : 2 ≤ ρ d := by omega
                    have hm2 := Nat.mul_le_mul h1 hd2
                    omega)
                (v0ArithBot3 (.le (.add aTerm aTerm) (.mul mTerm (.var d))) (.le (.mul mTerm (.var d)) vTerm)
                  (.lt vTerm (.add aTerm aTerm)) rfl rfl rfl fun ρ L h1 h2 h3 => by
                    dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)))))))
  · exact v0InHeapWit aTerm mTerm vTerm .one
      (v0Arith2 (.le aTerm vTerm) (.lt vTerm (.add aTerm aTerm))
        (.lt .one (.add (.add aTerm aTerm) .one)) rfl rfl rfl
        fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (v0W v0_pow2_one (by v0mem) (by v0mem))
      (v0Arith1 (.eq mTerm vTerm) (.le (.mul mTerm .one) vTerm) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (v0Arith1 (.eq mTerm vTerm) (.lt vTerm (.mul (.add mTerm .one) .one)) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)

/-- Root coverage of `inHeapForm` in `V⁰`: for `0 < a` and `a ≤ v < 2 * a`, `inHeapForm a 1 v` holds. -/
def v0_inHeap_root (aTerm vTerm : NumTerm) :
    V0ExtProof [.lt .zero aTerm, .le aTerm vTerm, .lt vTerm (.add aTerm aTerm)]
      [inHeapForm aTerm .one vTerm] := by
  let d0 := vTerm.maxVar + 1
  refine v0Cut1 (.lt .zero vTerm)
    (v0Arith2 (.lt .zero aTerm) (.le aTerm vTerm) (.lt .zero vTerm) rfl rfl rfl fun ρ L h1 h2 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
    (v0Cut1 _ (v0W (v0_pow2_bracket vTerm) (by v0mem) (by v0mem)) ?_)
  exact v0BExElim d0 (.add vTerm .one) _
    (fun d => .and (pow2PropForm (.var d)) (.and (.le (.var d) vTerm) (.lt vTerm (.add (.var d) (.var d)))))
    (fun d _ =>
      ⟨sameArithShapeEnv_pow2 [] (updateEnv NumTerm.var d0 (.var d)) NumTerm.var (.var d0) (.var d)
         (fun _ _ _ => by dsimp only [d0]; simp [evalSub, updateEnv]),
       ⟨fun ρ L _ => by
          have hv := evalSub_upd1_fresh d0 (t := vTerm) (by dsimp only [d0]; omega) (.var d) ρ L
          dsimp only [d0, evalSub, NumTerm.evalLen] at hv ⊢; rw [hv, updateEnv_same]; rfl,
        fun ρ L _ => by
          have hv := evalSub_upd1_fresh d0 (t := vTerm) (by dsimp only [d0]; omega) (.var d) ρ L
          dsimp only [d0, evalSub, NumTerm.evalLen] at hv ⊢; rw [hv, updateEnv_same]; rfl⟩⟩)
    (fun d _ => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
      (v0InHeapWit aTerm .one vTerm (.var d)
        (v0Arith2 (.lt (.var d) (.add vTerm .one)) (.lt vTerm (.add aTerm aTerm))
          (.lt (.var d) (.add (.add aTerm aTerm) .one))
          rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (v0W (.ax (pow2PropForm (.var d))) (by v0mem) (by v0mem))
        (v0Arith1 (.le (.var d) vTerm) (.le (.mul .one (.var d)) vTerm) rfl rfl fun ρ L h1 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
        (v0Arith1 (.lt vTerm (.add (.var d) (.var d))) (.lt vTerm (.mul (.add .one .one) (.var d)))
          rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega))))))

/-- Internal-node partition of `inHeapForm` in `V⁰`: for `0 < m < a` and `a ≤ v < 2 * a`,
the child subtrees `2 * m` and `2 * m + 1` are disjoint and partition the subtree of `m`. -/
def v0_inHeap_internal (aTerm mTerm vTerm : NumTerm) :
    V0ExtProof [.lt .zero mTerm, .lt mTerm aTerm, .le aTerm vTerm, .lt vTerm (.add aTerm aTerm)]
      [.and (.neg (.and (inHeapForm aTerm (.add mTerm mTerm) vTerm)
                        (inHeapForm aTerm (.add (.add mTerm mTerm) .one) vTerm)))
            ((inHeapForm aTerm mTerm vTerm).iff
              (.or (inHeapForm aTerm (.add mTerm mTerm) vTerm)
                   (inHeapForm aTerm (.add (.add mTerm mTerm) .one) vTerm)))] := by
  refine .andR _ _ ?_ (.andR _ _ (v0ImpR _ _ ?_) (v0ImpR _ _ ?_))
  · refine .negR _ (v0AndL _ _ (v0InHeapElim aTerm (.add mTerm mTerm) vTerm fun d1 _ =>
      v0W (Γ := inHeapForm aTerm (.add (.add mTerm mTerm) .one) vTerm ::
          [.lt (.var d1) (.add (.add aTerm aTerm) .one), pow2PropForm (.var d1),
           .le (.mul (.add mTerm mTerm) (.var d1)) vTerm,
           .lt vTerm (.mul (.add (.add mTerm mTerm) .one) (.var d1)),
           .lt .zero mTerm, .lt mTerm aTerm, .le aTerm vTerm, .lt vTerm (.add aTerm aTerm)]) (Δ := [])
        (v0InHeapElim aTerm (.add (.add mTerm mTerm) .one) vTerm fun d2 _ => ?_) (by v0mem) (by v0mem)))
    exact v0ArithOr (.le (.var d1) (.var d2)) (.lt (.var d2) (.var d1)) rfl rfl
      (fun ρ _ => by
        dsimp only [satArithAtom, NumTerm.evalLen]
        by_cases h : ρ d1 ≤ ρ d2
        · left; exact decide_eq_true h
        · right; exact decide_eq_true (by omega))
      (v0ArithBot3 (.le (.var d1) (.var d2))
        (.lt vTerm (.mul (.add (.add mTerm mTerm) .one) (.var d1)))
        (.le (.mul (.add (.add mTerm mTerm) .one) (.var d2)) vTerm) rfl rfl rfl fun ρ L h1 h2 h3 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3
          have hm := Nat.mul_le_mul_left (mTerm.evalLen ρ L + mTerm.evalLen ρ L + 1) h1
          omega)
      (v0Cut1 (.le (.add (.var d2) (.var d2)) (.var d1))
        (v0W (v0_pow2_dichotomy (.var d2) (.var d1)) (by v0mem) (by v0mem))
        (v0Cut1 (.le (.mul (.add (.add (.add mTerm mTerm) .one) .one) (.var d2))
            (.mul (.add mTerm mTerm) (.var d1)))
          (v0Arith2 (.lt .zero mTerm) (.le (.add (.var d2) (.var d2)) (.var d1))
            (.le (.mul (.add (.add (.add mTerm mTerm) .one) .one) (.var d2))
              (.mul (.add mTerm mTerm) (.var d1))) rfl rfl rfl fun ρ L h1 h2 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
              set vm := mTerm.evalLen ρ L
              have hle1 : (vm + vm + 1 + 1) * ρ d2 ≤ (vm + vm) * (ρ d2 + ρ d2) := by
                have h2m : vm + vm + 2 ≤ 2 * (vm + vm) := by omega
                have hmul := Nat.mul_le_mul_right (ρ d2) h2m
                simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add] at hmul ⊢; omega
              exact Nat.le_trans hle1 (Nat.mul_le_mul_left (vm + vm) h2))
          (v0ArithBot3 (.le (.mul (.add (.add (.add mTerm mTerm) .one) .one) (.var d2))
              (.mul (.add mTerm mTerm) (.var d1)))
            (.le (.mul (.add mTerm mTerm) (.var d1)) vTerm)
            (.lt vTerm (.mul (.add (.add (.add mTerm mTerm) .one) .one) (.var d2)))
            rfl rfl rfl fun ρ L h1 h2 h3 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)))
  · exact v0InHeapElim aTerm mTerm vTerm fun d _ => by
      have hd_gt1 : V0ExtProof [.lt mTerm aTerm, .le aTerm vTerm,
          .lt vTerm (.mul (.add mTerm .one) (.var d))] [.lt .one (.var d)] :=
        v0Arith3 (.lt mTerm aTerm) (.le aTerm vTerm)
          (.lt vTerm (.mul (.add mTerm .one) (.var d))) (.lt .one (.var d)) rfl rfl rfl rfl
          fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
            by_cases hd1 : ρ d ≤ 1
            · have hm := Nat.mul_le_mul_left (mTerm.evalLen ρ L + 1) hd1
              rw [Nat.mul_one] at hm; omega
            · omega
      refine v0Cut1 (.lt .one (.var d)) (v0W hd_gt1 (by v0mem) (by v0mem))
        (v0Cut1 _ (v0W (v0_pow2_self_even (.var d)) (by v0mem) (by v0mem)) ?_)
      let h0 := (NumTerm.var d).maxVar + 1
      have hne : d ≠ h0 := by simp [h0, NumTerm.maxVar]
      exact v0BExElim h0 (.add (.var d) .one) _
        (fun u => .and (.eq (.add (.var u) (.var u)) (.var d)) (pow2PropForm (.var u)))
        (fun u _ =>
          ⟨fun _ _ _ => by dsimp only [h0] at hne ⊢; simp [evalSub, updateEnv_ne _ _ hne],
           sameArithShapeEnv_pow2 [] (updateEnv NumTerm.var h0 (.var u)) NumTerm.var (.var h0) (.var u)
             (fun _ _ _ => by dsimp only [h0]; simp [evalSub, updateEnv])⟩)
        (fun u _ => v0SwapL _ _ (v0AndL _ _
          (v0ArithOr (.lt vTerm (.mul (.add (.add mTerm mTerm) .one) (.var u)))
            (.le (.mul (.add (.add mTerm mTerm) .one) (.var u)) vTerm) rfl rfl
            (fun ρ L => by
              dsimp only [satArithAtom, NumTerm.evalLen]
              by_cases h : vTerm.evalLen ρ L < ((mTerm.evalLen ρ L + mTerm.evalLen ρ L) + 1) * ρ u
              · left; exact decide_eq_true h
              · right; exact decide_eq_true (by omega))
            (.orR₁ _ _ (v0InHeapWit aTerm (.add mTerm mTerm) vTerm (.var u)
              (v0Arith2 (.eq (.add (.var u) (.var u)) (.var d))
                (.lt (.var d) (.add (.add aTerm aTerm) .one))
                (.lt (.var u) (.add (.add aTerm aTerm) .one)) rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
              (v0W (.ax (pow2PropForm (.var u))) (by v0mem) (by v0mem))
              (v0Arith2 (.eq (.add (.var u) (.var u)) (.var d)) (.le (.mul mTerm (.var d)) vTerm)
                (.le (.mul (.add mTerm mTerm) (.var u)) vTerm) rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                  rw [← h1, Nat.mul_add] at h2; rw [Nat.add_mul]; omega)
              (v0W (.ax (.lt vTerm (.mul (.add (.add mTerm mTerm) .one) (.var u)))) (by v0mem) (by v0mem))))
            (.orR₂ _ _ (v0InHeapWit aTerm (.add (.add mTerm mTerm) .one) vTerm (.var u)
              (v0Arith2 (.eq (.add (.var u) (.var u)) (.var d))
                (.lt (.var d) (.add (.add aTerm aTerm) .one))
                (.lt (.var u) (.add (.add aTerm aTerm) .one)) rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
              (v0W (.ax (pow2PropForm (.var u))) (by v0mem) (by v0mem))
              (v0W (.ax (.le (.mul (.add (.add mTerm mTerm) .one) (.var u)) vTerm)) (by v0mem) (by v0mem))
              (v0Arith2 (.eq (.add (.var u) (.var u)) (.var d))
                (.lt vTerm (.mul (.add mTerm .one) (.var d)))
                (.lt vTerm (.mul (.add (.add (.add mTerm mTerm) .one) .one) (.var u)))
                rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                  rw [← h1] at h2
                  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at h2 ⊢; omega))))))
  · exact .orL _ _
      (v0InHeapElim aTerm (.add mTerm mTerm) vTerm fun u _ =>
        v0InHeapWit aTerm mTerm vTerm (.add (.var u) (.var u))
          (v0Arith3 (.lt .zero mTerm) (.le (.mul (.add mTerm mTerm) (.var u)) vTerm)
            (.lt vTerm (.add aTerm aTerm))
            (.lt (.add (.var u) (.var u)) (.add (.add aTerm aTerm) .one))
            rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
              have hm : 2 ≤ mTerm.evalLen ρ L + mTerm.evalLen ρ L := by omega
              have hmul := Nat.mul_le_mul_right (ρ u) hm
              rw [Nat.two_mul] at hmul; omega)
          (v0W (v0_pow2_double (.var u)) (by v0mem) (by v0mem))
          (v0Arith1 (.le (.mul (.add mTerm mTerm) (.var u)) vTerm)
            (.le (.mul mTerm (.add (.var u) (.var u))) vTerm) rfl rfl fun ρ L h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
              rw [Nat.add_mul] at h1; rw [Nat.mul_add]; exact h1)
          (v0Arith1 (.lt vTerm (.mul (.add (.add mTerm mTerm) .one) (.var u)))
            (.lt vTerm (.mul (.add mTerm .one) (.add (.var u) (.var u)))) rfl rfl fun ρ L h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
              simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at h1 ⊢; omega))
      (v0InHeapElim aTerm (.add (.add mTerm mTerm) .one) vTerm fun u _ =>
        v0InHeapWit aTerm mTerm vTerm (.add (.var u) (.var u))
          (v0Arith3 (.lt .zero mTerm) (.le (.mul (.add (.add mTerm mTerm) .one) (.var u)) vTerm)
            (.lt vTerm (.add aTerm aTerm))
            (.lt (.add (.var u) (.var u)) (.add (.add aTerm aTerm) .one))
            rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
              have hm : 2 ≤ mTerm.evalLen ρ L + mTerm.evalLen ρ L + 1 := by omega
              have hmul := Nat.mul_le_mul_right (ρ u) hm
              rw [Nat.two_mul] at hmul; omega)
          (v0W (v0_pow2_double (.var u)) (by v0mem) (by v0mem))
          (v0Arith1 (.le (.mul (.add (.add mTerm mTerm) .one) (.var u)) vTerm)
            (.le (.mul mTerm (.add (.var u) (.var u))) vTerm) rfl rfl fun ρ L h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
              simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at h1 ⊢; omega)
          (v0Arith1 (.lt vTerm (.mul (.add (.add (.add mTerm mTerm) .one) .one) (.var u)))
            (.lt vTerm (.mul (.add mTerm .one) (.add (.var u) (.var u)))) rfl rfl fun ρ L h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
              simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at h1 ⊢; omega))

/-- Relational bit-vector shape correspondence under symbolic substitutions `(s₁, s₂)`. -/
def SameBVEnv (C : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm) (A₁ A₂ : BitVecForm) : Prop :=
  ∀ (u₁ u₂ : Nat → NumTerm) (t₁ t₂ : NumTerm),
    (∀ y ≤ A₁.boundVar, ∀ ρ L, satArithList C ρ L → (u₁ y).evalLen ρ L = (s₁ y).evalLen ρ L) →
    (∀ y ≤ A₂.boundVar, ∀ ρ L, satArithList C ρ L → (u₂ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
    (∀ ρ L, satArithList C ρ L → evalSub u₁ ρ L t₁ = evalSub u₂ ρ L t₂) →
    SameArithShapeEnv C u₁ u₂ (A₁.bitAt t₁) (A₂.bitAt t₂)

/-- Reflexivity of `SameBVEnv` when `(s₁, s₂)` agree up to `A.boundVar`. -/
theorem sameBVEnv_refl {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} (A : BitVecForm)
    (h : ∀ y ≤ A.boundVar, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) :
    SameBVEnv C s₁ s₂ A A :=
  fun u₁ u₂ t₁ t₂ hu1 hu2 ht => A.bitAt_shape C u₁ u₂ t₁ t₂
    (fun y hy ρ L hC => (hu1 y hy ρ L hC).trans ((h y hy ρ L hC).trans (hu2 y hy ρ L hC).symm)) ht

/-- `SameBVEnv` congruence for `rowBV Y`. -/
theorem sameBVEnv_rowBV {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} (Y : Nat)
    (r₁ r₂ w₁ w₂ : NumTerm)
    (hr : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L r₁ = evalSub s₂ ρ L r₂)
    (hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L w₁ = evalSub s₂ ρ L w₂) :
    SameBVEnv C s₁ s₂ (rowBV Y r₁ w₁) (rowBV Y r₂ w₂) := by
  intro u₁ u₂ t₁ t₂ hu1 hu2 ht
  refine ⟨rfl, fun ρ L hC => ?_⟩
  have hr1 := evalSub_congr u₁ s₁ ρ L r₁ fun y hy => hu1 y (Nat.le_trans hy (Nat.le_max_left _ _)) ρ L hC
  have hr2 := evalSub_congr u₂ s₂ ρ L r₂ fun y hy => hu2 y (Nat.le_trans hy (Nat.le_max_left _ _)) ρ L hC
  have hw1 := evalSub_congr u₁ s₁ ρ L w₁ fun y hy => hu1 y (Nat.le_trans hy (Nat.le_max_right _ _)) ρ L hC
  have hw2 := evalSub_congr u₂ s₂ ρ L w₂ fun y hy => hu2 y (Nat.le_trans hy (Nat.le_max_right _ _)) ρ L hC
  have hr' := hr ρ L hC; have hw' := hw ρ L hC; have ht' := ht ρ L hC
  dsimp only [evalSub, NumTerm.evalLen] at hr1 hr2 hw1 hw2 hr' hw' ht' ⊢
  rw [hr1, hr', ← hr2, hw1, hw', ← hw2, ht']

/-- `SameBVEnv` congruence for `negBV`. -/
theorem sameBVEnv_negBV {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {A₁ A₂ : BitVecForm}
    (hA : SameBVEnv C s₁ s₂ A₁ A₂) : SameBVEnv C s₁ s₂ (negBV A₁) (negBV A₂) := hA

/-- `SameArithShapeEnv` congruence for `carryForm` across `SameBVEnv`-related bit-vectors. -/
theorem sameArithShapeEnv_carry2 {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {A₁ A₂ B₁ B₂ : BitVecForm} {k₁ k₂ : NumTerm}
    (hA : SameBVEnv C s₁ s₂ A₁ A₂) (hB : SameBVEnv C s₁ s₂ B₁ B₂)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂) :
    SameArithShapeEnv C s₁ s₂ (carryForm A₁ B₁ k₁) (carryForm A₂ B₂ k₂) := by
  dsimp only [carryForm]
  refine ⟨hk, fun sj => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact hA (updateEnv s₁ _ sj) (updateEnv s₂ _ sj) _ _
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by simp [evalSub, updateEnv])
  · exact hB (updateEnv s₁ _ sj) (updateEnv s₂ _ sj) _ _
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by simp [evalSub, updateEnv])
  · refine ⟨fun ρ L hC => by
        rw [evalSub_congr _ s₁ ρ L k₁ (fun y hy => by rw [updateEnv_ne _ _ (by omega)]),
            evalSub_congr _ s₂ ρ L k₂ (fun y hy => by rw [updateEnv_ne _ _ (by omega)])]
        exact hk ρ L hC,
      fun sr => ⟨fun _ _ _ => by
          have hne1 : max (max A₁.boundVar B₁.boundVar) k₁.maxVar + 1 ≠
              max (max A₁.boundVar B₁.boundVar) k₁.maxVar + 1 + 1 := by omega
          have hne2 : max (max A₂.boundVar B₂.boundVar) k₂.maxVar + 1 ≠
              max (max A₂.boundVar B₂.boundVar) k₂.maxVar + 1 + 1 := by omega
          dsimp only [evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ hne1, updateEnv_ne _ _ hne2, updateEnv_same, updateEnv_same,
              updateEnv_same, updateEnv_same],
        hA (updateEnv (updateEnv s₁ _ sj) _ sr) (updateEnv (updateEnv s₂ _ sj) _ sr) _ _
          (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
          (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
          (fun _ _ _ => by simp [evalSub, updateEnv]),
        hB (updateEnv (updateEnv s₁ _ sj) _ sr) (updateEnv (updateEnv s₂ _ sj) _ sr) _ _
          (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
          (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
          (fun _ _ _ => by simp [evalSub, updateEnv])⟩⟩

/-- `SameBVEnv` congruence for `binSumBV`. -/
theorem sameBVEnv_binSumBV {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {A₁ A₂ B₁ B₂ : BitVecForm}
    (hA : SameBVEnv C s₁ s₂ A₁ A₂) (hB : SameBVEnv C s₁ s₂ B₁ B₂) :
    SameBVEnv C s₁ s₂ (binSumBV A₁ B₁) (binSumBV A₂ B₂) := by
  intro u₁ u₂ t₁ t₂ hu1 hu2 ht
  have hAu : SameBVEnv C u₁ u₂ A₁ A₂ := fun v₁ v₂ q₁ q₂ hv1 hv2 hq =>
    hA v₁ v₂ q₁ q₂
      (fun y hy ρ L hC => (hv1 y hy ρ L hC).trans (hu1 y (by dsimp only [binSumBV]; omega) ρ L hC))
      (fun y hy ρ L hC => (hv2 y hy ρ L hC).trans (hu2 y (by dsimp only [binSumBV]; omega) ρ L hC)) hq
  have hBu : SameBVEnv C u₁ u₂ B₁ B₂ := fun v₁ v₂ q₁ q₂ hv1 hv2 hq =>
    hB v₁ v₂ q₁ q₂
      (fun y hy ρ L hC => (hv1 y hy ρ L hC).trans (hu1 y (by dsimp only [binSumBV]; omega) ρ L hC))
      (fun y hy ρ L hC => (hv2 y hy ρ L hC).trans (hu2 y (by dsimp only [binSumBV]; omega) ρ L hC)) hq
  have ha := hAu u₁ u₂ t₁ t₂ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ht
  have hb := hBu u₁ u₂ t₁ t₂ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ht
  have hc := sameArithShapeEnv_carry2 hAu hBu ht
  exact ⟨⟨⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩, hc⟩, ⟨⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩, hc⟩⟩

/-- `SameArithShapeEnv` congruence for `binEqForm` across `SameBVEnv`-related bit-vectors. -/
theorem sameArithShapeEnv_binEq2 {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {A₁ A₂ B₁ B₂ : BitVecForm} {w₁ w₂ : NumTerm}
    (hA : SameBVEnv C s₁ s₂ A₁ A₂) (hB : SameBVEnv C s₁ s₂ B₁ B₂)
    (hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L w₁ = evalSub s₂ ρ L w₂) :
    SameArithShapeEnv C s₁ s₂ (binEqForm A₁ B₁ w₁) (binEqForm A₂ B₂ w₂) := by
  let k₁ := max (max A₁.boundVar B₁.boundVar) w₁.maxVar + 1
  let k₂ := max (max A₂.boundVar B₂.boundVar) w₂.maxVar + 1
  dsimp only [binEqForm]
  refine ⟨hw, fun sk => ?_⟩
  have ha := hA (updateEnv s₁ k₁ sk) (updateEnv s₂ k₂ sk) (.var k₁) (.var k₂)
    (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k₁]; omega)])
    (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k₂]; omega)])
    (fun _ _ _ => by dsimp only [k₁, k₂, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
  have hb := hB (updateEnv s₁ k₁ sk) (updateEnv s₂ k₂ sk) (.var k₁) (.var k₂)
    (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k₁]; omega)])
    (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k₂]; omega)])
    (fun _ _ _ => by dsimp only [k₁, k₂, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
  exact ⟨⟨ha, hb⟩, ⟨hb, ha⟩⟩

/-- `SameArithShapeEnv` congruence for `binLeForm` across `SameBVEnv`-related bit-vectors. -/
theorem sameArithShapeEnv_binLe2 {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {A₁ A₂ B₁ B₂ : BitVecForm} {w₁ w₂ : NumTerm}
    (hA : SameBVEnv C s₁ s₂ A₁ A₂) (hB : SameBVEnv C s₁ s₂ B₁ B₂)
    (hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L w₁ = evalSub s₂ ρ L w₂) :
    SameArithShapeEnv C s₁ s₂ (binLeForm A₁ B₁ w₁) (binLeForm A₂ B₂ w₂) :=
  sameArithShapeEnv_carry2 hA (sameBVEnv_negBV hB) hw

/-- Clean `Σ^B_0`-induction combinator for parameterized `SigmaB0Form` families. -/
def v0IndClean {Γ : List SigmaB0Form} (x : Nat) (mkPhi : NumTerm → SigmaB0Form) (t : NumTerm)
    (hshape : ∀ s : NumTerm,
      SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var (mkPhi (.var x)) (mkPhi s))
    (hbase : V0ExtProof Γ [mkPhi .zero])
    (hstep : ∀ z : Nat, max (mkPhi (.var x)).maxVar (listMaxVar Γ) < z →
      V0ExtProof (mkPhi (.var z) :: Γ) [mkPhi (.add (.var z) .one)]) :
    V0ExtProof Γ [mkPhi t] := by
  let z := max (mkPhi (.var x)).maxVar (listMaxVar Γ) + 1
  have hz : max (mkPhi (.var x)).maxVar (listMaxVar Γ) < z := Nat.lt_succ_self _
  have hsh : ∀ s : NumTerm,
      V0ExtProof [(mkPhi (.var x)).substNum x s] [mkPhi s] ×
      V0ExtProof [mkPhi s] [(mkPhi (.var x)).substNum x s] := fun s =>
    v0SubstShape x s (mkPhi (.var x)) (mkPhi s) (hshape s)
  have hb' : V0ExtProof Γ [(mkPhi (.var x)).substNum x .zero] :=
    v0Cut1 (mkPhi .zero) hbase (v0W (hsh .zero).2 (by v0mem) (by v0mem))
  have hs' : V0ExtProof ((mkPhi (.var x)).substNum x (.var z) :: Γ)
      [(mkPhi (.var x)).substNum x (.add (.var z) .one)] :=
    v0Cut1 (mkPhi (.var z)) (v0W (hsh (.var z)).1 (by v0mem) (by v0mem))
      (v0Cut1 (mkPhi (.add (.var z) .one)) (v0W (hstep z hz) (by v0mem) (by v0mem))
        (v0W (hsh (.add (.var z) .one)).2 (by v0mem) (by v0mem)))
  have hind := V0ExtProof.ind x z t (mkPhi (.var x))
    ⟨by dsimp only [z]; omega,
     fun γ hγ => Nat.lt_of_le_of_lt (mem_maxVar_le_listMaxVar hγ) (by dsimp only [z]; omega),
     fun _ h => (List.not_mem_nil h).elim⟩ hb' hs'
  exact v0Cut1 ((mkPhi (.var x)).substNum x t) hind (v0W (hsh t).1 (by v0mem) (by v0mem))

/-- Instantiates `bfvForm spec U` at fresh numeric variables `(m, j)` above `bfvBMax spec`. -/
def bfvUseForm (spec : BFVSpec) (U m j : Nat)
    (hm_b : bfvBMax spec < m) (hj_b : bfvBMax spec < j) :
    V0ExtProof [bfvForm spec U, .lt (.var m) (bfvTwoA spec), .lt (.var j) spec.wTerm]
      [bfvClauseMJ spec U m j] := by
  have hbp := bfvBMax_props spec
  have hmj := spec.vars_distinct.1; have haF := spec.aTerm_fresh; have hwF := spec.wTerm_fresh
  have hm_j : m ≠ spec.jVar := by omega
  refine v0BAllUse spec.mVar (bfvTwoA spec) (.var m) _
    (.bAll spec.jVar spec.wTerm ((bfvClause spec U).substNum spec.mVar (.var m)))
    ⟨fun ρ L _ => evalSub_upd1_fresh spec.mVar (by omega) (.var m) ρ L,
      fun sj => by
        rw [updateEnv_swap NumTerm.var hmj]
        exact sameArithShapeEnv_substNum_env spec.mVar m (bfvClause spec U)
          (updateEnv NumTerm.var spec.jVar sj) (by simp [updateEnv, hm_j])⟩
    (v0W (.ax (.lt (.var m) (bfvTwoA spec))) (by v0mem) (by v0mem)) ?_
  exact v0BAllUse spec.jVar spec.wTerm (.var j) _ (bfvClauseMJ spec U m j)
    (bfvClauseM_to_MJ spec U m j hm_b hj_b)
    (v0W (.ax (.lt (.var j) spec.wTerm)) (by v0mem) (by v0mem))
    (v0W (.ax _) (by v0mem) (by v0mem))

/-- Introduces a fresh variable `v > bound` equated with `t` in the antecedent of `V0ExtProof`. -/
def v0LetVar {Γ Δ : List SigmaB0Form} (t : NumTerm) (bound : Nat)
    (hbody : ∀ v : Nat, max bound (max t.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < v →
      V0ExtProof (.eq (.var v) t :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let v0 := t.maxVar + 1
  let guardB := SigmaB0Form.eq (.var bound) (.var bound)
  have hex : V0ExtProof [] [.bEx v0 (.add t .one) (.eq (.var v0) t)] :=
    v0BExWit v0 (.add t .one) t (.eq (.var v0) t) (.eq t t)
      (fun ρ L _ => by
        have ht := evalSub_upd1_fresh v0 (t := t) (by dsimp only [v0]; omega) t ρ L
        dsimp only [v0, evalSub, NumTerm.evalLen] at ht ⊢; rw [ht, updateEnv_same])
      (v0ArithTrue (.lt t (.add t .one)) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
      (v0ArithTrue (.eq t t) rfl fun _ _ => by simp [satArithAtom])
  refine v0Cut1 guardB
    (v0W (v0ArithTrue guardB rfl fun _ _ => by simp [satArithAtom, guardB]) (by v0mem) (by v0mem))
    (v0Cut1 _ (v0W hex (by v0mem) (by v0mem)) ?_)
  exact v0BExElim v0 (.add t .one) (.eq (.var v0) t) (fun v => .eq (.var v) t)
    (fun v _ => fun ρ L _ => by
      have ht := evalSub_upd1_fresh v0 (t := t) (by dsimp only [v0]; omega) (.var v) ρ L
      dsimp only [v0, evalSub, NumTerm.evalLen] at ht ⊢; rw [ht, updateEnv_same]; rfl)
    (fun v hv => by
      have hg1 : listMaxVar (guardB :: Γ) < v := lt_of_bQuant_fresh hv
      have hg2 : listMaxVar Δ < v :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hv
      have hvb : max bound (max t.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < v := by
        have htv : (NumTerm.add t .one).maxVar < v := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hv
        dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg1 htv; omega
      exact v0W (hbody v hvb)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hG
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hG)))
        (fun _ h => h))

/-- Eliminates `a ≤ b` into a fresh difference witness `u < b + 1` with `b = a + u`. -/
def v0SubElim {Γ Δ : List SigmaB0Form} (a b : NumTerm) (bound : Nat)
    (hle : V0ExtProof Γ (.le a b :: Δ))
    (hbody : ∀ u : Nat, max bound (max a.maxVar (max b.maxVar (max (listMaxVar Γ) (listMaxVar Δ)))) < u →
      V0ExtProof (.lt (.var u) (.add b .one) :: .eq b (.add a (.var u)) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let u0 := max a.maxVar b.maxVar + 1
  let guardB := SigmaB0Form.eq (.var bound) (.var bound)
  refine .cut (.le a b) (v0W hle (fun _ h => h) (by v0mem))
    (v0Cut1 guardB (v0W (v0ArithTrue guardB rfl fun _ _ => by simp [satArithAtom, guardB]) (by v0mem) (by v0mem))
      (v0Cut1 _ (v0W (v0_sub_exists a b) (by v0mem) (by v0mem)) ?_))
  exact v0BExElim u0 (.add b .one) (.eq b (.add a (.var u0))) (fun u => .eq b (.add a (.var u)))
    (fun u _ => fun ρ L _ => by
      have ha := evalSub_upd1_fresh u0 (t := a) (by dsimp only [u0]; omega) (.var u) ρ L
      have hb := evalSub_upd1_fresh u0 (t := b) (by dsimp only [u0]; omega) (.var u) ρ L
      dsimp only [u0, evalSub, NumTerm.evalLen] at ha hb ⊢; rw [ha, hb, updateEnv_same]; rfl)
    (fun u hu => by
      have hg1 : listMaxVar (guardB :: .le a b :: Γ) < u := lt_of_bQuant_fresh hu
      have hg2 : listMaxVar Δ < u :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hu
      have hub : max bound (max a.maxVar (max b.maxVar (max (listMaxVar Γ) (listMaxVar Δ)))) < u := by
        dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg1; omega
      exact v0W (hbody u hub)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h1
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp h1 with rfl | hG
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hG))))
        (fun _ h => h))

/-- Base numeric-variable bound for `csaBFVSpec`. -/
abbrev csaBase (nTerm wTerm : NumTerm) : Nat := max nTerm.maxVar wTerm.maxVar
/-- Tree-node variable of `csaBFVSpec`. -/
abbrev csaMVar (nTerm wTerm : NumTerm) : Nat := csaBase nTerm wTerm + 1
/-- Bit-offset variable of `csaBFVSpec`. -/
abbrev csaJVar (nTerm wTerm : NumTerm) : Nat := csaBase nTerm wTerm + 2
/-- Slot-quantifier variable of `csaBFVSpec`. -/
abbrev csaSVar (nTerm wTerm : NumTerm) : Nat := csaBase nTerm wTerm + 3
/-- Leaf-index variable of `csaBFVSpec`. -/
abbrev csaLVar (nTerm wTerm : NumTerm) : Nat := csaBase nTerm wTerm + 4
/-- Child-wire offset variable of `csaBFVSpec`. -/
abbrev csaDVar (nTerm wTerm : NumTerm) : Nat := csaBase nTerm wTerm + 5
/-- Leaf count `nTerm + 1` of `csaBFVSpec`. -/
abbrev csaATerm (nTerm : NumTerm) : NumTerm := .add nTerm .one
/-- Doubled leaf count `2 * (nTerm + 1)` of `csaBFVSpec`. -/
abbrev csaTwoA (nTerm : NumTerm) : NumTerm := .add (csaATerm nTerm) (csaATerm nTerm)
/-- Node bit-width `2 * (nTerm + 1) * wTerm` of `csaBFVSpec`. -/
abbrev csaWBfv (nTerm wTerm : NumTerm) : NumTerm := .mul (csaTwoA nTerm) wTerm

/-- Carry-save sum-lane `wTerm`-bit vector `A_{m, p}` inside `Z`. -/
abbrev csaABV (Z : Nat) (aTerm wTerm mTerm pTerm : NumTerm) : BitVecForm :=
  rowBV Z (.add (.mul mTerm (.add aTerm aTerm)) (.add pTerm pTerm)) wTerm

/-- Carry-save carry-lane `wTerm`-bit vector `B_{m, p}` inside `Z`. -/
abbrev csaBBV (Z : Nat) (aTerm wTerm mTerm pTerm : NumTerm) : BitVecForm :=
  rowBV Z (.add (.mul mTerm (.add aTerm aTerm)) (.add (.add pTerm pTerm) .one)) wTerm

/-- Combined value `A_{m, p} + B_{m, p}` at tree node `m` and prefix `p`. -/
abbrev csaSumBV (Z : Nat) (aTerm wTerm mTerm pTerm : NumTerm) : BitVecForm :=
  binSumBV (csaABV Z aTerm wTerm mTerm pTerm) (csaBBV Z aTerm wTerm mTerm pTerm)

/-- Arithmetic predicate identifying odd-slot (`B`-lane) bit offsets in `csaBFVSpec`. -/
def csaOddAt (nTerm wTerm jTerm : NumTerm) : SigmaB0Form :=
  let s := csaSVar nTerm wTerm
  .bEx s (csaATerm nTerm)
    (.and (.le (.mul (.add (.add (.var s) (.var s)) .one) wTerm) jTerm)
          (.lt jTerm (.mul (.add (.add (.var s) (.var s)) (.add .one .one)) wTerm)))

/-- Arithmetic predicate asserting within-word bit index `k ≥ 1` in `csaBFVSpec`. -/
def csaRemGe1At (nTerm wTerm jTerm : NumTerm) : SigmaB0Form :=
  let s := csaSVar nTerm wTerm
  .bAll s (csaTwoA nTerm) (.neg (.eq jTerm (.mul (.var s) wTerm)))

/-- Arithmetic predicate asserting within-word bit index `k ≥ 2` in `csaBFVSpec`. -/
def csaRemGe2At (nTerm wTerm jTerm : NumTerm) : SigmaB0Form :=
  let s := csaSVar nTerm wTerm
  .bAll s (csaTwoA nTerm)
    (.and (.neg (.eq jTerm (.mul (.var s) wTerm)))
          (.neg (.eq jTerm (.add (.mul (.var s) wTerm) .one))))

/-- Leaf bit predicate of `csaBFVSpec` at `(mTerm, jTerm)`. -/
def csaLeafAt (X : Nat) (nTerm wTerm mTerm jTerm : NumTerm) : SigmaB0Form :=
  let s := csaSVar nTerm wTerm; let l := csaLVar nTerm wTerm
  .bEx s (csaATerm nTerm) (.bEx l (csaATerm nTerm)
    (.and (.eq jTerm (.mul (.add (.var s) (.var s)) wTerm))
      (.and (.eq mTerm (.add (csaATerm nTerm) (.var l)))
        (.and (.lt (.var l) (.var s)) (.mem (.var l) X)))))

/-- Even-lane guard of tap selector `r` in `csaBFVSpec`. -/
def csaC0At (nTerm wTerm jTerm : NumTerm) (r : Fin 7) : SigmaB0Form :=
  if r.1 < 4 then .neg (csaOddAt nTerm wTerm jTerm)
  else .and (.neg (csaOddAt nTerm wTerm jTerm)) (csaRemGe1At nTerm wTerm jTerm)

/-- Odd-lane guard of tap selector `r` in `csaBFVSpec`. -/
def csaC1At (nTerm wTerm jTerm : NumTerm) (r : Fin 7) : SigmaB0Form :=
  if r.1 < 4 then csaOddAt nTerm wTerm jTerm
  else .and (csaOddAt nTerm wTerm jTerm) (csaRemGe2At nTerm wTerm jTerm)

/-- Even-lane shift offset of tap selector `r` in `csaBFVSpec`. -/
def csaOff0 (r : Fin 7) : NumTerm := if r.1 < 4 then .zero else .one

/-- Odd-lane shift offset of tap selector `r` in `csaBFVSpec`. -/
def csaOff1 (wTerm : NumTerm) (r : Fin 7) : NumTerm :=
  if r.1 < 4 then .add wTerm .one else .add wTerm (.add .one .one)

/-- Target wire expression of tap selector `r` in `csaBFVSpec`. -/
def csaRhsAt (nTerm wTerm jTerm : NumTerm) (r : Fin 7) : NumTerm :=
  let W := csaWBfv nTerm wTerm
  match r.1 with
  | 0 | 4 => jTerm
  | 1 | 5 => .add jTerm wTerm
  | 2 | 6 => .add W jTerm
  | _ => .add (.add W jTerm) wTerm

/-- Tap-`r` child-wire selector formula of `csaBFVSpec`. -/
def csaSelAt (nTerm wTerm jTerm dTerm : NumTerm) (r : Fin 7) : SigmaB0Form :=
  .or (.and (csaC0At nTerm wTerm jTerm r)
            (.eq (.add dTerm (csaOff0 r)) (csaRhsAt nTerm wTerm jTerm r)))
      (.and (csaC1At nTerm wTerm jTerm r)
            (.eq (.add dTerm (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm jTerm r)))

/-- Balanced 4-to-2 Carry-Save Adder `BFVSpec` computing all prefix counts `countOnesPrefix X p`
(`0 ≤ p ≤ nTerm`) simultaneously inside `VNC¹`. -/
def csaBFVSpec (X : Nat) (nTerm wTerm : NumTerm) : BFVSpec where
  mVar := csaMVar nTerm wTerm
  jVar := csaJVar nTerm wTerm
  dVar := csaDVar nTerm wTerm
  vars_distinct := by dsimp only [csaMVar, csaJVar, csaDVar]; omega
  aTerm := csaATerm nTerm
  wTerm := csaWBfv nTerm wTerm
  aTerm_fresh := by dsimp only [csaATerm, csaMVar, csaJVar, csaDVar, csaBase, NumTerm.maxVar]; omega
  wTerm_fresh := by
    dsimp only [csaWBfv, csaTwoA, csaATerm, csaMVar, csaJVar, csaDVar, csaBase, NumTerm.maxVar]; omega
  leaf := csaLeafAt X nTerm wTerm (.var (csaMVar nTerm wTerm)) (.var (csaJVar nTerm wTerm))
  g0 := csaOddAt nTerm wTerm (.var (csaJVar nTerm wTerm))
  g1 := .and (csaOddAt nTerm wTerm (.var (csaJVar nTerm wTerm)))
             (.neg (csaRemGe1At nTerm wTerm (.var (csaJVar nTerm wTerm))))
  g2 := .const true
  sel r := csaSelAt nTerm wTerm (.var (csaJVar nTerm wTerm)) (.var (csaDVar nTerm wTerm)) r
  sel_arith r := by
    rcases r with ⟨rv, hrv⟩
    have h01 : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 ∨ rv = 6 := by omega
    rcases h01 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Any variable strictly above `bfvBMax (csaBFVSpec X nTerm wTerm)` exceeds `csaBase nTerm wTerm + 5`. -/
theorem csaBase_lt_of_bfvBMax {X : Nat} {nTerm wTerm : NumTerm} {v : Nat}
    (hv : bfvBMax (csaBFVSpec X nTerm wTerm) < v) : csaBase nTerm wTerm + 5 < v := by
  have hbp := (bfvBMax_props (csaBFVSpec X nTerm wTerm)).2.2.1
  have hd : (csaBFVSpec X nTerm wTerm).dVar = csaBase nTerm wTerm + 5 := rfl
  rw [hd] at hbp; omega

private theorem csaOddAt_shape (nTerm wTerm j₁ j₂ : NumTerm) (s₁ s₂ : Nat → NumTerm)
    (hn : ∀ y ≤ csaBase nTerm wTerm, ∀ ρ L, (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hj : ∀ ss ρ L, evalSub (updateEnv s₁ (csaSVar nTerm wTerm) ss) ρ L j₁ =
      evalSub (updateEnv s₂ (csaSVar nTerm wTerm) ss) ρ L j₂) :
    SameArithShapeEnv [] s₁ s₂ (csaOddAt nTerm wTerm j₁) (csaOddAt nTerm wTerm j₂) := by
  let s := csaSVar nTerm wTerm
  refine ⟨fun ρ L _ => by
      have hn' := evalSub_congr s₁ s₂ ρ L nTerm (fun y hy => hn y (by dsimp only [csaBase]; omega) ρ L)
      dsimp only [csaATerm, evalSub, NumTerm.evalLen] at hn' ⊢; rw [hn'],
    fun ss => ?_⟩
  have hw : ∀ ρ L, evalSub (updateEnv s₁ s ss) ρ L wTerm = evalSub (updateEnv s₂ s ss) ρ L wTerm :=
    fun ρ L => evalSub_congr _ _ ρ L wTerm fun y hy => by
      have hne : y ≠ s := by dsimp only [s, csaSVar, csaBase]; omega
      rw [updateEnv_ne _ _ hne, updateEnv_ne _ _ hne]
      exact hn y (by dsimp only [csaBase]; omega) ρ L
  exact ⟨fun ρ L _ => by
      have hw' := hw ρ L; have hj' := hj ss ρ L
      dsimp only [s, evalSub, NumTerm.evalLen] at hw' hj' ⊢
      rw [updateEnv_same, updateEnv_same, hw', hj'],
    fun ρ L _ => by
      have hw' := hw ρ L; have hj' := hj ss ρ L
      dsimp only [s, evalSub, NumTerm.evalLen] at hw' hj' ⊢
      rw [updateEnv_same, updateEnv_same, hw', hj']⟩

private theorem csaRemGe1At_shape (nTerm wTerm j₁ j₂ : NumTerm) (s₁ s₂ : Nat → NumTerm)
    (hn : ∀ y ≤ csaBase nTerm wTerm, ∀ ρ L, (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hj : ∀ ss ρ L, evalSub (updateEnv s₁ (csaSVar nTerm wTerm) ss) ρ L j₁ =
      evalSub (updateEnv s₂ (csaSVar nTerm wTerm) ss) ρ L j₂) :
    SameArithShapeEnv [] s₁ s₂ (csaRemGe1At nTerm wTerm j₁) (csaRemGe1At nTerm wTerm j₂) := by
  let s := csaSVar nTerm wTerm
  refine ⟨fun ρ L _ => by
      have hn' := evalSub_congr s₁ s₂ ρ L nTerm (fun y hy => hn y (by dsimp only [csaBase]; omega) ρ L)
      dsimp only [csaTwoA, csaATerm, evalSub, NumTerm.evalLen] at hn' ⊢; rw [hn'],
    fun ss ρ L _ => ?_⟩
  have hw : evalSub (updateEnv s₁ s ss) ρ L wTerm = evalSub (updateEnv s₂ s ss) ρ L wTerm :=
    evalSub_congr _ _ ρ L wTerm fun y hy => by
      have hne : y ≠ s := by dsimp only [s, csaSVar, csaBase]; omega
      rw [updateEnv_ne _ _ hne, updateEnv_ne _ _ hne]; exact hn y (by dsimp only [csaBase]; omega) ρ L
  have hj' := hj ss ρ L
  dsimp only [s, evalSub, NumTerm.evalLen] at hw hj' ⊢; rw [updateEnv_same, updateEnv_same, hw, hj']

private theorem csaRemGe2At_shape (nTerm wTerm j₁ j₂ : NumTerm) (s₁ s₂ : Nat → NumTerm)
    (hn : ∀ y ≤ csaBase nTerm wTerm, ∀ ρ L, (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hj : ∀ ss ρ L, evalSub (updateEnv s₁ (csaSVar nTerm wTerm) ss) ρ L j₁ =
      evalSub (updateEnv s₂ (csaSVar nTerm wTerm) ss) ρ L j₂) :
    SameArithShapeEnv [] s₁ s₂ (csaRemGe2At nTerm wTerm j₁) (csaRemGe2At nTerm wTerm j₂) := by
  let s := csaSVar nTerm wTerm
  refine ⟨fun ρ L _ => by
      have hn' := evalSub_congr s₁ s₂ ρ L nTerm (fun y hy => hn y (by dsimp only [csaBase]; omega) ρ L)
      dsimp only [csaTwoA, csaATerm, evalSub, NumTerm.evalLen] at hn' ⊢; rw [hn'],
    fun ss => ?_⟩
  have hw : ∀ ρ L, evalSub (updateEnv s₁ s ss) ρ L wTerm = evalSub (updateEnv s₂ s ss) ρ L wTerm :=
    fun ρ L => evalSub_congr _ _ ρ L wTerm fun y hy => by
      have hne : y ≠ s := by dsimp only [s, csaSVar, csaBase]; omega
      rw [updateEnv_ne _ _ hne, updateEnv_ne _ _ hne]; exact hn y (by dsimp only [csaBase]; omega) ρ L
  exact ⟨fun ρ L _ => by
      have hw' := hw ρ L; have hj' := hj ss ρ L
      dsimp only [s, evalSub, NumTerm.evalLen] at hw' hj' ⊢
      rw [updateEnv_same, updateEnv_same, hw', hj'],
    fun ρ L _ => by
      have hw' := hw ρ L; have hj' := hj ss ρ L
      dsimp only [s, evalSub, NumTerm.evalLen] at hw' hj' ⊢
      rw [updateEnv_same, updateEnv_same, hw', hj']⟩

private theorem csaSelAt_shape (nTerm wTerm j₁ j₂ d₁ d₂ : NumTerm) (r : Fin 7)
    (s₁ s₂ : Nat → NumTerm)
    (hn : ∀ y ≤ csaBase nTerm wTerm, ∀ ρ L, (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hj : ∀ ρ L, evalSub s₁ ρ L j₁ = evalSub s₂ ρ L j₂)
    (hj_s : ∀ ss ρ L, evalSub (updateEnv s₁ (csaSVar nTerm wTerm) ss) ρ L j₁ =
      evalSub (updateEnv s₂ (csaSVar nTerm wTerm) ss) ρ L j₂)
    (hd : ∀ ρ L, evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂) :
    SameArithShapeEnv [] s₁ s₂ (csaSelAt nTerm wTerm j₁ d₁ r) (csaSelAt nTerm wTerm j₂ d₂ r) := by
  have hodd := csaOddAt_shape nTerm wTerm j₁ j₂ s₁ s₂ hn hj_s
  have hrem1 := csaRemGe1At_shape nTerm wTerm j₁ j₂ s₁ s₂ hn hj_s
  have hrem2 := csaRemGe2At_shape nTerm wTerm j₁ j₂ s₁ s₂ hn hj_s
  have hc0 : SameArithShapeEnv [] s₁ s₂ (csaC0At nTerm wTerm j₁ r) (csaC0At nTerm wTerm j₂ r) := by
    dsimp only [csaC0At]; split_ifs; exact hodd; exact ⟨hodd, hrem1⟩
  have hc1 : SameArithShapeEnv [] s₁ s₂ (csaC1At nTerm wTerm j₁ r) (csaC1At nTerm wTerm j₂ r) := by
    dsimp only [csaC1At]; split_ifs; exact hodd; exact ⟨hodd, hrem2⟩
  have hw : ∀ ρ L, evalSub s₁ ρ L wTerm = evalSub s₂ ρ L wTerm := fun ρ L =>
    evalSub_congr s₁ s₂ ρ L wTerm (fun y hy => hn y (by dsimp only [csaBase]; omega) ρ L)
  have hn_eval : ∀ ρ L, evalSub s₁ ρ L nTerm = evalSub s₂ ρ L nTerm := fun ρ L =>
    evalSub_congr s₁ s₂ ρ L nTerm (fun y hy => hn y (by dsimp only [csaBase]; omega) ρ L)
  have hrhs : ∀ ρ L, evalSub s₁ ρ L (csaRhsAt nTerm wTerm j₁ r) =
      evalSub s₂ ρ L (csaRhsAt nTerm wTerm j₂ r) := fun ρ L => by
    have hj' := hj ρ L; have hw' := hw ρ L; have hn' := hn_eval ρ L
    dsimp only [evalSub] at hj' hw' hn'
    rcases r with ⟨rv, hrv⟩
    have h01 : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 ∨ rv = 6 := by omega
    rcases h01 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [csaRhsAt, csaWBfv, csaTwoA, csaATerm, evalSub, NumTerm.evalLen, hj', hw', hn']
  have hoff0 : ∀ ρ L, evalSub s₁ ρ L (csaOff0 r) = evalSub s₂ ρ L (csaOff0 r) := fun _ _ => by
    dsimp only [csaOff0]; split_ifs <;> rfl
  have hoff1 : ∀ ρ L, evalSub s₁ ρ L (csaOff1 wTerm r) = evalSub s₂ ρ L (csaOff1 wTerm r) := fun ρ L => by
    have hw' := hw ρ L; dsimp only [csaOff1]; split_ifs <;>
      (dsimp only [evalSub, NumTerm.evalLen] at hw' ⊢; rw [hw'])
  exact ⟨⟨hc0, fun ρ L _ => by
      have h1 := hd ρ L; have h2 := hoff0 ρ L; have h3 := hrhs ρ L
      dsimp only [evalSub, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2, h3]⟩,
    ⟨hc1, fun ρ L _ => by
      have h1 := hd ρ L; have h2 := hoff1 ρ L; have h3 := hrhs ρ L
      dsimp only [evalSub, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2, h3]⟩⟩

private def v0IffOfShape (φ₁ φ₂ : SigmaB0Form)
    (h : SameArithShapeEnv [] NumTerm.var NumTerm.var φ₁ φ₂) :
    V0ExtProof [] [φ₁.iff φ₂] :=
  let p := v0ShapeEqCond [] (fun _ hm => (List.not_mem_nil hm).elim) φ₁ φ₂ h
  v0IffR φ₁ φ₂ (v0W p.1 (by v0mem) (by v0mem)) (v0W p.2 (by v0mem) (by v0mem))

/-- Outer `sv`-substitution shape certificate for `csaLeafAt`. -/
theorem csaLeafS_shape (X : Nat) (nTerm wTerm : NumTerm) (m j s : Nat)
    (hm : csaBase nTerm wTerm + 5 < m) (hj : csaBase nTerm wTerm + 5 < j)
    (hs : csaBase nTerm wTerm + 5 < s) :
    let sv := csaSVar nTerm wTerm; let lv := csaLVar nTerm wTerm; let a := csaATerm nTerm
    SameArithShapeEnv [] (updateEnv NumTerm.var sv (.var s)) NumTerm.var
      (.bEx lv a (.and (.eq (.var j) (.mul (.add (.var sv) (.var sv)) wTerm))
        (.and (.eq (.var m) (.add a (.var lv))) (.and (.lt (.var lv) (.var sv)) (.mem (.var lv) X)))))
      (.bEx lv a (.and (.eq (.var j) (.mul (.add (.var s) (.var s)) wTerm))
        (.and (.eq (.var m) (.add a (.var lv))) (.and (.lt (.var lv) (.var s)) (.mem (.var lv) X))))) := by
  let sv := csaSVar nTerm wTerm; let lv := csaLVar nTerm wTerm; let a := csaATerm nTerm
  have hlv_sv : lv ≠ sv := by dsimp only [lv, sv, csaLVar, csaSVar]; omega
  have hj_lv : j ≠ lv := by dsimp only [lv, csaLVar]; omega
  have hj_sv : j ≠ sv := by dsimp only [sv, csaSVar]; omega
  have hm_lv : m ≠ lv := by dsimp only [lv, csaLVar]; omega
  have hm_sv : m ≠ sv := by dsimp only [sv, csaSVar]; omega
  have hs_lv : s ≠ lv := by dsimp only [lv, csaLVar]; omega
  refine ⟨fun ρ L _ => evalSub_upd1_fresh sv (t := a)
      (by dsimp only [a, csaATerm, sv, csaSVar, csaBase, NumTerm.maxVar]; omega) (.var s) ρ L,
    fun sl => ?_⟩
  have hw : ∀ ρ L, evalSub (updateEnv (updateEnv NumTerm.var sv (.var s)) lv sl) ρ L wTerm =
      evalSub (updateEnv NumTerm.var lv sl) ρ L wTerm := fun ρ L =>
    evalSub_congr _ _ ρ L wTerm fun y hy => by
      rw [updateEnv_ne _ _ (by dsimp only [lv, csaLVar, csaBase]; omega),
          updateEnv_ne _ _ (by dsimp only [sv, csaSVar, csaBase]; omega),
          updateEnv_ne _ _ (by dsimp only [lv, csaLVar, csaBase]; omega)]
  have hn : ∀ ρ L, evalSub (updateEnv (updateEnv NumTerm.var sv (.var s)) lv sl) ρ L nTerm =
      evalSub (updateEnv NumTerm.var lv sl) ρ L nTerm := fun ρ L =>
    evalSub_congr _ _ ρ L nTerm fun y hy => by
      rw [updateEnv_ne _ _ (by dsimp only [lv, csaLVar, csaBase]; omega),
          updateEnv_ne _ _ (by dsimp only [sv, csaSVar, csaBase]; omega),
          updateEnv_ne _ _ (by dsimp only [lv, csaLVar, csaBase]; omega)]
  exact ⟨fun ρ L _ => by
      have hw' := hw ρ L; dsimp only [sv, lv, evalSub, NumTerm.evalLen] at hw' ⊢
      rw [updateEnv_ne _ _ hj_lv, updateEnv_ne _ _ hj_sv, updateEnv_ne _ _ hj_lv,
          updateEnv_ne _ _ (Ne.symm hlv_sv), updateEnv_same, updateEnv_ne _ _ hs_lv, hw'],
    ⟨fun ρ L _ => by
        have hn' := hn ρ L; dsimp only [a, csaATerm, sv, lv, evalSub, NumTerm.evalLen] at hn' ⊢
        rw [updateEnv_ne _ _ hm_lv, updateEnv_ne _ _ hm_sv, updateEnv_ne _ _ hm_lv,
            updateEnv_same, updateEnv_same, hn'],
      ⟨fun _ _ _ => by
          dsimp only [sv, lv, evalSub, NumTerm.evalLen]
          rw [updateEnv_same, updateEnv_same, updateEnv_ne _ _ (Ne.symm hlv_sv),
              updateEnv_same, updateEnv_ne _ _ hs_lv],
        ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv]⟩⟩⟩⟩

/-- Inner `lv`-substitution shape certificate for `csaLeafAt`. -/
theorem csaLeafL_shape (X : Nat) (nTerm wTerm : NumTerm) (m j s l : Nat)
    (hm : csaBase nTerm wTerm + 5 < m) (hj : csaBase nTerm wTerm + 5 < j)
    (hs : csaBase nTerm wTerm + 5 < s) :
    let lv := csaLVar nTerm wTerm; let a := csaATerm nTerm
    SameArithShapeEnv [] (updateEnv NumTerm.var lv (.var l)) NumTerm.var
      (.and (.eq (.var j) (.mul (.add (.var s) (.var s)) wTerm))
        (.and (.eq (.var m) (.add a (.var lv))) (.and (.lt (.var lv) (.var s)) (.mem (.var lv) X))))
      (.and (.eq (.var j) (.mul (.add (.var s) (.var s)) wTerm))
        (.and (.eq (.var m) (.add a (.var l))) (.and (.lt (.var l) (.var s)) (.mem (.var l) X)))) := by
  let lv := csaLVar nTerm wTerm; let a := csaATerm nTerm
  have hj_lv : j ≠ lv := by dsimp only [lv, csaLVar]; omega
  have hm_lv : m ≠ lv := by dsimp only [lv, csaLVar]; omega
  have hs_lv : s ≠ lv := by dsimp only [lv, csaLVar]; omega
  exact ⟨fun ρ L _ => by
      have hw := evalSub_upd1_fresh lv (t := wTerm) (by dsimp only [lv, csaLVar, csaBase]; omega) (.var l) ρ L
      dsimp only [lv, evalSub, NumTerm.evalLen] at hw ⊢
      rw [updateEnv_ne _ _ hj_lv, updateEnv_ne _ _ hs_lv, hw]; rfl,
    ⟨fun ρ L _ => by
        have hn := evalSub_upd1_fresh lv (t := nTerm) (by dsimp only [lv, csaLVar, csaBase]; omega) (.var l) ρ L
        dsimp only [a, csaATerm, lv, evalSub, NumTerm.evalLen] at hn ⊢
        rw [updateEnv_ne _ _ hm_lv, updateEnv_same, hn]; rfl,
      ⟨fun _ _ _ => by dsimp only [lv, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_ne _ _ hs_lv]; rfl,
       ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv]⟩⟩⟩⟩

/-- Evaluates `bfvSubMJ spec m j spec.leaf` to `csaLeafAt` in `V⁰`. -/
def v0_csaLeafMJ (X : Nat) (nTerm wTerm : NumTerm) (m j : Nat)
    (hm : bfvBMax (csaBFVSpec X nTerm wTerm) < m)
    (hj : bfvBMax (csaBFVSpec X nTerm wTerm) < j) :
    let spec := csaBFVSpec X nTerm wTerm
    V0ExtProof [] [(bfvSubMJ spec m j spec.leaf).iff
      (csaLeafAt X nTerm wTerm (.var m) (.var j))] := by
  let spec := csaBFVSpec X nTerm wTerm
  have hm_c := csaBase_lt_of_bfvBMax hm
  have hj_c := csaBase_lt_of_bfvBMax hj
  have hmj : spec.mVar ≠ spec.jVar := spec.vars_distinct.1
  have hm_j : m ≠ spec.jVar := by dsimp only [spec, csaBFVSpec, csaJVar]; omega
  let sMJ := updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j)
  have hsub := sameArithShapeEnv_substNum2_env (A := []) (v₂ := j) hmj hm_j spec.leaf NumTerm.var rfl rfl
  let sv := csaSVar nTerm wTerm; let lv := csaLVar nTerm wTerm
  have hsv_m : sv ≠ spec.mVar := by dsimp only [sv, spec, csaBFVSpec, csaSVar, csaMVar]; omega
  have hsv_j : sv ≠ spec.jVar := by dsimp only [sv, spec, csaBFVSpec, csaSVar, csaJVar]; omega
  have hlv_m : lv ≠ spec.mVar := by dsimp only [lv, spec, csaBFVSpec, csaLVar, csaMVar]; omega
  have hlv_j : lv ≠ spec.jVar := by dsimp only [lv, spec, csaBFVSpec, csaLVar, csaJVar]; omega
  have hlv_sv : lv ≠ sv := by dsimp only [lv, sv, csaLVar, csaSVar]; omega
  have hm_sv : m ≠ sv := by dsimp only [sv, csaSVar]; omega
  have hm_lv : m ≠ lv := by dsimp only [lv, csaLVar]; omega
  have hj_sv : j ≠ sv := by dsimp only [sv, csaSVar]; omega
  have hj_lv : j ≠ lv := by dsimp only [lv, csaLVar]; omega
  have hbase_sMJ : ∀ y ≤ csaBase nTerm wTerm, sMJ y = .var y := fun y hy => by
    dsimp only [sMJ, spec, csaBFVSpec, csaMVar, csaJVar]
    rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have hdir : SameArithShapeEnv [] sMJ NumTerm.var spec.leaf
      (csaLeafAt X nTerm wTerm (.var m) (.var j)) := by
    dsimp only [spec, csaBFVSpec, csaLeafAt]
    refine ⟨fun ρ L _ => evalSub_congr sMJ NumTerm.var ρ L (csaATerm nTerm) fun y hy => by
        rw [hbase_sMJ y (by dsimp only [csaATerm, csaBase, NumTerm.maxVar] at hy ⊢; omega)],
      fun ss => ⟨fun ρ L _ => evalSub_congr _ _ ρ L (csaATerm nTerm) fun y hy => by
          have hne : y ≠ sv := by dsimp only [sv, csaSVar, csaATerm, csaBase, NumTerm.maxVar] at hy ⊢; omega
          rw [updateEnv_ne _ _ hne, updateEnv_ne _ _ hne,
            hbase_sMJ y (by dsimp only [csaATerm, csaBase, NumTerm.maxVar] at hy ⊢; omega)],
        fun sl => ?_⟩⟩
    let uL := updateEnv (updateEnv sMJ sv ss) lv sl
    let uR := updateEnv (updateEnv NumTerm.var sv ss) lv sl
    have hw : ∀ ρ L, evalSub uL ρ L wTerm = evalSub uR ρ L wTerm := fun ρ L =>
      evalSub_congr uL uR ρ L wTerm fun y hy => by
        dsimp only [uL, uR]
        rw [updateEnv_ne _ _ (by dsimp only [lv, csaLVar, csaBase]; omega),
            updateEnv_ne _ _ (by dsimp only [sv, csaSVar, csaBase]; omega),
            updateEnv_ne _ _ (by dsimp only [lv, csaLVar, csaBase]; omega),
            updateEnv_ne _ _ (by dsimp only [sv, csaSVar, csaBase]; omega),
            hbase_sMJ y (by dsimp only [csaBase]; omega)]
    have hn : ∀ ρ L, evalSub uL ρ L nTerm = evalSub uR ρ L nTerm := fun ρ L =>
      evalSub_congr uL uR ρ L nTerm fun y hy => by
        dsimp only [uL, uR]
        rw [updateEnv_ne _ _ (by dsimp only [lv, csaLVar, csaBase]; omega),
            updateEnv_ne _ _ (by dsimp only [sv, csaSVar, csaBase]; omega),
            updateEnv_ne _ _ (by dsimp only [lv, csaLVar, csaBase]; omega),
            updateEnv_ne _ _ (by dsimp only [sv, csaSVar, csaBase]; omega),
            hbase_sMJ y (by dsimp only [csaBase]; omega)]
    have huL_j : uL (csaJVar nTerm wTerm) = .var j := by
      dsimp only [uL, sMJ, spec, csaBFVSpec] at hlv_j hsv_j ⊢
      rw [updateEnv_ne _ _ (Ne.symm hlv_j), updateEnv_ne _ _ (Ne.symm hsv_j), updateEnv_same]
    have huR_j : uR j = .var j := by dsimp only [uR]; rw [updateEnv_ne _ _ hj_lv, updateEnv_ne _ _ hj_sv]
    have huL_m : uL (csaMVar nTerm wTerm) = .var m := by
      dsimp only [uL, sMJ, spec, csaBFVSpec] at hlv_m hsv_m hmj ⊢
      rw [updateEnv_ne _ _ (Ne.symm hlv_m), updateEnv_ne _ _ (Ne.symm hsv_m),
          updateEnv_ne _ _ hmj, updateEnv_same]
    have huR_m : uR m = .var m := by dsimp only [uR]; rw [updateEnv_ne _ _ hm_lv, updateEnv_ne _ _ hm_sv]
    have huL_s : uL sv = ss := by dsimp only [uL]; rw [updateEnv_ne _ _ (Ne.symm hlv_sv), updateEnv_same]
    have huR_s : uR sv = ss := by dsimp only [uR]; rw [updateEnv_ne _ _ (Ne.symm hlv_sv), updateEnv_same]
    exact ⟨fun ρ L _ => by
        have hw' := hw ρ L
        dsimp only [sv, lv, uL, uR, evalSub, NumTerm.evalLen] at huL_j huR_j huL_s huR_s hw' ⊢
        rw [huL_j, huR_j, huL_s, huR_s, hw'],
      ⟨fun ρ L _ => by
          have hn' := hn ρ L
          dsimp only [csaATerm, sv, lv, uL, uR, evalSub, NumTerm.evalLen] at huL_m huR_m hn' ⊢
          rw [huL_m, huR_m, updateEnv_same, updateEnv_same, hn'],
        ⟨fun _ _ _ => by
            dsimp only [sv, lv, uL, uR, evalSub, NumTerm.evalLen] at huL_s huR_s ⊢
            rw [updateEnv_same, updateEnv_same, huL_s, huR_s],
          ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv]⟩⟩⟩⟩
  exact v0IffOfShape _ _ (sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsub) hdir)

/-- Evaluates the three opcode bits `(g0, g1, g2)` of `csaBFVSpec` at `(m, j)` in `V⁰`. -/
def v0_csaGateMJ (X : Nat) (nTerm wTerm : NumTerm) (m j : Nat)
    (hm : bfvBMax (csaBFVSpec X nTerm wTerm) < m)
    (hj : bfvBMax (csaBFVSpec X nTerm wTerm) < j) :
    let spec := csaBFVSpec X nTerm wTerm
    V0ExtProof [] [(bfvSubMJ spec m j spec.g0).iff (csaOddAt nTerm wTerm (.var j))] ×
    V0ExtProof [] [(bfvSubMJ spec m j spec.g1).iff
      (.and (csaOddAt nTerm wTerm (.var j)) (.neg (csaRemGe1At nTerm wTerm (.var j))))] ×
    V0ExtProof [] [(bfvSubMJ spec m j spec.g2).iff (.const true)] := by
  let spec := csaBFVSpec X nTerm wTerm
  have hm_c := csaBase_lt_of_bfvBMax hm
  have hj_c := csaBase_lt_of_bfvBMax hj
  have hmj : spec.mVar ≠ spec.jVar := spec.vars_distinct.1
  have hm_j : m ≠ spec.jVar := by dsimp only [spec, csaBFVSpec, csaJVar]; omega
  let sMJ := updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j)
  let sv := csaSVar nTerm wTerm
  have hsv_j : csaJVar nTerm wTerm ≠ sv := by dsimp only [sv, csaSVar, csaJVar]; omega
  have hj_sv : j ≠ sv := by dsimp only [sv, csaSVar]; omega
  have hbase_sMJ : ∀ y ≤ csaBase nTerm wTerm, ∀ ρ L, (sMJ y).evalLen ρ L = ρ y := fun y hy _ _ => by
    dsimp only [sMJ, spec, csaBFVSpec, csaMVar, csaJVar]
    rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]; rfl
  have hj_eq : ∀ ss ρ L, evalSub (updateEnv sMJ sv ss) ρ L (.var (csaJVar nTerm wTerm)) =
      evalSub (updateEnv NumTerm.var sv ss) ρ L (.var j) := fun ss _ _ => by
    dsimp only [sMJ, spec, csaBFVSpec, evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ hsv_j, updateEnv_same, updateEnv_ne _ _ hj_sv]
  have hodd := csaOddAt_shape nTerm wTerm (.var (csaJVar nTerm wTerm)) (.var j) sMJ NumTerm.var hbase_sMJ hj_eq
  have hrem1 := csaRemGe1At_shape nTerm wTerm (.var (csaJVar nTerm wTerm)) (.var j) sMJ NumTerm.var hbase_sMJ hj_eq
  have hsub0 := sameArithShapeEnv_substNum2_env (A := []) (v₂ := j) hmj hm_j spec.g0 NumTerm.var rfl rfl
  have hsub1 := sameArithShapeEnv_substNum2_env (A := []) (v₂ := j) hmj hm_j spec.g1 NumTerm.var rfl rfl
  have hsub2 := sameArithShapeEnv_substNum2_env (A := []) (v₂ := j) hmj hm_j spec.g2 NumTerm.var rfl rfl
  exact ⟨v0IffOfShape _ _ (sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsub0) hodd),
    v0IffOfShape _ _ (sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsub1) ⟨hodd, hrem1⟩),
    v0IffOfShape _ _ (sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsub2) rfl)⟩

private abbrev csaTapCleanBody (X Z : Nat) (nTerm wTerm : NumTerm) (m j : Nat)
    (r : Fin 7) (dTerm : NumTerm) : SigmaB0Form :=
  let spec := csaBFVSpec X nTerm wTerm
  let u := max (bfvDTap spec r) (max m (max j dTerm.maxVar)) + 1
  .and (csaSelAt nTerm wTerm (.var j) dTerm r)
    (.and (.bAll u dTerm (.neg (csaSelAt nTerm wTerm (.var j) (.var u) r)))
      (.mem (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dTerm) Z))

private theorem csaTapBody_shape (X Z : Nat) (nTerm wTerm : NumTerm) (m j : Nat)
    (r : Fin 7) (dTerm : NumTerm)
    (hm : bfvBMax (csaBFVSpec X nTerm wTerm) < m)
    (hj : bfvBMax (csaBFVSpec X nTerm wTerm) < j) :
    let spec := csaBFVSpec X nTerm wTerm
    let d' := bfvDTap spec r
    let cIdx := .add (.mul (.add (.var m) (.var m)) spec.wTerm) (.var spec.dVar)
    SameArithShapeEnv [] (updateEnv NumTerm.var spec.dVar dTerm) NumTerm.var
      (.and (bfvSubMJ spec m j (spec.sel r))
        (.and (.bAll d' (.var spec.dVar)
            (.neg (bfvSubMJ spec m j ((spec.sel r).substNum spec.dVar (.var d')))))
          (.mem cIdx Z)))
      (csaTapCleanBody X Z nTerm wTerm m j r dTerm) := by
  let spec := csaBFVSpec X nTerm wTerm
  have hm_c := csaBase_lt_of_bfvBMax hm
  have hj_c := csaBase_lt_of_bfvBMax hj
  have hmj := spec.vars_distinct.1; have hmd := spec.vars_distinct.2.1; have hjd := spec.vars_distinct.2.2
  have hm_j : m ≠ spec.jVar := by dsimp only [spec, csaBFVSpec, csaJVar]; omega
  have hm_d : m ≠ spec.dVar := by dsimp only [spec, csaBFVSpec, csaDVar]; omega
  have hj_d : j ≠ spec.dVar := by dsimp only [spec, csaBFVSpec, csaDVar]; omega
  let sv := csaSVar nTerm wTerm
  have hsv_j : spec.jVar ≠ sv := by dsimp only [sv, spec, csaBFVSpec, csaSVar, csaJVar]; omega
  have hj_sv : j ≠ sv := by dsimp only [sv, csaSVar]; omega
  refine ⟨?_, ?_, rfl, fun ρ L _ => ?_⟩
  · have hsub := sameArithShapeEnv_substNum2_env (A := []) (v₂ := j) hmj hm_j (spec.sel r)
      (updateEnv NumTerm.var spec.dVar dTerm)
      (updateEnv_ne _ _ hm_d) (updateEnv_ne _ _ hj_d)
    have hdir : SameArithShapeEnv []
        (updateEnv (updateEnv (updateEnv NumTerm.var spec.dVar dTerm) spec.mVar (.var m))
          spec.jVar (.var j))
        NumTerm.var (spec.sel r) (csaSelAt nTerm wTerm (.var j) dTerm r) :=
      csaSelAt_shape nTerm wTerm (.var spec.jVar) (.var j) (.var spec.dVar) dTerm r _ _
        (fun y hy _ _ => by
          dsimp only [spec, csaBFVSpec, csaMVar, csaJVar, csaDVar]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
        (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
        (fun ss _ _ => by
          dsimp only [sv] at hsv_j hj_sv
          dsimp only [evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ hsv_j, updateEnv_same, updateEnv_ne _ _ hj_sv])
        (fun _ _ => by
          dsimp only [evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (Ne.symm hjd), updateEnv_ne _ _ (Ne.symm hmd), updateEnv_same])
    exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsub) hdir
  · let d' := bfvDTap spec r
    let u := max d' (max m (max j dTerm.maxVar)) + 1
    have hd'_lt_m : d' < m := Nat.lt_of_le_of_lt (bfvDTap_le spec r) hm
    have hm_d' : m ≠ d' := by omega
    have hj_d' : j ≠ d' := Nat.ne_of_gt (Nat.lt_of_le_of_lt (bfvDTap_le spec r) hj)
    have hj_u : j ≠ u := by dsimp only [u]; omega
    refine ⟨fun _ _ _ => by simp [evalSub, updateEnv], fun sd' => ?_⟩
    let envBase := updateEnv (updateEnv NumTerm.var spec.dVar dTerm) d' sd'
    have hsubMJ := sameArithShapeEnv_substNum2_env (A := []) (v₂ := j) hmj hm_j
      ((spec.sel r).substNum spec.dVar (.var d')) envBase
      (by dsimp only [envBase]; rw [updateEnv_ne _ _ hm_d', updateEnv_ne _ _ hm_d])
      (by dsimp only [envBase]; rw [updateEnv_ne _ _ hj_d', updateEnv_ne _ _ hj_d])
    let envMJ := updateEnv (updateEnv envBase spec.mVar (.var m)) spec.jVar (.var j)
    have hmv_d' : spec.mVar ≠ d' := by dsimp only [d', bfvDTap]; omega
    have hjv_d' : spec.jVar ≠ d' := by dsimp only [d', bfvDTap]; omega
    have henv_d' : envMJ d' = sd' := by
      dsimp only [envMJ, envBase]
      rw [updateEnv_ne _ _ (Ne.symm hjv_d'), updateEnv_ne _ _ (Ne.symm hmv_d'), updateEnv_same]
    have hsubD : SameArithShapeEnv [] (updateEnv envMJ spec.dVar sd') envMJ
        (spec.sel r) ((spec.sel r).substNum spec.dVar (.var d')) :=
      henv_d' ▸ sameArithShapeEnv_substVar_env spec.dVar d' (spec.sel r) envMJ
    have hdir : SameArithShapeEnv [] (updateEnv envMJ spec.dVar sd') (updateEnv NumTerm.var u sd')
        (spec.sel r) (csaSelAt nTerm wTerm (.var j) (.var u) r) :=
      csaSelAt_shape nTerm wTerm (.var spec.jVar) (.var j) (.var spec.dVar) (.var u) r _ _
        (fun y hy _ _ => by
          have hy_d : y ≠ spec.dVar := by dsimp only [spec, csaBFVSpec, csaDVar]; omega
          have hy_j : y ≠ spec.jVar := by dsimp only [spec, csaBFVSpec, csaJVar]; omega
          have hy_m : y ≠ spec.mVar := by dsimp only [spec, csaBFVSpec, csaMVar]; omega
          have hy_d' : y ≠ d' := by dsimp only [d', bfvDTap, spec, csaBFVSpec, csaDVar]; omega
          have hy_u : y ≠ u := by dsimp only [u]; omega
          dsimp only [envMJ, envBase]
          rw [updateEnv_ne _ _ hy_d, updateEnv_ne _ _ hy_j, updateEnv_ne _ _ hy_m,
              updateEnv_ne _ _ hy_d', updateEnv_ne _ _ hy_d, updateEnv_ne _ _ hy_u])
        (fun _ _ => by
          dsimp only [envMJ, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ hjd, updateEnv_same, updateEnv_ne _ _ hj_u])
        (fun ss _ _ => by
          dsimp only [sv] at hsv_j hj_sv
          dsimp only [envMJ, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ hsv_j, updateEnv_ne _ _ hjd, updateEnv_same,
              updateEnv_ne _ _ hj_sv, updateEnv_ne _ _ hj_u])
        (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
    change SameArithShapeEnv [] envBase (updateEnv NumTerm.var u sd')
      (bfvSubMJ spec m j ((spec.sel r).substNum spec.dVar (.var d')))
      (csaSelAt nTerm wTerm (.var j) (.var u) r)
    exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsubMJ)
      (sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsubD) hdir)
  · have hw := evalSub_upd1_fresh spec.dVar (t := spec.wTerm)
      (by have := spec.wTerm_fresh; omega) dTerm ρ L
    have hw_eq : spec.wTerm = csaWBfv nTerm wTerm := rfl
    dsimp only [evalSub, NumTerm.evalLen] at hw ⊢
    rw [updateEnv_ne _ _ hm_d, hw, hw_eq, updateEnv_same]; rfl

/-- Evaluates `bfvTapMJ` to `false` when neither lane guard holds. -/
def v0_csaTap_none (X Z : Nat) (nTerm wTerm : NumTerm) (m j : Nat) (r : Fin 7)
    (Γ : List SigmaB0Form)
    (hm : bfvBMax (csaBFVSpec X nTerm wTerm) < m)
    (hj : bfvBMax (csaBFVSpec X nTerm wTerm) < j)
    (hno0 : V0ExtProof Γ [.neg (csaC0At nTerm wTerm (.var j) r)])
    (hno1 : V0ExtProof Γ [.neg (csaC1At nTerm wTerm (.var j) r)]) :
    V0ExtProof Γ [(bfvTapMJ (csaBFVSpec X nTerm wTerm) Z m j r).iff (.const false)] := by
  let spec := csaBFVSpec X nTerm wTerm
  refine v0IffR _ _ ?_
    (v0W (buildV0ExtTT (v0EnvOf []) 0 [.const false] [] rfl) (by v0mem) (by v0mem))
  exact v0BExElim spec.dVar (bfvTwoW spec) _
    (fun d => csaTapCleanBody X Z nTerm wTerm m j r (.var d))
    (fun d _ => csaTapBody_shape X Z nTerm wTerm m j r (.var d) hm hj)
    (fun d _ => v0SwapL _ _ (v0AndL _ _
      (v0Cut1 (.neg (csaC0At nTerm wTerm (.var j) r)) (v0W hno0 (by v0mem) (by v0mem))
        (v0Cut1 (.neg (csaC1At nTerm wTerm (.var j) r)) (v0W hno1 (by v0mem) (by v0mem))
          (v0W (buildV0ExtTT
            (v0EnvOf [csaC0At nTerm wTerm (.var j) r,
              .eq (.add (.var d) (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r),
              csaC1At nTerm wTerm (.var j) r,
              .eq (.add (.var d) (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r)]) 4
            [.or (.and (.atom 0) (.atom 1)) (.and (.atom 2) (.atom 3)),
             .neg (.atom 0), .neg (.atom 2)] [.const false] rfl)
            (by v0mem) (by v0mem))))))

private def v0_csaTap_unique (X Z : Nat) (nTerm wTerm : NumTerm) (m j : Nat) (r : Fin 7)
    (dTarget : NumTerm) (Γ : List SigmaB0Form)
    (hm : bfvBMax (csaBFVSpec X nTerm wTerm) < m)
    (hj : bfvBMax (csaBFVSpec X nTerm wTerm) < j)
    (hlt : V0ExtProof Γ [.lt dTarget (bfvTwoW (csaBFVSpec X nTerm wTerm))])
    (huniq : ∀ t : NumTerm, V0ExtProof Γ [(csaSelAt nTerm wTerm (.var j) t r).iff (.eq t dTarget)]) :
    V0ExtProof Γ [(bfvTapMJ (csaBFVSpec X nTerm wTerm) Z m j r).iff
      (.mem (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dTarget) Z)] := by
  let spec := csaBFVSpec X nTerm wTerm
  have hj_c := csaBase_lt_of_bfvBMax hj
  let W := csaWBfv nTerm wTerm
  let cIdx (t : NumTerm) := NumTerm.add (.mul (.add (.var m) (.var m)) W) t
  refine v0IffR _ _ ?_ ?_
  · exact v0BExElim spec.dVar (bfvTwoW spec) _
      (fun d => csaTapCleanBody X Z nTerm wTerm m j r (.var d))
      (fun d _ => csaTapBody_shape X Z nTerm wTerm m j r (.var d) hm hj)
      (fun d _ => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
        (v0Cut1 ((csaSelAt nTerm wTerm (.var j) (.var d) r).iff (.eq (.var d) dTarget))
          (v0W (huniq (.var d)) (by v0mem) (by v0mem))
          (v0Cut1 (.eq (.var d) dTarget)
            (v0W (buildV0ExtTT (v0EnvOf [csaSelAt nTerm wTerm (.var j) (.var d) r, .eq (.var d) dTarget]) 2
              [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0mem) (by v0mem))
            (v0Cut1 (.eq (cIdx (.var d)) (cIdx dTarget))
              (v0Arith1 (.eq (.var d) dTarget) (.eq (cIdx (.var d)) (cIdx dTarget)) rfl rfl fun ρ L h1 => by
                dsimp only [cIdx, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
              (v0Cut1 ((SigmaB0Form.mem (cIdx (.var d)) Z).iff (.mem (cIdx dTarget) Z))
                (v0W (v0_memCong_iff (cIdx (.var d)) (cIdx dTarget) Z) (by v0mem) (by v0mem))
                (v0W (buildV0ExtTT (v0EnvOf [.mem (cIdx (.var d)) Z, .mem (cIdx dTarget) Z]) 2
                  [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0mem) (by v0mem))))))))))
  · let u := max (bfvDTap spec r) (max m (max j dTarget.maxVar)) + 1
    have hj_u : j ≠ u := by dsimp only [u]; omega
    have hj_sv : j ≠ csaSVar nTerm wTerm := by dsimp only [csaSVar]; omega
    refine v0BExWit spec.dVar (bfvTwoW spec) dTarget _
      (csaTapCleanBody X Z nTerm wTerm m j r dTarget)
      (csaTapBody_shape X Z nTerm wTerm m j r dTarget hm hj)
      (v0W hlt (by v0mem) (by v0mem))
      (.andR _ _ ?_ (.andR _ _ ?_ (v0W (.ax (.mem (cIdx dTarget) Z)) (by v0mem) (by v0mem))))
    · exact v0Cut1 ((csaSelAt nTerm wTerm (.var j) dTarget r).iff (.eq dTarget dTarget))
        (v0W (huniq dTarget) (by v0mem) (by v0mem))
        (v0Cut1 (.eq dTarget dTarget)
          (v0W (v0ArithTrue (.eq dTarget dTarget) rfl fun _ _ => by simp [satArithAtom]) (by v0mem) (by v0mem))
          (v0W (buildV0ExtTT (v0EnvOf [csaSelAt nTerm wTerm (.var j) dTarget r, .eq dTarget dTarget]) 2
            [.iff (.atom 0) (.atom 1), .atom 1] [.atom 0] rfl) (by v0mem) (by v0mem)))
    · exact v0BAllIntro u dTarget (.neg (csaSelAt nTerm wTerm (.var j) (.var u) r))
        (fun v => .neg (csaSelAt nTerm wTerm (.var j) (.var v) r))
        (fun v _ => csaSelAt_shape nTerm wTerm (.var j) (.var j) (.var u) (.var v) r _ _
          (fun y hy _ _ => by rw [updateEnv_ne _ _ (by dsimp only [u]; omega)])
          (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hj_u]; rfl)
          (fun ss _ _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ hj_sv, updateEnv_ne _ _ hj_u, updateEnv_ne _ _ hj_sv])
          (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
        (fun v _ =>
          v0Cut1 ((csaSelAt nTerm wTerm (.var j) (.var v) r).iff (.eq (.var v) dTarget))
            (v0W (huniq (.var v)) (by v0mem) (by v0mem))
            (v0Cut1 (.neg (.eq (.var v) dTarget))
              (.negR _ (v0ArithBot2 (.lt (.var v) dTarget) (.eq (.var v) dTarget) rfl rfl fun ρ L h1 h2 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega))
              (v0W (buildV0ExtTT (v0EnvOf [csaSelAt nTerm wTerm (.var j) (.var v) r, .eq (.var v) dTarget]) 2
                [.iff (.atom 0) (.atom 1), .neg (.atom 1)] [.neg (.atom 0)] rfl) (by v0mem) (by v0mem))))

/-- Evaluates `bfvTapMJ` along the even-lane selector branch (`csaC0At`). -/
def v0_csaTap_match0 (X Z : Nat) (nTerm wTerm : NumTerm) (m j : Nat) (r : Fin 7)
    (dTarget : NumTerm) (Γ : List SigmaB0Form)
    (hm : bfvBMax (csaBFVSpec X nTerm wTerm) < m)
    (hj : bfvBMax (csaBFVSpec X nTerm wTerm) < j)
    (hc0 : V0ExtProof Γ [csaC0At nTerm wTerm (.var j) r])
    (hnc1 : V0ExtProof Γ [.neg (csaC1At nTerm wTerm (.var j) r)])
    (hlt : V0ExtProof Γ [.lt dTarget (bfvTwoW (csaBFVSpec X nTerm wTerm))])
    (heq : V0ExtProof Γ [.eq (.add dTarget (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r)]) :
    V0ExtProof Γ [(bfvTapMJ (csaBFVSpec X nTerm wTerm) Z m j r).iff
      (.mem (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dTarget) Z)] :=
  v0_csaTap_unique X Z nTerm wTerm m j r dTarget Γ hm hj hlt fun t =>
    v0Cut1 (csaC0At nTerm wTerm (.var j) r) hc0
      (v0Cut1 (.neg (csaC1At nTerm wTerm (.var j) r)) (v0WeakL _ hnc1)
        (v0Cut1 (.eq (.add dTarget (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r))
          (v0WeakL _ (v0WeakL _ heq))
          (v0Cut1 ((SigmaB0Form.eq (.add t (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r)).iff (.eq t dTarget))
            (v0IffR _ _
              (v0Arith2 (.eq (.add t (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r))
                (.eq (.add dTarget (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r))
                (.eq t dTarget) rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
              (v0Arith2 (.eq t dTarget)
                (.eq (.add dTarget (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r))
                (.eq (.add t (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r)) rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega))
            (v0W (buildV0ExtTT (v0EnvOf [csaC0At nTerm wTerm (.var j) r,
                .eq (.add t (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r),
                csaC1At nTerm wTerm (.var j) r,
                .eq (.add t (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r),
                .eq t dTarget]) 5
              [.atom 0, .neg (.atom 2), .iff (.atom 1) (.atom 4)]
              [.iff (.or (.and (.atom 0) (.atom 1)) (.and (.atom 2) (.atom 3))) (.atom 4)] rfl)
              (by v0mem) (by v0mem)))))

/-- Evaluates `bfvTapMJ` along the odd-lane selector branch (`csaC1At`). -/
def v0_csaTap_match1 (X Z : Nat) (nTerm wTerm : NumTerm) (m j : Nat) (r : Fin 7)
    (dTarget : NumTerm) (Γ : List SigmaB0Form)
    (hm : bfvBMax (csaBFVSpec X nTerm wTerm) < m)
    (hj : bfvBMax (csaBFVSpec X nTerm wTerm) < j)
    (hnc0 : V0ExtProof Γ [.neg (csaC0At nTerm wTerm (.var j) r)])
    (hc1 : V0ExtProof Γ [csaC1At nTerm wTerm (.var j) r])
    (hlt : V0ExtProof Γ [.lt dTarget (bfvTwoW (csaBFVSpec X nTerm wTerm))])
    (heq : V0ExtProof Γ [.eq (.add dTarget (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r)]) :
    V0ExtProof Γ [(bfvTapMJ (csaBFVSpec X nTerm wTerm) Z m j r).iff
      (.mem (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dTarget) Z)] :=
  v0_csaTap_unique X Z nTerm wTerm m j r dTarget Γ hm hj hlt fun t =>
    v0Cut1 (.neg (csaC0At nTerm wTerm (.var j) r)) hnc0
      (v0Cut1 (csaC1At nTerm wTerm (.var j) r) (v0WeakL _ hc1)
        (v0Cut1 (.eq (.add dTarget (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r))
          (v0WeakL _ (v0WeakL _ heq))
          (v0Cut1 ((SigmaB0Form.eq (.add t (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r)).iff
              (.eq t dTarget))
            (v0IffR _ _
              (v0Arith2 (.eq (.add t (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r))
                (.eq (.add dTarget (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r))
                (.eq t dTarget) rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
              (v0Arith2 (.eq t dTarget)
                (.eq (.add dTarget (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r))
                (.eq (.add t (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r)) rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega))
            (v0W (buildV0ExtTT (v0EnvOf [csaC0At nTerm wTerm (.var j) r,
                .eq (.add t (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r),
                csaC1At nTerm wTerm (.var j) r,
                .eq (.add t (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r),
                .eq t dTarget]) 5
              [.neg (.atom 0), .atom 2, .iff (.atom 3) (.atom 4)]
              [.iff (.or (.and (.atom 0) (.atom 1)) (.and (.atom 2) (.atom 3))) (.atom 4)] rfl)
              (by v0mem) (by v0mem)))))

/-- Refutes `csaOddAt` on even (`A`-lane) offsets `(2 * p) * w + k`. -/
def v0_csaOdd_even (nTerm wTerm pTerm kTerm : NumTerm) (j : Nat)
    (hj : csaBase nTerm wTerm + 5 < j) :
    V0ExtProof [.eq (.var j) (.add (.mul (.add pTerm pTerm) wTerm) kTerm), .lt kTerm wTerm]
      [.neg (csaOddAt nTerm wTerm (.var j))] := by
  let sv := csaSVar nTerm wTerm
  have hj_sv : j ≠ sv := by dsimp only [sv, csaSVar]; omega
  refine .negR _ (v0BExElim sv (csaATerm nTerm) _
    (fun s => .and (.le (.mul (.add (.add (.var s) (.var s)) .one) wTerm) (.var j))
                   (.lt (.var j) (.mul (.add (.add (.var s) (.var s)) (.add .one .one)) wTerm)))
    (fun s _ => ⟨fun ρ L _ => by
        have hw := evalSub_upd1_fresh sv (t := wTerm) (by dsimp only [sv, csaSVar, csaBase]; omega) (.var s) ρ L
        dsimp only [sv, evalSub, NumTerm.evalLen] at hw ⊢
        rw [updateEnv_same, hw, updateEnv_ne _ _ hj_sv]; rfl,
      fun ρ L _ => by
        have hw := evalSub_upd1_fresh sv (t := wTerm) (by dsimp only [sv, csaSVar, csaBase]; omega) (.var s) ρ L
        dsimp only [sv, evalSub, NumTerm.evalLen] at hw ⊢
        rw [updateEnv_same, hw, updateEnv_ne _ _ hj_sv]; rfl⟩)
    (fun s _ => v0SwapL _ _ (v0AndL _ _
      (v0ArithOr (.lt (.var s) pTerm) (.le pTerm (.var s)) rfl rfl
        (fun ρ L => by
          dsimp only [satArithAtom, NumTerm.evalLen]
          by_cases h : ρ s < pTerm.evalLen ρ L
          · left; exact decide_eq_true h
          · right; exact decide_eq_true (by omega))
        (v0ArithBot3 (.lt (.var s) pTerm)
          (.eq (.var j) (.add (.mul (.add pTerm pTerm) wTerm) kTerm))
          (.lt (.var j) (.mul (.add (.add (.var s) (.var s)) (.add .one .one)) wTerm))
          rfl rfl rfl fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3
            have hm := Nat.mul_le_mul_right (wTerm.evalLen ρ L)
              (show ρ s + ρ s + (1 + 1) ≤ pTerm.evalLen ρ L + pTerm.evalLen ρ L by omega)
            omega)
        (v0Cut1 (.le (.mul (.add (.add pTerm pTerm) .one) wTerm)
            (.mul (.add (.add (.var s) (.var s)) .one) wTerm))
          (v0Arith1 (.le pTerm (.var s))
            (.le (.mul (.add (.add pTerm pTerm) .one) wTerm)
              (.mul (.add (.add (.var s) (.var s)) .one) wTerm)) rfl rfl fun ρ L h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
              exact Nat.mul_le_mul_right _ (by omega))
          (v0Cut1 (.le (.mul (.add (.add pTerm pTerm) .one) wTerm) (.var j))
            (v0Arith2 (.le (.mul (.add (.add pTerm pTerm) .one) wTerm)
                (.mul (.add (.add (.var s) (.var s)) .one) wTerm))
              (.le (.mul (.add (.add (.var s) (.var s)) .one) wTerm) (.var j))
              (.le (.mul (.add (.add pTerm pTerm) .one) wTerm) (.var j))
              rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
            (v0ArithBot3 (.le (.mul (.add (.add pTerm pTerm) .one) wTerm) (.var j))
              (.eq (.var j) (.add (.mul (.add pTerm pTerm) wTerm) kTerm))
              (.lt kTerm wTerm) rfl rfl rfl fun ρ L h1 h2 h3 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3
                rw [Nat.add_mul, Nat.one_mul] at h1; omega)))))))

/-- Proves `csaOddAt` on odd (`B`-lane) offsets `(2 * p + 1) * w + k`. -/
def v0_csaOdd_odd (nTerm wTerm pTerm kTerm : NumTerm) (j : Nat)
    (hj : csaBase nTerm wTerm + 5 < j) :
    V0ExtProof [.eq (.var j) (.add (.mul (.add (.add pTerm pTerm) .one) wTerm) kTerm),
      .lt pTerm (csaATerm nTerm), .lt kTerm wTerm]
      [csaOddAt nTerm wTerm (.var j)] := by
  let sv := csaSVar nTerm wTerm
  have hj_sv : j ≠ sv := by dsimp only [sv, csaSVar]; omega
  exact v0LetVar pTerm (csaBase nTerm wTerm + 5) fun pv hpv => by
    exact v0BExWit sv (csaATerm nTerm) (.var pv) _
      (.and (.le (.mul (.add (.add (.var pv) (.var pv)) .one) wTerm) (.var j))
            (.lt (.var j) (.mul (.add (.add (.var pv) (.var pv)) (.add .one .one)) wTerm)))
      ⟨fun ρ L _ => by
          have hw := evalSub_upd1_fresh sv (t := wTerm) (by dsimp only [sv, csaSVar, csaBase]; omega) (.var pv) ρ L
          dsimp only [sv, evalSub, NumTerm.evalLen] at hw ⊢
          rw [updateEnv_same, hw, updateEnv_ne _ _ hj_sv]; rfl,
        fun ρ L _ => by
          have hw := evalSub_upd1_fresh sv (t := wTerm) (by dsimp only [sv, csaSVar, csaBase]; omega) (.var pv) ρ L
          dsimp only [sv, evalSub, NumTerm.evalLen] at hw ⊢
          rw [updateEnv_same, hw, updateEnv_ne _ _ hj_sv]; rfl⟩
      (v0Arith2 (.eq (.var pv) pTerm) (.lt pTerm (csaATerm nTerm)) (.lt (.var pv) (csaATerm nTerm))
        rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (.andR _ _
        (v0Arith2 (.eq (.var pv) pTerm)
          (.eq (.var j) (.add (.mul (.add (.add pTerm pTerm) .one) wTerm) kTerm))
          (.le (.mul (.add (.add (.var pv) (.var pv)) .one) wTerm) (.var j)) rfl rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; omega)
        (v0Arith3 (.eq (.var pv) pTerm)
          (.eq (.var j) (.add (.mul (.add (.add pTerm pTerm) .one) wTerm) kTerm)) (.lt kTerm wTerm)
          (.lt (.var j) (.mul (.add (.add (.var pv) (.var pv)) (.add .one .one)) wTerm)) rfl rfl rfl rfl
          fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
            rw [h1]
            have hstep : pTerm.evalLen ρ L + pTerm.evalLen ρ L + (1 + 1) =
                (pTerm.evalLen ρ L + pTerm.evalLen ρ L + 1) + 1 := by omega
            rw [hstep, Nat.add_mul, Nat.one_mul]; omega))

/-- Refutes `csaRemGe1At` at remainder `k = 0`. -/
def v0_csaRemGe1_zero (nTerm wTerm qTerm : NumTerm) (j : Nat)
    (hj : csaBase nTerm wTerm + 5 < j) :
    V0ExtProof [.eq (.var j) (.add (.mul qTerm wTerm) .zero), .lt qTerm (csaTwoA nTerm)]
      [.neg (csaRemGe1At nTerm wTerm (.var j))] := by
  let sv := csaSVar nTerm wTerm
  have hj_sv : j ≠ sv := by dsimp only [sv, csaSVar]; omega
  refine .negR _ (v0BAllUse sv (csaTwoA nTerm) qTerm _ (.neg (.eq (.var j) (.mul qTerm wTerm)))
    (fun ρ L _ => by
      have hw := evalSub_upd1_fresh sv (t := wTerm) (by dsimp only [sv, csaSVar, csaBase]; omega) qTerm ρ L
      dsimp only [sv, evalSub, NumTerm.evalLen] at hw ⊢
      rw [updateEnv_ne _ _ hj_sv, updateEnv_same, hw]; rfl)
    (v0W (.ax (.lt qTerm (csaTwoA nTerm))) (by v0mem) (by v0mem))
    (.negL _ (v0Arith1 (.eq (.var j) (.add (.mul qTerm wTerm) .zero))
      (.eq (.var j) (.mul qTerm wTerm)) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)))

/-- Proves `csaRemGe1At` for `0 < k < w`. -/
def v0_csaRemGe1_pos (nTerm wTerm qTerm kTerm : NumTerm) (j : Nat)
    (hj : csaBase nTerm wTerm + 5 < j) :
    V0ExtProof [.eq (.var j) (.add (.mul qTerm wTerm) kTerm), .lt .zero kTerm, .lt kTerm wTerm]
      [csaRemGe1At nTerm wTerm (.var j)] := by
  let sv := csaSVar nTerm wTerm
  have hj_sv : j ≠ sv := by dsimp only [sv, csaSVar]; omega
  exact v0BAllIntro sv (csaTwoA nTerm) _ (fun s => .neg (.eq (.var j) (.mul (.var s) wTerm)))
    (fun s _ => fun ρ L _ => by
      have hw := evalSub_upd1_fresh sv (t := wTerm) (by dsimp only [sv, csaSVar, csaBase]; omega) (.var s) ρ L
      dsimp only [sv, evalSub, NumTerm.evalLen] at hw ⊢
      rw [updateEnv_ne _ _ hj_sv, updateEnv_same, hw]; rfl)
    (fun s _ => .negR _
      (v0ArithOr (.le (.var s) qTerm) (.lt qTerm (.var s)) rfl rfl
        (fun ρ L => by
          dsimp only [satArithAtom, NumTerm.evalLen]
          by_cases h : ρ s ≤ qTerm.evalLen ρ L
          · left; exact decide_eq_true h
          · right; exact decide_eq_true (by omega))
        (v0Cut1 (.le (.mul (.var s) wTerm) (.mul qTerm wTerm))
          (v0Arith1 (.le (.var s) qTerm) (.le (.mul (.var s) wTerm) (.mul qTerm wTerm))
            rfl rfl fun ρ L h1 => Nat.mul_le_mul_right _ h1)
          (v0Cut1 (.lt (.mul (.var s) wTerm) (.var j))
            (v0Arith3 (.le (.mul (.var s) wTerm) (.mul qTerm wTerm))
              (.eq (.var j) (.add (.mul qTerm wTerm) kTerm)) (.lt .zero kTerm)
              (.lt (.mul (.var s) wTerm) (.var j))
              rfl rfl rfl rfl fun ρ L h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega)
            (v0ArithBot2 (.lt (.mul (.var s) wTerm) (.var j)) (.eq (.var j) (.mul (.var s) wTerm))
              rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)))
        (v0Cut1 (.le (.mul (.add qTerm .one) wTerm) (.mul (.var s) wTerm))
          (v0Arith1 (.lt qTerm (.var s)) (.le (.mul (.add qTerm .one) wTerm) (.mul (.var s) wTerm))
            rfl rfl fun ρ L h1 => Nat.mul_le_mul_right _ h1)
          (v0Cut1 (.lt (.var j) (.mul (.add qTerm .one) wTerm))
            (v0Arith2 (.eq (.var j) (.add (.mul qTerm wTerm) kTerm)) (.lt kTerm wTerm)
              (.lt (.var j) (.mul (.add qTerm .one) wTerm))
              rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                rw [Nat.add_mul, Nat.one_mul]; omega)
            (v0ArithBot3 (.lt (.var j) (.mul (.add qTerm .one) wTerm))
              (.le (.mul (.add qTerm .one) wTerm) (.mul (.var s) wTerm))
              (.eq (.var j) (.mul (.var s) wTerm)) rfl rfl rfl fun ρ L h1 h2 h3 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)))))

/-- Refutes `csaRemGe2At` for `k ≤ 1`. -/
def v0_csaRemGe2_le1 (nTerm wTerm qTerm kTerm : NumTerm) (j : Nat)
    (hj : csaBase nTerm wTerm + 5 < j) :
    V0ExtProof [.eq (.var j) (.add (.mul qTerm wTerm) kTerm), .lt qTerm (csaTwoA nTerm),
      .le kTerm .one]
      [.neg (csaRemGe2At nTerm wTerm (.var j))] := by
  let sv := csaSVar nTerm wTerm
  have hj_sv : j ≠ sv := by dsimp only [sv, csaSVar]; omega
  refine .negR _ (v0BAllUse sv (csaTwoA nTerm) qTerm _
    (.and (.neg (.eq (.var j) (.mul qTerm wTerm)))
          (.neg (.eq (.var j) (.add (.mul qTerm wTerm) .one))))
    ⟨fun ρ L _ => by
        have hw := evalSub_upd1_fresh sv (t := wTerm) (by dsimp only [sv, csaSVar, csaBase]; omega) qTerm ρ L
        dsimp only [sv, evalSub, NumTerm.evalLen] at hw ⊢
        rw [updateEnv_ne _ _ hj_sv, updateEnv_same, hw]; rfl,
      fun ρ L _ => by
        have hw := evalSub_upd1_fresh sv (t := wTerm) (by dsimp only [sv, csaSVar, csaBase]; omega) qTerm ρ L
        dsimp only [sv, evalSub, NumTerm.evalLen] at hw ⊢
        rw [updateEnv_ne _ _ hj_sv, updateEnv_same, hw]; rfl⟩
    (v0W (.ax (.lt qTerm (csaTwoA nTerm))) (by v0mem) (by v0mem))
    (v0AndL _ _
      (v0ArithOr (.eq kTerm .zero) (.lt .zero kTerm) rfl rfl
        (fun ρ L => by
          dsimp only [satArithAtom, NumTerm.evalLen]
          by_cases h0 : kTerm.evalLen ρ L = 0
          · left; exact decide_eq_true h0
          · right; exact decide_eq_true (by omega))
        (v0Cut1 (.eq (.var j) (.mul qTerm wTerm))
          (v0Arith2 (.eq kTerm .zero) (.eq (.var j) (.add (.mul qTerm wTerm) kTerm))
            (.eq (.var j) (.mul qTerm wTerm)) rfl rfl rfl fun ρ L h1 h2 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (v0W (.negL _ (.ax _)) (by v0mem) (by v0mem)))
        (v0Cut1 (.eq (.var j) (.add (.mul qTerm wTerm) .one))
          (v0Arith3 (.lt .zero kTerm) (.le kTerm .one)
            (.eq (.var j) (.add (.mul qTerm wTerm) kTerm))
            (.eq (.var j) (.add (.mul qTerm wTerm) .one)) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega)
          (v0W (.negL _ (.ax _)) (by v0mem) (by v0mem))))))

/-- Proves `csaRemGe2At` for `1 < k < w`. -/
def v0_csaRemGe2_ge2 (nTerm wTerm qTerm kTerm : NumTerm) (j : Nat)
    (hj : csaBase nTerm wTerm + 5 < j) :
    V0ExtProof [.eq (.var j) (.add (.mul qTerm wTerm) kTerm), .lt .one kTerm, .lt kTerm wTerm]
      [csaRemGe2At nTerm wTerm (.var j)] := by
  let sv := csaSVar nTerm wTerm
  have hj_sv : j ≠ sv := by dsimp only [sv, csaSVar]; omega
  exact v0BAllIntro sv (csaTwoA nTerm) _
    (fun s => .and (.neg (.eq (.var j) (.mul (.var s) wTerm)))
                   (.neg (.eq (.var j) (.add (.mul (.var s) wTerm) .one))))
    (fun s _ => ⟨fun ρ L _ => by
        have hw := evalSub_upd1_fresh sv (t := wTerm) (by dsimp only [sv, csaSVar, csaBase]; omega) (.var s) ρ L
        dsimp only [sv, evalSub, NumTerm.evalLen] at hw ⊢
        rw [updateEnv_ne _ _ hj_sv, updateEnv_same, hw]; rfl,
      fun ρ L _ => by
        have hw := evalSub_upd1_fresh sv (t := wTerm) (by dsimp only [sv, csaSVar, csaBase]; omega) (.var s) ρ L
        dsimp only [sv, evalSub, NumTerm.evalLen] at hw ⊢
        rw [updateEnv_ne _ _ hj_sv, updateEnv_same, hw]; rfl⟩)
    (fun s _ =>
      v0ArithOr (.le (.var s) qTerm) (.lt qTerm (.var s)) rfl rfl
        (fun ρ L => by
          dsimp only [satArithAtom, NumTerm.evalLen]
          by_cases h : ρ s ≤ qTerm.evalLen ρ L
          · left; exact decide_eq_true h
          · right; exact decide_eq_true (by omega))
        (v0Cut1 (.le (.mul (.var s) wTerm) (.mul qTerm wTerm))
          (v0Arith1 (.le (.var s) qTerm) (.le (.mul (.var s) wTerm) (.mul qTerm wTerm))
            rfl rfl fun ρ L h1 => Nat.mul_le_mul_right _ h1)
          (.andR _ _
            (.negR _ (v0Cut1 (.lt (.mul (.var s) wTerm) (.var j))
              (v0Arith3 (.le (.mul (.var s) wTerm) (.mul qTerm wTerm))
                (.eq (.var j) (.add (.mul qTerm wTerm) kTerm)) (.lt .one kTerm)
                (.lt (.mul (.var s) wTerm) (.var j))
                rfl rfl rfl rfl fun ρ L h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega)
              (v0ArithBot2 (.lt (.mul (.var s) wTerm) (.var j)) (.eq (.var j) (.mul (.var s) wTerm))
                rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)))
            (.negR _ (v0Cut1 (.lt (.add (.mul (.var s) wTerm) .one) (.var j))
              (v0Arith3 (.le (.mul (.var s) wTerm) (.mul qTerm wTerm))
                (.eq (.var j) (.add (.mul qTerm wTerm) kTerm)) (.lt .one kTerm)
                (.lt (.add (.mul (.var s) wTerm) .one) (.var j))
                rfl rfl rfl rfl fun ρ L h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega)
              (v0ArithBot2 (.lt (.add (.mul (.var s) wTerm) .one) (.var j))
                (.eq (.var j) (.add (.mul (.var s) wTerm) .one))
                rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)))))
        (v0Cut1 (.le (.mul (.add qTerm .one) wTerm) (.mul (.var s) wTerm))
          (v0Arith1 (.lt qTerm (.var s)) (.le (.mul (.add qTerm .one) wTerm) (.mul (.var s) wTerm))
            rfl rfl fun ρ L h1 => Nat.mul_le_mul_right _ h1)
          (v0Cut1 (.lt (.var j) (.mul (.add qTerm .one) wTerm))
            (v0Arith2 (.eq (.var j) (.add (.mul qTerm wTerm) kTerm)) (.lt kTerm wTerm)
              (.lt (.var j) (.mul (.add qTerm .one) wTerm))
              rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                rw [Nat.add_mul, Nat.one_mul]; omega)
            (.andR _ _
              (.negR _ (v0ArithBot3 (.lt (.var j) (.mul (.add qTerm .one) wTerm))
                (.le (.mul (.add qTerm .one) wTerm) (.mul (.var s) wTerm))
                (.eq (.var j) (.mul (.var s) wTerm)) rfl rfl rfl fun ρ L h1 h2 h3 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega))
              (.negR _ (v0ArithBot3 (.lt (.var j) (.mul (.add qTerm .one) wTerm))
                (.le (.mul (.add qTerm .one) wTerm) (.mul (.var s) wTerm))
                (.eq (.var j) (.add (.mul (.var s) wTerm) .one)) rfl rfl rfl fun ρ L h1 h2 h3 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega))))))

/-- Child-buffer offset of wire `(q, idxK)` inside `2 * m` / `2 * m + 1`. -/
abbrev csaChildTarget (nTerm wTerm pTerm idxK : NumTerm) (q : Fin 4) : NumTerm :=
  let W := csaWBfv nTerm wTerm
  if q.1 = 0 then .add (.mul (.add pTerm pTerm) wTerm) idxK
  else if q.1 = 1 then .add (.mul (.add (.add pTerm pTerm) .one) wTerm) idxK
  else if q.1 = 2 then .add W (.add (.mul (.add pTerm pTerm) wTerm) idxK)
  else .add W (.add (.mul (.add (.add pTerm pTerm) .one) wTerm) idxK)

/-- Child `BitVecForm` (`X₀..X₃`) corresponding to `q ∈ Fin 4`. -/
abbrev csaChildBV (Z : Nat) (aTerm wTerm mTerm pTerm : NumTerm) (q : Fin 4) : BitVecForm :=
  let mL := NumTerm.add mTerm mTerm; let mR := NumTerm.add mL .one
  if q.1 = 0 then csaABV Z aTerm wTerm mL pTerm
  else if q.1 = 1 then csaBBV Z aTerm wTerm mL pTerm
  else if q.1 = 2 then csaABV Z aTerm wTerm mR pTerm
  else csaBBV Z aTerm wTerm mR pTerm

/-- Identifies child-buffer lookup at `csaChildTarget` with `(csaChildBV ... q).bitAt idxK`. -/
def v0_csa_child_mem_iff (X Z : Nat) (nTerm wTerm mTerm pTerm idxK : NumTerm)
    (m : Nat) (q : Fin 4) :
    let spec := csaBFVSpec X nTerm wTerm
    let dT := csaChildTarget nTerm wTerm pTerm idxK q
    V0ExtProof [.eq (.var m) mTerm, .lt pTerm (csaATerm nTerm), .lt idxK wTerm]
      [.and (.lt dT (bfvTwoW spec))
        ((SigmaB0Form.mem (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dT) Z).iff
          ((csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm q).bitAt idxK))] := by
  let spec := csaBFVSpec X nTerm wTerm
  have hslot0 : V0ExtProof [.lt pTerm (csaATerm nTerm), .lt idxK wTerm]
      [.lt (.add (.mul (.add pTerm pTerm) wTerm) idxK) (csaWBfv nTerm wTerm)] :=
    v0Arith2 (.lt pTerm (csaATerm nTerm)) (.lt idxK wTerm)
      (.lt (.add (.mul (.add pTerm pTerm) wTerm) idxK) (csaWBfv nTerm wTerm))
      rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [csaWBfv, csaTwoA, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
        have hm := Nat.mul_le_mul_right (wTerm.evalLen ρ L)
          (show (pTerm.evalLen ρ L + pTerm.evalLen ρ L) + 1 ≤
            (nTerm.evalLen ρ L + 1) + (nTerm.evalLen ρ L + 1) by omega)
        rw [Nat.add_mul, Nat.one_mul] at hm; omega
  have hslot1 : V0ExtProof [.lt pTerm (csaATerm nTerm), .lt idxK wTerm]
      [.lt (.add (.mul (.add (.add pTerm pTerm) .one) wTerm) idxK) (csaWBfv nTerm wTerm)] :=
    v0Arith2 (.lt pTerm (csaATerm nTerm)) (.lt idxK wTerm)
      (.lt (.add (.mul (.add (.add pTerm pTerm) .one) wTerm) idxK) (csaWBfv nTerm wTerm))
      rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [csaWBfv, csaTwoA, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
        have hm := Nat.mul_le_mul_right (wTerm.evalLen ρ L)
          (show (pTerm.evalLen ρ L + pTerm.evalLen ρ L + 1) + 1 ≤
            (nTerm.evalLen ρ L + 1) + (nTerm.evalLen ρ L + 1) by omega)
        rw [Nat.add_mul, Nat.one_mul] at hm; omega
  rcases q with ⟨qv, hqv⟩; match qv, hqv with
  | 0, hqv =>
      let dT := csaChildTarget nTerm wTerm pTerm idxK ⟨0, hqv⟩; dsimp only; exact .andR _ _
        (v0Cut1 _ (v0W hslot0 (by v0mem) (by v0mem))
          (v0Arith1 (.lt (.add (.mul (.add pTerm pTerm) wTerm) idxK) (csaWBfv nTerm wTerm))
            (.lt dT (bfvTwoW spec)) rfl rfl (fun ρ L h1 => by
              simp [dT, csaChildTarget, spec, csaBFVSpec, satArithAtomP, NumTerm.evalLen]
                at h1 ⊢; omega) List.mem_cons_self List.mem_cons_self))
        (v0Cut1 (.eq (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dT)
            (.add (.mul (.add (.mul (.add mTerm mTerm) (csaTwoA nTerm)) (.add pTerm pTerm)) wTerm) idxK))
          (v0Arith1 (.eq (.var m) mTerm)
            (.eq (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dT)
              (.add (.mul (.add (.mul (.add mTerm mTerm) (csaTwoA nTerm)) (.add pTerm pTerm)) wTerm) idxK))
            rfl rfl (fun ρ L h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1
              simp [dT, csaChildTarget, satArithAtomP, NumTerm.evalLen, h1,
                Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])
            List.mem_cons_self List.mem_cons_self)
          (v0W (v0_memCong_iff _ _ Z) (by v0mem) (by v0mem)))
  | 1, hqv =>
      let dT := csaChildTarget nTerm wTerm pTerm idxK ⟨1, hqv⟩; dsimp only; exact .andR _ _
        (v0Cut1 _ (v0W hslot1 (by v0mem) (by v0mem))
          (v0Arith1 (.lt (.add (.mul (.add (.add pTerm pTerm) .one) wTerm) idxK) (csaWBfv nTerm wTerm))
            (.lt dT (bfvTwoW spec)) rfl rfl (fun ρ L h1 => by
              simp [dT, csaChildTarget, spec, csaBFVSpec, satArithAtomP, NumTerm.evalLen]
                at h1 ⊢; omega) List.mem_cons_self List.mem_cons_self))
        (v0Cut1 (.eq (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dT)
            (.add (.mul (.add (.mul (.add mTerm mTerm) (csaTwoA nTerm)) (.add (.add pTerm pTerm) .one)) wTerm) idxK))
          (v0Arith1 (.eq (.var m) mTerm)
            (.eq (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dT)
              (.add (.mul (.add (.mul (.add mTerm mTerm) (csaTwoA nTerm)) (.add (.add pTerm pTerm) .one)) wTerm) idxK))
            rfl rfl (fun ρ L h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1
              simp [dT, csaChildTarget, satArithAtomP, NumTerm.evalLen, h1,
                Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])
            List.mem_cons_self List.mem_cons_self)
          (v0W (v0_memCong_iff _ _ Z) (by v0mem) (by v0mem)))
  | 2, hqv =>
      let dT := csaChildTarget nTerm wTerm pTerm idxK ⟨2, hqv⟩; dsimp only; exact .andR _ _
        (v0Cut1 _ (v0W hslot0 (by v0mem) (by v0mem))
          (v0Arith1 (.lt (.add (.mul (.add pTerm pTerm) wTerm) idxK) (csaWBfv nTerm wTerm))
            (.lt dT (bfvTwoW spec)) rfl rfl (fun ρ L h1 => by
              simp [dT, csaChildTarget, spec, csaBFVSpec, satArithAtomP, NumTerm.evalLen]
                at h1 ⊢; omega) List.mem_cons_self List.mem_cons_self))
        (v0Cut1 (.eq (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dT)
            (.add (.mul (.add (.mul (.add (.add mTerm mTerm) .one) (csaTwoA nTerm)) (.add pTerm pTerm)) wTerm) idxK))
          (v0Arith1 (.eq (.var m) mTerm)
            (.eq (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dT)
              (.add (.mul (.add (.mul (.add (.add mTerm mTerm) .one) (csaTwoA nTerm)) (.add pTerm pTerm)) wTerm) idxK))
            rfl rfl (fun ρ L h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1
              simp [dT, csaChildTarget, csaWBfv, csaTwoA, csaATerm, satArithAtomP, NumTerm.evalLen, h1,
                Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])
            List.mem_cons_self List.mem_cons_self)
          (v0W (v0_memCong_iff _ _ Z) (by v0mem) (by v0mem)))
  | 3, hqv =>
      let dT := csaChildTarget nTerm wTerm pTerm idxK ⟨3, hqv⟩; dsimp only; exact .andR _ _
        (v0Cut1 _ (v0W hslot1 (by v0mem) (by v0mem))
          (v0Arith1 (.lt (.add (.mul (.add (.add pTerm pTerm) .one) wTerm) idxK) (csaWBfv nTerm wTerm))
            (.lt dT (bfvTwoW spec)) rfl rfl (fun ρ L h1 => by
              simp [dT, csaChildTarget, spec, csaBFVSpec, satArithAtomP, NumTerm.evalLen]
                at h1 ⊢; omega) List.mem_cons_self List.mem_cons_self))
        (v0Cut1 (.eq (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dT)
            (.add (.mul (.add (.mul (.add (.add mTerm mTerm) .one) (csaTwoA nTerm))
              (.add (.add pTerm pTerm) .one)) wTerm) idxK))
          (v0Arith1 (.eq (.var m) mTerm)
            (.eq (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dT)
              (.add (.mul (.add (.mul (.add (.add mTerm mTerm) .one) (csaTwoA nTerm))
                (.add (.add pTerm pTerm) .one)) wTerm) idxK))
            rfl rfl (fun ρ L h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1
              simp [dT, csaChildTarget, csaWBfv, csaTwoA, csaATerm, satArithAtomP, NumTerm.evalLen, h1,
                Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])
            List.mem_cons_self List.mem_cons_self)
          (v0W (v0_memCong_iff _ _ Z) (by v0mem) (by v0mem)))
  | _ + 4, hqv => exact (by omega : False).elim

end PNP.SecondOrderBoundedArith

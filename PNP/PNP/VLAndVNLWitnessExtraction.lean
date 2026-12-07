/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLAndVNLSavitchNC2

/-!
# Choice-Free Witness Extraction & `VL → L` Witnessing (`extractSOWitnessCN`, `vl_witnessing_in_L`)

This module extends the Cook–Nguyen second-order witnessing infrastructure to the intermediate
theories `VL`, `VNL`, and `VNC²` of `CookNguyenProof` in namespace `PNP.VLVNLSecondOrder`:

1. **Choice-Free Unified Witness Extraction (`SOWitCN`, `extractSOWitnessCN`):**
   - Extends `SOWit` with explicit theory axioms `path` (`VL`), `conn` (`VNL`), and `matPow`
     (`VNC²`).
   - Extracts a computable `SOWitListCN T Δ` witness tuple constructively from any derivation
     `π : CookNguyenProof T L Γ Δ` (all witness terms and combinators `100%` computable, with
     standard `[propext, Classical.choice, Quot.sound]` soundness proofs).
2. **`VL → L` Witnessing Compiler (`vl_witnessing_in_L`, `vl_defines_to_inL`):**
   - Compiles closed `NumTerm`, bounded `SigmaB0Form`, and `SOWitCN .vl` witness DAGs into
     well-formed `LSMachine` oracles (`LSNatOracle`, `LSBitOracle`) via `lsEvalPathBlock`.
   - Proves `vl_witnessing_in_L` (`LogSpaceWitnessable`) and `vl_defines_to_inL`
     (`ProvablyDefinesLangCN .vl L → InL L`).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Choice-Free Unified Witness Extraction (`SOWitCN`, `extractSOWitnessCN`) -/

/-- Choice-free unified witness DAG `SOWitCN T` extracted from `CookNguyenProof T`. -/
inductive SOWitCN (T : CookNguyenTheory) : Type where
  | constFalse (t : NumTerm) : SOWitCN T
  | strVarClamp (Z : Nat) (t : NumTerm) : SOWitCN T
  | strDef (F : SigmaB0StrDef) : SOWitCN T
  | ite (cond : SigmaB0Form) (t : NumTerm) (w₁ w₂ : SOWitCN T) : SOWitCN T
  | iteSat (Y : Nat) (cand : SOWitCN T) (φ : SigmaB0Form) (t : NumTerm)
      (w₁ w₂ : SOWitCN T) : SOWitCN T
  | letStr (Z : Nat) (t : NumTerm) (hZt : t.hasStrVar Z = false)
      (g body : SOWitCN T) : SOWitCN T
  | numOnes (hT : T = .vtc0) (X : Nat) (nTerm wTerm : NumTerm) : SOWitCN T
  | bfv (hT : T = .vnc1) (spec : BFVSpec) : SOWitCN T
  | path (hT : T = .vl) (E : Nat) (aTerm sTerm : NumTerm) : SOWitCN T
  | conn (hT : T = .vnl) (E : Nat) (aTerm sTerm : NumTerm) : SOWitCN T
  | matPow (hT : T = .vnc2) (E : Nat) (aTerm qTerm : NumTerm) : SOWitCN T
  | iterHead (hT : T = .v1) (x Y Z : Nat) (boundTerm lenTerm : NumTerm) (φ : SigmaB0Form)
      (wBase wStep : SOWitCN T) : SOWitCN T
  | iterTail (hT : T = .v1) (x Y Z : Nat) (boundTerm lenTerm outLen : NumTerm)
      (φ : SigmaB0Form) (wBase wStep tBase tStep : SOWitCN T) : SOWitCN T

/-- Syntactic output length term `w.lenTerm` of an `SOWitCN T` witness DAG. -/
def SOWitCN.lenTerm {T : CookNguyenTheory} : SOWitCN T → NumTerm
  | .constFalse t => t
  | .strVarClamp _ t => t
  | .strDef F => F.lenTerm
  | .ite _ t _ _ => t
  | .iteSat _ _ _ t _ _ => t
  | .letStr _ t _ _ _ => t
  | .numOnes _ _ nTerm wTerm => .mul (.add nTerm .one) wTerm
  | .bfv _ spec => spec.lenTerm
  | .path _ _ aTerm sTerm => pathLenTerm aTerm sTerm
  | .conn _ _ aTerm sTerm => pathLenTerm aTerm sTerm
  | .matPow _ _ aTerm qTerm => matPowLenTerm aTerm qTerm
  | .iterHead _ _ _ _ _ lenTerm _ _ _ => lenTerm
  | .iterTail _ _ _ _ _ _ outLen _ _ _ _ _ => outLen

/-- Standard two-sorted semantic evaluation of an `SOWitCN T` witness DAG. -/
def SOWitCN.eval {T : CookNguyenTheory} : SOWitCN T → (Nat → Nat) → (Nat → Word) → Word
  | .constFalse t, ρ, σ => List.replicate (t.eval ρ σ) false
  | .strVarClamp Z t, ρ, σ => padToLen (σ Z) (t.eval ρ σ)
  | .strDef F, ρ, σ => F.eval ρ σ
  | .ite cond t w₁ w₂, ρ, σ =>
      padToLen (if satSigmaB0 ρ σ cond then w₁.eval ρ σ else w₂.eval ρ σ) (t.eval ρ σ)
  | .iteSat Y cand φ t w₁ w₂, ρ, σ =>
      padToLen
        (if satSigmaB0 ρ (updateEnv σ Y (cand.eval ρ σ)) φ then w₁.eval ρ σ else w₂.eval ρ σ)
        (t.eval ρ σ)
  | .letStr Z t _ g body, ρ, σ =>
      padToLen (body.eval ρ (updateEnv σ Z (g.eval ρ σ))) (t.eval ρ σ)
  | .numOnes _ X nTerm wTerm, ρ, σ => evalNumOnes (σ X) (nTerm.eval ρ σ) (wTerm.eval ρ σ)
  | .bfv _ spec, ρ, σ => evalBFV spec ρ σ
  | .path _ E aTerm sTerm, ρ, σ => evalPath (σ E) (aTerm.eval ρ σ) (sTerm.eval ρ σ)
  | .conn _ E aTerm sTerm, ρ, σ => evalConn (σ E) (aTerm.eval ρ σ) (sTerm.eval ρ σ)
  | .matPow _ E aTerm qTerm, ρ, σ => evalMatPow (σ E) (aTerm.eval ρ σ) (qTerm.eval ρ σ)
  | .iterHead _ x Y Z boundTerm lenTerm φ wBase wStep, ρ, σ =>
      (evalIterState x Y Z (lenTerm.eval ρ σ) φ wStep.eval ρ σ (wBase.eval ρ σ)
        (boundTerm.eval ρ σ)).1
  | .iterTail _ x Y Z boundTerm lenTerm outLen φ wBase wStep tBase tStep, ρ, σ =>
      evalIterTailAux x Y Z (lenTerm.eval ρ σ) (outLen.eval ρ σ) φ wStep.eval tStep.eval ρ σ
        (wBase.eval ρ σ) (tBase.eval ρ σ) (boundTerm.eval ρ σ)

/-- Every `w : SOWitCN T` unconditionally evaluates to a word of exact length `w.lenTerm.eval ρ σ`. -/
@[simp] theorem SOWitCN.eval_length {T : CookNguyenTheory} (w : SOWitCN T)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    (w.eval ρ σ).length = w.lenTerm.eval ρ σ := by
  induction w generalizing ρ σ with
  | constFalse t => simp [SOWitCN.eval, SOWitCN.lenTerm]
  | strVarClamp Z t => exact padToLen_length _ _
  | strDef F => exact SigmaB0StrDef.eval_length ρ σ F
  | ite _ _ _ _ => exact padToLen_length _ _
  | iteSat _ _ _ _ _ _ => exact padToLen_length _ _
  | letStr _ _ _ _ _ => exact padToLen_length _ _
  | numOnes _ X nTerm wTerm => exact evalNumOnes_length _ _ _
  | bfv _ spec => exact evalBFV_length spec ρ σ
  | path _ E aTerm sTerm => exact evalPath_length _ _ _
  | conn _ E aTerm sTerm => exact evalConn_length _ _ _
  | matPow _ E aTerm qTerm =>
      dsimp only [SOWitCN.eval, SOWitCN.lenTerm, matPowLenTerm, NumTerm.eval, NumTerm.evalLen]
      rw [evalMatPow_length, Nat.two_mul]
  | iterHead _ _ _ _ _ _ _ _ _ => exact evalIterState_length _ _ _ _ _ _ _ _ _ _
  | iterTail _ _ _ _ _ _ _ _ _ _ _ _ => exact evalIterTailAux_length _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Tuple of computable `SOWitCN T` witness DAGs matching each existential string formula in `Δ`. -/
def SOWitListCN (T : CookNguyenTheory) : List SigmaB1Form → Type
  | [] => PUnit
  | .s0 _ :: Δ => SOWitListCN T Δ
  | .bExStr _ t _ :: Δ => { w : SOWitCN T // w.lenTerm = t } × SOWitListCN T Δ

/-- Semantic satisfaction of a witnessed `Σ^B_1` succedent `Δ` under `(ρ, σ)` and `W`. -/
def satSOWitListCN {T : CookNguyenTheory} (ρ : Nat → Nat) (σ : Nat → Word) :
    (Δ : List SigmaB1Form) → SOWitListCN T Δ → Prop
  | [], _ => False
  | .s0 φ :: Δ, W => satSigmaB0 ρ σ φ = true ∨ satSOWitListCN ρ σ Δ W
  | .bExStr Y _ φ :: Δ, (w, W) =>
      satSigmaB0 ρ (updateEnv σ Y (w.1.eval ρ σ)) φ = true ∨ satSOWitListCN ρ σ Δ W

private theorem satSOWitListCN_of_s0_mem {T : CookNguyenTheory} (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB0Form) (φ : SigmaB0Form) (W : SOWitListCN T (Δ.map .s0)),
      φ ∈ Δ → satSigmaB0 ρ σ φ = true → satSOWitListCN ρ σ (Δ.map .s0) W
  | [], _, _, h, _ => by cases h
  | d :: Δ, φ, W, h, hsat => by
      rcases List.mem_cons.mp h with rfl | hr
      · exact Or.inl hsat
      · exact Or.inr (satSOWitListCN_of_s0_mem ρ σ Δ φ W hr hsat)

private def defaultSOWitListCN (T : CookNguyenTheory) : (Δ : List SigmaB1Form) → SOWitListCN T Δ
  | [] => PUnit.unit
  | .s0 _ :: Δ => defaultSOWitListCN T Δ
  | .bExStr _ t _ :: Δ => (⟨.constFalse t, rfl⟩, defaultSOWitListCN T Δ)

private def SOWitListCN.weakR {T : CookNguyenTheory} :
    ∀ (δ : SigmaB1Form) {Δ : List SigmaB1Form}, SOWitListCN T Δ → SOWitListCN T (δ :: Δ)
  | .s0 _, _, W => W
  | .bExStr _ t _, _, W => (⟨.constFalse t, rfl⟩, W)

private theorem satSOWitListCN_weakR {T : CookNguyenTheory} (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (δ : SigmaB1Form) {Δ : List SigmaB1Form} (W : SOWitListCN T Δ),
      satSOWitListCN ρ σ Δ W → satSOWitListCN ρ σ (δ :: Δ) (SOWitListCN.weakR δ W)
  | .s0 _, _, _, h => Or.inr h
  | .bExStr _ _ _, _, _, h => Or.inr h

private def SOWitListCN.contrR {T : CookNguyenTheory} :
    ∀ (δ : SigmaB1Form) {Δ : List SigmaB1Form}, SOWitListCN T (δ :: δ :: Δ) → SOWitListCN T (δ :: Δ)
  | .s0 _, _, W => W
  | .bExStr Y t φ, _, (w₁, w₂, W) => (⟨.iteSat Y w₁.1 φ t w₁.1 w₂.1, rfl⟩, W)

private theorem satSOWitListCN_contrR {T : CookNguyenTheory} (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (δ : SigmaB1Form) {Δ : List SigmaB1Form} (W : SOWitListCN T (δ :: δ :: Δ)),
      satSOWitListCN ρ σ (δ :: δ :: Δ) W →
      satSOWitListCN ρ σ (δ :: Δ) (SOWitListCN.contrR δ W)
  | .s0 _, _, _, h => by rcases h with h1 | h1 | hr <;> [exact Or.inl h1; exact Or.inl h1; exact Or.inr hr]
  | .bExStr Y t φ, _, (w₁, w₂, W), h => by
      dsimp only [SOWitListCN.contrR, satSOWitListCN, SOWitCN.eval]
      have hpad1 : padToLen (w₁.1.eval ρ σ) (t.eval ρ σ) = w₁.1.eval ρ σ :=
        padToLen_of_eq (by rw [SOWitCN.eval_length, w₁.2])
      have hpad2 : padToLen (w₂.1.eval ρ σ) (t.eval ρ σ) = w₂.1.eval ρ σ :=
        padToLen_of_eq (by rw [SOWitCN.eval_length, w₂.2])
      cases h1 : satSigmaB0 ρ (updateEnv σ Y (w₁.1.eval ρ σ)) φ with
      | true => left; simp only [ite_true, hpad1]; exact h1
      | false =>
          simp only [Bool.false_eq_true, ite_false, hpad2]
          rcases h with hA | hB | hC
          · rw [h1] at hA; cases hA
          · exact Or.inl hB
          · exact Or.inr hC

private def SOWitListCN.exchR {T : CookNguyenTheory} :
    ∀ (Δ₁ : List SigmaB1Form) (δ₁ δ₂ : SigmaB1Form) (Δ₂ : List SigmaB1Form),
      SOWitListCN T (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) → SOWitListCN T (Δ₁ ++ δ₂ :: δ₁ :: Δ₂)
  | [], .s0 _, .s0 _, _, W => W
  | [], .s0 _, .bExStr _ _ _, _, W => W
  | [], .bExStr _ _ _, .s0 _, _, W => W
  | [], .bExStr _ _ _, .bExStr _ _ _, _, (w₁, w₂, W) => (w₂, w₁, W)
  | .s0 _ :: Δ₁, δ₁, δ₂, Δ₂, W => SOWitListCN.exchR Δ₁ δ₁ δ₂ Δ₂ W
  | .bExStr _ _ _ :: Δ₁, δ₁, δ₂, Δ₂, (w, W) => (w, SOWitListCN.exchR Δ₁ δ₁ δ₂ Δ₂ W)

private theorem satSOWitListCN_exchR {T : CookNguyenTheory} (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ₁ : List SigmaB1Form) (δ₁ δ₂ : SigmaB1Form) (Δ₂ : List SigmaB1Form)
      (W : SOWitListCN T (Δ₁ ++ δ₁ :: δ₂ :: Δ₂)),
      satSOWitListCN ρ σ (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) W →
      satSOWitListCN ρ σ (Δ₁ ++ δ₂ :: δ₁ :: Δ₂) (SOWitListCN.exchR Δ₁ δ₁ δ₂ Δ₂ W)
  | [], .s0 _, .s0 _, _, _, h => by
      rcases h with h1 | h2 | hr
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr hr)
  | [], .s0 _, .bExStr _ _ _, _, (_, _), h => by
      rcases h with h1 | h2 | hr
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr hr)
  | [], .bExStr _ _ _, .s0 _, _, (_, _), h => by
      rcases h with h1 | h2 | hr
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr hr)
  | [], .bExStr _ _ _, .bExStr _ _ _, _, (_, _, _), h => by
      rcases h with h1 | h2 | hr
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr hr)
  | .s0 _ :: Δ₁, δ₁, δ₂, Δ₂, W, h => by
      rcases h with h1 | hr
      · exact Or.inl h1
      · exact Or.inr (satSOWitListCN_exchR ρ σ Δ₁ δ₁ δ₂ Δ₂ W hr)
  | .bExStr _ _ _ :: Δ₁, δ₁, δ₂, Δ₂, (_, W), h => by
      rcases h with h1 | hr
      · exact Or.inl h1
      · exact Or.inr (satSOWitListCN_exchR ρ σ Δ₁ δ₁ δ₂ Δ₂ W hr)

private def SOWitListCN.ite {T : CookNguyenTheory} (cond : SigmaB0Form) :
    (Δ : List SigmaB1Form) → SOWitListCN T Δ → SOWitListCN T Δ → SOWitListCN T Δ
  | [], _, _ => PUnit.unit
  | .s0 _ :: Δ, W₁, W₂ => SOWitListCN.ite cond Δ W₁ W₂
  | .bExStr _ t _ :: Δ, (w₁, W₁), (w₂, W₂) =>
      (⟨.ite cond t w₁.1 w₂.1, rfl⟩, SOWitListCN.ite cond Δ W₁ W₂)

private theorem satSOWitListCN_ite {T : CookNguyenTheory} (cond : SigmaB0Form) (ρ : Nat → Nat)
    (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (W₁ W₂ : SOWitListCN T Δ),
      (satSigmaB0 ρ σ cond = true → satSOWitListCN ρ σ Δ W₁) →
      (satSigmaB0 ρ σ cond = false → satSOWitListCN ρ σ Δ W₂) →
      satSOWitListCN ρ σ Δ (SOWitListCN.ite cond Δ W₁ W₂)
  | [], _, _, h1, h2 => by cases hc : satSigmaB0 ρ σ cond with | true => exact h1 hc | false => exact h2 hc
  | .s0 _ :: Δ, W₁, W₂, h1, h2 => by
      cases hc : satSigmaB0 ρ σ cond with
      | true =>
          rcases h1 hc with hφ | hr
          · exact Or.inl hφ
          · exact Or.inr (satSOWitListCN_ite cond ρ σ Δ W₁ W₂ (fun _ => hr)
              (fun hf => by rw [hc] at hf; cases hf))
      | false =>
          rcases h2 hc with hφ | hr
          · exact Or.inl hφ
          · exact Or.inr (satSOWitListCN_ite cond ρ σ Δ W₁ W₂
              (fun ht => by rw [hc] at ht; cases ht) (fun _ => hr))
  | .bExStr Y t φ :: Δ, (w₁, W₁), (w₂, W₂), h1, h2 => by
      have hpad1 : padToLen (w₁.1.eval ρ σ) (t.eval ρ σ) = w₁.1.eval ρ σ :=
        padToLen_of_eq (by rw [SOWitCN.eval_length, w₁.2])
      have hpad2 : padToLen (w₂.1.eval ρ σ) (t.eval ρ σ) = w₂.1.eval ρ σ :=
        padToLen_of_eq (by rw [SOWitCN.eval_length, w₂.2])
      cases hc : satSigmaB0 ρ σ cond with
      | true =>
          rcases h1 hc with hφ | hr
          · left; dsimp only [SOWitListCN.ite, SOWitCN.eval]; simp only [hc, ite_true, hpad1]; exact hφ
          · exact Or.inr (satSOWitListCN_ite cond ρ σ Δ W₁ W₂ (fun _ => hr)
              (fun hf => by rw [hc] at hf; cases hf))
      | false =>
          rcases h2 hc with hφ | hr
          · left; dsimp only [SOWitListCN.ite, SOWitCN.eval]
            simp only [hc, Bool.false_eq_true, ite_false, hpad2]; exact hφ
          · exact Or.inr (satSOWitListCN_ite cond ρ σ Δ W₁ W₂
              (fun ht => by rw [hc] at ht; cases ht) (fun _ => hr))

private def SOWitListCN.iteSat {T : CookNguyenTheory} (Y : Nat) (cand : SOWitCN T)
    (φ : SigmaB0Form) : (Δ : List SigmaB1Form) →
    SOWitListCN T Δ → SOWitListCN T Δ → SOWitListCN T Δ
  | [], _, _ => PUnit.unit
  | .s0 _ :: Δ, W₁, W₂ => SOWitListCN.iteSat Y cand φ Δ W₁ W₂
  | .bExStr _ t _ :: Δ, (w₁, W₁), (w₂, W₂) =>
      (⟨.iteSat Y cand φ t w₁.1 w₂.1, rfl⟩, SOWitListCN.iteSat Y cand φ Δ W₁ W₂)

private theorem satSOWitListCN_iteSat {T : CookNguyenTheory} (Y : Nat) (cand : SOWitCN T)
    (φ : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (W₁ W₂ : SOWitListCN T Δ),
      (satSigmaB0 ρ (updateEnv σ Y (cand.eval ρ σ)) φ = true → satSOWitListCN ρ σ Δ W₁) →
      (satSigmaB0 ρ (updateEnv σ Y (cand.eval ρ σ)) φ = false → satSOWitListCN ρ σ Δ W₂) →
      satSOWitListCN ρ σ Δ (SOWitListCN.iteSat Y cand φ Δ W₁ W₂)
  | [], _, _, h1, h2 => by
      cases hc : satSigmaB0 ρ (updateEnv σ Y (cand.eval ρ σ)) φ with
      | true => exact h1 hc
      | false => exact h2 hc
  | .s0 _ :: Δ, W₁, W₂, h1, h2 => by
      cases hc : satSigmaB0 ρ (updateEnv σ Y (cand.eval ρ σ)) φ with
      | true =>
          rcases h1 hc with hφ | hr
          · exact Or.inl hφ
          · exact Or.inr (satSOWitListCN_iteSat Y cand φ ρ σ Δ W₁ W₂ (fun _ => hr)
              (fun hf => by rw [hc] at hf; cases hf))
      | false =>
          rcases h2 hc with hφ | hr
          · exact Or.inl hφ
          · exact Or.inr (satSOWitListCN_iteSat Y cand φ ρ σ Δ W₁ W₂
              (fun ht => by rw [hc] at ht; cases ht) (fun _ => hr))
  | .bExStr Y' t ψ :: Δ, (w₁, W₁), (w₂, W₂), h1, h2 => by
      have hpad1 : padToLen (w₁.1.eval ρ σ) (t.eval ρ σ) = w₁.1.eval ρ σ :=
        padToLen_of_eq (by rw [SOWitCN.eval_length, w₁.2])
      have hpad2 : padToLen (w₂.1.eval ρ σ) (t.eval ρ σ) = w₂.1.eval ρ σ :=
        padToLen_of_eq (by rw [SOWitCN.eval_length, w₂.2])
      cases hc : satSigmaB0 ρ (updateEnv σ Y (cand.eval ρ σ)) φ with
      | true =>
          rcases h1 hc with hψ | hr
          · left; dsimp only [SOWitListCN.iteSat, SOWitCN.eval]; simp only [hc, ite_true, hpad1]; exact hψ
          · exact Or.inr (satSOWitListCN_iteSat Y cand φ ρ σ Δ W₁ W₂ (fun _ => hr)
              (fun hf => by rw [hc] at hf; cases hf))
      | false =>
          rcases h2 hc with hψ | hr
          · left; dsimp only [SOWitListCN.iteSat, SOWitCN.eval]
            simp only [hc, Bool.false_eq_true, ite_false, hpad2]; exact hψ
          · exact Or.inr (satSOWitListCN_iteSat Y cand φ ρ σ Δ W₁ W₂
              (fun ht => by rw [hc] at ht; cases ht) (fun _ => hr))

private def SOWitListCN.letStr {T : CookNguyenTheory} (Z : Nat) (g : SOWitCN T) :
    (Δ : List SigmaB1Form) → (∀ δ ∈ Δ, δ.hasStrVar Z = false) →
    SOWitListCN T Δ → SOWitListCN T Δ
  | [], _, _ => PUnit.unit
  | .s0 _ :: Δ, hZ, W =>
      SOWitListCN.letStr Z g Δ (fun δ hδ => hZ δ (List.mem_cons_of_mem _ hδ)) W
  | .bExStr _ t _ :: Δ, hZ, (w, W) =>
      have hZt : t.hasStrVar Z = false := by
        have hm := hZ _ List.mem_cons_self
        simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff] at hm
        exact hm.1.2
      (⟨.letStr Z t hZt g w.1, rfl⟩,
       SOWitListCN.letStr Z g Δ (fun δ hδ => hZ δ (List.mem_cons_of_mem _ hδ)) W)

private theorem updateEnv_swap_str (σ : Nat → Word) {Z Y : Nat} (hZY : Z ≠ Y) (gw yw : Word) :
    updateEnv (updateEnv σ Y yw) Z gw = updateEnv (updateEnv σ Z gw) Y yw := by
  funext U
  rcases Decidable.em (U = Y) with rfl | hUY
  · rcases Decidable.em (U = Z) with rfl | hUZ
    · exact absurd rfl hZY
    · simp [updateEnv, hUZ]
  · rcases Decidable.em (U = Z) with rfl | hUZ
    · simp [updateEnv, hUY]
    · simp [updateEnv, hUY, hUZ]

private theorem satSOWitListCN_letStr {T : CookNguyenTheory} (Z : Nat) (g : SOWitCN T)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (hZ : ∀ δ ∈ Δ, δ.hasStrVar Z = false) (W : SOWitListCN T Δ),
      satSOWitListCN ρ (updateEnv σ Z (g.eval ρ σ)) Δ W →
      satSOWitListCN ρ σ Δ (SOWitListCN.letStr Z g Δ hZ W)
  | [], _, _, h => False.elim h
  | .s0 φ :: Δ, hZ, W, h => by
      rcases h with h1 | hr
      · left
        have hZφ : φ.hasStrVar Z = false := hZ _ List.mem_cons_self
        rwa [satSigmaB0_updateStr_unused Z (g.eval ρ σ) σ φ ρ hZφ] at h1
      · exact Or.inr (satSOWitListCN_letStr Z g ρ σ Δ
          (fun δ hδ => hZ δ (List.mem_cons_of_mem _ hδ)) W hr)
  | .bExStr Y t φ :: Δ, hZ, (w, W), h => by
      have hm := hZ _ List.mem_cons_self
      simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hm
      have hZY : Z ≠ Y := Ne.symm hm.1.1
      have hZt : t.hasStrVar Z = false := hm.1.2
      have hZφ : φ.hasStrVar Z = false := hm.2
      rcases h with h1 | hr
      · left
        dsimp only [SOWitListCN.letStr, SOWitCN.eval]
        have hlen : (w.1.eval ρ (updateEnv σ Z (g.eval ρ σ))).length = t.eval ρ σ := by
          rw [SOWitCN.eval_length, w.2, numTerm_eval_updateStr_unused' Z (g.eval ρ σ) ρ σ t hZt]
        rw [padToLen_of_eq hlen]
        rw [← updateEnv_swap_str σ hZY] at h1
        rwa [satSigmaB0_updateStr_unused Z (g.eval ρ σ) (updateEnv σ Y _) φ ρ hZφ] at h1
      · exact Or.inr (satSOWitListCN_letStr Z g ρ σ Δ
          (fun δ hδ => hZ δ (List.mem_cons_of_mem _ hδ)) W hr)

private def SOWitListCN.iterStep {T : CookNguyenTheory} (hT : T = .v1)
    (x Y Z : Nat) (boundTerm lenTerm : NumTerm) (φ : SigmaB0Form)
    (wBase wStep : SOWitCN T) :
    (Δ : List SigmaB1Form) → SOWitListCN T Δ → SOWitListCN T Δ → SOWitListCN T Δ
  | [], _, _ => PUnit.unit
  | .s0 _ :: Δ, Wb, Ws => SOWitListCN.iterStep hT x Y Z boundTerm lenTerm φ wBase wStep Δ Wb Ws
  | .bExStr _ outLen _ :: Δ, (tb, Wb), (ts, Ws) =>
      (⟨.iterTail hT x Y Z boundTerm lenTerm outLen φ wBase wStep tb.1 ts.1, rfl⟩,
       SOWitListCN.iterStep hT x Y Z boundTerm lenTerm φ wBase wStep Δ Wb Ws)

private def satIterAt {T : CookNguyenTheory} (ρ : Nat → Nat) (σ : Nat → Word)
    (x Y Z len : Nat) (φ : SigmaB0Form) (stepH : (Nat → Nat) → (Nat → Word) → Word)
    (baseH : Word) (m : Nat) :
    (Δ : List SigmaB1Form) → SOWitListCN T Δ → SOWitListCN T Δ → Prop
  | [], _, _ => False
  | .s0 ψ :: Δ, Wb, Ws =>
      satSigmaB0 ρ σ ψ = true ∨ satIterAt ρ σ x Y Z len φ stepH baseH m Δ Wb Ws
  | .bExStr Y' outLen ψ :: Δ, (tb, Wb), (ts, Ws) =>
      let w := evalIterTailAux x Y Z len (outLen.eval ρ σ) φ stepH ts.1.eval ρ σ baseH
        (tb.1.eval ρ σ) m
      satSigmaB0 ρ (updateEnv σ Y' w) ψ = true ∨
        satIterAt ρ σ x Y Z len φ stepH baseH m Δ Wb Ws

private theorem satIterAt_zero {T : CookNguyenTheory} (ρ : Nat → Nat) (σ : Nat → Word)
    (x Y Z len : Nat) (φ : SigmaB0Form) (stepH : (Nat → Nat) → (Nat → Word) → Word)
    (baseH : Word) :
    ∀ (Δ : List SigmaB1Form) (Wb Ws : SOWitListCN T Δ),
      satSOWitListCN ρ σ Δ Wb → satIterAt ρ σ x Y Z len φ stepH baseH 0 Δ Wb Ws
  | [], _, _, h => False.elim h
  | .s0 _ :: _, _, _, Or.inl h => Or.inl h
  | .s0 _ :: Δ, Wb, Ws, Or.inr hr => Or.inr (satIterAt_zero ρ σ x Y Z len φ stepH baseH Δ Wb Ws hr)
  | .bExStr _ outLen _ :: _, (tb, _), _, Or.inl h => by
      left
      dsimp only [evalIterTailAux]
      rw [padToLen_of_eq (by rw [SOWitCN.eval_length, tb.2])]
      exact h
  | .bExStr _ _ _ :: Δ, (_, Wb), (_, Ws), Or.inr hr =>
      Or.inr (satIterAt_zero ρ σ x Y Z len φ stepH baseH Δ Wb Ws hr)

private theorem satIterAt_succ_ok {T : CookNguyenTheory} (ρ : Nat → Nat) (σ : Nat → Word)
    (x Y Z len : Nat) (φ : SigmaB0Form) (stepH : (Nat → Nat) → (Nat → Word) → Word)
    (baseH : Word) (m : Nat)
    (hok : ((evalIterState x Y Z len φ stepH ρ σ baseH m).2 &&
      satSigmaB0 (updateEnv ρ x m)
        (updateEnv σ Y (evalIterState x Y Z len φ stepH ρ σ baseH m).1) φ) = true) :
    ∀ (Δ : List SigmaB1Form),
      (∀ δ ∈ Δ, sigmaB1MaxNumVar δ < x) →
      (∀ δ ∈ Δ, δ.hasStrVar Z = false) →
      ∀ (Wb Ws : SOWitListCN T Δ),
        satSOWitListCN (updateEnv ρ x m)
          (updateEnv σ Z (evalIterState x Y Z len φ stepH ρ σ baseH m).1) Δ Ws →
        satIterAt ρ σ x Y Z len φ stepH baseH (m + 1) Δ Wb Ws
  | [], _, _, _, _, h => False.elim h
  | .s0 ψ :: Δ, hxΔ, hZΔ, Wb, Ws, h => by
      have hxψ : ψ.maxVar < x := hxΔ _ List.mem_cons_self
      have hZψ : ψ.hasStrVar Z = false := hZΔ _ List.mem_cons_self
      rcases h with h1 | hr
      · left
        rw [satSigmaB0_updateStr_unused Z _ σ ψ (updateEnv ρ x m) hZψ,
          satSigmaB0_congr_env σ ψ (updateEnv ρ x m) ρ fun y hy =>
            updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hxψ))] at h1
        exact h1
      · exact Or.inr (satIterAt_succ_ok ρ σ x Y Z len φ stepH baseH m hok Δ
          (fun δ hδ => hxΔ δ (List.mem_cons_of_mem _ hδ))
          (fun δ hδ => hZΔ δ (List.mem_cons_of_mem _ hδ)) Wb Ws hr)
  | .bExStr Y' outLen ψ :: Δ, hxΔ, hZΔ, (tb, Wb), (ts, Ws), h => by
      have hx_mem := hxΔ _ List.mem_cons_self
      have hZ_mem := hZΔ _ List.mem_cons_self
      simp only [sigmaB1MaxNumVar, Nat.max_lt] at hx_mem
      simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ_mem
      have hZY' : Z ≠ Y' := Ne.symm hZ_mem.1.1
      have hZout : outLen.hasStrVar Z = false := hZ_mem.1.2
      have hZψ : ψ.hasStrVar Z = false := hZ_mem.2
      rcases h with h1 | hr
      · left
        dsimp only [evalIterTailAux]
        rw [show ((evalIterState x Y Z len φ stepH ρ σ baseH m).2 &&
            satSigmaB0 (updateEnv ρ x m)
              (updateEnv σ Y (evalIterState x Y Z len φ stepH ρ σ baseH m).1) φ) = true from hok]
        simp only [ite_true]
        set prev := evalIterState x Y Z len φ stepH ρ σ baseH m
        have hlen : (ts.1.eval (updateEnv ρ x m) (updateEnv σ Z prev.1)).length =
            outLen.eval ρ σ := by
          rw [SOWitCN.eval_length, ts.2,
            numTerm_eval_updateStr_unused' Z prev.1 (updateEnv ρ x m) σ outLen hZout,
            numTerm_eval_update_gt x m ρ σ outLen hx_mem.1]
        rw [padToLen_of_eq hlen]
        rw [← updateEnv_swap_str σ hZY',
          satSigmaB0_updateStr_unused Z prev.1 (updateEnv σ Y' _) ψ (updateEnv ρ x m) hZψ,
          satSigmaB0_congr_env (updateEnv σ Y' _) ψ (updateEnv ρ x m) ρ fun y hy =>
            updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hx_mem.2))] at h1
        exact h1
      · exact Or.inr (satIterAt_succ_ok ρ σ x Y Z len φ stepH baseH m hok Δ
          (fun δ hδ => hxΔ δ (List.mem_cons_of_mem _ hδ))
          (fun δ hδ => hZΔ δ (List.mem_cons_of_mem _ hδ)) Wb Ws hr)

private theorem satIterAt_succ_nok {T : CookNguyenTheory} (ρ : Nat → Nat) (σ : Nat → Word)
    (x Y Z len : Nat) (φ : SigmaB0Form) (stepH : (Nat → Nat) → (Nat → Word) → Word)
    (baseH : Word) (m : Nat)
    (hnok : ((evalIterState x Y Z len φ stepH ρ σ baseH m).2 &&
      satSigmaB0 (updateEnv ρ x m)
        (updateEnv σ Y (evalIterState x Y Z len φ stepH ρ σ baseH m).1) φ) = false) :
    ∀ (Δ : List SigmaB1Form) (Wb Ws : SOWitListCN T Δ),
      satIterAt ρ σ x Y Z len φ stepH baseH m Δ Wb Ws →
      satIterAt ρ σ x Y Z len φ stepH baseH (m + 1) Δ Wb Ws
  | [], _, _, h => False.elim h
  | .s0 _ :: _, _, _, Or.inl h => Or.inl h
  | .s0 _ :: Δ, Wb, Ws, Or.inr hr =>
      Or.inr (satIterAt_succ_nok ρ σ x Y Z len φ stepH baseH m hnok Δ Wb Ws hr)
  | .bExStr _ _ _ :: _, (_, _), (_, _), Or.inl h => by
      left; dsimp only [evalIterTailAux]; simp only [hnok, Bool.false_eq_true, ite_false]; exact h
  | .bExStr _ _ _ :: Δ, (_, Wb), (_, Ws), Or.inr hr =>
      Or.inr (satIterAt_succ_nok ρ σ x Y Z len φ stepH baseH m hnok Δ Wb Ws hr)

private theorem satIterAt_eq_satIterStep {T : CookNguyenTheory} (hT : T = .v1)
    (x Y Z : Nat) (boundTerm lenTerm : NumTerm) (φ : SigmaB0Form)
    (wBase wStep : SOWitCN T) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (Wb Ws : SOWitListCN T Δ),
      satIterAt ρ σ x Y Z (lenTerm.eval ρ σ) φ wStep.eval (wBase.eval ρ σ)
        (boundTerm.eval ρ σ) Δ Wb Ws →
      satSOWitListCN ρ σ Δ (SOWitListCN.iterStep hT x Y Z boundTerm lenTerm φ wBase wStep Δ Wb Ws)
  | [], _, _, h => False.elim h
  | .s0 _ :: _, _, _, Or.inl h => Or.inl h
  | .s0 _ :: Δ, Wb, Ws, Or.inr hr =>
      Or.inr (satIterAt_eq_satIterStep hT x Y Z boundTerm lenTerm φ wBase wStep ρ σ Δ Wb Ws hr)
  | .bExStr _ _ _ :: _, (_, _), (_, _), Or.inl h => Or.inl h
  | .bExStr _ _ _ :: Δ, (_, Wb), (_, Ws), Or.inr hr =>
      Or.inr (satIterAt_eq_satIterStep hT x Y Z boundTerm lenTerm φ wBase wStep ρ σ Δ Wb Ws hr)

private def CookNguyenProof.proofSize {T : CookNguyenTheory} :
    {L : List (Nat × NumTerm)} → {Γ : List SigmaB0Form} → {Δ : List SigmaB1Form} →
    CookNguyenProof T L Γ Δ → Nat
  | _, _, _, .ofV0 _ | _, _, _, .ofV0Ext _ | _, _, _, .lenAx _ _ _
  | _, _, _, .comp _ _ _ _ _ _ _ | _, _, _, .numOnesAx _ _ _ _ _ _ _ _
  | _, _, _, .bfvAx _ _ _ _ | _, _, _, .pathAx _ _ _ _ _ _ _ _
  | _, _, _, .connAx _ _ _ _ _ _ _ _ | _, _, _, .matPowAx _ _ _ _ _ _ _ _ => 1
  | _, _, _, .weakLen _ p | _, _, _, .weakL _ p | _, _, _, .weakR _ p
  | _, _, _, .contrL _ p | _, _, _, .contrR _ p | _, _, _, .exchL _ _ p
  | _, _, _, .exchR _ _ p | _, _, _, .exStrR _ _ _ _ _ p | _, _, _, .exStrRename _ _ _ _ _ p =>
      p.proofSize + 1
  | _, _, _, .cutSigmaB0 _ p1 p2
  | _, _, _, .cutSigmaB1 _ _ _ _ _ _ _ _ _ p1 p2
  | _, _, _, .indSigmaB1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 p2 =>
      p1.proofSize + p2.proofSize + 1

private theorem CookNguyenProof.proofSize_pos {T : CookNguyenTheory}
    {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : CookNguyenProof T L Γ Δ) : 0 < π.proofSize := by
  cases π <;> exact Nat.succ_pos _

private def extractSOWitnessAuxCN {T : CookNguyenTheory} : (fuel : Nat) →
    {L : List (Nat × NumTerm)} → {Γ : List SigmaB0Form} → {Δ : List SigmaB1Form} →
    (π : CookNguyenProof T L Γ Δ) → π.proofSize ≤ fuel →
    { W : SOWitListCN T Δ //
      ∀ (ρ : Nat → Nat) (σ : Nat → Word),
        (∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ) →
        (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        satSOWitListCN ρ σ Δ W }
  | 0, _, _, _, p, h => absurd h (Nat.not_le_of_gt p.proofSize_pos)
  | fuel + 1, _, _, _, .ofV0 π₀, _ =>
      ⟨defaultSOWitListCN T _, fun ρ σ _ hΓ => by
        obtain ⟨δ, hδ, hsat⟩ := v0Proof_sound π₀ ρ σ hΓ
        exact satSOWitListCN_of_s0_mem ρ σ _ δ _ hδ hsat⟩
  | fuel + 1, _, _, _, .ofV0Ext π₀, _ =>
      ⟨defaultSOWitListCN T _, fun ρ σ _ hΓ => by
        obtain ⟨δ, hδ, hsat⟩ := v0ExtProof_sound π₀ ρ σ hΓ
        exact satSOWitListCN_of_s0_mem ρ σ _ δ _ hδ hsat⟩
  | fuel + 1, _, _, _, .lenAx X t hL, _ =>
      ⟨defaultSOWitListCN T _, fun ρ σ hLen _ => by
        left; dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
        exact decide_eq_true (hLen (X, t) hL)⟩
  | fuel + 1, _, _, _, .weakLen p π, h =>
      let r := extractSOWitnessAuxCN fuel π (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hLen hΓ => r.2 ρ σ (fun q hq => hLen q (List.mem_cons_of_mem p hq)) hΓ⟩
  | fuel + 1, _, _, _, .weakL φ π, h =>
      let r := extractSOWitnessAuxCN fuel π (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hLen hΓ => r.2 ρ σ hLen (fun γ hγ => hΓ γ (List.mem_cons_of_mem φ hγ))⟩
  | fuel + 1, _, _, _, .weakR δ π, h =>
      let r := extractSOWitnessAuxCN fuel π (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      ⟨SOWitListCN.weakR δ r.1, fun ρ σ hLen hΓ =>
        satSOWitListCN_weakR ρ σ δ r.1 (r.2 ρ σ hLen hΓ)⟩
  | fuel + 1, _, _, _, .contrL φ π, h =>
      let r := extractSOWitnessAuxCN fuel π (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hLen hΓ => r.2 ρ σ hLen fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hr
        · exact hΓ _ List.mem_cons_self
        · exact hΓ γ hr⟩
  | fuel + 1, _, _, _, .contrR δ π, h =>
      let r := extractSOWitnessAuxCN fuel π (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      ⟨SOWitListCN.contrR δ r.1, fun ρ σ hLen hΓ =>
        satSOWitListCN_contrR ρ σ δ r.1 (r.2 ρ σ hLen hΓ)⟩
  | fuel + 1, _, _, _, .exchL φ ψ π, h =>
      let r := extractSOWitnessAuxCN fuel π (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hLen hΓ => r.2 ρ σ hLen fun γ hγ => hΓ γ (by
        rcases List.mem_append.mp hγ with h1 | h2
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact List.mem_append_right _ (List.mem_cons_of_mem ψ List.mem_cons_self)
          · rcases List.mem_cons.mp h2' with rfl | h2''
            · exact List.mem_append_right _ List.mem_cons_self
            · exact List.mem_append_right _
                (List.mem_cons_of_mem ψ (List.mem_cons_of_mem φ h2'')))⟩
  | fuel + 1, _, _, _, .exchR δ₁ δ₂ π, h =>
      let r := extractSOWitnessAuxCN fuel π (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      ⟨SOWitListCN.exchR _ δ₁ δ₂ _ r.1, fun ρ σ hLen hΓ =>
        satSOWitListCN_exchR ρ σ _ δ₁ δ₂ _ r.1 (r.2 ρ σ hLen hΓ)⟩
  | fuel + 1, _, _, _, .exStrR Y t φ F hlen π, h =>
      let r := extractSOWitnessAuxCN fuel π (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      ⟨(⟨.strDef F, hlen⟩, r.1), fun ρ σ hLen hΓ => by
        rcases r.2 ρ σ hLen hΓ with h1 | hr
        · left; dsimp only [SOWitCN.eval]; rw [← satSigmaB0_substStr Y F φ ρ σ]; exact h1
        · exact Or.inr hr⟩
  | fuel + 1, _, _, _, .exStrRename Y Z t φ hL π, h =>
      let r := extractSOWitnessAuxCN fuel π (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      ⟨(⟨.strVarClamp Z t, rfl⟩, r.1), fun ρ σ hLen hΓ => by
        rcases r.2 ρ σ hLen hΓ with h1 | hr
        · left
          dsimp only [SOWitCN.eval]
          rw [padToLen_of_eq (hLen (Z, t) hL), ← satSigmaB0_renameStr Y Z σ φ ρ]
          exact h1
        · exact Or.inr hr⟩
  | fuel + 1, _, _, _, .comp Y t ψ x _ hYt hYψ, _ =>
      let F : SigmaB0StrDef := { lenTerm := t, bitVar := x, bitForm := ψ }
      ⟨(⟨.strDef F, rfl⟩, defaultSOWitListCN T _), fun ρ σ _ _ => by
        left
        dsimp only [SOWitCN.eval, satSigmaB0]
        rw [numTerm_eval_updateStr_unused' Y (F.eval ρ σ) ρ σ t hYt, List.all_eq_true]
        intro i hi
        have hilt : i < t.eval ρ σ := List.mem_range.mp hi
        rw [satSigmaB0_iff]
        dsimp only [satSigmaB0]
        rw [satSigmaB0_updateStr_unused Y (F.eval ρ σ) σ ψ (updateEnv ρ x i) hYψ,
          updateEnv_same, SigmaB0StrDef.eval_lookup]
        have hidx : (NumTerm.var x).eval (updateEnv ρ x i) (updateEnv σ Y (F.eval ρ σ)) = i := by
          dsimp only [NumTerm.eval, NumTerm.evalLen]; exact updateEnv_same ρ x i
        rw [hidx]
        dsimp only [F]
        rw [decide_eq_true hilt, Bool.true_and]
        exact beq_self_eq_true _⟩
  | fuel + 1, _, _, _, .cutSigmaB0 φ p1 p2, h =>
      let r₁ := extractSOWitnessAuxCN fuel p1 (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      let r₂ := extractSOWitnessAuxCN fuel p2 (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      ⟨SOWitListCN.ite φ _ r₂.1 r₁.1, fun ρ σ hLen hΓ =>
        satSOWitListCN_ite φ ρ σ _ r₂.1 r₁.1
          (fun hφ => r₂.2 ρ σ hLen fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hγ'
            · exact hφ
            · exact hΓ γ hγ')
          (fun hnf => by
            rcases r₁.2 ρ σ hLen hΓ with hφ | hr
            · rw [hφ] at hnf; cases hnf
            · exact hr)⟩
  | fuel + 1, L', Γ', Δ', .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2, h =>
      let r₁ := extractSOWitnessAuxCN fuel p1 (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      let r₂ := extractSOWitnessAuxCN fuel p2 (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      let w := r₁.1.1
      let W₁ := r₁.1.2
      let W₂ := SOWitListCN.letStr Z w.1 Δ' hZΔ r₂.1
      ⟨SOWitListCN.iteSat Y w.1 φ Δ' W₂ W₁, fun ρ σ hLen hΓ =>
        satSOWitListCN_iteSat Y w.1 φ ρ σ Δ' W₂ W₁
          (fun hφ => by
            let σ' := updateEnv σ Z (w.1.eval ρ σ)
            have hLen' : ∀ p ∈ (Z, t) :: L', (σ' p.1).length = p.2.eval ρ σ' := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · dsimp only [σ']
                rw [updateEnv_same, SOWitCN.eval_length, w.2,
                  numTerm_eval_updateStr_unused' Z (w.1.eval ρ σ) ρ σ t hZt]
              · obtain ⟨hne, hno⟩ := hZL p hp'
                dsimp only [σ']
                rw [updateEnv_ne σ _ hne, numTerm_eval_updateStr_unused' Z _ ρ σ p.2 hno]
                exact hLen p hp'
            have hΓ' : ∀ γ ∈ sigmaB0RenameStr Y Z φ :: Γ', satSigmaB0 ρ σ' γ = true := by
              intro γ hγ
              rcases List.mem_cons.mp hγ with rfl | hγ'
              · dsimp only [σ']
                rw [satSigmaB0_renameStr_update Y Z _ φ hZφ ρ σ]; exact hφ
              · dsimp only [σ']
                rw [satSigmaB0_updateStr_unused Z _ σ γ ρ (hZΓ γ hγ')]; exact hΓ γ hγ'
            exact satSOWitListCN_letStr Z w.1 ρ σ Δ' hZΔ r₂.1 (r₂.2 ρ σ' hLen' hΓ'))
          (fun hnf => by
            rcases r₁.2 ρ σ hLen hΓ with hφ | hr
            · rw [hφ] at hnf; cases hnf
            · exact hr)⟩
  | fuel + 1, _, _, _, .numOnesAx hT X Y nTerm wTerm hYX hYn hYw, _ =>
      ⟨(⟨.numOnes hT X nTerm wTerm, rfl⟩, defaultSOWitListCN T _), fun ρ σ _ _ => by
        left; exact sat_numOnesForm_evalNumOnes X Y nTerm wTerm (Ne.symm hYX) hYn hYw ρ σ⟩
  | fuel + 1, _, _, _, .bfvAx hT spec Y hY, _ =>
      ⟨(⟨.bfv hT spec, rfl⟩, defaultSOWitListCN T _), fun ρ σ _ _ => by
        left; exact sat_bfvForm_evalBFV spec Y hY ρ σ⟩
  | fuel + 1, _, _, _, .pathAx hT E Y aTerm sTerm hYE hYa hYs, _ =>
      ⟨(⟨.path hT E aTerm sTerm, rfl⟩, defaultSOWitListCN T _), fun ρ σ _ _ => by
        left; exact sat_pathForm_evalPath E Y aTerm sTerm hYE hYa hYs ρ σ⟩
  | fuel + 1, _, _, _, .connAx hT E Y aTerm sTerm hYE hYa hYs, _ =>
      ⟨(⟨.conn hT E aTerm sTerm, rfl⟩, defaultSOWitListCN T _), fun ρ σ _ _ => by
        left; exact sat_connForm_evalConn E Y aTerm sTerm hYE hYa hYs ρ σ⟩
  | fuel + 1, _, _, _, .matPowAx hT E Y aTerm qTerm hYE hYa hYq, _ =>
      ⟨(⟨.matPow hT E aTerm qTerm, rfl⟩, defaultSOWitListCN T _), fun ρ σ _ _ => by
        left; exact sat_matPowForm_evalMatPow E Y aTerm qTerm hYE hYa hYq ρ σ⟩
  | fuel + 1, L', Γ', _, @CookNguyenProof.indSigmaB1 _ _ _ Δ' hT x boundTerm lenTerm Y Z φ
      hxL hxΓ hxΔ hxb hxlen hZL hZb hZlen hZΓ hZΔ hZφ hYb πBase πStep, h =>
      let rBase := extractSOWitnessAuxCN fuel πBase (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      let rStep := extractSOWitnessAuxCN fuel πStep (by dsimp only [CookNguyenProof.proofSize] at h; omega)
      let wBase := rBase.1.1
      let WBase := rBase.1.2
      let wStep := rStep.1.1
      let WStep := rStep.1.2
      let wHead : { w : SOWitCN T // w.lenTerm = lenTerm } :=
        ⟨.iterHead hT x Y Z boundTerm lenTerm φ wBase.1 wStep.1, rfl⟩
      let WTail := SOWitListCN.iterStep hT x Y Z boundTerm lenTerm φ wBase.1 wStep.1 Δ' WBase WStep
      ⟨(wHead, WTail), fun ρ σ hLen hΓ => by
        set B := boundTerm.eval ρ σ
        set len := lenTerm.eval ρ σ
        have hstep : ∀ k ≤ B,
            ((evalIterState x Y Z len φ wStep.1.eval ρ σ (wBase.1.eval ρ σ) k).2 = true ∧
              satSigmaB0 (updateEnv ρ x k)
                (updateEnv σ Y
                  (evalIterState x Y Z len φ wStep.1.eval ρ σ (wBase.1.eval ρ σ) k).1) φ = true) ∨
            (((evalIterState x Y Z len φ wStep.1.eval ρ σ (wBase.1.eval ρ σ) k).2 = false ∨
              satSigmaB0 (updateEnv ρ x k)
                (updateEnv σ Y
                  (evalIterState x Y Z len φ wStep.1.eval ρ σ (wBase.1.eval ρ σ) k).1) φ = false) ∧
              satIterAt ρ σ x Y Z len φ wStep.1.eval (wBase.1.eval ρ σ) k Δ' WBase WStep) := by
          intro k
          induction k with
          | zero =>
              intro _
              have hbaseH : evalIterState x Y Z len φ wStep.1.eval ρ σ (wBase.1.eval ρ σ) 0 =
                  (wBase.1.eval ρ σ, true) := by
                dsimp only [evalIterState]
                rw [padToLen_of_eq (by rw [SOWitCN.eval_length, wBase.2])]
              cases hs0 : satSigmaB0 (updateEnv ρ x 0)
                  (updateEnv σ Y (wBase.1.eval ρ σ)) φ with
              | true => left; rw [hbaseH]; exact ⟨rfl, hs0⟩
              | false =>
                  right
                  have hsat_b := rBase.2 ρ σ hLen hΓ
                  rcases hsat_b with h1 | hr
                  · rw [satSigmaB0_substNum] at h1
                    dsimp only [NumTerm.eval, NumTerm.evalLen] at h1
                    rw [h1] at hs0; cases hs0
                  · rw [hbaseH]
                    exact ⟨Or.inr hs0, satIterAt_zero ρ σ x Y Z len φ wStep.1.eval
                      (wBase.1.eval ρ σ) Δ' WBase WStep hr⟩
          | succ k ihk =>
              intro hkB
              rcases ihk (Nat.le_of_succ_le hkB) with ⟨h2, hφk⟩ | ⟨hfail, htail⟩
              · set prev := evalIterState x Y Z len φ wStep.1.eval ρ σ (wBase.1.eval ρ σ) k
                have hok : (prev.2 && satSigmaB0 (updateEnv ρ x k)
                    (updateEnv σ Y prev.1) φ) = true := by rw [h2, hφk]; rfl
                have hnext : evalIterState x Y Z len φ wStep.1.eval ρ σ (wBase.1.eval ρ σ) (k + 1) =
                    (padToLen (wStep.1.eval (updateEnv ρ x k) (updateEnv σ Z prev.1)) len, true) := by
                  dsimp only [evalIterState]
                  dsimp only [prev] at hok ⊢
                  simp only [hok, ite_true]
                let ρk := updateEnv ρ x k
                let σ' := updateEnv σ Z prev.1
                have hprev_len : prev.1.length = len :=
                  evalIterState_length x Y Z len φ wStep.1.eval ρ σ (wBase.1.eval ρ σ) k
                have hLen' : ∀ p ∈ (Z, lenTerm) :: L', (σ' p.1).length = p.2.eval ρk σ' := by
                  intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · dsimp only [σ']
                    rw [updateEnv_same, numTerm_eval_updateStr_unused' Z prev.1 ρk σ lenTerm hZlen,
                      numTerm_eval_update_gt x k ρ σ lenTerm hxlen]
                    exact hprev_len
                  · obtain ⟨hne, hno⟩ := hZL p hp'
                    dsimp only [σ']
                    rw [updateEnv_ne σ _ hne, numTerm_eval_updateStr_unused' Z prev.1 ρk σ p.2 hno,
                      numTerm_eval_update_gt x k ρ σ p.2 (hxL p hp')]
                    exact hLen p hp'
                have hΓ' : ∀ γ ∈ (.lt (.var x) boundTerm) :: sigmaB0RenameStr Y Z φ :: Γ',
                    satSigmaB0 ρk σ' γ = true := by
                  intro γ hγ
                  rcases List.mem_cons.mp hγ with rfl | hγ1
                  · simp only [satSigmaB0, decide_eq_true_eq]
                    change ρk x < boundTerm.eval ρk σ'
                    dsimp only [ρk, σ']
                    rw [updateEnv_same, numTerm_eval_updateStr_unused' Z prev.1 ρk σ boundTerm hZb,
                      numTerm_eval_update_gt x k ρ σ boundTerm hxb]
                    exact hkB
                  · rcases List.mem_cons.mp hγ1 with rfl | hγ2
                    · dsimp only [σ']
                      rw [satSigmaB0_renameStr_update Y Z prev.1 φ hZφ ρk σ]; exact hφk
                    · dsimp only [σ']
                      rw [satSigmaB0_updateStr_unused Z prev.1 σ γ ρk (hZΓ γ hγ2),
                        satSigmaB0_congr_env σ γ ρk ρ fun y hy =>
                          updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy (hxΓ γ hγ2)))]
                      exact hΓ γ hγ2
                have hw'len : (wStep.1.eval ρk σ').length = len := by
                  rw [SOWitCN.eval_length, wStep.2,
                    numTerm_eval_updateStr_unused' Z prev.1 ρk σ lenTerm hZlen,
                    numTerm_eval_update_gt x k ρ σ lenTerm hxlen]
                have hnextClean : evalIterState x Y Z len φ wStep.1.eval ρ σ (wBase.1.eval ρ σ) (k + 1) =
                    (wStep.1.eval ρk σ', true) := by
                  rw [hnext, padToLen_of_eq hw'len]
                cases hsNext : satSigmaB0 (updateEnv ρ x (k + 1))
                    (updateEnv σ Y (wStep.1.eval ρk σ')) φ with
                | true => left; rw [hnextClean]; exact ⟨rfl, hsNext⟩
                | false =>
                    right
                    rcases rStep.2 ρk σ' hLen' hΓ' with h1 | hr
                    · have hw'sat_clean : satSigmaB0 ρk (updateEnv σ Y (wStep.1.eval ρk σ'))
                          (φ.substNum x (.add (.var x) .one)) = true := by
                        rcases hZφ with rfl | hZf
                        · have hidem : updateEnv (updateEnv σ Z prev.1) Z (wStep.1.eval ρk σ') =
                              updateEnv σ Z (wStep.1.eval ρk σ') := by
                            funext U; rcases Decidable.em (U = Z) with rfl | hUZ <;> simp [updateEnv, *]
                          rw [hidem] at h1; exact h1
                        · rcases Decidable.em (Z = Y) with hZY | hZY
                          · subst hZY
                            have hidem : updateEnv (updateEnv σ Z prev.1) Z (wStep.1.eval ρk σ') =
                                updateEnv σ Z (wStep.1.eval ρk σ') := by
                              funext U; rcases Decidable.em (U = Z) with rfl | hUZ <;> simp [updateEnv, *]
                            rw [hidem] at h1; exact h1
                          · rw [← updateEnv_swap_str σ hZY,
                              satSigmaB0_updateStr_unused Z prev.1 (updateEnv σ Y _) _ ρk
                                (sigmaB0Form_hasStrVar_substNum Z x _ φ hZf rfl)] at h1
                            exact h1
                      rw [satSigmaB0_substNum] at hw'sat_clean
                      have hupd : updateEnv ρk x
                          ((NumTerm.add (.var x) .one).eval ρk (updateEnv σ Y (wStep.1.eval ρk σ'))) =
                          updateEnv ρ x (k + 1) := by
                        funext y; dsimp only [ρk, updateEnv, NumTerm.eval, NumTerm.evalLen]
                        rcases Decidable.em (y = x) with rfl | hyx <;> simp [*]
                      rw [hupd] at hw'sat_clean
                      rw [hw'sat_clean] at hsNext; cases hsNext
                    · rw [hnextClean]
                      exact ⟨Or.inr hsNext, satIterAt_succ_ok ρ σ x Y Z len φ wStep.1.eval
                        (wBase.1.eval ρ σ) k hok Δ' hxΔ hZΔ WBase WStep hr⟩
              · right
                set prev := evalIterState x Y Z len φ wStep.1.eval ρ σ (wBase.1.eval ρ σ) k
                have hnok : (prev.2 && satSigmaB0 (updateEnv ρ x k)
                    (updateEnv σ Y prev.1) φ) = false := by
                  rcases hfail with hf | hf <;> simp [hf]
                have hnext : evalIterState x Y Z len φ wStep.1.eval ρ σ (wBase.1.eval ρ σ) (k + 1) =
                    (prev.1, false) := by
                  dsimp only [evalIterState]
                  dsimp only [prev] at hnok ⊢
                  simp only [hnok, Bool.false_eq_true, ite_false]
                rw [hnext]
                exact ⟨Or.inl rfl, satIterAt_succ_nok ρ σ x Y Z len φ wStep.1.eval
                  (wBase.1.eval ρ σ) k hnok Δ' WBase WStep htail⟩
        rcases hstep B (Nat.le_refl B) with ⟨_, hφB⟩ | ⟨_, htailB⟩
        · left
          dsimp only [wHead, SOWitCN.eval]
          rw [satSigmaB0_substNum, numTerm_eval_updateStr_unused' Y _ ρ σ boundTerm hYb]
          exact hφB
        · exact Or.inr (satIterAt_eq_satIterStep hT x Y Z boundTerm lenTerm φ wBase.1 wStep.1
            ρ σ Δ' WBase WStep htailB)⟩

/-- **Computable Constructive Witness Extraction (`extractSOWitnessCN`):**
Extracts a computable witness DAG tuple `W : SOWitListCN T Δ` and its soundness proof
(`[propext, Classical.choice, Quot.sound]`) from any `CookNguyenProof T L Γ Δ`. -/
def extractSOWitnessCN {T : CookNguyenTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} (π : CookNguyenProof T L Γ Δ) :
    { W : SOWitListCN T Δ //
      ∀ (ρ : Nat → Nat) (σ : Nat → Word),
        (∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ) →
        (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        satSOWitListCN ρ σ Δ W } :=
  extractSOWitnessAuxCN π.proofSize π (Nat.le_refl _)

/-! ## Section 2: Deterministic `O(log n)`-Space Witnessing Compiler (`VL → L`) -/

/-- Looks up the first value bound to key `y` in an association list. -/
def natListLookup {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (k, v) :: rest, y => if k = y then some v else natListLookup rest y

/-- Numeric variable assignment decoded from register file `regs` via `nReg`. -/
def ρOf (nReg : List (Nat × Nat × Nat)) (regs : Nat → Nat) (y : Nat) : Nat :=
  match natListLookup nReg y with
  | some p => regs p.1
  | none => 0

/-- Register-bounds invariant ensuring every binding `(y, rY, eY) ∈ nReg` resides below `base`
with `regs rY < (|x| + 2) ^ eY`. -/
def NRegRegsOK (nReg : List (Nat × Nat × Nat)) (base : Nat) (x : Word) (regs : Nat → Nat) : Prop :=
  ∀ e ∈ nReg, e.2.1 < base ∧ regs e.2.1 < lsRegBound e.2.2 x.length

private theorem ρOf_congr_aux {base : Nat} {regs₁ regs₂ : Nat → Nat} (y : Nat)
    (heq : ∀ j < base, regs₁ j = regs₂ j) :
    ∀ l : List (Nat × Nat × Nat), (∀ e ∈ l, e.2.1 < base) →
      (match natListLookup l y with | some p => regs₁ p.1 | none => 0) =
      (match natListLookup l y with | some p => regs₂ p.1 | none => 0)
  | [], _ => rfl
  | a :: rest, hl => by
      dsimp only [natListLookup]
      split_ifs with hky
      · exact heq a.2.1 (hl a List.mem_cons_self)
      · exact ρOf_congr_aux y heq rest (fun e he => hl e (List.mem_cons_of_mem _ he))

private theorem ρOf_congr_below {nReg : List (Nat × Nat × Nat)} {base : Nat}
    {regs₁ regs₂ : Nat → Nat} (hReg : ∀ e ∈ nReg, e.2.1 < base)
    (heq : ∀ j < base, regs₁ j = regs₂ j) :
    ρOf nReg regs₁ = ρOf nReg regs₂ := by
  funext y
  exact ρOf_congr_aux y heq nReg hReg

/-- Pushing `(x, rX, eX)` onto `nReg` updates `ρOf nReg regs` at `x` with `regs rX`. -/
theorem ρOf_cons_eq {x rX eX : Nat} {nReg : List (Nat × Nat × Nat)} {regs : Nat → Nat}
    (hBelow : ∀ e ∈ nReg, e.2.1 < rX) :
    ρOf ((x, rX, eX) :: nReg) regs = updateEnv (ρOf nReg regs) x (regs rX) := by
  have _ := hBelow
  funext y
  dsimp only [ρOf, natListLookup, updateEnv]
  rcases Decidable.em (x = y) with rfl | hxy
  · simp
  · simp [hxy, Ne.symm hxy]

private theorem ρOf_eq_updateEnv {x rX eX base : Nat} {nReg : List (Nat × Nat × Nat)}
    {regs₁ regs₂ : Nat → Nat} (hrX : rX = base) (hBelow : ∀ e ∈ nReg, e.2.1 < base)
    (heq : ∀ j < base, regs₁ j = regs₂ j) :
    ρOf ((x, rX, eX) :: nReg) regs₁ = updateEnv (ρOf nReg regs₂) x (regs₁ rX) := by
  rw [ρOf_cons_eq (fun e he => hrX ▸ hBelow e he), ρOf_congr_below hBelow heq]

/-- Register bounds on `nReg` transfer to `ρOf nReg regs` for all bound variables. -/
theorem natListLookup_bound_of_mem {nReg : List (Nat × Nat × Nat)} {x : Word}
    {regs : Nat → Nat} (hOK : ∀ e ∈ nReg, regs e.2.1 < lsRegBound e.2.2 x.length) :
    ∀ y p, natListLookup nReg y = some p → ρOf nReg regs y < lsRegBound p.2 x.length := by
  intro y p hp
  dsimp only [ρOf]
  rw [hp]
  have hmem : ∀ l : List (Nat × Nat × Nat), (∀ e ∈ l, regs e.2.1 < lsRegBound e.2.2 x.length) →
      natListLookup l y = some p → regs p.1 < lsRegBound p.2 x.length := by
    intro l hl hlp
    induction l with
    | nil => simp [natListLookup] at hlp
    | cons a rest ih =>
        dsimp only [natListLookup] at hlp
        split_ifs at hlp with hky
        · cases hlp; exact hl a List.mem_cons_self
        · exact ih (fun e he => hl e (List.mem_cons_of_mem _ he)) hlp
  exact hmem nReg hOK hp

/-- Unbound variables in `nReg` decode to `0` under `ρOf nReg regs`. -/
theorem natListLookup_none_ρOf {nReg : List (Nat × Nat × Nat)} {regs : Nat → Nat}
    {y : Nat} (h : natListLookup nReg y = none) : ρOf nReg regs y = 0 := by
  dsimp only [ρOf]; rw [h]

/-- Addition bound under `lsRegBound`: `v₁ + v₂ < lsRegBound (max e₁ e₂ + 1) n`. -/
theorem lsRegBound_add_lt {e₁ e₂ n : Nat} (v₁ v₂ : Nat)
    (h₁ : v₁ < lsRegBound e₁ n) (h₂ : v₂ < lsRegBound e₂ n) :
    v₁ + v₂ < lsRegBound (max e₁ e₂ + 1) n := by
  have hm₁ : lsRegBound e₁ n ≤ lsRegBound (max e₁ e₂) n := lsRegBound_mono (Nat.le_max_left _ _) n
  have hm₂ : lsRegBound e₂ n ≤ lsRegBound (max e₁ e₂) n := lsRegBound_mono (Nat.le_max_right _ _) n
  dsimp only [lsRegBound] at h₁ h₂ hm₁ hm₂ ⊢
  rw [Nat.pow_succ']
  have hge2 : 2 ≤ n + 2 := by omega
  have hpow : 2 * (n + 2) ^ max e₁ e₂ ≤ (n + 2) * (n + 2) ^ max e₁ e₂ :=
    Nat.mul_le_mul_right _ hge2
  omega

/-- Multiplication bound under `lsRegBound`: `v₁ * v₂ < lsRegBound (e₁ + e₂) n`. -/
theorem lsRegBound_mul_lt {e₁ e₂ n : Nat} (v₁ v₂ : Nat)
    (h₁ : v₁ < lsRegBound e₁ n) (h₂ : v₂ < lsRegBound e₂ n) :
    v₁ * v₂ < lsRegBound (e₁ + e₂) n := by
  dsimp only [lsRegBound] at h₁ h₂ ⊢
  rw [Nat.pow_add]
  have hmul : (v₁ + 1) * (v₂ + 1) ≤ (n + 2) ^ e₁ * (n + 2) ^ e₂ :=
    Nat.mul_le_mul h₁ h₂
  have hstep : v₁ * v₂ < (v₁ + 1) * (v₂ + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  exact Nat.lt_of_lt_of_le hstep hmul

/-- Successor bound under `lsRegBound`: `v + 1 < lsRegBound (e + 1) n`. -/
theorem lsRegBound_succ_lt {e n v : Nat} (h : v < lsRegBound e n) :
    v + 1 < lsRegBound (e + 1) n := by
  dsimp only [lsRegBound] at h ⊢
  rw [Nat.pow_succ']
  have hge2 : 2 ≤ n + 2 := by omega
  have hpos : 1 ≤ (n + 2) ^ e := Nat.pow_pos (by omega)
  have hmul : 2 * (n + 2) ^ e ≤ (n + 2) * (n + 2) ^ e := Nat.mul_le_mul_right _ hge2
  omega

/-- Deterministic `O(log n)`-space numeric term oracle reading bound numeric variables from `nReg`. -/
structure LSNatRegOracle (nReg : List (Nat × Nat × Nat))
    (valFn : Word → (Nat → Nat) → Nat) where
  -- Scratch registers required above `base`.
  scratch : Nat
  -- Minimum polynomial exponent `≥ 1`.
  minExp : Nat
  -- At least exponent `1`.
  minExp_pos : 1 ≤ minExp
  -- Polynomial bound whenever `ρ` satisfies `nReg`'s exponents.
  bound : ∀ (x : Word) (ρ : Nat → Nat),
    (∀ y p, natListLookup nReg y = some p → ρ y < lsRegBound p.2 x.length) →
    (∀ y, natListLookup nReg y = none → ρ y = 0) →
    valFn x ρ < lsRegBound minExp x.length
  -- Deterministic `LSBlock` builder storing `valFn` into `outReg`.
  build : (base outReg : Nat) → List LSInstr
  -- Structural validity whenever `outReg < base` and all `nReg` registers lie `< base`.
  valid : ∀ base outReg : Nat, (∀ e ∈ nReg, e.2.1 < base) → outReg < base →
    LSBlockValid (base + scratch) 0 (build base outReg)
  -- Functional specification preserving all `< base` registers other than `outReg`.
  spec : ∀ (base outReg r B : Nat) (x : Word) (P : List LSInstr) (off : Nat)
    (regs : Nat → Nat),
    (∀ e ∈ nReg, e.2.1 < base) →
    (∀ e ∈ nReg, e.2.1 ≠ outReg) →
    (∀ e ∈ nReg, regs e.2.1 < lsRegBound e.2.2 x.length) →
    outReg < base → base + scratch ≤ r → lsRegBound minExp x.length ≤ B → ValidRegs B r regs →
    LSBlockAt P off (build base outReg) → off + (build base outReg).length < P.length →
    ∃ regs', LSReaches P r B x off regs (off + (build base outReg).length) regs' ∧
      ValidRegs B r regs' ∧ regs' outReg = valFn x (ρOf nReg regs) ∧
      ∀ j < base, j ≠ outReg → regs' j = regs j

/-- Converts a closed `LSNatRegOracle []` into an `LSNatOracle`. -/
def LSNatRegOracle.toNatOracle {valFn : Word → (Nat → Nat) → Nat}
    (O : LSNatRegOracle [] valFn) : LSNatOracle (fun x => valFn x (fun _ => 0)) where
  scratch := O.scratch
  minExp := O.minExp
  bound := fun x => O.bound x (fun _ => 0) (fun _ _ h => by cases h) (fun _ _ => rfl)
  build := O.build
  valid := fun base outReg ho => O.valid base outReg (fun _ h => by cases h) ho
  spec := fun base outReg r B x P off regs ho hr hB hvr hAt hEx => by
    obtain ⟨regs', hr1, hvr', hout, hpres⟩ :=
      O.spec base outReg r B x P off regs (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) ho hr hB hvr hAt hEx
    have hρ : ρOf [] regs = fun _ => 0 := rfl
    rw [hρ] at hout
    exact ⟨regs', hr1, hvr', hout, hpres⟩

private def lsNatRegConst (nReg : List (Nat × Nat × Nat)) (k : Nat) :
    LSNatRegOracle nReg (fun _ _ => k) where
  scratch := 0
  minExp := Nat.log2 k + 1
  minExp_pos := by omega
  bound := fun x _ _ _ => lt_base_pow_succ_log2 k x.length
  build := fun _ outReg => [.setConst outReg k 1]
  valid := fun base outReg _ ho ins hins => by
    rcases List.mem_singleton.mp hins with rfl
    exact ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩
  spec := fun base outReg r B x P off regs _ _ _ ho hr hB hvr hAt hEx => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hkB : k < B := Nat.lt_of_lt_of_le (lt_base_pow_succ_log2 k x.length) hB
    exact ⟨updateReg r B regs outReg k, lsReaches_setConst hAt hEx,
      validRegs_updateReg hB0 hvr _ _,
      by rw [updateReg_same (by omega), Nat.mod_eq_of_lt hkB],
      fun j _ hne => updateReg_ne hne regs⟩

private def lsNatRegVar (nReg : List (Nat × Nat × Nat)) (y : Nat) :
    LSNatRegOracle nReg (fun _ ρ => ρ y) :=
  match h : natListLookup nReg y with
  | none =>
      { scratch := 0
        minExp := 1
        minExp_pos := le_rfl
        bound := fun x ρ _ hn => by
          rw [hn y h]; exact Nat.pow_pos (by omega)
        build := fun _ outReg => [.setConst outReg 0 1]
        valid := fun base outReg _ ho ins hins => by
          rcases List.mem_singleton.mp hins with rfl
          exact ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩
        spec := fun base outReg r B x P off regs _ _ _ ho hr hB hvr hAt hEx => by
          have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
          exact ⟨updateReg r B regs outReg 0, lsReaches_setConst hAt hEx,
            validRegs_updateReg hB0 hvr _ _,
            by rw [updateReg_same (by omega), Nat.zero_mod, natListLookup_none_ρOf h],
            fun j _ hne => updateReg_ne hne regs⟩ }
  | some p =>
      { scratch := 0
        minExp := max 1 p.2
        minExp_pos := le_max_left 1 p.2
        bound := fun x ρ hs _ =>
          Nat.lt_of_lt_of_le (hs y p h) (lsRegBound_mono (le_max_right 1 p.2) x.length)
        build := fun _ outReg => [.copy outReg p.1 1]
        valid := fun base outReg hnReg ho ins hins => by
          rcases List.mem_singleton.mp hins with rfl
          have hp_lt : p.1 < base := by
            have hmem : ∀ l : List (Nat × Nat × Nat), (∀ e ∈ l, e.2.1 < base) →
                natListLookup l y = some p → p.1 < base := by
              intro l hl hlp; induction l with
              | nil => simp [natListLookup] at hlp
              | cons a rest ih =>
                  dsimp only [natListLookup] at hlp
                  split_ifs at hlp with hky
                  · cases hlp; exact hl a List.mem_cons_self
                  · exact ih (fun e he => hl e (List.mem_cons_of_mem _ he)) hlp
            exact hmem nReg hnReg h
          exact ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩
        spec := fun base outReg r B x P off regs _ _ _ ho hr hB hvr hAt hEx => by
          have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
          have hp_lt_r : p.1 < r := by
            have : p.1 < base := by
              have hmem : ∀ l : List (Nat × Nat × Nat), (∀ e ∈ l, e.2.1 < base) →
                  natListLookup l y = some p → p.1 < base := by
                intro l hl hlp; induction l with
                | nil => simp [natListLookup] at hlp
                | cons a rest ih =>
                    dsimp only [natListLookup] at hlp
                    split_ifs at hlp with hky
                    · cases hlp; exact hl a List.mem_cons_self
                    · exact ih (fun e he => hl e (List.mem_cons_of_mem _ he)) hlp
              exact hmem nReg ‹_› h
            omega
          exact ⟨updateReg r B regs outReg (regs p.1), lsReaches_copy hAt hEx,
            validRegs_updateReg hB0 hvr _ _,
            by rw [updateReg_same (by omega), Nat.mod_eq_of_lt ((hvr p.1).1 hp_lt_r)]
               dsimp only [ρOf]; rw [h],
            fun j _ hne => updateReg_ne hne regs⟩ }

/-- Lifts a closed `LSNatOracle` to an `LSNatRegOracle` over arbitrary `nReg`. -/
def lsNatRegOfClosed (nReg : List (Nat × Nat × Nat)) {f : Word → Nat}
    (O : LSNatOracle f) : LSNatRegOracle nReg (fun x _ => f x) where
  scratch := O.scratch
  minExp := max 1 O.minExp
  minExp_pos := le_max_left 1 O.minExp
  bound := fun x _ _ _ =>
    Nat.lt_of_lt_of_le (O.bound x) (lsRegBound_mono (le_max_right 1 O.minExp) x.length)
  build := O.build
  valid := fun base outReg _ ho => O.valid base outReg ho
  spec := fun base outReg r B x P off regs _ _ _ ho hr hB hvr hAt hEx =>
    O.spec base outReg r B x P off regs ho hr
      (Nat.le_trans (lsRegBound_mono (le_max_right 1 O.minExp) x.length) hB) hvr hAt hEx

private def lsLenInputNatOracle : LSNatOracle (fun x => x.length) where
  scratch := 0
  minExp := 1
  bound := fun x => by dsimp only [lsRegBound]; rw [Nat.pow_one]; omega
  build := fun _ outReg => [.setLen outReg 1]
  valid := fun base outReg ho ins hins => by
    rcases List.mem_singleton.mp hins with rfl
    exact ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩
  spec := fun base outReg r B x P off regs ho hr hB hvr hAt hEx => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hxB : x.length < B :=
      Nat.lt_of_lt_of_le (by dsimp only [lsRegBound]; rw [Nat.pow_one]; omega) hB
    exact ⟨updateReg r B regs outReg x.length, lsReaches_setLen hAt hEx,
      validRegs_updateReg hB0 hvr _ _,
      by rw [updateReg_same (by omega), Nat.mod_eq_of_lt hxB],
      fun j _ hne => updateReg_ne hne regs⟩

private def lsConstNatOracle (k : Nat) : LSNatOracle (fun _ => k) where
  scratch := 0
  minExp := Nat.log2 k + 1
  bound := fun x => lt_base_pow_succ_log2 k x.length
  build := fun _ outReg => [.setConst outReg k 1]
  valid := fun base outReg ho ins hins => by
    rcases List.mem_singleton.mp hins with rfl
    exact ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩
  spec := fun base outReg r B x P off regs ho hr hB hvr hAt hEx => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hkB : k < B := Nat.lt_of_lt_of_le (lt_base_pow_succ_log2 k x.length) hB
    exact ⟨updateReg r B regs outReg k, lsReaches_setConst hAt hEx,
      validRegs_updateReg hB0 hvr _ _,
      by rw [updateReg_same (by omega), Nat.mod_eq_of_lt hkB],
      fun j _ hne => updateReg_ne hne regs⟩

private def lsNatRegBinOp {nReg : List (Nat × Nat × Nat)} {f₁ f₂ : Word → (Nat → Nat) → Nat}
    (isMul : Bool) (O₁ : LSNatRegOracle nReg f₁) (O₂ : LSNatRegOracle nReg f₂) :
    LSNatRegOracle nReg (fun x ρ => if isMul then f₁ x ρ * f₂ x ρ else f₁ x ρ + f₂ x ρ) where
  scratch := 2 + max O₁.scratch O₂.scratch
  minExp := if isMul then O₁.minExp + O₂.minExp else max O₁.minExp O₂.minExp + 1
  minExp_pos := by
    have h1 := O₁.minExp_pos; have h2 := O₂.minExp_pos
    cases isMul <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> omega
  bound := fun x ρ hs hn => by
    have hb1 := O₁.bound x ρ hs hn
    have hb2 := O₂.bound x ρ hs hn
    cases isMul
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact lsRegBound_add_lt _ _ hb1 hb2
    · simp only [↓reduceIte]
      exact lsRegBound_mul_lt _ _ hb1 hb2
  build := fun base outReg =>
    lsSeq (O₁.build (base + 2) base)
      (lsSeq (O₂.build (base + 2) (base + 1))
        [if isMul then .mul outReg base (base + 1) 1 else .add outReg base (base + 1) 1])
  valid := fun base outReg hnReg ho => by
    let R := base + (2 + max O₁.scratch O₂.scratch)
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hV1 : LSBlockValid R 0 (O₁.build (base + 2) base) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (O₁.valid (base + 2) base hnSub (by omega))
    have hV2 : LSBlockValid R 0 (O₂.build (base + 2) (base + 1)) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (O₂.valid (base + 2) (base + 1) hnSub (by omega))
    have hVop : LSBlockValid R 0
        [if isMul then .mul outReg base (base + 1) 1 else .add outReg base (base + 1) 1] := by
      intro ins hins; rcases List.mem_singleton.mp hins with rfl
      cases isMul <;> exact ⟨by simp [LSInstr.valid, R]; omega, rfl, rfl⟩
    exact lsBlockValid_seq hV1 (lsBlockValid_seq hV2 hVop)
  spec := fun base outReg r B x P off regs hnReg _ hRegBd ho hr hB hvr hAt hEx => by
    let opIns : LSInstr := if isMul then .mul outReg base (base + 1) 1 else .add outReg base (base + 1) 1
    have hB1 : lsRegBound O₁.minExp x.length ≤ B := by
      refine Nat.le_trans (lsRegBound_mono ?_ x.length) hB
      have := O₁.minExp_pos; have := O₂.minExp_pos
      cases isMul <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> omega
    have hB2 : lsRegBound O₂.minExp x.length ≤ B := by
      refine Nat.le_trans (lsRegBound_mono ?_ x.length) hB
      have := O₁.minExp_pos; have := O₂.minExp_pos
      cases isMul <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> omega
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hne1 : ∀ e ∈ nReg, e.2.1 ≠ base := fun e he => Nat.ne_of_lt (hnReg e he)
    have hne2 : ∀ e ∈ nReg, e.2.1 ≠ base + 1 := fun e he => Nat.ne_of_lt (Nat.lt_trans (hnReg e he) (by omega))
    obtain ⟨rg1, hs1, hvr1, hr1_val, hpres1⟩ := O₁.spec (base + 2) base r B x P off regs
      hnSub hne1 hRegBd (by omega) (by omega) hB1 hvr (lsBlockAt_seq_left hAt) (by
        simp only [lsSeq_length, List.length_singleton] at hEx; omega)
    have hRegBd1 : ∀ e ∈ nReg, rg1 e.2.1 < lsRegBound e.2.2 x.length := fun e he => by
      rw [hpres1 e.2.1 (hnSub e he) (hne1 e he)]; exact hRegBd e he
    have hρ1 : ρOf nReg rg1 = ρOf nReg regs :=
      ρOf_congr_below hnReg fun j hj => hpres1 j (by omega) (by omega)
    obtain ⟨rg2, hs2, hvr2, hr2_val, hpres2⟩ := O₂.spec (base + 2) (base + 1) r B x P
      (off + (O₁.build (base + 2) base).length) rg1
      hnSub hne2 hRegBd1 (by omega) (by omega) hB2 hvr1 (lsBlockAt_seq_left (lsBlockAt_seq_right hAt)) (by
        simp only [lsSeq_length, List.length_singleton] at hEx; omega)
    have hρ2 : ρOf nReg rg2 = ρOf nReg regs := by
      rw [← hρ1]
      exact ρOf_congr_below hnReg fun j hj => hpres2 j (by omega) (by omega)
    have hr1_2 : rg2 base = f₁ x (ρOf nReg regs) := by
      rw [hpres2 base (by omega) (by omega), hr1_val]
    have hAtOp : LSBlockAt P (off + (O₁.build (base + 2) base).length +
        (O₂.build (base + 2) (base + 1)).length) [opIns] := by
      simpa only [lsSeq_length, Nat.add_assoc] using lsBlockAt_seq_right (lsBlockAt_seq_right hAt)
    have hExOp : off + (O₁.build (base + 2) base).length +
        (O₂.build (base + 2) (base + 1)).length + 1 < P.length := by
      simp only [lsSeq_length, List.length_singleton] at hEx; omega
    have hb1_val : f₁ x (ρOf nReg regs) < lsRegBound O₁.minExp x.length :=
      O₁.bound x (ρOf nReg regs) (natListLookup_bound_of_mem hRegBd) (fun _ h => natListLookup_none_ρOf h)
    have hb2_val : f₂ x (ρOf nReg regs) < lsRegBound O₂.minExp x.length :=
      O₂.bound x (ρOf nReg regs) (natListLookup_bound_of_mem hRegBd) (fun _ h => natListLookup_none_ρOf h)
    have hStepOp : LSReaches P r B x
        (off + (O₁.build (base + 2) base).length + (O₂.build (base + 2) (base + 1)).length) rg2
        (off + (O₁.build (base + 2) base).length + (O₂.build (base + 2) (base + 1)).length + 1)
        (updateReg r B rg2 outReg (if isMul then rg2 base * rg2 (base + 1) else rg2 base + rg2 (base + 1))) := by
      cases hm : isMul
      · exact lsReaches_add (by simpa [opIns, hm] using hAtOp) hExOp
      · exact lsReaches_mul (by simpa [opIns, hm] using hAtOp) hExOp
    let rg3 := updateReg r B rg2 outReg
      (if isMul then rg2 base * rg2 (base + 1) else rg2 base + rg2 (base + 1))
    have hsAll : LSReaches P r B x off regs
        (off + (lsSeq (O₁.build (base + 2) base)
          (lsSeq (O₂.build (base + 2) (base + 1)) [opIns])).length) rg3 := by
      have h12 : LSReaches P r B x off regs
          (off + (O₁.build (base + 2) base).length + (O₂.build (base + 2) (base + 1)).length) rg2 :=
        lsReaches_trans hs1 hs2
      have hlen : off + (lsSeq (O₁.build (base + 2) base)
          (lsSeq (O₂.build (base + 2) (base + 1)) [opIns])).length =
          off + (O₁.build (base + 2) base).length + (O₂.build (base + 2) (base + 1)).length + 1 := by
        simp only [lsSeq_length, List.length_singleton]; omega
      rw [hlen]
      exact lsReaches_trans h12 hStepOp
    refine ⟨rg3, hsAll, validRegs_updateReg hB0 hvr2 _ _, ?_, fun j hj hne => ?_⟩
    · dsimp only [rg3]
      rw [updateReg_same (by omega)]
      have hValEq : (if isMul then rg2 base * rg2 (base + 1) else rg2 base + rg2 (base + 1)) =
          (if isMul then f₁ x (ρOf nReg regs) * f₂ x (ρOf nReg regs)
           else f₁ x (ρOf nReg regs) + f₂ x (ρOf nReg regs)) := by
        rw [hr2_val, hρ1, hr1_2]
      rw [hValEq]
      cases isMul
      · simp only [Bool.false_eq_true, ite_false]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lsRegBound_add_lt _ _ hb1_val hb2_val) hB)
      · simp only [ite_true]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (lsRegBound_mul_lt _ _ hb1_val hb2_val) hB)
    · dsimp only [rg3]
      rw [updateReg_ne hne, hpres2 j (by omega) (by omega), hpres1 j (by omega) (by omega)]

/-- Rewrites the denotation function of an `LSNatRegOracle`, preserving `scratch` and `minExp`. -/
def LSNatRegOracle.eq_fun {nReg : List (Nat × Nat × Nat)}
    {f g : Word → (Nat → Nat) → Nat} (heq : f = g) (O : LSNatRegOracle nReg f) :
    LSNatRegOracle nReg g where
  scratch := O.scratch
  minExp := O.minExp
  minExp_pos := O.minExp_pos
  bound := fun x ρ h1 h2 => heq ▸ O.bound x ρ h1 h2
  build := O.build
  valid := O.valid
  spec := fun base outReg r B x P off regs h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    heq ▸ O.spec base outReg r B x P off regs h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- Rewrites the denotation function of an `LSNatOracle`, preserving `scratch` and `minExp`. -/
def LSNatOracle.eq_fun {f g : Word → Nat} (heq : f = g) (O : LSNatOracle f) :
    LSNatOracle g where
  scratch := O.scratch
  minExp := O.minExp
  bound := fun x => heq ▸ O.bound x
  build := O.build
  valid := O.valid
  spec := fun base outReg r B x P off regs ho hr hB hvr hAt hEx =>
    heq ▸ O.spec base outReg r B x P off regs ho hr hB hvr hAt hEx

/-- Rewrites the predicate of an `LSBitOracle`, preserving `scratch` and `minExp`. -/
def LSBitOracle.eq_fun {p q : Word → (Nat → Nat) → Nat → Bool} (heq : p = q)
    (O : LSBitOracle p) : LSBitOracle q where
  scratch := O.scratch
  minExp := O.minExp
  build := O.build
  valid := O.valid
  spec := fun base idx outReg r B x P off regs hi ho hr hB hvr hAt hEx =>
    heq ▸ O.spec base idx outReg r B x P off regs hi ho hr hB hvr hAt hEx

/-- Decodes the string-length environment `L : Nat → Nat` at input `x` from `sLen`. -/
def lenEnvOf (sLen : List (Nat × Sigma LSNatOracle)) (x : Word) (U : Nat) : Nat :=
  match natListLookup sLen U with
  | some p => p.1 x
  | none => if U = 0 then x.length else 0

private def lookupSLenOracle (sLen : List (Nat × Sigma LSNatOracle)) (U : Nat) :
    LSNatOracle (fun x => lenEnvOf sLen x U) :=
  match h : natListLookup sLen U with
  | some p =>
      { scratch := p.2.scratch
        minExp := p.2.minExp
        bound := fun x => by dsimp only [lenEnvOf]; rw [h]; exact p.2.bound x
        build := p.2.build
        valid := p.2.valid
        spec := fun base outReg r B x P off regs ho hr hB hvr hAt hEx => by
          obtain ⟨regs', hs, hvr', hout, hpres⟩ :=
            p.2.spec base outReg r B x P off regs ho hr hB hvr hAt hEx
          exact ⟨regs', hs, hvr', by dsimp only [lenEnvOf]; rw [h]; exact hout, hpres⟩ }
  | none =>
      if hU : U = 0 then
        { scratch := lsLenInputNatOracle.scratch
          minExp := lsLenInputNatOracle.minExp
          bound := fun x => by
            dsimp only [lenEnvOf]; rw [h]; simp only [hU, ite_true]; exact lsLenInputNatOracle.bound x
          build := lsLenInputNatOracle.build
          valid := lsLenInputNatOracle.valid
          spec := fun base outReg r B x P off regs ho hr hB hvr hAt hEx => by
            obtain ⟨regs', hs, hvr', hout, hpres⟩ :=
              lsLenInputNatOracle.spec base outReg r B x P off regs ho hr hB hvr hAt hEx
            exact ⟨regs', hs, hvr', by
              dsimp only [lenEnvOf]; rw [h]; simp only [hU, ite_true]; exact hout, hpres⟩ }
      else
        { scratch := (lsConstNatOracle 0).scratch
          minExp := (lsConstNatOracle 0).minExp
          bound := fun x => by
            dsimp only [lenEnvOf]; rw [h]; simp only [hU, ite_false]; exact (lsConstNatOracle 0).bound x
          build := (lsConstNatOracle 0).build
          valid := (lsConstNatOracle 0).valid
          spec := fun base outReg r B x P off regs ho hr hB hvr hAt hEx => by
            obtain ⟨regs', hs, hvr', hout, hpres⟩ :=
              (lsConstNatOracle 0).spec base outReg r B x P off regs ho hr hB hvr hAt hEx
            exact ⟨regs', hs, hvr', by
              dsimp only [lenEnvOf]; rw [h]; simp only [hU, ite_false]; exact hout, hpres⟩ }

/-- Compiles any `NumTerm` over string-length environment `sLen` and numeric register map `nReg`
into a deterministic `O(log n)`-space `LSNatRegOracle`. -/
def compileNumTermLS (sLen : List (Nat × Sigma LSNatOracle))
    (nReg : List (Nat × Nat × Nat)) :
    (t : NumTerm) → LSNatRegOracle nReg (fun x ρ => t.evalLen ρ (lenEnvOf sLen x))
  | .var y => lsNatRegVar nReg y
  | .zero => lsNatRegConst nReg 0
  | .one => lsNatRegConst nReg 1
  | .len U => lsNatRegOfClosed nReg (lookupSLenOracle sLen U)
  | .add t₁ t₂ =>
      LSNatRegOracle.eq_fun (by funext x ρ; rfl)
        (lsNatRegBinOp false (compileNumTermLS sLen nReg t₁) (compileNumTermLS sLen nReg t₂))
  | .mul t₁ t₂ =>
      LSNatRegOracle.eq_fun (by funext x ρ; rfl)
        (lsNatRegBinOp true (compileNumTermLS sLen nReg t₁) (compileNumTermLS sLen nReg t₂))

/-- Closed `NumTerm` compilation into `LSNatOracle` when `nReg = []`. -/
def compileNumTermLSClosed (sLen : List (Nat × Sigma LSNatOracle)) (t : NumTerm) :
    LSNatOracle (fun x => t.evalLen (fun _ => 0) (lenEnvOf sLen x)) :=
  (compileNumTermLS sLen [] t).toNatOracle

/-- Deterministic `O(log n)`-space Boolean formula oracle reading bound numeric variables `nReg`. -/
structure LSBoolRegOracle (nReg : List (Nat × Nat × Nat))
    (pred : Word → (Nat → Nat) → Bool) where
  -- Scratch registers required above `base`.
  scratch : Nat
  -- Minimum polynomial space exponent `≥ 1`.
  minExp : Nat
  -- At least exponent `1`.
  minExp_pos : 1 ≤ minExp
  -- Deterministic `LSBlock` builder writing `1`/`0` to `outReg`.
  build : (base outReg : Nat) → List LSInstr
  -- Structural validity whenever `outReg < base` and all `nReg` registers lie `< base`.
  valid : ∀ base outReg : Nat, (∀ e ∈ nReg, e.2.1 < base) → outReg < base →
    LSBlockValid (base + scratch) 0 (build base outReg)
  -- Functional specification preserving all `< base` registers other than `outReg`.
  spec : ∀ (base outReg r B : Nat) (x : Word) (P : List LSInstr) (off : Nat)
    (regs : Nat → Nat),
    (∀ e ∈ nReg, e.2.1 < base) →
    (∀ e ∈ nReg, e.2.1 ≠ outReg) →
    (∀ e ∈ nReg, regs e.2.1 < lsRegBound e.2.2 x.length) →
    outReg < base → base + scratch ≤ r → lsRegBound minExp x.length ≤ B → ValidRegs B r regs →
    LSBlockAt P off (build base outReg) → off + (build base outReg).length < P.length →
    ∃ regs', LSReaches P r B x off regs (off + (build base outReg).length) regs' ∧
      ValidRegs B r regs' ∧ regs' outReg = (if pred x (ρOf nReg regs) then 1 else 0) ∧
      ∀ j < base, j ≠ outReg → regs' j = regs j

/-- Bundled deterministic `O(log n)`-space string oracle (`lenO` + `bitO`) for `SOWitCN .vl`. -/
structure LSWordOracle (fn : Word → Word) where
  -- Deterministic log-space length calculator for `|(fn x)|`.
  lenO : LSNatOracle (fun x => (fn x).length)
  -- Deterministic log-space bit-query oracle for `(fn x)[idx]`.
  bitO : LSBitOracle (fun x _ idx => OracleCircuit.lookup (fn x) idx)

/-- Rewrites the word function of an `LSWordOracle`. -/
def LSWordOracle.eq_fun {f g : Word → Word} (heq : f = g) (O : LSWordOracle f) :
    LSWordOracle g where
  lenO := LSNatOracle.eq_fun (congrArg (fun fn x => (fn x).length) heq) O.lenO
  bitO := LSBitOracle.eq_fun (by funext x _ idx; rw [heq]) O.bitO

/-- Rewrites the predicate of an `LSBoolRegOracle`, preserving `scratch` and `minExp`. -/
def LSBoolRegOracle.eq_fun {nReg : List (Nat × Nat × Nat)}
    {p q : Word → (Nat → Nat) → Bool} (heq : p = q) (O : LSBoolRegOracle nReg p) :
    LSBoolRegOracle nReg q where
  scratch := O.scratch
  minExp := O.minExp
  minExp_pos := O.minExp_pos
  build := O.build
  valid := O.valid
  spec := fun base outReg r B x P off regs h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    heq ▸ O.spec base outReg r B x P off regs h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- Projects a register binding list `(var, reg, exp)` onto `(var, exp)` pairs. -/
def nRegExps (nReg : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  nReg.map fun p => (p.1, p.2.2)

private theorem natListLookup_map_exps (nReg : List (Nat × Nat × Nat)) (y : Nat) :
    natListLookup (nRegExps nReg) y = (natListLookup nReg y).map Prod.snd := by
  induction nReg with
  | nil => rfl
  | cons a rest ih =>
      dsimp only [nRegExps]
      rw [List.map_cons]
      dsimp only [natListLookup]
      split_ifs with hky
      · rfl
      · exact ih

private theorem lsNatRegVar_scratch (nReg : List (Nat × Nat × Nat)) (y : Nat) :
    (lsNatRegVar nReg y).scratch = 0 := by
  dsimp only [lsNatRegVar]
  split <;> rfl

private theorem lsNatRegVar_shape {nReg₁ nReg₂ : List (Nat × Nat × Nat)}
    (hEq : nRegExps nReg₁ = nRegExps nReg₂) (y : Nat) :
    (lsNatRegVar nReg₁ y).scratch = (lsNatRegVar nReg₂ y).scratch ∧
    (lsNatRegVar nReg₁ y).minExp = (lsNatRegVar nReg₂ y).minExp := by
  have hm : (natListLookup nReg₁ y).map Prod.snd = (natListLookup nReg₂ y).map Prod.snd := by
    rw [← natListLookup_map_exps nReg₁ y, ← natListLookup_map_exps nReg₂ y, hEq]
  refine ⟨by rw [lsNatRegVar_scratch, lsNatRegVar_scratch], ?_⟩
  dsimp only [lsNatRegVar]
  split <;> split
  · rfl
  · rename_i h1 _ h2; rw [h1, h2] at hm; simp at hm
  · rename_i _ h1 h2; rw [h1, h2] at hm; simp at hm
  · rename_i p1 h1 p2 h2; rw [h1, h2] at hm; have hp := Option.some.inj hm; simp [hp]

/-- Invariance of `compileNumTermLS`'s `scratch` and `minExp` under register renaming (`nRegExps`). -/
theorem compileNumTermLS_shape (sLen : List (Nat × Sigma LSNatOracle))
    {nReg₁ nReg₂ : List (Nat × Nat × Nat)} (hEq : nRegExps nReg₁ = nRegExps nReg₂)
    (t : NumTerm) :
    (compileNumTermLS sLen nReg₁ t).scratch = (compileNumTermLS sLen nReg₂ t).scratch ∧
    (compileNumTermLS sLen nReg₁ t).minExp = (compileNumTermLS sLen nReg₂ t).minExp := by
  induction t with
  | var y => exact lsNatRegVar_shape hEq y
  | zero => exact ⟨rfl, rfl⟩
  | one => exact ⟨rfl, rfl⟩
  | len _ => exact ⟨rfl, rfl⟩
  | add t₁ t₂ ih1 ih2 =>
      dsimp only [compileNumTermLS, LSNatRegOracle.eq_fun, lsNatRegBinOp]
      rw [ih1.1, ih1.2, ih2.1, ih2.2]; exact ⟨rfl, rfl⟩
  | mul t₁ t₂ ih1 ih2 =>
      dsimp only [compileNumTermLS, LSNatRegOracle.eq_fun, lsNatRegBinOp]
      rw [ih1.1, ih1.2, ih2.1, ih2.2]; exact ⟨rfl, rfl⟩

/-- Decodes the two-sorted string environment `σ` at input `x` from `sEnv`. -/
def lsStrEnvOf (sEnv : List (Nat × Sigma LSWordOracle)) (x : Word) (U : Nat) : Word :=
  match natListLookup sEnv U with
  | some p => p.1 x
  | none => singleStr x U

/-- Extracts the length-oracle list from an `LSWordOracle` environment. -/
def lsLenEnvOf (sEnv : List (Nat × Sigma LSWordOracle)) : List (Nat × Sigma LSNatOracle) :=
  sEnv.map fun p => (p.1, ⟨fun x => (p.2.1 x).length, p.2.2.lenO⟩)

private theorem lenEnvOf_lsLenEnvOf (sEnv : List (Nat × Sigma LSWordOracle)) (x : Word) (U : Nat) :
    lenEnvOf (lsLenEnvOf sEnv) x U = (lsStrEnvOf sEnv x U).length := by
  induction sEnv with
  | nil =>
      simp only [lsLenEnvOf, List.map_nil, lenEnvOf, lsStrEnvOf, natListLookup, singleStr]
      split_ifs <;> simp
  | cons a rest ih =>
      by_cases ha : a.1 = U
      · simp only [lsLenEnvOf, List.map_cons, lenEnvOf, lsStrEnvOf, natListLookup, ha, ite_true]
      · simp only [lsLenEnvOf, List.map_cons, lenEnvOf, lsStrEnvOf, natListLookup, ha, ite_false]
        exact ih

private def lookupLSWordOracle (sEnv : List (Nat × Sigma LSWordOracle)) (U : Nat) :
    LSWordOracle (fun x => lsStrEnvOf sEnv x U) :=
  match h : natListLookup sEnv U with
  | some p =>
      { lenO :=
          { scratch := p.2.lenO.scratch
            minExp := p.2.lenO.minExp
            bound := fun x => by dsimp only [lsStrEnvOf]; rw [h]; exact p.2.lenO.bound x
            build := p.2.lenO.build
            valid := p.2.lenO.valid
            spec := fun base outReg r B x P off regs ho hr hB hvr hAt hEx => by
              obtain ⟨rg', hs, hvr', hout, hpres⟩ :=
                p.2.lenO.spec base outReg r B x P off regs ho hr hB hvr hAt hEx
              exact ⟨rg', hs, hvr', by dsimp only [lsStrEnvOf]; rw [h]; exact hout, hpres⟩ }
        bitO :=
          { scratch := p.2.bitO.scratch
            minExp := p.2.bitO.minExp
            build := p.2.bitO.build
            valid := p.2.bitO.valid
            spec := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx => by
              obtain ⟨rg', hs, hvr', hout, hpres⟩ :=
                p.2.bitO.spec base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx
              have hl : lsStrEnvOf sEnv x U = p.1 x := by dsimp only [lsStrEnvOf]; rw [h]
              exact ⟨rg', hs, hvr', by rw [hl]; exact hout, hpres⟩ } }
  | none =>
      if hU : U = 0 then
        { lenO :=
            { scratch := lsLenInputNatOracle.scratch
              minExp := lsLenInputNatOracle.minExp
              bound := fun x => by
                dsimp only [lsStrEnvOf, singleStr]; rw [h]; simp only [hU, ite_true]
                exact lsLenInputNatOracle.bound x
              build := lsLenInputNatOracle.build
              valid := lsLenInputNatOracle.valid
              spec := fun base outReg r B x P off regs ho hr hB hvr hAt hEx => by
                obtain ⟨rg', hs, hvr', hout, hpres⟩ :=
                  lsLenInputNatOracle.spec base outReg r B x P off regs ho hr hB hvr hAt hEx
                exact ⟨rg', hs, hvr', by
                  dsimp only [lsStrEnvOf, singleStr]; rw [h]; simp only [hU, ite_true]; exact hout, hpres⟩ }
          bitO :=
            { scratch := lsInputOracle.scratch
              minExp := lsInputOracle.minExp
              build := lsInputOracle.build
              valid := lsInputOracle.valid
              spec := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx => by
                obtain ⟨rg', hs, hvr', hout, hpres⟩ :=
                  lsInputOracle.spec base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx
                have hl : lsStrEnvOf sEnv x U = x := by
                  dsimp only [lsStrEnvOf, singleStr]; rw [h]; simp only [hU, ite_true]
                exact ⟨rg', hs, hvr', by rw [hl]; exact hout, hpres⟩ } }
      else
        { lenO :=
            { scratch := (lsConstNatOracle 0).scratch
              minExp := (lsConstNatOracle 0).minExp
              bound := fun x => by
                dsimp only [lsStrEnvOf, singleStr]; rw [h]; simp only [hU, ite_false]
                exact (lsConstNatOracle 0).bound x
              build := (lsConstNatOracle 0).build
              valid := (lsConstNatOracle 0).valid
              spec := fun base outReg r B x P off regs ho hr hB hvr hAt hEx => by
                obtain ⟨rg', hs, hvr', hout, hpres⟩ :=
                  (lsConstNatOracle 0).spec base outReg r B x P off regs ho hr hB hvr hAt hEx
                exact ⟨rg', hs, hvr', by
                  dsimp only [lsStrEnvOf, singleStr]; rw [h]; simp only [hU, ite_false]; exact hout, hpres⟩ }
          bitO :=
            { scratch := lsFalseOracle.scratch
              minExp := lsFalseOracle.minExp
              build := lsFalseOracle.build
              valid := lsFalseOracle.valid
              spec := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx => by
                obtain ⟨rg', hs, hvr', hout, hpres⟩ :=
                  lsFalseOracle.spec base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx
                have hl : OracleCircuit.lookup (lsStrEnvOf sEnv x U) (regs idxReg) = false := by
                  dsimp only [lsStrEnvOf, singleStr, OracleCircuit.lookup]
                  rw [h]; simp only [hU, ite_false]; rfl
                exact ⟨rg', hs, hvr', by rw [hl]; exact hout, hpres⟩ } }

private inductive NumCmpKind : Type where
  | eq | le | lt
  deriving DecidableEq

private def evalNumCmp : NumCmpKind → Nat → Nat → Bool
  | .eq, a, b => decide (a = b)
  | .le, a, b => decide (a ≤ b)
  | .lt, a, b => decide (a < b)

private def lsBoolRegCmp {nReg : List (Nat × Nat × Nat)} {f₁ f₂ : Word → (Nat → Nat) → Nat}
    (kind : NumCmpKind) (O₁ : LSNatRegOracle nReg f₁) (O₂ : LSNatRegOracle nReg f₂) :
    LSBoolRegOracle nReg (fun x ρ => evalNumCmp kind (f₁ x ρ) (f₂ x ρ)) where
  scratch := 2 + max O₁.scratch O₂.scratch
  minExp := max O₁.minExp O₂.minExp
  minExp_pos := le_trans O₁.minExp_pos (le_max_left _ _)
  build := fun base outReg =>
    let br := match kind with
      | .eq => lsIfEq base (base + 1) [.setConst outReg 1 1] [.setConst outReg 0 1]
      | .le => lsIfLt (base + 1) base [.setConst outReg 0 1] [.setConst outReg 1 1]
      | .lt => lsIfLt base (base + 1) [.setConst outReg 1 1] [.setConst outReg 0 1]
    lsSeq (O₁.build (base + 2) base) (lsSeq (O₂.build (base + 2) (base + 1)) br)
  valid := fun base outReg hnReg ho => by
    let R := base + (2 + max O₁.scratch O₂.scratch)
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hV1 : LSBlockValid R 0 (O₁.build (base + 2) base) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (O₁.valid (base + 2) base hnSub (by omega))
    have hV2 : LSBlockValid R 0 (O₂.build (base + 2) (base + 1)) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (O₂.valid (base + 2) (base + 1) hnSub (by omega))
    have hS : ∀ b : Nat, LSBlockValid R 0 [.setConst outReg b 1] := fun b ins hins => by
      rcases List.mem_singleton.mp hins with rfl
      exact ⟨by simp [LSInstr.valid, R]; omega, rfl, rfl⟩
    have hVbr : LSBlockValid R 0
        (match kind with
          | .eq => lsIfEq base (base + 1) [.setConst outReg 1 1] [.setConst outReg 0 1]
          | .le => lsIfLt (base + 1) base [.setConst outReg 0 1] [.setConst outReg 1 1]
          | .lt => lsIfLt base (base + 1) [.setConst outReg 1 1] [.setConst outReg 0 1]) := by
      cases kind
      · exact lsBlockValid_ifEq hR1 (by omega) (by omega) (hS 1) (hS 0)
      · exact lsBlockValid_ifLt hR1 (by omega) (by omega) (hS 0) (hS 1)
      · exact lsBlockValid_ifLt hR1 (by omega) (by omega) (hS 1) (hS 0)
    exact lsBlockValid_seq hV1 (lsBlockValid_seq hV2 hVbr)
  spec := fun base outReg r B x P off regs hnReg _ hRegBd ho hr hB hvr hAt hEx => by
    let br := match kind with
      | .eq => lsIfEq base (base + 1) [.setConst outReg 1 1] [.setConst outReg 0 1]
      | .le => lsIfLt (base + 1) base [.setConst outReg 0 1] [.setConst outReg 1 1]
      | .lt => lsIfLt base (base + 1) [.setConst outReg 1 1] [.setConst outReg 0 1]
    have hB1 : lsRegBound O₁.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB
    have hB2 : lsRegBound O₂.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_right _ _) x.length) hB
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2ge : 2 ≤ B :=
      Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two O₁.minExp_pos x.length) hB1)
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hne1 : ∀ e ∈ nReg, e.2.1 ≠ base := fun e he => Nat.ne_of_lt (hnReg e he)
    have hne2 : ∀ e ∈ nReg, e.2.1 ≠ base + 1 := fun e he => Nat.ne_of_lt (Nat.lt_trans (hnReg e he) (by omega))
    obtain ⟨rg1, hs1, hvr1, hr1_val, hpres1⟩ := O₁.spec (base + 2) base r B x P off regs
      hnSub hne1 hRegBd (by omega) (by omega) hB1 hvr (lsBlockAt_seq_left hAt) (by
        have hbl : br.length = 4 := by cases kind <;> rfl
        simp only [lsSeq_length] at hEx; dsimp only [br] at hbl; omega)
    have hRegBd1 : ∀ e ∈ nReg, rg1 e.2.1 < lsRegBound e.2.2 x.length := fun e he => by
      rw [hpres1 e.2.1 (hnSub e he) (hne1 e he)]; exact hRegBd e he
    have hρ1 : ρOf nReg rg1 = ρOf nReg regs :=
      ρOf_congr_below hnReg fun j hj => hpres1 j (by omega) (by omega)
    obtain ⟨rg2, hs2, hvr2, hr2_val, hpres2⟩ := O₂.spec (base + 2) (base + 1) r B x P
      (off + (O₁.build (base + 2) base).length) rg1
      hnSub hne2 hRegBd1 (by omega) (by omega) hB2 hvr1 (lsBlockAt_seq_left (lsBlockAt_seq_right hAt)) (by
        have hbl : br.length = 4 := by cases kind <;> rfl
        simp only [lsSeq_length] at hEx; dsimp only [br] at hbl; omega)
    have hv1 : rg2 base = f₁ x (ρOf nReg regs) := by
      rw [hpres2 base (by omega) (by omega), hr1_val]
    have hv2 : rg2 (base + 1) = f₂ x (ρOf nReg regs) := by rw [hr2_val, hρ1]
    have hAtBr : LSBlockAt P
        (off + (O₁.build (base + 2) base).length + (O₂.build (base + 2) (base + 1)).length) br := by
      simpa only [lsSeq_length, Nat.add_assoc] using lsBlockAt_seq_right (lsBlockAt_seq_right hAt)
    have hExBr : off + (O₁.build (base + 2) base).length +
        (O₂.build (base + 2) (base + 1)).length + br.length < P.length := by
      have hbl : br.length = 4 := by cases kind <;> rfl
      simp only [lsSeq_length] at hEx; dsimp only [br] at hbl ⊢; omega
    let ans := evalNumCmp kind (f₁ x (ρOf nReg regs)) (f₂ x (ρOf nReg regs))
    let rg3 := updateReg r B rg2 outReg (if ans then 1 else 0)
    have hBr : LSReaches P r B x
        (off + (O₁.build (base + 2) base).length + (O₂.build (base + 2) (base + 1)).length)
        rg2 (off + (O₁.build (base + 2) base).length + (O₂.build (base + 2) (base + 1)).length + br.length) rg3 := by
      cases kind
      · refine lsReaches_ifEq hAtBr hExBr (fun heq => ?_) (fun hne => ?_)
        · have hans : ans = true := decide_eq_true (by rw [← hv1, ← hv2, heq])
          simpa [rg3, br, hans] using
            lsReaches_setConst (lsBlockAt_if_then hAtBr) (by
              dsimp only [br] at hExBr; rw [lsIfEq_length, List.length_singleton] at hExBr; omega)
        · have hans : ans = false := decide_eq_false (by rw [← hv1, ← hv2]; exact hne)
          simpa [rg3, br, hans, lsIfEq_length] using
            lsReaches_setConst (lsBlockAt_if_else hAtBr) (by
              dsimp only [br] at hExBr; rw [lsIfEq_length, List.length_singleton] at hExBr; omega)
      · refine lsReaches_ifLt hAtBr hExBr (fun hlt => ?_) (fun hge => ?_)
        · have hans : ans = false := decide_eq_false (by rw [← hv1, ← hv2]; omega)
          simpa [rg3, br, hans] using
            lsReaches_setConst (lsBlockAt_if_then hAtBr) (by
              dsimp only [br] at hExBr; rw [lsIfLt_length, List.length_singleton] at hExBr; omega)
        · have hans : ans = true := decide_eq_true (by rw [← hv1, ← hv2]; omega)
          simpa [rg3, br, hans, lsIfLt_length] using
            lsReaches_setConst (lsBlockAt_if_else hAtBr) (by
              dsimp only [br] at hExBr; rw [lsIfLt_length, List.length_singleton] at hExBr; omega)
      · refine lsReaches_ifLt hAtBr hExBr (fun hlt => ?_) (fun hge => ?_)
        · have hans : ans = true := decide_eq_true (by rw [← hv1, ← hv2]; exact hlt)
          simpa [rg3, br, hans] using
            lsReaches_setConst (lsBlockAt_if_then hAtBr) (by
              dsimp only [br] at hExBr; rw [lsIfLt_length, List.length_singleton] at hExBr; omega)
        · have hans : ans = false := decide_eq_false (by rw [← hv1, ← hv2]; exact hge)
          simpa [rg3, br, hans, lsIfLt_length] using
            lsReaches_setConst (lsBlockAt_if_else hAtBr) (by
              dsimp only [br] at hExBr; rw [lsIfLt_length, List.length_singleton] at hExBr; omega)
    have hsAll : LSReaches P r B x off regs
        (off + (lsSeq (O₁.build (base + 2) base)
          (lsSeq (O₂.build (base + 2) (base + 1)) br)).length) rg3 := by
      have hlen : off + (lsSeq (O₁.build (base + 2) base)
          (lsSeq (O₂.build (base + 2) (base + 1)) br)).length =
          off + (O₁.build (base + 2) base).length +
            (O₂.build (base + 2) (base + 1)).length + br.length := by
        simp only [lsSeq_length]; omega
      rw [hlen]
      exact lsReaches_trans (lsReaches_trans hs1 hs2) hBr
    refine ⟨rg3, hsAll, validRegs_updateReg hB0 hvr2 _ _, ?_, fun j hj hne => ?_⟩
    · dsimp only [rg3]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by split <;> omega)]
    · dsimp only [rg3]; rw [updateReg_ne hne, hpres2 j (by omega) (by omega), hpres1 j (by omega) (by omega)]

private def lsBoolRegMem {nReg : List (Nat × Nat × Nat)} {idxFn : Word → (Nat → Nat) → Nat}
    {strFn : Word → Word} (Oidx : LSNatRegOracle nReg idxFn)
    (Obit : LSBitOracle (fun x _ idx => OracleCircuit.lookup (strFn x) idx)) :
    LSBoolRegOracle nReg (fun x ρ => OracleCircuit.lookup (strFn x) (idxFn x ρ)) where
  scratch := 1 + max Oidx.scratch Obit.scratch
  minExp := max Oidx.minExp (max 1 Obit.minExp)
  minExp_pos := le_trans Oidx.minExp_pos (le_max_left _ _)
  build := fun base outReg =>
    lsSeq (Oidx.build (base + 1) base) (Obit.build (base + 1) base outReg)
  valid := fun base outReg hnReg ho => by
    let R := base + (1 + max Oidx.scratch Obit.scratch)
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 1 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hV1 : LSBlockValid R 0 (Oidx.build (base + 1) base) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (Oidx.valid (base + 1) base hnSub (by omega))
    have hV2 : LSBlockValid R 0 (Obit.build (base + 1) base outReg) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (Obit.valid (base + 1) base outReg (by omega) (by omega))
    exact lsBlockValid_seq hV1 hV2
  spec := fun base outReg r B x P off regs hnReg _ hRegBd ho hr hB hvr hAt hEx => by
    have hB1 : lsRegBound Oidx.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB
    have hB2 : lsRegBound Obit.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_trans (le_max_right 1 Obit.minExp) (le_max_right _ _)) x.length) hB
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 1 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    obtain ⟨rg1, hs1, hvr1, hidx1, hpres1⟩ := Oidx.spec (base + 1) base r B x P off regs
      hnSub (fun e he => Nat.ne_of_lt (hnReg e he)) hRegBd (by omega) (by omega) hB1 hvr
      (lsBlockAt_seq_left hAt) (by simp only [lsSeq_length] at hEx; omega)
    have hρ1 : ρOf nReg rg1 = ρOf nReg regs :=
      ρOf_congr_below hnReg fun j hj => hpres1 j (by omega) (by omega)
    obtain ⟨rg2, hs2, hvr2, hout2, hpres2⟩ := Obit.spec (base + 1) base outReg r B x P
      (off + (Oidx.build (base + 1) base).length) rg1 (by omega) (by omega) (by omega) hB2 hvr1
      (lsBlockAt_seq_right hAt) (by simp only [lsSeq_length] at hEx; omega)
    have hlen : off + (lsSeq (Oidx.build (base + 1) base) (Obit.build (base + 1) base outReg)).length =
        off + (Oidx.build (base + 1) base).length + (Obit.build (base + 1) base outReg).length := by
      simp only [lsSeq_length]; omega
    refine ⟨rg2, hlen ▸ lsReaches_trans hs1 hs2, hvr2, ?_, fun j hj hne => ?_⟩
    · rw [hout2, hidx1]
    · rw [hpres2 j (by omega) hne, hpres1 j (by omega) (by omega)]

private def lsBoolRegConst (nReg : List (Nat × Nat × Nat)) (b : Bool) :
    LSBoolRegOracle nReg (fun _ _ => b) where
  scratch := 0
  minExp := 1
  minExp_pos := le_rfl
  build := fun _ outReg => [.setConst outReg (if b then 1 else 0) 1]
  valid := fun base outReg _ ho ins hins => by
    rcases List.mem_singleton.mp hins with rfl
    exact ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩
  spec := fun base outReg r B x P off regs _ _ _ ho hr hB hvr hAt hEx => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two le_rfl x.length) hB)
    exact ⟨updateReg r B regs outReg (if b then 1 else 0), lsReaches_setConst hAt hEx,
      validRegs_updateReg hB0 hvr _ _,
      by rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by cases b <;> simp <;> omega)],
      fun j _ hne => updateReg_ne hne regs⟩

private def lsBoolRegNeg {nReg : List (Nat × Nat × Nat)} {p : Word → (Nat → Nat) → Bool}
    (O : LSBoolRegOracle nReg p) : LSBoolRegOracle nReg (fun x ρ => !p x ρ) where
  scratch := 2 + O.scratch
  minExp := O.minExp
  minExp_pos := O.minExp_pos
  build := fun base outReg =>
    lsSeq (O.build (base + 2) base)
      (lsSeq [.setConst (base + 1) 0 1] (lsIfEq base (base + 1) [.setConst outReg 1 1] [.setConst outReg 0 1]))
  valid := fun base outReg hnReg ho => by
    let R := base + (2 + O.scratch)
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hV1 : LSBlockValid R 0 (O.build (base + 2) base) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (O.valid (base + 2) base hnSub (by omega))
    have hS : ∀ r0 b : Nat, r0 < R → LSBlockValid R 0 [.setConst r0 b 1] := fun r0 b hr0 ins hins => by
      rcases List.mem_singleton.mp hins with rfl
      exact ⟨by simp [LSInstr.valid, R]; omega, rfl, rfl⟩
    exact lsBlockValid_seq hV1 (lsBlockValid_seq (hS (base + 1) 0 (by omega))
      (lsBlockValid_ifEq hR1 (by omega) (by omega) (hS outReg 1 (by omega)) (hS outReg 0 (by omega))))
  spec := fun base outReg r B x P off regs hnReg _ hRegBd ho hr hB hvr hAt hEx => by
    let b2 := lsIfEq base (base + 1) [.setConst outReg 1 1] [.setConst outReg 0 1]
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two O.minExp_pos x.length) hB)
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    obtain ⟨rg1, hs1, hvr1, hbit1, hpres1⟩ := O.spec (base + 2) base r B x P off regs
      hnSub (fun e he => Nat.ne_of_lt (hnReg e he)) hRegBd (by omega) (by omega) hB hvr
      (lsBlockAt_seq_left hAt) (by simp only [lsSeq_length, List.length_singleton] at hEx; omega)
    have hρ1 : ρOf nReg rg1 = ρOf nReg regs :=
      ρOf_congr_below hnReg fun j hj => hpres1 j (by omega) (by omega)
    have hAtZ : LSBlockAt P (off + (O.build (base + 2) base).length) [.setConst (base + 1) 0 1] :=
      lsBlockAt_seq_left (lsBlockAt_seq_right hAt)
    have hExZ : off + (O.build (base + 2) base).length + 1 < P.length := by
      simp only [lsSeq_length, List.length_singleton] at hEx; omega
    have hs2 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1) hAtZ hExZ
    let rg2 := updateReg r B rg1 (base + 1) 0
    have hvr2 := validRegs_updateReg hB0 hvr1 (base + 1) 0
    have hAtIf : LSBlockAt P (off + (O.build (base + 2) base).length + 1) b2 := by
      simpa only [List.length_singleton] using lsBlockAt_seq_right (lsBlockAt_seq_right hAt)
    have hExIf : off + (O.build (base + 2) base).length + 1 + b2.length < P.length := by
      dsimp only [b2]; simp only [lsSeq_length, List.length_singleton, lsIfEq_length] at hEx ⊢; omega
    let ans := !p x (ρOf nReg regs)
    let rg3 := updateReg r B rg2 outReg (if ans then 1 else 0)
    have hs3 : LSReaches P r B x (off + (O.build (base + 2) base).length + 1) rg2
        (off + (O.build (base + 2) base).length + 1 + b2.length) rg3 := by
      refine lsReaches_ifEq hAtIf hExIf (fun heq => ?_) (fun hne => ?_)
      · have hp : p x (ρOf nReg regs) = false := by
          have hz : rg2 (base + 1) = 0 := by
            dsimp only [rg2]; rw [updateReg_same (by omega), Nat.zero_mod]
          have hbit2 : rg2 base = rg1 base := updateReg_ne (by omega) rg1
          rw [hbit2, hbit1, hz] at heq; cases hpv : p x (ρOf nReg regs) <;> simp [hpv] at heq ⊢
        have hans : ans = true := by simp [ans, hp]
        simpa [rg3, b2, hans] using
          lsReaches_setConst (lsBlockAt_if_then hAtIf) (by
            dsimp only [b2] at hExIf; rw [lsIfEq_length, List.length_singleton] at hExIf; omega)
      · have hp : p x (ρOf nReg regs) = true := by
          have hz : rg2 (base + 1) = 0 := by
            dsimp only [rg2]; rw [updateReg_same (by omega), Nat.zero_mod]
          have hbit2 : rg2 base = rg1 base := updateReg_ne (by omega) rg1
          rw [hbit2, hbit1, hz] at hne; cases hpv : p x (ρOf nReg regs) <;> simp [hpv] at hne ⊢
        have hans : ans = false := by simp [ans, hp]
        simpa [rg3, b2, hans, lsIfEq_length] using
          lsReaches_setConst (lsBlockAt_if_else hAtIf) (by
            dsimp only [b2] at hExIf; rw [lsIfEq_length, List.length_singleton] at hExIf; omega)
    have hlen : off + (lsSeq (O.build (base + 2) base) (lsSeq [.setConst (base + 1) 0 1] b2)).length =
        off + (O.build (base + 2) base).length + 1 + b2.length := by
      simp only [lsSeq_length, List.length_singleton]; omega
    refine ⟨rg3, hlen ▸ lsReaches_trans hs1 (lsReaches_trans hs2 hs3),
      validRegs_updateReg hB0 hvr2 _ _,
      by dsimp only [rg3]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by split <;> omega)],
      fun j hj hne => by
        dsimp only [rg3, rg2]
        rw [updateReg_ne hne, updateReg_ne (by omega), hpres1 j (by omega) (by omega)]⟩

private def lsBoolRegBinOp {nReg : List (Nat × Nat × Nat)} {p q : Word → (Nat → Nat) → Bool}
    (isOr : Bool) (O₁ : LSBoolRegOracle nReg p) (O₂ : LSBoolRegOracle nReg q) :
    LSBoolRegOracle nReg (fun x ρ => if isOr then p x ρ || q x ρ else p x ρ && q x ρ) where
  scratch := 2 + max O₁.scratch O₂.scratch
  minExp := max O₁.minExp O₂.minExp
  minExp_pos := le_trans O₁.minExp_pos (le_max_left _ _)
  build := fun base outReg =>
    lsSeq (O₁.build (base + 2) base)
      (lsSeq [.setConst (base + 1) 0 1]
        (if isOr then lsIfEq base (base + 1) (O₂.build (base + 2) outReg) [.setConst outReg 1 1]
         else lsIfEq base (base + 1) [.setConst outReg 0 1] (O₂.build (base + 2) outReg)))
  valid := fun base outReg hnReg ho => by
    let R := base + (2 + max O₁.scratch O₂.scratch)
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hV1 : LSBlockValid R 0 (O₁.build (base + 2) base) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (O₁.valid (base + 2) base hnSub (by omega))
    have hV2 : LSBlockValid R 0 (O₂.build (base + 2) outReg) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (O₂.valid (base + 2) outReg hnSub (by omega))
    have hS : ∀ r0 b : Nat, r0 < R → LSBlockValid R 0 [.setConst r0 b 1] := fun r0 b hr0 ins hins => by
      rcases List.mem_singleton.mp hins with rfl
      exact ⟨by simp [LSInstr.valid, R]; omega, rfl, rfl⟩
    have hVb : LSBlockValid R 0
        (if isOr then lsIfEq base (base + 1) (O₂.build (base + 2) outReg) [.setConst outReg 1 1]
         else lsIfEq base (base + 1) [.setConst outReg 0 1] (O₂.build (base + 2) outReg)) := by
      cases isOr
      · exact lsBlockValid_ifEq hR1 (by omega) (by omega) (hS outReg 0 (by omega)) hV2
      · exact lsBlockValid_ifEq hR1 (by omega) (by omega) hV2 (hS outReg 1 (by omega))
    exact lsBlockValid_seq hV1 (lsBlockValid_seq (hS (base + 1) 0 (by omega)) hVb)
  spec := fun base outReg r B x P off regs hnReg hOutNReg hRegBd ho hr hB hvr hAt hEx => by
    let br :=
      if isOr then lsIfEq base (base + 1) (O₂.build (base + 2) outReg) [.setConst outReg 1 1]
      else lsIfEq base (base + 1) [.setConst outReg 0 1] (O₂.build (base + 2) outReg)
    have hB1 : lsRegBound O₁.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB
    have hB2 : lsRegBound O₂.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_right _ _) x.length) hB
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2ge : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two O₁.minExp_pos x.length) hB1)
    have hnSub : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    obtain ⟨rg1, hs1, hvr1, hbit1, hpres1⟩ := O₁.spec (base + 2) base r B x P off regs
      hnSub (fun e he => Nat.ne_of_lt (hnReg e he)) hRegBd (by omega) (by omega) hB1 hvr
      (lsBlockAt_seq_left hAt) (by simp only [lsSeq_length, List.length_singleton] at hEx; omega)
    have hρ1 : ρOf nReg rg1 = ρOf nReg regs :=
      ρOf_congr_below hnReg fun j hj => hpres1 j (by omega) (by omega)
    have hAtZ : LSBlockAt P (off + (O₁.build (base + 2) base).length) [.setConst (base + 1) 0 1] :=
      lsBlockAt_seq_left (lsBlockAt_seq_right hAt)
    have hExZ : off + (O₁.build (base + 2) base).length + 1 < P.length := by
      simp only [lsSeq_length, List.length_singleton] at hEx; omega
    have hs2 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1) hAtZ hExZ
    let rg2 := updateReg r B rg1 (base + 1) 0
    have hvr2 := validRegs_updateReg hB0 hvr1 (base + 1) 0
    have hRegBd2 : ∀ e ∈ nReg, rg2 e.2.1 < lsRegBound e.2.2 x.length := fun e he => by
      dsimp only [rg2]; rw [updateReg_ne (by have := hnReg e he; omega)]
      rw [hpres1 e.2.1 (hnSub e he) (by have := hnReg e he; omega)]; exact hRegBd e he
    have hρ2 : ρOf nReg rg2 = ρOf nReg regs := by
      rw [← hρ1]; exact ρOf_congr_below hnReg fun j hj => updateReg_ne (by omega) rg1
    have hAtIf : LSBlockAt P (off + (O₁.build (base + 2) base).length + 1) br := by
      simpa only [List.length_singleton] using lsBlockAt_seq_right (lsBlockAt_seq_right hAt)
    have hExIf : off + (O₁.build (base + 2) base).length + 1 + br.length < P.length := by
      dsimp only [br]; simp only [lsSeq_length, List.length_singleton] at hEx; omega
    have hbit2 : rg2 base = rg1 base := updateReg_ne (by omega) rg1
    have hz2 : rg2 (base + 1) = 0 := by dsimp only [rg2]; rw [updateReg_same (by omega), Nat.zero_mod]
    cases hOr : isOr
    · have hAtIf' : LSBlockAt P (off + (O₁.build (base + 2) base).length + 1)
          (lsIfEq base (base + 1) [.setConst outReg 0 1] (O₂.build (base + 2) outReg)) := by
        simpa [br, hOr] using hAtIf
      have hExIf' : off + (O₁.build (base + 2) base).length + 1 +
          (lsIfEq base (base + 1) [.setConst outReg 0 1] (O₂.build (base + 2) outReg)).length < P.length := by
        simpa [br, hOr] using hExIf
      cases hp : p x (ρOf nReg regs)
      · have hs3 : LSReaches P r B x (off + (O₁.build (base + 2) base).length + 1) rg2
            (off + (O₁.build (base + 2) base).length + 1 + (lsIfEq base (base + 1) [.setConst outReg 0 1]
              (O₂.build (base + 2) outReg)).length) (updateReg r B rg2 outReg 0) :=
          lsReaches_ifEq hAtIf' hExIf'
            (fun _ => lsReaches_setConst (lsBlockAt_if_then hAtIf') (by
              rw [lsIfEq_length, List.length_singleton] at hExIf'; omega))
            (fun hne => by rw [hbit2, hbit1, hp, hz2] at hne; exact absurd rfl hne)
        have hsAll : LSReaches P r B x off regs
            (off + (lsSeq (O₁.build (base + 2) base) (lsSeq [.setConst (base + 1) 0 1]
              (lsIfEq base (base + 1) [.setConst outReg 0 1] (O₂.build (base + 2) outReg)))).length)
            (updateReg r B rg2 outReg 0) := by
          have hlen : off + (lsSeq (O₁.build (base + 2) base) (lsSeq [.setConst (base + 1) 0 1]
              (lsIfEq base (base + 1) [.setConst outReg 0 1] (O₂.build (base + 2) outReg)))).length =
              off + (O₁.build (base + 2) base).length + 1 + (lsIfEq base (base + 1) [.setConst outReg 0 1]
                (O₂.build (base + 2) outReg)).length := by
            simp only [lsSeq_length, List.length_singleton]; omega
          rw [hlen]
          exact lsReaches_trans hs1 (lsReaches_trans hs2 hs3)
        refine ⟨updateReg r B rg2 outReg 0, hsAll, validRegs_updateReg hB0 hvr2 _ _, ?_, fun j hj hne => ?_⟩
        · rw [updateReg_same (by omega), Nat.zero_mod]; simp
        · rw [updateReg_ne hne]; dsimp only [rg2]
          rw [updateReg_ne (by omega), hpres1 j (by omega) (by omega)]
      · have hExSub : off + (O₁.build (base + 2) base).length + 1 + 1 + 1 + 1 +
            (O₂.build (base + 2) outReg).length < P.length := by
          rw [lsIfEq_length, List.length_singleton] at hExIf'; omega
        obtain ⟨rg3, hs3, hvr3, hout3, hpres3⟩ := O₂.spec (base + 2) outReg r B x P
          (off + (O₁.build (base + 2) base).length + 1 + 1 + 1 + 1) rg2 hnSub hOutNReg hRegBd2
          (by omega) (by omega) hB2 hvr2
          (by simpa [List.length_singleton, Nat.add_assoc] using lsBlockAt_if_else hAtIf') hExSub
        have hsIf : LSReaches P r B x (off + (O₁.build (base + 2) base).length + 1) rg2
            (off + (O₁.build (base + 2) base).length + 1 + (lsIfEq base (base + 1) [.setConst outReg 0 1]
              (O₂.build (base + 2) outReg)).length) rg3 :=
          lsReaches_ifEq hAtIf' hExIf'
            (fun heq => by rw [hbit2, hbit1, hp, hz2] at heq; cases heq)
            (fun _ => by
              have hlen : off + (O₁.build (base + 2) base).length + 1 +
                  (lsIfEq base (base + 1) [.setConst outReg 0 1] (O₂.build (base + 2) outReg)).length =
                  off + (O₁.build (base + 2) base).length + 1 + 1 + 1 + 1 + (O₂.build (base + 2) outReg).length := by
                rw [lsIfEq_length, List.length_singleton]; omega
              rw [hlen]
              simpa [Nat.add_assoc] using hs3)
        have hsAll : LSReaches P r B x off regs
            (off + (lsSeq (O₁.build (base + 2) base) (lsSeq [.setConst (base + 1) 0 1]
              (lsIfEq base (base + 1) [.setConst outReg 0 1] (O₂.build (base + 2) outReg)))).length) rg3 := by
          have hlen : off + (lsSeq (O₁.build (base + 2) base) (lsSeq [.setConst (base + 1) 0 1]
              (lsIfEq base (base + 1) [.setConst outReg 0 1] (O₂.build (base + 2) outReg)))).length =
              off + (O₁.build (base + 2) base).length + 1 + (lsIfEq base (base + 1) [.setConst outReg 0 1]
                (O₂.build (base + 2) outReg)).length := by
            simp only [lsSeq_length, List.length_singleton]; omega
          rw [hlen]; exact lsReaches_trans hs1 (lsReaches_trans hs2 hsIf)
        refine ⟨rg3, hsAll, hvr3, ?_, fun j hj hne => ?_⟩
        · rw [hout3, hρ2]; simp
        · rw [hpres3 j (by omega) hne]; dsimp only [rg2]
          rw [updateReg_ne (by omega), hpres1 j (by omega) (by omega)]
    · have hAtIf' : LSBlockAt P (off + (O₁.build (base + 2) base).length + 1)
          (lsIfEq base (base + 1) (O₂.build (base + 2) outReg) [.setConst outReg 1 1]) := by
        simpa [br, hOr] using hAtIf
      have hExIf' : off + (O₁.build (base + 2) base).length + 1 +
          (lsIfEq base (base + 1) (O₂.build (base + 2) outReg) [.setConst outReg 1 1]).length < P.length := by
        simpa [br, hOr] using hExIf
      cases hp : p x (ρOf nReg regs)
      · have hExSub : off + (O₁.build (base + 2) base).length + 1 + 1 +
            (O₂.build (base + 2) outReg).length < P.length := by
          rw [lsIfEq_length, List.length_singleton] at hExIf'; omega
        obtain ⟨rg3, hs3, hvr3, hout3, hpres3⟩ := O₂.spec (base + 2) outReg r B x P
          (off + (O₁.build (base + 2) base).length + 1 + 1) rg2 hnSub hOutNReg hRegBd2
          (by omega) (by omega) hB2 hvr2 (lsBlockAt_if_then hAtIf') hExSub
        have hsIf : LSReaches P r B x (off + (O₁.build (base + 2) base).length + 1) rg2
            (off + (O₁.build (base + 2) base).length + 1 + (lsIfEq base (base + 1) (O₂.build (base + 2) outReg)
              [.setConst outReg 1 1]).length) rg3 :=
          lsReaches_ifEq hAtIf' hExIf' (fun _ => hs3)
            (fun hne => by rw [hbit2, hbit1, hp, hz2] at hne; exact absurd rfl hne)
        have hsAll : LSReaches P r B x off regs
            (off + (lsSeq (O₁.build (base + 2) base) (lsSeq [.setConst (base + 1) 0 1]
              (lsIfEq base (base + 1) (O₂.build (base + 2) outReg) [.setConst outReg 1 1]))).length) rg3 := by
          have hlen : off + (lsSeq (O₁.build (base + 2) base) (lsSeq [.setConst (base + 1) 0 1]
              (lsIfEq base (base + 1) (O₂.build (base + 2) outReg) [.setConst outReg 1 1]))).length =
              off + (O₁.build (base + 2) base).length + 1 + (lsIfEq base (base + 1) (O₂.build (base + 2) outReg)
                [.setConst outReg 1 1]).length := by
            simp only [lsSeq_length, List.length_singleton]; omega
          rw [hlen]; exact lsReaches_trans hs1 (lsReaches_trans hs2 hsIf)
        refine ⟨rg3, hsAll, hvr3, ?_, fun j hj hne => ?_⟩
        · rw [hout3, hρ2]; simp
        · rw [hpres3 j (by omega) hne]; dsimp only [rg2]
          rw [updateReg_ne (by omega), hpres1 j (by omega) (by omega)]
      · have hs3 : LSReaches P r B x (off + (O₁.build (base + 2) base).length + 1) rg2
            (off + (O₁.build (base + 2) base).length + 1 + (lsIfEq base (base + 1) (O₂.build (base + 2) outReg)
              [.setConst outReg 1 1]).length) (updateReg r B rg2 outReg 1) :=
          lsReaches_ifEq hAtIf' hExIf'
            (fun heq => by rw [hbit2, hbit1, hp, hz2] at heq; cases heq)
            (fun _ => by
              have hlen : off + (O₁.build (base + 2) base).length + 1 +
                  (lsIfEq base (base + 1) (O₂.build (base + 2) outReg) [.setConst outReg 1 1]).length =
                  off + (O₁.build (base + 2) base).length + 1 + 1 + (O₂.build (base + 2) outReg).length + 1 + 1 := by
                rw [lsIfEq_length, List.length_singleton]; omega
              rw [hlen]
              exact lsReaches_setConst (lsBlockAt_if_else hAtIf') (by
                rw [lsIfEq_length, List.length_singleton] at hExIf'; omega))
        have hsAll : LSReaches P r B x off regs
            (off + (lsSeq (O₁.build (base + 2) base) (lsSeq [.setConst (base + 1) 0 1]
              (lsIfEq base (base + 1) (O₂.build (base + 2) outReg) [.setConst outReg 1 1]))).length)
            (updateReg r B rg2 outReg 1) := by
          have hlen : off + (lsSeq (O₁.build (base + 2) base) (lsSeq [.setConst (base + 1) 0 1]
              (lsIfEq base (base + 1) (O₂.build (base + 2) outReg) [.setConst outReg 1 1]))).length =
              off + (O₁.build (base + 2) base).length + 1 + (lsIfEq base (base + 1) (O₂.build (base + 2) outReg)
                [.setConst outReg 1 1]).length := by
            simp only [lsSeq_length, List.length_singleton]; omega
          rw [hlen]
          exact lsReaches_trans hs1 (lsReaches_trans hs2 hs3)
        refine ⟨updateReg r B rg2 outReg 1, hsAll, validRegs_updateReg hB0 hvr2 _ _, ?_, fun j hj hne => ?_⟩
        · rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2ge]; simp
        · rw [updateReg_ne hne]; dsimp only [rg2]
          rw [updateReg_ne (by omega), hpres1 j (by omega) (by omega)]

private theorem numTerm_eval_lsStrEnvOf (sEnv : List (Nat × Sigma LSWordOracle))
    (ρ : Nat → Nat) (x : Word) (t : NumTerm) :
    t.eval ρ (lsStrEnvOf sEnv x) = t.evalLen ρ (lenEnvOf (lsLenEnvOf sEnv) x) := by
  dsimp only [NumTerm.eval]
  congr 1
  funext U
  exact (lenEnvOf_lsLenEnvOf sEnv x U).symm

private theorem lsStrEnvOf_cons (sEnv : List (Nat × Sigma LSWordOracle)) (Z : Nat)
    (fn : Word → Word) (O : LSWordOracle fn) (x : Word) :
    lsStrEnvOf ((Z, ⟨fn, O⟩) :: sEnv) x = updateEnv (lsStrEnvOf sEnv x) Z (fn x) := by
  funext U
  dsimp only [lsStrEnvOf, natListLookup, updateEnv]
  by_cases hZU : Z = U
  · simp [hZU]
  · have hUZ : U ≠ Z := Ne.symm hZU
    simp [hZU, hUZ]

/-- General bit lookup for `padToLen w L` returning `false` past `L`. -/
theorem lookup_padToLen_gen (w : Word) (L k : Nat) :
    OracleCircuit.lookup (padToLen w L) k = (decide (k < L) && OracleCircuit.lookup w k) := by
  by_cases hk : k < L
  · rw [decide_eq_true hk, Bool.true_and, padToLen_lookup w hk]
  · rw [decide_eq_false hk, Bool.false_and]
    dsimp only [OracleCircuit.lookup]
    rw [List.getElem?_eq_none (by rw [padToLen_length]; omega)]
    rfl

/-- Looking up any index in `List.replicate m false` returns `false`. -/
theorem lookup_replicate_false (m k : Nat) :
    OracleCircuit.lookup (List.replicate m false) k = false := by
  dsimp only [OracleCircuit.lookup]
  by_cases hk : k < m
  · simp [hk]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- Structural validity of a single `.setConst r0 v 1` instruction at `r0 < R`. -/
theorem lsBlockValid_setConst {R r0 v : Nat} (hr : r0 < R) :
    LSBlockValid R 0 [.setConst r0 v 1] := fun ins hins => by
  rcases List.mem_singleton.mp hins with rfl
  exact ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩

/-- `ρOf` agrees whenever `regs₁` and `regs₂` agree on all register slots listed in `nReg`. -/
theorem ρOf_congr_mem {nReg : List (Nat × Nat × Nat)}
    {regs₁ regs₂ : Nat → Nat} (heq : ∀ e ∈ nReg, regs₁ e.2.1 = regs₂ e.2.1) :
    ρOf nReg regs₁ = ρOf nReg regs₂ := by
  funext y
  dsimp only [ρOf]
  induction nReg with
  | nil => rfl
  | cons a rest ih =>
      dsimp only [natListLookup]
      split_ifs with hky
      · exact heq a List.mem_cons_self
      · exact ih (fun e he => heq e (List.mem_cons_of_mem _ he))

private def lsBoolRegQuant {nReg : List (Nat × Nat × Nat)}
    {bFn : Word → (Nat → Nat) → Nat}
    {p : Word → (Nat → Nat) → Bool}
    (isAll : Bool) (z : Nat)
    (Ob : LSNatRegOracle nReg bFn)
    (Oφ : (rZ : Nat) → LSBoolRegOracle ((z, rZ, Ob.minExp) :: nReg) p)
    (hSc : ∀ rZ, (Oφ rZ).scratch = (Oφ 0).scratch)
    (hExp : ∀ rZ, (Oφ rZ).minExp = (Oφ 0).minExp) :
    LSBoolRegOracle nReg (fun x ρ =>
      if isAll then (List.range (bFn x ρ)).all fun i => p x (updateEnv ρ z i)
      else (List.range (bFn x ρ)).any fun i => p x (updateEnv ρ z i)) where
  scratch := max (2 + Ob.scratch) (4 + (Oφ 0).scratch)
  minExp := max Ob.minExp (Oφ 0).minExp
  minExp_pos := le_trans Ob.minExp_pos (le_max_left _ _)
  build := fun base outReg =>
    let body := lsSeq ((Oφ base).build (base + 4) (base + 2))
      (lsSeq (lsIfEq (base + 2) (base + 3) [.setConst outReg (if isAll then 0 else 1) 1]
          [.setConst (base + 2) 0 1])
        [.inc base 1])
    lsSeq [.setConst outReg (if isAll then 1 else 0) 1]
      (lsSeq [.setConst base 0 1]
        (lsSeq (Ob.build (base + 2) (base + 1))
          (lsSeq [.setConst (base + 3) (if isAll then 0 else 1) 1]
            (lsWhileLt base (base + 1) body))))
  valid := fun base outReg hnReg ho => by
    let R := base + max (2 + Ob.scratch) (4 + (Oφ 0).scratch)
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hnSubB : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hnSubP : ∀ e ∈ ((z, base, Ob.minExp) :: nReg), e.2.1 < base + 4 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · simp
      · exact Nat.lt_trans (hnReg e he') (by omega)
    have hVb : LSBlockValid R 0 (Ob.build (base + 2) (base + 1)) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (Ob.valid (base + 2) (base + 1) hnSubB (by omega))
    have hVp : LSBlockValid R 0 ((Oφ base).build (base + 4) (base + 2)) :=
      lsBlockValid_mono (by have := hSc base; dsimp [R]; omega) (Nat.le_refl 0)
        ((Oφ base).valid (base + 4) (base + 2) hnSubP (by omega))
    have hVif : LSBlockValid R 0
        (lsIfEq (base + 2) (base + 3) [.setConst outReg (if isAll then 0 else 1) 1]
          [.setConst (base + 2) 0 1]) :=
      lsBlockValid_ifEq hR1 (by dsimp [R]; omega) (by dsimp [R]; omega)
        (lsBlockValid_setConst (by dsimp [R]; omega))
        (lsBlockValid_setConst (by dsimp [R]; omega))
    have hVinc : LSBlockValid R 0 [.inc base 1] := fun ins hins => by
      rcases List.mem_singleton.mp hins with rfl
      exact ⟨by simp [LSInstr.valid, R], rfl, rfl⟩
    have hVw : LSBlockValid R 0
        (lsWhileLt base (base + 1)
          (lsSeq ((Oφ base).build (base + 4) (base + 2))
            (lsSeq (lsIfEq (base + 2) (base + 3) [.setConst outReg (if isAll then 0 else 1) 1]
                [.setConst (base + 2) 0 1])
              [.inc base 1]))) :=
      lsBlockValid_whileLt hR1 (by dsimp [R]; omega) (by dsimp [R]; omega)
        (lsBlockValid_seq hVp (lsBlockValid_seq hVif hVinc))
    exact lsBlockValid_seq (lsBlockValid_setConst (R := R) (by dsimp [R]; omega))
      (lsBlockValid_seq (lsBlockValid_setConst (R := R) (by dsimp [R]; omega))
        (lsBlockValid_seq hVb (lsBlockValid_seq (lsBlockValid_setConst (R := R) (by dsimp [R]; omega)) hVw)))
  spec := fun base outReg r B x P off regs hnReg hOutNReg hRegBd ho hr hB hvr hAt hEx => by
    let body := lsSeq ((Oφ base).build (base + 4) (base + 2))
      (lsSeq (lsIfEq (base + 2) (base + 3) [.setConst outReg (if isAll then 0 else 1) 1]
          [.setConst (base + 2) 0 1])
        [.inc base 1])
    let bnd := bFn x (ρOf nReg regs)
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hBb : lsRegBound Ob.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB
    have hBp : lsRegBound (Oφ base).minExp x.length ≤ B := by
      rw [hExp base]
      exact Nat.le_trans (lsRegBound_mono (le_max_right _ _) x.length) hB
    have hB2 : 2 ≤ B :=
      Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two Ob.minExp_pos x.length) hBb)
    have hbndLt : bnd < lsRegBound Ob.minExp x.length :=
      Ob.bound x (ρOf nReg regs) (natListLookup_bound_of_mem hRegBd) (fun _ h => natListLookup_none_ρOf h)
    have hbndB : bnd < B := Nat.lt_of_lt_of_le hbndLt hBb
    have hInit1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs)
      (lsBlockAt_seq_left hAt) (by simp only [lsSeq_length, List.length_singleton] at hEx ⊢; omega)
    let rg1 := updateReg r B regs outReg (if isAll then 1 else 0)
    have hvr1 := validRegs_updateReg hB0 hvr outReg (if isAll then 1 else 0)
    have hInit2 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1)
      (lsBlockAt_seq_left (lsBlockAt_seq_right hAt))
      (by simp only [lsSeq_length, List.length_singleton] at hEx ⊢; omega)
    let rg2 := updateReg r B rg1 base 0
    have hvr2 := validRegs_updateReg hB0 hvr1 base 0
    have hRegBd2 : ∀ e ∈ nReg, rg2 e.2.1 < lsRegBound e.2.2 x.length := fun e he => by
      dsimp only [rg2, rg1]
      rw [updateReg_ne (by have := hnReg e he; omega), updateReg_ne (hOutNReg e he)]
      exact hRegBd e he
    have hρ2 : ρOf nReg rg2 = ρOf nReg regs :=
      ρOf_congr_mem fun e he => by
        dsimp only [rg2, rg1]
        rw [updateReg_ne (by have := hnReg e he; omega), updateReg_ne (hOutNReg e he)]
    have hnSubB : ∀ e ∈ nReg, e.2.1 < base + 2 := fun e he => Nat.lt_trans (hnReg e he) (by omega)
    have hneB : ∀ e ∈ nReg, e.2.1 ≠ base + 1 := fun e he => by have := hnReg e he; omega
    obtain ⟨rg3, hOb, hvr3, hObVal, hpresOb⟩ := Ob.spec (base + 2) (base + 1) r B x P (off + 1 + 1) rg2
      hnSubB hneB hRegBd2 (by omega) (by omega) hBb hvr2
      (by simpa [List.length_singleton, Nat.add_assoc] using
        lsBlockAt_seq_left (lsBlockAt_seq_right (lsBlockAt_seq_right hAt)))
      (by simp only [lsSeq_length, List.length_singleton] at hEx ⊢; omega)
    have hAtInit3 : LSBlockAt P (off + 1 + 1 + (Ob.build (base + 2) (base + 1)).length)
        [.setConst (base + 3) (if isAll then 0 else 1) 1] := by
      simpa only [lsSeq_length, List.length_singleton, Nat.add_assoc] using
        lsBlockAt_seq_left (lsBlockAt_seq_right (lsBlockAt_seq_right (lsBlockAt_seq_right hAt)))
    have hExInit3 : off + 1 + 1 + (Ob.build (base + 2) (base + 1)).length + 1 < P.length := by
      simp only [lsSeq_length, List.length_singleton] at hEx ⊢; omega
    have hInit3 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg3) hAtInit3 hExInit3
    let rg4 := updateReg r B rg3 (base + 3) (if isAll then 0 else 1)
    have hvr4 := validRegs_updateReg hB0 hvr3 (base + 3) (if isAll then 0 else 1)
    let offLoop := off + 1 + 1 + (Ob.build (base + 2) (base + 1)).length + 1
    have hAtW : LSBlockAt P offLoop (lsWhileLt base (base + 1) body) := by
      simpa only [offLoop, lsSeq_length, List.length_singleton, Nat.add_assoc] using
        lsBlockAt_seq_right (lsBlockAt_seq_right (lsBlockAt_seq_right (lsBlockAt_seq_right hAt)))
    have hExW : offLoop + (lsWhileLt base (base + 1) body).length < P.length := by
      dsimp only [offLoop, body]
      simp only [lsSeq_length, List.length_singleton] at hEx ⊢; omega
    let Inv : (Nat → Nat) → Prop := fun rg =>
      ValidRegs B r rg ∧ (∀ j < base, j ≠ outReg → rg j = regs j) ∧
      rg base ≤ bnd ∧ rg (base + 1) = bnd ∧
      rg (base + 3) = (if isAll then 0 else 1) ∧
      rg outReg = (if (if isAll then (List.range (rg base)).all fun i => p x (updateEnv (ρOf nReg regs) z i)
        else (List.range (rg base)).any fun i => p x (updateEnv (ρOf nReg regs) z i)) then 1 else 0)
    let Post : (Nat → Nat) → Prop := fun rg =>
      ValidRegs B r rg ∧ (∀ j < base, j ≠ outReg → rg j = regs j) ∧
      rg outReg = (if (if isAll then (List.range bnd).all fun i => p x (updateEnv (ρOf nReg regs) z i)
        else (List.range bnd).any fun i => p x (updateEnv (ρOf nReg regs) z i)) then 1 else 0)
    have hInv4 : Inv rg4 := by
      have hpres4 : ∀ j < base, j ≠ outReg → rg4 j = regs j := fun j hj hne => by
        dsimp only [rg4]
        rw [updateReg_ne (by omega), hpresOb j (by omega) (by omega)]
        dsimp only [rg2, rg1]
        rw [updateReg_ne (by omega), updateReg_ne hne]
      have hz4 : rg4 base = 0 := by
        dsimp only [rg4]
        rw [updateReg_ne (by omega), hpresOb base (by omega) (by omega)]
        dsimp only [rg2]; rw [updateReg_same (by omega), Nat.zero_mod]
      have hb4 : rg4 (base + 1) = bnd := by
        dsimp only [rg4]; rw [updateReg_ne (by omega), hObVal, hρ2]
      have hbad4 : rg4 (base + 3) = (if isAll then 0 else 1) := by
        dsimp only [rg4]; rw [updateReg_same (by omega)]
        exact Nat.mod_eq_of_lt (by cases isAll <;> simp <;> omega)
      have hout4 : rg4 outReg = (if isAll then 1 else 0) := by
        dsimp only [rg4]
        rw [updateReg_ne (by omega), hpresOb outReg (by omega) (by omega)]
        dsimp only [rg2, rg1]
        rw [updateReg_ne (by omega), updateReg_same (by omega)]
        exact Nat.mod_eq_of_lt (by cases isAll <;> simp <;> omega)
      refine ⟨hvr4, hpres4, by omega, hb4, hbad4, ?_⟩
      rw [hz4, hout4]
      cases isAll <;> simp
    have hStep : ∀ rg, Inv rg → rg base < rg (base + 1) →
        ∃ rg', LSReaches P r B x (offLoop + 1) rg (offLoop + 1 + body.length) rg' ∧
          Inv rg' ∧ rg' (base + 1) - rg' base < rg (base + 1) - rg base := by
      intro rg ⟨hvrg, hpresg, hle_bnd, hbnd_eq, hbad_eq, hout_eq⟩ hlt
      have hAtB : LSBlockAt P (offLoop + 1) body := lsBlockAt_whileLt_body hAtW
      have hExB : offLoop + 1 + body.length < P.length := by
        rw [lsWhileLt_length] at hExW; omega
      have hnSubPhi : ∀ e ∈ ((z, base, Ob.minExp) :: nReg), e.2.1 < base + 4 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · simp
        · exact Nat.lt_trans (hnReg e he') (by omega)
      have hnePhi : ∀ e ∈ ((z, base, Ob.minExp) :: nReg), e.2.1 ≠ base + 2 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · simp
        · have := hnReg e he'; omega
      have hRegBdPhi : ∀ e ∈ ((z, base, Ob.minExp) :: nReg), rg e.2.1 < lsRegBound e.2.2 x.length := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · dsimp only; omega
        · rw [hpresg e.2.1 (hnReg e he') (hOutNReg e he')]; exact hRegBd e he'
      have hExPhi : offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length < P.length := by
        dsimp only [body] at hExB
        simp only [lsSeq_length, List.length_singleton] at hExB; omega
      obtain ⟨rgA, hsA, hvrA, hbitA, hpresA⟩ := (Oφ base).spec (base + 4) (base + 2) r B x P
        (offLoop + 1) rg hnSubPhi hnePhi hRegBdPhi (by omega) (by have := hSc base; omega) hBp hvrg
        (lsBlockAt_seq_left hAtB) hExPhi
      have hρA : ρOf ((z, base, Ob.minExp) :: nReg) rg = updateEnv (ρOf nReg regs) z (rg base) := by
        rw [ρOf_cons_eq hnReg]
        congr 1
        exact ρOf_congr_mem fun e he => hpresg e.2.1 (hnReg e he) (hOutNReg e he)
      rw [hρA] at hbitA
      let ifBlk := lsIfEq (base + 2) (base + 3)
        [.setConst outReg (if isAll then 0 else 1) 1] [.setConst (base + 2) 0 1]
      have hAtIf : LSBlockAt P (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length) ifBlk :=
        lsBlockAt_seq_left (lsBlockAt_seq_right hAtB)
      have hExIf : offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length < P.length := by
        dsimp only [body] at hExB
        simp only [lsSeq_length, List.length_singleton] at hExB; dsimp only [ifBlk]; omega
      let nextVal := if isAll then
        (List.range (rg base + 1)).all (fun i => p x (updateEnv (ρOf nReg regs) z i))
        else (List.range (rg base + 1)).any (fun i => p x (updateEnv (ρOf nReg regs) z i))
      have hRangeNext : nextVal = (if isAll then
          ((List.range (rg base)).all (fun i => p x (updateEnv (ρOf nReg regs) z i)) &&
            p x (updateEnv (ρOf nReg regs) z (rg base)))
          else ((List.range (rg base)).any (fun i => p x (updateEnv (ρOf nReg regs) z i)) ||
            p x (updateEnv (ρOf nReg regs) z (rg base)))) := by
        cases isAll <;> simp [nextVal, List.range_succ]
      have hbadA : rgA (base + 3) = (if isAll then 0 else 1) := by
        rw [hpresA (base + 3) (by omega) (by omega), hbad_eq]
      let rgB := if rgA (base + 2) = rgA (base + 3) then
        updateReg r B rgA outReg (if isAll then 0 else 1) else updateReg r B rgA (base + 2) 0
      have hrgB_pos : rgA (base + 2) = rgA (base + 3) →
          rgB = updateReg r B rgA outReg (if isAll then 0 else 1) := fun h => by
        dsimp only [rgB]; split <;> [rfl; contradiction]
      have hrgB_neg : rgA (base + 2) ≠ rgA (base + 3) →
          rgB = updateReg r B rgA (base + 2) 0 := fun h => by
        dsimp only [rgB]; split <;> [contradiction; rfl]
      have hIfReach : LSReaches P r B x
          (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length) rgA
          (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length) rgB := by
        refine lsReaches_ifEq hAtIf hExIf (fun heq => ?_) (fun hne => ?_)
        · rw [hrgB_pos heq]
          exact lsReaches_setConst (lsBlockAt_if_then hAtIf) (by
            dsimp only [ifBlk] at hExIf; rw [lsIfEq_length, List.length_singleton] at hExIf; omega)
        · rw [hrgB_neg hne]
          have hS0 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rgA)
            (lsBlockAt_if_else hAtIf) (by
              dsimp only [ifBlk] at hExIf; rw [lsIfEq_length, List.length_singleton] at hExIf; omega)
          simpa [ifBlk, lsIfEq_length, List.length_singleton, Nat.add_assoc] using hS0
      have hvrB : ValidRegs B r rgB := by
        dsimp only [rgB]; split_ifs <;> exact validRegs_updateReg hB0 hvrA _ _
      have hAtInc : LSBlockAt P
          (offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length) [.inc base 1] := by
        simpa only [lsSeq_length, Nat.add_assoc] using lsBlockAt_seq_right (lsBlockAt_seq_right hAtB)
      have hExInc : offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length +
          ifBlk.length + 1 < P.length := by
        dsimp only [body] at hExB
        simp only [lsSeq_length, List.length_singleton] at hExB; dsimp only [ifBlk] at ⊢; omega
      have hsInc := lsReaches_inc (r := r) (B := B) (x := x) (regs := rgB) hAtInc hExInc
      let rgC := updateReg r B rgB base (rgB base + 1)
      have hlenBody : offLoop + 1 + body.length =
          offLoop + 1 + ((Oφ base).build (base + 4) (base + 2)).length + ifBlk.length + 1 := by
        dsimp only [body, ifBlk]; simp only [lsSeq_length, List.length_singleton]; omega
      have hsStep : LSReaches P r B x (offLoop + 1) rg (offLoop + 1 + body.length) rgC := by
        rw [hlenBody]; exact lsReaches_trans hsA (lsReaches_trans hIfReach hsInc)
      have hBbase : rgB base = rg base := by
        by_cases hEqAB : rgA (base + 2) = rgA (base + 3)
        · rw [hrgB_pos hEqAB, updateReg_ne (by omega), hpresA base (by omega) (by omega)]
        · rw [hrgB_neg hEqAB, updateReg_ne (by omega), hpresA base (by omega) (by omega)]
      have hCbase : rgC base = rg base + 1 := by
        dsimp only [rgC]; rw [updateReg_same (by omega), hBbase]
        exact Nat.mod_eq_of_lt (by omega)
      have hCbnd : rgC (base + 1) = bnd := by
        dsimp only [rgC]; rw [updateReg_ne (by omega)]
        by_cases hEqAB : rgA (base + 2) = rgA (base + 3)
        · rw [hrgB_pos hEqAB, updateReg_ne (by omega), hpresA (base + 1) (by omega) (by omega), hbnd_eq]
        · rw [hrgB_neg hEqAB, updateReg_ne (by omega), hpresA (base + 1) (by omega) (by omega), hbnd_eq]
      have hCbad : rgC (base + 3) = (if isAll then 0 else 1) := by
        dsimp only [rgC]; rw [updateReg_ne (by omega)]
        by_cases hEqAB : rgA (base + 2) = rgA (base + 3)
        · rw [hrgB_pos hEqAB, updateReg_ne (by omega), hbadA]
        · rw [hrgB_neg hEqAB, updateReg_ne (by omega), hbadA]
      have hCpres : ∀ j < base, j ≠ outReg → rgC j = regs j := fun j hj hne => by
        dsimp only [rgC]; rw [updateReg_ne (by omega)]
        by_cases hEqAB : rgA (base + 2) = rgA (base + 3)
        · rw [hrgB_pos hEqAB, updateReg_ne hne, hpresA j (by omega) (by omega), hpresg j hj hne]
        · rw [hrgB_neg hEqAB, updateReg_ne (by omega), hpresA j (by omega) (by omega), hpresg j hj hne]
      have hCout : rgC outReg = (if nextVal then 1 else 0) := by
        dsimp only [rgC]; rw [updateReg_ne (by omega)]
        rw [hRangeNext]
        by_cases hEqAB : rgA (base + 2) = rgA (base + 3)
        · rw [hrgB_pos hEqAB, updateReg_same (by omega),
            Nat.mod_eq_of_lt (by cases isAll <;> simp <;> omega)]
          rw [hbitA, hbadA] at hEqAB
          cases isAll <;> cases hpv : p x (updateEnv (ρOf nReg regs) z (rg base)) <;>
            simp [hpv] at hEqAB ⊢
        · rw [hrgB_neg hEqAB, updateReg_ne (by omega : outReg ≠ base + 2),
            hpresA outReg (by omega) (by omega), hout_eq]
          rw [hbitA, hbadA] at hEqAB
          cases isAll <;> cases hpv : p x (updateEnv (ρOf nReg regs) z (rg base)) <;>
            simp [hpv] at hEqAB ⊢
      exact ⟨rgC, hsStep, ⟨validRegs_updateReg hB0 hvrB _ _, hCpres, by omega, hCbnd, hCbad, by
        rw [hCbase]; exact hCout⟩, by omega⟩
    obtain ⟨rg5, hW, hPost⟩ := lsReaches_whileLt hAtW hExW Inv Post hStep
      (fun rg hInv hge => ⟨hInv.1, hInv.2.1, by
        have hbEq : rg base = bnd := by have := hInv.2.2.1; have := hInv.2.2.2.1; omega
        rw [← hbEq]; exact hInv.2.2.2.2.2⟩)
      rg4 hInv4
    have hlenAll : off + (lsSeq [.setConst outReg (if isAll then 1 else 0) 1]
        (lsSeq [.setConst base 0 1]
          (lsSeq (Ob.build (base + 2) (base + 1))
            (lsSeq [.setConst (base + 3) (if isAll then 0 else 1) 1]
              (lsWhileLt base (base + 1) body))))).length =
        offLoop + (lsWhileLt base (base + 1) body).length := by
      dsimp only [offLoop, body]; simp only [lsSeq_length, List.length_singleton]; omega
    refine ⟨rg5, hlenAll ▸ lsReaches_trans hInit1 (lsReaches_trans hInit2
      (lsReaches_trans hOb (lsReaches_trans hInit3 hW))), hPost.1, hPost.2.2, hPost.2.1⟩

/-- Compiles any `SigmaB0Form` over `sEnv` into a parameterized `LSBoolRegOracle` family
whose `scratch` and `minExp` depend only on variable exponents (`nRegExps`). -/
def compileSigmaB0LS (sEnv : List (Nat × Sigma LSWordOracle)) (φ : SigmaB0Form) :
    { O : (nReg : List (Nat × Nat × Nat)) →
        LSBoolRegOracle nReg (fun x ρ => satSigmaB0 ρ (lsStrEnvOf sEnv x) φ) //
      ∀ nReg₁ nReg₂ : List (Nat × Nat × Nat),
        nRegExps nReg₁ = nRegExps nReg₂ →
        (O nReg₁).scratch = (O nReg₂).scratch ∧ (O nReg₁).minExp = (O nReg₂).minExp } :=
  match φ with
  | .eq t₁ t₂ =>
      ⟨fun nReg => LSBoolRegOracle.eq_fun (by
          funext x ρ; dsimp only [satSigmaB0, evalNumCmp]
          rw [numTerm_eval_lsStrEnvOf, numTerm_eval_lsStrEnvOf])
          (lsBoolRegCmp .eq (compileNumTermLS (lsLenEnvOf sEnv) nReg t₁)
            (compileNumTermLS (lsLenEnvOf sEnv) nReg t₂)),
        fun nReg₁ nReg₂ hEq => by
          have hs1 := compileNumTermLS_shape (lsLenEnvOf sEnv) hEq t₁
          have hs2 := compileNumTermLS_shape (lsLenEnvOf sEnv) hEq t₂
          dsimp only [LSBoolRegOracle.eq_fun, lsBoolRegCmp]
          rw [hs1.1, hs1.2, hs2.1, hs2.2]; exact ⟨rfl, rfl⟩⟩
  | .le t₁ t₂ =>
      ⟨fun nReg => LSBoolRegOracle.eq_fun (by
          funext x ρ; dsimp only [satSigmaB0, evalNumCmp]
          rw [numTerm_eval_lsStrEnvOf, numTerm_eval_lsStrEnvOf])
          (lsBoolRegCmp .le (compileNumTermLS (lsLenEnvOf sEnv) nReg t₁)
            (compileNumTermLS (lsLenEnvOf sEnv) nReg t₂)),
        fun nReg₁ nReg₂ hEq => by
          have hs1 := compileNumTermLS_shape (lsLenEnvOf sEnv) hEq t₁
          have hs2 := compileNumTermLS_shape (lsLenEnvOf sEnv) hEq t₂
          dsimp only [LSBoolRegOracle.eq_fun, lsBoolRegCmp]
          rw [hs1.1, hs1.2, hs2.1, hs2.2]; exact ⟨rfl, rfl⟩⟩
  | .lt t₁ t₂ =>
      ⟨fun nReg => LSBoolRegOracle.eq_fun (by
          funext x ρ; dsimp only [satSigmaB0, evalNumCmp]
          rw [numTerm_eval_lsStrEnvOf, numTerm_eval_lsStrEnvOf])
          (lsBoolRegCmp .lt (compileNumTermLS (lsLenEnvOf sEnv) nReg t₁)
            (compileNumTermLS (lsLenEnvOf sEnv) nReg t₂)),
        fun nReg₁ nReg₂ hEq => by
          have hs1 := compileNumTermLS_shape (lsLenEnvOf sEnv) hEq t₁
          have hs2 := compileNumTermLS_shape (lsLenEnvOf sEnv) hEq t₂
          dsimp only [LSBoolRegOracle.eq_fun, lsBoolRegCmp]
          rw [hs1.1, hs1.2, hs2.1, hs2.2]; exact ⟨rfl, rfl⟩⟩
  | .mem t X =>
      ⟨fun nReg => LSBoolRegOracle.eq_fun (by
          funext x ρ; dsimp only [satSigmaB0]
          rw [numTerm_eval_lsStrEnvOf])
          (lsBoolRegMem (compileNumTermLS (lsLenEnvOf sEnv) nReg t) (lookupLSWordOracle sEnv X).bitO),
        fun nReg₁ nReg₂ hEq => by
          have hs := compileNumTermLS_shape (lsLenEnvOf sEnv) hEq t
          dsimp only [LSBoolRegOracle.eq_fun, lsBoolRegMem]
          rw [hs.1, hs.2]; exact ⟨rfl, rfl⟩⟩
  | .const b =>
      ⟨fun nReg => lsBoolRegConst nReg b, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | .neg ψ =>
      let ih := compileSigmaB0LS sEnv ψ
      ⟨fun nReg => lsBoolRegNeg (ih.1 nReg),
        fun nReg₁ nReg₂ hEq => by
          have hs := ih.2 nReg₁ nReg₂ hEq
          dsimp only [lsBoolRegNeg]; rw [hs.1, hs.2]; exact ⟨rfl, rfl⟩⟩
  | .and φ₁ φ₂ =>
      let ih1 := compileSigmaB0LS sEnv φ₁
      let ih2 := compileSigmaB0LS sEnv φ₂
      ⟨fun nReg => LSBoolRegOracle.eq_fun (by funext x ρ; rfl)
          (lsBoolRegBinOp false (ih1.1 nReg) (ih2.1 nReg)),
        fun nReg₁ nReg₂ hEq => by
          have hs1 := ih1.2 nReg₁ nReg₂ hEq
          have hs2 := ih2.2 nReg₁ nReg₂ hEq
          dsimp only [LSBoolRegOracle.eq_fun, lsBoolRegBinOp]
          rw [hs1.1, hs1.2, hs2.1, hs2.2]; exact ⟨rfl, rfl⟩⟩
  | .or φ₁ φ₂ =>
      let ih1 := compileSigmaB0LS sEnv φ₁
      let ih2 := compileSigmaB0LS sEnv φ₂
      ⟨fun nReg => LSBoolRegOracle.eq_fun (by funext x ρ; rfl)
          (lsBoolRegBinOp true (ih1.1 nReg) (ih2.1 nReg)),
        fun nReg₁ nReg₂ hEq => by
          have hs1 := ih1.2 nReg₁ nReg₂ hEq
          have hs2 := ih2.2 nReg₁ nReg₂ hEq
          dsimp only [LSBoolRegOracle.eq_fun, lsBoolRegBinOp]
          rw [hs1.1, hs1.2, hs2.1, hs2.2]; exact ⟨rfl, rfl⟩⟩
  | .bAll z bound ψ =>
      let ih := compileSigmaB0LS sEnv ψ
      ⟨fun nReg =>
          let Ob := compileNumTermLS (lsLenEnvOf sEnv) nReg bound
          LSBoolRegOracle.eq_fun (by
              funext x ρ; dsimp only [satSigmaB0]
              rw [numTerm_eval_lsStrEnvOf]; rfl)
            (lsBoolRegQuant true z Ob (fun rZ => ih.1 ((z, rZ, Ob.minExp) :: nReg))
              (fun rZ => (ih.2 ((z, rZ, Ob.minExp) :: nReg) ((z, 0, Ob.minExp) :: nReg) rfl).1)
              (fun rZ => (ih.2 ((z, rZ, Ob.minExp) :: nReg) ((z, 0, Ob.minExp) :: nReg) rfl).2)),
        fun nReg₁ nReg₂ hEq => by
          have hsB := compileNumTermLS_shape (lsLenEnvOf sEnv) hEq bound
          have hExps : nRegExps ((z, 0, (compileNumTermLS (lsLenEnvOf sEnv) nReg₁ bound).minExp) :: nReg₁) =
              nRegExps ((z, 0, (compileNumTermLS (lsLenEnvOf sEnv) nReg₂ bound).minExp) :: nReg₂) := by
            simp only [nRegExps, List.map_cons, hsB.2]; congr 1
          have hsP := ih.2 _ _ hExps
          dsimp only [LSBoolRegOracle.eq_fun, lsBoolRegQuant]
          rw [hsP.1, hsP.2, hsB.1, hsB.2]; exact ⟨rfl, rfl⟩⟩
  | .bEx z bound ψ =>
      let ih := compileSigmaB0LS sEnv ψ
      ⟨fun nReg =>
          let Ob := compileNumTermLS (lsLenEnvOf sEnv) nReg bound
          LSBoolRegOracle.eq_fun (by
              funext x ρ; dsimp only [satSigmaB0]
              rw [numTerm_eval_lsStrEnvOf]; rfl)
            (lsBoolRegQuant false z Ob (fun rZ => ih.1 ((z, rZ, Ob.minExp) :: nReg))
              (fun rZ => (ih.2 ((z, rZ, Ob.minExp) :: nReg) ((z, 0, Ob.minExp) :: nReg) rfl).1)
              (fun rZ => (ih.2 ((z, rZ, Ob.minExp) :: nReg) ((z, 0, Ob.minExp) :: nReg) rfl).2)),
        fun nReg₁ nReg₂ hEq => by
          have hsB := compileNumTermLS_shape (lsLenEnvOf sEnv) hEq bound
          have hExps : nRegExps ((z, 0, (compileNumTermLS (lsLenEnvOf sEnv) nReg₁ bound).minExp) :: nReg₁) =
              nRegExps ((z, 0, (compileNumTermLS (lsLenEnvOf sEnv) nReg₂ bound).minExp) :: nReg₂) := by
            simp only [nRegExps, List.map_cons, hsB.2]; congr 1
          have hsP := ih.2 _ _ hExps
          dsimp only [LSBoolRegOracle.eq_fun, lsBoolRegQuant]
          rw [hsP.1, hsP.2, hsB.1, hsB.2]; exact ⟨rfl, rfl⟩⟩

private def lsBitOraclePad {wFn : Word → Word} {lenFn : Word → Nat}
    (O : LSBitOracle (fun x _ k => OracleCircuit.lookup (wFn x) k))
    (Olen : LSNatOracle lenFn) :
    LSBitOracle (fun x _ k => OracleCircuit.lookup (padToLen (wFn x) (lenFn x)) k) where
  scratch := 1 + max Olen.scratch O.scratch
  minExp := max 1 (max Olen.minExp O.minExp)
  build := fun base idxReg outReg =>
    lsSeq (Olen.build (base + 1) base)
      (lsIfLt idxReg base (O.build (base + 1) idxReg outReg) [.setConst outReg 0 1])
  valid := fun base idxReg outReg hi ho => by
    let R := base + (1 + max Olen.scratch O.scratch)
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hVl : LSBlockValid R 0 (Olen.build (base + 1) base) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0) (Olen.valid (base + 1) base (by omega))
    have hVo : LSBlockValid R 0 (O.build (base + 1) idxReg outReg) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (O.valid (base + 1) idxReg outReg (by omega) (by omega))
    have hVif : LSBlockValid R 0
        (lsIfLt idxReg base (O.build (base + 1) idxReg outReg) [.setConst outReg 0 1]) :=
      lsBlockValid_ifLt (r := R) (base := 0) hR1 (by dsimp [R]; omega) (by dsimp [R]; omega)
        hVo (lsBlockValid_setConst (by dsimp [R]; omega))
    exact lsBlockValid_seq hVl hVif
  spec := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx => by
    let br := lsIfLt idxReg base (O.build (base + 1) idxReg outReg) [.setConst outReg 0 1]
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hBlen : lsRegBound Olen.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_trans (le_max_left _ _) (le_max_right 1 _)) x.length) hB
    have hBo : lsRegBound O.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_trans (le_max_right _ _) (le_max_right 1 _)) x.length) hB
    obtain ⟨rg1, hs1, hvr1, hlen1, hpres1⟩ := Olen.spec (base + 1) base r B x P off regs
      (by omega) (by omega) hBlen hvr (lsBlockAt_seq_left hAt)
      (by simp only [lsSeq_length] at hEx; omega)
    have hidx1 : rg1 idxReg = regs idxReg := hpres1 idxReg (by omega) (by omega)
    have hAtIf : LSBlockAt P (off + (Olen.build (base + 1) base).length) br :=
      lsBlockAt_seq_right hAt
    have hExIf : off + (Olen.build (base + 1) base).length + br.length < P.length := by
      dsimp only [br]; simp only [lsSeq_length] at hEx ⊢; omega
    rcases Decidable.em (regs idxReg < lenFn x) with hlt | hge
    · obtain ⟨rg2, hs2, hvr2, hout2, hpres2⟩ := O.spec (base + 1) idxReg outReg r B x P
        (off + (Olen.build (base + 1) base).length + 1) rg1
        (by omega) (by omega) (by omega) hBo hvr1 (lsBlockAt_if_then hAtIf) (by
          dsimp only [br] at hExIf; rw [lsIfLt_length, List.length_singleton] at hExIf; omega)
      have hsIf : LSReaches P r B x (off + (Olen.build (base + 1) base).length) rg1
          (off + (Olen.build (base + 1) base).length + br.length) rg2 :=
        lsReaches_ifLt hAtIf hExIf (fun _ => hs2) (fun hnot => absurd (by rw [hidx1, hlen1]; exact hlt) hnot)
      have hlenAll : off + (lsSeq (Olen.build (base + 1) base) br).length =
          off + (Olen.build (base + 1) base).length + br.length := by simp only [lsSeq_length]; omega
      refine ⟨rg2, hlenAll ▸ lsReaches_trans hs1 hsIf, hvr2, ?_, fun j hj hne => ?_⟩
      · rw [hout2, hidx1, lookup_padToLen_gen, decide_eq_true hlt, Bool.true_and]
      · rw [hpres2 j (by omega) hne, hpres1 j (by omega) (by omega)]
    · have hs2 : LSReaches P r B x (off + (Olen.build (base + 1) base).length) rg1
          (off + (Olen.build (base + 1) base).length + br.length) (updateReg r B rg1 outReg 0) :=
        lsReaches_ifLt hAtIf hExIf (fun hlt' => absurd (by rwa [hidx1, hlen1] at hlt') hge)
          (fun _ => by
            have hsSet := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1)
              (lsBlockAt_if_else hAtIf) (by
                dsimp only [br] at hExIf; rw [lsIfLt_length, List.length_singleton] at hExIf; omega)
            simpa [br, lsIfLt_length, List.length_singleton, Nat.add_assoc] using hsSet)
      have hlenAll : off + (lsSeq (Olen.build (base + 1) base) br).length =
          off + (Olen.build (base + 1) base).length + br.length := by simp only [lsSeq_length]; omega
      refine ⟨updateReg r B rg1 outReg 0, hlenAll ▸ lsReaches_trans hs1 hs2,
        validRegs_updateReg hB0 hvr1 _ _, ?_, fun j hj hne => ?_⟩
      · rw [updateReg_same (by omega), Nat.zero_mod, lookup_padToLen_gen, decide_eq_false hge, Bool.false_and]
        rfl
      · rw [updateReg_ne hne, hpres1 j (by omega) (by omega)]

private def lsBitOracleIte {cFn : Word → (Nat → Nat) → Bool} {w₁ w₂ : Word → Word}
    (Oc : LSBoolRegOracle [] cFn)
    (O₁ : LSBitOracle (fun x _ k => OracleCircuit.lookup (w₁ x) k))
    (O₂ : LSBitOracle (fun x _ k => OracleCircuit.lookup (w₂ x) k)) :
    LSBitOracle (fun x _ k => OracleCircuit.lookup (if cFn x (fun _ => 0) then w₁ x else w₂ x) k) where
  scratch := max (2 + Oc.scratch) (max O₁.scratch O₂.scratch)
  minExp := max Oc.minExp (max O₁.minExp O₂.minExp)
  build := fun base idxReg outReg =>
    lsSeq (Oc.build (base + 2) base)
      (lsSeq [.setConst (base + 1) 1 1]
        (lsIfEq base (base + 1) (O₁.build base idxReg outReg) (O₂.build base idxReg outReg)))
  valid := fun base idxReg outReg hi ho => by
    let R := base + max (2 + Oc.scratch) (max O₁.scratch O₂.scratch)
    have hR1 : 1 ≤ R := by dsimp [R]; omega
    have hVc : LSBlockValid R 0 (Oc.build (base + 2) base) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
        (Oc.valid (base + 2) base (fun _ h => by cases h) (by omega))
    have hV1 : LSBlockValid R 0 (O₁.build base idxReg outReg) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0) (O₁.valid base idxReg outReg hi ho)
    have hV2 : LSBlockValid R 0 (O₂.build base idxReg outReg) :=
      lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0) (O₂.valid base idxReg outReg hi ho)
    exact lsBlockValid_seq hVc (lsBlockValid_seq (lsBlockValid_setConst (by omega))
      (lsBlockValid_ifEq (r := R) (base := 0) hR1 (by omega) (by omega) hV1 hV2))
  spec := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx => by
    let br := lsIfEq base (base + 1) (O₁.build base idxReg outReg) (O₂.build base idxReg outReg)
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hBc : lsRegBound Oc.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB
    have hB1 : lsRegBound O₁.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_trans (le_max_left _ _) (le_max_right _ _)) x.length) hB
    have hB2 : lsRegBound O₂.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (le_trans (le_max_right _ _) (le_max_right _ _)) x.length) hB
    have hB2ge : 2 ≤ B :=
      Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two Oc.minExp_pos x.length) hBc)
    obtain ⟨rg1, hs1, hvr1, hcond1, hpres1⟩ := Oc.spec (base + 2) base r B x P off regs
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (by omega) (by omega) hBc hvr (lsBlockAt_seq_left hAt)
      (by simp only [lsSeq_length, List.length_singleton] at hEx; omega)
    have hρEmpty : ρOf [] regs = fun _ => 0 := rfl
    rw [hρEmpty] at hcond1
    have hs2 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1)
      (lsBlockAt_seq_left (lsBlockAt_seq_right hAt))
      (by simp only [lsSeq_length, List.length_singleton] at hEx; omega)
    let rg2 := updateReg r B rg1 (base + 1) 1
    have hvr2 := validRegs_updateReg hB0 hvr1 (base + 1) 1
    have hAtIf : LSBlockAt P (off + (Oc.build (base + 2) base).length + 1) br := by
      simpa only [List.length_singleton] using lsBlockAt_seq_right (lsBlockAt_seq_right hAt)
    have hExIf : off + (Oc.build (base + 2) base).length + 1 + br.length < P.length := by
      dsimp only [br]; simp only [lsSeq_length, List.length_singleton] at hEx; omega
    have hb2 : rg2 base = rg1 base := updateReg_ne (by omega) rg1
    have ho2 : rg2 (base + 1) = 1 := by dsimp only [rg2]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2ge]
    have hidx2 : rg2 idxReg = regs idxReg := by
      dsimp only [rg2]; rw [updateReg_ne (by omega), hpres1 idxReg (by omega) (by omega)]
    have hlenAll : off + (lsSeq (Oc.build (base + 2) base) (lsSeq [.setConst (base + 1) 1 1] br)).length =
        off + (Oc.build (base + 2) base).length + 1 + br.length := by
      simp only [lsSeq_length, List.length_singleton]; omega
    cases hc : cFn x (fun _ => 0)
    · have hExSub : off + (Oc.build (base + 2) base).length + 1 + 1 +
          (O₁.build base idxReg outReg).length + 1 + (O₂.build base idxReg outReg).length < P.length := by
        dsimp only [br] at hExIf; rw [lsIfEq_length] at hExIf; omega
      obtain ⟨rg3, hs3, hvr3, hout3, hpres3⟩ := O₂.spec base idxReg outReg r B x P
        (off + (Oc.build (base + 2) base).length + 1 + 1 + (O₁.build base idxReg outReg).length + 1) rg2
        hi ho (by omega) hB2 hvr2 (lsBlockAt_if_else hAtIf) hExSub
      have hsIf : LSReaches P r B x (off + (Oc.build (base + 2) base).length + 1) rg2
          (off + (Oc.build (base + 2) base).length + 1 + br.length) rg3 :=
        lsReaches_ifEq hAtIf hExIf
          (fun heq => by rw [hb2, hcond1, hc, ho2] at heq; cases heq)
          (fun _ => by
            have hbl : off + (Oc.build (base + 2) base).length + 1 + br.length =
                off + (Oc.build (base + 2) base).length + 1 + 1 +
                  (O₁.build base idxReg outReg).length + 1 + (O₂.build base idxReg outReg).length := by
              dsimp only [br]; rw [lsIfEq_length]; omega
            rw [hbl]; exact hs3)
      refine ⟨rg3, hlenAll ▸ lsReaches_trans hs1 (lsReaches_trans hs2 hsIf), hvr3, ?_, fun j hj hne => ?_⟩
      · rw [hout3, hidx2]; simp
      · rw [hpres3 j hj hne]; dsimp only [rg2]; rw [updateReg_ne (by omega), hpres1 j (by omega) (by omega)]
    · have hExSub : off + (Oc.build (base + 2) base).length + 1 + 1 +
          (O₁.build base idxReg outReg).length < P.length := by
        dsimp only [br] at hExIf; rw [lsIfEq_length] at hExIf; omega
      obtain ⟨rg3, hs3, hvr3, hout3, hpres3⟩ := O₁.spec base idxReg outReg r B x P
        (off + (Oc.build (base + 2) base).length + 1 + 1) rg2
        hi ho (by omega) hB1 hvr2 (lsBlockAt_if_then hAtIf) hExSub
      have hsIf : LSReaches P r B x (off + (Oc.build (base + 2) base).length + 1) rg2
          (off + (Oc.build (base + 2) base).length + 1 + br.length) rg3 :=
        lsReaches_ifEq hAtIf hExIf (fun _ => hs3)
          (fun hne => by rw [hb2, hcond1, hc, ho2] at hne; exact absurd rfl hne)
      refine ⟨rg3, hlenAll ▸ lsReaches_trans hs1 (lsReaches_trans hs2 hsIf), hvr3, ?_, fun j hj hne => ?_⟩
      · rw [hout3, hidx2]; simp
      · rw [hpres3 j hj hne]; dsimp only [rg2]; rw [updateReg_ne (by omega), hpres1 j (by omega) (by omega)]

private def lsStrDefBitOracle (sEnv : List (Nat × Sigma LSWordOracle)) (F : SigmaB0StrDef) :
    LSWordOracle (fun x => F.eval (fun _ => 0) (lsStrEnvOf sEnv x)) :=
  let lenCalcRaw := compileNumTermLSClosed (lsLenEnvOf sEnv) F.lenTerm
  let lenCalc : LSNatOracle (fun x => (F.eval (fun _ => 0) (lsStrEnvOf sEnv x)).length) :=
    LSNatOracle.eq_fun (by
      funext x; rw [SigmaB0StrDef.eval_length, numTerm_eval_lsStrEnvOf]) lenCalcRaw
  let compiled := compileSigmaB0LS sEnv F.bitForm
  let lenExp := lenCalc.minExp
  let ref := compiled.1 [(F.bitVar, 0, lenExp)]
  { lenO := lenCalc
    bitO :=
      { scratch := 2 + max lenCalc.scratch ref.scratch
        minExp := max 1 (max lenCalc.minExp ref.minExp)
        build := fun base idxReg outReg =>
          let O := compiled.1 [(F.bitVar, base, lenExp)]
          lsSeq (lenCalc.build (base + 2) (base + 1))
            (lsSeq [.copy base idxReg 1]
              (lsIfLt base (base + 1) (O.build (base + 2) outReg) [.setConst outReg 0 1]))
        valid := fun base idxReg outReg hi ho => by
          let O := compiled.1 [(F.bitVar, base, lenExp)]
          have hShape := compiled.2 [(F.bitVar, base, lenExp)] [(F.bitVar, 0, lenExp)] rfl
          let R := base + (2 + max lenCalc.scratch ref.scratch)
          have hR1 : 1 ≤ R := by dsimp [R]; omega
          have hVl : LSBlockValid R 0 (lenCalc.build (base + 2) (base + 1)) :=
            lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0) (lenCalc.valid (base + 2) (base + 1) (by omega))
          have hVc : LSBlockValid R 0 [.copy base idxReg 1] := fun ins hins => by
            rcases List.mem_singleton.mp hins with rfl
            exact ⟨by simp [LSInstr.valid, R]; omega, rfl, rfl⟩
          have hVo : LSBlockValid R 0 (O.build (base + 2) outReg) := by
            refine lsBlockValid_mono ?_ (Nat.le_refl 0)
              (O.valid (base + 2) outReg (fun e he => by
                rcases List.mem_singleton.mp he with rfl; simp) (by omega))
            dsimp only [O, R, ref]; rw [← hShape.1]; omega
          exact lsBlockValid_seq hVl (lsBlockValid_seq hVc
            (lsBlockValid_ifLt (r := R) (base := 0) hR1 (by dsimp [R]; omega) (by dsimp [R]; omega)
              hVo (lsBlockValid_setConst (by dsimp [R]; omega))))
        spec := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx => by
          let O := compiled.1 [(F.bitVar, base, lenExp)]
          have hShape := compiled.2 [(F.bitVar, base, lenExp)] [(F.bitVar, 0, lenExp)] rfl
          let br := lsIfLt base (base + 1) (O.build (base + 2) outReg) [.setConst outReg 0 1]
          have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
          have hBlen : lsRegBound lenCalc.minExp x.length ≤ B :=
            Nat.le_trans (lsRegBound_mono (le_trans (le_max_left _ _) (le_max_right 1 _)) x.length) hB
          have hBo : lsRegBound O.minExp x.length ≤ B := by
            rw [hShape.2]
            exact Nat.le_trans (lsRegBound_mono (le_trans (le_max_right _ _) (le_max_right 1 _)) x.length) hB
          obtain ⟨rg1, hs1, hvr1, hlen1, hpres1⟩ := lenCalc.spec (base + 2) (base + 1) r B x P off regs
            (by omega) (by omega) hBlen hvr (lsBlockAt_seq_left hAt)
            (by simp only [lsSeq_length, List.length_singleton] at hEx; omega)
          have hidx1 : rg1 idxReg = regs idxReg := hpres1 idxReg (by omega) (by omega)
          have hs2 := lsReaches_copy (r := r) (B := B) (x := x) (regs := rg1)
            (lsBlockAt_seq_left (lsBlockAt_seq_right hAt))
            (by simp only [lsSeq_length, List.length_singleton] at hEx; omega)
          let rg2 := updateReg r B rg1 base (rg1 idxReg)
          have hvr2 := validRegs_updateReg hB0 hvr1 base (rg1 idxReg)
          have hAtIf : LSBlockAt P (off + (lenCalc.build (base + 2) (base + 1)).length + 1) br := by
            simpa only [List.length_singleton] using lsBlockAt_seq_right (lsBlockAt_seq_right hAt)
          have hExIf : off + (lenCalc.build (base + 2) (base + 1)).length + 1 + br.length < P.length := by
            dsimp only [br, O]; simp only [lsSeq_length, List.length_singleton] at hEx ⊢; omega
          have hidx2 : rg2 base = regs idxReg := by
            dsimp only [rg2]; rw [updateReg_same (by omega), hidx1, Nat.mod_eq_of_lt ((hvr idxReg).1 (by omega))]
          have hlen2 : rg2 (base + 1) = (F.eval (fun _ => 0) (lsStrEnvOf sEnv x)).length := by
            dsimp only [rg2]; rw [updateReg_ne (by omega), hlen1]
          have hlenAll : off + (lsSeq (lenCalc.build (base + 2) (base + 1))
              (lsSeq [.copy base idxReg 1] br)).length =
              off + (lenCalc.build (base + 2) (base + 1)).length + 1 + br.length := by
            simp only [lsSeq_length, List.length_singleton]; omega
          rcases Decidable.em (regs idxReg < (F.eval (fun _ => 0) (lsStrEnvOf sEnv x)).length) with hlt | hge
          · have hltTerm : regs idxReg < F.lenTerm.eval (fun _ => 0) (lsStrEnvOf sEnv x) := by
              rwa [SigmaB0StrDef.eval_length] at hlt
            have hRegBd2 : ∀ e ∈ [(F.bitVar, base, lenExp)], rg2 e.2.1 < lsRegBound e.2.2 x.length := by
              intro e he
              rcases List.mem_singleton.mp he with rfl
              dsimp only; rw [hidx2]
              exact Nat.lt_trans hlt (lenCalc.bound x)
            have hExSub : off + (lenCalc.build (base + 2) (base + 1)).length + 1 + 1 +
                (O.build (base + 2) outReg).length < P.length := by
              dsimp only [br] at hExIf; rw [lsIfLt_length, List.length_singleton] at hExIf; omega
            obtain ⟨rg3, hs3, hvr3, hout3, hpres3⟩ := O.spec (base + 2) outReg r B x P
              (off + (lenCalc.build (base + 2) (base + 1)).length + 1 + 1) rg2
              (fun e he => by rcases List.mem_singleton.mp he with rfl; simp)
              (fun e he => by rcases List.mem_singleton.mp he with rfl; dsimp only; omega)
              hRegBd2 (by omega) (by dsimp only [ref] at hr; rw [hShape.1]; omega) hBo hvr2
              (lsBlockAt_if_then hAtIf) hExSub
            have hρ2 : ρOf [(F.bitVar, base, lenExp)] rg2 = updateEnv (fun _ => 0) F.bitVar (regs idxReg) := by
              rw [ρOf_cons_eq (fun _ h => by cases h), hidx2]; rfl
            have hsIf : LSReaches P r B x (off + (lenCalc.build (base + 2) (base + 1)).length + 1) rg2
                (off + (lenCalc.build (base + 2) (base + 1)).length + 1 + br.length) rg3 :=
              lsReaches_ifLt hAtIf hExIf (fun _ => hs3)
                (fun hnot => absurd (by rw [hidx2, hlen2]; exact hlt) hnot)
            refine ⟨rg3, hlenAll ▸ lsReaches_trans hs1 (lsReaches_trans hs2 hsIf), hvr3, ?_, fun j hj hne => ?_⟩
            · rw [hout3, hρ2, SigmaB0StrDef.eval_lookup, decide_eq_true hltTerm, Bool.true_and]
            · rw [hpres3 j (by omega) hne]; dsimp only [rg2]
              rw [updateReg_ne (by omega), hpres1 j (by omega) (by omega)]
          · have hgeTerm : ¬(regs idxReg < F.lenTerm.eval (fun _ => 0) (lsStrEnvOf sEnv x)) := by
              rwa [SigmaB0StrDef.eval_length] at hge
            have hs3 : LSReaches P r B x (off + (lenCalc.build (base + 2) (base + 1)).length + 1) rg2
                (off + (lenCalc.build (base + 2) (base + 1)).length + 1 + br.length)
                (updateReg r B rg2 outReg 0) :=
              lsReaches_ifLt hAtIf hExIf
                (fun hlt' => absurd (by rwa [hidx2, hlen2] at hlt') hge)
                (fun _ => by
                  have hSet := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg2)
                    (lsBlockAt_if_else hAtIf) (by
                      dsimp only [br] at hExIf; rw [lsIfLt_length, List.length_singleton] at hExIf; omega)
                  have hSetLen : off + (lenCalc.build (base + 2) (base + 1)).length + 1 + br.length =
                      off + (lenCalc.build (base + 2) (base + 1)).length + 1 + 1 +
                        (O.build (base + 2) outReg).length + 1 + 1 := by
                    dsimp only [br]; rw [lsIfLt_length, List.length_singleton]; omega
                  rw [hSetLen]
                  simpa [Nat.add_assoc] using hSet)
            refine ⟨updateReg r B rg2 outReg 0, hlenAll ▸ lsReaches_trans hs1 (lsReaches_trans hs2 hs3),
              validRegs_updateReg hB0 hvr2 _ _, ?_, fun j hj hne => ?_⟩
            · rw [updateReg_same (by omega), Nat.zero_mod, SigmaB0StrDef.eval_lookup,
                decide_eq_false hgeTerm, Bool.false_and]; rfl
            · rw [updateReg_ne hne]; dsimp only [rg2]
              rw [updateReg_ne (by omega), hpres1 j (by omega) (by omega)] } }

private def lsEvalPathWordOracle {eFn : Word → Word} {aFn sFn : Word → Nat}
    (Oe : LSBitOracle (fun x _ k => OracleCircuit.lookup (eFn x) k))
    (Oa : LSNatOracle aFn) (Os : LSNatOracle sFn) :
    LSWordOracle (fun x => evalPath (eFn x) (aFn x) (sFn x)) where
  lenO := LSNatOracle.eq_fun (by
      funext x; rw [evalPath_length]; simp)
    (lsNatRegBinOp true (lsNatRegBinOp false (lsNatRegOfClosed [] Os) (lsNatRegConst [] 1))
      (lsNatRegOfClosed [] Oa)).toNatOracle
  bitO :=
    { scratch := 4 + max Oa.scratch (max Os.scratch (9 + Oe.scratch))
      minExp := max 1 (max Oe.minExp (max (Oa.minExp + Oa.minExp) (max Os.minExp 1 + 1)))
      build := fun base idxReg outReg =>
        lsSeq [.copy (base + 2) idxReg 1]
          (lsSeq (Oa.build (base + 4) base)
            (lsSeq (Os.build (base + 4) (base + 1))
              (lsSeq (lsEvalPathBlock Oe (base + 4) base (base + 1) (base + 2) (base + 3))
                [.copy outReg (base + 3) 1])))
      valid := fun base idxReg outReg hi ho => by
        let R := base + (4 + max Oa.scratch (max Os.scratch (9 + Oe.scratch)))
        have hVc : LSBlockValid R 0 [.copy (base + 2) idxReg 1] := fun ins hins => by
          rcases List.mem_singleton.mp hins with rfl
          exact ⟨by simp [LSInstr.valid, R]; omega, rfl, rfl⟩
        have hVa : LSBlockValid R 0 (Oa.build (base + 4) base) :=
          lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0) (Oa.valid (base + 4) base (by omega))
        have hVs : LSBlockValid R 0 (Os.build (base + 4) (base + 1)) :=
          lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0) (Os.valid (base + 4) (base + 1) (by omega))
        have hVp : LSBlockValid R 0 (lsEvalPathBlock Oe (base + 4) base (base + 1) (base + 2) (base + 3)) :=
          lsBlockValid_mono (by dsimp [R]; omega) (Nat.le_refl 0)
            (lsEvalPathBlock_valid Oe (by omega) (by omega) (by omega) (by omega))
        have hVout : LSBlockValid R 0 [.copy outReg (base + 3) 1] := fun ins hins => by
          rcases List.mem_singleton.mp hins with rfl
          exact ⟨by simp [LSInstr.valid, R]; omega, rfl, rfl⟩
        exact lsBlockValid_seq hVc (lsBlockValid_seq hVa (lsBlockValid_seq hVs (lsBlockValid_seq hVp hVout)))
      spec := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx => by
        have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
        have hB2 : 2 ≤ B :=
          Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two le_rfl x.length)
            (Nat.le_trans (lsRegBound_mono (le_max_left _ _) x.length) hB))
        have hBe : lsRegBound Oe.minExp x.length ≤ B :=
          Nat.le_trans (lsRegBound_mono (le_trans (le_max_left _ _) (le_max_right 1 _)) x.length) hB
        have hBaa : lsRegBound (Oa.minExp + Oa.minExp) x.length ≤ B :=
          Nat.le_trans (lsRegBound_mono (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right 1 _))) x.length) hB
        have hBa : lsRegBound Oa.minExp x.length ≤ B :=
          Nat.le_trans (lsRegBound_mono (by omega) x.length) hBaa
        have hBs1 : lsRegBound (max Os.minExp 1 + 1) x.length ≤ B :=
          Nat.le_trans (lsRegBound_mono (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right 1 _))) x.length) hB
        have hBs : lsRegBound Os.minExp x.length ≤ B :=
          Nat.le_trans (lsRegBound_mono (Nat.le_trans (le_max_left Os.minExp 1) (Nat.le_succ _)) x.length) hBs1
        have hs1 := lsReaches_copy (r := r) (B := B) (x := x) (regs := regs)
          (lsBlockAt_seq_left hAt) (by simp only [lsSeq_length, List.length_singleton] at hEx; omega)
        let rg1 := updateReg r B regs (base + 2) (regs idxReg)
        have hvr1 := validRegs_updateReg hB0 hvr (base + 2) (regs idxReg)
        obtain ⟨rg2, hs2, hvr2, ha2, hpres2⟩ := Oa.spec (base + 4) base r B x P (off + 1) rg1
          (by omega) (by omega) hBa hvr1 (lsBlockAt_seq_left (lsBlockAt_seq_right hAt))
          (by simp only [lsSeq_length, List.length_singleton] at hEx; omega)
        obtain ⟨rg3, hs3, hvr3, hs3_val, hpres3⟩ := Os.spec (base + 4) (base + 1) r B x P
          (off + 1 + (Oa.build (base + 4) base).length) rg2
          (by omega) (by omega) hBs hvr2 (lsBlockAt_seq_left (lsBlockAt_seq_right (lsBlockAt_seq_right hAt)))
          (by simp only [lsSeq_length, List.length_singleton] at hEx; omega)
        have ha3 : rg3 base = aFn x := by rw [hpres3 base (by omega) (by omega), ha2]
        have hidx3 : rg3 (base + 2) = regs idxReg := by
          rw [hpres3 (base + 2) (by omega) (by omega), hpres2 (base + 2) (by omega) (by omega)]
          dsimp only [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt ((hvr idxReg).1 (by omega))]
        have hAa : rg3 base * rg3 base < B := by
          rw [ha3]
          exact Nat.lt_of_lt_of_le (lsRegBound_mul_lt _ _ (Oa.bound x) (Oa.bound x)) hBaa
        have hS1 : rg3 (base + 1) + 1 < B := by
          rw [hs3_val]
          have h1lt : 1 < lsRegBound 1 x.length := by
            have := lsRegBound_ge_add_two le_rfl x.length; omega
          exact Nat.lt_of_lt_of_le (lsRegBound_add_lt _ _ (Os.bound x) h1lt) hBs1
        have hAtPath := lsBlockAt_seq_left (lsBlockAt_seq_right (lsBlockAt_seq_right (lsBlockAt_seq_right hAt)))
        have hExPath : off + 1 + (Oa.build (base + 4) base).length +
            (Os.build (base + 4) (base + 1)).length +
            (lsEvalPathBlock Oe (base + 4) base (base + 1) (base + 2) (base + 3)).length < P.length := by
          simp only [lsSeq_length, List.length_singleton] at hEx; omega
        obtain ⟨rg4, hs4, hvr4, hout4, hpres4⟩ := lsEvalPathBlock_spec Oe
          (base := base + 4) (regA := base) (regS := base + 1) (regIdx := base + 2) (outReg := base + 3)
          (r := r) (B := B) (x := x) (e := eFn x)
          (P := P) (off := off + 1 + (Oa.build (base + 4) base).length + (Os.build (base + 4) (base + 1)).length)
          (regs := rg3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) hBe hB2 hAa hS1 hvr3 (fun _ _ _ _ => rfl)
          (by simpa only [lsSeq_length, List.length_singleton, Nat.add_assoc] using hAtPath)
          (by simpa only [lsSeq_length, List.length_singleton, Nat.add_assoc] using hExPath)
        have hAtOut : LSBlockAt P
            (off + 1 + (Oa.build (base + 4) base).length + (Os.build (base + 4) (base + 1)).length +
              (lsEvalPathBlock Oe (base + 4) base (base + 1) (base + 2) (base + 3)).length)
            [.copy outReg (base + 3) 1] := by
          simpa only [lsSeq_length, List.length_singleton, Nat.add_assoc] using
            lsBlockAt_seq_right (lsBlockAt_seq_right (lsBlockAt_seq_right (lsBlockAt_seq_right hAt)))
        have hExOut : off + 1 + (Oa.build (base + 4) base).length + (Os.build (base + 4) (base + 1)).length +
            (lsEvalPathBlock Oe (base + 4) base (base + 1) (base + 2) (base + 3)).length + 1 < P.length := by
          simp only [lsSeq_length, List.length_singleton] at hEx; omega
        have hs5 := lsReaches_copy (r := r) (B := B) (x := x) (regs := rg4) hAtOut hExOut
        let rg5 := updateReg r B rg4 outReg (rg4 (base + 3))
        have hvr5 := validRegs_updateReg hB0 hvr4 outReg (rg4 (base + 3))
        have hlenAll : off + (lsSeq [.copy (base + 2) idxReg 1] (lsSeq (Oa.build (base + 4) base)
            (lsSeq (Os.build (base + 4) (base + 1))
              (lsSeq (lsEvalPathBlock Oe (base + 4) base (base + 1) (base + 2) (base + 3))
                [.copy outReg (base + 3) 1])))).length =
            off + 1 + (Oa.build (base + 4) base).length + (Os.build (base + 4) (base + 1)).length +
              (lsEvalPathBlock Oe (base + 4) base (base + 1) (base + 2) (base + 3)).length + 1 := by
          simp only [lsSeq_length, List.length_singleton]; omega
        refine ⟨rg5, hlenAll ▸ lsReaches_trans hs1 (lsReaches_trans hs2 (lsReaches_trans hs3
          (lsReaches_trans hs4 hs5))), hvr5, ?_, fun j hj hne => ?_⟩
        · dsimp only [rg5]
          rw [updateReg_same (by omega), Nat.mod_eq_of_lt ((hvr4 (base + 3)).1 (by omega)), hout4,
            ha3, hs3_val, hidx3]
        · dsimp only [rg5]
          rw [updateReg_ne hne, hpres4 j (by omega) (by omega), hpres3 j (by omega) (by omega),
            hpres2 j (by omega) (by omega)]
          dsimp only [rg1]; rw [updateReg_ne (by omega)] }

/-- Compiles any witness DAG `w : SOWitCN .vl` over string-oracle environment `sEnv` into a
paired deterministic log-space `LSWordOracle` computing `w.eval (fun _ => 0) (lsStrEnvOf sEnv x)`. -/
def compileSOWitLS (sEnv : List (Nat × Sigma LSWordOracle)) :
    (w : SOWitCN .vl) → LSWordOracle (fun x => w.eval (fun _ => 0) (lsStrEnvOf sEnv x))
  | .constFalse t =>
      { lenO := LSNatOracle.eq_fun (by
            funext x; dsimp only [SOWitCN.eval]; rw [List.length_replicate, numTerm_eval_lsStrEnvOf])
          (compileNumTermLSClosed (lsLenEnvOf sEnv) t)
        bitO := LSBitOracle.eq_fun (by
            funext x _ idx; dsimp only [SOWitCN.eval]; rw [lookup_replicate_false])
          lsFalseOracle }
  | .strVarClamp Z t =>
      let Oz := lookupLSWordOracle sEnv Z
      let Ot : LSNatOracle (fun x => t.eval (fun _ => 0) (lsStrEnvOf sEnv x)) :=
        LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_lsStrEnvOf])
          (compileNumTermLSClosed (lsLenEnvOf sEnv) t)
      { lenO := LSNatOracle.eq_fun (by
            funext x; dsimp only [SOWitCN.eval]; rw [padToLen_length]) Ot
        bitO := LSBitOracle.eq_fun (by funext x _ idx; rfl) (lsBitOraclePad Oz.bitO Ot) }
  | .strDef F =>
      lsStrDefBitOracle sEnv F
  | .ite cond t w₁ w₂ =>
      let Oc := (compileSigmaB0LS sEnv cond).1 []
      let O₁ := compileSOWitLS sEnv w₁
      let O₂ := compileSOWitLS sEnv w₂
      let Ot : LSNatOracle (fun x => t.eval (fun _ => 0) (lsStrEnvOf sEnv x)) :=
        LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_lsStrEnvOf])
          (compileNumTermLSClosed (lsLenEnvOf sEnv) t)
      { lenO := LSNatOracle.eq_fun (by
            funext x; dsimp only [SOWitCN.eval]; rw [padToLen_length]) Ot
        bitO := lsBitOraclePad (lsBitOracleIte Oc O₁.bitO O₂.bitO) Ot }
  | .iteSat Y cand φ t w₁ w₂ =>
      let Ocand := compileSOWitLS sEnv cand
      let sEnv' := (Y, ⟨fun x => cand.eval (fun _ => 0) (lsStrEnvOf sEnv x), Ocand⟩) :: sEnv
      let Oc := LSBoolRegOracle.eq_fun (by
          funext x ρ; rw [lsStrEnvOf_cons]) ((compileSigmaB0LS sEnv' φ).1 [])
      let O₁ := compileSOWitLS sEnv w₁
      let O₂ := compileSOWitLS sEnv w₂
      let Ot : LSNatOracle (fun x => t.eval (fun _ => 0) (lsStrEnvOf sEnv x)) :=
        LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_lsStrEnvOf])
          (compileNumTermLSClosed (lsLenEnvOf sEnv) t)
      { lenO := LSNatOracle.eq_fun (by
            funext x; dsimp only [SOWitCN.eval]; rw [padToLen_length]) Ot
        bitO := lsBitOraclePad (lsBitOracleIte Oc O₁.bitO O₂.bitO) Ot }
  | .letStr Z t hZt g body =>
      let Og := compileSOWitLS sEnv g
      let sEnv' := (Z, ⟨fun x => g.eval (fun _ => 0) (lsStrEnvOf sEnv x), Og⟩) :: sEnv
      let Ob : LSWordOracle (fun x => body.eval (fun _ => 0)
            (updateEnv (lsStrEnvOf sEnv x) Z (g.eval (fun _ => 0) (lsStrEnvOf sEnv x)))) :=
        LSWordOracle.eq_fun (by funext x; rw [lsStrEnvOf_cons]) (compileSOWitLS sEnv' body)
      let Ot : LSNatOracle (fun x => t.eval (fun _ => 0) (lsStrEnvOf sEnv x)) :=
        LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_lsStrEnvOf])
          (compileNumTermLSClosed (lsLenEnvOf sEnv) t)
      { lenO := LSNatOracle.eq_fun (by
            funext x; dsimp only [SOWitCN.eval]; rw [padToLen_length]) Ot
        bitO := lsBitOraclePad Ob.bitO Ot }
  | .numOnes hT _ _ _ => by cases hT
  | .bfv hT _ => by cases hT
  | .path _ E aTerm sTerm =>
      let Oe := lookupLSWordOracle sEnv E
      let Oa : LSNatOracle (fun x => aTerm.eval (fun _ => 0) (lsStrEnvOf sEnv x)) :=
        LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_lsStrEnvOf])
          (compileNumTermLSClosed (lsLenEnvOf sEnv) aTerm)
      let Os : LSNatOracle (fun x => sTerm.eval (fun _ => 0) (lsStrEnvOf sEnv x)) :=
        LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_lsStrEnvOf])
          (compileNumTermLSClosed (lsLenEnvOf sEnv) sTerm)
      lsEvalPathWordOracle Oe.bitO Oa Os
  | .conn hT _ _ _ => by cases hT
  | .matPow hT _ _ _ => by cases hT
  | .iterHead hT _ _ _ _ _ _ _ _ => by cases hT
  | .iterTail hT _ _ _ _ _ _ _ _ _ _ _ => by cases hT

/-- Length polynomial function `(n ↦ t.evalLen 0 (singleLen n))` associated with any closed `NumTerm`. -/
def closedNumTermLenFn (t : NumTerm) (n : Nat) : Nat :=
  t.evalLen (fun _ => 0) (singleLen n)

private theorem lsHaltsWith_of_encodeCfg_zero {M : LSMachine} {x : Word} {b : Bool} (B r : Nat)
    (h : lsHaltsWithFrom M x (encodeCfg B r 0 zeroRegs) b) : lsHaltsWith M x b := by
  dsimp only [lsHaltsWith]; rwa [encodeCfg_zero B r] at h

private theorem lsHaltsWithFrom_of_reg0Init {M : LSMachine} {x : Word} {B r i : Nat} {b : Bool}
    (hr : 1 ≤ r) (hi : i < B)
    (h : lsHaltsWithFrom M x (encodeCfg B r 0 (reg0Init i)) b) : lsHaltsWithFrom M x i b := by
  rwa [encodeCfg_reg0Init hr hi] at h

/-- Any closed `LSWordOracle` whose word lengths match `lenFn |x|` witnesses `LogSpaceWitnessable`. -/
theorem lsWordOracle_to_logSpaceWitnessable {G : Word → Word} {lenFn : Nat → Nat}
    (O : LSWordOracle G) (hLen : ∀ x : Word, (G x).length = lenFn x.length) :
    LogSpaceWitnessable G lenFn := by
  refine ⟨hLen, lsBlockToMachine (2 + O.bitO.scratch) (max 1 (max O.lenO.minExp O.bitO.minExp)) 1 0
      (O.bitO.build 2 0 1), ?_, by dsimp [lsBlockToMachine]; omega, ?_, ?_⟩
  · exact lsBlockToMachine_wf (le_max_left _ _) (by omega) (by omega)
      (lsBlockValid_mono (by omega) (Nat.le_refl 0) (O.bitO.valid 2 0 1 (by omega) (by omega)))
  · intro n
    have hbd := O.lenO.bound (List.replicate n false)
    rw [hLen, List.length_replicate] at hbd
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le hbd
      (lsRegBound_mono (le_trans (le_max_left _ _) (le_max_right 1 _)) n))
  · intro x i hi
    let r := 2 + O.bitO.scratch
    let k := max 1 (max O.lenO.minExp O.bitO.minExp)
    let B := lsRegBound k x.length
    have hB_orc : lsRegBound O.bitO.minExp x.length ≤ B :=
      lsRegBound_mono (le_trans (le_max_right _ _) (le_max_right 1 _)) x.length
    have hB_len : lsRegBound O.lenO.minExp x.length ≤ B :=
      lsRegBound_mono (le_trans (le_max_left _ _) (le_max_right 1 _)) x.length
    have hiB : i < B := by
      have hlen := O.lenO.bound x
      rw [hLen] at hlen
      exact Nat.lt_of_lt_of_le (Nat.lt_trans hi hlen) hB_len
    have hvr0 : ValidRegs B r (reg0Init i) := validRegs_reg0Init (by dsimp [r]; omega) hiB
    obtain ⟨rg1, hs1, _, hout1, _⟩ := O.bitO.spec 2 0 1 r B x
      (lsBlockToMachine r k 1 0 (O.bitO.build 2 0 1)).prog 0 (reg0Init i)
      (by omega) (by omega) (by omega) hB_orc hvr0 (lsBlockAt_toMachine r k 1 0 (O.bitO.build 2 0 1))
      (by simp [lsBlockToMachine])
    exact lsHaltsWithFrom_of_reg0Init (by dsimp [r]; omega) hiB
      (lsBlockToMachine_halts (le_max_left _ _) (by dsimp [r]; omega) (by dsimp [r]; omega)
        (by decide) (lsBlockValid_mono (by dsimp [r]; omega) (Nat.le_refl 0)
          (O.bitO.valid 2 0 1 (by omega) (by omega)))
        x hvr0 (OracleCircuit.lookup (G x) i) (by simpa [lsBlockToMachine] using hs1)
        (by simpa [reg0Init] using hout1))

/-- Lookup at any `LSNatOracle`-computable position of an `LSWordOracle` yields a language in `L`. -/
theorem lsWordOracle_lookup_inL {G : Word → Word} {idxFn : Word → Nat}
    (OG : LSWordOracle G) (Oidx : LSNatOracle idxFn)
    {L : Word → Bool} (hL : ∀ x : Word, OracleCircuit.lookup (G x) (idxFn x) = L x) :
    InL L := by
  let Obool : LSBoolRegOracle [] (fun x _ => OracleCircuit.lookup (G x) (idxFn x)) :=
    lsBoolRegMem (lsNatRegOfClosed [] Oidx) OG.bitO
  let r := 2 + Obool.scratch
  let k := max 1 Obool.minExp
  let blk := Obool.build 2 0
  have hVb : LSBlockValid r 0 blk :=
    lsBlockValid_mono (by dsimp [r]; omega) (Nat.le_refl 0)
      (Obool.valid 2 0 (fun _ h => by cases h) (by omega))
  refine ⟨lsBlockToMachine r k 0 1 blk, lsBlockToMachine_wf (le_max_left _ _) (by dsimp [r]; omega)
    (by dsimp [r]; omega) hVb, fun x => ?_⟩
  let B := lsRegBound k x.length
  have hB0 : 0 < B := lsRegBound_pos k x.length
  have hB_bool : lsRegBound Obool.minExp x.length ≤ B :=
    lsRegBound_mono (le_max_right 1 _) x.length
  have hvr0 : ValidRegs B r zeroRegs := validRegs_zeroRegs hB0
  obtain ⟨rg1, hs1, _, hout1, _⟩ := Obool.spec 2 0 r B x
    (lsBlockToMachine r k 0 1 blk).prog 0 zeroRegs
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (by omega) (by dsimp [r]; omega) hB_bool hvr0 (lsBlockAt_toMachine r k 0 1 blk)
    (by simp [lsBlockToMachine, blk])
  exact lsHaltsWith_of_encodeCfg_zero B r
    (lsBlockToMachine_halts (le_max_left _ _) (by dsimp [r]; omega) (by dsimp [r]; omega)
      (by decide) hVb x hvr0 (L x) (by simpa [blk] using hs1) (by simpa [hL x] using hout1))

/-- **Witnessing Theorem for `VL`:** Every witness DAG `w : SOWitCN .vl` evaluates over
`singleStr x` to a `LogSpaceWitnessable` string function of length `closedNumTermLenFn w.lenTerm |x|`. -/
theorem vl_witnessing_in_L (w : SOWitCN .vl) :
    LogSpaceWitnessable (fun x => w.eval (fun _ => 0) (singleStr x))
      (closedNumTermLenFn w.lenTerm) := by
  have Ow := LSWordOracle.eq_fun (by funext x; rfl) (compileSOWitLS [] w)
  exact lsWordOracle_to_logSpaceWitnessable Ow fun x => by
    rw [SOWitCN.eval_length, NumTerm.eval, singleStr_len]; rfl

/-- **`VL → L` Soundness Theorem:** Every language `Σ^B_1`-provably defined in `VL` lies in `InL`. -/
theorem vl_defines_to_inL {L : Word → Bool} (hdef : ProvablyDefinesLangCN .vl L) : InL L := by
  obtain ⟨lenTerm, outTerm, φ, _, _, _, _, ⟨π⟩, hcorr⟩ := hdef
  obtain ⟨W, hW⟩ := extractSOWitnessCN π
  rcases W with ⟨⟨w, hwlen⟩, _⟩
  have hsatW : ∀ x : Word,
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (w.eval (fun _ => 0) (singleStr x))) φ =
        true := fun x => by
    have hsat := hW (fun _ => 0) (singleStr x) (fun _ h => by cases h) (fun _ h => by cases h)
    dsimp only [satSOWitListCN] at hsat
    exact hsat.resolve_right False.elim
  have hL : ∀ x : Word,
      OracleCircuit.lookup (w.eval (fun _ => 0) (singleStr x))
        (outTerm.eval (fun _ => 0) (singleStr x)) = L x := fun x =>
    hcorr x (w.eval (fun _ => 0) (singleStr x))
      (by rw [SOWitCN.eval_length, hwlen]) (hsatW x)
  have Ow := LSWordOracle.eq_fun (by funext x; rfl) (compileSOWitLS [] w)
  have Oout := LSNatOracle.eq_fun (by funext x; rw [← numTerm_eval_lsStrEnvOf])
    (compileNumTermLSClosed (lsLenEnvOf []) outTerm)
  exact lsWordOracle_lookup_inL Ow Oout hL

end PNP.VLVNLSecondOrder

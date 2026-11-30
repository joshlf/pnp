/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0ToTC0FregeCore

/-!
# Cook–Nguyen (2010) Chapter IX: Exact `VTC⁰ → TC⁰`-Frege (`PKT`) Propositional Translation

This module completes the constructive propositional translation from Cook and Nguyen's
counting bounded-arithmetic theory `VTC⁰ = V⁰ + NUMONES` (`SecondOrderProof .vtc0`) into
constant-depth, polynomial-size threshold Frege (`PKT`) derivations (`PKTDerivation`), building
directly atop the multi-string `PKT` translation infrastructure, propositional combinators,
string-substitution congruence, and constant-depth `NUMONES` proof of
`PNP.VTC0ToTC0FregeCore`.

## Main Results

1. **Multi-String `V⁰` & `V0ExtProof` Compilation into `PKT` (`Section 1`):**
   - `compileV0ToPKT` and `compileV0ExtToPKT`: every `V0Proof Γ Δ` and `V0ExtProof Γ Δ`
     compiles into constant-depth `D + d₀`, polynomial-size `B ^ eP * S`, polynomial-step
     `B ^ eK` `PKTDerives` derivations under any polynomially bounded multi-string `PKT`
     environment `E`.
2. **Simultaneous Witness Extraction & `VTC0Proof` Compilation (`Section 2`):**
   - `PKTWitList`, `pktTranslateS1List`, `PKTWitOk`, and `PKTWitList.ite` manage constant-depth
     `PKTFormula` string witnesses across every `Σ^B_1` succedent formula in `VTC0Proof L Γ Δ`.
   - `compileVTC0Proof`: structural induction over `VTC0Proof L Γ Δ` covering `ofV0`,
     `ofV0Ext`, `lenAx`, all structural rules (with `pktIteList` witness merging for `contrR`,
     `cutSigmaB0`, and `cutSigmaB1`), `exStrR` (via `pkt_substStr_imp`), `exStrRename`,
     `comp` (via `pkt_iff_refl`), and `numOnesAx` (via `pkt_derives_numOnesForm`).
3. **Main Theorem 1 & Lower-Bound Transfer (`Section 3`):**
   - **`vtc0_proof_translates_to_poly_pkt_env`** and **`vtc0_proof_translates_to_poly_pkt`**:
     every `π : VTC0Proof L Γ (Δ.map .s0)` compiles constructively into explicit constant-depth
     `d`, polynomial-size `(n + 2) ^ k` `PKT` derivations of `⟦Γ ⇒ Δ⟧_n`.
   - **`tc0_frege_superpoly_lb_implies_vtc0_unprovable`** and
     **`tc0_frege_cnf_superpoly_lb_implies_vtc0_unprovable`**: any `Σ^B_0` or CNF tautology
     family requiring superpolynomial constant-depth `PKT` refutations is unprovable in `VTC⁰`.
-/

namespace PNP.VTC0ToTC0FregeTranslation

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.TC0Frege
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

local macro "vpkt_depth" : tactic =>
  `(tactic| ((try simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth,
      PKTFormula.maxDepth_append, PKTFormula.imp, PKTFormula.iff, pktIte,
      depth_exFormula] at *); omega))

local macro "vpkt_size" : tactic =>
  `(tactic| ((try simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize,
      PKTFormula.sumSize_append, PKTFormula.imp, PKTFormula.iff, pktIte,
      size_exFormula] at *); omega))

private theorem pow3_ge_8 {B : Nat} (hB : 2 ≤ B) : 8 ≤ B ^ 3 :=
  Nat.pow_le_pow_left hB 3

private theorem pow4_ge_16 {B : Nat} (hB : 2 ≤ B) : 16 ≤ B ^ 4 :=
  Nat.pow_le_pow_left hB 4

/-! ## Section 1: Multi-String `PKT` Compilation of `V0Proof` and `V0ExtProof` -/

private theorem pkt_constFalse_mem {N d w : Nat} {Γ Δ : List (PKTFormula N)}
    (hmem : .const false ∈ Γ) (hd : (⟨Γ, Δ⟩ : PKTSequent N).depth ≤ d)
    (hw : (⟨Γ, Δ⟩ : PKTSequent N).size ≤ w) :
    PKTDerives ([] : CNF N) [] d w ⟨Γ, Δ⟩ 3 :=
  (PKTDerives.constFalseL hmem hd hw).steps_le (by omega)

private theorem pkt_constTrue_mem {N d w : Nat} {Γ Δ : List (PKTFormula N)}
    (hmem : .const true ∈ Δ) (hd : (⟨Γ, Δ⟩ : PKTSequent N).depth ≤ d)
    (hw : (⟨Γ, Δ⟩ : PKTSequent N).size ≤ w) :
    PKTDerives ([] : CNF N) [] d w ⟨Γ, Δ⟩ 3 :=
  (PKTDerives.constTrueR hmem hd hw).steps_le (by omega)

private theorem pktTranslate_arithAtom {N : Nat} (ρ : Nat → Nat) (E : Nat → List (PKTFormula N))
    (φ : SigmaB0Form) (ha : φ.isArithAtom = true) :
    pktTranslate ρ E φ = .const (satArithAtom ρ (fun U => (E U).length) φ) := by
  cases φ <;> simp [SigmaB0Form.isArithAtom] at ha <;> rfl

private theorem list_all_eq_false_exists {α : Type} (p : α → Bool) :
    ∀ l : List α, l.all p = false → ∃ a ∈ l, p a = false
  | [], h => by simp at h
  | a :: l, h => by
      simp only [List.all_cons, Bool.and_eq_false_iff] at h
      rcases h with ha | hl
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨b, hb, hbp⟩ := list_all_eq_false_exists p l hl
        exact ⟨b, List.mem_cons_of_mem _ hb, hbp⟩

private theorem pkt_basicArith_helper {Γ Δ : List SigmaB0Form}
    (hatoms : ∀ φ ∈ Γ ++ Δ, φ.isArithAtom = true)
    (hvalid : ∀ ρ L : Nat → Nat,
      (∀ γ ∈ Γ, satArithAtom ρ L γ = true) → ∃ δ ∈ Δ, satArithAtom ρ L δ = true) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S)
          (pktSequent ρ E Γ Δ) (B ^ eK) := by
  let eP := max (pktListSizeExp Γ) (pktListSizeExp Δ) + 4
  let d₀ := max (pktListQDepth Γ) (pktListQDepth Δ)
  refine ⟨d₀, eP, 4, fun N B D S hB hS ρ E hρ hE => ?_⟩
  have hdp : (pktSequent ρ E Γ Δ).depth ≤ D + d₀ := by
    have h1 := maxDepth_map_pktTranslate_le hE ρ Γ
    have h2 := maxDepth_map_pktTranslate_le hE ρ Δ
    dsimp only [pktSequent, PKTSequent.depth, d₀]; omega
  have hsz : (pktSequent ρ E Γ Δ).size ≤ B ^ eP * S := by
    have h1 := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Γ
    have h2 := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Δ
    let eM := max (pktListSizeExp Γ) (pktListSizeExp Δ)
    have h1m : B ^ pktListSizeExp Γ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
    have h2m : B ^ pktListSizeExp Δ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
    have hpos : 1 ≤ B ^ eM * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
    have hfin : 16 * (B ^ eM * S) ≤ B ^ eP * S := by
      calc 16 * (B ^ eM * S) ≤ B ^ 4 * (B ^ eM * S) := Nat.mul_le_mul_right _ h16
        _ = B ^ eP * S := by dsimp only [eP, eM]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 4), ← Nat.pow_add]
    dsimp only [pktSequent, PKTSequent.size]; omega
  have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
  cases hall : Γ.all (fun γ => satArithAtom ρ (fun U => (E U).length) γ) with
  | false =>
      obtain ⟨γ, hγ, hγf⟩ := list_all_eq_false_exists _ Γ hall
      have hmem : .const false ∈ (pktSequent ρ E Γ Δ).lhs := by
        dsimp only [pktSequent]
        have heq := pktTranslate_arithAtom ρ E γ (hatoms γ (List.mem_append_left _ hγ))
        rw [hγf] at heq
        exact List.mem_map.mpr ⟨γ, hγ, heq⟩
      exact (pkt_constFalse_mem hmem hdp hsz).steps_le (by omega)
  | true =>
      obtain ⟨δ, hδ, hδt⟩ := hvalid ρ (fun U => (E U).length) (List.all_eq_true.mp hall)
      have hmem : .const true ∈ (pktSequent ρ E Γ Δ).rhs := by
        dsimp only [pktSequent]
        have heq := pktTranslate_arithAtom ρ E δ (hatoms δ (List.mem_append_right _ hδ))
        rw [hδt] at heq
        exact List.mem_map.mpr ⟨δ, hδ, heq⟩
      exact (pkt_constTrue_mem hmem hdp hsz).steps_le (by omega)

private theorem pkt_const_le_iff {N d w : Nat} (b0 c0 e0 : Bool) (hrel : b0 = (c0 || e0))
    (hd : 3 ≤ d) (hw : 64 ≤ w) :
    PKTDerives ([] : CNF N) [] d w
      ⟨[], [(PKTFormula.const b0).iff (.orList [.const c0, .const e0])]⟩ 20 := by
  have hdecL : PKTDecides ([] : CNF N) [] d w [] (.const b0) b0 2 := by
    dsimp only [PKTDecides]
    cases b0
    · exact PKTDerives.constFalseL List.mem_cons_self (by vpkt_depth) (by vpkt_size)
    · exact PKTDerives.constTrueR List.mem_cons_self (by vpkt_depth) (by vpkt_size)
  have hdecR : PKTDecides ([] : CNF N) [] d w [] (.orList [.const c0, .const e0]) (c0 || e0) 5 := by
    dsimp only [PKTDecides]
    cases c0 <;> cases e0
    · have h1 : PKTDerives ([] : CNF N) [] d w ⟨[.const false], []⟩ 2 :=
        PKTDerives.constFalseL List.mem_cons_self (by vpkt_depth) (by vpkt_size)
      exact (pkt_orL2 h1 h1 (by vpkt_depth) (by vpkt_size)).steps_le (by omega)
    · have h1 : PKTDerives ([] : CNF N) [] d w ⟨[], [.const true]⟩ 2 :=
        PKTDerives.constTrueR List.mem_cons_self (by vpkt_depth) (by vpkt_size)
      exact (PKTDerives.orR 1 [.const false, .const true] (by simp) h1
        (by vpkt_depth) (by vpkt_size)).steps_le (by omega)
    · have h1 : PKTDerives ([] : CNF N) [] d w ⟨[], [.const true]⟩ 2 :=
        PKTDerives.constTrueR List.mem_cons_self (by vpkt_depth) (by vpkt_size)
      exact (PKTDerives.orR 0 [.const true, .const false] (by simp) h1
        (by vpkt_depth) (by vpkt_size)).steps_le (by omega)
    · have h1 : PKTDerives ([] : CNF N) [] d w ⟨[], [.const true]⟩ 2 :=
        PKTDerives.constTrueR List.mem_cons_self (by vpkt_depth) (by vpkt_size)
      exact (PKTDerives.orR 0 [.const true, .const true] (by simp) h1
        (by vpkt_depth) (by vpkt_size)).steps_le (by omega)
  rw [← hrel] at hdecR
  exact (pkt_iff_of_decides hdecL hdecR (by vpkt_depth) (by vpkt_size)).steps_le (by omega)

private theorem pkt_basicMemLtLen_helper (t : NumTerm) (X : Nat) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S)
          (pktSequent ρ E [.mem t X] [.lt t (.len X)]) (B ^ eK) := by
  refine ⟨0, 3, 2, fun N B D S hB hS ρ E _ hE => ?_⟩
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  have hmem_b : ((E X).getD (t.evalLen ρ (fun U => (E U).length)) (.const false)).depth ≤ D ∧
      ((E X).getD (t.evalLen ρ (fun U => (E U).length)) (.const false)).size ≤ S := by
    by_cases hk : t.evalLen ρ (fun U => (E U).length) < (E X).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact hE.2 X _ (List.getElem_mem hk)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact ⟨Nat.zero_le D, hS⟩
  have hdp : (pktSequent ρ E [.mem t X] [.lt t (.len X)]).depth ≤ D + 0 := by
    dsimp only [pktSequent, pktTranslate, PKTSequent.depth, PKTFormula.depth.maxDepth,
      PKTFormula.depth, List.map]
    omega
  have hsz : (pktSequent ρ E [.mem t X] [.lt t (.len X)]).size ≤ B ^ 3 * S := by
    have h8S : 8 * S ≤ B ^ 3 * S := Nat.mul_le_mul_right S h8
    dsimp only [pktSequent, pktTranslate, PKTSequent.size, PKTFormula.size.sumSize,
      PKTFormula.size, List.map]
    omega
  by_cases hk : t.evalLen ρ (fun U => (E U).length) < (E X).length
  · have hmem : .const true ∈ (pktSequent ρ E [.mem t X] [.lt t (.len X)]).rhs := by
      dsimp only [pktSequent, pktTranslate, NumTerm.evalLen, List.map]
      simp [hk]
    exact (pkt_constTrue_mem hmem hdp hsz).steps_le (by omega)
  · have hmem : .const false ∈ (pktSequent ρ E [.mem t X] [.lt t (.len X)]).lhs := by
      dsimp only [pktSequent, pktTranslate, List.map]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact List.mem_cons_self
    exact (pkt_constFalse_mem hmem hdp hsz).steps_le (by omega)

private theorem pkt_basicMemCong_helper (t₁ t₂ : NumTerm) (X : Nat) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S)
          (pktSequent ρ E [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]) (B ^ eK) := by
  refine ⟨0, 3, 2, fun N B D S hB hS ρ E _ hE => ?_⟩
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  have hget_b : ∀ k, ((E X).getD k (.const false)).depth ≤ D ∧
      ((E X).getD k (.const false)).size ≤ S := fun k => by
    by_cases hk : k < (E X).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact hE.2 X _ (List.getElem_mem hk)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact ⟨Nat.zero_le D, hS⟩
  have hb1 := hget_b (t₁.evalLen ρ (fun U => (E U).length))
  have hb2 := hget_b (t₂.evalLen ρ (fun U => (E U).length))
  have hdp : (pktSequent ρ E [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]).depth ≤ D + 0 := by
    dsimp only [pktSequent, pktTranslate, PKTSequent.depth, PKTFormula.depth.maxDepth,
      PKTFormula.depth, List.map]; omega
  have hsz : (pktSequent ρ E [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]).size ≤ B ^ 3 * S := by
    have h8S : 8 * S ≤ B ^ 3 * S := Nat.mul_le_mul_right S h8
    dsimp only [pktSequent, pktTranslate, PKTSequent.size, PKTFormula.size.sumSize,
      PKTFormula.size, List.map]; omega
  by_cases heq : t₁.evalLen ρ (fun U => (E U).length) = t₂.evalLen ρ (fun U => (E U).length)
  · have hmem_eq : pktTranslate ρ E (.mem t₁ X) = pktTranslate ρ E (.mem t₂ X) := by
      dsimp only [pktTranslate]; rw [heq]
    have hax : PKTDerives ([] : CNF N) [] (D + 0) (B ^ 3 * S)
        ⟨[pktTranslate ρ E (.mem t₂ X)], [pktTranslate ρ E (.mem t₂ X)]⟩ 1 :=
      PKTDerives.axRaw _ (by dsimp only [pktTranslate]; omega) (by
        have h8S : 8 * S ≤ B ^ 3 * S := Nat.mul_le_mul_right S h8
        dsimp only [pktTranslate]; omega)
    exact (PKTDerives.struct hax
      (fun a ha => by
        rw [List.mem_singleton.mp ha]
        dsimp only [pktSequent, List.map]; rw [← hmem_eq]
        exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun a ha => ha) hdp hsz).steps_le (by omega)
  · have hmem : .const false ∈ (pktSequent ρ E [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]).lhs := by
      dsimp only [pktSequent, pktTranslate, List.map]
      rw [decide_eq_false heq]; exact List.mem_cons_self
    exact (pkt_constFalse_mem hmem hdp hsz).steps_le (by omega)

private theorem pkt_bAllL_compile {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form)
    (hih : ∃ (d₁ e₁ k₁ : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₁) (B ^ e₁ * S)
          (pktSequent ρ E (φ.substNum x s :: Γ) Δ) (B ^ k₁)) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S)
          (pktSequent ρ E (.lt s b :: .bAll x b φ :: Γ) Δ) (B ^ eK) := by
  obtain ⟨d₁, e₁, k₁, h1⟩ := hih
  let d₀ := max d₁ (max (pktListQDepth (.lt s b :: .bAll x b φ :: Γ)) (pktListQDepth Δ))
  let eM := max e₁ (max (pktListSizeExp (.lt s b :: .bAll x b φ :: Γ)) (pktListSizeExp Δ))
  refine ⟨d₀, eM + 3, k₁ + 3, fun N B D S hB hS ρ E hρ hE => ?_⟩
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  have hW1 : B ^ e₁ * S ≤ B ^ (eM + 3) * S :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have hdp_seq : (pktSequent ρ E (.lt s b :: .bAll x b φ :: Γ) Δ).depth ≤ D + d₀ := by
    have hL := maxDepth_map_pktTranslate_le hE ρ (.lt s b :: .bAll x b φ :: Γ)
    have hR := maxDepth_map_pktTranslate_le hE ρ Δ
    dsimp only [pktSequent, PKTSequent.depth, d₀]; omega
  have hsz_seq : (pktSequent ρ E (.lt s b :: .bAll x b φ :: Γ) Δ).size ≤ B ^ (eM + 3) * S := by
    have hL := sumSize_map_pktTranslate_le hB hS ρ E hρ hE (.lt s b :: .bAll x b φ :: Γ)
    have hR := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Δ
    have h1m : B ^ pktListSizeExp (.lt s b :: .bAll x b φ :: Γ) * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have h2m : B ^ pktListSizeExp Δ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hpos : 1 ≤ B ^ eM * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hfin : 8 * (B ^ eM * S) ≤ B ^ (eM + 3) * S := by
      calc 8 * (B ^ eM * S) ≤ B ^ 3 * (B ^ eM * S) := Nat.mul_le_mul_right _ h8
        _ = B ^ (eM + 3) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    dsimp only [pktSequent, PKTSequent.size]; omega
  have hposK : 1 ≤ B ^ k₁ := Nat.pow_pos (by omega)
  have hK8 : 8 * B ^ k₁ ≤ B ^ (k₁ + 3) := by
    calc 8 * B ^ k₁ ≤ B ^ 3 * B ^ k₁ := Nat.mul_le_mul_right _ h8
      _ = B ^ (k₁ + 3) := by rw [Nat.mul_comm, ← Nat.pow_add]
  let k := s.evalLen ρ (fun U => (E U).length)
  let m := b.evalLen ρ (fun U => (E U).length)
  by_cases hkm : k < m
  · have hp := (h1 N B D S hB hS ρ E hρ hE).mono (fun _ ha => ha)
      (d' := D + d₀) (by dsimp only [d₀]; omega) hW1 (Nat.le_refl _)
    let fs := (List.range m).map fun i => pktTranslate (updateEnv ρ x i) E φ
    have hfs_get : fs.getD k (.const false) = pktTranslate ρ E (φ.substNum x s) := by
      rw [pktTranslate_substNum]
      dsimp only [fs]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hkm,
        Option.map_some, Option.getD_some]
    have hp' : PKTDerives ([] : CNF N) [] (D + d₀) (B ^ (eM + 3) * S)
        ⟨fs.getD k (.const false) :: Γ.map (pktTranslate ρ E), Δ.map (pktTranslate ρ E)⟩ (B ^ k₁) := by
      rwa [hfs_get]
    have hdp_mid : (⟨PKTFormula.andList fs :: Γ.map (pktTranslate ρ E),
        Δ.map (pktTranslate ρ E)⟩ : PKTSequent N).depth ≤ D + d₀ := by
      dsimp only [pktSequent, PKTSequent.depth, List.map, pktTranslate,
        PKTFormula.depth.maxDepth, fs, m] at hdp_seq ⊢; omega
    have hsz_mid : (⟨PKTFormula.andList fs :: Γ.map (pktTranslate ρ E),
        Δ.map (pktTranslate ρ E)⟩ : PKTSequent N).size ≤ B ^ (eM + 3) * S := by
      dsimp only [pktSequent, PKTSequent.size, List.map, pktTranslate,
        PKTFormula.size.sumSize, fs, m] at hsz_seq ⊢; omega
    have hand := PKTDerives.andL k fs (by simp [fs, hkm]) hp' hdp_mid hsz_mid
    exact (PKTDerives.struct hand
      (fun a ha => List.mem_cons_of_mem _ ha) (fun a ha => ha) hdp_seq hsz_seq).steps_le (by omega)
  · have hmem : .const false ∈ (pktSequent ρ E (.lt s b :: .bAll x b φ :: Γ) Δ).lhs := by
      dsimp only [pktSequent, pktTranslate, List.map]
      rw [decide_eq_false hkm]; exact List.mem_cons_self
    exact (pkt_constFalse_mem hmem hdp_seq hsz_seq).steps_le (by omega)

private theorem pkt_bExR_compile {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form)
    (hih : ∃ (d₁ e₁ k₁ : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₁) (B ^ e₁ * S)
          (pktSequent ρ E Γ (φ.substNum x s :: Δ)) (B ^ k₁)) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S)
          (pktSequent ρ E (.lt s b :: Γ) (.bEx x b φ :: Δ)) (B ^ eK) := by
  obtain ⟨d₁, e₁, k₁, h1⟩ := hih
  let d₀ := max d₁ (max (pktListQDepth (.lt s b :: Γ)) (pktListQDepth (.bEx x b φ :: Δ)))
  let eM := max e₁ (max (pktListSizeExp (.lt s b :: Γ)) (pktListSizeExp (.bEx x b φ :: Δ)))
  refine ⟨d₀, eM + 3, k₁ + 3, fun N B D S hB hS ρ E hρ hE => ?_⟩
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  have hW1 : B ^ e₁ * S ≤ B ^ (eM + 3) * S :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have hdp_seq : (pktSequent ρ E (.lt s b :: Γ) (.bEx x b φ :: Δ)).depth ≤ D + d₀ := by
    have hL := maxDepth_map_pktTranslate_le hE ρ (.lt s b :: Γ)
    have hR := maxDepth_map_pktTranslate_le hE ρ (.bEx x b φ :: Δ)
    dsimp only [pktSequent, PKTSequent.depth, d₀]; omega
  have hsz_seq : (pktSequent ρ E (.lt s b :: Γ) (.bEx x b φ :: Δ)).size ≤ B ^ (eM + 3) * S := by
    have hL := sumSize_map_pktTranslate_le hB hS ρ E hρ hE (.lt s b :: Γ)
    have hR := sumSize_map_pktTranslate_le hB hS ρ E hρ hE (.bEx x b φ :: Δ)
    have h1m : B ^ pktListSizeExp (.lt s b :: Γ) * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have h2m : B ^ pktListSizeExp (.bEx x b φ :: Δ) * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hpos : 1 ≤ B ^ eM * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hfin : 8 * (B ^ eM * S) ≤ B ^ (eM + 3) * S := by
      calc 8 * (B ^ eM * S) ≤ B ^ 3 * (B ^ eM * S) := Nat.mul_le_mul_right _ h8
        _ = B ^ (eM + 3) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    dsimp only [pktSequent, PKTSequent.size]; omega
  have hposK : 1 ≤ B ^ k₁ := Nat.pow_pos (by omega)
  have hK8 : 8 * B ^ k₁ ≤ B ^ (k₁ + 3) := by
    calc 8 * B ^ k₁ ≤ B ^ 3 * B ^ k₁ := Nat.mul_le_mul_right _ h8
      _ = B ^ (k₁ + 3) := by rw [Nat.mul_comm, ← Nat.pow_add]
  let k := s.evalLen ρ (fun U => (E U).length)
  let m := b.evalLen ρ (fun U => (E U).length)
  by_cases hkm : k < m
  · have hp := (h1 N B D S hB hS ρ E hρ hE).mono (fun _ ha => ha)
      (d' := D + d₀) (by dsimp only [d₀]; omega) hW1 (Nat.le_refl _)
    let fs := (List.range m).map fun i => pktTranslate (updateEnv ρ x i) E φ
    have hfs_get : fs.getD k (.const false) = pktTranslate ρ E (φ.substNum x s) := by
      rw [pktTranslate_substNum]
      dsimp only [fs]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hkm,
        Option.map_some, Option.getD_some]
    have hp' : PKTDerives ([] : CNF N) [] (D + d₀) (B ^ (eM + 3) * S)
        ⟨Γ.map (pktTranslate ρ E), fs.getD k (.const false) :: Δ.map (pktTranslate ρ E)⟩ (B ^ k₁) := by
      rwa [hfs_get]
    have hdp_mid : (⟨Γ.map (pktTranslate ρ E),
        PKTFormula.orList fs :: Δ.map (pktTranslate ρ E)⟩ : PKTSequent N).depth ≤ D + d₀ := by
      dsimp only [pktSequent, PKTSequent.depth, List.map, pktTranslate,
        PKTFormula.depth.maxDepth, fs, m] at hdp_seq ⊢; omega
    have hsz_mid : (⟨Γ.map (pktTranslate ρ E),
        PKTFormula.orList fs :: Δ.map (pktTranslate ρ E)⟩ : PKTSequent N).size ≤ B ^ (eM + 3) * S := by
      dsimp only [pktSequent, PKTSequent.size, List.map, pktTranslate,
        PKTFormula.size.sumSize, fs, m] at hsz_seq ⊢; omega
    have hor := PKTDerives.orR k fs (by simp [fs, hkm]) hp' hdp_mid hsz_mid
    exact (PKTDerives.struct hor
      (fun a ha => List.mem_cons_of_mem _ ha) (fun a ha => ha) hdp_seq hsz_seq).steps_le (by omega)
  · have hmem : .const false ∈ (pktSequent ρ E (.lt s b :: Γ) (.bEx x b φ :: Δ)).lhs := by
      dsimp only [pktSequent, pktTranslate, List.map]
      rw [decide_eq_false hkm]; exact List.mem_cons_self
    exact (pkt_constFalse_mem hmem hdp_seq hsz_seq).steps_le (by omega)

private theorem pkt_bAllR_compile {Γ Δ : List SigmaB0Form} (x z : Nat) (b : NumTerm)
    (φ φ' : SigmaB0Form)
    (hbz : b.maxVar < z)
    (hΓz : ∀ γ ∈ Γ, γ.maxVar < z)
    (hΔz : ∀ δ ∈ Δ, δ.maxVar < z)
    (hφ' : ∀ (N : Nat) (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) (i : Nat),
      pktTranslate (updateEnv ρ z i) E φ' = pktTranslate (updateEnv ρ x i) E φ)
    (hih : ∃ (d₁ e₁ k₁ : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₁) (B ^ e₁ * S)
          (pktSequent ρ E (.lt (.var z) b :: Γ) (φ' :: Δ)) (B ^ k₁)) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S)
          (pktSequent ρ E Γ (.bAll x b φ :: Δ)) (B ^ eK) := by
  obtain ⟨d₁, e₁, k₁, h1⟩ := hih
  let eb := max 1 b.polyExp
  let d₀ := max d₁ (max (pktListQDepth Γ) (pktListQDepth (.bAll x b φ :: Δ)))
  let eM := max (eb * e₁) (max (pktListSizeExp Γ) (pktListSizeExp (.bAll x b φ :: Δ)))
  refine ⟨d₀, eM + 3, eb * k₁ + eb + 4, fun N B D S hB hS ρ E hρ hE => ?_⟩
  let B₁ := B ^ eb
  have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eb]; omega) B
  have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
  have hE1 : PKTEnvBounded B₁ D S E := hE.mono hB1_ge (Nat.le_refl D) (Nat.le_refl S)
  let m := b.evalLen ρ (fun U => (E U).length)
  have hm_le : m ≤ B₁ :=
    Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 b)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 b.polyExp))
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  have hW1 : B₁ ^ e₁ * S ≤ B ^ (eM + 3) * S := by
    have hpow : B₁ ^ e₁ = B ^ (eb * e₁) := (Nat.pow_mul B eb e₁).symm
    rw [hpow]
    exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have hdp_seq : (pktSequent ρ E Γ (.bAll x b φ :: Δ)).depth ≤ D + d₀ := by
    have hL := maxDepth_map_pktTranslate_le hE ρ Γ
    have hR := maxDepth_map_pktTranslate_le hE ρ (.bAll x b φ :: Δ)
    dsimp only [pktSequent, PKTSequent.depth, d₀]; omega
  have hsz_seq : (pktSequent ρ E Γ (.bAll x b φ :: Δ)).size ≤ B ^ (eM + 3) * S := by
    have hL := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Γ
    have hR := sumSize_map_pktTranslate_le hB hS ρ E hρ hE (.bAll x b φ :: Δ)
    have h1m : B ^ pktListSizeExp Γ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have h2m : B ^ pktListSizeExp (.bAll x b φ :: Δ) * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hpos : 1 ≤ B ^ eM * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hfin : 8 * (B ^ eM * S) ≤ B ^ (eM + 3) * S := by
      calc 8 * (B ^ eM * S) ≤ B ^ 3 * (B ^ eM * S) := Nat.mul_le_mul_right _ h8
        _ = B ^ (eM + 3) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    dsimp only [pktSequent, PKTSequent.size]; omega
  have hposB : 1 ≤ B ^ (eM + 3) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  let fs := (List.range m).map fun i => pktTranslate (updateEnv ρ x i) E φ
  have hbr : PKTDerivesL ([] : CNF N) [] (D + d₀) (B ^ (eM + 3) * S)
      (fs.map fun f => ⟨Γ.map (pktTranslate ρ E), f :: Δ.map (pktTranslate ρ E)⟩)
      ((B₁ ^ k₁ + 5) * m) := by
    dsimp only [fs]; rw [List.map_map]
    have hfa := PKTDerivesL.of_forall_mem (cnf := ([] : CNF N)) (avail := [])
      (d := D + d₀) (w := B ^ (eM + 3) * S) (List.range m)
      (fun i => ⟨Γ.map (pktTranslate ρ E),
        pktTranslate (updateEnv ρ x i) E φ :: Δ.map (pktTranslate ρ E)⟩)
      (B₁ ^ k₁ + 5) (fun i hi => by
        have hilt : i < m := List.mem_range.mp hi
        have hρi : ∀ y, updateEnv ρ z i y ≤ B₁ := fun y => by
          by_cases hy : y = z
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hB1_ge
        have hpi := (h1 N B₁ D S hB1 hS (updateEnv ρ z i) E hρi hE1).mono (fun _ ha => ha) (d' := D + d₀)
          (by dsimp only [d₀]; omega) hW1 (Nat.le_refl _)
        have hΓeq : Γ.map (pktTranslate (updateEnv ρ z i) E) = Γ.map (pktTranslate ρ E) :=
          List.map_congr_left fun γ hγ => pktTranslate_update_above E γ ρ z i (hΓz γ hγ)
        have hΔeq : Δ.map (pktTranslate (updateEnv ρ z i) E) = Δ.map (pktTranslate ρ E) :=
          List.map_congr_left fun δ hδ => pktTranslate_update_above E δ ρ z i (hΔz δ hδ)
        have hlt_eq : pktTranslate (updateEnv ρ z i) E (.lt (.var z) b) = .const true := by
          dsimp only [m] at hilt
          dsimp only [pktTranslate, NumTerm.evalLen]
          simp only [updateEnv_same, evalLen_update_above b ρ _ z i hbz, hilt, decide_true]
        have hpi' : PKTDerives ([] : CNF N) [] (D + d₀) (B ^ (eM + 3) * S)
            ⟨.const true :: Γ.map (pktTranslate ρ E),
             pktTranslate (updateEnv ρ x i) E φ :: Δ.map (pktTranslate ρ E)⟩ (B₁ ^ k₁) := by
          dsimp only [pktSequent] at hpi
          rw [List.map_cons, List.map_cons, hlt_eq, hΓeq, hΔeq, hφ' N ρ E i] at hpi
          exact hpi
        have hct : PKTDerives ([] : CNF N) [] (D + d₀) (B ^ (eM + 3) * S) ⟨[], [.const true]⟩ 2 :=
          PKTDerives.constTrueR List.mem_cons_self (by vpkt_depth) (by
            have : 8 ≤ B ^ (eM + 3) * S := Nat.le_trans h8
              (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega))
                (Nat.le_mul_of_pos_right _ hS))
            vpkt_size)
        have hdp_i : (⟨Γ.map (pktTranslate ρ E),
            pktTranslate (updateEnv ρ x i) E φ :: Δ.map (pktTranslate ρ E)⟩ : PKTSequent N).depth ≤
            D + d₀ := by
          have hfmem : pktTranslate (updateEnv ρ x i) E φ ∈ fs :=
            List.mem_map.mpr ⟨i, hi, rfl⟩
          have hfdp := PKTFormula.depth_le_maxDepth_of_mem hfmem
          dsimp only [pktSequent, PKTSequent.depth, List.map, pktTranslate,
            PKTFormula.depth.maxDepth, PKTFormula.depth, fs, m] at hfdp hdp_seq ⊢
          omega
        have hsz_i : (⟨Γ.map (pktTranslate ρ E),
            pktTranslate (updateEnv ρ x i) E φ :: Δ.map (pktTranslate ρ E)⟩ : PKTSequent N).size +
            (PKTFormula.const true : PKTFormula N).size ≤ B ^ (eM + 3) * S := by
          have hfmem : pktTranslate (updateEnv ρ x i) E φ ∈ fs :=
            List.mem_map.mpr ⟨i, hi, rfl⟩
          have hfsz := PKTFormula.size_le_sumSize_of_mem hfmem
          dsimp only [pktSequent, PKTSequent.size, List.map, pktTranslate,
            PKTFormula.size.sumSize, PKTFormula.size, fs, m] at hfsz hsz_seq ⊢
          omega
        exact (PKTDerives.cutGen (.const true) hct hpi'
          (fun _ ha => by cases ha) (fun _ ha => by cases ha)
          (fun _ ha => ha) (fun _ ha => ha)
          (Nat.zero_le _) hdp_i hsz_i).steps_le (by omega))
    rwa [List.length_range] at hfa
  have hand : PKTDerives ([] : CNF N) [] (D + d₀) (B ^ (eM + 3) * S)
      (pktSequent ρ E Γ (.bAll x b φ :: Δ)) ((B₁ ^ k₁ + 5) * m + 1) :=
    PKTDerives.andR fs hbr hdp_seq hsz_seq
  refine hand.steps_le ?_
  have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
  have hpow : B₁ ^ k₁ = B ^ (eb * k₁) := (Nat.pow_mul B eb k₁).symm
  have hpos1 : 1 ≤ B ^ (eb * k₁) := Nat.pow_pos (by omega)
  have hpos2 : 1 ≤ B ^ (eb * k₁ + eb) := Nat.pow_pos (by omega)
  have hmul : (B₁ ^ k₁ + 5) * m ≤ 6 * B ^ (eb * k₁ + eb) := by
    have hle1 : B₁ ^ k₁ + 5 ≤ 6 * B ^ (eb * k₁) := by rw [hpow]; omega
    have hle2 := Nat.mul_le_mul hle1 hm_le
    have heq : 6 * B ^ (eb * k₁) * B₁ = 6 * B ^ (eb * k₁ + eb) := by
      dsimp only [B₁]; rw [Nat.mul_assoc, ← Nat.pow_add]
    omega
  calc (B₁ ^ k₁ + 5) * m + 1 ≤ 16 * B ^ (eb * k₁ + eb) := by omega
    _ ≤ B ^ 4 * B ^ (eb * k₁ + eb) := Nat.mul_le_mul_right _ h16
    _ = B ^ (eb * k₁ + eb + 4) := by rw [Nat.mul_comm, ← Nat.pow_add]

private theorem pkt_bExL_compile {Γ Δ : List SigmaB0Form} (x z : Nat) (b : NumTerm)
    (φ φ' : SigmaB0Form)
    (hbz : b.maxVar < z)
    (hΓz : ∀ γ ∈ Γ, γ.maxVar < z)
    (hΔz : ∀ δ ∈ Δ, δ.maxVar < z)
    (hφ' : ∀ (N : Nat) (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) (i : Nat),
      pktTranslate (updateEnv ρ z i) E φ' = pktTranslate (updateEnv ρ x i) E φ)
    (hih : ∃ (d₁ e₁ k₁ : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₁) (B ^ e₁ * S)
          (pktSequent ρ E (.lt (.var z) b :: φ' :: Γ) Δ) (B ^ k₁)) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S)
          (pktSequent ρ E (.bEx x b φ :: Γ) Δ) (B ^ eK) := by
  obtain ⟨d₁, e₁, k₁, h1⟩ := hih
  let eb := max 1 b.polyExp
  let d₀ := max d₁ (max (pktListQDepth (.bEx x b φ :: Γ)) (pktListQDepth Δ))
  let eM := max (eb * e₁) (max (pktListSizeExp (.bEx x b φ :: Γ)) (pktListSizeExp Δ))
  refine ⟨d₀, eM + 3, eb * k₁ + eb + 4, fun N B D S hB hS ρ E hρ hE => ?_⟩
  let B₁ := B ^ eb
  have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eb]; omega) B
  have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
  have hE1 : PKTEnvBounded B₁ D S E := hE.mono hB1_ge (Nat.le_refl D) (Nat.le_refl S)
  let m := b.evalLen ρ (fun U => (E U).length)
  have hm_le : m ≤ B₁ :=
    Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 b)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 b.polyExp))
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  have hW1 : B₁ ^ e₁ * S ≤ B ^ (eM + 3) * S := by
    have hpow : B₁ ^ e₁ = B ^ (eb * e₁) := (Nat.pow_mul B eb e₁).symm
    rw [hpow]
    exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have hdp_seq : (pktSequent ρ E (.bEx x b φ :: Γ) Δ).depth ≤ D + d₀ := by
    have hL := maxDepth_map_pktTranslate_le hE ρ (.bEx x b φ :: Γ)
    have hR := maxDepth_map_pktTranslate_le hE ρ Δ
    dsimp only [pktSequent, PKTSequent.depth, d₀]; omega
  have hsz_seq : (pktSequent ρ E (.bEx x b φ :: Γ) Δ).size ≤ B ^ (eM + 3) * S := by
    have hL := sumSize_map_pktTranslate_le hB hS ρ E hρ hE (.bEx x b φ :: Γ)
    have hR := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Δ
    have h1m : B ^ pktListSizeExp (.bEx x b φ :: Γ) * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have h2m : B ^ pktListSizeExp Δ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hpos : 1 ≤ B ^ eM * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hfin : 8 * (B ^ eM * S) ≤ B ^ (eM + 3) * S := by
      calc 8 * (B ^ eM * S) ≤ B ^ 3 * (B ^ eM * S) := Nat.mul_le_mul_right _ h8
        _ = B ^ (eM + 3) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    dsimp only [pktSequent, PKTSequent.size]; omega
  let fs := (List.range m).map fun i => pktTranslate (updateEnv ρ x i) E φ
  have hbr : PKTDerivesL ([] : CNF N) [] (D + d₀) (B ^ (eM + 3) * S)
      (fs.map fun f => ⟨f :: Γ.map (pktTranslate ρ E), Δ.map (pktTranslate ρ E)⟩)
      ((B₁ ^ k₁ + 5) * m) := by
    dsimp only [fs]; rw [List.map_map]
    have hfa := PKTDerivesL.of_forall_mem (cnf := ([] : CNF N)) (avail := [])
      (d := D + d₀) (w := B ^ (eM + 3) * S) (List.range m)
      (fun i => ⟨pktTranslate (updateEnv ρ x i) E φ :: Γ.map (pktTranslate ρ E),
        Δ.map (pktTranslate ρ E)⟩)
      (B₁ ^ k₁ + 5) (fun i hi => by
        have hilt : i < m := List.mem_range.mp hi
        have hρi : ∀ y, updateEnv ρ z i y ≤ B₁ := fun y => by
          by_cases hy : y = z
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hB1_ge
        have hpi := (h1 N B₁ D S hB1 hS (updateEnv ρ z i) E hρi hE1).mono (fun _ ha => ha) (d' := D + d₀)
          (by dsimp only [d₀]; omega) hW1 (Nat.le_refl _)
        have hΓeq : Γ.map (pktTranslate (updateEnv ρ z i) E) = Γ.map (pktTranslate ρ E) :=
          List.map_congr_left fun γ hγ => pktTranslate_update_above E γ ρ z i (hΓz γ hγ)
        have hΔeq : Δ.map (pktTranslate (updateEnv ρ z i) E) = Δ.map (pktTranslate ρ E) :=
          List.map_congr_left fun δ hδ => pktTranslate_update_above E δ ρ z i (hΔz δ hδ)
        have hlt_eq : pktTranslate (updateEnv ρ z i) E (.lt (.var z) b) = .const true := by
          dsimp only [m] at hilt
          dsimp only [pktTranslate, NumTerm.evalLen]
          simp only [updateEnv_same, evalLen_update_above b ρ _ z i hbz, hilt, decide_true]
        have hpi' : PKTDerives ([] : CNF N) [] (D + d₀) (B ^ (eM + 3) * S)
            ⟨.const true :: pktTranslate (updateEnv ρ x i) E φ :: Γ.map (pktTranslate ρ E),
             Δ.map (pktTranslate ρ E)⟩ (B₁ ^ k₁) := by
          dsimp only [pktSequent] at hpi
          rw [List.map_cons, List.map_cons, hlt_eq, hΓeq, hΔeq, hφ' N ρ E i] at hpi
          exact hpi
        have hct : PKTDerives ([] : CNF N) [] (D + d₀) (B ^ (eM + 3) * S) ⟨[], [.const true]⟩ 2 :=
          PKTDerives.constTrueR List.mem_cons_self (by vpkt_depth) (by
            have : 8 ≤ B ^ (eM + 3) * S := Nat.le_trans h8
              (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega))
                (Nat.le_mul_of_pos_right _ hS))
            vpkt_size)
        have hdp_i : (⟨pktTranslate (updateEnv ρ x i) E φ :: Γ.map (pktTranslate ρ E),
            Δ.map (pktTranslate ρ E)⟩ : PKTSequent N).depth ≤ D + d₀ := by
          have hfmem : pktTranslate (updateEnv ρ x i) E φ ∈ fs :=
            List.mem_map.mpr ⟨i, hi, rfl⟩
          have hfdp := PKTFormula.depth_le_maxDepth_of_mem hfmem
          dsimp only [pktSequent, PKTSequent.depth, List.map, pktTranslate,
            PKTFormula.depth.maxDepth, PKTFormula.depth, fs, m] at hfdp hdp_seq ⊢
          omega
        have hsz_i : (⟨pktTranslate (updateEnv ρ x i) E φ :: Γ.map (pktTranslate ρ E),
            Δ.map (pktTranslate ρ E)⟩ : PKTSequent N).size +
            (PKTFormula.const true : PKTFormula N).size ≤ B ^ (eM + 3) * S := by
          have hfmem : pktTranslate (updateEnv ρ x i) E φ ∈ fs :=
            List.mem_map.mpr ⟨i, hi, rfl⟩
          have hfsz := PKTFormula.size_le_sumSize_of_mem hfmem
          dsimp only [pktSequent, PKTSequent.size, List.map, pktTranslate,
            PKTFormula.size.sumSize, PKTFormula.size, fs, m] at hfsz hsz_seq ⊢
          omega
        exact (PKTDerives.cutGen (.const true) hct hpi'
          (fun _ ha => by cases ha) (fun _ ha => by cases ha)
          (fun _ ha => ha) (fun _ ha => ha)
          (Nat.zero_le _) hdp_i hsz_i).steps_le (by omega))
    rwa [List.length_range] at hfa
  have hor : PKTDerives ([] : CNF N) [] (D + d₀) (B ^ (eM + 3) * S)
      (pktSequent ρ E (.bEx x b φ :: Γ) Δ) ((B₁ ^ k₁ + 5) * m + 1) :=
    PKTDerives.orL fs hbr hdp_seq hsz_seq
  refine hor.steps_le ?_
  have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
  have hpow : B₁ ^ k₁ = B ^ (eb * k₁) := (Nat.pow_mul B eb k₁).symm
  have hpos1 : 1 ≤ B ^ (eb * k₁) := Nat.pow_pos (by omega)
  have hpos2 : 1 ≤ B ^ (eb * k₁ + eb) := Nat.pow_pos (by omega)
  have hmul : (B₁ ^ k₁ + 5) * m ≤ 6 * B ^ (eb * k₁ + eb) := by
    have hle1 : B₁ ^ k₁ + 5 ≤ 6 * B ^ (eb * k₁) := by rw [hpow]; omega
    have hle2 := Nat.mul_le_mul hle1 hm_le
    have heq : 6 * B ^ (eb * k₁) * B₁ = 6 * B ^ (eb * k₁ + eb) := by
      dsimp only [B₁]; rw [Nat.mul_assoc, ← Nat.pow_add]
    omega
  calc (B₁ ^ k₁ + 5) * m + 1 ≤ 16 * B ^ (eb * k₁ + eb) := by omega
    _ ≤ B ^ 4 * B ^ (eb * k₁ + eb) := Nat.mul_le_mul_right _ h16
    _ = B ^ (eb * k₁ + eb + 4) := by rw [Nat.mul_comm, ← Nat.pow_add]

private theorem pkt_ind_chain {N d w sBase sStep : Nat}
    {Γ Δ : List (PKTFormula N)} (P : Nat → PKTFormula N)
    (hBase : PKTDerives ([] : CNF N) [] d w ⟨Γ, P 0 :: Δ⟩ sBase)
    (n : Nat)
    (hStep : ∀ k < n, PKTDerives ([] : CNF N) [] d w ⟨P k :: Γ, P (k + 1) :: Δ⟩ sStep)
    (hdP : ∀ k ≤ n, (P k).depth ≤ d)
    (hdS : (⟨Γ, Δ⟩ : PKTSequent N).depth ≤ d)
    (hwS : ∀ k ≤ n, (⟨Γ, Δ⟩ : PKTSequent N).size + 2 * (P k).size ≤ w) :
    ∀ k ≤ n, PKTDerives ([] : CNF N) [] d w ⟨Γ, P k :: Δ⟩ (k * (sStep + 3) + sBase) := by
  intro k hk
  induction k with
  | zero => simpa using hBase
  | succ k ih =>
      have hklt : k < n := by omega
      have hprev := ih (Nat.le_of_lt hklt)
      have hst := hStep k hklt
      have hdp : (⟨Γ, P (k + 1) :: Δ⟩ : PKTSequent N).depth ≤ d := by
        have := hdP (k + 1) hk; vpkt_depth
      have hsz : (⟨Γ, P (k + 1) :: Δ⟩ : PKTSequent N).size + (P k).size ≤ w := by
        have h1 := hwS k (Nat.le_of_lt hklt)
        have h2 := hwS (k + 1) hk
        dsimp only [PKTSequent.size, PKTFormula.size.sumSize] at h1 h2 ⊢
        omega
      exact (PKTDerives.cutGen (P k) hprev hst
        (fun _ ha => ha) (fun _ ha => List.mem_cons_of_mem _ ha)
        (fun _ ha => ha) (fun _ ha => ha)
        (hdP k (Nat.le_of_lt hklt)) hdp hsz).steps_le (by
          rw [Nat.add_mul, Nat.one_mul]; omega)

private theorem pkt_ind_compile {Γ Δ : List SigmaB0Form} (x z : Nat) (t : NumTerm)
    (φ φ₀ φz φs : SigmaB0Form)
    (hΓz : ∀ γ ∈ Γ, γ.maxVar < z)
    (hΔz : ∀ δ ∈ Δ, δ.maxVar < z)
    (hφ₀ : ∀ (N : Nat) (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
      pktTranslate ρ E φ₀ = pktTranslate (updateEnv ρ x 0) E φ)
    (hφz : ∀ (N : Nat) (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) (k : Nat),
      pktTranslate (updateEnv ρ z k) E φz = pktTranslate (updateEnv ρ x k) E φ)
    (hφs : ∀ (N : Nat) (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) (k : Nat),
      pktTranslate (updateEnv ρ z k) E φs = pktTranslate (updateEnv ρ x (k + 1)) E φ)
    (hBase : ∃ (d₁ e₁ k₁ : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₁) (B ^ e₁ * S)
          (pktSequent ρ E Γ (φ₀ :: Δ)) (B ^ k₁))
    (hStep : ∃ (d₂ e₂ k₂ : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₂) (B ^ e₂ * S)
          (pktSequent ρ E (φz :: Γ) (φs :: Δ)) (B ^ k₂)) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S)
          (pktSequent ρ E Γ (φ.substNum x t :: Δ)) (B ^ eK) := by
  obtain ⟨d₁, e₁, k₁, hB_der⟩ := hBase
  obtain ⟨d₂, e₂, k₂, hS_der⟩ := hStep
  let et := max 1 t.polyExp
  let d₀ := max (max d₁ d₂) (max φ.qdepth (max (pktListQDepth Γ) (pktListQDepth Δ)))
  let eM := max (max e₁ (et * e₂)) (max (et * pktSizeExp φ) (max (pktListSizeExp Γ) (pktListSizeExp Δ)))
  let kM := max k₁ (et * k₂)
  refine ⟨d₀, eM + 3, kM + et + 4, fun N B D S hB hS ρ E hρ hE => ?_⟩
  let B₁ := B ^ et
  have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [et]; omega) B
  have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
  have hE1 : PKTEnvBounded B₁ D S E := hE.mono hB1_ge (Nat.le_refl D) (Nat.le_refl S)
  let tVal := t.evalLen ρ (fun U => (E U).length)
  have ht_le : tVal ≤ B₁ :=
    Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 t.polyExp))
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  let W := B ^ (eM + 3) * S
  have hW1 : B ^ e₁ * S ≤ W :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have hW2 : B₁ ^ e₂ * S ≤ W := by
    have hpow : B₁ ^ e₂ = B ^ (et * e₂) := (Nat.pow_mul B et e₂).symm
    rw [hpow]
    exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  let P (k : Nat) : PKTFormula N := pktTranslate (updateEnv ρ x k) E φ
  have hBase0 : PKTDerives ([] : CNF N) [] (D + d₀) W
      ⟨Γ.map (pktTranslate ρ E), P 0 :: Δ.map (pktTranslate ρ E)⟩ (B ^ k₁) := by
    have h0 := (hB_der N B D S hB hS ρ E hρ hE).mono (fun _ ha => ha)
      (d' := D + d₀) (by dsimp only [d₀]; omega) hW1 (Nat.le_refl _)
    dsimp only [pktSequent] at h0; rw [List.map_cons, hφ₀ N ρ E] at h0; exact h0
  have hStep0 : ∀ k < tVal, PKTDerives ([] : CNF N) [] (D + d₀) W
      ⟨P k :: Γ.map (pktTranslate ρ E), P (k + 1) :: Δ.map (pktTranslate ρ E)⟩ (B₁ ^ k₂) := by
    intro k hk
    have hρk : ∀ y, updateEnv ρ z k y ≤ B₁ := fun y => by
      by_cases hy : y = z
      · subst hy; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hB1_ge
    have hs := (hS_der N B₁ D S hB1 hS (updateEnv ρ z k) E hρk hE1).mono (fun _ ha => ha) (d' := D + d₀)
      (by dsimp only [d₀]; omega) hW2 (Nat.le_refl _)
    have hΓeq : Γ.map (pktTranslate (updateEnv ρ z k) E) = Γ.map (pktTranslate ρ E) :=
      List.map_congr_left fun γ hγ => pktTranslate_update_above E γ ρ z k (hΓz γ hγ)
    have hΔeq : Δ.map (pktTranslate (updateEnv ρ z k) E) = Δ.map (pktTranslate ρ E) :=
      List.map_congr_left fun δ hδ => pktTranslate_update_above E δ ρ z k (hΔz δ hδ)
    dsimp only [pktSequent] at hs
    rw [List.map_cons, List.map_cons, hΓeq, hΔeq, hφz N ρ E k, hφs N ρ E k] at hs
    exact hs
  have hdP : ∀ k ≤ tVal, (P k).depth ≤ D + d₀ := fun k _ => by
    have := depth_pktTranslate_le hE φ (updateEnv ρ x k); dsimp only [P, d₀]; omega
  have hdS : (⟨Γ.map (pktTranslate ρ E), Δ.map (pktTranslate ρ E)⟩ : PKTSequent N).depth ≤ D + d₀ := by
    have hL := maxDepth_map_pktTranslate_le hE ρ Γ
    have hR := maxDepth_map_pktTranslate_le hE ρ Δ
    dsimp only [PKTSequent.depth, d₀]; omega
  have hwS : ∀ k ≤ tVal,
      (⟨Γ.map (pktTranslate ρ E), Δ.map (pktTranslate ρ E)⟩ : PKTSequent N).size +
        2 * (P k).size ≤ W := fun k hk => by
    have hρk : ∀ y, updateEnv ρ x k y ≤ B₁ := fun y => by
      by_cases hy : y = x
      · subst hy; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hB1_ge
    have hP := size_pktTranslate_le φ B₁ D S hB1 hS (updateEnv ρ x k) E hρk hE1
    have hP' : (P k).size ≤ B ^ eM * S := by
      have hpow : B₁ ^ pktSizeExp φ = B ^ (et * pktSizeExp φ) := (Nat.pow_mul B et _).symm
      rw [hpow] at hP
      exact Nat.le_trans hP (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (by dsimp only [eM]; omega)))
    have hL := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Γ
    have hR := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Δ
    have hLm : B ^ pktListSizeExp Γ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hRm : B ^ pktListSizeExp Δ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hpos : 1 ≤ B ^ eM * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hfin : 8 * (B ^ eM * S) ≤ W := by
      calc 8 * (B ^ eM * S) ≤ B ^ 3 * (B ^ eM * S) := Nat.mul_le_mul_right _ h8
        _ = W := by dsimp only [W]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    dsimp only [PKTSequent.size]; omega
  have hchain := pkt_ind_chain P hBase0 tVal hStep0 hdP hdS hwS tVal (Nat.le_refl tVal)
  have hsub : P tVal = pktTranslate ρ E (φ.substNum x t) := (pktTranslate_substNum E φ x t ρ).symm
  dsimp only [pktSequent]; rw [List.map_cons, ← hsub]
  refine hchain.steps_le ?_
  have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
  have hk1 : B ^ k₁ ≤ B ^ kM := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hk2 : B₁ ^ k₂ ≤ B ^ kM := by
    rw [show B₁ ^ k₂ = B ^ (et * k₂) from (Nat.pow_mul B et k₂).symm]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hposM : 1 ≤ B ^ kM := Nat.pow_pos (by omega)
  have hposE : 1 ≤ B ^ et := Nat.pow_pos (by omega)
  have hmul : tVal * (B₁ ^ k₂ + 3) ≤ 4 * B ^ (kM + et) := by
    have hle := Nat.mul_le_mul ht_le (show B₁ ^ k₂ + 3 ≤ 4 * B ^ kM by omega)
    have heq : B₁ * (4 * B ^ kM) = 4 * B ^ (kM + et) := by
      dsimp only [B₁]; rw [Nat.mul_left_comm, Nat.mul_comm (B ^ et), ← Nat.pow_add]
    omega
  have hMle : B ^ kM ≤ B ^ (kM + et) := Nat.pow_le_pow_right (by omega) (by omega)
  calc tVal * (B₁ ^ k₂ + 3) + B ^ k₁ ≤ 16 * B ^ (kM + et) := by omega
    _ ≤ B ^ 4 * B ^ (kM + et) := Nat.mul_le_mul_right _ h16
    _ = B ^ (kM + et + 4) := by rw [Nat.mul_comm, ← Nat.pow_add]

private theorem pkt_struct_compile {Γ Γ' Δ Δ' : List SigmaB0Form}
    (hL : ∀ φ ∈ Γ, φ ∈ Γ') (hR : ∀ ψ ∈ Δ, ψ ∈ Δ')
    (hih : ∃ (d₁ e₁ k₁ : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₁) (B ^ e₁ * S) (pktSequent ρ E Γ Δ) (B ^ k₁)) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S) (pktSequent ρ E Γ' Δ') (B ^ eK) := by
  obtain ⟨d₁, e₁, k₁, h1⟩ := hih
  let d₀ := max d₁ (max (pktListQDepth Γ') (pktListQDepth Δ'))
  let eM := max e₁ (max (pktListSizeExp Γ') (pktListSizeExp Δ'))
  refine ⟨d₀, eM + 3, k₁ + 2, fun N B D S hB hS ρ E hρ hE => ?_⟩
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
  have hW1 : B ^ e₁ * S ≤ B ^ (eM + 3) * S :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have hdp : (pktSequent ρ E Γ' Δ').depth ≤ D + d₀ := by
    have h1d := maxDepth_map_pktTranslate_le hE ρ Γ'
    have h2d := maxDepth_map_pktTranslate_le hE ρ Δ'
    dsimp only [pktSequent, PKTSequent.depth, d₀]; omega
  have hsz : (pktSequent ρ E Γ' Δ').size ≤ B ^ (eM + 3) * S := by
    have h1s := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Γ'
    have h2s := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Δ'
    have h1m : B ^ pktListSizeExp Γ' * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have h2m : B ^ pktListSizeExp Δ' * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hpos : 1 ≤ B ^ eM * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hfin : 8 * (B ^ eM * S) ≤ B ^ (eM + 3) * S := by
      calc 8 * (B ^ eM * S) ≤ B ^ 3 * (B ^ eM * S) := Nat.mul_le_mul_right _ h8
        _ = B ^ (eM + 3) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    dsimp only [pktSequent, PKTSequent.size]; omega
  have hp := (h1 N B D S hB hS ρ E hρ hE).mono (fun _ ha => ha)
    (d' := D + d₀) (by dsimp only [d₀]; omega) hW1 (Nat.le_refl _)
  have hposK : 1 ≤ B ^ k₁ := Nat.pow_pos (by omega)
  have hK4 : 4 * B ^ k₁ ≤ B ^ (k₁ + 2) := by
    calc 4 * B ^ k₁ ≤ B ^ 2 * B ^ k₁ := Nat.mul_le_mul_right _ h4
      _ = B ^ (k₁ + 2) := by rw [Nat.mul_comm, ← Nat.pow_add]
  exact (PKTDerives.struct hp
    (fun a ha => by obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp ha; exact List.mem_map_of_mem (hL φ hφ))
    (fun a ha => by obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp ha; exact List.mem_map_of_mem (hR ψ hψ))
    hdp hsz).steps_le (by omega)

private theorem pkt_cut_compile {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (hih1 : ∃ (d₁ e₁ k₁ : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₁) (B ^ e₁ * S) (pktSequent ρ E Γ (φ :: Δ)) (B ^ k₁))
    (hih2 : ∃ (d₂ e₂ k₂ : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₂) (B ^ e₂ * S) (pktSequent ρ E (φ :: Γ) Δ) (B ^ k₂)) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S) (pktSequent ρ E Γ Δ) (B ^ eK) := by
  obtain ⟨d₁, e₁, k₁, h1⟩ := hih1
  obtain ⟨d₂, e₂, k₂, h2⟩ := hih2
  let d₀ := max (max d₁ d₂) (max φ.qdepth (max (pktListQDepth Γ) (pktListQDepth Δ)))
  let eM := max (max e₁ e₂) (max (pktSizeExp φ) (max (pktListSizeExp Γ) (pktListSizeExp Δ)))
  let kM := max k₁ k₂
  refine ⟨d₀, eM + 3, kM + 3, fun N B D S hB hS ρ E hρ hE => ?_⟩
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  let W := B ^ (eM + 3) * S
  have hW1 : B ^ e₁ * S ≤ W :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have hW2 : B ^ e₂ * S ≤ W :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have hp1 := (h1 N B D S hB hS ρ E hρ hE).mono (fun _ ha => ha)
    (d' := D + d₀) (by dsimp only [d₀]; omega) hW1 (Nat.le_refl _)
  have hp2 := (h2 N B D S hB hS ρ E hρ hE).mono (fun _ ha => ha)
    (d' := D + d₀) (by dsimp only [d₀]; omega) hW2 (Nat.le_refl _)
  have hdp_φ : (pktTranslate ρ E φ).depth ≤ D + d₀ := by
    have := depth_pktTranslate_le hE φ ρ; dsimp only [d₀]; omega
  have hdp : (pktSequent ρ E Γ Δ).depth ≤ D + d₀ := by
    have hL := maxDepth_map_pktTranslate_le hE ρ Γ
    have hR := maxDepth_map_pktTranslate_le hE ρ Δ
    dsimp only [pktSequent, PKTSequent.depth, d₀]; omega
  have hsz : (pktSequent ρ E Γ Δ).size + (pktTranslate ρ E φ).size ≤ W := by
    have hL := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Γ
    have hR := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Δ
    have hP := size_pktTranslate_le φ B D S hB hS ρ E hρ hE
    have hLm : B ^ pktListSizeExp Γ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hRm : B ^ pktListSizeExp Δ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hPm : B ^ pktSizeExp φ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hpos : 1 ≤ B ^ eM * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hfin : 8 * (B ^ eM * S) ≤ W := by
      calc 8 * (B ^ eM * S) ≤ B ^ 3 * (B ^ eM * S) := Nat.mul_le_mul_right _ h8
        _ = W := by dsimp only [W]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    dsimp only [pktSequent, PKTSequent.size]; omega
  have hk1 : B ^ k₁ ≤ B ^ kM := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hk2 : B ^ k₂ ≤ B ^ kM := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hposK : 1 ≤ B ^ kM := Nat.pow_pos (by omega)
  have hK8 : 8 * B ^ kM ≤ B ^ (kM + 3) := by
    calc 8 * B ^ kM ≤ B ^ 3 * B ^ kM := Nat.mul_le_mul_right _ h8
      _ = B ^ (kM + 3) := by rw [Nat.mul_comm, ← Nat.pow_add]
  exact (PKTDerives.cutGen (pktTranslate ρ E φ) hp1 hp2
    (fun _ ha => ha) (fun _ ha => ha) (fun _ ha => ha) (fun _ ha => ha)
    hdp_φ hdp hsz).steps_le (by omega)

private theorem pkt_unary_prop_compile {Γ₁ Δ₁ Γ₂ Δ₂ : List SigmaB0Form}
    (hstep : ∀ (N d w k : Nat) (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
      PKTDerives ([] : CNF N) [] d w (pktSequent ρ E Γ₁ Δ₁) k →
      (pktSequent ρ E Γ₂ Δ₂).depth ≤ d →
      (pktSequent ρ E Γ₂ Δ₂).size ≤ w →
      PKTDerives ([] : CNF N) [] d w (pktSequent ρ E Γ₂ Δ₂) (k + 1))
    (hih : ∃ (d₁ e₁ k₁ : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₁) (B ^ e₁ * S) (pktSequent ρ E Γ₁ Δ₁) (B ^ k₁)) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S) (pktSequent ρ E Γ₂ Δ₂) (B ^ eK) := by
  obtain ⟨d₁, e₁, k₁, h1⟩ := hih
  let d₀ := max d₁ (max (pktListQDepth Γ₂) (pktListQDepth Δ₂))
  let eM := max e₁ (max (pktListSizeExp Γ₂) (pktListSizeExp Δ₂))
  refine ⟨d₀, eM + 3, k₁ + 2, fun N B D S hB hS ρ E hρ hE => ?_⟩
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
  have hW1 : B ^ e₁ * S ≤ B ^ (eM + 3) * S :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have hdp : (pktSequent ρ E Γ₂ Δ₂).depth ≤ D + d₀ := by
    have hL := maxDepth_map_pktTranslate_le hE ρ Γ₂
    have hR := maxDepth_map_pktTranslate_le hE ρ Δ₂
    dsimp only [pktSequent, PKTSequent.depth, d₀]; omega
  have hsz : (pktSequent ρ E Γ₂ Δ₂).size ≤ B ^ (eM + 3) * S := by
    have hL := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Γ₂
    have hR := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Δ₂
    have hLm : B ^ pktListSizeExp Γ₂ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hRm : B ^ pktListSizeExp Δ₂ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hpos : 1 ≤ B ^ eM * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hfin : 8 * (B ^ eM * S) ≤ B ^ (eM + 3) * S := by
      calc 8 * (B ^ eM * S) ≤ B ^ 3 * (B ^ eM * S) := Nat.mul_le_mul_right _ h8
        _ = B ^ (eM + 3) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    dsimp only [pktSequent, PKTSequent.size]; omega
  have hp := (h1 N B D S hB hS ρ E hρ hE).mono (fun _ ha => ha)
    (d' := D + d₀) (by dsimp only [d₀]; omega) hW1 (Nat.le_refl _)
  have hposK : 1 ≤ B ^ k₁ := Nat.pow_pos (by omega)
  have hK4 : 4 * B ^ k₁ ≤ B ^ (k₁ + 2) := by
    calc 4 * B ^ k₁ ≤ B ^ 2 * B ^ k₁ := Nat.mul_le_mul_right _ h4
      _ = B ^ (k₁ + 2) := by rw [Nat.mul_comm, ← Nat.pow_add]
  exact (hstep N (D + d₀) (B ^ (eM + 3) * S) (B ^ k₁) ρ E hp hdp hsz).steps_le (by omega)

private theorem pkt_binary_prop_compile {Γ₁ Δ₁ Γ₂ Δ₂ Γ₃ Δ₃ : List SigmaB0Form}
    (hstep : ∀ (N d w k₁ k₂ : Nat) (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
      PKTDerives ([] : CNF N) [] d w (pktSequent ρ E Γ₁ Δ₁) k₁ →
      PKTDerives ([] : CNF N) [] d w (pktSequent ρ E Γ₂ Δ₂) k₂ →
      (pktSequent ρ E Γ₃ Δ₃).depth ≤ d →
      (pktSequent ρ E Γ₃ Δ₃).size ≤ w →
      PKTDerives ([] : CNF N) [] d w (pktSequent ρ E Γ₃ Δ₃) (k₁ + k₂ + 1))
    (hih1 : ∃ (d₁ e₁ k₁ : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₁) (B ^ e₁ * S) (pktSequent ρ E Γ₁ Δ₁) (B ^ k₁))
    (hih2 : ∃ (d₂ e₂ k₂ : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₂) (B ^ e₂ * S) (pktSequent ρ E Γ₂ Δ₂) (B ^ k₂)) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S) (pktSequent ρ E Γ₃ Δ₃) (B ^ eK) := by
  obtain ⟨d₁, e₁, k₁, h1⟩ := hih1
  obtain ⟨d₂, e₂, k₂, h2⟩ := hih2
  let d₀ := max (max d₁ d₂) (max (pktListQDepth Γ₃) (pktListQDepth Δ₃))
  let eM := max (max e₁ e₂) (max (pktListSizeExp Γ₃) (pktListSizeExp Δ₃))
  let kM := max k₁ k₂
  refine ⟨d₀, eM + 3, kM + 2, fun N B D S hB hS ρ E hρ hE => ?_⟩
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
  have hW1 : B ^ e₁ * S ≤ B ^ (eM + 3) * S :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have hW2 : B ^ e₂ * S ≤ B ^ (eM + 3) * S :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have hdp : (pktSequent ρ E Γ₃ Δ₃).depth ≤ D + d₀ := by
    have hL := maxDepth_map_pktTranslate_le hE ρ Γ₃
    have hR := maxDepth_map_pktTranslate_le hE ρ Δ₃
    dsimp only [pktSequent, PKTSequent.depth, d₀]; omega
  have hsz : (pktSequent ρ E Γ₃ Δ₃).size ≤ B ^ (eM + 3) * S := by
    have hL := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Γ₃
    have hR := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Δ₃
    have hLm : B ^ pktListSizeExp Γ₃ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hRm : B ^ pktListSizeExp Δ₃ * S ≤ B ^ eM * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
    have hpos : 1 ≤ B ^ eM * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hfin : 8 * (B ^ eM * S) ≤ B ^ (eM + 3) * S := by
      calc 8 * (B ^ eM * S) ≤ B ^ 3 * (B ^ eM * S) := Nat.mul_le_mul_right _ h8
        _ = B ^ (eM + 3) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    dsimp only [pktSequent, PKTSequent.size]; omega
  have hp1 := (h1 N B D S hB hS ρ E hρ hE).mono (fun _ ha => ha)
    (d' := D + d₀) (by dsimp only [d₀]; omega) hW1 (Nat.le_refl _)
  have hp2 := (h2 N B D S hB hS ρ E hρ hE).mono (fun _ ha => ha)
    (d' := D + d₀) (by dsimp only [d₀]; omega) hW2 (Nat.le_refl _)
  have hk1 : B ^ k₁ ≤ B ^ kM := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hk2 : B ^ k₂ ≤ B ^ kM := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hposK : 1 ≤ B ^ kM := Nat.pow_pos (by omega)
  have hK4 : 4 * B ^ kM ≤ B ^ (kM + 2) := by
    calc 4 * B ^ kM ≤ B ^ 2 * B ^ kM := Nat.mul_le_mul_right _ h4
      _ = B ^ (kM + 2) := by rw [Nat.mul_comm, ← Nat.pow_add]
  exact (hstep N (D + d₀) (B ^ (eM + 3) * S) (B ^ k₁) (B ^ k₂) ρ E hp1 hp2 hdp hsz).steps_le (by omega)

private theorem pkt_ax_compile (φ : SigmaB0Form) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S) (pktSequent ρ E [φ] [φ]) (B ^ eK) := by
  refine ⟨φ.qdepth, pktSizeExp φ + 3, 1, fun N B D S hB hS ρ E hρ hE => ?_⟩
  have hdp := depth_pktTranslate_le hE φ ρ
  have hsz := size_pktTranslate_le φ B D S hB hS ρ E hρ hE
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  have hpos : 1 ≤ B ^ pktSizeExp φ * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hfin : 8 * (B ^ pktSizeExp φ * S) ≤ B ^ (pktSizeExp φ + 3) * S := by
    calc 8 * (B ^ pktSizeExp φ * S) ≤ B ^ 3 * (B ^ pktSizeExp φ * S) := Nat.mul_le_mul_right _ h8
      _ = B ^ (pktSizeExp φ + 3) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
  exact (PKTDerives.axRaw (pktTranslate ρ E φ) hdp (by omega)).steps_le (by
    rw [Nat.pow_one]; omega)

private theorem pkt_constFalseL_compile :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S)
          (pktSequent ρ E [.const false] []) (B ^ eK) := by
  refine ⟨0, 3, 2, fun N B D S hB hS _ _ _ _ => ?_⟩
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
  have hW : 8 ≤ B ^ 3 * S := Nat.le_trans h8 (Nat.le_mul_of_pos_right _ hS)
  exact (pkt_constFalse_mem List.mem_cons_self
    (by dsimp only [pktSequent, pktTranslate, List.map]; vpkt_depth)
    (by dsimp only [pktSequent, pktTranslate, List.map]; vpkt_size)).steps_le (by omega)

private theorem pkt_constTrueR_compile :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S)
          (pktSequent ρ E [] [.const true]) (B ^ eK) := by
  refine ⟨0, 3, 2, fun N B D S hB hS _ _ _ _ => ?_⟩
  have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
  have hW : 8 ≤ B ^ 3 * S := Nat.le_trans h8 (Nat.le_mul_of_pos_right _ hS)
  exact (pkt_constTrue_mem List.mem_cons_self
    (by dsimp only [pktSequent, pktTranslate, List.map]; vpkt_depth)
    (by dsimp only [pktSequent, pktTranslate, List.map]; vpkt_size)).steps_le (by omega)

/-- **Multi-String `V⁰` Compilation (`compileV0ToPKT`):** every `V0Proof Γ Δ` compiles into a
constant-depth, polynomial-size `PKT` derivation under any bounded multi-string `PKT`
environment `E`. -/
theorem compileV0ToPKT {Γ Δ : List SigmaB0Form} (π : V0Proof Γ Δ) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S) (pktSequent ρ E Γ Δ) (B ^ eK) := by
  induction π with
  | ax φ => exact pkt_ax_compile φ
  | weakL φ _ ih => exact pkt_struct_compile (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h) ih
  | weakR φ _ ih => exact pkt_struct_compile (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) ih
  | contrL φ _ ih =>
      exact pkt_struct_compile (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | h1
        · exact List.mem_cons_self
        · exact h1) (fun _ h => h) ih
  | contrR φ _ ih =>
      exact pkt_struct_compile (fun _ h => h) (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | h1
        · exact List.mem_cons_self
        · exact h1) ih
  | exchL φ ψ _ ih =>
      exact pkt_struct_compile (fun a ha => by
        simp only [List.mem_append, List.mem_cons] at ha ⊢
        exact ha.elim Or.inl fun h => h.elim (fun e => Or.inr (Or.inr (Or.inl e)))
          fun h => h.elim (fun e => Or.inr (Or.inl e)) (Or.inr ∘ Or.inr ∘ Or.inr))
        (fun _ h => h) ih
  | exchR φ ψ _ ih =>
      exact pkt_struct_compile (fun _ h => h) (fun a ha => by
        simp only [List.mem_append, List.mem_cons] at ha ⊢
        exact ha.elim Or.inl fun h => h.elim (fun e => Or.inr (Or.inr (Or.inl e)))
          fun h => h.elim (fun e => Or.inr (Or.inl e)) (Or.inr ∘ Or.inr ∘ Or.inr)) ih
  | cut φ _ _ ih1 ih2 => exact pkt_cut_compile φ ih1 ih2
  | constFalseL => exact pkt_constFalseL_compile
  | constTrueR => exact pkt_constTrueR_compile
  | negL φ _ ih =>
      exact pkt_unary_prop_compile
        (fun _ _ _ _ ρ E h hd hw => by
          dsimp only [pktSequent, List.map, pktTranslate] at h hd hw ⊢
          exact PKTDerives.negL (pktTranslate ρ E φ) h hd hw) ih
  | negR φ _ ih =>
      exact pkt_unary_prop_compile
        (fun _ _ _ _ ρ E h hd hw => by
          dsimp only [pktSequent, List.map, pktTranslate] at h hd hw ⊢
          exact PKTDerives.negR (pktTranslate ρ E φ) h hd hw) ih
  | andL₁ φ ψ _ ih =>
      exact pkt_unary_prop_compile (fun _ _ _ _ ρ E h hd hw => by
        dsimp only [pktSequent, List.map, pktTranslate] at h hd hw ⊢
        exact PKTDerives.andL 0 [pktTranslate ρ E φ, pktTranslate ρ E ψ] (by simp) h hd hw) ih
  | andL₂ φ ψ _ ih =>
      exact pkt_unary_prop_compile (fun _ _ _ _ ρ E h hd hw => by
        dsimp only [pktSequent, List.map, pktTranslate] at h hd hw ⊢
        exact PKTDerives.andL 1 [pktTranslate ρ E φ, pktTranslate ρ E ψ] (by simp) h hd hw) ih
  | andR φ ψ _ _ ih1 ih2 =>
      exact pkt_binary_prop_compile
        (fun _ _ _ _ _ _ _ h1 h2 hd hw => by
          dsimp only [pktSequent, List.map, pktTranslate] at h1 h2 hd hw ⊢
          exact pkt_andR2 h1 h2 hd hw) ih1 ih2
  | orL φ ψ _ _ ih1 ih2 =>
      exact pkt_binary_prop_compile
        (fun _ _ _ _ _ _ _ h1 h2 hd hw => by
          dsimp only [pktSequent, List.map, pktTranslate] at h1 h2 hd hw ⊢
          exact pkt_orL2 h1 h2 hd hw) ih1 ih2
  | orR₁ φ ψ _ ih =>
      exact pkt_unary_prop_compile (fun _ _ _ _ ρ E h hd hw => by
        dsimp only [pktSequent, List.map, pktTranslate] at h hd hw ⊢
        exact PKTDerives.orR 0 [pktTranslate ρ E φ, pktTranslate ρ E ψ] (by simp) h hd hw) ih
  | orR₂ φ ψ _ ih =>
      exact pkt_unary_prop_compile (fun _ _ _ _ ρ E h hd hw => by
        dsimp only [pktSequent, List.map, pktTranslate] at h hd hw ⊢
        exact PKTDerives.orR 1 [pktTranslate ρ E φ, pktTranslate ρ E ψ] (by simp) h hd hw) ih
  | bAllL x b s φ _ ih => exact pkt_bAllL_compile x b s φ ih
  | bAllR x b φ hfresh _ ih =>
      exact pkt_bAllR_compile x x b φ φ hfresh.1 hfresh.2.1 hfresh.2.2 (fun _ _ _ _ => rfl) ih
  | bExL x b φ hfresh _ ih =>
      exact pkt_bExL_compile x x b φ φ hfresh.1 hfresh.2.1 hfresh.2.2 (fun _ _ _ _ => rfl) ih
  | bExR x b s φ _ ih => exact pkt_bExR_compile x b s φ ih
  | basicAddZero t =>
      exact pkt_basicArith_helper (fun _ h => by simp at h; subst h; rfl)
        (fun ρ L _ => ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen]⟩)
  | basicAddSucc t₁ t₂ =>
      exact pkt_basicArith_helper (fun _ h => by simp at h; subst h; rfl)
        (fun ρ L _ => ⟨_, List.mem_cons_self, by
          simp [satArithAtom, NumTerm.evalLen, Nat.add_assoc]⟩)
  | basicMulZero t =>
      exact pkt_basicArith_helper (fun _ h => by simp at h; subst h; rfl)
        (fun ρ L _ => ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen]⟩)
  | basicMulSucc t₁ t₂ =>
      exact pkt_basicArith_helper (fun _ h => by simp at h; subst h; rfl)
        (fun ρ L _ => ⟨_, List.mem_cons_self, by
          simp [satArithAtom, NumTerm.evalLen, Nat.mul_add]⟩)
  | basicLtZero t =>
      exact pkt_basicArith_helper (fun _ h => by simp at h; subst h; rfl)
        (fun ρ L h => by have := h _ List.mem_cons_self; simp [satArithAtom, NumTerm.evalLen] at this)
  | basicLtSucc t₁ t₂ =>
      refine ⟨3, 6, 4, fun N B D S hB hS ρ E _ _ => ?_⟩
      have h64 : 64 ≤ B ^ 6 := Nat.pow_le_pow_left hB 6
      have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
      have hW : 64 ≤ B ^ 6 * S := Nat.le_trans h64 (Nat.le_mul_of_pos_right _ hS)
      let v := decide (t₁.evalLen ρ (fun U => (E U).length) ≤ t₂.evalLen ρ (fun U => (E U).length))
      have hv_eq : decide (t₁.evalLen ρ (fun U => (E U).length) <
          (t₂.add .one).evalLen ρ (fun U => (E U).length)) = v := by
        dsimp only [v, NumTerm.evalLen]
        by_cases h : t₁.evalLen ρ (fun U => (E U).length) ≤ t₂.evalLen ρ (fun U => (E U).length)
        · have hlt : t₁.evalLen ρ (fun U => (E U).length) <
              t₂.evalLen ρ (fun U => (E U).length) + 1 := by omega
          simp [hlt, h]
        · have hnlt : ¬t₁.evalLen ρ (fun U => (E U).length) <
              t₂.evalLen ρ (fun U => (E U).length) + 1 := by omega
          simp [hnlt, h]
      have hseq : pktSequent ρ E [] [.iff (.lt t₁ (.add t₂ .one)) (.le t₁ t₂)] =
          ⟨[], [(PKTFormula.const v).iff (.const v)]⟩ := by
        dsimp only [pktSequent, SigmaB0Form.iff, SigmaB0Form.imp, pktTranslate,
          PKTFormula.iff, PKTFormula.imp, List.map]
        rw [hv_eq]
      rw [hseq]
      exact (pkt_iff_refl (.const v) (by vpkt_depth) (by vpkt_size)).steps_le (by omega)
  | basicLeIff t₁ t₂ =>
      refine ⟨3, 6, 5, fun N B D S hB hS ρ E _ _ => ?_⟩
      have h64 : 64 ≤ B ^ 6 := Nat.pow_le_pow_left hB 6
      have h32 : 32 ≤ B ^ 5 := Nat.pow_le_pow_left hB 5
      have hW : 64 ≤ B ^ 6 * S := Nat.le_trans h64 (Nat.le_mul_of_pos_right _ hS)
      let b0 := decide (t₁.evalLen ρ (fun U => (E U).length) ≤ t₂.evalLen ρ (fun U => (E U).length))
      let c0 := decide (t₁.evalLen ρ (fun U => (E U).length) < t₂.evalLen ρ (fun U => (E U).length))
      let e0 := decide (t₁.evalLen ρ (fun U => (E U).length) = t₂.evalLen ρ (fun U => (E U).length))
      have hrel : b0 = (c0 || e0) := by
        dsimp only [b0, c0, e0]
        by_cases h1 : t₁.evalLen ρ (fun U => (E U).length) < t₂.evalLen ρ (fun U => (E U).length)
        · rw [decide_eq_true h1, decide_eq_true (Nat.le_of_lt h1)]; rfl
        · by_cases h2 : t₁.evalLen ρ (fun U => (E U).length) = t₂.evalLen ρ (fun U => (E U).length)
          · rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true (Nat.le_of_eq h2)]; rfl
          · rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false (by omega)]; rfl
      have hseq : pktSequent ρ E [] [.iff (.le t₁ t₂) (.or (.lt t₁ t₂) (.eq t₁ t₂))] =
          ⟨[], [(PKTFormula.const b0).iff (.orList [.const c0, .const e0])]⟩ := rfl
      rw [hseq]
      exact (pkt_const_le_iff b0 c0 e0 hrel (by omega) hW).steps_le (by omega)
  | basicEqRefl t =>
      exact pkt_basicArith_helper (fun _ h => by simp at h; subst h; rfl)
        (fun ρ L _ => ⟨_, List.mem_cons_self, by simp [satArithAtom]⟩)
  | basicEqSymm t₁ t₂ =>
      exact pkt_basicArith_helper (fun _ h => by
          rcases List.mem_cons.mp h with rfl | h1
          · rfl
          · rw [List.mem_singleton.mp h1]; rfl)
        (fun ρ L h => ⟨_, List.mem_cons_self, by
          have h1 := of_decide_eq_true (h _ List.mem_cons_self)
          exact decide_eq_true h1.symm⟩)
  | basicEqTrans t₁ t₂ t₃ =>
      exact pkt_basicArith_helper (fun _ h => by
          rcases List.mem_cons.mp h with rfl | h1
          · rfl
          · rcases List.mem_cons.mp h1 with rfl | h2
            · rfl
            · rw [List.mem_singleton.mp h2]; rfl)
        (fun ρ L h => ⟨_, List.mem_cons_self, by
          have h1 := of_decide_eq_true (h _ List.mem_cons_self)
          have h2 := of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
          exact decide_eq_true (h1.trans h2)⟩)
  | basicMemLtLen t X => exact pkt_basicMemLtLen_helper t X
  | basicMemCong t₁ t₂ X => exact pkt_basicMemCong_helper t₁ t₂ X
  | basicArith hatoms hvalid => exact pkt_basicArith_helper hatoms hvalid
  | ind x t φ hfresh _ _ ihB ihS =>
      exact pkt_ind_compile x x t φ (φ.substNum x .zero) φ (φ.substNum x (.add (.var x) .one))
        hfresh.1 hfresh.2
        (fun _ ρ E => pktTranslate_substNum E φ x .zero ρ)
        (fun _ _ _ _ => rfl)
        (fun _ ρ E k => by
          rw [pktTranslate_substNum]
          refine pktTranslate_congr_env E φ _ _ fun y _ => ?_
          by_cases hy : y = x
          · subst hy; simp [NumTerm.evalLen, updateEnv]
          · simp [updateEnv, hy])
        ihB ihS

private theorem pktTranslate_update_fresh_subst {N : Nat} (x z k : Nat) (φ : SigmaB0Form)
    (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) (hz : φ.maxVar < z) :
    pktTranslate (updateEnv ρ z k) E (φ.substNum x (.var z)) =
      pktTranslate (updateEnv ρ x k) E φ := by
  rw [pktTranslate_substNum]
  simp only [NumTerm.evalLen, updateEnv_same]
  refine pktTranslate_congr_env E φ _ _ fun y hy => ?_
  by_cases hyx : y = x
  · subst hyx; simp
  · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz)
    simp [updateEnv, hyx, hyz]

private theorem pktTranslate_update_fresh_succ {N : Nat} (x z k : Nat) (φ : SigmaB0Form)
    (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) (hz : φ.maxVar < z) :
    pktTranslate (updateEnv ρ z k) E (φ.substNum x (.add (.var z) .one)) =
      pktTranslate (updateEnv ρ x (k + 1)) E φ := by
  rw [pktTranslate_substNum]
  simp only [NumTerm.evalLen, updateEnv_same]
  refine pktTranslate_congr_env E φ _ _ fun y hy => ?_
  by_cases hyx : y = x
  · subst hyx; simp
  · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz)
    simp [updateEnv, hyx, hyz]

/-- **Multi-String `V0ExtProof` Compilation (`compileV0ExtToPKT`):** every `V0ExtProof Γ Δ`
compiles into a constant-depth, polynomial-size `PKT` derivation under any bounded multi-string
`PKT` environment `E`. -/
theorem compileV0ExtToPKT {Γ Δ : List SigmaB0Form} (π : V0ExtProof Γ Δ) :
    ∃ (d₀ eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ y, ρ y ≤ B) → PKTEnvBounded B D S E →
        PKTDerives ([] : CNF N) [] (D + d₀) (B ^ eP * S) (pktSequent ρ E Γ Δ) (B ^ eK) := by
  induction π with
  | ofV0 π₀ => exact compileV0ToPKT π₀
  | ax φ => exact pkt_ax_compile φ
  | struct hL hR _ ih => exact pkt_struct_compile hL hR ih
  | cut φ _ _ ih1 ih2 => exact pkt_cut_compile φ ih1 ih2
  | constFalseL => exact pkt_constFalseL_compile
  | constTrueR => exact pkt_constTrueR_compile
  | negL φ _ ih =>
      exact pkt_unary_prop_compile
        (fun _ _ _ _ ρ E h hd hw => by
          dsimp only [pktSequent, List.map, pktTranslate] at h hd hw ⊢
          exact PKTDerives.negL (pktTranslate ρ E φ) h hd hw) ih
  | negR φ _ ih =>
      exact pkt_unary_prop_compile
        (fun _ _ _ _ ρ E h hd hw => by
          dsimp only [pktSequent, List.map, pktTranslate] at h hd hw ⊢
          exact PKTDerives.negR (pktTranslate ρ E φ) h hd hw) ih
  | andL₁ φ ψ _ ih =>
      exact pkt_unary_prop_compile (fun _ _ _ _ ρ E h hd hw => by
        dsimp only [pktSequent, List.map, pktTranslate] at h hd hw ⊢
        exact PKTDerives.andL 0 [pktTranslate ρ E φ, pktTranslate ρ E ψ] (by simp) h hd hw) ih
  | andL₂ φ ψ _ ih =>
      exact pkt_unary_prop_compile (fun _ _ _ _ ρ E h hd hw => by
        dsimp only [pktSequent, List.map, pktTranslate] at h hd hw ⊢
        exact PKTDerives.andL 1 [pktTranslate ρ E φ, pktTranslate ρ E ψ] (by simp) h hd hw) ih
  | andR φ ψ _ _ ih1 ih2 =>
      exact pkt_binary_prop_compile
        (fun _ _ _ _ _ _ _ h1 h2 hd hw => by
          dsimp only [pktSequent, List.map, pktTranslate] at h1 h2 hd hw ⊢
          exact pkt_andR2 h1 h2 hd hw) ih1 ih2
  | orL φ ψ _ _ ih1 ih2 =>
      exact pkt_binary_prop_compile
        (fun _ _ _ _ _ _ _ h1 h2 hd hw => by
          dsimp only [pktSequent, List.map, pktTranslate] at h1 h2 hd hw ⊢
          exact pkt_orL2 h1 h2 hd hw) ih1 ih2
  | orR₁ φ ψ _ ih =>
      exact pkt_unary_prop_compile (fun _ _ _ _ ρ E h hd hw => by
        dsimp only [pktSequent, List.map, pktTranslate] at h hd hw ⊢
        exact PKTDerives.orR 0 [pktTranslate ρ E φ, pktTranslate ρ E ψ] (by simp) h hd hw) ih
  | orR₂ φ ψ _ ih =>
      exact pkt_unary_prop_compile (fun _ _ _ _ ρ E h hd hw => by
        dsimp only [pktSequent, List.map, pktTranslate] at h hd hw ⊢
        exact PKTDerives.orR 1 [pktTranslate ρ E φ, pktTranslate ρ E ψ] (by simp) h hd hw) ih
  | bAllL x b s φ _ ih => exact pkt_bAllL_compile x b s φ ih
  | bAllR x z b φ hfresh _ ih =>
      exact pkt_bAllR_compile x z b φ (φ.substNum x (.var z))
        hfresh.1 hfresh.2.2.1 hfresh.2.2.2
        (fun _ ρ E i => pktTranslate_update_fresh_subst x z i φ ρ E hfresh.2.1) ih
  | bExL x z b φ hfresh _ ih =>
      exact pkt_bExL_compile x z b φ (φ.substNum x (.var z))
        hfresh.1 hfresh.2.2.1 hfresh.2.2.2
        (fun _ ρ E i => pktTranslate_update_fresh_subst x z i φ ρ E hfresh.2.1) ih
  | bExR x b s φ _ ih => exact pkt_bExR_compile x b s φ ih
  | basicMemLtLen t X => exact pkt_basicMemLtLen_helper t X
  | basicMemCong t₁ t₂ X => exact pkt_basicMemCong_helper t₁ t₂ X
  | basicArith hatoms hvalid => exact pkt_basicArith_helper hatoms hvalid
  | ind x z t φ hfresh _ _ ihB ihS =>
      exact pkt_ind_compile x z t φ (φ.substNum x .zero)
        (φ.substNum x (.var z)) (φ.substNum x (.add (.var z) .one))
        hfresh.2.1 hfresh.2.2
        (fun _ ρ E => pktTranslate_substNum E φ x .zero ρ)
        (fun _ ρ E k => pktTranslate_update_fresh_subst x z k φ ρ E hfresh.1)
        (fun _ ρ E k => pktTranslate_update_fresh_succ x z k φ ρ E hfresh.1)
        ihB ihS

/-! ## Section 2: Simultaneous `PKT` Witness Lists & Compilation of `VTC0Proof` -/

/-- Tuple of constant-depth `PKTFormula` string witnesses matching every `.bExStr` formula in a
`Σ^B_1` succedent list `Δ`. -/
def PKTWitList (N : Nat) : List SigmaB1Form → Type
  | [] => PUnit
  | .s0 _ :: Δ => PKTWitList N Δ
  | .bExStr _ _ _ :: Δ => List (PKTFormula N) × PKTWitList N Δ

/-- Translate a `Σ^B_1` succedent list `Δ` into `PKTFormula`s using witness tuple `W`. -/
def pktTranslateS1List {N : Nat} (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) :
    (Δ : List SigmaB1Form) → PKTWitList N Δ → List (PKTFormula N)
  | [], _ => []
  | .s0 φ :: Δ, W => pktTranslate ρ E φ :: pktTranslateS1List ρ E Δ W
  | .bExStr Y _ φ :: Δ, (F, W) =>
      pktTranslate ρ (updateEnv E Y F) φ :: pktTranslateS1List ρ E Δ W

/-- Length of `pktTranslateS1List ρ E Δ W` equals `Δ.length`. -/
@[simp] theorem pktTranslateS1List_length {N : Nat} (ρ : Nat → Nat)
    (E : Nat → List (PKTFormula N)) :
    ∀ (Δ : List SigmaB1Form) (W : PKTWitList N Δ),
      (pktTranslateS1List ρ E Δ W).length = Δ.length
  | [], _ => rfl
  | .s0 _ :: Δ, W => by simp [pktTranslateS1List, pktTranslateS1List_length ρ E Δ W]
  | .bExStr _ _ _ :: Δ, (_, W) => by simp [pktTranslateS1List, pktTranslateS1List_length ρ E Δ W]

/-- Polynomial length, depth, and size witness invariant `PKTWitOk` on `W : PKTWitList N Δ`. -/
def PKTWitOk {N : Nat} (B D_W eW S : Nat) (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) :
    (Δ : List SigmaB1Form) → PKTWitList N Δ → Prop
  | [], _ => True
  | .s0 _ :: Δ, W => PKTWitOk B D_W eW S ρ E Δ W
  | .bExStr _ t _ :: Δ, (F, W) =>
      F.length = t.evalLen ρ (fun U => (E U).length) ∧
      (∀ f ∈ F, f.depth ≤ D_W ∧ f.size ≤ B ^ eW * S) ∧
      PKTWitOk B D_W eW S ρ E Δ W

/-- Monotonicity of `PKTWitOk` in `(B, D_W, eW, S)`. -/
theorem PKTWitOk.mono {N B B' D_W D_W' eW eW' S S' : Nat} {ρ : Nat → Nat}
    {E : Nat → List (PKTFormula N)} (hB : B ≤ B') (hD : D_W ≤ D_W')
    (he : eW ≤ eW') (hS : S ≤ S') (hB' : 1 ≤ B')
    {Δ : List SigmaB1Form} {W : PKTWitList N Δ}
    (h : PKTWitOk B D_W eW S ρ E Δ W) : PKTWitOk B' D_W' eW' S' ρ E Δ W := by
  induction Δ with
  | nil => trivial
  | cons δ Δ ih =>
      cases δ with
      | s0 _ => exact ih h
      | bExStr _ _ _ =>
          rcases W with ⟨F, W'⟩
          rcases h with ⟨hlen, hF, hrest⟩
          refine ⟨hlen, fun f hf => ?_, ih hrest⟩
          have ⟨hd, hs⟩ := hF f hf
          have hpow : B ^ eW ≤ B' ^ eW' :=
            Nat.le_trans (Nat.pow_le_pow_left hB eW) (Nat.pow_le_pow_right hB' he)
          exact ⟨Nat.le_trans hd hD, Nat.le_trans hs (Nat.mul_le_mul hpow hS)⟩

/-- Trivial `PKTWitList` for a purely `Σ^B_0` succedent list `Δ.map .s0`. -/
def PKTWitList.ofS0 (N : Nat) : (Δ : List SigmaB0Form) → PKTWitList N (Δ.map .s0)
  | [] => PUnit.unit
  | _ :: Δ => PKTWitList.ofS0 N Δ

/-- `PKTWitList.ofS0` trivially satisfies `PKTWitOk`. -/
theorem PKTWitOk_ofS0 {N B D_W eW S : Nat} (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) :
    ∀ Δ : List SigmaB0Form, PKTWitOk B D_W eW S ρ E (Δ.map .s0) (PKTWitList.ofS0 N Δ)
  | [] => trivial
  | _ :: Δ => PKTWitOk_ofS0 ρ E Δ

/-- `pktTranslateS1List` on `Δ.map .s0` agrees identically with `Δ.map (pktTranslate ρ E)`. -/
theorem pktTranslateS1List_ofS0 {N : Nat} (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) :
    ∀ (Δ : List SigmaB0Form) (W : PKTWitList N (Δ.map .s0)),
      pktTranslateS1List ρ E (Δ.map .s0) W = Δ.map (pktTranslate ρ E)
  | [], _ => rfl
  | _ :: Δ, W => congrArg (_ :: ·) (pktTranslateS1List_ofS0 ρ E Δ W)

/-- Trivial dummy witness list for an arbitrary `Σ^B_1` succedent list `Δ`. -/
def PKTWitList.dummy {N : Nat} (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) :
    (Δ : List SigmaB1Form) → PKTWitList N Δ
  | [] => PUnit.unit
  | .s0 _ :: Δ => PKTWitList.dummy ρ E Δ
  | .bExStr _ t _ :: Δ =>
      (List.replicate (t.evalLen ρ (fun U => (E U).length)) (.const false),
       PKTWitList.dummy ρ E Δ)

/-- `PKTWitList.dummy` satisfies `PKTWitOk` for any `1 ≤ B` and `1 ≤ S`. -/
theorem PKTWitOk_dummy {N B D_W eW S : Nat} (hB : 1 ≤ B) (hS : 1 ≤ S)
    (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) :
    ∀ Δ : List SigmaB1Form, PKTWitOk B D_W eW S ρ E Δ (PKTWitList.dummy ρ E Δ)
  | [] => trivial
  | .s0 _ :: Δ => PKTWitOk_dummy hB hS ρ E Δ
  | .bExStr _ t _ :: Δ =>
      ⟨List.length_replicate, fun f hf => by
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf
        exact ⟨Nat.zero_le D_W, Nat.mul_pos (Nat.pow_pos hB) hS⟩,
       PKTWitOk_dummy hB hS ρ E Δ⟩

/-- Split a witness tuple across an append `Δ₁ ++ Δ₂`. -/
def PKTWitList.split {N : Nat} {Δ₂ : List SigmaB1Form} :
    (Δ₁ : List SigmaB1Form) → PKTWitList N (Δ₁ ++ Δ₂) → PKTWitList N Δ₁ × PKTWitList N Δ₂
  | [], W => (PUnit.unit, W)
  | .s0 _ :: Δ₁, W => PKTWitList.split Δ₁ W
  | .bExStr _ _ _ :: Δ₁, (F, W) =>
      let p := PKTWitList.split Δ₁ W
      ((F, p.1), p.2)

/-- Append two witness tuples across `Δ₁ ++ Δ₂`. -/
def PKTWitList.append {N : Nat} {Δ₂ : List SigmaB1Form} :
    (Δ₁ : List SigmaB1Form) → PKTWitList N Δ₁ → PKTWitList N Δ₂ → PKTWitList N (Δ₁ ++ Δ₂)
  | [], _, W₂ => W₂
  | .s0 _ :: Δ₁, W₁, W₂ => PKTWitList.append Δ₁ W₁ W₂
  | .bExStr _ _ _ :: Δ₁, (F, W₁), W₂ => (F, PKTWitList.append Δ₁ W₁ W₂)

private theorem PKTWitOk_split {N B D_W eW S : Nat} {ρ : Nat → Nat}
    {E : Nat → List (PKTFormula N)} {Δ₂ : List SigmaB1Form} :
    ∀ (Δ₁ : List SigmaB1Form) (W : PKTWitList N (Δ₁ ++ Δ₂)),
      PKTWitOk B D_W eW S ρ E (Δ₁ ++ Δ₂) W →
      PKTWitOk B D_W eW S ρ E Δ₁ (PKTWitList.split Δ₁ W).1 ∧
      PKTWitOk B D_W eW S ρ E Δ₂ (PKTWitList.split Δ₁ W).2
  | [], _, h => ⟨trivial, h⟩
  | .s0 _ :: Δ₁, W, h => PKTWitOk_split Δ₁ W h
  | .bExStr _ _ _ :: Δ₁, (_, W), ⟨hl, hF, hr⟩ =>
      let ⟨h1, h2⟩ := PKTWitOk_split Δ₁ W hr
      ⟨⟨hl, hF, h1⟩, h2⟩

private theorem PKTWitOk_append {N B D_W eW S : Nat} {ρ : Nat → Nat}
    {E : Nat → List (PKTFormula N)} {Δ₂ : List SigmaB1Form} :
    ∀ (Δ₁ : List SigmaB1Form) (W₁ : PKTWitList N Δ₁) (W₂ : PKTWitList N Δ₂),
      PKTWitOk B D_W eW S ρ E Δ₁ W₁ →
      PKTWitOk B D_W eW S ρ E Δ₂ W₂ →
      PKTWitOk B D_W eW S ρ E (Δ₁ ++ Δ₂) (PKTWitList.append Δ₁ W₁ W₂)
  | [], _, _, _, h2 => h2
  | .s0 _ :: Δ₁, W₁, W₂, h1, h2 => PKTWitOk_append Δ₁ W₁ W₂ h1 h2
  | .bExStr _ _ _ :: Δ₁, (_, W₁), W₂, ⟨hl, hF, hr⟩, h2 =>
      ⟨hl, hF, PKTWitOk_append Δ₁ W₁ W₂ hr h2⟩

private theorem pktTranslateS1List_append {N : Nat} (ρ : Nat → Nat)
    (E : Nat → List (PKTFormula N)) {Δ₂ : List SigmaB1Form} :
    ∀ (Δ₁ : List SigmaB1Form) (W₁ : PKTWitList N Δ₁) (W₂ : PKTWitList N Δ₂),
      pktTranslateS1List ρ E (Δ₁ ++ Δ₂) (PKTWitList.append Δ₁ W₁ W₂) =
        pktTranslateS1List ρ E Δ₁ W₁ ++ pktTranslateS1List ρ E Δ₂ W₂
  | [], _, _ => rfl
  | .s0 _ :: Δ₁, W₁, W₂ => congrArg (_ :: ·) (pktTranslateS1List_append ρ E Δ₁ W₁ W₂)
  | .bExStr _ _ _ :: Δ₁, (_, W₁), W₂ => congrArg (_ :: ·) (pktTranslateS1List_append ρ E Δ₁ W₁ W₂)

private theorem pktTranslateS1List_split {N : Nat} (ρ : Nat → Nat)
    (E : Nat → List (PKTFormula N)) {Δ₂ : List SigmaB1Form} :
    ∀ (Δ₁ : List SigmaB1Form) (W : PKTWitList N (Δ₁ ++ Δ₂)),
      pktTranslateS1List ρ E (Δ₁ ++ Δ₂) W =
        pktTranslateS1List ρ E Δ₁ (PKTWitList.split Δ₁ W).1 ++
        pktTranslateS1List ρ E Δ₂ (PKTWitList.split Δ₁ W).2
  | [], _ => rfl
  | .s0 _ :: Δ₁, W => congrArg (_ :: ·) (pktTranslateS1List_split ρ E Δ₁ W)
  | .bExStr _ _ _ :: Δ₁, (_, W) => congrArg (_ :: ·) (pktTranslateS1List_split ρ E Δ₁ W)

/-- Pointwise `pktIteList` combination of two witness tuples `W₁, W₂` under selector `c`. -/
def PKTWitList.ite {N : Nat} (c : PKTFormula N) :
    (Δ : List SigmaB1Form) → PKTWitList N Δ → PKTWitList N Δ → PKTWitList N Δ
  | [], _, _ => PUnit.unit
  | .s0 _ :: Δ, W₁, W₂ => PKTWitList.ite c Δ W₁ W₂
  | .bExStr _ _ _ :: Δ, (F₁, W₁), (F₂, W₂) =>
      (pktIteList c F₁ F₂, PKTWitList.ite c Δ W₁ W₂)

/-- `PKTWitOk` bound for `PKTWitList.ite c Δ W₁ W₂`. -/
theorem PKTWitOk_ite {N B D_W eW S dC eC : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    {ρ : Nat → Nat} {E : Nat → List (PKTFormula N)} {c : PKTFormula N}
    (hcD : c.depth ≤ D_W + dC) (hcS : c.size ≤ B ^ eC * S)
    {Δ : List SigmaB1Form} {W₁ W₂ : PKTWitList N Δ}
    (h1 : PKTWitOk B D_W eW S ρ E Δ W₁) (h2 : PKTWitOk B D_W eW S ρ E Δ W₂) :
    PKTWitOk B (D_W + dC + 2) (max eW eC + 3) S ρ E Δ (PKTWitList.ite c Δ W₁ W₂) := by
  induction Δ with
  | nil => trivial
  | cons δ Δ ih =>
      cases δ with
      | s0 _ => exact ih h1 h2
      | bExStr _ t _ =>
          rcases W₁ with ⟨F₁, W₁'⟩; rcases W₂ with ⟨F₂, W₂'⟩
          rcases h1 with ⟨hl1, hF1, hr1⟩; rcases h2 with ⟨hl2, hF2, hr2⟩
          refine ⟨?_, ?_, ih hr1 hr2⟩
          · dsimp only [pktIteList]
            rw [List.length_map, List.length_zip, hl1, hl2, Nat.min_self]
          · intro f hf
            dsimp only [pktIteList] at hf
            obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hf
            have ⟨ha1, ha2⟩ := hF1 a (List.of_mem_zip hab).1
            have ⟨hb1, hb2⟩ := hF2 b (List.of_mem_zip hab).2
            have hdp := depth_pktIte_le c a b
            have hsz := size_pktIte_le c a b
            have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
            have h1m : B ^ eW * S ≤ B ^ max eW eC * S :=
              Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
            have h2m : B ^ eC * S ≤ B ^ max eW eC * S :=
              Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
            have hpos : 1 ≤ B ^ max eW eC * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
            have hfin : 8 * (B ^ max eW eC * S) ≤ B ^ (max eW eC + 3) * S := by
              calc 8 * (B ^ max eW eC * S) ≤ B ^ 3 * (B ^ max eW eC * S) :=
                    Nat.mul_le_mul_right _ h8
                _ = B ^ (max eW eC + 3) * S := by
                    rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
            dsimp only; exact ⟨by omega, by omega⟩

/-- Maximum quantifier depth across all formulas inside a `Σ^B_1` list `Δ`. -/
def pktS1ListQDepth : List SigmaB1Form → Nat
  | [] => 0
  | .s0 φ :: Δ => max φ.qdepth (pktS1ListQDepth Δ)
  | .bExStr _ _ φ :: Δ => max φ.qdepth (pktS1ListQDepth Δ)

/-- Maximum `pktSizeExp` across all formulas inside a `Σ^B_1` list `Δ`. -/
def pktS1ListSizeExp : List SigmaB1Form → Nat
  | [] => 0
  | .s0 φ :: Δ => max (pktSizeExp φ) (pktS1ListSizeExp Δ)
  | .bExStr _ t φ :: Δ => max (max t.polyExp (pktSizeExp φ)) (pktS1ListSizeExp Δ)

/-- Depth bound for every formula in `pktTranslateS1List ρ E Δ W`. -/
theorem maxDepth_pktTranslateS1List_le {N B D D_W eW S : Nat}
    {ρ : Nat → Nat} {E : Nat → List (PKTFormula N)}
    (hE : PKTEnvBounded B D S E) (hDD : D ≤ D_W) :
    ∀ {Δ : List SigmaB1Form} {W : PKTWitList N Δ},
      PKTWitOk B D_W eW S ρ E Δ W →
      PKTFormula.depth.maxDepth (pktTranslateS1List ρ E Δ W) ≤ D_W + pktS1ListQDepth Δ
  | [], _, _ => Nat.zero_le _
  | .s0 φ :: Δ, W, hW => by
      have h1 := depth_pktTranslate_le hE φ ρ
      have h2 := maxDepth_pktTranslateS1List_le hE hDD (Δ := Δ) hW
      dsimp only [pktTranslateS1List, PKTFormula.depth.maxDepth, pktS1ListQDepth]; omega
  | .bExStr Y t φ :: Δ, (F, W), ⟨_, hF, hrest⟩ => by
      have h1 : (pktTranslate ρ (updateEnv E Y F) φ).depth ≤ D_W + φ.qdepth := by
        have hEb : PKTEnvBounded (max B F.length) D_W (max S (B ^ eW * S)) (updateEnv E Y F) :=
          ⟨fun U => by
            by_cases hUY : U = Y
            · subst hUY; rw [updateEnv_same]; exact Nat.le_max_right _ _
            · rw [updateEnv_ne _ _ hUY]; exact Nat.le_trans (hE.1 U) (Nat.le_max_left _ _),
           fun U f hf => by
            by_cases hUY : U = Y
            · subst hUY; rw [updateEnv_same] at hf
              exact ⟨(hF f hf).1, Nat.le_trans (hF f hf).2 (Nat.le_max_right _ _)⟩
            · rw [updateEnv_ne _ _ hUY] at hf
              exact ⟨Nat.le_trans (hE.2 U f hf).1 hDD,
                Nat.le_trans (hE.2 U f hf).2 (Nat.le_max_left _ _)⟩⟩
        exact depth_pktTranslate_le hEb φ ρ
      have h2 := maxDepth_pktTranslateS1List_le hE hDD hrest
      simp only [pktTranslateS1List, PKTFormula.depth.maxDepth, pktS1ListQDepth]; omega

/-- Polynomial size bound for `pktTranslateS1List ρ E Δ W`. -/
theorem sumSize_pktTranslateS1List_le {N B D D_W eW S : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S)
    {ρ : Nat → Nat} {E : Nat → List (PKTFormula N)}
    (hρ : ∀ x, ρ x ≤ B) (hE : PKTEnvBounded B D S E) (hDD : D ≤ D_W) :
    ∀ {Δ : List SigmaB1Form} {W : PKTWitList N Δ},
      PKTWitOk B D_W eW S ρ E Δ W →
      PKTFormula.size.sumSize (pktTranslateS1List ρ E Δ W) ≤
        Δ.length * (B ^ (max 1 (pktS1ListSizeExp Δ) * pktS1ListSizeExp Δ + eW) * S) := by
  intro Δ W hW
  induction Δ with
  | nil => simp [pktTranslateS1List, PKTFormula.size.sumSize]
  | cons δ Δ ih =>
      cases δ with
      | s0 φ =>
          have h1 := size_pktTranslate_le φ B D S hB hS ρ E hρ hE
          have h2 := ih hW
          let eM := pktS1ListSizeExp (.s0 φ :: Δ)
          let eT := pktS1ListSizeExp Δ
          have hφ_le : pktSizeExp φ ≤ max 1 eM * eM + eW := by
            have h1e : pktSizeExp φ ≤ eM := Nat.le_max_left _ _
            have h2e : eM ≤ max 1 eM * eM := Nat.le_mul_of_pos_left eM (by omega)
            omega
          have hT_le : max 1 eT * eT + eW ≤ max 1 eM * eM + eW := by
            have h1e : eT ≤ eM := Nat.le_max_right _ _
            have h2e : max 1 eT * eT ≤ max 1 eM * eM := Nat.mul_le_mul (by omega) h1e
            omega
          have h1' : (pktTranslate ρ E φ).size ≤ B ^ (max 1 eM * eM + eW) * S :=
            Nat.le_trans h1 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hφ_le))
          have h2' : PKTFormula.size.sumSize (pktTranslateS1List ρ E Δ W) ≤
              Δ.length * (B ^ (max 1 eM * eM + eW) * S) :=
            Nat.le_trans h2 (Nat.mul_le_mul_left Δ.length
              (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hT_le)))
          simp only [pktTranslateS1List, PKTFormula.size.sumSize, List.length_cons,
            Nat.add_mul, Nat.one_mul]
          dsimp only [eM] at h1' h2' ⊢; omega
      | bExStr Y t φ =>
          rcases W with ⟨F, W'⟩
          rcases hW with ⟨hlen, hF, hrest⟩
          let eM := pktS1ListSizeExp (.bExStr Y t φ :: Δ)
          let eT := pktS1ListSizeExp Δ
          let eB1 := max 1 eM
          let B₁ := B ^ eB1
          have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eB1]; omega) B
          have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
          have hFlen : F.length ≤ B₁ := by
            rw [hlen]
            exact Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
              (Nat.pow_le_pow_right (by omega) (by dsimp only [eB1, eM, pktS1ListSizeExp]; omega))
          have hS' : 1 ≤ B ^ eW * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
          have hE' : PKTEnvBounded B₁ D_W (B ^ eW * S) (updateEnv E Y F) :=
            pktEnvBounded_update
              (hE.mono hB1_ge hDD (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))) Y F hFlen hF
          have h1 := size_pktTranslate_le φ B₁ D_W (B ^ eW * S) hB1 hS' ρ (updateEnv E Y F)
            (fun x => Nat.le_trans (hρ x) hB1_ge) hE'
          have h1' : (pktTranslate ρ (updateEnv E Y F) φ).size ≤ B ^ (eB1 * eM + eW) * S := by
            have hpow : B₁ ^ pktSizeExp φ * (B ^ eW * S) = B ^ (eB1 * pktSizeExp φ + eW) * S := by
              dsimp only [B₁]; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
            rw [hpow] at h1
            have hexp : eB1 * pktSizeExp φ + eW ≤ eB1 * eM + eW := by
              have hle : pktSizeExp φ ≤ eM := by dsimp only [eM, pktS1ListSizeExp]; omega
              have := Nat.mul_le_mul_left eB1 hle; omega
            exact Nat.le_trans h1 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hexp))
          have h2 := ih hrest
          have hT_le : max 1 eT * eT + eW ≤ eB1 * eM + eW := by
            have h1e : eT ≤ eM := by dsimp only [eM, eT, pktS1ListSizeExp]; omega
            have h2e : max 1 eT * eT ≤ eB1 * eM := Nat.mul_le_mul (by dsimp only [eB1]; omega) h1e
            omega
          have h2' : PKTFormula.size.sumSize (pktTranslateS1List ρ E Δ W') ≤
              Δ.length * (B ^ (eB1 * eM + eW) * S) :=
            Nat.le_trans h2 (Nat.mul_le_mul_left Δ.length
              (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hT_le)))
          simp only [pktTranslateS1List, PKTFormula.size.sumSize, List.length_cons,
            Nat.add_mul, Nat.one_mul]
          dsimp only [eB1, eM] at h1' h2' ⊢; omega

/-- Pointwise congruence rewriting `pktTranslateS1List ρ E Δ W₁` (under `c :: Γ`) and
`pktTranslateS1List ρ E Δ W₂` (under `.neg c :: Γ`) into `pktTranslateS1List ρ E Δ (ite c Δ W₁ W₂)`. -/
private theorem pkt_s1_ite_congr (Δ : List SigmaB1Form) :
    ∃ (dC eC : Nat), ∀ (N B D D_W eW dCe eCe S d w : Nat),
      2 ≤ B → 1 ≤ S → D ≤ D_W →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N))
        (c : PKTFormula N) (Γ : List (PKTFormula N)) (W₁ W₂ : PKTWitList N Δ),
        (∀ x, ρ x ≤ B) →
        PKTEnvBounded B D S E →
        c.depth ≤ D_W + dCe →
        c.size ≤ B ^ eCe * S →
        PKTWitOk B D_W eW S ρ E Δ W₁ →
        PKTWitOk B D_W eW S ρ E Δ W₂ →
        max (PKTFormula.depth.maxDepth Γ) (D_W + dCe + dC) ≤ d →
        PKTFormula.size.sumSize Γ + B ^ (max 1 (pktS1ListSizeExp Δ) * (max eW eCe + eC)) * S + 32 ≤ w →
        (∀ p ∈ (pktTranslateS1List ρ E Δ W₁).zip
            (pktTranslateS1List ρ E Δ (PKTWitList.ite c Δ W₁ W₂)),
          PKTDerives ([] : CNF N) [] d w ⟨p.1 :: c :: Γ, [p.2]⟩
            (B ^ (max 1 (pktS1ListSizeExp Δ) * eC + 4))) ∧
        (∀ p ∈ (pktTranslateS1List ρ E Δ W₂).zip
            (pktTranslateS1List ρ E Δ (PKTWitList.ite c Δ W₁ W₂)),
          PKTDerives ([] : CNF N) [] d w ⟨p.1 :: .neg c :: Γ, [p.2]⟩
            (B ^ (max 1 (pktS1ListSizeExp Δ) * eC + 4))) := by
  induction Δ with
  | nil =>
      refine ⟨2, 4, ?_⟩
      intro N B D D_W eW dCe eCe S d w hB hS hDD ρ E c Γ W₁ W₂ hρ hE hcD hcS hW1 hW2 hd hw
      exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons δ Δ ih =>
      obtain ⟨dR, eR, hR⟩ := ih
      cases δ with
      | s0 φ =>
          refine ⟨max dR (φ.qdepth + 2), max eR (pktSizeExp φ + 4),
            fun N B D D_W eW dCe eCe S d w hB hS hDD ρ E c Γ W₁ W₂
              hρ hE hcD hcS hW1 hW2 hd hw => ?_⟩
          let eM := max 1 (pktS1ListSizeExp (.s0 φ :: Δ))
          let eT := max 1 (pktS1ListSizeExp Δ)
          have hw' : PKTFormula.size.sumSize Γ +
              B ^ (eM * (max eW eCe + max eR (pktSizeExp φ + 4))) * S + 32 ≤ w := hw
          have heTM : eT ≤ eM := by dsimp only [eT, eM, pktS1ListSizeExp]; omega
          have h1d : max (PKTFormula.depth.maxDepth Γ) (D_W + dCe + dR) ≤ d := by omega
          have h1w : PKTFormula.size.sumSize Γ +
              B ^ (eT * (max eW eCe + eR)) * S + 32 ≤ w := by
            have hle : eT * (max eW eCe + eR) ≤
                eM * (max eW eCe + max eR (pktSizeExp φ + 4)) :=
              Nat.mul_le_mul heTM (by omega)
            have hpow := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (n := B) (by omega) hle)
            omega
          obtain ⟨hr1, hr2⟩ := hR N B D D_W eW dCe eCe S d w hB hS hDD ρ E c Γ W₁ W₂
            hρ hE hcD hcS hW1 hW2 h1d h1w
          have hstep_le : B ^ (eT * eR + 4) ≤ B ^ (eM * max eR (pktSizeExp φ + 4) + 4) :=
            Nat.pow_le_pow_right (by omega) (by
              have := Nat.mul_le_mul heTM (Nat.le_max_left eR (pktSizeExp φ + 4)); omega)
          have hφ_dp : (pktTranslate ρ E φ).depth ≤ d := by
            have := depth_pktTranslate_le hE φ ρ; omega
          have hφ_sz : (pktTranslate ρ E φ).size ≤ B ^ (eM * (max eW eCe + max eR (pktSizeExp φ + 4))) * S := by
            have h1 := size_pktTranslate_le φ B D S hB hS ρ E hρ hE
            have hle : pktSizeExp φ ≤ eM * (max eW eCe + max eR (pktSizeExp φ + 4)) := by
              have h1e : pktSizeExp φ ≤ max eW eCe + max eR (pktSizeExp φ + 4) := by omega
              have h2e : max eW eCe + max eR (pktSizeExp φ + 4) ≤
                  eM * (max eW eCe + max eR (pktSizeExp φ + 4)) :=
                Nat.le_mul_of_pos_left _ (by dsimp only [eM]; omega)
              omega
            exact Nat.le_trans h1 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hle))
          have hc_sz' : c.size ≤ B ^ (eM * (max eW eCe + max eR (pktSizeExp φ + 4))) * S := by
            have hle : eCe ≤ eM * (max eW eCe + max eR (pktSizeExp φ + 4)) := by
              have h1e : eCe ≤ max eW eCe + max eR (pktSizeExp φ + 4) := by omega
              have h2e : max eW eCe + max eR (pktSizeExp φ + 4) ≤
                  eM * (max eW eCe + max eR (pktSizeExp φ + 4)) :=
                Nat.le_mul_of_pos_left _ (by dsimp only [eM]; omega)
              omega
            exact Nat.le_trans hcS (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hle))
          have hposB : 1 ≤ B ^ (eM * (max eW eCe + max eR (pktSizeExp φ + 4))) * S :=
            Nat.mul_pos (Nat.pow_pos (by omega)) hS
          --Wait: `2 * φ.size + c.size` needs `3 * B^(...)` -> handle directly with `PKTDerives.axRaw` + `struct`!
          have hax_sz_le : 2 * (pktTranslate ρ E φ).size + c.size + 4 ≤
              B ^ (eM * (max eW eCe + max eR (pktSizeExp φ + 4))) * S + 32 := by
            -- Note `pktSizeExp φ + 3 ≤ max eR (pktSizeExp φ + 4)` and `1 ≤ eM`!
            have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
            have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
            have hφ3 : 2 * (pktTranslate ρ E φ).size ≤
                B ^ (pktSizeExp φ + 1) * S := by
              have h1 := size_pktTranslate_le φ B D S hB hS ρ E hρ hE
              calc 2 * (pktTranslate ρ E φ).size ≤ B * (B ^ pktSizeExp φ * S) :=
                    Nat.mul_le_mul hB h1
                _ = B ^ (pktSizeExp φ + 1) * S := by
                    rw [← Nat.mul_assoc, Nat.mul_comm B, ← Nat.pow_succ]
            have hle1 : pktSizeExp φ + 2 ≤ eM * (max eW eCe + max eR (pktSizeExp φ + 4)) := by
              have h1e : pktSizeExp φ + 2 ≤ max eW eCe + max eR (pktSizeExp φ + 4) := by omega
              exact Nat.le_trans h1e (Nat.le_mul_of_pos_left _ (by dsimp only [eM]; omega))
            have hle2 : eCe + 1 ≤ eM * (max eW eCe + max eR (pktSizeExp φ + 4)) := by
              have h1e : eCe + 1 ≤ max eW eCe + max eR (pktSizeExp φ + 4) := by omega
              exact Nat.le_trans h1e (Nat.le_mul_of_pos_left _ (by dsimp only [eM]; omega))
            have hsum : B ^ (pktSizeExp φ + 1) * S + B ^ eCe * S ≤
                B ^ (eM * (max eW eCe + max eR (pktSizeExp φ + 4))) * S := by
              have ha : 2 * (B ^ (pktSizeExp φ + 1) * S) ≤
                  B ^ (pktSizeExp φ + 2) * S := by
                calc 2 * (B ^ (pktSizeExp φ + 1) * S) ≤ B * (B ^ (pktSizeExp φ + 1) * S) :=
                      Nat.mul_le_mul_right _ hB
                  _ = B ^ (pktSizeExp φ + 2) * S := by
                      rw [← Nat.mul_assoc, Nat.mul_comm B, ← Nat.pow_succ]
              have hb : 2 * (B ^ eCe * S) ≤ B ^ (eCe + 1) * S := by
                calc 2 * (B ^ eCe * S) ≤ B * (B ^ eCe * S) := Nat.mul_le_mul_right _ hB
                  _ = B ^ (eCe + 1) * S := by rw [← Nat.mul_assoc, Nat.mul_comm B, ← Nat.pow_succ]
              have ha' := Nat.le_trans ha (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hle1))
              have hb' := Nat.le_trans hb (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hle2))
              omega
            omega
          have hax : PKTDerives ([] : CNF N) [] d w
              ⟨[pktTranslate ρ E φ], [pktTranslate ρ E φ]⟩ 1 :=
            PKTDerives.axRaw _ hφ_dp (by omega)
          have h16 : 16 ≤ B ^ (eM * max eR (pktSizeExp φ + 4) + 4) :=
            Nat.le_trans (pow4_ge_16 hB) (Nat.pow_le_pow_right (by omega) (by omega))
          constructor
          · intro p hp
            dsimp only [pktTranslateS1List, PKTWitList.ite] at hp
            rcases List.mem_cons.mp hp with rfl | hrest
            · exact (PKTDerives.struct hax
                (fun _ hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                (fun _ hx => hx) (by dsimp only; vpkt_depth)
                (by dsimp only; vpkt_size)).steps_le (by dsimp only [eM] at h16; omega)
            · exact (hr1 p hrest).steps_le hstep_le
          · intro p hp
            dsimp only [pktTranslateS1List, PKTWitList.ite] at hp
            rcases List.mem_cons.mp hp with rfl | hrest
            · exact (PKTDerives.struct hax
                (fun _ hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                (fun _ hx => hx) (by dsimp only; vpkt_depth)
                (by dsimp only; vpkt_size)).steps_le (by dsimp only [eM] at h16; omega)
            · exact (hr2 p hrest).steps_le hstep_le
      | bExStr Y t φ =>
          obtain ⟨dPhi, ePhi, hPhi⟩ := pkt_env_congr φ
          let dHere := max dR (dPhi + 4)
          let eHere := max eR (ePhi + 8)
          refine ⟨dHere, eHere,
            fun N B D D_W eW dCe eCe S d w hB hS hDD ρ E c Γ W₁ W₂
              hρ hE hcD hcS hW1 hW2 hd hw => ?_⟩
          rcases W₁ with ⟨F₁, W₁'⟩
          rcases W₂ with ⟨F₂, W₂'⟩
          rcases hW1 with ⟨hl1, hF1, hrW1⟩
          rcases hW2 with ⟨hl2, hF2, hrW2⟩
          let eM := max 1 (pktS1ListSizeExp (.bExStr Y t φ :: Δ))
          let eT := max 1 (pktS1ListSizeExp Δ)
          have hw' : PKTFormula.size.sumSize Γ + B ^ (eM * (max eW eCe + eHere)) * S + 32 ≤ w := hw
          have heTM : eT ≤ eM := by dsimp only [eT, eM, pktS1ListSizeExp]; omega
          have h1d : max (PKTFormula.depth.maxDepth Γ) (D_W + dCe + dR) ≤ d := by
            dsimp only [dHere] at hd; omega
          have h1w : PKTFormula.size.sumSize Γ +
              B ^ (eT * (max eW eCe + eR)) * S + 32 ≤ w := by
            have hle : eT * (max eW eCe + eR) ≤ eM * (max eW eCe + eHere) :=
              Nat.mul_le_mul heTM (by dsimp only [eHere]; omega)
            have hpow := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (n := B) (by omega) hle)
            omega
          obtain ⟨hr1, hr2⟩ := hR N B D D_W eW dCe eCe S d w hB hS hDD ρ E c Γ W₁' W₂'
            hρ hE hcD hcS hrW1 hrW2 h1d h1w
          have hstep_r : B ^ (eT * eR + 4) ≤ B ^ (eM * eHere + 4) :=
            Nat.pow_le_pow_right (by omega) (by
              have := Nat.mul_le_mul heTM (Nat.le_max_left eR (ePhi + 8)); dsimp only [eHere]; omega)
          -- Apply `pkt_env_congr φ` to `E[Y ↦ F₁]` / `E[Y ↦ F₂]` vs `E[Y ↦ pktIteList c F₁ F₂]`!
          let F := pktIteList c F₁ F₂
          have hFlen : F.length = t.evalLen ρ (fun U => (E U).length) := by
            dsimp only [F, pktIteList]; rw [List.length_map, List.length_zip, hl1, hl2, Nat.min_self]
          let B₁ := B ^ eM
          have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eM]; omega) B
          have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
          have hFL_le : F.length ≤ B₁ := by
            rw [hFlen]
            exact Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
              (Nat.pow_le_pow_right (by omega) (by dsimp only [eM, pktS1ListSizeExp]; omega))
          let D₁ := D_W + dCe + 2
          let eW1 := max eW eCe + 3
          let S₁ := B ^ eW1 * S
          have hS1 : 1 ≤ S₁ := Nat.mul_pos (Nat.pow_pos (by omega)) hS
          have hF_b : ∀ f ∈ F, f.depth ≤ D₁ ∧ f.size ≤ S₁ := by
            intro f hf
            dsimp only [F, pktIteList] at hf
            obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hf
            have ⟨ha1, ha2⟩ := hF1 a (List.of_mem_zip hab).1
            have ⟨hb1, hb2⟩ := hF2 b (List.of_mem_zip hab).2
            have hdp := depth_pktIte_le c a b
            have hsz := size_pktIte_le c a b
            have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
            have h1m : B ^ eW * S ≤ B ^ max eW eCe * S :=
              Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
            have h2m : B ^ eCe * S ≤ B ^ max eW eCe * S :=
              Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
            have hpos : 1 ≤ B ^ max eW eCe * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
            have hfin : 8 * (B ^ max eW eCe * S) ≤ S₁ := by
              calc 8 * (B ^ max eW eCe * S) ≤ B ^ 3 * (B ^ max eW eCe * S) := Nat.mul_le_mul_right _ h8
                _ = S₁ := by dsimp only [S₁, eW1]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
            dsimp only; exact ⟨by dsimp only [D₁]; omega, by omega⟩
          have hEbase : PKTEnvBounded B₁ D₁ S₁ E :=
            hE.mono hB1_ge (by dsimp only [D₁]; omega)
              (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))
          have hF1_b : ∀ f ∈ F₁, f.depth ≤ D₁ ∧ f.size ≤ S₁ := fun f hf =>
            let ⟨hd1, hs1⟩ := hF1 f hf
            ⟨by dsimp only [D₁]; omega,
             Nat.le_trans hs1 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
               (by dsimp only [eW1]; omega)))⟩
          have hF2_b : ∀ f ∈ F₂, f.depth ≤ D₁ ∧ f.size ≤ S₁ := fun f hf =>
            let ⟨hd2, hs2⟩ := hF2 f hf
            ⟨by dsimp only [D₁]; omega,
             Nat.le_trans hs2 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
               (by dsimp only [eW1]; omega)))⟩
          have hE1 : PKTEnvBounded B₁ D₁ S₁ (updateEnv E Y F₁) :=
            pktEnvBounded_update hEbase Y F₁ (by rw [hl1, ← hFlen]; exact hFL_le) hF1_b
          have hE2 : PKTEnvBounded B₁ D₁ S₁ (updateEnv E Y F₂) :=
            pktEnvBounded_update hEbase Y F₂ (by rw [hl2, ← hFlen]; exact hFL_le) hF2_b
          have hEF : PKTEnvBounded B₁ D₁ S₁ (updateEnv E Y F) :=
            pktEnvBounded_update hEbase Y F hFL_le hF_b
          have hBigW : PKTFormula.size.sumSize Γ + 4 * c.size + 1 + 2 * (B₁ ^ ePhi * S₁) + 20 ≤ w := by
            have hpow : B₁ ^ ePhi * S₁ = B ^ (eM * ePhi + eW1) * S := by
              dsimp only [B₁, S₁]; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
            have hExp1 : eM * ePhi + eW1 + 2 ≤ eM * (max eW eCe + eHere) := by
              have h1e : eW1 + 2 ≤ eM * (max eW eCe + 5) :=
                Nat.le_trans (by dsimp only [eW1]; omega)
                  (Nat.le_mul_of_pos_left _ (by dsimp only [eM]; omega))
              have h2e : eM * ePhi + eM * (max eW eCe + 5) = eM * (ePhi + max eW eCe + 5) := by
                rw [← Nat.mul_add]; congr 1
              have h3e : eM * (ePhi + max eW eCe + 5) ≤ eM * (max eW eCe + eHere) :=
                Nat.mul_le_mul_left eM (by dsimp only [eHere]; omega)
              omega
            have hExpC : eCe + 3 ≤ eM * (max eW eCe + eHere) :=
              Nat.le_trans (by dsimp only [eHere]; omega)
                (Nat.le_mul_of_pos_left _ (by dsimp only [eM]; omega))
            have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
            have hA : 4 * (B₁ ^ ePhi * S₁) ≤ B ^ (eM * (max eW eCe + eHere)) * S := by
              rw [hpow]
              calc 4 * (B ^ (eM * ePhi + eW1) * S) ≤ B ^ 2 * (B ^ (eM * ePhi + eW1) * S) :=
                    Nat.mul_le_mul_right _ h4
                _ = B ^ (eM * ePhi + eW1 + 2) * S := by
                    rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 2), ← Nat.pow_add]
                _ ≤ B ^ (eM * (max eW eCe + eHere)) * S :=
                    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hExp1)
            have hC : 8 * c.size ≤ B ^ (eM * (max eW eCe + eHere)) * S := by
              calc 8 * c.size ≤ B ^ 3 * (B ^ eCe * S) := Nat.mul_le_mul (pow3_ge_8 hB) hcS
                _ = B ^ (eCe + 3) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
                _ ≤ B ^ (eM * (max eW eCe + eHere)) * S :=
                    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hExpC)
            omega
          have hstep_c : B₁ ^ ePhi * 16 ≤ B ^ (eM * eHere + 4) := by
            have h16 : 16 ≤ B ^ 4 := pow4_ge_16 hB
            have hpow : B₁ ^ ePhi = B ^ (eM * ePhi) := (Nat.pow_mul B eM ePhi).symm
            rw [hpow]
            calc B ^ (eM * ePhi) * 16 ≤ B ^ (eM * ePhi) * B ^ 4 := Nat.mul_le_mul_left _ h16
              _ = B ^ (eM * ePhi + 4) := (Nat.pow_add B _ 4).symm
              _ ≤ B ^ (eM * eHere + 4) := Nat.pow_le_pow_right (by omega) (by
                  have := Nat.mul_le_mul_left eM (show ePhi ≤ eHere by dsimp only [eHere]; omega)
                  omega)
          have hS1_pos : 1 ≤ S₁ := hS1
          have hB1Phi : 1 ≤ B₁ ^ ePhi := Nat.pow_pos (by omega)
          have hS1_le_big : S₁ ≤ B₁ ^ ePhi * S₁ := Nat.le_mul_of_pos_left S₁ hB1Phi
          -- Pointwise bit equivalences under `c :: Γ` and `.neg c :: Γ`
          have hbit_T : ∀ U k, k < (updateEnv E Y F₁ U).length →
              PKTDerives ([] : CNF N) [] d w
                ⟨(updateEnv E Y F₁ U).getD k (.const false) :: c :: Γ,
                 [(updateEnv E Y F U).getD k (.const false)]⟩ 16 ∧
              PKTDerives ([] : CNF N) [] d w
                ⟨(updateEnv E Y F U).getD k (.const false) :: c :: Γ,
                 [(updateEnv E Y F₁ U).getD k (.const false)]⟩ 16 := fun U k hk => by
            by_cases hUY : U = Y
            · subst hUY; simp only [updateEnv_same] at hk ⊢
              have hgetF : F.getD k (.const false) =
                  pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false)) :=
                pktIteList_getD c F₁ F₂ (hl1.trans hl2.symm) k hk
              rw [hgetF]
              have ⟨ha1, ha2⟩ := hF1_b (F₁.getD k (.const false)) (by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
                exact List.getElem_mem hk)
              have ⟨hb1, hb2⟩ := hF2_b (F₂.getD k (.const false)) (by
                have hk2 : k < F₂.length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
                exact List.getElem_mem hk2)
              have hIte_b := hF_b (F.getD k (.const false)) (by
                have hkF : k < F.length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkF, Option.getD_some]
                exact List.getElem_mem hkF)
              have hIte_dp : (pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false))).depth ≤ D₁ := by
                rw [← hgetF]; exact hIte_b.1
              have hIte_sz : (pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false))).size ≤ S₁ := by
                rw [← hgetF]; exact hIte_b.2
              have hIteW : 4 * c.size + 4 * (F₁.getD k (.const false)).size +
                  4 * (F₂.getD k (.const false)).size + 20 ≤ w := by
                have ha0 := (hF1 (F₁.getD k (.const false)) (by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
                  exact List.getElem_mem hk)).2
                have hb0 := (hF2 (F₂.getD k (.const false)) (by
                  have hk2 : k < F₂.length := by omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
                  exact List.getElem_mem hk2)).2
                have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
                have h1m : B ^ eW * S ≤ B ^ max eW eCe * S :=
                  Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
                have h8S : 8 * (B ^ max eW eCe * S) ≤ S₁ := by
                  calc 8 * (B ^ max eW eCe * S) ≤ B ^ 3 * (B ^ max eW eCe * S) := Nat.mul_le_mul_right _ h8
                    _ = S₁ := by dsimp only [S₁, eW1]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
                omega
              have hd_ite : max c.depth (max (F₁.getD k (.const false)).depth
                  (F₂.getD k (.const false)).depth) + 2 ≤ d := by
                have ha0 := (hF1 (F₁.getD k (.const false)) (by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
                  exact List.getElem_mem hk)).1
                have hb0 := (hF2 (F₂.getD k (.const false)) (by
                  have hk2 : k < F₂.length := by omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
                  exact List.getElem_mem hk2)).1
                dsimp only [dHere] at hd; omega
              have hintro := pkt_ite_true_intro (cnf := ([] : CNF N)) (avail := []) (d := d) (w := w)
                c (F₁.getD k (.const false)) (F₂.getD k (.const false)) hd_ite hIteW
              have helim := pkt_ite_true_elim (cnf := ([] : CNF N)) (avail := []) (d := d) (w := w)
                c (F₁.getD k (.const false)) (F₂.getD k (.const false)) hd_ite hIteW
              have hd_s1 : (⟨F₁.getD k (.const false) :: c :: Γ,
                  [pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false))]⟩ : PKTSequent N).depth ≤ d := by
                dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth, D₁, dHere] at hd hIte_dp ha1 ⊢
                clear * - hd hIte_dp ha1 hcD; omega
              have hs_s1 : (⟨F₁.getD k (.const false) :: c :: Γ,
                  [pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false))]⟩ : PKTSequent N).size ≤ w := by
                dsimp only [PKTSequent.size, PKTFormula.size.sumSize]
                clear * - ha2 hIte_sz hS1_le_big hBigW; omega
              have hd_s2 : (⟨pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false)) :: c :: Γ,
                  [F₁.getD k (.const false)]⟩ : PKTSequent N).depth ≤ d := by
                dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth, D₁, dHere] at hd hIte_dp ha1 ⊢
                clear * - hd hIte_dp ha1 hcD; omega
              have hs_s2 : (⟨pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false)) :: c :: Γ,
                  [F₁.getD k (.const false)]⟩ : PKTSequent N).size ≤ w := by
                dsimp only [PKTSequent.size, PKTFormula.size.sumSize]
                clear * - ha2 hIte_sz hS1_le_big hBigW; omega
              refine ⟨(PKTDerives.struct hintro
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                (fun _ hx => hx) hd_s1 hs_s1).steps_le (by omega),
                (PKTDerives.struct helim
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                (fun _ hx => hx) hd_s2 hs_s2).steps_le (by omega)⟩
            · simp only [updateEnv_ne _ _ hUY] at hk ⊢
              have ⟨hb1, hb2⟩ := hEbase.2 U ((E U).getD k (.const false)) (by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
                exact List.getElem_mem hk)
              have hax := PKTDerives.axRaw ((E U).getD k (.const false))
                (cnf := ([] : CNF N)) (avail := []) (d := d) (w := w)
                (by dsimp only [D₁, dHere] at hd hb1 ⊢; clear * - hd hb1; omega)
                (by clear * - hb2 hS1_le_big hBigW; omega)
              have hst : PKTDerives ([] : CNF N) [] d w
                  ⟨(E U).getD k (.const false) :: c :: Γ, [(E U).getD k (.const false)]⟩ 16 :=
                (PKTDerives.struct hax
                  (fun _ hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                  (fun _ hx => hx)
                  (by dsimp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth, D₁, dHere] at hd hb1 ⊢
                      clear * - hd hb1 hcD; omega)
                  (by dsimp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize]
                      clear * - hb2 hS1_le_big hBigW; omega)).steps_le (by omega)
              exact ⟨hst, hst⟩
          have hbit_F : ∀ U k, k < (updateEnv E Y F₂ U).length →
              PKTDerives ([] : CNF N) [] d w
                ⟨(updateEnv E Y F₂ U).getD k (.const false) :: .neg c :: Γ,
                 [(updateEnv E Y F U).getD k (.const false)]⟩ 16 ∧
              PKTDerives ([] : CNF N) [] d w
                ⟨(updateEnv E Y F U).getD k (.const false) :: .neg c :: Γ,
                 [(updateEnv E Y F₂ U).getD k (.const false)]⟩ 16 := fun U k hk => by
            by_cases hUY : U = Y
            · subst hUY; simp only [updateEnv_same] at hk ⊢
              have hk1 : k < F₁.length := by omega
              have hgetF : F.getD k (.const false) =
                  pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false)) :=
                pktIteList_getD c F₁ F₂ (hl1.trans hl2.symm) k hk1
              rw [hgetF]
              have ⟨ha1, ha2⟩ := hF1_b (F₁.getD k (.const false)) (by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
                exact List.getElem_mem hk1)
              have ⟨hb1, hb2⟩ := hF2_b (F₂.getD k (.const false)) (by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
                exact List.getElem_mem hk)
              have hIte_b := hF_b (F.getD k (.const false)) (by
                have hkF : k < F.length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkF, Option.getD_some]
                exact List.getElem_mem hkF)
              have hIte_dp : (pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false))).depth ≤ D₁ := by
                rw [← hgetF]; exact hIte_b.1
              have hIte_sz : (pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false))).size ≤ S₁ := by
                rw [← hgetF]; exact hIte_b.2
              have hIteW : 4 * c.size + 4 * (F₁.getD k (.const false)).size +
                  4 * (F₂.getD k (.const false)).size + 20 ≤ w := by
                have ha0 := (hF1 (F₁.getD k (.const false)) (by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
                  exact List.getElem_mem hk1)).2
                have hb0 := (hF2 (F₂.getD k (.const false)) (by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
                  exact List.getElem_mem hk)).2
                have h8 : 8 ≤ B ^ 3 := pow3_ge_8 hB
                have h1m : B ^ eW * S ≤ B ^ max eW eCe * S :=
                  Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
                have h8S : 8 * (B ^ max eW eCe * S) ≤ S₁ := by
                  calc 8 * (B ^ max eW eCe * S) ≤ B ^ 3 * (B ^ max eW eCe * S) := Nat.mul_le_mul_right _ h8
                    _ = S₁ := by dsimp only [S₁, eW1]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
                omega
              have hd_ite : max c.depth (max (F₁.getD k (.const false)).depth
                  (F₂.getD k (.const false)).depth) + 2 ≤ d := by
                have ha0 := (hF1 (F₁.getD k (.const false)) (by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
                  exact List.getElem_mem hk1)).1
                have hb0 := (hF2 (F₂.getD k (.const false)) (by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
                  exact List.getElem_mem hk)).1
                dsimp only [dHere] at hd; omega
              have hintro := pkt_ite_false_intro (cnf := ([] : CNF N)) (avail := []) (d := d) (w := w)
                c (F₁.getD k (.const false)) (F₂.getD k (.const false)) hd_ite hIteW
              have helim := pkt_ite_false_elim (cnf := ([] : CNF N)) (avail := []) (d := d) (w := w)
                c (F₁.getD k (.const false)) (F₂.getD k (.const false)) hd_ite hIteW
              have hd_s1 : (⟨F₂.getD k (.const false) :: .neg c :: Γ,
                  [pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false))]⟩ : PKTSequent N).depth ≤ d := by
                dsimp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth,
                  D₁, dHere] at hd hIte_dp hb1 ⊢
                clear * - hd hIte_dp hb1 hcD; omega
              have hs_s1 : (⟨F₂.getD k (.const false) :: .neg c :: Γ,
                  [pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false))]⟩ : PKTSequent N).size ≤ w := by
                dsimp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize]
                clear * - hb2 hIte_sz hS1_le_big hBigW; omega
              have hd_s2 : (⟨pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false)) :: .neg c :: Γ,
                  [F₂.getD k (.const false)]⟩ : PKTSequent N).depth ≤ d := by
                dsimp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth,
                  D₁, dHere] at hd hIte_dp hb1 ⊢
                clear * - hd hIte_dp hb1 hcD; omega
              have hs_s2 : (⟨pktIte c (F₁.getD k (.const false)) (F₂.getD k (.const false)) :: .neg c :: Γ,
                  [F₂.getD k (.const false)]⟩ : PKTSequent N).size ≤ w := by
                dsimp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize]
                clear * - hb2 hIte_sz hS1_le_big hBigW; omega
              refine ⟨(PKTDerives.struct hintro
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                (fun _ hx => hx) hd_s1 hs_s1).steps_le (by omega),
                (PKTDerives.struct helim
                (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                (fun _ hx => hx) hd_s2 hs_s2).steps_le (by omega)⟩
            · simp only [updateEnv_ne _ _ hUY] at hk ⊢
              have ⟨hb1, hb2⟩ := hEbase.2 U ((E U).getD k (.const false)) (by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
                exact List.getElem_mem hk)
              have hax := PKTDerives.axRaw ((E U).getD k (.const false))
                (cnf := ([] : CNF N)) (avail := []) (d := d) (w := w)
                (by dsimp only [D₁, dHere] at hd hb1 ⊢; clear * - hd hb1; omega)
                (by clear * - hb2 hS1_le_big hBigW; omega)
              have hst : PKTDerives ([] : CNF N) [] d w
                  ⟨(E U).getD k (.const false) :: .neg c :: Γ, [(E U).getD k (.const false)]⟩ 16 :=
                (PKTDerives.struct hax
                  (fun _ hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                  (fun _ hx => hx)
                  (by dsimp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth, D₁, dHere] at hd hb1 ⊢
                      clear * - hd hb1 hcD; omega)
                  (by dsimp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize]
                      clear * - hb2 hS1_le_big hBigW; omega)).steps_le (by omega)
              exact ⟨hst, hst⟩
          have hcongrT := (hPhi N B₁ D₁ S₁ 16 d w hB1 hS1 (by decide) ρ
            (updateEnv E Y F₁) (updateEnv E Y F) (c :: Γ)
            (fun x => Nat.le_trans (hρ x) hB1_ge) hE1 hEF
            (fun U => by by_cases hUY : U = Y <;> simp [updateEnv, hUY, hl1, hFlen])
            hbit_T
            (by dsimp only [D₁, dHere, PKTFormula.depth.maxDepth] at hd ⊢; omega)
            (by dsimp only [PKTFormula.size.sumSize]; omega)).1
          have hcongrF := (hPhi N B₁ D₁ S₁ 16 d w hB1 hS1 (by decide) ρ
            (updateEnv E Y F₂) (updateEnv E Y F) (.neg c :: Γ)
            (fun x => Nat.le_trans (hρ x) hB1_ge) hE2 hEF
            (fun U => by by_cases hUY : U = Y <;> simp [updateEnv, hUY, hl2, hFlen])
            hbit_F
            (by dsimp only [D₁, dHere, PKTFormula.depth.maxDepth, PKTFormula.depth] at hd ⊢; omega)
            (by dsimp only [PKTFormula.size.sumSize, PKTFormula.size]; omega)).1
          constructor
          · intro p hp
            dsimp only [pktTranslateS1List, PKTWitList.ite] at hp
            rcases List.mem_cons.mp hp with rfl | hrest
            · exact hcongrT.steps_le hstep_c
            · exact (hr1 p hrest).steps_le hstep_r
          · intro p hp
            dsimp only [pktTranslateS1List, PKTWitList.ite] at hp
            rcases List.mem_cons.mp hp with rfl | hrest
            · exact hcongrF.steps_le hstep_c
            · exact (hr2 p hrest).steps_le hstep_r

set_option maxHeartbeats 400000 in
private theorem pkt_combine_cut_ite (Γ : List SigmaB0Form) (Δ : List SigmaB1Form)
    (dW₁ eW₁ dP₁ eP₁ eK₁ dW₂ eW₂ dP₂ eP₂ eK₂ dC eC : Nat) :
    ∃ (dW eW dP eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) (c : PKTFormula N)
        (W₁ W₂ : PKTWitList N Δ),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E →
        c.depth ≤ D + dC → c.size ≤ B ^ eC * S →
        PKTWitOk B (D + dW₁) eW₁ S ρ E Δ W₁ →
        PKTWitOk B (D + dW₂) eW₂ S ρ E Δ W₂ →
        PKTDerives ([] : CNF N) [] (D + dP₁) (B ^ eP₁ * S)
          ⟨Γ.map (pktTranslate ρ E), c :: pktTranslateS1List ρ E Δ W₁⟩ (B ^ eK₁) →
        PKTDerives ([] : CNF N) [] (D + dP₂) (B ^ eP₂ * S)
          ⟨c :: Γ.map (pktTranslate ρ E), pktTranslateS1List ρ E Δ W₂⟩ (B ^ eK₂) →
        PKTWitOk B (D + dW) eW S ρ E Δ (PKTWitList.ite c Δ W₂ W₁) ∧
        PKTDerives ([] : CNF N) [] (D + dP) (B ^ eP * S)
          ⟨Γ.map (pktTranslate ρ E), pktTranslateS1List ρ E Δ (PKTWitList.ite c Δ W₂ W₁)⟩
          (B ^ eK) := by
  obtain ⟨dCong, eCong, hCong⟩ := pkt_s1_ite_congr Δ
  let dW0 := max dW₁ dW₂
  let eW0 := max eW₁ eW₂
  let dW := dW0 + dC + 2
  let eW := max eW0 eC + 3
  let eS1 := max 1 (pktS1ListSizeExp Δ)
  let dP := max (max dP₁ dP₂)
    (max (max (pktListQDepth Γ) (dW + pktS1ListQDepth Δ)) (dW0 + dC + dCong + 2))
  let eBase := max (max eP₁ eP₂)
    (max (max (pktListSizeExp Γ) eC)
      (max (eS1 * pktS1ListSizeExp Δ + eW) (eS1 * (max eW0 eC + eCong))))
  let eP := eBase + Δ.length + 7
  let kM := max (max eK₁ eK₂) (eS1 * eCong + 4)
  let eK := kM + Δ.length + 6
  refine ⟨dW, eW, dP, eP, eK,
    fun N B D S hB hS ρ E c W₁ W₂ hρ hE hcD hcS hW1 hW2 hder1 hder2 => ?_⟩
  have hW1' : PKTWitOk B (D + dW0) eW0 S ρ E Δ W₁ :=
    hW1.mono (Nat.le_refl B) (by dsimp only [dW0]; omega) (Nat.le_max_left _ _) (Nat.le_refl S) (by omega)
  have hW2' : PKTWitOk B (D + dW0) eW0 S ρ E Δ W₂ :=
    hW2.mono (Nat.le_refl B) (by dsimp only [dW0]; omega) (Nat.le_max_right _ _) (Nat.le_refl S) (by omega)
  have hWite : PKTWitOk B (D + dW) eW S ρ E Δ (PKTWitList.ite c Δ W₂ W₁) := by
    have h := PKTWitOk_ite hB hS (D_W := D + dW0) (dC := dC) (eW := eW0) (eC := eC)
      (by omega) hcS hW2' hW1'
    simpa only [dW, eW, Nat.add_assoc] using h
  refine ⟨hWite, ?_⟩
  let W := B ^ eP * S
  let d := D + dP
  let Γ' := Γ.map (pktTranslate ρ E)
  let Δ₁' := pktTranslateS1List ρ E Δ W₁
  let Δ₂' := pktTranslateS1List ρ E Δ W₂
  let ΔI' := pktTranslateS1List ρ E Δ (PKTWitList.ite c Δ W₂ W₁)
  have hW1_le : B ^ eP₁ * S ≤ W :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eP, eBase]; omega))
  have hW2_le : B ^ eP₂ * S ≤ W :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eP, eBase]; omega))
  have hΓ_dp : PKTFormula.depth.maxDepth Γ' ≤ D + pktListQDepth Γ :=
    maxDepth_map_pktTranslate_le hE ρ Γ
  have hΔ1_dp : PKTFormula.depth.maxDepth Δ₁' ≤ D + dW + pktS1ListQDepth Δ := by
    have := maxDepth_pktTranslateS1List_le hE (by omega : D ≤ D + dW0) hW1'
    dsimp only [Δ₁', dW]; omega
  have hΔ2_dp : PKTFormula.depth.maxDepth Δ₂' ≤ D + dW + pktS1ListQDepth Δ := by
    have := maxDepth_pktTranslateS1List_le hE (by omega : D ≤ D + dW0) hW2'
    dsimp only [Δ₂', dW]; omega
  have hΔI_dp : PKTFormula.depth.maxDepth ΔI' ≤ D + dW + pktS1ListQDepth Δ :=
    maxDepth_pktTranslateS1List_le hE (by omega : D ≤ D + dW) hWite
  have hLenPow : Δ.length + 1 ≤ B ^ (Δ.length + 1) := by
    have h2 : Δ.length + 1 ≤ 2 ^ (Δ.length + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
    exact Nat.le_trans h2 (Nat.pow_le_pow_left hB _)
  have hU_ge : 64 * (B ^ (eBase + Δ.length + 1) * S) ≤ W := by
    have h64 : 64 ≤ B ^ 6 := Nat.pow_le_pow_left hB 6
    calc 64 * (B ^ (eBase + Δ.length + 1) * S)
          ≤ B ^ 6 * (B ^ (eBase + Δ.length + 1) * S) := Nat.mul_le_mul_right _ h64
      _ = W := by
          dsimp only [W, eP]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 6), ← Nat.pow_add]
  have hPosU : 1 ≤ B ^ (eBase + Δ.length + 1) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hΓ_sz : PKTFormula.size.sumSize Γ' ≤ B ^ (eBase + Δ.length + 1) * S :=
    Nat.le_trans (sumSize_map_pktTranslate_le hB hS ρ E hρ hE Γ)
      (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega)))
  have hc_sz : c.size ≤ B ^ (eBase + Δ.length + 1) * S :=
    Nat.le_trans hcS (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega)))
  have hΔ_sz_bound : ∀ {W0 : PKTWitList N Δ}, PKTWitOk B (D + dW) eW S ρ E Δ W0 →
      PKTFormula.size.sumSize (pktTranslateS1List ρ E Δ W0) ≤ B ^ (eBase + Δ.length + 1) * S :=
    fun {W0} hW0 => by
      have h1 := sumSize_pktTranslateS1List_le hB hS hρ hE (by omega : D ≤ D + dW) hW0
      have h2 : B ^ (eS1 * pktS1ListSizeExp Δ + eW) * S ≤ B ^ eBase * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega))
      calc PKTFormula.size.sumSize (pktTranslateS1List ρ E Δ W0)
            ≤ Δ.length * (B ^ (eS1 * pktS1ListSizeExp Δ + eW) * S) := h1
        _ ≤ B ^ (Δ.length + 1) * (B ^ eBase * S) := Nat.mul_le_mul (by omega) h2
        _ = B ^ (eBase + Δ.length + 1) * S := by
            rw [← Nat.mul_assoc, Nat.mul_comm (B ^ (Δ.length + 1)), ← Nat.pow_add, Nat.add_assoc]
  have hΔ1_sz : PKTFormula.size.sumSize Δ₁' ≤ B ^ (eBase + Δ.length + 1) * S :=
    hΔ_sz_bound (hW1'.mono (Nat.le_refl B) (by dsimp only [dW]; omega) (by dsimp only [eW]; omega)
      (Nat.le_refl S) (by omega))
  have hΔ2_sz : PKTFormula.size.sumSize Δ₂' ≤ B ^ (eBase + Δ.length + 1) * S :=
    hΔ_sz_bound (hW2'.mono (Nat.le_refl B) (by dsimp only [dW]; omega) (by dsimp only [eW]; omega)
      (Nat.le_refl S) (by omega))
  have hΔI_sz : PKTFormula.size.sumSize ΔI' ≤ B ^ (eBase + Δ.length + 1) * S := hΔ_sz_bound hWite
  have hCongW : PKTFormula.size.sumSize Γ' + B ^ (eS1 * (max eW0 eC + eCong)) * S + 32 ≤ W := by
    have h1 : B ^ (eS1 * (max eW0 eC + eCong)) * S ≤ B ^ (eBase + Δ.length + 1) * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega))
    dsimp only [eS1] at h1 ⊢; omega
  obtain ⟨hPairT, hPairF⟩ := hCong N B D (D + dW0) eW0 dC eC S d W hB hS (by omega)
    ρ E c Γ' W₂ W₁ hρ hE (by omega) hcS hW2' hW1'
    (by dsimp only [d, dP]; omega) hCongW
  have hd1 := hder1.mono (fun _ ha => ha) (d' := d) (by dsimp only [d, dP]; omega) hW1_le (Nat.le_refl _)
  have hd2 := hder2.mono (fun _ ha => ha) (d' := d) (by dsimp only [d, dP]; omega) hW2_le (Nat.le_refl _)
  have hd1_neg : PKTDerives ([] : CNF N) [] d W ⟨.neg c :: Γ', Δ₁'⟩ (B ^ eK₁ + 1) :=
    PKTDerives.negL c hd1 (by dsimp only [d, dP]; vpkt_depth) (by vpkt_size)
  have hrew1 := pkt_map_rhs_under_hyp (by rw [pktTranslateS1List_length, pktTranslateS1List_length]) hd1_neg hPairF
    (by
      change (⟨.neg c :: Γ', Δ₁' ++ ΔI'⟩ : PKTSequent N).depth ≤ d
      rw [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, PKTFormula.maxDepth_append]
      dsimp only [d, dP]; omega)
    (by
      change (⟨.neg c :: Γ', Δ₁' ++ ΔI'⟩ : PKTSequent N).size ≤ W
      rw [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size, PKTFormula.sumSize_append]; omega)
  have hrew2 := pkt_map_rhs_under_hyp (by rw [pktTranslateS1List_length, pktTranslateS1List_length]) hd2 hPairT
    (by
      change (⟨c :: Γ', Δ₂' ++ ΔI'⟩ : PKTSequent N).depth ≤ d
      rw [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.maxDepth_append]
      dsimp only [d, dP]; omega)
    (by
      change (⟨c :: Γ', Δ₂' ++ ΔI'⟩ : PKTSequent N).size ≤ W
      rw [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.sumSize_append]; omega)
  have hrew2_neg : PKTDerives ([] : CNF N) [] d W ⟨Γ', .neg c :: ΔI'⟩
      (B ^ eK₂ + 1 + Δ₂'.length * (B ^ (eS1 * eCong + 4) + 5) + 1) :=
    PKTDerives.negR c hrew2 (by dsimp only [d, dP]; vpkt_depth) (by vpkt_size)
  have hcut := PKTDerives.cutGen (.neg c) hrew2_neg hrew1
    (fun _ ha => ha) (fun _ ha => ha) (fun _ ha => ha) (fun _ ha => ha)
    (by dsimp only [d, dP, PKTFormula.depth]; omega)
    (by dsimp only [d, dP]; vpkt_depth)
    (by dsimp only [PKTSequent.size, PKTFormula.size]; omega)
  refine hcut.steps_le ?_
  have hL1 : Δ₁'.length = Δ.length := pktTranslateS1List_length ρ E Δ W₁
  have hL2 : Δ₂'.length = Δ.length := pktTranslateS1List_length ρ E Δ W₂
  rw [hL1, hL2]
  have hk1_le : B ^ eK₁ ≤ B ^ kM := Nat.pow_le_pow_right (by omega) (by dsimp only [kM]; omega)
  have hk2_le : B ^ eK₂ ≤ B ^ kM := Nat.pow_le_pow_right (by omega) (by dsimp only [kM]; omega)
  have hkc_le : B ^ (eS1 * eCong + 4) ≤ B ^ kM :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hposM : 1 ≤ B ^ kM := Nat.pow_pos (by omega)
  have hposL : 1 ≤ B ^ (kM + Δ.length + 1) := Nat.pow_pos (by omega)
  have hmul : Δ.length * (B ^ (eS1 * eCong + 4) + 5) ≤ 6 * B ^ (kM + Δ.length + 1) := by
    have h1 := Nat.mul_le_mul (show Δ.length ≤ B ^ (Δ.length + 1) by omega)
      (show B ^ (eS1 * eCong + 4) + 5 ≤ 6 * B ^ kM by omega)
    have heq : B ^ (Δ.length + 1) * (6 * B ^ kM) = 6 * B ^ (kM + Δ.length + 1) := by
      rw [Nat.mul_left_comm, Nat.mul_comm (B ^ (Δ.length + 1)), ← Nat.pow_add, Nat.add_assoc]
    omega
  have hMle : B ^ kM ≤ B ^ (kM + Δ.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h32 : 32 ≤ B ^ 5 := Nat.pow_le_pow_left hB 5
  calc _ ≤ 32 * B ^ (kM + Δ.length + 1) := by dsimp only [eS1] at hmul ⊢; omega
    _ ≤ B ^ 5 * B ^ (kM + Δ.length + 1) := Nat.mul_le_mul_right _ h32
    _ = B ^ eK := by dsimp only [eK]; rw [Nat.mul_comm, ← Nat.pow_add]

private theorem pktTranslateS1List_updateStr_unused {N : Nat} (Z : Nat) (F : List (PKTFormula N))
    (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) :
    ∀ (Δ : List SigmaB1Form) (W : PKTWitList N Δ),
      (∀ δ ∈ Δ, δ.hasStrVar Z = false) →
      pktTranslateS1List ρ (updateEnv E Z F) Δ W = pktTranslateS1List ρ E Δ W
  | [], _, _ => rfl
  | .s0 φ :: Δ, W, hZ => by
      have hφ : φ.hasStrVar Z = false := hZ (.s0 φ) List.mem_cons_self
      simp only [pktTranslateS1List, pktTranslate_updateStr_unused Z F E φ ρ hφ,
        pktTranslateS1List_updateStr_unused Z F ρ E Δ W (fun δ hδ => hZ δ (List.mem_cons_of_mem _ hδ))]
  | .bExStr Y t φ :: Δ, (G, W), hZ => by
      have h0 := hZ (.bExStr Y t φ) List.mem_cons_self
      simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h0
      have hswap : updateEnv (updateEnv E Z F) Y G = updateEnv (updateEnv E Y G) Z F := by
        funext U
        by_cases hUY : U = Y
        · subst hUY; rw [updateEnv_same, updateEnv_ne _ _ h0.1.1, updateEnv_same]
        · by_cases hUZ : U = Z
          · subst hUZ; rw [updateEnv_ne _ _ (Ne.symm h0.1.1), updateEnv_same, updateEnv_same]
          · simp [updateEnv, hUY, hUZ]
      simp only [pktTranslateS1List, hswap,
        pktTranslate_updateStr_unused Z F (updateEnv E Y G) φ ρ h0.2,
        pktTranslateS1List_updateStr_unused Z F ρ E Δ W (fun δ hδ => hZ δ (List.mem_cons_of_mem _ hδ))]

private theorem PKTWitOk_updateStr_unused {N B D_W eW S : Nat} (Z : Nat) (F : List (PKTFormula N))
    (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) :
    ∀ (Δ : List SigmaB1Form) (W : PKTWitList N Δ),
      (∀ δ ∈ Δ, δ.hasStrVar Z = false) →
      PKTWitOk B D_W eW S ρ (updateEnv E Z F) Δ W →
      PKTWitOk B D_W eW S ρ E Δ W
  | [], _, _, _ => trivial
  | .s0 _ :: Δ, W, hZ, hW =>
      PKTWitOk_updateStr_unused Z F ρ E Δ W (fun δ hδ => hZ δ (List.mem_cons_of_mem _ hδ)) hW
  | .bExStr Y t φ :: Δ, (G, W), hZ, ⟨hl, hG, hr⟩ => by
      have h0 := hZ (.bExStr Y t φ) List.mem_cons_self
      simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff] at h0
      have hLeq : (fun U => (updateEnv E Z F U).length) =
          updateEnv (fun U => (E U).length) Z F.length := by
        funext U; by_cases hU : U = Z <;> simp [updateEnv, hU]
      rw [hLeq, evalLen_updateStr_unused Z F.length ρ _ t h0.1.2] at hl
      exact ⟨hl, hG,
        PKTWitOk_updateStr_unused Z F ρ E Δ W (fun δ hδ => hZ δ (List.mem_cons_of_mem _ hδ)) hr⟩

private theorem pktTranslate_renameStr_update {N : Nat} (Y Z : Nat) (F : List (PKTFormula N))
    (φ : SigmaB0Form) (hZY : Z = Y ∨ φ.hasStrVar Z = false)
    (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)) :
    pktTranslate ρ (updateEnv E Z F) (sigmaB0RenameStr Y Z φ) =
      pktTranslate ρ (updateEnv E Y F) φ := by
  rw [pktTranslate_renameStr Y Z (updateEnv E Z F) φ ρ, updateEnv_same]
  rcases hZY with rfl | hZφ
  · have heq : updateEnv (updateEnv E Z F) Z F = updateEnv E Z F := by
      funext U; by_cases hU : U = Z <;> simp [updateEnv, hU]
    rw [heq]
  · by_cases hEq : Z = Y
    · subst hEq
      have heq : updateEnv (updateEnv E Z F) Z F = updateEnv E Z F := by
        funext U; by_cases hU : U = Z <;> simp [updateEnv, hU]
      rw [heq]
    · have hswap : updateEnv (updateEnv E Z F) Y F = updateEnv (updateEnv E Y F) Z F := by
        funext U
        by_cases hUY : U = Y
        · subst hUY; rw [updateEnv_same, updateEnv_ne _ _ (Ne.symm hEq), updateEnv_same]
        · by_cases hUZ : U = Z
          · subst hUZ; simp [updateEnv, hUY]
          · simp [updateEnv, hUY, hUZ]
      rw [hswap, pktTranslate_updateStr_unused Z F (updateEnv E Y F) φ ρ hZφ]

private theorem pkt_s1_seq_bounds {N B D D_W eW S : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    {ρ : Nat → Nat} {E : Nat → List (PKTFormula N)}
    (hρ : ∀ x, ρ x ≤ B) (hE : PKTEnvBounded B D S E) (hDD : D ≤ D_W)
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} {W : PKTWitList N Δ}
    (hW : PKTWitOk B D_W eW S ρ E Δ W) {d eBase : Nat}
    (hd : max (D + pktListQDepth Γ) (D_W + pktS1ListQDepth Δ) ≤ d)
    (heΓ : pktListSizeExp Γ ≤ eBase)
    (heΔ : max 1 (pktS1ListSizeExp Δ) * pktS1ListSizeExp Δ + eW ≤ eBase) :
    (⟨Γ.map (pktTranslate ρ E), pktTranslateS1List ρ E Δ W⟩ : PKTSequent N).depth ≤ d ∧
    (⟨Γ.map (pktTranslate ρ E), pktTranslateS1List ρ E Δ W⟩ : PKTSequent N).size ≤
      B ^ (eBase + Δ.length + 4) * S := by
  refine ⟨?_, ?_⟩
  · have h1 := maxDepth_map_pktTranslate_le hE ρ Γ
    have h2 := maxDepth_pktTranslateS1List_le hE hDD (Δ := Δ) hW
    dsimp only [PKTSequent.depth]; omega
  · have h1 := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Γ
    have h2 := sumSize_pktTranslateS1List_le hB hS hρ hE hDD hW
    have hLenPow : Δ.length + 1 ≤ B ^ (Δ.length + 1) :=
      Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hB _)
    have h1m : B ^ pktListSizeExp Γ * S ≤ B ^ (eBase + Δ.length + 1) * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
    have h2m : Δ.length * (B ^ (max 1 (pktS1ListSizeExp Δ) * pktS1ListSizeExp Δ + eW) * S) ≤
        B ^ (eBase + Δ.length + 1) * S := by
      calc _ ≤ B ^ (Δ.length + 1) * (B ^ eBase * S) :=
            Nat.mul_le_mul (by omega)
              (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) heΔ))
        _ = B ^ (eBase + Δ.length + 1) * S := by
            rw [← Nat.mul_assoc, Nat.mul_comm (B ^ (Δ.length + 1)), ← Nat.pow_add, Nat.add_assoc]
    have hpos : 1 ≤ B ^ (eBase + Δ.length + 1) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hfin : 8 * (B ^ (eBase + Δ.length + 1) * S) ≤ B ^ (eBase + Δ.length + 4) * S := by
      calc _ ≤ B ^ 3 * (B ^ (eBase + Δ.length + 1) * S) := Nat.mul_le_mul_right _ (pow3_ge_8 hB)
        _ = B ^ (eBase + Δ.length + 4) * S := by
            rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    dsimp only [PKTSequent.size]; omega

private def PKTWitList.swapHead {N : Nat} :
    ∀ (δ₁ δ₂ : SigmaB1Form) {Δ : List SigmaB1Form},
      PKTWitList N (δ₁ :: δ₂ :: Δ) → PKTWitList N (δ₂ :: δ₁ :: Δ)
  | .s0 _, .s0 _, _, W => W
  | .s0 _, .bExStr _ _ _, _, W => W
  | .bExStr _ _ _, .s0 _, _, W => W
  | .bExStr _ _ _, .bExStr _ _ _, _, (F₁, F₂, W) => (F₂, F₁, W)

private theorem PKTWitOk_swapHead {N B D_W eW S : Nat} {ρ : Nat → Nat}
    {E : Nat → List (PKTFormula N)} :
    ∀ (δ₁ δ₂ : SigmaB1Form) {Δ : List SigmaB1Form} (W : PKTWitList N (δ₁ :: δ₂ :: Δ)),
      PKTWitOk B D_W eW S ρ E (δ₁ :: δ₂ :: Δ) W →
      PKTWitOk B D_W eW S ρ E (δ₂ :: δ₁ :: Δ) (PKTWitList.swapHead δ₁ δ₂ W)
  | .s0 _, .s0 _, _, _, h => h
  | .s0 _, .bExStr _ _ _, _, _, h => h
  | .bExStr _ _ _, .s0 _, _, _, h => h
  | .bExStr _ _ _, .bExStr _ _ _, _, (_, _, _), ⟨hl1, hF1, hl2, hF2, hW⟩ =>
      ⟨hl2, hF2, hl1, hF1, hW⟩

private theorem pktTranslateS1List_swapHead {N : Nat} (ρ : Nat → Nat)
    (E : Nat → List (PKTFormula N)) :
    ∀ (δ₁ δ₂ : SigmaB1Form) {Δ : List SigmaB1Form} (W : PKTWitList N (δ₁ :: δ₂ :: Δ)),
      ∃ a b rest,
        pktTranslateS1List ρ E (δ₁ :: δ₂ :: Δ) W = a :: b :: rest ∧
        pktTranslateS1List ρ E (δ₂ :: δ₁ :: Δ) (PKTWitList.swapHead δ₁ δ₂ W) = b :: a :: rest
  | .s0 _, .s0 _, _, _ => ⟨_, _, _, rfl, rfl⟩
  | .s0 _, .bExStr _ _ _, _, (_, _) => ⟨_, _, _, rfl, rfl⟩
  | .bExStr _ _ _, .s0 _, _, (_, _) => ⟨_, _, _, rfl, rfl⟩
  | .bExStr _ _ _, .bExStr _ _ _, _, (_, _, _) => ⟨_, _, _, rfl, rfl⟩

private theorem PKTWitOk_pow_base {N B eT D_W eW₂ eW₁ S : Nat}
    {ρ : Nat → Nat} {E : Nat → List (PKTFormula N)}
    {Δ : List SigmaB1Form} {W : PKTWitList N Δ}
    (h : PKTWitOk (B ^ eT) D_W eW₂ (B ^ eW₁ * S) ρ E Δ W) :
    PKTWitOk B D_W (eT * eW₂ + eW₁) S ρ E Δ W := by
  induction Δ with
  | nil => trivial
  | cons δ Δ ih =>
      cases δ with
      | s0 _ => exact ih h
      | bExStr _ _ _ =>
          rcases W with ⟨F, W'⟩; rcases h with ⟨hl, hF, hr⟩
          refine ⟨hl, fun f hf => ?_, ih hr⟩
          have ⟨hd, hs⟩ := hF f hf
          have heq : (B ^ eT) ^ eW₂ * (B ^ eW₁ * S) = B ^ (eT * eW₂ + eW₁) * S := by
            rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
          exact ⟨hd, heq ▸ hs⟩

private theorem compileVTC0_contrR (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ : List SigmaB1Form) (δ : SigmaB1Form) (dW eW dP eP eK : Nat)
    (h : ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E L →
        ∃ W : PKTWitList N (δ :: δ :: Δ),
          PKTWitOk B (D + dW) eW S ρ E (δ :: δ :: Δ) W ∧
          PKTDerives ([] : CNF N) [] (D + dP) (B ^ eP * S)
            ⟨Γ.map (pktTranslate ρ E), pktTranslateS1List ρ E (δ :: δ :: Δ) W⟩ (B ^ eK)) :
    ∃ (dW' eW' dP' eP' eK' : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E L →
        ∃ W : PKTWitList N (δ :: Δ),
          PKTWitOk B (D + dW') eW' S ρ E (δ :: Δ) W ∧
          PKTDerives ([] : CNF N) [] (D + dP') (B ^ eP' * S)
            ⟨Γ.map (pktTranslate ρ E), pktTranslateS1List ρ E (δ :: Δ) W⟩ (B ^ eK') := by
  cases δ with
  | s0 φ =>
      let dP' := max dP (max (pktListQDepth Γ) (dW + pktS1ListQDepth (.s0 φ :: Δ)))
      let eBase := max eP (max (pktListSizeExp Γ)
        (max 1 (pktS1ListSizeExp (.s0 φ :: Δ)) * pktS1ListSizeExp (.s0 φ :: Δ) + eW))
      refine ⟨dW, eW, dP', eBase + Δ.length + 5, eK + 1, fun N B D S hB hS ρ E hρ hE hLen => ?_⟩
      obtain ⟨W, hW, hder⟩ := h N B D S hB hS ρ E hρ hE hLen
      have ⟨hdp, hsz⟩ := pkt_s1_seq_bounds hB hS hρ hE (by omega : D ≤ D + dW) (Δ := .s0 φ :: Δ) hW
        (Γ := Γ) (d := D + dP') (eBase := eBase) (by dsimp only [dP']; omega)
        (by dsimp only [eBase]; omega) (by dsimp only [eBase]; omega)
      have hW_le : B ^ eP * S ≤ B ^ (eBase + Δ.length + 5) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega))
      have hd' := hder.mono (fun _ ha => ha) (d' := D + dP') (by dsimp only [dP']; omega) hW_le (Nat.le_refl _)
      have hposK : 1 ≤ B ^ eK := Nat.pow_pos (by omega)
      have hK2 : 2 * B ^ eK ≤ B ^ (eK + 1) := by
        calc _ ≤ B * B ^ eK := Nat.mul_le_mul_right _ hB
          _ = B ^ (eK + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      refine ⟨W, hW, (PKTDerives.struct hd' (fun _ ha => ha) (fun x hx => ?_) hdp
        (by simpa [List.length_cons, Nat.add_assoc] using hsz)).steps_le (by omega)⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact hx'
  | bExStr Y t φ =>
      obtain ⟨dCong, eCong, hCong⟩ := pkt_s1_ite_congr [.bExStr Y t φ]
      let eT := max 1 t.polyExp
      let eC := eT * pktSizeExp φ + eW
      let dW' := dW + φ.qdepth + 2
      let eW' := eC + 3
      let eOne := max 1 (pktS1ListSizeExp [.bExStr Y t φ])
      let eS1 := max 1 (pktS1ListSizeExp (.bExStr Y t φ :: Δ))
      let dP' := max dP (max (max (pktListQDepth Γ) (dW' + pktS1ListQDepth (.bExStr Y t φ :: Δ)))
        (dW + φ.qdepth + dCong + 2))
      let eBase := max eP (max (max (pktListSizeExp Γ) eC)
        (max (eS1 * pktS1ListSizeExp (.bExStr Y t φ :: Δ) + eW') (eOne * (eC + eCong))))
      let eP' := eBase + Δ.length + 11
      let kM := max eK (eOne * eCong + 4)
      refine ⟨dW', eW', dP', eP', kM + 5, fun N B D S hB hS ρ E hρ hE hLen => ?_⟩
      obtain ⟨⟨F₁, F₂, W_t⟩, ⟨hl1, hF1, hl2, hF2, hWt⟩, hder⟩ := h N B D S hB hS ρ E hρ hE hLen
      let c := pktTranslate ρ (updateEnv E Y F₁) φ
      let c₂ := pktTranslate ρ (updateEnv E Y F₂) φ
      let F := pktIteList c F₁ F₂
      let B₁ := B ^ eT
      have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eT]; omega) B
      have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
      have hS1 : 1 ≤ B ^ eW * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have hF1L : F₁.length ≤ B₁ := by
        rw [hl1]; exact Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
          (Nat.pow_le_pow_right (by omega) (by dsimp only [eT]; omega))
      have hF2L : F₂.length ≤ B₁ := by rw [hl2, ← hl1]; exact hF1L
      have hEbase : PKTEnvBounded B₁ (D + dW) (B ^ eW * S) E :=
        hE.mono hB1_ge (by omega) (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))
      have hE1 : PKTEnvBounded B₁ (D + dW) (B ^ eW * S) (updateEnv E Y F₁) :=
        pktEnvBounded_update hEbase Y F₁ hF1L hF1
      have hE2 : PKTEnvBounded B₁ (D + dW) (B ^ eW * S) (updateEnv E Y F₂) :=
        pktEnvBounded_update hEbase Y F₂ hF2L hF2
      have hcD : c.depth ≤ (D + dW) + φ.qdepth := depth_pktTranslate_le hE1 φ ρ
      have hc2D : c₂.depth ≤ (D + dW) + φ.qdepth := depth_pktTranslate_le hE2 φ ρ
      have hpowC : B₁ ^ pktSizeExp φ * (B ^ eW * S) = B ^ eC * S := by
        dsimp only [B₁, eC]; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
      have hcS : c.size ≤ B ^ eC * S := by
        rw [← hpowC]; exact size_pktTranslate_le φ B₁ (D + dW) (B ^ eW * S) hB1 hS1 ρ
          (updateEnv E Y F₁) (fun x => Nat.le_trans (hρ x) hB1_ge) hE1
      have hc2S : c₂.size ≤ B ^ eC * S := by
        rw [← hpowC]; exact size_pktTranslate_le φ B₁ (D + dW) (B ^ eW * S) hB1 hS1 ρ
          (updateEnv E Y F₂) (fun x => Nat.le_trans (hρ x) hB1_ge) hE2
      have hOne1 : PKTWitOk B (D + dW) eW S ρ E [.bExStr Y t φ] (F₁, PUnit.unit) := ⟨hl1, hF1, trivial⟩
      have hOne2 : PKTWitOk B (D + dW) eW S ρ E [.bExStr Y t φ] (F₂, PUnit.unit) := ⟨hl2, hF2, trivial⟩
      have hOneIte : PKTWitOk B (D + dW') eW' S ρ E [.bExStr Y t φ] (F, PUnit.unit) := by
        have hi := PKTWitOk_ite hB hS (D_W := D + dW) (dC := φ.qdepth) (eW := eW) (eC := eC)
          hcD hcS hOne1 hOne2
        have hmx : max eW eC = eC := Nat.max_eq_right (by dsimp only [eC]; omega)
        simpa only [dW', eW', hmx, Nat.add_assoc, PKTWitList.ite, F] using hi
      have hWt' : PKTWitOk B (D + dW') eW' S ρ E Δ W_t :=
        hWt.mono (Nat.le_refl B) (by dsimp only [dW']; omega) (by dsimp only [eW', eC]; omega)
          (Nat.le_refl S) (by omega)
      have hWout : PKTWitOk B (D + dW') eW' S ρ E (.bExStr Y t φ :: Δ) (F, W_t) :=
        ⟨hOneIte.1, hOneIte.2.1, hWt'⟩
      refine ⟨(F, W_t), hWout, ?_⟩
      let d := D + dP'
      let w := B ^ eP' * S
      let Γ' := Γ.map (pktTranslate ρ E)
      let Δt' := pktTranslateS1List ρ E Δ W_t
      let cF := pktTranslate ρ (updateEnv E Y F) φ
      have ⟨hseqD, hseqS⟩ := pkt_s1_seq_bounds hB hS hρ hE (by omega : D ≤ D + dW') hWout
        (Γ := Γ) (d := d) (eBase := eBase) (by dsimp only [d, dP']; omega)
        (by dsimp only [eBase]; omega) (by dsimp only [eBase, eS1]; omega)
      have hposU : 1 ≤ B ^ (eBase + Δ.length + 5) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have hU64 : 64 * (B ^ (eBase + Δ.length + 5) * S) ≤ w := by
        calc _ ≤ B ^ 6 * (B ^ (eBase + Δ.length + 5) * S) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB 6)
          _ = w := by dsimp only [w, eP']; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 6), ← Nat.pow_add]
      have hseqS' : (⟨Γ', cF :: Δt'⟩ : PKTSequent N).size ≤ B ^ (eBase + Δ.length + 5) * S := by
        simpa [Γ', cF, Δt', pktTranslateS1List, List.length_cons, Nat.add_assoc] using hseqS
      have hcS' : c.size ≤ B ^ (eBase + Δ.length + 5) * S :=
        Nat.le_trans hcS (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega)))
      have hc2S' : c₂.size ≤ B ^ (eBase + Δ.length + 5) * S :=
        Nat.le_trans hc2S (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega)))
      have hcF_le : cF.size ≤ B ^ (eBase + Δ.length + 5) * S := by
        dsimp only [PKTSequent.size, PKTFormula.size.sumSize] at hseqS'; omega
      have hcF_d : cF.depth ≤ d := by
        dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth, pktTranslateS1List] at hseqD
        dsimp only [cF]; omega
      have hCongW : PKTFormula.size.sumSize ([] : List (PKTFormula N)) +
          B ^ (eOne * (max eW eC + eCong)) * S + 32 ≤ w := by
        have hmx : max eW eC = eC := Nat.max_eq_right (by dsimp only [eC]; omega)
        have h1 : B ^ (eOne * (max eW eC + eCong)) * S ≤ B ^ (eBase + Δ.length + 5) * S := by
          rw [hmx]; exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega))
        dsimp only [PKTFormula.size.sumSize]; omega
      obtain ⟨hT, hF⟩ := hCong N B D (D + dW) eW φ.qdepth eC S d w hB hS (by omega)
        ρ E c [] (F₁, PUnit.unit) (F₂, PUnit.unit) hρ hE hcD hcS hOne1 hOne2
        (by dsimp only [d, dP', PKTFormula.depth.maxDepth]; omega) hCongW
      have hT0 : PKTDerives ([] : CNF N) [] d w ⟨[c, c], [cF]⟩ (B ^ (eOne * eCong + 4)) :=
        hT (c, cF) List.mem_cons_self
      have hF0 : PKTDerives ([] : CNF N) [] d w ⟨[c₂, .neg c], [cF]⟩ (B ^ (eOne * eCong + 4)) :=
        hF (c₂, cF) List.mem_cons_self
      have h1 : PKTDerives ([] : CNF N) [] d w ⟨[c], [cF]⟩ (B ^ (eOne * eCong + 4) + 1) :=
        PKTDerives.struct hT0
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact hx')
          (fun _ hx => hx) (by dsimp only [d, dP']; vpkt_depth) (by vpkt_size)
      have h1_neg : PKTDerives ([] : CNF N) [] d w ⟨[], [.neg c, cF]⟩ (B ^ (eOne * eCong + 4) + 2) :=
        PKTDerives.negR c h1 (by dsimp only [d, dP']; vpkt_depth) (by vpkt_size)
      have h2 : PKTDerives ([] : CNF N) [] d w ⟨[c₂], [cF]⟩
          ((B ^ (eOne * eCong + 4) + 2) + (B ^ (eOne * eCong + 4) + 1) + 3) :=
        PKTDerives.cutGen (.neg c) h1_neg
          (PKTDerives.struct hF0
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
            (fun _ hx => hx) (by dsimp only [d, dP']; vpkt_depth) (by vpkt_size))
          (fun _ h => by cases h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
          (by dsimp only [d, dP', PKTFormula.depth]; omega)
          (by dsimp only [d, dP']; vpkt_depth)
          (by dsimp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize]; omega)
        |>.steps_le (by omega)
      have hW_le : B ^ eP * S ≤ w :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eP', eBase]; omega))
      have hd0 : PKTDerives ([] : CNF N) [] d w ⟨Γ', c :: c₂ :: Δt'⟩ (B ^ eK) :=
        hder.mono (fun _ ha => ha) (d' := d) (by dsimp only [d, dP']; omega) hW_le (Nat.le_refl _)
      have hcut1 : PKTDerives ([] : CNF N) [] d w ⟨Γ', c₂ :: cF :: Δt'⟩
          (B ^ eK + (B ^ (eOne * eCong + 4) + 1) + 3) :=
        PKTDerives.cutGen c hd0 h1
          (fun _ hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
          (fun _ hx => by cases hx)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          (by dsimp only [d, dP']; omega)
          (by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth, pktTranslateS1List,
                Γ', cF, Δt'] at hseqD ⊢; dsimp only [d, dP']; omega)
          (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize] at hseqS' ⊢; omega)
      have hcut2 : PKTDerives ([] : CNF N) [] d w ⟨Γ', cF :: Δt'⟩ _ :=
        PKTDerives.cutGen c₂ hcut1 h2
          (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => by cases hx)
          (fun _ hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (by dsimp only [d, dP']; omega) hseqD (by omega)
      refine hcut2.steps_le ?_
      have hk1 : B ^ eK ≤ B ^ kM := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hk2 : B ^ (eOne * eCong + 4) ≤ B ^ kM := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hposM : 1 ≤ B ^ kM := Nat.pow_pos (by omega)
      have h32 : 32 * B ^ kM ≤ B ^ (kM + 5) := by
        calc _ ≤ B ^ 5 * B ^ kM := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB 5)
          _ = B ^ (kM + 5) := by rw [Nat.mul_comm, ← Nat.pow_add]
      omega

private theorem compileVTC0_exStrR (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ : List SigmaB1Form) (Y : Nat) (t : NumTerm) (φ : SigmaB0Form)
    (F : SigmaB0StrDef) (hlen : F.lenTerm = t) (dW eW dP eP eK : Nat)
    (h : ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E L →
        ∃ W : PKTWitList N Δ,
          PKTWitOk B (D + dW) eW S ρ E Δ W ∧
          PKTDerives ([] : CNF N) [] (D + dP) (B ^ eP * S)
            ⟨Γ.map (pktTranslate ρ E), pktTranslate ρ E (φ.substStr Y F) :: pktTranslateS1List ρ E Δ W⟩
            (B ^ eK)) :
    ∃ (dW' eW' dP' eP' eK' : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E L →
        ∃ W : PKTWitList N (.bExStr Y t φ :: Δ),
          PKTWitOk B (D + dW') eW' S ρ E (.bExStr Y t φ :: Δ) W ∧
          PKTDerives ([] : CNF N) [] (D + dP') (B ^ eP' * S)
            ⟨Γ.map (pktTranslate ρ E), pktTranslateS1List ρ E (.bExStr Y t φ :: Δ) W⟩ (B ^ eK') := by
  obtain ⟨dImp, eImp, hImp⟩ := pkt_substStr_imp Y F φ
  let dW' := max dW F.bitForm.qdepth
  let eW' := max eW (F.lenTerm.polyExp * pktSizeExp F.bitForm)
  let eS1 := max 1 (pktS1ListSizeExp (.bExStr Y t φ :: Δ))
  let dP' := max (max dP dImp)
    (max (max (pktListQDepth Γ) (φ.substStr Y F).qdepth) (dW' + pktS1ListQDepth (.bExStr Y t φ :: Δ)))
  let eBase := max (max eP eImp)
    (max (max (pktListSizeExp Γ) (pktSizeExp (φ.substStr Y F)))
      (eS1 * pktS1ListSizeExp (.bExStr Y t φ :: Δ) + eW'))
  let eP' := eBase + Δ.length + 11
  let kM := max eK eImp
  refine ⟨dW', eW', dP', eP', kM + 3, fun N B D S hB hS ρ E hρ hE hLen => ?_⟩
  obtain ⟨W, hW, hder⟩ := h N B D S hB hS ρ E hρ hE hLen
  let G := pktStrOfDef ρ E F
  have ⟨_, hGb⟩ := pktStrOfDef_bounded hB hS ρ E F hρ hE
  have hW' : PKTWitOk B (D + dW') eW' S ρ E (.bExStr Y t φ :: Δ) (G, W) := by
    refine ⟨by rw [pktStrOfDef_length, hlen], fun f hf => ?_,
      hW.mono (Nat.le_refl B) (by dsimp only [dW']; omega) (by dsimp only [eW']; omega)
        (Nat.le_refl S) (by omega)⟩
    have ⟨hd, hs⟩ := hGb f hf
    exact ⟨by dsimp only [dW']; omega,
      Nat.le_trans hs (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eW']; omega)))⟩
  refine ⟨(G, W), hW', ?_⟩
  let d := D + dP'
  let w := B ^ eP' * S
  have ⟨hseqD, hseqS⟩ := pkt_s1_seq_bounds hB hS hρ hE (by omega : D ≤ D + dW') hW'
    (Γ := Γ) (d := d) (eBase := eBase) (by dsimp only [d, dP']; omega)
    (by dsimp only [eBase]; omega) (by dsimp only [eBase, eS1]; omega)
  have hposU : 1 ≤ B ^ (eBase + Δ.length + 5) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hU64 : 64 * (B ^ (eBase + Δ.length + 5) * S) ≤ w := by
    calc _ ≤ B ^ 6 * (B ^ (eBase + Δ.length + 5) * S) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB 6)
      _ = w := by dsimp only [w, eP']; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 6), ← Nat.pow_add]
  have hsubD : (pktTranslate ρ E (φ.substStr Y F)).depth ≤ d :=
    Nat.le_trans (depth_pktTranslate_le hE (φ.substStr Y F) ρ) (by dsimp only [d, dP']; omega)
  have hsubS : (pktTranslate ρ E (φ.substStr Y F)).size ≤ B ^ (eBase + Δ.length + 5) * S :=
    Nat.le_trans (size_pktTranslate_le (φ.substStr Y F) B D S hB hS ρ E hρ hE)
      (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega)))
  have hseqS' : (⟨Γ.map (pktTranslate ρ E), pktTranslateS1List ρ E (.bExStr Y t φ :: Δ) (G, W)⟩ :
      PKTSequent N).size ≤ B ^ (eBase + Δ.length + 5) * S := by
    simpa [List.length_cons, Nat.add_assoc] using hseqS
  have hImpW : B ^ eImp * S + 16 ≤ w := by
    have h1 : B ^ eImp * S ≤ B ^ (eBase + Δ.length + 5) * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega))
    omega
  have himp := hImp N B D S d w hB hS ρ E hρ hE (by dsimp only [d, dP']; omega) hImpW
  have hW_le : B ^ eP * S ≤ w :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eP', eBase]; omega))
  have hcut := PKTDerives.cutGen (pktTranslate ρ E (φ.substStr Y F))
    (hder.mono (fun _ ha => ha) (d' := d) (by dsimp only [d, dP']; omega) hW_le (Nat.le_refl _)) himp
    (fun _ hx => hx) (fun _ hx => List.mem_cons_of_mem _ hx)
    (fun _ hx => by cases hx) (fun _ hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
    hsubD hseqD (by dsimp only [pktTranslateS1List] at hseqS' ⊢; omega)
  refine hcut.steps_le ?_
  have hk1 : B ^ eK ≤ B ^ kM := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hk2 : B ^ eImp ≤ B ^ kM := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hposM : 1 ≤ B ^ kM := Nat.pow_pos (by omega)
  have h8 : 8 * B ^ kM ≤ B ^ (kM + 3) := by
    calc _ ≤ B ^ 3 * B ^ kM := Nat.mul_le_mul_right _ (pow3_ge_8 hB)
      _ = B ^ (kM + 3) := by rw [Nat.mul_comm, ← Nat.pow_add]
  omega

private theorem compileVTC0_comp (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ : List SigmaB1Form) (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form) (x : Nat)
    (hY_t : t.hasStrVar Y = false) (hY_ψ : ψ.hasStrVar Y = false) :
    ∃ (dW eW dP eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E L →
        ∃ W : PKTWitList N (.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)) :: Δ),
          PKTWitOk B (D + dW) eW S ρ E (.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)) :: Δ) W ∧
          PKTDerives ([] : CNF N) [] (D + dP) (B ^ eP * S)
            ⟨Γ.map (pktTranslate ρ E),
             pktTranslateS1List ρ E (.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)) :: Δ) W⟩
            (B ^ eK) := by
  let φComp := SigmaB0Form.bAll x t (.iff (.mem (.var x) Y) ψ)
  let eT := max 1 t.polyExp
  let dW := ψ.qdepth
  let eW := eT * pktSizeExp ψ
  let eS1 := max 1 (pktS1ListSizeExp (.bExStr Y t φComp :: Δ))
  let dP := max (pktListQDepth Γ) (max (dW + pktS1ListQDepth (.bExStr Y t φComp :: Δ)) (ψ.qdepth + 3))
  let eBase := max (pktListSizeExp Γ)
    (max (eS1 * pktS1ListSizeExp (.bExStr Y t φComp :: Δ) + eW) (eW + 1))
  let eP := eBase + Δ.length + 11
  refine ⟨dW, eW, dP, eP, eT + 5, fun N B D S hB hS ρ E hρ hE _ => ?_⟩
  let m := t.evalLen ρ (fun U => (E U).length)
  let F : List (PKTFormula N) := (List.range m).map fun i => pktTranslate (updateEnv ρ x i) E ψ
  let B₁ := B ^ eT
  have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eT]; omega) B
  have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
  have hm_le : m ≤ B₁ := Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
    (Nat.pow_le_pow_right (by omega) (by dsimp only [eT]; omega))
  have hF_b : ∀ f ∈ F, f.depth ≤ D + dW ∧ f.size ≤ B ^ eW * S := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    have hilt : i < m := List.mem_range.mp hi
    have hρ' : ∀ y, updateEnv ρ x i y ≤ B₁ := fun y => by
      by_cases hy : y = x
      · subst hy; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hB1_ge
    have hsz := size_pktTranslate_le ψ B₁ D S hB1 hS (updateEnv ρ x i) E hρ'
      (hE.mono hB1_ge (Nat.le_refl D) (Nat.le_refl S))
    rw [show B₁ ^ pktSizeExp ψ = B ^ eW by dsimp only [B₁, eW]; rw [← Nat.pow_mul]] at hsz
    exact ⟨depth_pktTranslate_le hE ψ (updateEnv ρ x i), hsz⟩
  let W_tail := PKTWitList.dummy ρ E Δ
  have hW_tail : PKTWitOk B (D + dW) eW S ρ E Δ W_tail := PKTWitOk_dummy (by omega) hS ρ E Δ
  have hW : PKTWitOk B (D + dW) eW S ρ E (.bExStr Y t φComp :: Δ) (F, W_tail) :=
    ⟨by dsimp only [F]; rw [List.length_map, List.length_range], hF_b, hW_tail⟩
  refine ⟨(F, W_tail), hW, ?_⟩
  let d := D + dP
  let w := B ^ eP * S
  have ⟨hseqD, hseqS⟩ := pkt_s1_seq_bounds hB hS hρ hE (by omega : D ≤ D + dW) hW
    (Γ := Γ) (d := d) (eBase := eBase) (by dsimp only [d, dP]; omega)
    (by dsimp only [eBase]; omega) (by dsimp only [eBase, eS1]; omega)
  have hposU : 1 ≤ B ^ (eBase + Δ.length + 5) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hU64 : 64 * (B ^ (eBase + Δ.length + 5) * S) ≤ w := by
    calc _ ≤ B ^ 6 * (B ^ (eBase + Δ.length + 5) * S) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB 6)
      _ = w := by dsimp only [w, eP]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 6), ← Nat.pow_add]
  have hseqS' : (⟨Γ.map (pktTranslate ρ E), pktTranslateS1List ρ E (.bExStr Y t φComp :: Δ) (F, W_tail)⟩ :
      PKTSequent N).size ≤ B ^ (eBase + Δ.length + 5) * S := by
    simpa [List.length_cons, Nat.add_assoc] using hseqS
  have ht_eq : t.evalLen ρ (fun U => (updateEnv E Y F U).length) = m := by
    have hL : (fun U => (updateEnv E Y F U).length) = updateEnv (fun U => (E U).length) Y F.length := by
      funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
    rw [hL, evalLen_updateStr_unused Y F.length ρ _ t hY_t]
  let fs : List (PKTFormula N) := (List.range m).map fun i =>
    pktTranslate (updateEnv ρ x i) (updateEnv E Y F) (.iff (.mem (.var x) Y) ψ)
  have hcomp_eq : pktTranslate ρ (updateEnv E Y F) φComp = .andList fs := by
    dsimp only [φComp, pktTranslate, fs]; rw [ht_eq]
  have hfs_iff : ∀ i < m, pktTranslate (updateEnv ρ x i) (updateEnv E Y F) (.iff (.mem (.var x) Y) ψ) =
      (pktTranslate (updateEnv ρ x i) E ψ).iff (pktTranslate (updateEnv ρ x i) E ψ) := fun i hi => by
    dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, pktTranslate, PKTFormula.iff, PKTFormula.imp,
      NumTerm.evalLen]
    rw [updateEnv_same, updateEnv_same, pktTranslate_updateStr_unused Y F E ψ _ hY_ψ]
    have hget : F.getD i (.const false) = pktTranslate (updateEnv ρ x i) E ψ := by
      dsimp only [F]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some]
    rw [hget]
  have hfor : ∀ f ∈ fs, PKTDerives ([] : CNF N) [] d w ⟨[], [f]⟩ 15 := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    have hilt : i < m := List.mem_range.mp hi
    rw [hfs_iff i hilt]
    let g := pktTranslate (updateEnv ρ x i) E ψ
    have ⟨hg1, hg2⟩ := hF_b g (List.mem_map.mpr ⟨i, hi, rfl⟩)
    have hgS : g.size ≤ B ^ (eBase + Δ.length + 5) * S :=
      Nat.le_trans hg2 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega)))
    exact pkt_iff_refl g (by dsimp only [d, dP, dW] at hg1 ⊢; vpkt_depth) (by vpkt_size)
  have hL_all := PKTDerivesL.of_forall_mem fs (fun f => ⟨[], [f]⟩) 15 hfor
  have handR_d : (⟨[], [.andList fs]⟩ : PKTSequent N).depth ≤ d := by
    dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth, pktTranslateS1List] at hseqD ⊢
    rw [hcomp_eq] at hseqD; omega
  have handR_s : (⟨[], [.andList fs]⟩ : PKTSequent N).size ≤ w := by
    dsimp only [PKTSequent.size, PKTFormula.size.sumSize, pktTranslateS1List] at hseqS' ⊢
    rw [hcomp_eq] at hseqS'; omega
  have handR : PKTDerives ([] : CNF N) [] d w ⟨[], [pktTranslate ρ (updateEnv E Y F) φComp]⟩
      (15 * fs.length + 1) := by
    rw [hcomp_eq]; exact PKTDerives.andR fs hL_all handR_d handR_s
  have hst := PKTDerives.struct handR (fun _ h => by cases h)
    (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) hseqD (by omega)
  refine hst.steps_le ?_
  have hfslen : fs.length = m := by dsimp only [fs]; rw [List.length_map, List.length_range]
  rw [hfslen]
  have h32 : 32 ≤ B ^ 5 := Nat.pow_le_pow_left hB 5
  have hposT : 1 ≤ B₁ := Nat.pow_pos (by omega)
  calc 15 * m + 1 + 1 ≤ 32 * B₁ := by omega
    _ ≤ B ^ 5 * B₁ := Nat.mul_le_mul_right _ h32
    _ = B ^ (eT + 5) := by dsimp only [B₁]; rw [Nat.mul_comm, ← Nat.pow_add]

private theorem compileVTC0_cutSigmaB1 (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ : List SigmaB1Form) (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form)
    (hZ_L : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
    (hZ_t : t.hasStrVar Z = false)
    (hZ_Γ : ∀ γ ∈ Γ, γ.hasStrVar Z = false)
    (hZ_Δ : ∀ δ ∈ Δ, δ.hasStrVar Z = false)
    (hZ_φ : Z = Y ∨ φ.hasStrVar Z = false)
    (dW₁ eW₁ dP₁ eP₁ eK₁ dW₂ eW₂ dP₂ eP₂ eK₂ : Nat)
    (h1 : ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E L →
        ∃ W : PKTWitList N (.bExStr Y t φ :: Δ),
          PKTWitOk B (D + dW₁) eW₁ S ρ E (.bExStr Y t φ :: Δ) W ∧
          PKTDerives ([] : CNF N) [] (D + dP₁) (B ^ eP₁ * S)
            ⟨Γ.map (pktTranslate ρ E), pktTranslateS1List ρ E (.bExStr Y t φ :: Δ) W⟩ (B ^ eK₁))
    (h2 : ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E ((Z, t) :: L) →
        ∃ W : PKTWitList N Δ,
          PKTWitOk B (D + dW₂) eW₂ S ρ E Δ W ∧
          PKTDerives ([] : CNF N) [] (D + dP₂) (B ^ eP₂ * S)
            ⟨(sigmaB0RenameStr Y Z φ :: Γ).map (pktTranslate ρ E), pktTranslateS1List ρ E Δ W⟩
            (B ^ eK₂)) :
    ∃ (dW eW dP eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E L →
        ∃ W : PKTWitList N Δ,
          PKTWitOk B (D + dW) eW S ρ E Δ W ∧
          PKTDerives ([] : CNF N) [] (D + dP) (B ^ eP * S)
            ⟨Γ.map (pktTranslate ρ E), pktTranslateS1List ρ E Δ W⟩ (B ^ eK) := by
  let eT := max 1 t.polyExp
  let dW2' := dW₁ + dW₂
  let eW2' := eT * eW₂ + eW₁
  let dP2' := dW₁ + dP₂
  let eP2' := eT * eP₂ + eW₁
  let eK2' := eT * eK₂
  let dC := dW₁ + φ.qdepth
  let eC := eT * pktSizeExp φ + eW₁
  obtain ⟨dW, eW, dP, eP, eK, hComb⟩ :=
    pkt_combine_cut_ite Γ Δ dW₁ eW₁ dP₁ eP₁ eK₁ dW2' eW2' dP2' eP2' eK2' dC eC
  refine ⟨dW, eW, dP, eP, eK, fun N B D S hB hS ρ E hρ hE hLen => ?_⟩
  obtain ⟨⟨F, W₁⟩, ⟨hlF, hFb, hW₁⟩, hder₁⟩ := h1 N B D S hB hS ρ E hρ hE hLen
  let B₁ := B ^ eT
  let D₁ := D + dW₁
  let S₁ := B ^ eW₁ * S
  let E' := updateEnv E Z F
  have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eT]; omega) B
  have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
  have hS1 : 1 ≤ S₁ := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hFL : F.length ≤ B₁ := by
    rw [hlF]; exact Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
      (Nat.pow_le_pow_right (by omega) (by dsimp only [eT]; omega))
  have hEbase : PKTEnvBounded B₁ D₁ S₁ E :=
    hE.mono hB1_ge (by dsimp only [D₁]; omega) (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))
  have hE' : PKTEnvBounded B₁ D₁ S₁ E' := pktEnvBounded_update hEbase Z F hFL hFb
  have hLen' : PKTEnvMatchesLen ρ E' ((Z, t) :: L) := by
    intro p hp
    have hLfun : (fun U => (E' U).length) = updateEnv (fun U => (E U).length) Z F.length := by
      funext U; by_cases hU : U = Z <;> simp [E', updateEnv, hU]
    rcases List.mem_cons.mp hp with rfl | hp'
    · dsimp only [E']; rw [updateEnv_same, hLfun, evalLen_updateStr_unused Z F.length ρ _ t hZ_t]; exact hlF
    · have ⟨hne, hZu⟩ := hZ_L p hp'
      dsimp only [E']; rw [updateEnv_ne _ _ hne, hLfun, evalLen_updateStr_unused Z F.length ρ _ p.2 hZu]
      exact hLen p hp'
  obtain ⟨W₂, hW₂', hder₂'⟩ := h2 N B₁ D₁ S₁ hB1 hS1 ρ E'
    (fun x => Nat.le_trans (hρ x) hB1_ge) hE' hLen'
  have hW₂ : PKTWitOk B (D + dW2') eW2' S ρ E Δ W₂ := by
    have h1u := PKTWitOk_updateStr_unused Z F ρ E Δ W₂ hZ_Δ hW₂'
    have h2p := PKTWitOk_pow_base h1u
    simpa only [D₁, dW2', eW2', Nat.add_assoc] using h2p
  have hΓ_eq : Γ.map (pktTranslate ρ E') = Γ.map (pktTranslate ρ E) :=
    List.map_congr_left fun γ hγ => pktTranslate_updateStr_unused Z F E γ ρ (hZ_Γ γ hγ)
  have hΔ_eq : pktTranslateS1List ρ E' Δ W₂ = pktTranslateS1List ρ E Δ W₂ :=
    pktTranslateS1List_updateStr_unused Z F ρ E Δ W₂ hZ_Δ
  let c := pktTranslate ρ (updateEnv E Y F) φ
  have hren : pktTranslate ρ E' (sigmaB0RenameStr Y Z φ) = c :=
    pktTranslate_renameStr_update Y Z F φ hZ_φ ρ E
  have hder₂ : PKTDerives ([] : CNF N) [] (D + dP2') (B ^ eP2' * S)
      ⟨c :: Γ.map (pktTranslate ρ E), pktTranslateS1List ρ E Δ W₂⟩ (B ^ eK2') := by
    have heP : B₁ ^ eP₂ * S₁ = B ^ eP2' * S := by
      dsimp only [B₁, S₁, eP2']; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
    have heK : B₁ ^ eK₂ = B ^ eK2' := by dsimp only [B₁, eK2']; rw [← Nat.pow_mul]
    rw [List.map_cons, hren, hΓ_eq, hΔ_eq, heP, heK, Nat.add_assoc] at hder₂'
    exact hder₂'
  have hEY : PKTEnvBounded B₁ D₁ S₁ (updateEnv E Y F) := pktEnvBounded_update hEbase Y F hFL hFb
  have hcD : c.depth ≤ D + dC := by
    have := depth_pktTranslate_le hEY φ ρ; dsimp only [c, D₁, dC] at this ⊢; omega
  have hcS : c.size ≤ B ^ eC * S := by
    have := size_pktTranslate_le φ B₁ D₁ S₁ hB1 hS1 ρ (updateEnv E Y F) (fun x => Nat.le_trans (hρ x) hB1_ge) hEY
    have heq : B₁ ^ pktSizeExp φ * S₁ = B ^ eC * S := by
      dsimp only [B₁, S₁, eC]; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
    rwa [heq] at this
  exact ⟨PKTWitList.ite c Δ W₂ W₁,
    hComb N B D S hB hS ρ E c W₁ W₂ hρ hE hcD hcS hW₁ hW₂ hder₁ hder₂⟩

private theorem compileVTC0_numOnesAx (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ : List SigmaB1Form) (X Y : Nat) (nTerm wTerm : NumTerm)
    (hY_X : Y ≠ X) (hY_n : nTerm.hasStrVar Y = false) (hY_w : wTerm.hasStrVar Y = false) :
    ∃ (dW eW dP eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E L →
        ∃ W : PKTWitList N (.bExStr Y (.mul (.add nTerm .one) wTerm) (numOnesForm X Y nTerm wTerm) :: Δ),
          PKTWitOk B (D + dW) eW S ρ E
            (.bExStr Y (.mul (.add nTerm .one) wTerm) (numOnesForm X Y nTerm wTerm) :: Δ) W ∧
          PKTDerives ([] : CNF N) [] (D + dP) (B ^ eP * S)
            ⟨Γ.map (pktTranslate ρ E),
             pktTranslateS1List ρ E
               (.bExStr Y (.mul (.add nTerm .one) wTerm) (numOnesForm X Y nTerm wTerm) :: Δ) W⟩
            (B ^ eK) := by
  obtain ⟨dN, eWN, ePN, eKN, hN⟩ := pkt_derives_numOnesForm X Y nTerm wTerm hY_X hY_n hY_w
  let δ := SigmaB1Form.bExStr Y (.mul (.add nTerm .one) wTerm) (numOnesForm X Y nTerm wTerm)
  let eS1 := max 1 (pktS1ListSizeExp (δ :: Δ))
  let dP := max 13 (max (pktListQDepth Γ) (dN + pktS1ListQDepth (δ :: Δ)))
  let eBase := max ePN (max (pktListSizeExp Γ) (eS1 * pktS1ListSizeExp (δ :: Δ) + eWN))
  let eP := eBase + Δ.length + 5
  refine ⟨dN, eWN, dP, eP, eKN + 1, fun N B D S hB hS ρ E hρ hE _ => ?_⟩
  obtain ⟨hl, hFb, hder⟩ := hN N B D S hB hS ρ E hρ hE
  let wit := numOnesWitPKT (E X) (nTerm.evalLen ρ (fun U => (E U).length))
    (wTerm.evalLen ρ (fun U => (E U).length))
  let W_tail := PKTWitList.dummy ρ E Δ
  have hW : PKTWitOk B (D + dN) eWN S ρ E (δ :: Δ) (wit, W_tail) :=
    ⟨hl, hFb, PKTWitOk_dummy (by omega) hS ρ E Δ⟩
  refine ⟨(wit, W_tail), hW, ?_⟩
  have ⟨hseqD, hseqS⟩ := pkt_s1_seq_bounds hB hS hρ hE (by omega : D ≤ D + dN) hW
    (Γ := Γ) (d := D + dP) (eBase := eBase) (by dsimp only [dP]; omega)
    (by dsimp only [eBase]; omega) (by dsimp only [eBase, eS1]; omega)
  have hW_le : B ^ ePN * S ≤ B ^ eP * S :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eP, eBase]; omega))
  have hd' := hder.mono (fun _ ha => ha) (d' := D + dP) (by dsimp only [dP]; omega) hW_le (Nat.le_refl _)
  have hposK : 1 ≤ B ^ eKN := Nat.pow_pos (by omega)
  have hK2 : 2 * B ^ eKN ≤ B ^ (eKN + 1) := by
    calc _ ≤ B * B ^ eKN := Nat.mul_le_mul_right _ hB
      _ = B ^ (eKN + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
  exact (PKTDerives.struct hd' (fun _ h => by cases h)
    (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) hseqD
    (by simpa [eP, List.length_cons, Nat.add_assoc] using hseqS)).steps_le (by omega)

/-- **Simultaneous Constant-Depth Witness Extraction & `PKT` Compilation of `VTC0Proof`
(`compileVTC0Proof`):** every `VTC0Proof L Γ Δ` compiles into constant-depth, polynomial-size
`PKTFormula` string witnesses `W : PKTWitList N Δ` and a constant-depth, polynomial-size `PKT`
derivation of `Γ.map (pktTranslate ρ E) ⇒ pktTranslateS1List ρ E Δ W`. -/
theorem compileVTC0Proof {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VTC0Proof L Γ Δ) :
    ∃ (dW eW dP eP eK : Nat), ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E L →
        ∃ W : PKTWitList N Δ,
          PKTWitOk B (D + dW) eW S ρ E Δ W ∧
          PKTDerives ([] : CNF N) [] (D + dP) (B ^ eP * S)
            ⟨Γ.map (pktTranslate ρ E), pktTranslateS1List ρ E Δ W⟩ (B ^ eK) := by
  induction π with
  | ofV0 π₀ =>
      obtain ⟨d₀, eP, eK, h0⟩ := compileV0ToPKT π₀
      refine ⟨0, 0, d₀, eP, eK, fun N B D S hB hS ρ E hρ hE _ =>
        ⟨PKTWitList.ofS0 N _, PKTWitOk_ofS0 ρ E _, ?_⟩⟩
      rw [pktTranslateS1List_ofS0]; exact h0 N B D S hB hS ρ E hρ hE
  | ofV0Ext π₀ =>
      obtain ⟨d₀, eP, eK, h0⟩ := compileV0ExtToPKT π₀
      refine ⟨0, 0, d₀, eP, eK, fun N B D S hB hS ρ E hρ hE _ =>
        ⟨PKTWitList.ofS0 N _, PKTWitOk_ofS0 ρ E _, ?_⟩⟩
      rw [pktTranslateS1List_ofS0]; exact h0 N B D S hB hS ρ E hρ hE
  | @lenAx Lc Γc Δc X t hL =>
      let d₀ := max (pktListQDepth Γc) (pktS1ListQDepth Δc)
      let eS1 := max 1 (pktS1ListSizeExp Δc)
      let eBase := max (pktListSizeExp Γc) (eS1 * pktS1ListSizeExp Δc)
      refine ⟨0, 0, d₀, eBase + Δc.length + 5, 2, fun N B D S hB hS ρ E hρ hE hLen => ?_⟩
      let W := PKTWitList.dummy ρ E Δc
      have hWok : PKTWitOk B (D + 0) 0 S ρ E Δc W := PKTWitOk_dummy (by omega) hS ρ E Δc
      refine ⟨W, hWok, ?_⟩
      have htrue : .const true ∈
          pktTranslateS1List ρ E (.s0 (.eq (.len X) t) :: Δc) W := by
        have heq := hLen (X, t) hL
        dsimp only [pktTranslateS1List, pktTranslate, NumTerm.evalLen]
        simp [heq]
      have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
      have ⟨hdp0, hsz0⟩ := pkt_s1_seq_bounds hB hS hρ hE (Nat.le_refl D) hWok
        (Γ := Γc) (d := D + d₀) (eBase := eBase) (by dsimp only [d₀]; omega)
        (by dsimp only [eBase]; omega) (by dsimp only [eBase, eS1]; omega)
      have hpos : 1 ≤ B ^ (eBase + Δc.length + 4) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have h2m : 2 * (B ^ (eBase + Δc.length + 4) * S) ≤ B ^ (eBase + Δc.length + 5) * S := by
        calc _ ≤ B * (B ^ (eBase + Δc.length + 4) * S) := Nat.mul_le_mul_right _ hB
          _ = B ^ (eBase + Δc.length + 5) * S := by
              rw [← Nat.mul_assoc, Nat.mul_comm B, ← Nat.pow_succ]
      have hdp : (⟨Γc.map (pktTranslate ρ E),
          pktTranslateS1List ρ E (.s0 (.eq (.len X) t) :: Δc) W⟩ : PKTSequent N).depth ≤ D + d₀ := by
        dsimp only [pktTranslateS1List, pktTranslate, PKTSequent.depth,
          PKTFormula.depth.maxDepth, PKTFormula.depth] at hdp0 ⊢; omega
      have hsz : (⟨Γc.map (pktTranslate ρ E),
          pktTranslateS1List ρ E (.s0 (.eq (.len X) t) :: Δc) W⟩ : PKTSequent N).size ≤
          B ^ (eBase + Δc.length + 5) * S := by
        dsimp only [pktTranslateS1List, pktTranslate, PKTSequent.size,
          PKTFormula.size.sumSize, PKTFormula.size] at hsz0 ⊢; omega
      exact (pkt_constTrue_mem htrue hdp hsz).steps_le (by omega)
  | weakLen _ _ ih =>
      obtain ⟨dW, eW, dP, eP, eK, h⟩ := ih
      exact ⟨dW, eW, dP, eP, eK, fun N B D S hB hS ρ E hρ hE hLen =>
        h N B D S hB hS ρ E hρ hE fun p hp => hLen p (List.mem_cons_of_mem _ hp)⟩
  | @weakL Lc Γc Δc φ _ ih =>
      obtain ⟨dW, eW, dP, eP, eK, h⟩ := ih
      let dP' := max dP (max (pktListQDepth (φ :: Γc)) (dW + pktS1ListQDepth Δc))
      let eBase := max eP (max (pktListSizeExp (φ :: Γc))
        (max 1 (pktS1ListSizeExp Δc) * pktS1ListSizeExp Δc + eW))
      refine ⟨dW, eW, dP', eBase + Δc.length + 4, eK + 1, fun N B D S hB hS ρ E hρ hE hLen => ?_⟩
      obtain ⟨W, hW, hder⟩ := h N B D S hB hS ρ E hρ hE hLen
      have ⟨hdp, hsz⟩ := pkt_s1_seq_bounds hB hS hρ hE (by omega : D ≤ D + dW) hW
        (Γ := φ :: Γc) (d := D + dP') (eBase := eBase) (by dsimp only [dP']; omega)
        (by dsimp only [eBase]; omega) (by dsimp only [eBase]; omega)
      have hW_le : B ^ eP * S ≤ B ^ (eBase + Δc.length + 4) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega))
      have hposK : 1 ≤ B ^ eK := Nat.pow_pos (by omega)
      have hK2 : 2 * B ^ eK ≤ B ^ (eK + 1) := by
        calc _ ≤ B * B ^ eK := Nat.mul_le_mul_right _ hB
          _ = B ^ (eK + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      exact ⟨W, hW, (PKTDerives.struct
        (hder.mono (fun _ ha => ha) (d' := D + dP') (by dsimp only [dP']; omega) hW_le (Nat.le_refl _))
        (fun _ ha => List.mem_cons_of_mem _ ha) (fun _ ha => ha) hdp hsz).steps_le (by omega)⟩
  | @weakR Lc Γc Δc δ _ ih =>
      obtain ⟨dW, eW, dP, eP, eK, h⟩ := ih
      let dP' := max dP (max (pktListQDepth Γc) (dW + pktS1ListQDepth (δ :: Δc)))
      let eBase := max eP (max (pktListSizeExp Γc)
        (max 1 (pktS1ListSizeExp (δ :: Δc)) * pktS1ListSizeExp (δ :: Δc) + eW))
      refine ⟨dW, eW, dP', eBase + (δ :: Δc).length + 4, eK + 1, fun N B D S hB hS ρ E hρ hE hLen => ?_⟩
      obtain ⟨W, hW, hder⟩ := h N B D S hB hS ρ E hρ hE hLen
      have hW_le : B ^ eP * S ≤ B ^ (eBase + (δ :: Δc).length + 4) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega))
      have hd' := hder.mono (fun _ ha => ha) (d' := D + dP') (by dsimp only [dP']; omega) hW_le (Nat.le_refl _)
      have hposK : 1 ≤ B ^ eK := Nat.pow_pos (by omega)
      have hK2 : 2 * B ^ eK ≤ B ^ (eK + 1) := by
        calc _ ≤ B * B ^ eK := Nat.mul_le_mul_right _ hB
          _ = B ^ (eK + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      cases δ with
      | s0 φ =>
          have ⟨hdp, hsz⟩ := pkt_s1_seq_bounds hB hS hρ hE (by omega : D ≤ D + dW) hW
            (Γ := Γc) (Δ := .s0 φ :: Δc) (d := D + dP') (eBase := eBase)
            (by dsimp only [dP']; omega) (by dsimp only [eBase]; omega) (by dsimp only [eBase]; omega)
          exact ⟨W, hW, (PKTDerives.struct hd' (fun _ ha => ha)
            (fun _ ha => List.mem_cons_of_mem _ ha) hdp hsz).steps_le (by omega)⟩
      | bExStr Y t φ =>
          let F : List (PKTFormula N) := List.replicate (t.evalLen ρ (fun U => (E U).length)) (.const false)
          have hW' : PKTWitOk B (D + dW) eW S ρ E (.bExStr Y t φ :: Δc) (F, W) :=
            ⟨List.length_replicate, fun f hf => by
              obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf
              exact ⟨Nat.zero_le _, Nat.mul_pos (Nat.pow_pos (by omega)) hS⟩, hW⟩
          have ⟨hdp, hsz⟩ := pkt_s1_seq_bounds hB hS hρ hE (by omega : D ≤ D + dW) hW'
            (Γ := Γc) (d := D + dP') (eBase := eBase) (by dsimp only [dP']; omega)
            (by dsimp only [eBase]; omega) (by dsimp only [eBase]; omega)
          exact ⟨(F, W), hW', (PKTDerives.struct hd' (fun _ ha => ha)
            (fun _ ha => List.mem_cons_of_mem _ ha) hdp hsz).steps_le (by omega)⟩
  | @contrL Lc Γc Δc φ _ ih =>
      obtain ⟨dW, eW, dP, eP, eK, h⟩ := ih
      let dP' := max dP (max (pktListQDepth (φ :: Γc)) (dW + pktS1ListQDepth Δc))
      let eBase := max eP (max (pktListSizeExp (φ :: Γc))
        (max 1 (pktS1ListSizeExp Δc) * pktS1ListSizeExp Δc + eW))
      refine ⟨dW, eW, dP', eBase + Δc.length + 4, eK + 1, fun N B D S hB hS ρ E hρ hE hLen => ?_⟩
      obtain ⟨W, hW, hder⟩ := h N B D S hB hS ρ E hρ hE hLen
      have ⟨hdp, hsz⟩ := pkt_s1_seq_bounds hB hS hρ hE (by omega : D ≤ D + dW) hW
        (Γ := φ :: Γc) (d := D + dP') (eBase := eBase) (by dsimp only [dP']; omega)
        (by dsimp only [eBase]; omega) (by dsimp only [eBase]; omega)
      have hW_le : B ^ eP * S ≤ B ^ (eBase + Δc.length + 4) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega))
      have hposK : 1 ≤ B ^ eK := Nat.pow_pos (by omega)
      have hK2 : 2 * B ^ eK ≤ B ^ (eK + 1) := by
        calc _ ≤ B * B ^ eK := Nat.mul_le_mul_right _ hB
          _ = B ^ (eK + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      refine ⟨W, hW, (PKTDerives.struct
        (hder.mono (fun _ ha => ha) (d' := D + dP') (by dsimp only [dP']; omega) hW_le (Nat.le_refl _))
        (fun _ ha => by
          rcases List.mem_cons.mp ha with rfl | h1
          · exact List.mem_cons_self
          · exact h1)
        (fun _ ha => ha) hdp hsz).steps_le (by omega)⟩
  | @contrR Lc Γc Δc δ _ ih =>
      obtain ⟨dW, eW, dP, eP, eK, h⟩ := ih
      exact compileVTC0_contrR Lc Γc Δc δ dW eW dP eP eK h
  | @exchL Lc Γ₁ Γ₂ Δc φ ψ _ ih =>
      obtain ⟨dW, eW, dP, eP, eK, h⟩ := ih
      let Γout := Γ₁ ++ ψ :: φ :: Γ₂
      let dP' := max dP (max (pktListQDepth Γout) (dW + pktS1ListQDepth Δc))
      let eBase := max eP (max (pktListSizeExp Γout)
        (max 1 (pktS1ListSizeExp Δc) * pktS1ListSizeExp Δc + eW))
      refine ⟨dW, eW, dP', eBase + Δc.length + 4, eK + 1, fun N B D S hB hS ρ E hρ hE hLen => ?_⟩
      obtain ⟨W, hW, hder⟩ := h N B D S hB hS ρ E hρ hE hLen
      have ⟨hdp, hsz⟩ := pkt_s1_seq_bounds hB hS hρ hE (by omega : D ≤ D + dW) hW
        (Γ := Γout) (d := D + dP') (eBase := eBase) (by dsimp only [dP']; omega)
        (by dsimp only [eBase]; omega) (by dsimp only [eBase]; omega)
      have hW_le : B ^ eP * S ≤ B ^ (eBase + Δc.length + 4) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega))
      have hposK : 1 ≤ B ^ eK := Nat.pow_pos (by omega)
      have hK2 : 2 * B ^ eK ≤ B ^ (eK + 1) := by
        calc _ ≤ B * B ^ eK := Nat.mul_le_mul_right _ hB
          _ = B ^ (eK + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      refine ⟨W, hW, (PKTDerives.struct
        (hder.mono (fun _ ha => ha) (d' := D + dP') (by dsimp only [dP']; omega) hW_le (Nat.le_refl _))
        (fun x hx => ?_) (fun _ ha => ha) hdp hsz).steps_le (by omega)⟩
      dsimp only [Γout]; simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
      exact hx.elim Or.inl fun h1 => h1.elim (fun e => Or.inr (Or.inr (Or.inl e)))
        fun h2 => h2.elim (fun e => Or.inr (Or.inl e)) (Or.inr ∘ Or.inr ∘ Or.inr)
  | @exchR Lc Γc Δ₁ Δ₂ δ₁ δ₂ _ ih =>
      obtain ⟨dW, eW, dP, eP, eK, h⟩ := ih
      let Δout := Δ₁ ++ δ₂ :: δ₁ :: Δ₂
      let dP' := max dP (max (pktListQDepth Γc) (dW + pktS1ListQDepth Δout))
      let eBase := max eP (max (pktListSizeExp Γc)
        (max 1 (pktS1ListSizeExp Δout) * pktS1ListSizeExp Δout + eW))
      refine ⟨dW, eW, dP', eBase + Δout.length + 4, eK + 1, fun N B D S hB hS ρ E hρ hE hLen => ?_⟩
      obtain ⟨W, hW, hder⟩ := h N B D S hB hS ρ E hρ hE hLen
      have ⟨hW1, hWr⟩ := PKTWitOk_split Δ₁ W hW
      let W' := PKTWitList.append Δ₁ (PKTWitList.split Δ₁ W).1
        (PKTWitList.swapHead δ₁ δ₂ (PKTWitList.split Δ₁ W).2)
      have hW' : PKTWitOk B (D + dW) eW S ρ E Δout W' :=
        PKTWitOk_append Δ₁ _ _ hW1 (PKTWitOk_swapHead δ₁ δ₂ _ hWr)
      have ⟨hdp, hsz⟩ := pkt_s1_seq_bounds hB hS hρ hE (by omega : D ≤ D + dW) hW'
        (Γ := Γc) (d := D + dP') (eBase := eBase) (by dsimp only [dP']; omega)
        (by dsimp only [eBase]; omega) (by dsimp only [eBase]; omega)
      have hW_le : B ^ eP * S ≤ B ^ (eBase + Δout.length + 4) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega))
      have hposK : 1 ≤ B ^ eK := Nat.pow_pos (by omega)
      have hK2 : 2 * B ^ eK ≤ B ^ (eK + 1) := by
        calc _ ≤ B * B ^ eK := Nat.mul_le_mul_right _ hB
          _ = B ^ (eK + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      obtain ⟨a, b, rest, hpre, hpost⟩ :=
        pktTranslateS1List_swapHead ρ E δ₁ δ₂ (PKTWitList.split Δ₁ W).2
      refine ⟨W', hW', (PKTDerives.struct
        (hder.mono (fun _ ha => ha) (d' := D + dP') (by dsimp only [dP']; omega) hW_le (Nat.le_refl _))
        (fun _ ha => ha) (fun x hx => ?_) hdp hsz).steps_le (by omega)⟩
      rw [pktTranslateS1List_split ρ E Δ₁ W, hpre] at hx
      rw [pktTranslateS1List_append ρ E Δ₁, hpost]
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      exact hx.elim Or.inl fun h1 => h1.elim (fun e => Or.inr (Or.inr (Or.inl e)))
        fun h2 => h2.elim (fun e => Or.inr (Or.inl e)) (Or.inr ∘ Or.inr ∘ Or.inr)
  | @exStrR Lc Γc Δc Y t φ F hlen _ ih =>
      obtain ⟨dW, eW, dP, eP, eK, h⟩ := ih
      exact compileVTC0_exStrR Lc Γc Δc Y t φ F hlen dW eW dP eP eK h
  | @exStrRename Lc Γc Δc Y Z t φ hL _ ih =>
      obtain ⟨dW, eW, dP, eP, eK, h⟩ := ih
      refine ⟨dW, eW, dP, eP, eK, fun N B D S hB hS ρ E hρ hE hLen => ?_⟩
      obtain ⟨W, hW, hder⟩ := h N B D S hB hS ρ E hρ hE hLen
      have hEZ : PKTWitOk B (D + dW) eW S ρ E (.bExStr Y t φ :: Δc) (E Z, W) :=
        ⟨hLen (Z, t) hL, fun f hf =>
          ⟨Nat.le_trans (hE.2 Z f hf).1 (by omega),
           Nat.le_trans (hE.2 Z f hf).2 (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))⟩, hW⟩
      refine ⟨(E Z, W), hEZ, ?_⟩
      dsimp only [pktTranslateS1List] at hder ⊢
      rwa [pktTranslate_renameStr Y Z E φ ρ] at hder
  | @comp Lc Γc Δc Y t ψ x _ hY_t hY_ψ =>
      exact compileVTC0_comp Lc Γc Δc Y t ψ x hY_t hY_ψ
  | @cutSigmaB0 Lc Γc Δc φ _ _ ih₁ ih₂ =>
      obtain ⟨dW₁, eW₁, dP₁, eP₁, eK₁, h1⟩ := ih₁
      obtain ⟨dW₂, eW₂, dP₂, eP₂, eK₂, h2⟩ := ih₂
      obtain ⟨dW, eW, dP, eP, eK, hComb⟩ :=
        pkt_combine_cut_ite Γc Δc dW₁ eW₁ dP₁ eP₁ eK₁ dW₂ eW₂ dP₂ eP₂ eK₂ φ.qdepth (pktSizeExp φ)
      refine ⟨dW, eW, dP, eP, eK, fun N B D S hB hS ρ E hρ hE hLen => ?_⟩
      obtain ⟨W₁, hW₁, hder₁⟩ := h1 N B D S hB hS ρ E hρ hE hLen
      obtain ⟨W₂, hW₂, hder₂⟩ := h2 N B D S hB hS ρ E hρ hE hLen
      exact ⟨PKTWitList.ite (pktTranslate ρ E φ) Δc W₂ W₁,
        hComb N B D S hB hS ρ E (pktTranslate ρ E φ) W₁ W₂ hρ hE
          (depth_pktTranslate_le hE φ ρ) (size_pktTranslate_le φ B D S hB hS ρ E hρ hE)
          hW₁ hW₂ hder₁ hder₂⟩
  | @cutSigmaB1 Lc Γc Δc Y Z t φ hZ_L hZ_t hZ_Γ hZ_Δ hZ_φ _ _ ih₁ ih₂ =>
      obtain ⟨dW₁, eW₁, dP₁, eP₁, eK₁, h1⟩ := ih₁
      obtain ⟨dW₂, eW₂, dP₂, eP₂, eK₂, h2⟩ := ih₂
      exact compileVTC0_cutSigmaB1 Lc Γc Δc Y Z t φ hZ_L hZ_t hZ_Γ hZ_Δ hZ_φ
        dW₁ eW₁ dP₁ eP₁ eK₁ dW₂ eW₂ dP₂ eP₂ eK₂ h1 h2
  | @numOnesAx Lc Γc Δc _ X Y nTerm wTerm hY_X hY_n hY_w =>
      exact compileVTC0_numOnesAx Lc Γc Δc X Y nTerm wTerm hY_X hY_n hY_w
  | bfvAx hT _ _ _ => cases hT
  | indSigmaB1 hT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hT

/-! ## Section 3: Main Theorem 1 (`VTC⁰ → PKT`) & Lower-Bound Transfer -/

/-- **General Environment Translation (`VTC⁰` → Constant-Depth Polynomial `PKT`):**
every `VTC0Proof L Γ (Δ.map .s0)` compiles constructively into constants `d, eK, eSz` (depending
solely on `π`) such that for any propositional variable count `N`, bound `B ≥ 2`, base depth `D`,
base formula size `S ≥ 1`, numeric assignment `ρ ≤ B`, and length-matching `PKTFormula` string
environment `E`, there exists a concrete `PKTDerivation ([] : CNF N) (D + d)` of
`Γ.map (pktTranslate ρ E) ⇒ Δ.map (pktTranslate ρ E)` with step count `≤ B ^ eK + 1` and total
symbol size `≤ B ^ eSz * S`. -/
theorem vtc0_proof_translates_to_poly_pkt_env {L : List (Nat × NumTerm)}
    {Γ Δ : List SigmaB0Form} (π : VTC0Proof L Γ (Δ.map .s0)) :
    ∃ d eK eSz : Nat, ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E L →
        ∃ D_pkt : PKTDerivation ([] : CNF N) (D + d)
            ⟨Γ.map (pktTranslate ρ E), Δ.map (pktTranslate ρ E)⟩,
          D_pkt.stepCount ≤ B ^ eK + 1 ∧ D_pkt.symbolSize ≤ B ^ eSz * S := by
  obtain ⟨dW, eW, dP, eP, eK, h⟩ := compileVTC0Proof π
  let d := max dP (max (pktListQDepth Γ) (pktListQDepth Δ))
  let eBase := max eP (max (pktListSizeExp Γ) (pktListSizeExp Δ))
  let eW' := eBase + 3
  let eSz := eK + eW' + 3
  refine ⟨d, eK, eSz, fun N B D S hB hS ρ E hρ hE hLen => ?_⟩
  obtain ⟨W, _, hder⟩ := h N B D S hB hS ρ E hρ hE hLen
  rw [pktTranslateS1List_ofS0] at hder
  have hW_le : B ^ eP * S ≤ B ^ eW' * S :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eW', eBase]; omega))
  have hd' := hder.mono (fun _ ha => ha) (d' := D + d) (by dsimp only [d]; omega) hW_le (Nat.le_refl _)
  have htarget_d : (⟨Γ.map (pktTranslate ρ E), Δ.map (pktTranslate ρ E)⟩ : PKTSequent N).depth ≤
      D + d := by
    have h1 := maxDepth_map_pktTranslate_le hE ρ Γ
    have h2 := maxDepth_map_pktTranslate_le hE ρ Δ
    dsimp only [PKTSequent.depth, d]; omega
  have htarget_s : (⟨Γ.map (pktTranslate ρ E), Δ.map (pktTranslate ρ E)⟩ : PKTSequent N).size ≤
      B ^ eW' * S := by
    have h1 := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Γ
    have h2 := sumSize_map_pktTranslate_le hB hS ρ E hρ hE Δ
    have h1m : B ^ pktListSizeExp Γ * S ≤ B ^ eBase * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega))
    have h2m : B ^ pktListSizeExp Δ * S ≤ B ^ eBase * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eBase]; omega))
    have hpos : 1 ≤ B ^ eBase * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have h8 : 8 * (B ^ eBase * S) ≤ B ^ eW' * S := by
      calc _ ≤ B ^ 3 * (B ^ eBase * S) := Nat.mul_le_mul_right _ (pow3_ge_8 hB)
        _ = B ^ eW' * S := by dsimp only [eW']; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    dsimp only [PKTSequent.size]; omega
  obtain ⟨D_pkt, hsteps, hsym⟩ := PKTDerives.toDerivation hd' htarget_d htarget_s
  refine ⟨D_pkt, hsteps, ?_⟩
  have hposK : 1 ≤ B ^ eK := Nat.pow_pos (by omega)
  have hposW : 1 ≤ B ^ eW' * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hmul : (B ^ eK + 1) * (B ^ eW' * S) + 1 ≤ 3 * (B ^ eK * (B ^ eW' * S)) := by
    rw [Nat.add_mul, Nat.one_mul]
    have h1 : B ^ eW' * S ≤ B ^ eK * (B ^ eW' * S) := Nat.le_mul_of_pos_left _ hposK
    have h2 : 1 ≤ B ^ eK * (B ^ eW' * S) := Nat.mul_pos hposK hposW
    omega
  have hfin : 3 * (B ^ eK * (B ^ eW' * S)) ≤ B ^ eSz * S := by
    calc _ ≤ B ^ 3 * (B ^ eK * (B ^ eW' * S)) := Nat.mul_le_mul_right _ (by have := pow3_ge_8 hB; omega)
      _ = B ^ eSz * S := by
          dsimp only [eSz]
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (B ^ 3), Nat.mul_assoc (B ^ eK),
            Nat.mul_comm (B ^ 3), ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.le_trans hsym (Nat.le_trans hmul hfin)

/-- Canonical `n`-bit atomic `PKTFormula` string environment mapping every string variable to the
`n` propositional input bits `var 0, …, var (n - 1)`. -/
def stdPKTEnv (n : Nat) : Nat → List (PKTFormula n) :=
  fun _ => (List.range n).map fun i => if h : i < n then .var ⟨i, h⟩ else .const false

/-- Exact length of every string in `stdPKTEnv n` is `n`. -/
theorem stdPKTEnv_length (n U : Nat) : (stdPKTEnv n U).length = n := by
  dsimp only [stdPKTEnv]; rw [List.length_map, List.length_range]

/-- Every string in `stdPKTEnv n` is bounded at `(n + 2, 0, 1)`. -/
theorem stdPKTEnv_bounded (n : Nat) : PKTEnvBounded (n + 2) 0 1 (stdPKTEnv n) := by
  refine ⟨fun U => by rw [stdPKTEnv_length]; omega, fun U f hf => ?_⟩
  dsimp only [stdPKTEnv] at hf
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  split_ifs <;> exact ⟨Nat.le_refl 0, Nat.le_refl 1⟩

/-- **Main Theorem 1 (Cook–Nguyen Ch. IX: `VTC⁰` → Constant-Depth Polynomial `PKT`):**
every `VTC⁰` proof `π : VTC0Proof [] Γ (Δ.map .s0)` translates constructively into constants
`d, k : Nat` (depending solely on `π`) such that for every input length `n`, there exists a
concrete depth-`d` `PKTDerivation ([] : CNF n) d` of the translated sequent
`Γ.map (pktTranslate (fun _ => 0) (stdPKTEnv n)) ⇒ Δ.map (pktTranslate (fun _ => 0) (stdPKTEnv n))`
with total symbol size at most `(n + 2) ^ k`. -/
theorem vtc0_proof_translates_to_poly_pkt {Γ Δ : List SigmaB0Form}
    (π : VTC0Proof [] Γ (Δ.map .s0)) :
    ∃ d k : Nat, ∀ n : Nat,
      ∃ D_pkt : PKTDerivation ([] : CNF n) d
          ⟨Γ.map (pktTranslate (fun _ => 0) (stdPKTEnv n)),
           Δ.map (pktTranslate (fun _ => 0) (stdPKTEnv n))⟩,
        D_pkt.symbolSize ≤ (n + 2) ^ k := by
  obtain ⟨d, _, eSz, h⟩ := vtc0_proof_translates_to_poly_pkt_env π
  refine ⟨d, eSz, fun n => ?_⟩
  obtain ⟨D_pkt, _, hsym⟩ := h n (n + 2) 0 1 (by omega) (Nat.le_refl 1) (fun _ => 0) (stdPKTEnv n)
    (fun _ => Nat.zero_le _) (stdPKTEnv_bounded n) (fun _ hp => by cases hp)
  exact ⟨D_pkt.monoDepth (by omega),
    by simpa only [PKTDerivation.monoDepth, PKTDerivation.symbolSize, Nat.mul_one] using hsym⟩

/-- Shift all line references inside a `PKTStep n` by an offset `off`. -/
def pktStepShift {n : Nat} (off : Nat) : PKTStep n → PKTStep n
  | .ax φ => .ax φ
  | .hyp c => .hyp c
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ' Δ' => .struct (i + off) Γ' Δ'
  | .cut i j φ Γ Δ => .cut (i + off) (j + off) φ Γ Δ
  | .negL i φ Γ Δ => .negL (i + off) φ Γ Δ
  | .negR i φ Γ Δ => .negR (i + off) φ Γ Δ
  | .andL i k fs Γ Δ => .andL (i + off) k fs Γ Δ
  | .andR idxs fs Γ Δ => .andR (idxs.map (· + off)) fs Γ Δ
  | .orL idxs fs Γ Δ => .orL (idxs.map (· + off)) fs Γ Δ
  | .orR i k fs Γ Δ => .orR (i + off) k fs Γ Δ
  | .thZeroR fs => .thZeroR fs
  | .thEmptyL k => .thEmptyL k
  | .thConsL i j k φ fs Γ Δ => .thConsL (i + off) (j + off) k φ fs Γ Δ
  | .thConsR i j k φ fs Γ Δ => .thConsR (i + off) (j + off) k φ fs Γ Δ

private theorem pktStepsValid_nil_to_cnf {n : Nat} (cnf : CNF n) :
    ∀ (steps : List (PKTStep n)) (prev : List (PKTSequent n)),
      pktStepsValid [] prev steps = true → pktStepsValid cnf prev steps = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [pktStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, pktStepsValid_nil_to_cnf cnf ss (prev ++ [s.sequent]) hv.2⟩
      cases s with
      | hyp c => simp [PKTStep.isValid] at hv
      | ax _ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _
      | negL _ _ _ _ | negR _ _ _ _ | andL _ _ _ _ _ | andR _ _ _ _
      | orL _ _ _ _ | orR _ _ _ _ _ | thZeroR _ | thEmptyL _
      | thConsL _ _ _ _ _ _ _ | thConsR _ _ _ _ _ _ _ => exact hv.1

private theorem pktStepShift_valid {n : Nat} (cnf : CNF n) (off : Nat) :
    ∀ (steps : List (PKTStep n)) (base prev : List (PKTSequent n)),
      base.length = off →
      pktRun (base ++ prev) (steps.map (pktStepShift off)) = base ++ pktRun prev steps ∧
      (pktStepsValid cnf prev steps = true →
        pktStepsValid cnf (base ++ prev) (steps.map (pktStepShift off)) = true)
  | [], _, _, _ => ⟨rfl, fun _ => rfl⟩
  | s :: ss, base, prev, hblen => by
      have hseq : (pktStepShift off s).sequent = s.sequent := by cases s <;> rfl
      have hget : ∀ idx : Nat, GetElem?.getElem? (base ++ prev) (idx + off) = prev[idx]? := fun idx => by
        rw [List.getElem?_append_right (by omega), hblen, Nat.add_sub_cancel]
      have hrec := pktStepShift_valid cnf off ss base (prev ++ [s.sequent]) hblen
      rw [List.map_cons, pktRun, pktRun, hseq, List.append_assoc]
      refine ⟨hrec.1, fun hv => ?_⟩
      simp only [pktStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, by rw [hseq, List.append_assoc]; exact hrec.2 hv.2⟩
      cases s with
      | ax _ | hyp _ | constFalseL | constTrueR | thZeroR _ | thEmptyL _ => exact hv.1
      | struct i _ _ => simpa only [pktStepShift, PKTStep.isValid, hget] using hv.1
      | cut i j _ _ _ => simpa only [pktStepShift, PKTStep.isValid, hget] using hv.1
      | negL i _ _ _ | negR i _ _ _ | andL i _ _ _ _ | orR i _ _ _ _ =>
          simpa only [pktStepShift, PKTStep.isValid, hget] using hv.1
      | thConsL i j _ _ _ _ _ | thConsR i j _ _ _ _ _ =>
          simpa only [pktStepShift, PKTStep.isValid, hget] using hv.1
      | andR idxs fs Γ Δ =>
          dsimp only [pktStepShift, PKTStep.isValid] at hv ⊢
          simp only [List.length_map, Bool.and_eq_true, List.all_eq_true] at hv ⊢
          refine ⟨hv.1.1, fun p hp => ?_⟩
          obtain ⟨⟨i0, f0⟩, hzip, hp_eq⟩ : ∃ q ∈ idxs.zip fs, (q.1 + off, q.2) = p := by
            have hzipM : (idxs.map (· + off)).zip fs = (idxs.zip fs).map fun q => (q.1 + off, q.2) := by
              clear hv hp hseq hrec; induction idxs generalizing fs with
              | nil => simp
              | cons a l ih => cases fs with | nil => rfl | cons b l2 => simp [List.zip_cons_cons, ih]
            rw [hzipM, List.mem_map] at hp; exact hp
          subst hp_eq
          have h1 := hv.1.2 (i0, f0) hzip
          simpa only [hget] using h1
      | orL idxs fs Γ Δ =>
          dsimp only [pktStepShift, PKTStep.isValid] at hv ⊢
          simp only [List.length_map, Bool.and_eq_true, List.all_eq_true] at hv ⊢
          refine ⟨hv.1.1, fun p hp => ?_⟩
          obtain ⟨⟨i0, f0⟩, hzip, hp_eq⟩ : ∃ q ∈ idxs.zip fs, (q.1 + off, q.2) = p := by
            have hzipM : (idxs.map (· + off)).zip fs = (idxs.zip fs).map fun q => (q.1 + off, q.2) := by
              clear hv hp hseq hrec; induction idxs generalizing fs with
              | nil => simp
              | cons a l ih => cases fs with | nil => rfl | cons b l2 => simp [List.zip_cons_cons, ih]
            rw [hzipM, List.mem_map] at hp; exact hp
          subst hp_eq
          have h1 := hv.1.2 (i0, f0) hzip
          simpa only [hget] using h1

/-- Combine a `PKT` derivation of `⟨[], [φ]⟩` from `cnf` with a pure `PKT` derivation of
`⟨[φ], []⟩` into a `PKTRefutation cnf (max d₀ d₁)` via a single cut step. -/
theorem pktDerivation_cut_to_refutation {n d₀ d₁ : Nat} {cnf : CNF n} {φ : PKTFormula n}
    (D₀ : PKTDerivation cnf d₀ ⟨[], [φ]⟩) (D₁ : PKTDerivation ([] : CNF n) d₁ ⟨[φ], []⟩) :
    ∃ R : PKTRefutation cnf (max d₀ d₁),
      R.symbolSize ≤ D₀.symbolSize + D₁.symbolSize + 1 := by
  let off := D₀.steps.length
  let shifted := D₁.steps.map (pktStepShift off)
  have hrun0_len : (pktRun [] D₀.steps).length = off := by rw [pktRun_length, List.length_nil, Nat.zero_add]
  have hshift := pktStepShift_valid cnf off D₁.steps (pktRun [] D₀.steps) [] hrun0_len
  have hv1_cnf : pktStepsValid cnf [] D₁.steps = true := pktStepsValid_nil_to_cnf cnf D₁.steps [] D₁.valid
  have hrun_mid : pktRun [] (D₀.steps ++ shifted) = pktRun [] D₀.steps ++ pktRun [] D₁.steps := by
    rw [pktRun_append]; simpa only [List.append_nil] using hshift.1
  have hv_mid : pktStepsValid cnf [] (D₀.steps ++ shifted) = true := by
    rw [pktStepsValid_append, D₀.valid, Bool.true_and]
    simpa only [List.append_nil] using hshift.2 hv1_cnf
  let i₀ := D₀.steps.length - 1
  let i₁ := off + (D₁.steps.length - 1)
  let cutStep : PKTStep n := .cut i₀ i₁ φ [] []
  let steps := (D₀.steps ++ shifted) ++ [cutStep]
  have hpos0 : 0 < D₀.steps.length := List.length_pos_of_ne_nil D₀.nonempty
  have hpos1 : 0 < D₁.steps.length := List.length_pos_of_ne_nil D₁.nonempty
  have hget0 : GetElem?.getElem? (pktRun [] (D₀.steps ++ shifted)) i₀ = some ⟨[], [φ]⟩ := by
    rw [hrun_mid, List.getElem?_append_left (by rw [hrun0_len]; omega)]
    have hlt : i₀ < (pktRun [] D₀.steps).length := by rw [hrun0_len]; omega
    have hlast := D₀.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hlast
    rw [List.getElem?_eq_getElem hlt, hlast]
  have hget1 : GetElem?.getElem? (pktRun [] (D₀.steps ++ shifted)) i₁ = some ⟨[φ], []⟩ := by
    rw [hrun_mid, List.getElem?_append_right (by rw [hrun0_len]; omega), hrun0_len, Nat.add_sub_cancel_left]
    have hlt : D₁.steps.length - 1 < (pktRun [] D₁.steps).length := by rw [pktRun_length]; omega
    have hlast := D₁.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hlast
    rw [List.getElem?_eq_getElem hlt, hlast]
  have hv_all : pktStepsValid cnf [] steps = true := by
    rw [pktStepsValid_append, hv_mid, Bool.true_and]
    simp only [pktStepsValid, cutStep, PKTStep.isValid, hget0, hget1, Bool.and_self, decide_true]
  have hrun_all : pktRun [] steps = (pktRun [] D₀.steps ++ pktRun [] D₁.steps) ++ [⟨[], []⟩] := by
    dsimp only [steps]; rw [pktRun_append, hrun_mid]; rfl
  have hlast_all : (pktRun [] steps).getD (steps.length - 1) ⟨[], []⟩ = ⟨[], []⟩ := by
    rw [hrun_all]
    have hlen : steps.length - 1 = (pktRun [] D₀.steps ++ pktRun [] D₁.steps).length := by
      simp only [steps, shifted, List.length_append, List.length_singleton, List.length_map,
        pktRun_length, List.length_nil, Nat.zero_add]; omega
    rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hfold_max : ∀ (l : List (PKTSequent n)) (a : Nat),
      l.foldl (fun acc S => max acc S.depth) a = max a (l.foldl (fun acc S => max acc S.depth) 0) := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x xs ih =>
        intro a; dsimp only [List.foldl]; rw [ih (max a x.depth), ih (max 0 x.depth)]
        rw [Nat.zero_max, Nat.max_assoc]
  have hfold_add : ∀ (l : List (PKTSequent n)) (a : Nat),
      l.foldl (fun acc S => acc + S.size) a = a + l.foldl (fun acc S => acc + S.size) 0 := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x xs ih =>
        intro a; dsimp only [List.foldl]; rw [ih (a + x.size), ih (0 + x.size)]
        rw [Nat.zero_add, Nat.add_assoc]
  have hdep : (pktRun [] steps).foldl (fun acc S => max acc S.depth) 0 ≤ max d₀ d₁ := by
    rw [hrun_all, List.foldl_append, List.foldl_append, hfold_max, hfold_max]
    dsimp only [List.foldl]
    have hnil : (⟨[], []⟩ : PKTSequent n).depth = 0 := rfl
    rw [hnil]
    have h0 := D₀.depth_le; have h1 := D₁.depth_le; omega
  refine ⟨⟨steps, hv_all, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), hlast_all, hdep⟩, ?_⟩
  dsimp only [PKTDerivation.symbolSize]
  rw [hrun_all, List.foldl_append, List.foldl_append, hfold_add, hfold_add]
  dsimp only [List.foldl, PKTSequent.size, PKTFormula.size.sumSize]
  omega

/-- **Lower-Bound Transfer (Tautologies: `TC⁰`-Frege Superpolynomial LB ⇒ `VTC⁰` Unprovability):**
if a `Σ^B_0` tautology family `φ` requires superpolynomial constant-depth `PKT` (`TC⁰`-Frege)
derivations, then `VTC⁰` cannot prove `[] ⇒ [.s0 φ]`. -/
theorem tc0_frege_superpoly_lb_implies_vtc0_unprovable (φ : SigmaB0Form)
    (hlb : ∀ d k : Nat, ∃ n : Nat,
      ∀ D_pkt : PKTDerivation ([] : CNF n) d
          ⟨[], [pktTranslate (fun _ => 0) (stdPKTEnv n) φ]⟩,
        (n + 2) ^ k < D_pkt.symbolSize) :
    IsEmpty (VTC0Proof [] [] [.s0 φ]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨d, k, hD⟩ := vtc0_proof_translates_to_poly_pkt (Γ := []) (Δ := [φ]) π
  obtain ⟨n, hgt⟩ := hlb d k
  obtain ⟨D_pkt, hle⟩ := hD n
  exact Nat.not_lt_of_ge hle (hgt D_pkt)

/-- **Lower-Bound Transfer (CNF Refutations: `TC⁰`-Frege Superpolynomial LB ⇒ `VTC⁰` Unprovability):**
suppose a `Σ^B_0` formula `Φ` is implied by `cnf n` in constant-depth polynomial-size `PKT`, and
`tc0PKFregeSystem` has no polynomial-size constant-depth refutations of `cnf`. Then `VTC⁰` cannot
refute `Φ` (`IsEmpty (VTC0Proof [] [Φ] [])`). -/
theorem tc0_frege_cnf_superpoly_lb_implies_vtc0_unprovable
    (cnf : (n : Nat) → CNF n) (Φ : SigmaB0Form) (d₀ k₀ : Nat)
    (hBridge : ∀ n : Nat,
      ∃ D₀ : PKTDerivation (cnf n) d₀ ⟨[], [pktTranslate (fun _ => 0) (stdPKTEnv n) Φ]⟩,
        D₀.symbolSize ≤ (n + 2) ^ k₀)
    (hlb : ∀ d k : Nat, ∃ n : Nat,
      ∀ R : (tc0PKFregeSystem d).Proof (cnf n), (n + 2) ^ k < (tc0PKFregeSystem d).size R) :
    IsEmpty (VTC0Proof [] [Φ] []) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨d₁, k₁, hD₁⟩ := vtc0_proof_translates_to_poly_pkt (Γ := [Φ]) (Δ := []) π
  let d := max d₀ d₁
  let k := max k₀ k₁ + 2
  obtain ⟨n, hgt⟩ := hlb d k
  obtain ⟨D₀, hle₀⟩ := hBridge n
  obtain ⟨D₁, hle₁⟩ := hD₁ n
  obtain ⟨R, hRsz⟩ := pktDerivation_cut_to_refutation D₀ D₁
  have hB : 2 ≤ n + 2 := by omega
  have hpos : 1 ≤ (n + 2) ^ max k₀ k₁ := Nat.pow_pos (by omega)
  have hle0' : D₀.symbolSize ≤ (n + 2) ^ max k₀ k₁ :=
    Nat.le_trans hle₀ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  have hle1' : D₁.symbolSize ≤ (n + 2) ^ max k₀ k₁ :=
    Nat.le_trans hle₁ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
  have h4 : 4 ≤ (n + 2) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
  have hbound : R.symbolSize ≤ (n + 2) ^ k := by
    calc R.symbolSize ≤ 4 * (n + 2) ^ max k₀ k₁ := by omega
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ max k₀ k₁ := Nat.mul_le_mul_right _ h4
      _ = (n + 2) ^ k := by dsimp only [k]; rw [Nat.mul_comm, ← Nat.pow_add]
  exact Nat.not_lt_of_ge hbound (hgt R)

end PNP.VTC0ToTC0FregeTranslation

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Vi0AC0PropSound
import PNP.SecondOrderBoundedArithHierarchy

/-!
# General `V⁰` Witnessing & Unconditional `V⁰ ⊊ V¹` Separation

Assembles the full soundness theorem (`vi0_extract_sound`), general constructive `Σ^B_1`
witnessing (`vi0_general_witnessing_spec`, `vi0_general_witnessing`), and derives the
`AC⁰` witnessing theorem and unconditional `V⁰ ⊊ V¹` separation via `Parity`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith

/-- Main structural soundness theorem for `vi0_extract` over all `ViProof 0 L Γ Δ` derivations
    on `Σ^B_1 ∪ Π^B_1` sequents. -/
theorem vi0_extract_sound :
    ∀ {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula} (d : ViProof 0 L Γ Δ),
      AllSigmaOrPiB 1 Γ = true → AllSigmaOrPiB 1 Δ = true →
      ∀ {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
        satSOLenCtx ρ σ L →
        AllCheckH0 ρ σ (inSlots Γ Δ) hsIn →
        ExistsCheckH0 ρ σ (outSlots Γ Δ) (vi0_extract d hsIn)
  | _, _, _, @ViProof.ofV0 _ _ _ _ π₀, _, _, _, ρ, σ, _, _ => by
      dsimp only [vi0_extract]
      exact existsCheckH0_replicate_s0 (v0Proof_sound π₀ ρ σ)
  | _, _, _, @ViProof.ofV0Ext _ _ _ _ π₀, _, _, _, ρ, σ, _, _ => by
      dsimp only [vi0_extract]
      exact existsCheckH0_replicate_s0 (v0ExtProof_sound π₀ ρ σ)
  | _, _, _, @ViProof.ax _ _ φ, hΓ, _, hsIn, ρ, σ, _, hIn => by
      obtain ⟨hφ, _⟩ := allSigmaOrPiB_hd.mp hΓ
      dsimp only [vi0_extract]
      by_cases hs : isStrictSigmaB1 φ = true
      · have hp : isStrictPiB1 φ = false := strictSigma_not_strictPi hs
        simp only [hs, hp, Bool.or_false, ↓reduceIte, outSlots, filterMap_outRightSlot_cons,
          filterMap_outLeftSlot_cons, List.filterMap_nil, List.nil_append, List.append_nil]
        simp only [inSlots, filterMap_inLeftSlot_cons, filterMap_inRightSlot_cons,
          List.filterMap_nil, hs, hp, Bool.false_eq_true, ↓reduceIte,
          List.nil_append, List.append_nil] at hIn
        exact ⟨((true, φ), hsIn.headD .unit), List.mem_cons_self, (allCheckH0_cons_split hIn).1⟩
      · have hsf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hs
        by_cases hp : isStrictPiB1 φ = true
        · simp only [hsf, hp, Bool.false_or, ↓reduceIte, outSlots, filterMap_outRightSlot_cons,
            filterMap_outLeftSlot_cons, List.filterMap_nil, List.nil_append, List.append_nil]
          simp only [inSlots, filterMap_inLeftSlot_cons, filterMap_inRightSlot_cons,
            List.filterMap_nil, hsf, hp, Bool.false_eq_true, ↓reduceIte,
            List.nil_append, List.append_nil] at hIn
          exact ⟨((false, φ), hsIn.headD .unit), List.mem_cons_self, (allCheckH0_cons_split hIn).1⟩
        · have hpf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hp
          have hns : hasNoStrQuant φ = true := hasNoStrQuant_of_not_strict hφ hsf hpf
          simp only [hsf, hpf, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            outSlots, filterMap_outRightSlot_cons, filterMap_outLeftSlot_cons,
            List.filterMap_nil, List.nil_append, List.append_nil]
          by_cases hsat : satSO ρ σ φ
          · refine ⟨((true, φ), .unit), List.mem_cons_self, ?_⟩
            rw [checkH0_hasNoStrQuant_iff hns .unit ρ σ]
            exact hsat
          · refine ⟨((false, φ), .unit), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            rw [checkH0_hasNoStrQuant_iff hns .unit ρ σ]
            exact hsat
  | _, _, _, @ViProof.lenAx _ _ Γ Δ X t hmem, _, _, _, ρ, σ, hL, _ => by
      dsimp only [vi0_extract]
      have hpi : isStrictPiB1 (.s0 (.eq (.len X) t)) = false := rfl
      have hslot : (true, SOFormula.s0 (.eq (.len X) t)) ∈
          outSlots Γ (.s0 (.eq (.len X) t) :: Δ) := by
        simp [outSlots_cons_right, hpi]
      refine ⟨((true, .s0 (.eq (.len X) t)), .unit), mem_zip_replicate hslot, ?_⟩
      rw [checkH0_hasNoStrQuant_iff rfl .unit ρ σ]
      simp only [↓reduceIte, satSO, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
      exact decide_eq_true (hL (X, t) hmem)
  | _, _, _, @ViProof.weakLen _ _ _ _ _ d, hΓ, hΔ, _, ρ, σ, hL, hIn =>
      vi0_extract_sound d hΓ hΔ ρ σ (fun q hq => hL q (List.mem_cons_of_mem _ hq)) hIn
  | _, _, _, @ViProof.weakL _ _ Γ Δ φ d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨_, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      dsimp only [vi0_extract]
      by_cases hs : isStrictSigmaB1 φ = true
      · simp only [inSlots_cons_left, hs, ↓reduceIte, List.singleton_append] at hIn
        simp only [hs, ↓reduceIte, outSlots_cons_left, List.nil_append, List.append_nil]
        exact vi0_extract_sound d hΓ' hΔ ρ σ hL (allCheckH0_cons_split hIn).2
      · have hsf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hs
        have hIn' : AllCheckH0 ρ σ (inSlots Γ Δ) hsIn := by
          simpa [inSlots_cons_left, hsf] using hIn
        have hlen := vi0_extract_length d hΓ' hΔ hsIn
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, outSlots_cons_left, List.append_assoc,
          List.singleton_append]
        exact existsCheckH0_insertAt (a := Δ.filterMap outRightSlot) (b := Γ.filterMap outLeftSlot)
          (by simpa [outSlots] using hlen) (Or.inr (vi0_extract_sound d hΓ' hΔ ρ σ hL hIn'))
  | _, _, _, @ViProof.weakR _ _ Γ Δ φ d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨_, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      dsimp only [vi0_extract]
      by_cases hp : isStrictPiB1 φ = true
      · simp only [inSlots_cons_right, hp, ↓reduceIte, List.append_assoc, List.singleton_append] at hIn
        simp only [hp, ↓reduceIte, outSlots_cons_right, List.nil_append]
        exact vi0_extract_sound d hΓ hΔ' ρ σ hL (allCheckH0_split_mid hIn).2
      · have hpf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hp
        have hIn' : AllCheckH0 ρ σ (inSlots Γ Δ) hsIn := by
          simpa [inSlots_cons_right, hpf, inSlots] using hIn
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, outSlots_cons_right, List.singleton_append]
        exact existsCheckH0_cons_of_tail (vi0_extract_sound d hΓ hΔ' ρ σ hL hIn')
  | _, _, _, @ViProof.contrL _ _ Γ Δ φ d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨hφ, _⟩ := allSigmaOrPiB_hd.mp hΓ
      have hΓ'' : AllSigmaOrPiB 1 (φ :: φ :: Γ) = true := allSigmaOrPiB_hd.mpr ⟨hφ, hΓ⟩
      dsimp only [vi0_extract]
      by_cases hs : isStrictSigmaB1 φ = true
      · simp only [inSlots, filterMap_inLeftSlot_cons, hs, ↓reduceIte, List.singleton_append] at hIn
        have hsp := allCheckH0_cons_split hIn
        have hIn' : AllCheckH0 ρ σ (inSlots (φ :: φ :: Γ) Δ) (hsIn.headD .unit :: hsIn) := by
          simpa [inSlots, filterMap_inLeftSlot_cons, hs] using allCheckH0_cons_mk hsp.1 hIn
        simp only [hs, ↓reduceIte, outSlots, filterMap_outLeftSlot_cons, List.nil_append,
          List.append_nil]
        have hp := vi0_extract_sound d hΓ'' hΔ ρ σ hL hIn'
        simp only [outSlots, filterMap_outLeftSlot_cons, hs, ↓reduceIte, List.nil_append,
          List.append_nil] at hp
        exact hp
      · have hsf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hs
        have hIn' : AllCheckH0 ρ σ (inSlots (φ :: φ :: Γ) Δ) hsIn := by
          simpa [inSlots, filterMap_inLeftSlot_cons, hsf] using hIn
        have hlen : (vi0_extract d hsIn).length =
            (Δ.filterMap outRightSlot ++ (false, φ) :: (false, φ) :: Γ.filterMap outLeftSlot).length := by
          rw [vi0_extract_length d hΓ'' hΔ hsIn]
          simp [outSlots, filterMap_outLeftSlot_cons, hsf, List.append_assoc]
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, outSlots, filterMap_outLeftSlot_cons,
          List.append_assoc, List.singleton_append]
        have hp := vi0_extract_sound d hΓ'' hΔ ρ σ hL hIn'
        simp only [outSlots, filterMap_outLeftSlot_cons, hsf, Bool.false_eq_true, ↓reduceIte,
          List.append_assoc, List.singleton_append] at hp
        exact existsCheckH0_contractAt hlen hp
  | _, _, _, @ViProof.contrR _ _ Γ Δ φ d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨hφ, _⟩ := allSigmaOrPiB_hd.mp hΔ
      have hΔ'' : AllSigmaOrPiB 1 (φ :: φ :: Δ) = true := allSigmaOrPiB_hd.mpr ⟨hφ, hΔ⟩
      dsimp only [vi0_extract]
      by_cases hp : isStrictPiB1 φ = true
      · simp only [inSlots, filterMap_inRightSlot_cons, hp, ↓reduceIte, List.append_assoc,
          List.singleton_append] at hIn
        have hsp := allCheckH0_split_mid hIn
        have hIn' : AllCheckH0 ρ σ (inSlots Γ (φ :: φ :: Δ))
            (insertAt (Γ.filterMap inLeftSlot).length
              (hsIn.getD (Γ.filterMap inLeftSlot).length .unit) hsIn) := by
          simpa [inSlots, filterMap_inRightSlot_cons, hp, List.append_assoc,
            List.singleton_append] using allCheckH0_insertAt hIn hsp.1
        simp only [hp, ↓reduceIte, outSlots, filterMap_outRightSlot_cons, List.nil_append]
        have hpr := vi0_extract_sound d hΓ hΔ'' ρ σ hL hIn'
        simp only [outSlots, filterMap_outRightSlot_cons, hp, ↓reduceIte, List.nil_append] at hpr
        exact hpr
      · have hpf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hp
        have hIn' : AllCheckH0 ρ σ (inSlots Γ (φ :: φ :: Δ)) hsIn := by
          simpa [inSlots, filterMap_inRightSlot_cons, hpf] using hIn
        have hlen : (vi0_extract d hsIn).length =
            ((true, φ) :: (true, φ) ::
              (Δ.filterMap outRightSlot ++ Γ.filterMap outLeftSlot)).length := by
          simpa [outSlots, filterMap_outRightSlot_cons, hpf] using vi0_extract_length d hΓ hΔ'' hsIn
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, outSlots, filterMap_outRightSlot_cons,
          List.singleton_append]
        have hpr := vi0_extract_sound d hΓ hΔ'' ρ σ hL hIn'
        simp only [outSlots, filterMap_outRightSlot_cons, hpf, Bool.false_eq_true, ↓reduceIte,
          List.singleton_append] at hpr
        exact existsCheckH0_contractAt
          (a := []) (b := Δ.filterMap outRightSlot ++ Γ.filterMap outLeftSlot) hlen hpr
  | _, _, _, @ViProof.exchL _ _ Γ₁ Γ₂ Δ φ ψ d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      simp only [allSigmaOrPiB_append, allSigmaOrPiB_hd] at hΓ
      rcases hΓ with ⟨hΓ₁, hψ, hφ, hΓ₂⟩
      have hΓp : AllSigmaOrPiB 1 (Γ₁ ++ φ :: ψ :: Γ₂) = true :=
        allSigmaOrPiB_append.mpr ⟨hΓ₁, allSigmaOrPiB_hd.mpr ⟨hφ, allSigmaOrPiB_hd.mpr ⟨hψ, hΓ₂⟩⟩⟩
      dsimp only [vi0_extract]
      by_cases h1 : isStrictSigmaB1 φ = true <;> by_cases h2 : isStrictSigmaB1 ψ = true
      · simp only [h1, h2, Bool.and_self, ↓reduceIte]
        have hIn' : AllCheckH0 ρ σ (inSlots (Γ₁ ++ φ :: ψ :: Γ₂) Δ)
            (listSwapAt (Γ₁.filterMap inLeftSlot).length hsIn) := by
          simp only [inSlots, List.filterMap_append, filterMap_inLeftSlot_cons, h1, h2,
            ↓reduceIte, List.singleton_append, List.append_assoc] at hIn ⊢
          exact allCheckH0_listSwapAt hIn
        have hprem := vi0_extract_sound d hΓp hΔ ρ σ hL hIn'
        simpa [outSlots, List.filterMap_append, filterMap_outLeftSlot_cons, h1, h2] using hprem
      · have h2f : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr h2
        simp only [h1, h2f, Bool.and_false, Bool.not_true, Bool.false_and, ↓reduceIte]
        have hIn' : AllCheckH0 ρ σ (inSlots (Γ₁ ++ φ :: ψ :: Γ₂) Δ) hsIn := by
          simpa [inSlots, List.filterMap_append, filterMap_inLeftSlot_cons, h1, h2f] using hIn
        simpa [outSlots, List.filterMap_append, filterMap_outLeftSlot_cons, h1, h2f] using
          vi0_extract_sound d hΓp hΔ ρ σ hL hIn'
      · have h1f : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, h2, Bool.false_and, Bool.not_true, Bool.and_false, ↓reduceIte]
        have hIn' : AllCheckH0 ρ σ (inSlots (Γ₁ ++ φ :: ψ :: Γ₂) Δ) hsIn := by
          simpa [inSlots, List.filterMap_append, filterMap_inLeftSlot_cons, h1f, h2] using hIn
        simpa [outSlots, List.filterMap_append, filterMap_outLeftSlot_cons, h1f, h2] using
          vi0_extract_sound d hΓp hΔ ρ σ hL hIn'
      · have h1f : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr h1
        have h2f : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr h2
        simp only [h1f, h2f, Bool.and_false, Bool.not_false, Bool.and_self, ↓reduceIte]
        have hIn' : AllCheckH0 ρ σ (inSlots (Γ₁ ++ φ :: ψ :: Γ₂) Δ) hsIn := by
          simpa [inSlots, List.filterMap_append, filterMap_inLeftSlot_cons, h1f, h2f] using hIn
        have hprem := vi0_extract_sound d hΓp hΔ ρ σ hL hIn'
        have hlen := vi0_extract_length d hΓp hΔ hsIn
        simp only [outSlots, List.filterMap_append, filterMap_outLeftSlot_cons, h1f, h2f,
          Bool.false_eq_true, ↓reduceIte, List.singleton_append, ← List.append_assoc] at hprem hlen ⊢
        rw [← List.length_append]
        exact existsCheckH0_listSwapAt (a := Δ.filterMap outRightSlot ++ Γ₁.filterMap outLeftSlot)
          (b := Γ₂.filterMap outLeftSlot) (by simpa [List.append_assoc] using hlen)
          (by simpa [List.append_assoc] using hprem)
  | _, _, _, @ViProof.exchR _ _ Γ Δ₁ Δ₂ φ ψ d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      simp only [allSigmaOrPiB_append, allSigmaOrPiB_hd] at hΔ
      rcases hΔ with ⟨hΔ₁, hψ, hφ, hΔ₂⟩
      have hΔp : AllSigmaOrPiB 1 (Δ₁ ++ φ :: ψ :: Δ₂) = true :=
        allSigmaOrPiB_append.mpr ⟨hΔ₁, allSigmaOrPiB_hd.mpr ⟨hφ, allSigmaOrPiB_hd.mpr ⟨hψ, hΔ₂⟩⟩⟩
      dsimp only [vi0_extract]
      by_cases h1 : isStrictPiB1 φ = true <;> by_cases h2 : isStrictPiB1 ψ = true
      · simp only [h1, h2, Bool.and_self, ↓reduceIte]
        have hIn' : AllCheckH0 ρ σ (inSlots Γ (Δ₁ ++ φ :: ψ :: Δ₂))
            (listSwapAt ((Γ.filterMap inLeftSlot).length + (Δ₁.filterMap inRightSlot).length) hsIn) := by
          simp only [inSlots, List.filterMap_append, filterMap_inRightSlot_cons, h1, h2,
            ↓reduceIte, List.singleton_append, ← List.append_assoc] at hIn ⊢
          rw [← List.length_append]
          exact allCheckH0_listSwapAt (a := Γ.filterMap inLeftSlot ++ Δ₁.filterMap inRightSlot)
            (b := Δ₂.filterMap inRightSlot) (by simpa [List.append_assoc] using hIn)
        have hprem := vi0_extract_sound d hΓ hΔp ρ σ hL hIn'
        simpa [outSlots, List.filterMap_append, filterMap_outRightSlot_cons, h1, h2] using hprem
      · have h2f : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr h2
        simp only [h1, h2f, Bool.and_false, Bool.not_true, Bool.false_and, ↓reduceIte]
        have hIn' : AllCheckH0 ρ σ (inSlots Γ (Δ₁ ++ φ :: ψ :: Δ₂)) hsIn := by
          simpa [inSlots, List.filterMap_append, filterMap_inRightSlot_cons, h1, h2f] using hIn
        simpa [outSlots, List.filterMap_append, filterMap_outRightSlot_cons, h1, h2f] using
          vi0_extract_sound d hΓ hΔp ρ σ hL hIn'
      · have h1f : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, h2, Bool.false_and, Bool.not_true, Bool.and_false, ↓reduceIte]
        have hIn' : AllCheckH0 ρ σ (inSlots Γ (Δ₁ ++ φ :: ψ :: Δ₂)) hsIn := by
          simpa [inSlots, List.filterMap_append, filterMap_inRightSlot_cons, h1f, h2] using hIn
        simpa [outSlots, List.filterMap_append, filterMap_outRightSlot_cons, h1f, h2] using
          vi0_extract_sound d hΓ hΔp ρ σ hL hIn'
      · have h1f : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr h1
        have h2f : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr h2
        simp only [h1f, h2f, Bool.and_false, Bool.not_false, Bool.and_self, ↓reduceIte]
        have hIn' : AllCheckH0 ρ σ (inSlots Γ (Δ₁ ++ φ :: ψ :: Δ₂)) hsIn := by
          simpa [inSlots, List.filterMap_append, filterMap_inRightSlot_cons, h1f, h2f] using hIn
        have hprem := vi0_extract_sound d hΓ hΔp ρ σ hL hIn'
        have hlen := vi0_extract_length d hΓ hΔp hsIn
        simp only [outSlots, List.filterMap_append, filterMap_outRightSlot_cons, h1f, h2f,
          Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.append_assoc] at hprem hlen ⊢
        exact existsCheckH0_listSwapAt hlen hprem
  | _, _, _, @ViProof.s0LiftL _ _ Γ Δ φ ψ hl d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨_, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hΓp : AllSigmaOrPiB 1 (ψ :: Γ) = true := allSigmaOrPiB_hd.mpr ⟨hl.isSigmaOrPiB 1, hΓ'⟩
      have hnsψ := s0Lift_hasNoStrQuant hl
      have hs0f : isStrictSigmaB1 (.s0 φ) = false := rfl
      have hψf : isStrictSigmaB1 ψ = false := by simp [isStrictSigmaB1, hnsψ]
      have hIn' : AllCheckH0 ρ σ (inSlots (ψ :: Γ) Δ) hsIn := by
        simpa [inSlots_cons_left, hs0f, hψf] using hIn
      have hprem := vi0_extract_sound d hΓp hΔ ρ σ hL hIn'
      have hlen := vi0_extract_length d hΓp hΔ hsIn
      simp only [outSlots_cons_left, hψf, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
        List.singleton_append] at hprem hlen
      simp only [vi0_extract, outSlots_cons_left, hs0f, Bool.false_eq_true, ↓reduceIte,
        List.append_assoc, List.singleton_append]
      refine existsCheckH0_replaceSlot_id hlen hprem (fun w hw => ?_)
      rw [checkH0_hasNoStrQuant_iff hnsψ w ρ σ] at hw
      rw [checkH0_hasNoStrQuant_iff rfl w ρ σ]
      exact fun hs0 => hw ((hl.sat_iff ρ σ).mp hs0)
  | _, _, _, @ViProof.s0UnliftL _ _ Γ Δ φ ψ hl d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨_, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hΓp : AllSigmaOrPiB 1 (.s0 φ :: Γ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB], hΓ'⟩
      have hnsψ := s0Lift_hasNoStrQuant hl
      have hs0f : isStrictSigmaB1 (.s0 φ) = false := rfl
      have hψf : isStrictSigmaB1 ψ = false := by simp [isStrictSigmaB1, hnsψ]
      have hIn' : AllCheckH0 ρ σ (inSlots (.s0 φ :: Γ) Δ) hsIn := by
        simpa [inSlots_cons_left, hs0f, hψf] using hIn
      have hprem := vi0_extract_sound d hΓp hΔ ρ σ hL hIn'
      have hlen := vi0_extract_length d hΓp hΔ hsIn
      simp only [outSlots_cons_left, hs0f, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
        List.singleton_append] at hprem hlen
      simp only [vi0_extract, outSlots_cons_left, hψf, Bool.false_eq_true, ↓reduceIte,
        List.append_assoc, List.singleton_append]
      refine existsCheckH0_replaceSlot_id hlen hprem (fun w hw => ?_)
      rw [checkH0_hasNoStrQuant_iff rfl w ρ σ] at hw
      rw [checkH0_hasNoStrQuant_iff hnsψ w ρ σ]
      exact fun hψsat => hw ((hl.sat_iff ρ σ).mpr hψsat)
  | _, _, _, @ViProof.s0LiftR _ _ Γ Δ φ ψ hl d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨_, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hΔp : AllSigmaOrPiB 1 (ψ :: Δ) = true := allSigmaOrPiB_hd.mpr ⟨hl.isSigmaOrPiB 1, hΔ'⟩
      have hnsψ := s0Lift_hasNoStrQuant hl
      have hs0f : isStrictPiB1 (.s0 φ) = false := rfl
      have hψf : isStrictPiB1 ψ = false := by simp [isStrictPiB1, hnsψ]
      have hIn' : AllCheckH0 ρ σ (inSlots Γ (ψ :: Δ)) hsIn := by
        simpa [inSlots_cons_right, hs0f, hψf, inSlots] using hIn
      have hprem := vi0_extract_sound d hΓ hΔp ρ σ hL hIn'
      have hlen := vi0_extract_length d hΓ hΔp hsIn
      simp only [outSlots_cons_right, hψf, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
        at hprem hlen
      simp only [vi0_extract, outSlots_cons_right, hs0f, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append]
      refine existsCheckH0_replaceSlot_id (a := []) (b := outSlots Γ Δ) hlen hprem (fun w hw => ?_)
      rw [checkH0_hasNoStrQuant_iff hnsψ w ρ σ] at hw
      rw [checkH0_hasNoStrQuant_iff rfl w ρ σ]
      exact (hl.sat_iff ρ σ).mpr hw
  | _, _, _, @ViProof.s0UnliftR _ _ Γ Δ φ ψ hl d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨_, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hΔp : AllSigmaOrPiB 1 (.s0 φ :: Δ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB], hΔ'⟩
      have hnsψ := s0Lift_hasNoStrQuant hl
      have hs0f : isStrictPiB1 (.s0 φ) = false := rfl
      have hψf : isStrictPiB1 ψ = false := by simp [isStrictPiB1, hnsψ]
      have hIn' : AllCheckH0 ρ σ (inSlots Γ (.s0 φ :: Δ)) hsIn := by
        simpa [inSlots_cons_right, hs0f, hψf, inSlots] using hIn
      have hprem := vi0_extract_sound d hΓ hΔp ρ σ hL hIn'
      have hlen := vi0_extract_length d hΓ hΔp hsIn
      simp only [outSlots_cons_right, hs0f, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
        at hprem hlen
      simp only [vi0_extract, outSlots_cons_right, hψf, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append]
      refine existsCheckH0_replaceSlot_id (a := []) (b := outSlots Γ Δ) hlen hprem (fun w hw => ?_)
      rw [checkH0_hasNoStrQuant_iff rfl w ρ σ] at hw
      rw [checkH0_hasNoStrQuant_iff hnsψ w ρ σ]
      exact (hl.sat_iff ρ σ).mp hw
  | _, _, _, @ViProof.negL _ _ Γ Δ φ d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨hneg, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hφ : IsSigmaOrPiB 1 φ = true := by
        simpa [IsSigmaOrPiB, isSigmaB_neg, isPiB_neg, Bool.or_comm] using hneg
      have hΔp := allSigmaOrPiB_hd.mpr ⟨hφ, hΔ⟩
      dsimp only [vi0_extract]
      by_cases hs : isStrictSigmaB1 (.neg φ) = true
      · have hp : isStrictPiB1 φ = true := by simpa [isStrictSigmaB1_neg] using hs
        have hIn' : AllCheckH0 ρ σ (inSlots Γ (φ :: Δ))
            (rotateFrontTo (Γ.filterMap inLeftSlot).length hsIn) := by
          simp only [inSlots, filterMap_inLeftSlot_cons, hs, ↓reduceIte,
            List.singleton_append] at hIn
          simp only [inSlots, filterMap_inRightSlot_cons, hp, ↓reduceIte, List.append_assoc,
            List.singleton_append]
          exact allCheckH0_rotateFrontTo hIn (fun hx => by
            simpa [checkH0_neg_eval] using hx)
        simp only [hs, ↓reduceIte, outSlots, filterMap_outLeftSlot_cons, List.nil_append,
          List.append_nil]
        have hpr := vi0_extract_sound d hΓ' hΔp ρ σ hL hIn'
        simp only [outSlots, filterMap_outRightSlot_cons, hp, ↓reduceIte, List.nil_append] at hpr
        exact hpr
      · have hsf : isStrictSigmaB1 (.neg φ) = false := Bool.eq_false_iff.mpr hs
        have hpf : isStrictPiB1 φ = false := by simpa [isStrictSigmaB1_neg] using hsf
        have hIn' : AllCheckH0 ρ σ (inSlots Γ (φ :: Δ)) hsIn := by
          simpa [inSlots, filterMap_inLeftSlot_cons, filterMap_inRightSlot_cons, hsf, hpf] using hIn
        have hprem := vi0_extract_sound d hΓ' hΔp ρ σ hL hIn'
        have hlen := vi0_extract_length d hΓ' hΔp hsIn
        simp only [outSlots, filterMap_outRightSlot_cons, hpf, Bool.false_eq_true, ↓reduceIte,
          List.singleton_append] at hprem hlen
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, outSlots, filterMap_outLeftSlot_cons,
          List.append_assoc, List.singleton_append]
        exact existsCheckH0_rotateFrontTo (a := Δ.filterMap outRightSlot) (b := Γ.filterMap outLeftSlot)
          hlen hprem (fun w hw => by
            simpa [checkH0_neg_eval] using hw)
  | _, _, _, @ViProof.negR _ _ Γ Δ φ d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨hneg, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hφ : IsSigmaOrPiB 1 φ = true := by
        simpa [IsSigmaOrPiB, isSigmaB_neg, isPiB_neg, Bool.or_comm] using hneg
      have hΓp := allSigmaOrPiB_hd.mpr ⟨hφ, hΓ⟩
      dsimp only [vi0_extract]
      by_cases hp : isStrictPiB1 (.neg φ) = true
      · have hs : isStrictSigmaB1 φ = true := by simpa [isStrictPiB1_neg] using hp
        have hIn' : AllCheckH0 ρ σ (inSlots (φ :: Γ) Δ)
            (rotateFrom (Γ.filterMap inLeftSlot).length hsIn) := by
          simp only [inSlots, filterMap_inRightSlot_cons, hp, ↓reduceIte, List.append_assoc,
            List.singleton_append] at hIn
          simp only [inSlots, filterMap_inLeftSlot_cons, hs, ↓reduceIte, List.singleton_append]
          exact allCheckH0_rotateFrom hIn (fun h hx => by
            simpa [checkH0_neg_eval] using hx)
        simp only [hp, ↓reduceIte, outSlots, filterMap_outRightSlot_cons, List.nil_append]
        have hpr := vi0_extract_sound d hΓp hΔ' ρ σ hL hIn'
        simp only [outSlots, filterMap_outLeftSlot_cons, hs, ↓reduceIte, List.nil_append,
          List.append_nil] at hpr
        exact hpr
      · have hpf : isStrictPiB1 (.neg φ) = false := Bool.eq_false_iff.mpr hp
        have hsf : isStrictSigmaB1 φ = false := by simpa [isStrictPiB1_neg] using hpf
        have hIn' : AllCheckH0 ρ σ (inSlots (φ :: Γ) Δ) hsIn := by
          simpa [inSlots, filterMap_inRightSlot_cons, filterMap_inLeftSlot_cons, hpf, hsf] using hIn
        have hprem := vi0_extract_sound d hΓp hΔ' ρ σ hL hIn'
        have hlen := vi0_extract_length d hΓp hΔ' hsIn
        simp only [outSlots, filterMap_outLeftSlot_cons, hsf, Bool.false_eq_true, ↓reduceIte,
          List.append_assoc, List.singleton_append] at hprem hlen
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, outSlots, filterMap_outRightSlot_cons,
          List.singleton_append]
        exact existsCheckH0_rotateFrom hlen hprem (fun w hw => by
          simpa [checkH0_neg_eval] using hw)
  | _, _, _, @ViProof.andL _ _ _ _ φ ψ d, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      obtain ⟨hand, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have ⟨hφ, hψ⟩ := isSigmaOrPiB_1_and_sub hand
      have hΓp := allSigmaOrPiB_hd.mpr ⟨hφ, allSigmaOrPiB_hd.mpr ⟨hψ, hΓ'⟩⟩
      exact vi0_extract_sound_andL d hand
        (fun hs => vi0_extract_length d hΓp hΔ hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d hΓp hΔ ρ' σ' hL' hIn') ρ σ hL hIn
  | _, _, _, @ViProof.andR _ _ Γ Δ φ ψ d1 d2, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      obtain ⟨hand, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have ⟨hφ, hψ⟩ := isSigmaOrPiB_1_and_sub hand
      have hΔ1 := allSigmaOrPiB_hd.mpr ⟨hφ, hΔ'⟩
      have hΔ2 := allSigmaOrPiB_hd.mpr ⟨hψ, hΔ'⟩
      exact vi0_extract_sound_andR d1 d2 hand
        (fun hs => vi0_extract_length d1 hΓ hΔ1 hs)
        (fun hs => vi0_extract_length d2 hΓ hΔ2 hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d1 hΓ hΔ1 ρ' σ' hL' hIn')
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d2 hΓ hΔ2 ρ' σ' hL' hIn') ρ σ hL hIn
  | _, _, _, @ViProof.orL _ _ Γ Δ φ ψ d1 d2, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      obtain ⟨hor, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have ⟨hφ, hψ⟩ := isSigmaOrPiB_1_or_sub hor
      have hΓ1 := allSigmaOrPiB_hd.mpr ⟨hφ, hΓ'⟩
      have hΓ2 := allSigmaOrPiB_hd.mpr ⟨hψ, hΓ'⟩
      exact vi0_extract_sound_orL d1 d2 hor
        (fun hs => vi0_extract_length d1 hΓ1 hΔ hs)
        (fun hs => vi0_extract_length d2 hΓ2 hΔ hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d1 hΓ1 hΔ ρ' σ' hL' hIn')
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d2 hΓ2 hΔ ρ' σ' hL' hIn') ρ σ hL hIn
  | _, _, _, @ViProof.orR _ _ Γ Δ φ ψ d, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      obtain ⟨hor, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have ⟨hφ, hψ⟩ := isSigmaOrPiB_1_or_sub hor
      have hΔp := allSigmaOrPiB_hd.mpr ⟨hφ, allSigmaOrPiB_hd.mpr ⟨hψ, hΔ'⟩⟩
      exact vi0_extract_sound_orR d hor
        (fun hs => vi0_extract_length d hΓ hΔp hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d hΓ hΔp ρ' σ' hL' hIn') ρ σ hL hIn
  | _, _, _, @ViProof.impL _ _ Γ Δ φ ψ d1 d2, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      obtain ⟨himp, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have ⟨hφ, hψ⟩ := isSigmaOrPiB_1_imp_sub himp
      have hΔ1 := allSigmaOrPiB_hd.mpr ⟨hφ, hΔ⟩
      have hΓ2 := allSigmaOrPiB_hd.mpr ⟨hψ, hΓ'⟩
      exact vi0_extract_sound_impL d1 d2 himp
        (fun hs => vi0_extract_length d1 hΓ' hΔ1 hs)
        (fun hs => vi0_extract_length d2 hΓ2 hΔ hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d1 hΓ' hΔ1 ρ' σ' hL' hIn')
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d2 hΓ2 hΔ ρ' σ' hL' hIn') ρ σ hL hIn
  | _, _, _, @ViProof.impR _ _ Γ Δ φ ψ d, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      obtain ⟨himp, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have ⟨hφ, hψ⟩ := isSigmaOrPiB_1_imp_sub himp
      have hΓp := allSigmaOrPiB_hd.mpr ⟨hφ, hΓ⟩
      have hΔp := allSigmaOrPiB_hd.mpr ⟨hψ, hΔ'⟩
      exact vi0_extract_sound_impR d himp
        (fun hs => vi0_extract_length d hΓp hΔp hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d hΓp hΔp ρ' σ' hL' hIn') ρ σ hL hIn
  | _, _, _, @ViProof.bAllL _ _ Γ Δ x b s φ d, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      obtain ⟨_, h1⟩ := allSigmaOrPiB_hd.mp hΓ
      obtain ⟨hbAll, hΓ'⟩ := allSigmaOrPiB_hd.mp h1
      have hφs : IsSigmaOrPiB 1 (φ.substNum x s) = true := by
        simpa [IsSigmaOrPiB] using hbAll
      have hΓp := allSigmaOrPiB_hd.mpr ⟨hφs, hΓ'⟩
      exact vi0_extract_sound_bAllL d hbAll
        (fun hs => vi0_extract_length d hΓp hΔ hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d hΓp hΔ ρ' σ' hL' hIn') ρ σ hL hIn
  | _, _, _, @ViProof.bAllR _ _ Γ Δ x z b φ hΓlow hΔlow hfresh d, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      obtain ⟨hbAll, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hΓp : AllSigmaOrPiB 1 (.s0 (.lt (.var z) b) :: Γ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB], hΓ⟩
      have hΔp : AllSigmaOrPiB 1 (φ.substNum x (.var z) :: Δ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simpa [IsSigmaOrPiB] using hbAll, hΔ'⟩
      exact vi0_extract_sound_bAllR (hΓlow := hΓlow) (hΔlow := hΔlow) (hfresh := hfresh) d
        (fun hs => vi0_extract_length d hΓp hΔp hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d hΓp hΔp ρ' σ' hL' hIn') ρ σ hL hIn
  | _, _, _, @ViProof.bExL _ _ Γ Δ x z b φ hΓlow hΔlow hfresh d, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      obtain ⟨hbEx, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hΓp : AllSigmaOrPiB 1 (.s0 (.lt (.var z) b) :: φ.substNum x (.var z) :: Γ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB],
          allSigmaOrPiB_hd.mpr ⟨by simpa [IsSigmaOrPiB] using hbEx, hΓ'⟩⟩
      exact vi0_extract_sound_bExL (hΓlow := hΓlow) (hΔlow := hΔlow) (hfresh := hfresh) d
        (fun hs => vi0_extract_length d hΓp hΔ hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d hΓp hΔ ρ' σ' hL' hIn') ρ σ hL hIn
  | _, _, _, @ViProof.bExR _ _ Γ Δ x b s φ d, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      obtain ⟨_, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      obtain ⟨hbEx, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hΔp : AllSigmaOrPiB 1 (φ.substNum x s :: Δ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simpa [IsSigmaOrPiB] using hbEx, hΔ'⟩
      exact vi0_extract_sound_bExR d hbEx
        (fun hs => vi0_extract_length d hΓ' hΔp hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d hΓ' hΔp ρ' σ' hL' hIn') ρ σ hL hIn
  | _, _, _, @ViProof.exStrR _ _ Γ Δ Y t φ F hFlen d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨hex, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hsigφ : IsSigmaB 1 φ = true := by
        simpa [IsSigmaOrPiB, isSigmaB_succ_exStr, isPiB_succ_exStr,
          show IsSigmaB 0 (.exStr Y t φ) = false from rfl,
          show IsPiB 0 (.exStr Y t φ) = false from rfl] using hex
      have hsigF : IsSigmaB 1 (φ.substStr Y F) = true := by simpa using hsigφ
      have hΔp : AllSigmaOrPiB 1 (φ.substStr Y F :: Δ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB, hsigF], hΔ'⟩
      have hpi_ex : isStrictPiB1 (.exStr Y t φ) = false := isStrictPiB1_false_of_isSigmaB1 hsigφ
      have hpi_F : isStrictPiB1 (φ.substStr Y F) = false := isStrictPiB1_false_of_isSigmaB1 hsigF
      have hIn' : AllCheckH0 ρ σ (inSlots Γ (φ.substStr Y F :: Δ)) hsIn := by
        simpa [inSlots_cons_right, hpi_ex, hpi_F, inSlots] using hIn
      have hprem := vi0_extract_sound d hΓ hΔp ρ σ hL hIn'
      have hlen : (vi0_extract d hsIn).length = ((true, φ.substStr Y F) :: outSlots Γ Δ).length := by
        simpa [outSlots_cons_right, hpi_F] using vi0_extract_length d hΓ hΔp hsIn
      simp only [outSlots_cons_right, hpi_F, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append] at hprem
      simp only [vi0_extract, outSlots_cons_right, hpi_ex, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append]
      rcases existsCheckH0_head_or_drop hlen hprem with hhead | htail
      · exact existsCheckH0_cons_of_head
          (checkH0_wrapSubstStr true Y t φ F _ ρ σ hFlen hhead)
      · exact existsCheckH0_cons_of_tail htail
  | _, _, _, @ViProof.exStrRename _ _ Γ Δ Y Z t φ hLZ hZφ d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨hex, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hsigφ : IsSigmaB 1 φ = true := by
        simpa [IsSigmaOrPiB, isSigmaB_succ_exStr, isPiB_succ_exStr,
          show IsSigmaB 0 (.exStr Y t φ) = false from rfl,
          show IsPiB 0 (.exStr Y t φ) = false from rfl] using hex
      have hsigZ : IsSigmaB 1 (φ.renameStr Y Z) = true := by simpa using hsigφ
      have hΔp : AllSigmaOrPiB 1 (φ.renameStr Y Z :: Δ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB, hsigZ], hΔ'⟩
      have hpi_ex : isStrictPiB1 (.exStr Y t φ) = false := isStrictPiB1_false_of_isSigmaB1 hsigφ
      have hpi_Z : isStrictPiB1 (φ.renameStr Y Z) = false := isStrictPiB1_false_of_isSigmaB1 hsigZ
      have hIn' : AllCheckH0 ρ σ (inSlots Γ (φ.renameStr Y Z :: Δ)) hsIn := by
        simpa [inSlots_cons_right, hpi_ex, hpi_Z, inSlots] using hIn
      have hprem := vi0_extract_sound d hΓ hΔp ρ σ hL hIn'
      have hlen : (vi0_extract d hsIn).length = ((true, φ.renameStr Y Z) :: outSlots Γ Δ).length := by
        simpa [outSlots_cons_right, hpi_Z] using vi0_extract_length d hΓ hΔp hsIn
      simp only [outSlots_cons_right, hpi_Z, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append] at hprem
      simp only [vi0_extract, outSlots_cons_right, hpi_ex, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append]
      rcases existsCheckH0_head_or_drop hlen hprem with hhead | htail
      · exact existsCheckH0_cons_of_head
          (checkH0_wrapRenameStr true Y Z t φ _ ρ σ (hL (Z, t) hLZ) hZφ hhead)
      · exact existsCheckH0_cons_of_tail htail
  | _, _, _, @ViProof.exStrL _ L Γ Δ Y Z t φ hZL hZt hZΓ hZΔ hZφ d, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      obtain ⟨hex, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hsigφ : IsSigmaB 1 φ = true := by
        simpa [IsSigmaOrPiB, isSigmaB_succ_exStr, isPiB_succ_exStr,
          show IsSigmaB 0 (.exStr Y t φ) = false from rfl,
          show IsPiB 0 (.exStr Y t φ) = false from rfl] using hex
      have hsigZ : IsSigmaB 1 (φ.renameStr Y Z) = true := by simpa using hsigφ
      have hΓp : AllSigmaOrPiB 1 (φ.renameStr Y Z :: Γ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB, hsigZ], hΓ'⟩
      exact vi0_extract_sound_exStrL (hZL := hZL) (hZt := hZt) (hZΓ := hZΓ) (hZΔ := hZΔ) (hZφ := hZφ)
        d hΓ' hΔ (by simp [isStrictSigmaB1, hsigφ, hasNoStrQuant])
        (fun hs => vi0_extract_length d hΓp hΔ hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d hΓp hΔ ρ' σ' hL' hIn') ρ σ hL hIn
  | _, _, _, @ViProof.allStrL _ _ Γ Δ Y t φ F hFlen d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨hall, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hpiφ : IsPiB 1 φ = true := by
        simpa [IsSigmaOrPiB, isSigmaB_succ_allStr, isPiB_succ_allStr,
          show IsSigmaB 0 (.allStr Y t φ) = false from rfl,
          show IsPiB 0 (.allStr Y t φ) = false from rfl] using hall
      have hpiF : IsPiB 1 (φ.substStr Y F) = true := by simpa using hpiφ
      have hΓp : AllSigmaOrPiB 1 (φ.substStr Y F :: Γ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB, hpiF], hΓ'⟩
      have hs_all : isStrictSigmaB1 (.allStr Y t φ) = false := isStrictSigmaB1_false_of_isPiB1 hpiφ
      have hs_F : isStrictSigmaB1 (φ.substStr Y F) = false := isStrictSigmaB1_false_of_isPiB1 hpiF
      have hIn' : AllCheckH0 ρ σ (inSlots (φ.substStr Y F :: Γ) Δ) hsIn := by
        simpa [inSlots_cons_left, hs_all, hs_F] using hIn
      have hprem := vi0_extract_sound d hΓp hΔ ρ σ hL hIn'
      have hlen : (vi0_extract d hsIn).length =
          (Δ.filterMap outRightSlot ++ (false, φ.substStr Y F) :: Γ.filterMap outLeftSlot).length := by
        rw [vi0_extract_length d hΓp hΔ hsIn]
        simp [outSlots, hs_F, List.append_assoc]
      simp only [outSlots_cons_left, hs_F, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
        List.singleton_append] at hprem
      simp only [vi0_extract, outSlots_cons_left, hs_all, Bool.false_eq_true, ↓reduceIte,
        List.append_assoc, List.singleton_append]
      exact existsCheckH0_replaceAt hlen hprem (fun hchk =>
        checkH0_wrapSubstStr false Y t φ F _ ρ σ hFlen hchk)
  | _, _, _, @ViProof.allStrRename _ _ Γ Δ Y Z t φ hLZ hZφ d, hΓ, hΔ, hsIn, ρ, σ, hL, hIn => by
      obtain ⟨hall, hΓ'⟩ := allSigmaOrPiB_hd.mp hΓ
      have hpiφ : IsPiB 1 φ = true := by
        simpa [IsSigmaOrPiB, isSigmaB_succ_allStr, isPiB_succ_allStr,
          show IsSigmaB 0 (.allStr Y t φ) = false from rfl,
          show IsPiB 0 (.allStr Y t φ) = false from rfl] using hall
      have hpiZ : IsPiB 1 (φ.renameStr Y Z) = true := by simpa using hpiφ
      have hΓp : AllSigmaOrPiB 1 (φ.renameStr Y Z :: Γ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB, hpiZ], hΓ'⟩
      have hs_all : isStrictSigmaB1 (.allStr Y t φ) = false := isStrictSigmaB1_false_of_isPiB1 hpiφ
      have hs_Z : isStrictSigmaB1 (φ.renameStr Y Z) = false := isStrictSigmaB1_false_of_isPiB1 hpiZ
      have hIn' : AllCheckH0 ρ σ (inSlots (φ.renameStr Y Z :: Γ) Δ) hsIn := by
        simpa [inSlots_cons_left, hs_all, hs_Z] using hIn
      have hprem := vi0_extract_sound d hΓp hΔ ρ σ hL hIn'
      have hlen : (vi0_extract d hsIn).length =
          (Δ.filterMap outRightSlot ++ (false, φ.renameStr Y Z) :: Γ.filterMap outLeftSlot).length := by
        rw [vi0_extract_length d hΓp hΔ hsIn]
        simp [outSlots, hs_Z, List.append_assoc]
      simp only [outSlots_cons_left, hs_Z, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
        List.singleton_append] at hprem
      simp only [vi0_extract, outSlots_cons_left, hs_all, Bool.false_eq_true, ↓reduceIte,
        List.append_assoc, List.singleton_append]
      exact existsCheckH0_replaceAt hlen hprem (fun hchk =>
        checkH0_wrapRenameStr false Y Z t φ _ ρ σ (hL (Z, t) hLZ) hZφ hchk)
  | _, _, _, @ViProof.allStrR _ L Γ Δ Y Z t φ hZL hZt hZΓ hZΔ hZφ d, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      obtain ⟨hall, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hpiφ : IsPiB 1 φ = true := by
        simpa [IsSigmaOrPiB, isSigmaB_succ_allStr, isPiB_succ_allStr,
          show IsSigmaB 0 (.allStr Y t φ) = false from rfl,
          show IsPiB 0 (.allStr Y t φ) = false from rfl] using hall
      have hpiZ : IsPiB 1 (φ.renameStr Y Z) = true := by simpa using hpiφ
      have hΔp : AllSigmaOrPiB 1 (φ.renameStr Y Z :: Δ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB, hpiZ], hΔ'⟩
      exact vi0_extract_sound_allStrR (hZL := hZL) (hZt := hZt) (hZΓ := hZΓ) (hZΔ := hZΔ) (hZφ := hZφ)
        d hΓ hΔ' (by simp [isStrictPiB1, hpiφ, hasNoStrQuant])
        (fun hs => vi0_extract_length d hΓ hΔp hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d hΓ hΔp ρ' σ' hL' hIn') ρ σ hL hIn
  | _, _, _, @ViProof.comp _ _ _ _ Y t ψ x hx hYt hYψ, _, _, _, ρ, σ, _, _ =>
      vi0_extract_sound_comp Y t ψ x hx hYt hYψ ρ σ
  | _, _, _, @ViProof.cut _ _ Γ Δ φ hcut d1 d2, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      have hcut' : IsSigmaOrPiB 1 φ = true := hcut
      have hΔp := allSigmaOrPiB_hd.mpr ⟨hcut', hΔ⟩
      have hΓp := allSigmaOrPiB_hd.mpr ⟨hcut', hΓ⟩
      exact vi0_extract_sound_cut hcut d1 d2
        (fun hs => vi0_extract_length d1 hΓ hΔp hs)
        (fun hs => vi0_extract_length d2 hΓp hΔ hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d1 hΓ hΔp ρ' σ' hL' hIn')
        (fun ρ' σ' hL' hIn' => vi0_extract_sound d2 hΓp hΔ ρ' σ' hL' hIn') ρ σ hL hIn
  | _, _, _, @ViProof.ind _ _ Γ Δ x t φ hφrank hΓlow hΔlow hfresh dBase dStep, hΓ, hΔ, _, ρ, σ, hL, hIn => by
      obtain ⟨_, hΔ'⟩ := allSigmaOrPiB_hd.mp hΔ
      have hφ1 : IsSigmaB 1 φ = true := isSigmaB_mono (by omega) φ hφrank
      have hφ0 : IsSigmaOrPiB 1 (φ.substNum x .zero) = true := by simp [IsSigmaOrPiB, hφ1]
      have hφstep : IsSigmaOrPiB 1 (φ.substNum x (.add (.var x) .one)) = true := by
        simp [IsSigmaOrPiB, hφ1]
      have hΔb : AllSigmaOrPiB 1 (φ.substNum x .zero :: Δ) = true :=
        allSigmaOrPiB_hd.mpr ⟨hφ0, hΔ'⟩
      have hΓs : AllSigmaOrPiB 1 (.s0 (.lt (.var x) t) :: φ :: Γ) = true :=
        allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB],
          allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB, hφ1], hΓ⟩⟩
      have hΔs : AllSigmaOrPiB 1 (φ.substNum x (.add (.var x) .one) :: Δ) = true :=
        allSigmaOrPiB_hd.mpr ⟨hφstep, hΔ'⟩
      exact vi0_extract_sound_ind (hφrank := hφrank) (hΓlow := hΓlow) (hΔlow := hΔlow) (hfresh := hfresh)
        dBase dStep
        (fun hs => vi0_extract_length dBase hΓ hΔb hs)
        (fun hs => vi0_extract_length dStep hΓs hΔs hs)
        (fun ρ' σ' hL' hIn' => vi0_extract_sound dBase hΓ hΔb ρ' σ' hL' hIn')
        (fun ρ' σ' hL' hIn' => vi0_extract_sound dStep hΓs hΔs ρ' σ' hL' hIn') ρ σ hL hIn

/-- Concrete Herbrand witness term extracted from a closed `Σ^B_1` derivation `ViProof 0 [] [] [φ]`. -/
def vi0_witness_term {φ : SOFormula} (π : ViProof 0 [] [] [φ]) : HVal0 :=
  (vi0_extract π []).headD .unit

/-- Exact specification of `vi0_witness_term`: for any `Σ^B_1` formula `φ` provable in `V⁰`
    (`ViProof 0 [] [] [φ]`), `checkH0 true φ (vi0_witness_term π)` evaluates to `true` universally. -/
theorem vi0_general_witnessing_spec {φ : SOFormula} (hφ : IsSigmaB 1 φ = true)
    (π : ViProof 0 [] [] [φ]) (ρ : Nat → Nat) (σ : Nat → Word) :
    evalSymBool0 ρ σ (checkH0 true φ (vi0_witness_term π)) = true := by
  have hpi : isStrictPiB1 φ = false := isStrictPiB1_false_of_isSigmaB1 hφ
  have hΓ : AllSigmaOrPiB 1 ([] : List SOFormula) = true := rfl
  have hΔ : AllSigmaOrPiB 1 [φ] = true := allSigmaOrPiB_hd.mpr ⟨by simp [IsSigmaOrPiB, hφ], rfl⟩
  have hIn : AllCheckH0 ρ σ (inSlots [] [φ]) [] :=
    ⟨by simp [inSlots, inRightSlot, hpi], fun _ hp => by simp [inSlots, inRightSlot, hpi] at hp⟩
  have hs := vi0_extract_sound π hΓ hΔ ρ σ (fun _ hp => by cases hp) hIn
  have hlen : (vi0_extract π []).length = [(true, φ)].length := by
    simpa [outSlots_cons_right, hpi, outSlots] using vi0_extract_length π hΓ hΔ []
  simp only [outSlots_cons_right, hpi, Bool.false_eq_true, ↓reduceIte, outSlots,
    List.filterMap_nil, List.nil_append, List.append_nil] at hs
  cases hws : vi0_extract π [] with
  | nil => rw [hws] at hlen; simp at hlen
  | cons w ws =>
      rw [hws] at hlen hs
      rcases hs with ⟨p, hpm, hpe⟩
      simp [hpi] at hpm
      cases hpm
      simpa [vi0_witness_term, hws] using hpe

/-- General constructive witnessing for `V⁰` on `Σ^B_1` theorems (`ViProof 0 [] [] [φ]`):
    yields a Herbrand witness term `w : HVal0` satisfying `checkH0 true φ w` under all
    interpretations `ρ, σ`. -/
theorem vi0_general_witnessing {φ : SOFormula} (hφ : IsSigmaB 1 φ = true)
    (π : ViProof 0 [] [] [φ]) :
    ∃ w : HVal0, ∀ ρ σ, evalSymBool0 ρ σ (checkH0 true φ w) = true :=
  ⟨vi0_witness_term π, vi0_general_witnessing_spec hφ π⟩

/-! ## Section 3: Exact `AC⁰` Witnessing & Unconditional Separation `V⁰ ⊊ V¹` -/

/-- Updating an unused numeric variable preserves `NumTerm.eval`. -/
private theorem numTerm_eval_updateNum_unused_loc (x k : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (t : NumTerm), numTermHasVar x t = false → t.eval (updateEnv ρ x k) σ = t.eval ρ σ
  | .zero, _ | .one, _ => rfl
  | .var y, h => by
      simp only [numTermHasVar, decide_eq_false_iff_not] at h
      simp [NumTerm.eval, NumTerm.evalLen, updateEnv, h]
  | .len X, _ => rfl
  | .add a b, h | .mul a b, h => by
      simp only [numTermHasVar, Bool.or_eq_false_iff] at h
      simp only [NumTerm.eval, NumTerm.evalLen]
      rw [show (NumTerm.evalLen (updateEnv ρ x k) (fun X => (σ X).length) a) =
            NumTerm.evalLen ρ (fun X => (σ X).length) a from
            numTerm_eval_updateNum_unused_loc x k ρ σ a h.1,
          show (NumTerm.evalLen (updateEnv ρ x k) (fun X => (σ X).length) b) =
            NumTerm.evalLen ρ (fun X => (σ X).length) b from
            numTerm_eval_updateNum_unused_loc x k ρ σ b h.2]

/-- Uniform polynomial upper bound on `NumTerm.evalLen` in terms of `t.polyExp`. -/
private theorem numTerm_evalLen_le_pow_loc :
    ∀ (t : NumTerm) (B : Nat), 2 ≤ B → ∀ (ρ : Nat → Nat) (L : Nat → Nat),
      (∀ x, ρ x ≤ B) → (∀ X, L X ≤ B) →
      t.evalLen ρ L ≤ B ^ t.polyExp
  | .zero, B, _, _, _, _, _ => by simp [NumTerm.evalLen]
  | .one, B, hB, _, _, _, _ => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      simpa using Nat.le_trans (by omega) hB
  | .var x, B, _, ρ, _, hρ, _ => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      simpa using hρ x
  | .len X, B, _, _, L, _, hL => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      simpa using hL X
  | .add a b, B, hB, ρ, L, hρ, hL => by
      have ha := numTerm_evalLen_le_pow_loc a B hB ρ L hρ hL
      have hb := numTerm_evalLen_le_pow_loc b B hB ρ L hρ hL
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      have h1 : B ^ a.polyExp ≤ B ^ max a.polyExp b.polyExp :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h2 : B ^ b.polyExp ≤ B ^ max a.polyExp b.polyExp :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      calc a.evalLen ρ L + b.evalLen ρ L
          ≤ B ^ max a.polyExp b.polyExp + B ^ max a.polyExp b.polyExp :=
            Nat.add_le_add (Nat.le_trans ha h1) (Nat.le_trans hb h2)
        _ = 2 * B ^ max a.polyExp b.polyExp := by omega
        _ ≤ B * B ^ max a.polyExp b.polyExp := Nat.mul_le_mul_right _ hB
        _ = B ^ (max a.polyExp b.polyExp + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  | .mul a b, B, hB, ρ, L, hρ, hL => by
      have ha := numTerm_evalLen_le_pow_loc a B hB ρ L hρ hL
      have hb := numTerm_evalLen_le_pow_loc b B hB ρ L hρ hL
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      calc a.evalLen ρ L * b.evalLen ρ L
          ≤ B ^ a.polyExp * B ^ b.polyExp := Nat.mul_le_mul ha hb
        _ = B ^ (a.polyExp + b.polyExp) := by rw [← Nat.pow_add]

/-- Extracts a symbolic `SymStr0` witness expression from any Herbrand witness `h : HVal0`
    validating an existential string quantifier (`ite`, `letNum`, `letMin`, `letStr`, `str`). -/
def extractStr0Wit : HVal0 → SymStr0
  | .str g _ => g
  | .ite c a b => .ite c (extractStr0Wit a) (extractStr0Wit b)
  | .letNum x n body => .letNum x n (extractStr0Wit body)
  | .letMin x t cond body => .letMin x t cond (extractStr0Wit body)
  | .letStr Z g body => .letStr Z g (extractStr0Wit body)
  | _ => .ofDef ⟨.zero, 0, .const false⟩

/-- Soundness of `extractStr0Wit`: if `checkH0 true (.exStr Y t (.s0 ψ)) h` passes in `(ρ, σ)`,
    then `evalSymStr0 ρ σ (extractStr0Wit h)` has length `t.eval ρ σ` and satisfies `ψ` when
    bound to `Y`. -/
theorem extractStr0Wit_sound (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form) :
    ∀ (h : HVal0) (ρ : Nat → Nat) (σ : Nat → Word),
      evalSymBool0 ρ σ (checkH0 true (.exStr Y t (.s0 ψ)) h) = true →
      (evalSymStr0 ρ σ (extractStr0Wit h)).length = t.eval ρ σ ∧
      satSigmaB0 ρ (updateEnv σ Y (evalSymStr0 ρ σ (extractStr0Wit h))) ψ = true
  | .str g r, ρ, σ, hc => by
      rw [checkH0.eq_def] at hc
      simp only [hasNoStrQuant, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.and_eq_true,
        decide_eq_true_eq] at hc
      rw [checkH0_hasNoStrQuant_iff (φ := .s0 ψ) rfl r ρ (updateEnv σ Y (evalSymStr0 ρ σ g))] at hc
      exact ⟨hc.1, hc.2⟩
  | .ite c a b, ρ, σ, hc => by
      rw [checkH0.eq_def] at hc
      simp only [hasNoStrQuant, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.or_eq_true,
        Bool.and_eq_true, Bool.not_eq_true'] at hc
      dsimp only [extractStr0Wit, evalSymStr0]
      by_cases hcond : evalSymBool0 ρ σ c = true
      · simp only [hcond, ↓reduceIte]
        rcases hc with ⟨_, ha⟩ | ⟨hnot, _⟩
        · exact extractStr0Wit_sound Y t ψ a ρ σ ha
        · simp [hcond] at hnot
      · have hcf : evalSymBool0 ρ σ c = false := Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        rcases hc with ⟨hc_t, _⟩ | ⟨_, hb⟩
        · simp [hcf] at hc_t
        · exact extractStr0Wit_sound Y t ψ b ρ σ hb
  | .letNum x n body, ρ, σ, hc => by
      rw [checkH0.eq_def] at hc
      simp only [hasNoStrQuant, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases hx : soHasFreeNumVar x (.exStr Y t (.s0 ψ)) = true
      · simp [hx, evalSymBool0, satSigmaB0] at hc
      · have hxf : soHasFreeNumVar x (.exStr Y t (.s0 ψ)) = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, evalSymBool0] at hc
        simp only [soHasFreeNumVar, Bool.or_eq_false_iff] at hxf
        obtain ⟨hlen, hsat⟩ := extractStr0Wit_sound Y t ψ body (updateEnv ρ x (evalSymNum0 ρ σ n)) σ hc
        dsimp only [extractStr0Wit, evalSymStr0]
        rw [numTerm_eval_updateNum_unused_loc x (evalSymNum0 ρ σ n) ρ σ t hxf.1] at hlen
        have hψ : sigmaB0HasFreeNumVar x ψ = false := hxf.2
        have hsat' : satSigmaB0 ρ (updateEnv σ Y (evalSymStr0 (updateEnv ρ x (evalSymNum0 ρ σ n)) σ
            (extractStr0Wit body))) ψ = true := by
          rw [← satSigmaB0_updateNum_unused' x (evalSymNum0 ρ σ n) ψ ρ _ hψ]
          exact hsat
        exact ⟨hlen, hsat'⟩
  | .letMin x b cond body, ρ, σ, hc => by
      rw [checkH0.eq_def] at hc
      simp only [hasNoStrQuant, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases hx : soHasFreeNumVar x (.exStr Y t (.s0 ψ)) = true
      · simp [hx, evalSymBool0, satSigmaB0] at hc
      · have hxf : soHasFreeNumVar x (.exStr Y t (.s0 ψ)) = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, evalSymBool0] at hc
        simp only [soHasFreeNumVar, Bool.or_eq_false_iff] at hxf
        set k := firstIdx0 (b.eval ρ σ) (fun m => evalSymBool0 (updateEnv ρ x m) σ cond)
        obtain ⟨hlen, hsat⟩ := extractStr0Wit_sound Y t ψ body (updateEnv ρ x k) σ hc
        dsimp only [extractStr0Wit, evalSymStr0]
        rw [numTerm_eval_updateNum_unused_loc x k ρ σ t hxf.1] at hlen
        have hsat' : satSigmaB0 ρ (updateEnv σ Y (evalSymStr0 (updateEnv ρ x k) σ
            (extractStr0Wit body))) ψ = true := by
          rw [← satSigmaB0_updateNum_unused' x k ψ ρ _ hxf.2]
          exact hsat
        exact ⟨hlen, hsat'⟩
  | .letStr Z g body, ρ, σ, hc => by
      rw [checkH0.eq_def] at hc
      simp only [hasNoStrQuant, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases hZ : (SOFormula.exStr Y t (.s0 ψ)).hasFreeStrVar Z = true
      · simp [hZ, evalSymBool0, satSigmaB0] at hc
      · have hZf : (SOFormula.exStr Y t (.s0 ψ)).hasFreeStrVar Z = false := Bool.eq_false_iff.mpr hZ
        simp only [hZf, Bool.false_eq_true, ↓reduceIte, evalSymBool0] at hc
        simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at hZf
        obtain ⟨hlen, hsat⟩ := extractStr0Wit_sound Y t ψ body ρ (updateEnv σ Z (evalSymStr0 ρ σ g)) hc
        dsimp only [extractStr0Wit, evalSymStr0]
        rw [SecondOrderPSpaceExpArith.eval_updateStr_unused Z (evalSymStr0 ρ σ g) ρ σ t hZf.1] at hlen
        refine ⟨hlen, ?_⟩
        by_cases hZY : Y = Z
        · subst hZY
          rwa [SecondOrderPSpaceExpArith.updateEnv_idem] at hsat
        · simp only [hZY, ↓reduceIte] at hZf
          have hψZ : ψ.hasStrVar Z = false := hZf.2
          rw [SecondOrderPSpaceExpArith.updateEnv_comm σ (evalSymStr0 ρ σ g) _ (Ne.symm hZY),
            satSigmaB0_updateStr_unused Z (evalSymStr0 ρ σ g) _ ψ ρ hψZ] at hsat
          exact hsat
  | .unit, _, _, hc | .pair _ _, _, _, hc | .num _ _, _, _, hc | .lamBAll _ _, _, _, hc => by
      rw [checkH0.eq_def] at hc
      simp [hasNoStrQuant, evalSymBool0, satSigmaB0] at hc

/-- **General `V⁰` `Σ^B_1` Witnessing in `AC⁰` (`ViProof 0`):**
    Every `V⁰` theorem of the form `∃Y ≤ t, ψ` (`ViProof 0 [] [] [.exStr Y t (.s0 ψ)]`) is
    constructively witnessed by an `AC0Witnessable` multi-bit string function `G : Word → Word` of
    length `t.evalLen (fun _ => 0) (singleLen |x|)`. -/
theorem vi0_sigmaB1_witnessing_in_ac0 (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form)
    (π : ViProof 0 [] [] [.exStr Y t (.s0 ψ)]) :
    ∃ G : Word → Word,
      AC0Witnessable G (fun n => t.evalLen (fun _ => 0) (singleLen n)) ∧
      ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) Y (G x)) ψ = true := by
  let w : HVal0 := vi0_witness_term π
  let g : SymStr0 := extractStr0Wit w
  let G : Word → Word := fun x => evalSymStr0 (fun _ => 0) (singleStr x) g
  have hw : ∀ x : Word, (G x).length = t.evalLen (fun _ => 0) (singleLen x.length) ∧
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) Y (G x)) ψ = true := fun x => by
    have hs := extractStr0Wit_sound Y t ψ w (fun _ => 0) (singleStr x)
      (vi0_general_witnessing_spec (by rfl) π (fun _ => 0) (singleStr x))
    simpa [G, w, g, NumTerm.eval, singleStr_len] using hs
  refine ⟨G, ⟨fun x => (hw x).1, ?_⟩, fun x => (hw x).2⟩
  let lVar := g.maxVar + 1
  let bVar := g.maxVar + 2
  let bitF := (compileStr0 lVar bVar g).2
  refine ⟨bitF.qdepth, t.polyExp * bitF.sizeExp,
    fun n i => pwTranslate n (updateEnv (fun _ => 0) bVar i) bitF,
    fun n i hi => ?_⟩
  refine ⟨pwTranslate_hasNoXor n bitF _, pwTranslate_depth_le n bitF _, ?_, fun x hx => ?_⟩
  · let B₀ := n + 2
    have hlen : t.evalLen (fun _ => 0) (singleLen n) ≤ B₀ ^ t.polyExp :=
      numTerm_evalLen_le_pow_loc t B₀ (by omega) _ _
        (fun _ => Nat.zero_le _) (fun U => by simp only [singleLen]; split_ifs <;> omega)
    let B := B₀ ^ t.polyExp
    have hB : n + 2 ≤ B := Nat.le_self_pow (Nat.ne_of_gt t.polyExp_pos) (n + 2)
    have hiB : i ≤ B := Nat.le_trans (Nat.le_of_lt hi) hlen
    have hsz := pwTranslate_size_le_pow n bitF B hB (updateEnv (fun _ => 0) bVar i) fun y => by
      by_cases hy : y = bVar
      · subst hy; rw [updateEnv_same]; exact hiB
      · rw [updateEnv_ne _ _ hy]; exact Nat.zero_le _
    rwa [← Nat.pow_mul] at hsz
  · rw [eval_pwTranslate_word hx]
    have hc := (satSigmaB0_compileStr0 g lVar bVar (by omega) (by omega) (by omega)
      (fun _ => 0) (singleStr x) 0 i).2
    change satSigmaB0 (updateEnv (fun _ => 0) bVar i) (singleStr x) bitF =
      OracleCircuit.lookup (G x) i
    rw [hc]
    have hltG : i < (G x).length := by rw [(hw x).1, hx]; exact hi
    dsimp only [G] at hltG ⊢
    simp [hltG]

/-- **`V⁰` Cannot Prove Parity (`ViProof 0`):**
    The generalized calculus `V⁰` (`ViProof 0`) cannot prove bounded parity-prefix comprehension
    `∃Y ≤ |X₀|, isParityPrefixForm(X₀, Y)`, unconditionally by the `AC⁰` parity lower bound. -/
theorem vi0_cannot_prove_parity :
    IsEmpty (ViProof 0 [] [] [.exStr 1 (.len 0) (.s0 isParityPrefixForm)]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨G, hAC0, hsat⟩ := vi0_sigmaB1_witnessing_in_ac0 1 (.len 0) isParityPrefixForm π
  obtain ⟨_, d, k, F, hF⟩ := hAC0
  let D (n : Nat) : AC02FregeWRPBarrier.AC02Formula n :=
    if h : n = 0 then .const false else F n (n - 1)
  have hPar : InAC0NoXor AC0ParityLowerBound.parityWord := by
    refine ⟨d, k, D, fun n => ?_, fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
    · dsimp only [D]; split_ifs with h0
      · rfl
      · exact (hF n (n - 1) (by dsimp only [NumTerm.evalLen, singleLen]; simp; omega)).1
    · dsimp only [D]; split_ifs with h0
      · exact Nat.zero_le _
      · exact (hF n (n - 1) (by dsimp only [NumTerm.evalLen, singleLen]; simp; omega)).2.1
    · dsimp only [D]; split_ifs with h0
      · exact Nat.pow_pos (by omega)
      · exact (hF n (n - 1) (by dsimp only [NumTerm.evalLen, singleLen]; simp; omega)).2.2.1
    · dsimp only [D]; split_ifs with h0
      · subst h0
        have hxnil : x = [] := List.eq_nil_of_length_eq_zero hx
        subst hxnil; rfl
      · have hlt : n - 1 < (NumTerm.len 0).evalLen (fun _ => 0) (singleLen n) := by
          dsimp only [NumTerm.evalLen, singleLen]; simp; omega
        rw [(hF n (n - 1) hlt).2.2.2 x hx,
          isParityPrefixForm_bit_eq x (G x) (hsat x) (n - 1) (by omega),
          show n - 1 + 1 = x.length by omega, List.take_length]
  exact parity_not_inAC0NoXor hPar

/-- **`V¹` Proves Parity Comprehension (`ViProof 1`):**
    Transporting `vtc0_proves_parity_comprehension` along `VTC⁰ ⊆ VNC¹ ⊆ V¹` yields a concrete
    `ViProof 1` derivation of parity comprehension. -/
theorem v1_proves_parity :
    Nonempty (ViProof 1 [] [] [.exStr 1 (.len 0) (.s0 isParityPrefixForm)]) :=
  ⟨v1_embeds_in_v1_calc (vnc1_to_v1 (vtc0_to_vnc1 vtc0_proves_parity_comprehension))⟩

/-- **Unconditional Level-0 Separation `V⁰ ⊊ V¹` (Cook–Nguyen 2010):**
    Every `V⁰` theorem embeds into `V¹` (`vi_embeds_in_v_mono`), `V¹` proves bounded parity-prefix
    comprehension (`v1_proves_parity`), and `V⁰` cannot prove it (`vi0_cannot_prove_parity`). -/
theorem vi0_strictly_below_vi1 :
    (∀ L Γ Δ, Nonempty (ViProof 0 L Γ Δ) → Nonempty (ViProof 1 L Γ Δ)) ∧
    Nonempty (ViProof 1 [] [] [.exStr 1 (.len 0) (.s0 isParityPrefixForm)]) ∧
    IsEmpty (ViProof 0 [] [] [.exStr 1 (.len 0) (.s0 isParityPrefixForm)]) :=
  ⟨fun _ _ _ h => ⟨vi_embeds_in_v_mono (by omega) (Classical.choice h)⟩,
   v1_proves_parity, vi0_cannot_prove_parity⟩

end PNP.SecondOrderPHHierarchy

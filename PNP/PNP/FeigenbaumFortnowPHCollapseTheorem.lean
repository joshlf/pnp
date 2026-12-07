/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FeigenbaumFortnowAMProtocolCore
import PNP.YapThirdLevelCollapseCore
import PNP.SecondOrderPHDefinability
import PNP.ViCollapseAndPHSeparation

/-!
# Feigenbaum–Fortnow Collapse Theorem: `NP`-Complete Random-Self-Reducible Sets Collapse `PH`

This module completes the main complexity-theoretic implication and contrapositive barrier of
Feigenbaum & Fortnow (*SIAM J. Comput.* 22(5):994–1005, 1993; *Structures* 1991, pp. 124–132):

1. **Many-One `NP`-Completeness (`Section 1`):**
   * `CorePolyTimeReduces` and `IsNPManyOneComplete`, together with `satWord_isNPManyOneComplete`
     from `PolyTimeTransducerBridge.inBM_NP_cookLevin_reduction` and `inBM_NP_satWord`.
2. **Packed-Advice Precomposition (`Section 2`):**
   * `inNPPoly_precomp`, `inCoNPPoly_precomp`, and `inCoreAMPoly_precomp`: closure of non-uniform
     `NP/poly`, `coNP/poly`, and `AM/poly` under arbitrary (not necessarily length-preserving)
     `CorePolyTimeFn` reductions `f` by packing `adv 0, ..., adv B_f(|x|)` at fixed stride inside
     the advice string and decoding `adv |(f x)|` uniformly via `slotDecode`.
3. **Third-Level Alternation Bridge (`Section 3`):**
   * Exact equivalence `inBM_Sigma3_iff_inBM_SigmaP3` and `inBM_Pi3_iff_inBM_PiP3` bridging
     `ClockedAlternationCore.InBM_Sigma3` / `YapThirdLevelCollapseCore.InBM_Pi3` (`bmTuple4`
     quantifiers) with the general second-order Polynomial Hierarchy levels `InBM_SigmaP 3` /
     `InBM_PiP 3` (`SecondOrderPHDefinability`).
4. **Main Collapse Theorems & Contrapositive Barriers (`Section 4`):**
   * `feigenbaum_fortnow_np_complete_rsr_collapses_ph`: if any `NP`-complete set has a
     polynomial-query non-adaptive random-self-reduction (`IsPolyNonAdaptiveRSR`), then
     `coNP ⊆ AM/poly ⊆ NP/poly`, `SATCertificate.satWord ∈ coNP/poly`, and `PH` collapses to the
     third level (`PH ⊆ Σ₃ᵖ`, `Σ₃ᵖ = Π₃ᵖ`).
   * `feigenbaum_fortnow_uniform_mass_collapses_ph_sigma2`: when an `NP`-complete set has a
     uniform-mass random-self-reduction (`IsUniformMassNonAdaptiveRSR`), `coNP ⊆ AM` and
     Boppana–Håstad–Zachos collapses `PH` all the way to `Σ₂ᵖ = Π₂ᵖ`.
   * Contrapositive barriers (`ph_noncollapse_implies_no_np_complete_rsr`,
     `sigma3_ne_pi3_implies_satWord_not_rsr`,
     `ph_sigma2_uncollapsed_implies_no_np_complete_uniform_mass_rsr`).

Literature context:
* Feigenbaum & Fortnow (1993), *Random-self-reducibility of complete sets*, *SIAM J. Comput.*
  22(5):994–1005 (*Structures* 1991, pp. 124–132).
* Yap (1983), *Some consequences of non-uniform conditions on speculative classes*, *TCS* 26.
* Boppana, Håstad, & Zachos (1987), *Does co-NP have short interactive proofs?*, *IPL* 25(2).
-/

set_option autoImplicit false

namespace PNP.FeigenbaumFortnowPHCollapseTheorem

open PNP.ImpagliazzoFiveWorldsCore (InP InNP)
open PNP.UniversalMachineNKt (inBM_NP_satWord)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_clockedInBM_P inBM_P_iff_corePolyTimeFn_singleton
  inBM_NP_of_corePolyTimeReduces inBM_NP_cookLevin_reduction)
open PNP.RandomSelfReducibilityCore (IsNonAdaptiveRSR IsPolyNonAdaptiveRSR
  IsUniformMassNonAdaptiveRSR wordsOfLen_take_filter_rsr)
open PNP.FeigenbaumFortnowAMProtocolCore (feigenbaum_fortnow_rsr_in_AMPoly
  feigenbaum_fortnow_rsr_in_coNPPoly feigenbaum_fortnow_poly_rsr_in_AMPoly
  feigenbaum_fortnow_uniform_mass_in_AM)
open PNP.BogdanovTrevisanAMDerandCore (InCoNP InNPPoly InCoNPPoly InCoreAMPoly
  inCoreAMPoly_implies_inNPPoly inNP_implies_inNPPoly core_polyUnary core_andBit core_orBit
  core_notBit core_eqBit)
open PNP.MerlinArthurProofSystems (InBM_AM amProofSystem_precomp_corePolyTimeFn
  coNP_in_AM_implies_ph_collapse_sigma2)
open PNP.SecondOrderBoundedArith (encodeVarWord decodeVarWord encodeVarWord_length
  decodeVarWord_encodeVarWord core_decodeVarWord)
open PNP.SecondOrderPHHierarchy (altQuantSat InBM_SigmaP InBM_PiP InBM_PH slotDecode
  core_take core_drop core_lenLe core_polyPlusTwoUnary coeff_poly_le_pow_plus_two inBM_P_not
  inBM_P_and inBM_P_or inBM_SigmaP_compl_iff_inBM_PiP inBM_PiP_compl_iff_inBM_SigmaP)
open PNP.SecondOrderPHHierarchy.PHCollapse (ph_collapse_of_piP_subset)
open PNP.YapThirdLevelCollapseCore (InBM_Pi3 InBM_Pi3_quant InBM_Sigma3_quant
  inBM_Pi3_iff_quant inBM_Sigma3_iff_quant inBM_Pi3_comp_iff_inBM_Sigma3
  inBM_Sigma3_comp_iff_inBM_Pi3 core_bmTuple4 satWord_in_coNPPoly_implies_inBM_Pi3_subset_inBM_Sigma3
  satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3)
open PNP.ClockedAlternationCore (InBM_Sigma3 bmTuple4)
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  core_id core_const core_consBit_of core_fst core_snd core_fst_of core_snd_of
  core_comp core_pair core_unaryLenMul)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff)
open PNP.SATCertificate (satWord)

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Polynomial-Time Many-One Reducibility and `NP`-Completeness -/

/-- Polynomial-time many-one reduction `L₁ ≤_m^p L₂` realized by a `CorePolyTimeFn` transducer. -/
def CorePolyTimeReduces (L₁ L₂ : Word → Bool) : Prop :=
  ∃ f : Word → Word, CorePolyTimeFn f ∧ ∀ x : Word, L₁ x = L₂ (f x)

/-- `L` is `NP`-complete under `CorePolyTimeFn` many-one reductions (`L ∈ NP` and every `K ∈ NP`
reduces to `L`). -/
def IsNPManyOneComplete (L : Word → Bool) : Prop :=
  InNP L ∧ ∀ K : Word → Bool, InNP K → CorePolyTimeReduces K L

/-- Reflexivity of `CorePolyTimeReduces`. -/
theorem corePolyTimeReduces_refl (L : Word → Bool) : CorePolyTimeReduces L L :=
  ⟨id, core_id, fun _ => rfl⟩

/-- Transitivity of `CorePolyTimeReduces`. -/
theorem corePolyTimeReduces_trans {L₁ L₂ L₃ : Word → Bool}
    (h₁₂ : CorePolyTimeReduces L₁ L₂) (h₂₃ : CorePolyTimeReduces L₂ L₃) :
    CorePolyTimeReduces L₁ L₃ := by
  rcases h₁₂ with ⟨f, hf, hrf⟩
  rcases h₂₃ with ⟨g, hg, hrg⟩
  exact ⟨fun x => g (f x), core_comp hg hf, fun x => (hrf x).trans (hrg (f x))⟩

/-- Downward closure of `InNP` under `CorePolyTimeReduces`. -/
theorem inNP_of_corePolyTimeReduces {L₁ L₂ : Word → Bool}
    (hRed : CorePolyTimeReduces L₁ L₂) (hL₂ : InNP L₂) : InNP L₁ := by
  rcases hRed with ⟨f, hf, hcorr⟩
  exact inBM_NP_of_corePolyTimeReduces f hf hcorr hL₂

/-- Preservation of `IsNPManyOneComplete` forward along `CorePolyTimeReduces`. -/
theorem isNPManyOneComplete_of_reduces {L₁ L₂ : Word → Bool}
    (h₁ : InNP L₁) (hC₂ : IsNPManyOneComplete L₂) (hRed : CorePolyTimeReduces L₂ L₁) :
    IsNPManyOneComplete L₁ :=
  ⟨h₁, fun _ hK => corePolyTimeReduces_trans (hC₂.2 _ hK) hRed⟩

/-- `SATCertificate.satWord` is `NP`-complete (`IsNPManyOneComplete`) via the constructive
Cook–Levin reduction `inBM_NP_cookLevin_reduction`. -/
theorem satWord_isNPManyOneComplete : IsNPManyOneComplete satWord :=
  ⟨inBM_NP_satWord, fun _ hK => inBM_NP_cookLevin_reduction hK⟩

/-! ## Section 2: Packed-Advice Precomposition for `NP/poly`, `coNP/poly`, and `AM/poly` -/

private theorem ph_flatMap_drop_take (stride : Nat) :
    ∀ (ws : List Word), (∀ w ∈ ws, w.length = stride) →
      ∀ (j : Nat) (hj : j < ws.length),
        ((ws.flatMap id).drop (j * stride)).take stride = ws[j]
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | w :: rest, hlen, 0, _ => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, id, List.getElem_cons_zero]
      rw [← hw, List.take_left]
  | w :: rest, hlen, j + 1, hj => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [List.flatMap_cons, id, List.getElem_cons_succ]
      rw [show (j + 1) * stride = stride + j * stride by rw [Nat.succ_mul, Nat.add_comm],
        ← List.drop_drop, ← hw, List.drop_left, hw]
      exact ph_flatMap_drop_take stride rest
        (fun u hu => hlen u (List.mem_cons_of_mem _ hu)) j (Nat.lt_of_succ_lt_succ hj)

private theorem ph_flatMap_length (stride : Nat) :
    ∀ (ws : List Word), (∀ w ∈ ws, w.length = stride) →
      (ws.flatMap id).length = ws.length * stride
  | [], _ => by simp
  | w :: rest, hlen => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [List.flatMap_cons, id, List.length_append, List.length_cons, hw, Nat.succ_mul,
        Nat.add_comm]
      rw [ph_flatMap_length stride rest (fun u hu => hlen u (List.mem_cons_of_mem _ hu))]

private theorem ph_filter_len_le_of_imp {α : Type} (xs : List α) {p q : α → Bool}
    (h : ∀ a ∈ xs, p a = true → q a = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      have iha := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      cases hp : p a
      · cases hq : q a <;> simp [hp, hq] <;> omega
      · have hq := h a List.mem_cons_self hp
        simp [hp, hq, iha]

private theorem core_slotDecode_ph {WFn sFn iFn : Word → Word}
    (hW : CorePolyTimeFn WFn) (hs : CorePolyTimeFn sFn) (hi : CorePolyTimeFn iFn) :
    CorePolyTimeFn (fun u => slotDecode (WFn u) (sFn u).length (iFn u).length) :=
  (core_comp core_decodeVarWord
    (core_take (core_drop hW (core_unaryLenMul hi hs)) hs)).of_eq fun u => by
    simp only [slotDecode, List.length_replicate]

private theorem ph_packAdv_spec (adv : Nat → Word) (ca ka cF kF : Nat)
    (hadv : ∀ n : Nat, (adv n).length ≤ ca * (n + 1) ^ ka) :
    let B (n : Nat) : Nat := cF * (n + 1) ^ kF
    let stride (n : Nat) : Nat := ca * (B n + 1) ^ ka + 1
    let packAdv (n : Nat) : Word :=
      ((List.range (B n + 1)).map fun m => encodeVarWord (adv m) (stride n)).flatMap id
    (∃ ca' ka' : Nat, ∀ n : Nat, (packAdv n).length ≤ ca' * (n + 1) ^ ka') ∧
    (∀ (n m : Nat), m ≤ B n → slotDecode (packAdv n) (stride n) m = adv m) := by
  intro B stride packAdv
  have hslots_len : ∀ n : Nat,
      ∀ s ∈ (List.range (B n + 1)).map (fun m => encodeVarWord (adv m) (stride n)),
        s.length = stride n := by
    intro n s hs
    rcases List.mem_map.mp hs with ⟨m, hm, rfl⟩
    have hm_le : m ≤ B n := Nat.lt_succ_iff.mp (List.mem_range.mp hm)
    have hlt : (adv m).length < stride n := by
      have h1 := hadv m
      have h2 : (m + 1) ^ ka ≤ (B n + 1) ^ ka := Nat.pow_le_pow_left (by omega) ka
      have h3 : ca * (m + 1) ^ ka ≤ ca * (B n + 1) ^ ka := Nat.mul_le_mul_left ca h2
      dsimp only [stride]
      omega
    exact encodeVarWord_length (adv m) hlt
  have hlen_pack : ∀ n : Nat, (packAdv n).length = (B n + 1) * stride n := by
    intro n
    dsimp only [packAdv]
    rw [ph_flatMap_length (stride n) _ (hslots_len n), List.length_map, List.length_range]
  refine ⟨⟨(cF + 1) * (ca * (cF + 1) ^ ka + 1), kF + kF * ka, fun n => ?_⟩, fun n m hm => ?_⟩
  · have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h1 : 1 ≤ (n + 1) ^ kF := Nat.one_le_pow kF (n + 1) hn1
    have hB1 : B n + 1 ≤ (cF + 1) * (n + 1) ^ kF := by
      dsimp only [B]; rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left h1 _
    have hBpow : (B n + 1) ^ ka ≤ (cF + 1) ^ ka * (n + 1) ^ (kF * ka) := by
      calc (B n + 1) ^ ka
          ≤ ((cF + 1) * (n + 1) ^ kF) ^ ka := Nat.pow_le_pow_left hB1 ka
        _ = (cF + 1) ^ ka * (n + 1) ^ (kF * ka) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    have h1_ka : 1 ≤ (n + 1) ^ (kF * ka) := Nat.one_le_pow _ (n + 1) hn1
    have hS : stride n ≤ (ca * (cF + 1) ^ ka + 1) * (n + 1) ^ (kF * ka) := by
      dsimp only [stride]
      calc ca * (B n + 1) ^ ka + 1
          ≤ ca * ((cF + 1) ^ ka * (n + 1) ^ (kF * ka)) + 1 := Nat.add_le_add_right
              (Nat.mul_le_mul_left ca hBpow) 1
        _ ≤ ca * (cF + 1) ^ ka * (n + 1) ^ (kF * ka) + (n + 1) ^ (kF * ka) := by
            rw [Nat.mul_assoc]; exact Nat.add_le_add_left h1_ka _
        _ = (ca * (cF + 1) ^ ka + 1) * (n + 1) ^ (kF * ka) := by ring
    calc (packAdv n).length
        = (B n + 1) * stride n := hlen_pack n
      _ ≤ ((cF + 1) * (n + 1) ^ kF) * ((ca * (cF + 1) ^ ka + 1) * (n + 1) ^ (kF * ka)) :=
            Nat.mul_le_mul hB1 hS
      _ = (cF + 1) * (ca * (cF + 1) ^ ka + 1) * (n + 1) ^ (kF + kF * ka) := by
            rw [Nat.pow_add]; ring
  · have hm_lt : m < ((List.range (B n + 1)).map fun i => encodeVarWord (adv i) (stride n)).length := by
      rw [List.length_map, List.length_range]
      omega
    have hdt := ph_flatMap_drop_take (stride n) _ (hslots_len n) m hm_lt
    have hlt : (adv m).length < stride n := by
      have h1 := hadv m
      have h2 : (m + 1) ^ ka ≤ (B n + 1) ^ ka := Nat.pow_le_pow_left (by omega) ka
      have h3 : ca * (m + 1) ^ ka ≤ ca * (B n + 1) ^ ka := Nat.mul_le_mul_left ca h2
      dsimp only [stride]
      omega
    dsimp only [slotDecode, packAdv]
    rw [hdt, List.getElem_map, List.getElem_range]
    exact decodeVarWord_encodeVarWord (adv m) hlt

/-- **Packed-Advice Precomposition for `NP/poly` (`inNPPoly_precomp`):**
`InNPPoly` is downward closed under arbitrary (not necessarily length-preserving) `CorePolyTimeFn`
many-one reductions. -/
theorem inNPPoly_precomp {L₁ L₂ : Word → Bool} {f : Word → Word}
    (hf : CorePolyTimeFn f) (hred : ∀ x : Word, L₁ x = L₂ (f x))
    (hL₂ : InNPPoly L₂) : InNPPoly L₁ := by
  rcases hL₂ with ⟨V, ca, ka, cw, kw, adv, hV_bm, hadv, hspec⟩
  have hV_core : CorePolyTimeFn V := (corePolyTimeFn_iff_bmPolyTimeFn V).mpr hV_bm
  rcases hf with ⟨wf⟩
  have hf_core : CorePolyTimeFn f := ⟨wf⟩
  let cF := wf.coeff
  let kF := wf.deg
  let B (n : Nat) : Nat := cF * (n + 1) ^ kF
  let stride (n : Nat) : Nat := ca * (B n + 1) ^ ka + 1
  let adv₁ (n : Nat) : Word :=
    ((List.range (B n + 1)).map fun m => encodeVarWord (adv m) (stride n)).flatMap id
  obtain ⟨⟨ca₁, ka₁, hadv₁⟩, hslot⟩ := ph_packAdv_spec adv ca ka cF kF hadv
  let V₁ : Word → Word := fun z =>
    let x := fstWord (fstWord z)
    let a := sndWord (fstWord z)
    let w := sndWord z
    let fx := f x
    let bx := List.replicate (cF * (x.length + 1) ^ kF) true
    let sx := List.replicate (ca * (bx.length + 1) ^ ka + 1) true
    let afx := slotDecode a sx.length fx.length
    [decide (w.length ≤ cw * (fx.length + 1) ^ kw) &&
      decide (V (pairWord (pairWord fx afx) w) = [true])]
  have hV₁_core : CorePolyTimeFn V₁ := by
    let xF : Word → Word := fun z => fstWord (fstWord z)
    let aF : Word → Word := fun z => sndWord (fstWord z)
    let wF : Word → Word := fun z => sndWord z
    let fxF : Word → Word := fun z => f (xF z)
    let bxF : Word → Word := fun z => List.replicate (cF * ((xF z).length + 1) ^ kF) true
    let sxF : Word → Word := fun z => List.replicate (ca * ((bxF z).length + 1) ^ ka + 1) true
    let afxF : Word → Word := fun z => slotDecode (aF z) (sxF z).length (fxF z).length
    have hxF : CorePolyTimeFn xF := core_fst_of core_fst
    have haF : CorePolyTimeFn aF := core_snd_of core_fst
    have hwF : CorePolyTimeFn wF := core_snd
    have hfxF : CorePolyTimeFn fxF := core_comp hf_core hxF
    have hbxF : CorePolyTimeFn bxF := core_polyUnary cF kF hxF
    have hsxF : CorePolyTimeFn sxF := core_consBit_of (core_polyUnary ca ka hbxF) true
    have hafxF : CorePolyTimeFn afxF := core_slotDecode_ph haF hsxF hfxF
    have hlenChk : CorePolyTimeFn (fun z =>
        [decide ((wF z).length ≤ cw * ((fxF z).length + 1) ^ kw)]) :=
      (core_lenLe hwF (core_polyUnary cw kw hfxF)).of_eq fun _ => by
        simp only [List.length_replicate]
    have hVchk : CorePolyTimeFn (fun z =>
        [decide (V (pairWord (pairWord (fxF z) (afxF z)) (wF z)) = [true])]) :=
      (core_eqBit (core_comp hV_core (core_pair (core_pair hfxF hafxF) hwF))
        (core_const [true])).of_eq fun _ => by simp
    exact (core_andBit hlenChk hVchk).of_eq fun z => by
      dsimp only [V₁, xF, aF, wF, fxF, bxF, sxF, afxF]
  let cw₁ := cw * (cF + 1) ^ kw
  let kw₁ := kF * kw
  refine ⟨V₁, ca₁, ka₁, cw₁, kw₁, adv₁, (corePolyTimeFn_iff_bmPolyTimeFn V₁).mp hV₁_core, hadv₁,
    fun x => ?_⟩
  have hfx_le : (f x).length ≤ B x.length := wf.len_le x
  have hafx_eq : slotDecode (adv₁ x.length) (stride x.length) (f x).length = adv (f x).length :=
    hslot x.length (f x).length hfx_le
  have hw_poly : cw * ((f x).length + 1) ^ kw ≤ cw₁ * (x.length + 1) ^ kw₁ := by
    have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have h1 : 1 ≤ (x.length + 1) ^ kF := Nat.one_le_pow kF (x.length + 1) hn1
    have hfx1 : (f x).length + 1 ≤ (cF + 1) * (x.length + 1) ^ kF := by
      have := hfx_le
      dsimp only [B] at this
      rw [Nat.add_mul, Nat.one_mul]
      omega
    calc cw * ((f x).length + 1) ^ kw
        ≤ cw * ((cF + 1) * (x.length + 1) ^ kF) ^ kw :=
          Nat.mul_le_mul_left cw (Nat.pow_le_pow_left hfx1 kw)
      _ = cw₁ * (x.length + 1) ^ kw₁ := by
          dsimp only [cw₁, kw₁]; rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  rw [hred x, hspec (f x)]
  constructor
  · rintro ⟨w, hwl, hVok⟩
    refine ⟨w, hwl.trans hw_poly, ?_⟩
    dsimp only [V₁]
    rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord]
    rw [List.length_replicate, List.length_replicate, hafx_eq, hVok, decide_eq_true hwl]
    decide
  · rintro ⟨w, _, hV₁⟩
    dsimp only [V₁] at hV₁
    rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord] at hV₁
    rw [List.length_replicate, List.length_replicate, hafx_eq] at hV₁
    simp only [List.cons.injEq, and_true, Bool.and_eq_true, decide_eq_true_eq] at hV₁
    exact ⟨w, hV₁.1, hV₁.2⟩

/-- **Packed-Advice Precomposition for `coNP/poly` (`inCoNPPoly_precomp`):**
`InCoNPPoly` is downward closed under arbitrary `CorePolyTimeFn` many-one reductions. -/
theorem inCoNPPoly_precomp {L₁ L₂ : Word → Bool} {f : Word → Word}
    (hf : CorePolyTimeFn f) (hred : ∀ x : Word, L₁ x = L₂ (f x))
    (hL₂ : InCoNPPoly L₂) : InCoNPPoly L₁ :=
  inNPPoly_precomp hf (fun x => congrArg Bool.not (hred x)) hL₂

open Classical in
/-- **Packed-Advice Precomposition for `AM/poly` (`inCoreAMPoly_precomp`):**
`InCoreAMPoly` is downward closed under arbitrary (not necessarily length-preserving)
`CorePolyTimeFn` many-one reductions. -/
theorem inCoreAMPoly_precomp {L₁ L₂ : Word → Bool} {f : Word → Word}
    (hf : CorePolyTimeFn f) (hred : ∀ x : Word, L₁ x = L₂ (f x))
    (hL₂ : InCoreAMPoly L₂) : InCoreAMPoly L₁ := by
  rcases hL₂ with ⟨V, ca, ka, cr, kr, cw, kw, adv, hV_bm, hadv, hSC⟩
  have hV_core : CorePolyTimeFn V := (corePolyTimeFn_iff_bmPolyTimeFn V).mpr hV_bm
  rcases hf with ⟨wf⟩
  have hf_core : CorePolyTimeFn f := ⟨wf⟩
  let cF := wf.coeff
  let kF := wf.deg
  let B (n : Nat) : Nat := cF * (n + 1) ^ kF
  let stride (n : Nat) : Nat := ca * (B n + 1) ^ ka + 1
  let adv₁ (n : Nat) : Word :=
    ((List.range (B n + 1)).map fun m => encodeVarWord (adv m) (stride n)).flatMap id
  obtain ⟨⟨ca₁, ka₁, hadv₁⟩, hslot⟩ := ph_packAdv_spec adv ca ka cF kF hadv
  let cr₁ := cr * (cF + 1) ^ kr
  let kr₁ := kF * kr
  let cw₁ := cw * (cF + 1) ^ kw
  let kw₁ := kF * kw
  let V₁ : Word → Word := fun z =>
    let x := fstWord (fstWord z)
    let a := sndWord (fstWord z)
    let ρ := fstWord (sndWord z)
    let w := sndWord (sndWord z)
    let fx := f x
    let bx := List.replicate (cF * (x.length + 1) ^ kF) true
    let sx := List.replicate (ca * (bx.length + 1) ^ ka + 1) true
    let afx := slotDecode a sx.length fx.length
    let rfx := List.replicate (cr * (fx.length + 1) ^ kr) true
    let ρ' := ρ.take rfx.length
    [decide (w.length ≤ cw * (fx.length + 1) ^ kw) &&
      decide (V (pairWord (pairWord fx afx) (pairWord ρ' w)) = [true])]
  have hV₁_core : CorePolyTimeFn V₁ := by
    let xF : Word → Word := fun z => fstWord (fstWord z)
    let aF : Word → Word := fun z => sndWord (fstWord z)
    let ρF : Word → Word := fun z => fstWord (sndWord z)
    let wF : Word → Word := fun z => sndWord (sndWord z)
    let fxF : Word → Word := fun z => f (xF z)
    let bxF : Word → Word := fun z => List.replicate (cF * ((xF z).length + 1) ^ kF) true
    let sxF : Word → Word := fun z => List.replicate (ca * ((bxF z).length + 1) ^ ka + 1) true
    let afxF : Word → Word := fun z => slotDecode (aF z) (sxF z).length (fxF z).length
    let rfxF : Word → Word := fun z => List.replicate (cr * ((fxF z).length + 1) ^ kr) true
    let ρ'F : Word → Word := fun z => (ρF z).take (rfxF z).length
    have hxF : CorePolyTimeFn xF := core_fst_of core_fst
    have haF : CorePolyTimeFn aF := core_snd_of core_fst
    have hρF : CorePolyTimeFn ρF := core_fst_of core_snd
    have hwF : CorePolyTimeFn wF := core_snd_of core_snd
    have hfxF : CorePolyTimeFn fxF := core_comp hf_core hxF
    have hbxF : CorePolyTimeFn bxF := core_polyUnary cF kF hxF
    have hsxF : CorePolyTimeFn sxF := core_consBit_of (core_polyUnary ca ka hbxF) true
    have hafxF : CorePolyTimeFn afxF := core_slotDecode_ph haF hsxF hfxF
    have hrfxF : CorePolyTimeFn rfxF := core_polyUnary cr kr hfxF
    have hρ'F : CorePolyTimeFn ρ'F := core_take hρF hrfxF
    have hlenChk : CorePolyTimeFn (fun z =>
        [decide ((wF z).length ≤ cw * ((fxF z).length + 1) ^ kw)]) :=
      (core_lenLe hwF (core_polyUnary cw kw hfxF)).of_eq fun _ => by
        simp only [List.length_replicate]
    have hVchk : CorePolyTimeFn (fun z =>
        [decide (V (pairWord (pairWord (fxF z) (afxF z)) (pairWord (ρ'F z) (wF z))) = [true])]) :=
      (core_eqBit (core_comp hV_core (core_pair (core_pair hfxF hafxF) (core_pair hρ'F hwF)))
        (core_const [true])).of_eq fun _ => by simp
    exact (core_andBit hlenChk hVchk).of_eq fun z => by
      dsimp only [V₁, xF, aF, ρF, wF, fxF, bxF, sxF, afxF, rfxF, ρ'F]
  refine ⟨V₁, ca₁, ka₁, cr₁, kr₁, cw₁, kw₁, adv₁,
    (corePolyTimeFn_iff_bmPolyTimeFn V₁).mp hV₁_core, hadv₁, fun x => ?_⟩
  have hfx_le : (f x).length ≤ B x.length := wf.len_le x
  have hafx_eq : slotDecode (adv₁ x.length) (stride x.length) (f x).length = adv (f x).length :=
    hslot x.length (f x).length hfx_le
  have hr_le : cr * ((f x).length + 1) ^ kr ≤ cr₁ * (x.length + 1) ^ kr₁ := by
    have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have h1 : 1 ≤ (x.length + 1) ^ kF := Nat.one_le_pow kF (x.length + 1) hn1
    have hfx1 : (f x).length + 1 ≤ (cF + 1) * (x.length + 1) ^ kF := by
      have := hfx_le; dsimp only [B] at this; rw [Nat.add_mul, Nat.one_mul]; omega
    calc cr * ((f x).length + 1) ^ kr
        ≤ cr * ((cF + 1) * (x.length + 1) ^ kF) ^ kr :=
          Nat.mul_le_mul_left cr (Nat.pow_le_pow_left hfx1 kr)
      _ = cr₁ * (x.length + 1) ^ kr₁ := by
          dsimp only [cr₁, kr₁]; rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  have hw_poly : cw * ((f x).length + 1) ^ kw ≤ cw₁ * (x.length + 1) ^ kw₁ := by
    have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have h1 : 1 ≤ (x.length + 1) ^ kF := Nat.one_le_pow kF (x.length + 1) hn1
    have hfx1 : (f x).length + 1 ≤ (cF + 1) * (x.length + 1) ^ kF := by
      have := hfx_le; dsimp only [B] at this; rw [Nat.add_mul, Nat.one_mul]; omega
    calc cw * ((f x).length + 1) ^ kw
        ≤ cw * ((cF + 1) * (x.length + 1) ^ kF) ^ kw :=
          Nat.mul_le_mul_left cw (Nat.pow_le_pow_left hfx1 kw)
      _ = cw₁ * (x.length + 1) ^ kw₁ := by
          dsimp only [cw₁, kw₁]; rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  let rfxLen := cr * ((f x).length + 1) ^ kr
  let Rlen := cr₁ * (x.length + 1) ^ kr₁
  have hsplit : Rlen = rfxLen + (Rlen - rfxLen) := (Nat.add_sub_of_le hr_le).symm
  have hpow : 2 ^ Rlen = 2 ^ (Rlen - rfxLen) * 2 ^ rfxLen := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hr_le]
  have hV₁_eval : ∀ ρ w : Word,
      V₁ (pairWord (pairWord x (adv₁ x.length)) (pairWord ρ w)) = [true] ↔
        w.length ≤ cw * ((f x).length + 1) ^ kw ∧
        V (pairWord (pairWord (f x) (adv (f x).length)) (pairWord (ρ.take rfxLen) w)) = [true] := by
    intro ρ w
    dsimp only [V₁, rfxLen]
    rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord,
      fstWord_pairWord, sndWord_pairWord]
    rw [List.length_replicate, List.length_replicate, List.length_replicate]
    have hsx : ca * ((cF * (x.length + 1) ^ kF) + 1) ^ ka + 1 = stride x.length := rfl
    rw [hsx, hafx_eq]
    simp only [List.cons.injEq, and_true, Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨hcomp₂, hsound₂⟩ := hSC (f x)
  rw [hred x]
  constructor
  · intro hfx
    have hc := hcomp₂ hfx
    let P_c : Word → Bool := fun ρ₀ =>
      decide (∃ w : Word, w.length ≤ cw * ((f x).length + 1) ^ kw ∧
        V (pairWord (pairWord (f x) (adv (f x).length)) (pairWord ρ₀ w)) = [true])
    have hlift : ((wordsOfLen Rlen).filter fun ρ => P_c (ρ.take rfxLen)).length =
        2 ^ (Rlen - rfxLen) * ((wordsOfLen rfxLen).filter P_c).length := by
      conv_lhs => rw [hsplit]
      exact wordsOfLen_take_filter_rsr rfxLen (Rlen - rfxLen) P_c
    have hmult : 2 * 2 ^ Rlen ≤ 3 * ((wordsOfLen Rlen).filter fun ρ => P_c (ρ.take rfxLen)).length := by
      rw [hpow, hlift]
      calc 2 * (2 ^ (Rlen - rfxLen) * 2 ^ rfxLen)
          = 2 ^ (Rlen - rfxLen) * (2 * 2 ^ rfxLen) := by ring
        _ ≤ 2 ^ (Rlen - rfxLen) * (3 * ((wordsOfLen rfxLen).filter P_c).length) :=
            Nat.mul_le_mul_left _ hc
        _ = 3 * (2 ^ (Rlen - rfxLen) * ((wordsOfLen rfxLen).filter P_c).length) := by ring
    refine hmult.trans (Nat.mul_le_mul_left 3 (ph_filter_len_le_of_imp _ fun ρ _ hρ => ?_))
    simp only [P_c, decide_eq_true_eq] at hρ ⊢
    rcases hρ with ⟨w, hwl, hwok⟩
    exact ⟨w, hwl.trans hw_poly, (hV₁_eval ρ w).mpr ⟨hwl, hwok⟩⟩
  · intro hfx
    have hs := hsound₂ hfx
    let P_s : Word → Bool := fun ρ₀ =>
      decide (∃ w : Word, w.length ≤ cw * ((f x).length + 1) ^ kw ∧
        V (pairWord (pairWord (f x) (adv (f x).length)) (pairWord ρ₀ w)) = [true])
    have hlift : ((wordsOfLen Rlen).filter fun ρ => P_s (ρ.take rfxLen)).length =
        2 ^ (Rlen - rfxLen) * ((wordsOfLen rfxLen).filter P_s).length := by
      conv_lhs => rw [hsplit]
      exact wordsOfLen_take_filter_rsr rfxLen (Rlen - rfxLen) P_s
    have hmult : 3 * ((wordsOfLen Rlen).filter fun ρ => P_s (ρ.take rfxLen)).length ≤ 2 ^ Rlen := by
      rw [hpow, hlift]
      calc 3 * (2 ^ (Rlen - rfxLen) * ((wordsOfLen rfxLen).filter P_s).length)
          = 2 ^ (Rlen - rfxLen) * (3 * ((wordsOfLen rfxLen).filter P_s).length) := by ring
        _ ≤ 2 ^ (Rlen - rfxLen) * 2 ^ rfxLen := Nat.mul_le_mul_left _ hs
    refine le_trans (Nat.mul_le_mul_left 3 (ph_filter_len_le_of_imp _ fun ρ _ hρ => ?_)) hmult
    simp only [P_s, decide_eq_true_eq] at hρ ⊢
    rcases hρ with ⟨w, _, hwok⟩
    exact ⟨w, (hV₁_eval ρ w).mp hwok⟩

/-! ## Section 3: Exact Bridge Between `InBM_Sigma3` / `InBM_Pi3` and `InBM_SigmaP 3` / `InBM_PiP 3` -/

private def bm4Pack (z : Word) : Word :=
  let x := fstWord (fstWord (fstWord z))
  let u := sndWord (fstWord (fstWord z))
  let v := sndWord (fstWord z)
  let w := sndWord z
  bmTuple4 x u v w

private def bm4Unpack (pkt : Word) : Word :=
  let x := fstWord pkt
  let u := fstWord (sndWord pkt)
  let v := fstWord (sndWord (sndWord pkt))
  let w := sndWord (sndWord (sndWord pkt))
  pairWord (pairWord (pairWord x u) v) w

private theorem bm4Pack_eq (x u v w : Word) :
    bm4Pack (pairWord (pairWord (pairWord x u) v) w) = bmTuple4 x u v w := by
  simp only [bm4Pack, fstWord_pairWord, sndWord_pairWord]

private theorem bmTuple4_eq_pairWord (x u v w : Word) :
    bmTuple4 x u v w = pairWord x (pairWord u (pairWord v w)) := rfl

private theorem bm4Unpack_eq (x u v w : Word) :
    bm4Unpack (bmTuple4 x u v w) = pairWord (pairWord (pairWord x u) v) w := by
  rw [bmTuple4_eq_pairWord]
  simp only [bm4Unpack, fstWord_pairWord, sndWord_pairWord]

private theorem core_bm4Pack : CorePolyTimeFn bm4Pack :=
  core_bmTuple4 (core_fst_of (core_fst_of core_fst)) (core_snd_of (core_fst_of core_fst))
    (core_snd_of core_fst) core_snd

private theorem core_bm4Unpack : CorePolyTimeFn bm4Unpack :=
  core_pair (core_pair (core_pair core_fst (core_fst_of core_snd))
    (core_fst_of (core_snd_of core_snd))) (core_snd_of (core_snd_of core_snd))

private theorem ph_pair_len_plus_two_bound {A B x : Word} {cA kA cB kB : Nat}
    (hA : A.length + 2 ≤ cA * (x.length + 1) ^ kA)
    (hB : B.length ≤ cB * (x.length + 1) ^ kB) :
    (pairWord A B).length + 2 ≤ (2 * cA + cB) * (x.length + 1) ^ max kA kB := by
  have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hA' : A.length + 2 ≤ cA * (x.length + 1) ^ max kA kB :=
    hA.trans (Nat.mul_le_mul_left cA (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
  have hB' : B.length ≤ cB * (x.length + 1) ^ max kA kB :=
    hB.trans (Nat.mul_le_mul_left cB (Nat.pow_le_pow_right hn1 (le_max_right _ _)))
  rw [pairWord_length]
  calc 2 * A.length + B.length + 1 + 2
      ≤ 2 * (A.length + 2) + B.length := by omega
    _ ≤ 2 * (cA * (x.length + 1) ^ max kA kB) + cB * (x.length + 1) ^ max kA kB := by omega
    _ = (2 * cA + cB) * (x.length + 1) ^ max kA kB := by ring

private theorem ph_pow_plus_two_le_coeff_pow (n c d k : Nat) :
    ∀ u : Word, u.length + 2 ≤ c * (n + 1) ^ k →
      (u.length + 2) ^ d ≤ c ^ d * (n + 1) ^ (d * k) := by
  intro u hu
  calc (u.length + 2) ^ d
      ≤ (c * (n + 1) ^ k) ^ d := Nat.pow_le_pow_left hu d
    _ = c ^ d * (n + 1) ^ (d * k) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k d]

private theorem ph_len_plus_two_pow_le_pair (x u : Word) (d : Nat) :
    (x.length + 2) ^ d ≤ ((pairWord x u).length + 2) ^ d := by
  refine Nat.pow_le_pow_left ?_ d
  rw [pairWord_length]
  omega

/-- Exact equivalence between `ClockedAlternationCore.InBM_Sigma3` and
`SecondOrderPHHierarchy.InBM_SigmaP 3`. -/
theorem inBM_Sigma3_iff_inBM_SigmaP3 (L : Word → Bool) :
    InBM_Sigma3 L ↔ InBM_SigmaP 3 L := by
  rw [inBM_Sigma3_iff_quant]
  constructor
  · rintro ⟨V, c₁, k₁, c₂, k₂, c₃, k₃, hV, hspec⟩
    have hV_core : CorePolyTimeFn (fun pkt => [V pkt]) :=
      (inBM_P_iff_corePolyTimeFn_singleton V).mp ((inBM_P_iff_clockedInBM_P V).mpr hV)
    let xF : Word → Word := fun z => fstWord (fstWord (fstWord z))
    let uF : Word → Word := fun z => sndWord (fstWord (fstWord z))
    let vF : Word → Word := fun z => sndWord (fstWord z)
    let wF : Word → Word := fun z => sndWord z
    have hxF : CorePolyTimeFn xF := core_fst_of (core_fst_of core_fst)
    have huF : CorePolyTimeFn uF := core_snd_of (core_fst_of core_fst)
    have hvF : CorePolyTimeFn vF := core_snd_of core_fst
    have hwF : CorePolyTimeFn wF := core_snd
    let okU : Word → Bool := fun z => decide ((uF z).length ≤ c₁ * ((xF z).length + 1) ^ k₁)
    let okV : Word → Bool := fun z => decide ((vF z).length ≤ c₂ * ((xF z).length + 1) ^ k₂)
    let okW : Word → Bool := fun z => decide ((wF z).length ≤ c₃ * ((xF z).length + 1) ^ k₃)
    let R : Word → Bool := fun z => okU z && (!okV z || (okW z && V (bm4Pack z)))
    have hokU : CorePolyTimeFn (fun z => [okU z]) :=
      (core_lenLe huF (core_polyUnary c₁ k₁ hxF)).of_eq fun _ => by
        simp only [okU, List.length_replicate]
    have hokV : CorePolyTimeFn (fun z => [okV z]) :=
      (core_lenLe hvF (core_polyUnary c₂ k₂ hxF)).of_eq fun _ => by
        simp only [okV, List.length_replicate]
    have hokW : CorePolyTimeFn (fun z => [okW z]) :=
      (core_lenLe hwF (core_polyUnary c₃ k₃ hxF)).of_eq fun _ => by
        simp only [okW, List.length_replicate]
    have hVb : CorePolyTimeFn (fun z => [V (bm4Pack z)]) := core_comp hV_core core_bm4Pack
    have hR_core : CorePolyTimeFn (fun z => [R z]) :=
      core_andBit hokU (core_orBit (core_notBit hokV) (core_andBit hokW hVb))
    have hR : SecondOrderBoundedArith.InBM_P R :=
      (inBM_P_iff_corePolyTimeFn_singleton R).mpr hR_core
    let degs : Fin 3 → Nat := ![c₁ + k₁, c₂ + k₂, c₃ + k₃]
    refine ⟨degs, R, hR, fun x => ?_⟩
    rw [hspec x]
    change (∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
          ∃ w : Word, w.length ≤ c₃ * (x.length + 1) ^ k₃ ∧ V (bmTuple4 x u v w) = true) ↔
      ∃ u : Word, u.length ≤ (x.length + 2) ^ degs 0 ∧
        ∀ v : Word, v.length ≤ ((pairWord x u).length + 2) ^ degs 1 →
          ∃ w : Word, w.length ≤ ((pairWord (pairWord x u) v).length + 2) ^ degs 2 ∧
            R (pairWord (pairWord (pairWord x u) v) w) = true
    constructor
    · rintro ⟨u, hu, hv⟩
      have hu' : u.length ≤ (x.length + 2) ^ degs 0 :=
        hu.trans (coeff_poly_le_pow_plus_two c₁ k₁ x.length)
      refine ⟨u, hu', fun v _ => ?_⟩
      by_cases hvB : v.length ≤ c₂ * (x.length + 1) ^ k₂
      · obtain ⟨w, hw, hVok⟩ := hv v hvB
        have hw' : w.length ≤ ((pairWord (pairWord x u) v).length + 2) ^ degs 2 :=
          hw.trans ((coeff_poly_le_pow_plus_two c₃ k₃ x.length).trans
            ((ph_len_plus_two_pow_le_pair x u (degs 2)).trans
              (ph_len_plus_two_pow_le_pair (pairWord x u) v (degs 2))))
        refine ⟨w, hw', ?_⟩
        simp only [R, okU, okV, okW, xF, uF, vF, wF, fstWord_pairWord, sndWord_pairWord,
          bm4Pack_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨hu, Or.inr ⟨hw, hVok⟩⟩
      · refine ⟨[], Nat.zero_le _, ?_⟩
        simp only [R, okU, okV, okW, xF, uF, vF, wF, fstWord_pairWord, sndWord_pairWord,
          bm4Pack_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not]
        exact ⟨hu, Or.inl hvB⟩
    · rintro ⟨u, _, hv⟩
      have huOk : u.length ≤ c₁ * (x.length + 1) ^ k₁ := by
        have h0v : ([] : Word).length ≤ ((pairWord x u).length + 2) ^ degs 1 := Nat.zero_le _
        obtain ⟨w, _, hRok⟩ := hv [] h0v
        simp only [R, okU, xF, uF, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
          decide_eq_true_eq] at hRok
        exact hRok.1
      refine ⟨u, huOk, fun v hvB => ?_⟩
      have hv' : v.length ≤ ((pairWord x u).length + 2) ^ degs 1 :=
        hvB.trans ((coeff_poly_le_pow_plus_two c₂ k₂ x.length).trans
          (ph_len_plus_two_pow_le_pair x u (degs 1)))
      obtain ⟨w, _, hRok⟩ := hv v hv'
      simp only [R, okU, okV, okW, xF, uF, vF, wF, fstWord_pairWord, sndWord_pairWord,
        bm4Pack_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not] at hRok
      rcases hRok.2 with hnotV | ⟨hw, hVok⟩
      · exact absurd hvB hnotV
      · exact ⟨w, hw, hVok⟩
  · rintro ⟨degs, R, hR, hspec⟩
    have hR_core : CorePolyTimeFn (fun z => [R z]) :=
      (inBM_P_iff_corePolyTimeFn_singleton R).mp hR
    let xF : Word → Word := fun pkt => fstWord pkt
    let uF : Word → Word := fun pkt => fstWord (sndWord pkt)
    let vF : Word → Word := fun pkt => fstWord (sndWord (sndWord pkt))
    let wF : Word → Word := fun pkt => sndWord (sndWord (sndWord pkt))
    have hxF : CorePolyTimeFn xF := core_fst
    have huF : CorePolyTimeFn uF := core_fst_of core_snd
    have hvF : CorePolyTimeFn vF := core_fst_of (core_snd_of core_snd)
    have hwF : CorePolyTimeFn wF := core_snd_of (core_snd_of core_snd)
    let pXU : Word → Word := fun pkt => pairWord (xF pkt) (uF pkt)
    let pXUV : Word → Word := fun pkt => pairWord (pXU pkt) (vF pkt)
    have hpXU : CorePolyTimeFn pXU := core_pair hxF huF
    have hpXUV : CorePolyTimeFn pXUV := core_pair hpXU hvF
    let okU : Word → Bool := fun pkt => decide ((uF pkt).length ≤ ((xF pkt).length + 2) ^ degs 0)
    let okV : Word → Bool := fun pkt => decide ((vF pkt).length ≤ ((pXU pkt).length + 2) ^ degs 1)
    let okW : Word → Bool := fun pkt => decide ((wF pkt).length ≤ ((pXUV pkt).length + 2) ^ degs 2)
    let V : Word → Bool := fun pkt => okU pkt && (!okV pkt || (okW pkt && R (bm4Unpack pkt)))
    have hokU : CorePolyTimeFn (fun pkt => [okU pkt]) :=
      (core_lenLe huF (core_polyPlusTwoUnary hxF (degs 0))).of_eq fun _ => by
        simp only [okU, List.length_replicate]
    have hokV : CorePolyTimeFn (fun pkt => [okV pkt]) :=
      (core_lenLe hvF (core_polyPlusTwoUnary hpXU (degs 1))).of_eq fun _ => by
        simp only [okV, List.length_replicate]
    have hokW : CorePolyTimeFn (fun pkt => [okW pkt]) :=
      (core_lenLe hwF (core_polyPlusTwoUnary hpXUV (degs 2))).of_eq fun _ => by
        simp only [okW, List.length_replicate]
    have hRb : CorePolyTimeFn (fun pkt => [R (bm4Unpack pkt)]) := core_comp hR_core core_bm4Unpack
    have hV_core : CorePolyTimeFn (fun pkt => [V pkt]) :=
      core_andBit hokU (core_orBit (core_notBit hokV) (core_andBit hokW hRb))
    have hV : ClockedAlternationCore.InBM_P V :=
      (inBM_P_iff_clockedInBM_P V).mp ((inBM_P_iff_corePolyTimeFn_singleton V).mpr hV_core)
    let c₁ := 2 ^ degs 0
    let k₁ := max 1 (degs 0)
    let cXU := 2 * 2 + c₁
    let kXU := max 1 k₁
    let c₂ := cXU ^ degs 1
    let k₂ := degs 1 * kXU
    let cXUV := 2 * cXU + c₂
    let kXUV := max kXU k₂
    let c₃ := cXUV ^ degs 2
    let k₃ := degs 2 * kXUV
    have h_u_bd : ∀ (x u : Word), u.length ≤ (x.length + 2) ^ degs 0 →
        u.length ≤ c₁ * (x.length + 1) ^ k₁ := by
      intro x u hu
      have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
      calc u.length
          ≤ (x.length + 2) ^ degs 0 := hu
        _ ≤ (2 * (x.length + 1)) ^ degs 0 := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ degs 0 * (x.length + 1) ^ degs 0 := Nat.mul_pow 2 (x.length + 1) (degs 0)
        _ ≤ c₁ * (x.length + 1) ^ k₁ :=
            Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hn1 (le_max_right _ _))
    have h_v_bd : ∀ (x u v : Word), u.length ≤ (x.length + 2) ^ degs 0 →
        v.length ≤ ((pairWord x u).length + 2) ^ degs 1 →
        v.length ≤ c₂ * (x.length + 1) ^ k₂ := by
      intro x u v hu hv
      have hx2 : x.length + 2 ≤ 2 * (x.length + 1) ^ 1 := by rw [Nat.pow_one]; omega
      have hpXU_bd : (pairWord x u).length + 2 ≤ cXU * (x.length + 1) ^ kXU :=
        ph_pair_len_plus_two_bound hx2 (h_u_bd x u hu)
      exact hv.trans (ph_pow_plus_two_le_coeff_pow x.length cXU (degs 1) kXU _ hpXU_bd)
    have h_w_bd : ∀ (x u v w : Word), u.length ≤ (x.length + 2) ^ degs 0 →
        v.length ≤ ((pairWord x u).length + 2) ^ degs 1 →
        w.length ≤ ((pairWord (pairWord x u) v).length + 2) ^ degs 2 →
        w.length ≤ c₃ * (x.length + 1) ^ k₃ := by
      intro x u v w hu hv hw
      have hx2 : x.length + 2 ≤ 2 * (x.length + 1) ^ 1 := by rw [Nat.pow_one]; omega
      have hpXU_bd : (pairWord x u).length + 2 ≤ cXU * (x.length + 1) ^ kXU :=
        ph_pair_len_plus_two_bound hx2 (h_u_bd x u hu)
      have hpXUV_bd : (pairWord (pairWord x u) v).length + 2 ≤ cXUV * (x.length + 1) ^ kXUV :=
        ph_pair_len_plus_two_bound hpXU_bd (h_v_bd x u v hu hv)
      exact hw.trans (ph_pow_plus_two_le_coeff_pow x.length cXUV (degs 2) kXUV _ hpXUV_bd)
    have hV_eval : ∀ x u v w : Word,
        V (bmTuple4 x u v w) =
          (decide (u.length ≤ (x.length + 2) ^ degs 0) &&
            (!decide (v.length ≤ ((pairWord x u).length + 2) ^ degs 1) ||
              (decide (w.length ≤ ((pairWord (pairWord x u) v).length + 2) ^ degs 2) &&
                R (pairWord (pairWord (pairWord x u) v) w)))) := by
      intro x u v w
      dsimp only [V, okU, okV, okW, xF, uF, vF, wF, pXU, pXUV]
      rw [bm4Unpack_eq, bmTuple4_eq_pairWord]
      simp only [fstWord_pairWord, sndWord_pairWord]
    refine ⟨V, c₁, k₁, c₂, k₂, c₃, k₃, hV, fun x => ?_⟩
    rw [hspec x]
    change (∃ u : Word, u.length ≤ (x.length + 2) ^ degs 0 ∧
        ∀ v : Word, v.length ≤ ((pairWord x u).length + 2) ^ degs 1 →
          ∃ w : Word, w.length ≤ ((pairWord (pairWord x u) v).length + 2) ^ degs 2 ∧
            R (pairWord (pairWord (pairWord x u) v) w) = true) ↔
      ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
          ∃ w : Word, w.length ≤ c₃ * (x.length + 1) ^ k₃ ∧ V (bmTuple4 x u v w) = true
    constructor
    · rintro ⟨u, hu, hv⟩
      refine ⟨u, h_u_bd x u hu, fun v _ => ?_⟩
      by_cases hvB : v.length ≤ ((pairWord x u).length + 2) ^ degs 1
      · obtain ⟨w, hw, hRok⟩ := hv v hvB
        refine ⟨w, h_w_bd x u v w hu hvB hw, ?_⟩
        rw [hV_eval x u v w]
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨hu, Or.inr ⟨hw, hRok⟩⟩
      · refine ⟨[], Nat.zero_le _, ?_⟩
        rw [hV_eval x u v []]
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not]
        exact ⟨hu, Or.inl hvB⟩
    · rintro ⟨u, _, hv⟩
      have huOk : u.length ≤ (x.length + 2) ^ degs 0 := by
        obtain ⟨w, _, hVok⟩ := hv [] (Nat.zero_le _)
        rw [hV_eval x u [] w] at hVok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hVok
        exact hVok.1
      refine ⟨u, huOk, fun v hvB => ?_⟩
      obtain ⟨w, _, hVok⟩ := hv v (h_v_bd x u v huOk hvB)
      rw [hV_eval x u v w] at hVok
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not] at hVok
      rcases hVok.2 with hnotV | ⟨hw, hRok⟩
      · exact absurd hvB hnotV
      · exact ⟨w, hw, hRok⟩

/-- Exact equivalence between `YapThirdLevelCollapseCore.InBM_Pi3` and
`SecondOrderPHHierarchy.InBM_PiP 3`. -/
theorem inBM_Pi3_iff_inBM_PiP3 (L : Word → Bool) :
    InBM_Pi3 L ↔ InBM_PiP 3 L := by
  have h1 := (inBM_Sigma3_comp_iff_inBM_Pi3 L).symm
  have h2 := inBM_Sigma3_iff_inBM_SigmaP3 (fun x => !L x)
  have h3 := inBM_SigmaP_compl_iff_inBM_PiP 3 L
  exact h1.trans (h2.trans h3)

/-! ## Section 4: Feigenbaum–Fortnow Polynomial Hierarchy Collapse & Contrapositive Barriers -/

/-- Under any `NP`-complete language having a polynomial-query non-adaptive random-self-reduction,
`coNP ⊆ AM/poly`, `coNP ⊆ NP/poly`, and `SATCertificate.satWord ∈ coNP/poly`. -/
theorem feigenbaum_fortnow_poly_rsr_coNP_in_AMPoly {L : Word → Bool}
    (hC : IsNPManyOneComplete L) (hRSR : IsPolyNonAdaptiveRSR L) :
    (∀ K : Word → Bool, InCoNP K → InCoreAMPoly K) ∧
    (∀ K : Word → Bool, InCoNP K → InNPPoly K) ∧
    InCoreAMPoly (fun x => !satWord x) ∧
    InCoNPPoly satWord := by
  have hCoAM_L : InCoreAMPoly (fun x => !L x) :=
    (feigenbaum_fortnow_poly_rsr_in_AMPoly hC.1 hRSR).1
  have hCoNP_AM : ∀ K : Word → Bool, InCoNP K → InCoreAMPoly K := fun K hK => by
    obtain ⟨f, hf, hred⟩ := hC.2 _ hK
    have hKred : ∀ x : Word, K x = !L (f x) := fun x => by
      have h := congrArg Bool.not (hred x)
      simpa using h
    exact inCoreAMPoly_precomp hf hKred hCoAM_L
  have hCoNP_NP : ∀ K : Word → Bool, InCoNP K → InNPPoly K := fun K hK =>
    inCoreAMPoly_implies_inNPPoly (hCoNP_AM K hK)
  have hUnsat_InCoNP : InCoNP (fun x => !satWord x) := by
    have hEq : (fun x => !(!satWord x)) = satWord := funext fun x => Bool.not_not (satWord x)
    change InNP (fun x => !(!satWord x))
    rw [hEq]
    exact inBM_NP_satWord
  exact ⟨hCoNP_AM, hCoNP_NP, hCoNP_AM _ hUnsat_InCoNP, hCoNP_NP _ hUnsat_InCoNP⟩

/-- **Feigenbaum–Fortnow (1993) Third-Level PH Collapse Theorem:**
If any `NP`-complete language `L` has a polynomial-query non-adaptive random-self-reduction, then:
1. `coNP ⊆ AM/poly` and `coNP ⊆ NP/poly`, with `SATCertificate.satWord ∈ coNP/poly`.
2. By Yap (1983), clocked `InBM_Pi3 ⊆ InBM_Sigma3` and `InBM_Sigma3 = InBM_Pi3`.
3. Every language in the Polynomial Hierarchy collapses to the third level (`PH ⊆ Σ₃ᵖ`,
   `Π_m^p ⊆ Σ₃ᵖ`, and `Σ₃ᵖ = Π₃ᵖ`). -/
theorem feigenbaum_fortnow_np_complete_rsr_collapses_ph {L : Word → Bool}
    (hC : IsNPManyOneComplete L) (hRSR : IsPolyNonAdaptiveRSR L) :
    (∀ K : Word → Bool, InCoNP K → InCoreAMPoly K) ∧
    (∀ K : Word → Bool, InCoNP K → InNPPoly K) ∧
    InCoNPPoly satWord ∧
    (∀ K : Word → Bool, InBM_Pi3 K → InBM_Sigma3 K) ∧
    (∀ K : Word → Bool, InBM_Sigma3 K ↔ InBM_Pi3 K) ∧
    (∀ K : Word → Bool, InBM_PH K → InBM_SigmaP 3 K) ∧
    (∀ (m : Nat) (K : Word → Bool), InBM_PiP m K → InBM_SigmaP 3 K) ∧
    (∀ K : Word → Bool, InBM_SigmaP 3 K ↔ InBM_PiP 3 K) := by
  obtain ⟨hCoAM, hCoNP, _, hSatCoNP⟩ := feigenbaum_fortnow_poly_rsr_coNP_in_AMPoly hC hRSR
  have hPi3Sub : ∀ K : Word → Bool, InBM_Pi3 K → InBM_Sigma3 K := fun _ hK =>
    satWord_in_coNPPoly_implies_inBM_Pi3_subset_inBM_Sigma3 hSatCoNP hK
  have hPi3Eq : ∀ K : Word → Bool, InBM_Sigma3 K ↔ InBM_Pi3 K := fun K =>
    satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3 hSatCoNP K
  have hPiP3Sub : ∀ K : Word → Bool, InBM_PiP 3 K → InBM_SigmaP 3 K := fun K hK =>
    (inBM_Sigma3_iff_inBM_SigmaP3 K).mp (hPi3Sub K ((inBM_Pi3_iff_inBM_PiP3 K).mpr hK))
  obtain ⟨hPH3, hm3, hEq3⟩ := ph_collapse_of_piP_subset (k := 2) hPiP3Sub
  exact ⟨hCoAM, hCoNP, hSatCoNP, hPi3Sub, hPi3Eq, hPH3, hm3, hEq3⟩

/-- **Uniform-Mass Feigenbaum–Fortnow ⇒ Second-Level BHZ Collapse (`Σ₂ᵖ = Π₂ᵖ = PH`):**
If an `NP`-complete language `L` has a uniform-mass non-adaptive random-self-reduction
(`IsUniformMassNonAdaptiveRSR L k`), then `coNP ⊆ AM`, `coNP ⊆ NP/poly`, and Boppana–Håstad–Zachos
collapses the entire Polynomial Hierarchy to the second level `Σ₂ᵖ = Π₂ᵖ`. -/
theorem feigenbaum_fortnow_uniform_mass_collapses_ph_sigma2 {L : Word → Bool} {k : Nat → Nat}
    (hC : IsNPManyOneComplete L) (hRSR : IsUniformMassNonAdaptiveRSR L k) :
    (∀ K : Word → Bool, InCoNP K → InBM_AM K) ∧
    (∀ K : Word → Bool, InBM_PH K → InBM_SigmaP 2 K) ∧
    (∀ (m : Nat) (K : Word → Bool), InBM_PiP m K → InBM_SigmaP 2 K) ∧
    (∀ K : Word → Bool, InBM_SigmaP 2 K ↔ InBM_PiP 2 K) ∧
    ((∀ K : Word → Bool, InCoNP K → InNPPoly K) ∧ InCoNPPoly satWord) := by
  have hL_AM : InBM_AM (fun x => !L x) := feigenbaum_fortnow_uniform_mass_in_AM hC.1 hRSR
  have hCoAM : ∀ K : Word → Bool, InCoNP K → InBM_AM K := fun K hK => by
    obtain ⟨f, hf, hred⟩ := hC.2 _ hK
    have hKred : ∀ x : Word, K x = !L (f x) := fun x => by
      have h := congrArg Bool.not (hred x)
      simpa using h
    exact amProofSystem_precomp_corePolyTimeFn hf hKred hL_AM
  obtain ⟨hPH2, hm2, hEq2, hCoPoly⟩ := coNP_in_AM_implies_ph_collapse_sigma2 hCoAM
  exact ⟨hCoAM, hPH2, hm2, hEq2, hCoPoly⟩

/-- **Contrapositive Feigenbaum–Fortnow Barrier (`ph_noncollapse_implies_no_np_complete_rsr`):**
If the Polynomial Hierarchy does not collapse to the third level (or `coNP ⊈ NP/poly` or
`SATCertificate.satWord ∉ coNP/poly`), then NO `NP`-complete language can be non-adaptively
random-self-reducible; in particular, `satWord` is not non-adaptively random-self-reducible. -/
theorem ph_noncollapse_implies_no_np_complete_rsr
    (hNC : (∃ K : Word → Bool, InBM_PH K ∧ ¬ InBM_SigmaP 3 K) ∨
      (∃ K : Word → Bool, ¬ (InBM_SigmaP 3 K ↔ InBM_PiP 3 K)) ∨
      (∃ K : Word → Bool, InBM_Pi3 K ∧ ¬ InBM_Sigma3 K) ∨
      (∃ K : Word → Bool, InCoNP K ∧ ¬ InNPPoly K) ∨
      ¬ InCoNPPoly satWord) :
    (∀ L : Word → Bool, IsNPManyOneComplete L → ¬ IsPolyNonAdaptiveRSR L) ∧
    ¬ IsPolyNonAdaptiveRSR satWord := by
  have hNo : ∀ L : Word → Bool, IsNPManyOneComplete L → ¬ IsPolyNonAdaptiveRSR L := by
    intro L hC hRSR
    obtain ⟨_, hCoNP, hSatCoNP, hPi3Sub, _, hPH3, _, hEq3⟩ :=
      feigenbaum_fortnow_np_complete_rsr_collapses_ph hC hRSR
    rcases hNC with ⟨K, hPH, hNot⟩ | ⟨K, hNot⟩ | ⟨K, hPi, hNot⟩ | ⟨K, hCo, hNot⟩ | hNot
    · exact hNot (hPH3 K hPH)
    · exact hNot (hEq3 K)
    · exact hNot (hPi3Sub K hPi)
    · exact hNot (hCoNP K hCo)
    · exact hNot hSatCoNP
  exact ⟨hNo, hNo satWord satWord_isNPManyOneComplete⟩

/-- Specialization of `ph_noncollapse_implies_no_np_complete_rsr` under `Σ₃ᵖ ≠ Π₃ᵖ` (`InBM_Pi3`
not contained in `InBM_Sigma3`). -/
theorem sigma3_ne_pi3_implies_satWord_not_rsr
    (hSep : ∃ K : Word → Bool, InBM_Pi3 K ∧ ¬ InBM_Sigma3 K) :
    ¬ IsPolyNonAdaptiveRSR satWord :=
  (ph_noncollapse_implies_no_np_complete_rsr (Or.inr (Or.inr (Or.inl hSep)))).2

/-- **Contrapositive Uniform-Mass Barrier (`ph_sigma2_uncollapsed_implies_no_np_complete_uniform_mass_rsr`):**
If `PH` does not collapse to `Σ₂ᵖ = Π₂ᵖ` (or `coNP ⊈ AM`), then NO `NP`-complete language has a
uniform-mass non-adaptive random-self-reduction. -/
theorem ph_sigma2_uncollapsed_implies_no_np_complete_uniform_mass_rsr
    (hNC : (∃ K : Word → Bool, InBM_PH K ∧ ¬ InBM_SigmaP 2 K) ∨
      (∃ K : Word → Bool, ¬ (InBM_SigmaP 2 K ↔ InBM_PiP 2 K)) ∨
      (∃ K : Word → Bool, InCoNP K ∧ ¬ InBM_AM K)) :
    (∀ (L : Word → Bool) (k : Nat → Nat),
      IsNPManyOneComplete L → ¬ IsUniformMassNonAdaptiveRSR L k) ∧
    (∀ k : Nat → Nat, ¬ IsUniformMassNonAdaptiveRSR satWord k) := by
  have hNo : ∀ (L : Word → Bool) (k : Nat → Nat),
      IsNPManyOneComplete L → ¬ IsUniformMassNonAdaptiveRSR L k := by
    intro L k hC hRSR
    obtain ⟨hCoAM, hPH2, _, hEq2, _⟩ :=
      feigenbaum_fortnow_uniform_mass_collapses_ph_sigma2 hC hRSR
    rcases hNC with ⟨K, hPH, hNot⟩ | ⟨K, hNot⟩ | ⟨K, hCo, hNot⟩
    · exact hNot (hPH2 K hPH)
    · exact hNot (hEq2 K)
    · exact hNot (hCoAM K hCo)
  exact ⟨hNo, fun k => hNo satWord k satWord_isNPManyOneComplete⟩

end PNP.FeigenbaumFortnowPHCollapseTheorem

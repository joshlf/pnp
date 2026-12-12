/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKM09OptimalAdviceAndNICCharTheorem
import PNP.CK96BooleanHierarchyOverPHCore
import PNP.BooleanHierarchyPHChangKadin96Atlas
import PNP.CookKrajicekKPTAdviceCollapse
import PNP.Cai01S2PInZPPNPAndKarpLiptonTheorem
import PNP.TFNPProofComplexityGrandAtlas
/-!
# `TAUT` Advice Collapses, `BH`/`S_2^P`, `DisjNP`/`TFNP`, and `Real.log`-Free `Thm 26` (`BKM09` Core 3)
Sections 8–9 of Beyersdorff, Köbler, & Müller, *"Proof Systems that Take Advice"*, *Inf. Comput.* **209**(3):320–336,
2011 (`doi:10.1016/j.ic.2010.11.006`; *TAMC/LATA '09* `doi:10.1007/978-3-642-00982-2_14`; *CSR/SAT '09*
`doi:10.1007/978-3-642-02777-2_8`; *ECCC* `TR09-092`), bridging Chang–Kadin (`doi:10.1137/s0097539790178069`), Cai
(`doi:10.1109/sfcs.2001.959938`), and `TFNP`: (1) `Prop 13`, `Cor 16/21`, Yap swap, `Thm 20`/`S_2^P`; (2) `Thm 22`,
`Cor 23`, `[BKM09-E4]` `(2^(k+1)-1)` `BH` chain + `CK96`, `Prop 25`; (3) `DisjNP`/`DisjCoNP`/`TFNP`; (4) pure-`Nat`
`[BKM09-E5/E5b]`, `Thm 26`, and unconditional + `Book74` `PS/log` `∧`-non-closure. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PNP.BKM09TautAdviceCollapseAndConjTheorem
open PNP.BKM09AdviceAndSparseOracleProofCore hiding Word
open PNP.BKM09OptimalAdviceAndNICCharTheorem hiding Word
open PNP.OptimalProofSystems PNP.HeytingFPBinaryBridge PNP.BogdanovTrevisanAMDerandCore PNP.SecondOrderBoundedArith
open PNP.SecondOrderPHHierarchy PNP.ClockedAlternationCookLevin
open PNP.ProofSystemsWithAdvice hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.FK96InstanceAndKolmogorovModelCore hiding Word
/-- Binary word type (`List Bool`), shared across `BinaryMachine` and `CorePolyTimeFn`. -/
abbrev Word := List Bool
/-! ## Section 1: `Prop 13`, `Cor 16`, `Cor 21`, Inline Yap Quantifier Swap, `Thm 20`, and `S_2^P` Transfer -/
private theorem nat_log2_add_two_le_succ (n : Nat) : Nat.log2 (n + 2) ≤ Nat.log2 (n + 1) + 1 := by
  have h2 : 2 * (n + 1) < 2 ^ (Nat.log2 (n + 1) + 2) := by
    have := lt_two_pow_log2_succ (n + 1); rw [Nat.pow_succ]; omega
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (Nat.lt_of_le_of_lt
    (Nat.le_trans (two_pow_log2_le (m := n + 2) (by omega)) (by omega : n + 2 ≤ 2 * (n + 1))) h2); omega
private theorem plusTwo_pow_le (d m n : Nat) (h : m ≤ n) : (m + 2) ^ d ≤ 3 ^ d * (n + 1) ^ d := by
  rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) d
/-- Finite-prefix absorption for `InNPWithAdvice`: if `a n ≤ b n` for all `n ≥ N`, then `NP / a ⊆ NP / b`. -/
theorem inNPWithAdvice_of_eventually_le {a b : Nat → Nat} {N : Nat} (hle : ∀ n, N ≤ n → a n ≤ b n)
    {L : Word → Bool} (h : InNPWithAdvice a L) : InNPWithAdvice b L := by
  rcases h with ⟨V, cw, kw, adv, hV, hadv, hspec⟩
  let tbl : Word := encodeWordList ((List.range N).map adv); let adv' (n : Nat) : Word := if n < N then [] else adv n
  let V' : Word → Bool := fun z => let x := fstWord (fstWord z); let a := sndWord (fstWord z)
    V (pairWord (pairWord x (if x.length < N then lookupBMRowW (List.replicate x.length true) tbl else a)) (sndWord z))
  have hV' : InBM_P V' := (inBM_P_iff_corePolyTimeFn _).mpr (by
    have hx := core_fst_of core_fst
    have haEff := core_iteBool (core_lenLt hx (core_const (List.replicate N true)))
      (core_comp core_lookupBMRowW_pub (core_pair (core_toUnary hx) (core_const tbl))) (core_snd_of core_fst)
    exact (core_comp_pred ((inBM_P_iff_corePolyTimeFn V).mp hV) (core_pair (core_pair hx haEff) core_snd)).of_eq
      fun _ => by simp only [V', List.length_replicate, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord])
  refine ⟨V', cw, kw, adv', hV', fun n => by
      dsimp only [adv']; split_ifs with hn; · simp
      · exact Nat.le_trans (hadv n) (hle n (by omega)), fun x => by
    rw [hspec x]; refine exists_congr fun w => and_congr_right fun _ => ?_
    dsimp only [V', adv']; simp only [fstWord_pairWord, sndWord_pairWord]
    by_cases hn : x.length < N
    · simp only [hn, ↓reduceIte, tbl]; rw [lookupBMRowW_encodeWordList (by simp [hn])]; simp [hn]
    · simp [hn]⟩
/-- **BKM09 Proposition 13 (`bkm09_prop13_np_log_subset_nic_subset_np_poly`):**
Every language satisfies `NP / O(log n) ⊆ NIC[log, poly] ⊆ NP / poly`. -/
theorem bkm09_prop13_np_log_subset_nic_subset_np_poly (L : Word → Bool) :
    (InNPWithLogAdvice L → InNICLogPoly L) ∧ (InNICLogPoly L → InNPWithPolyAdvice L) :=
  ⟨fun ⟨c, hc⟩ =>
    let ⟨S, hSpb⟩ := (bkm09_thm17_output_advice_iff_inNPWithAdvice L _).mp (inNPWithAdvice_mono
      (fun n => Nat.mul_le_mul_left c (Nat.add_le_add_right (log2_mono (by omega : n + 1 ≤ n + 2)) 1)) hc)
    (bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly L).2.1.mp
      ⟨c, selectorAdvicePSOfOutput S, selectorAdvicePSOfOutput_polyBounded hSpb⟩,
   fun hnic =>
    let ⟨f, hfpb⟩ := (bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly L).1.mpr
      ((bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly L).2.1.mpr hnic)
    (bkm09_thm18_ps_poly_input_iff_output L).mp
      ⟨1, 0, ⟨f.trans, f.trans_fp, f.adv, fun n => by simpa using f.adv_len n, f.sound, f.complete⟩, hfpb⟩⟩
/-- **BKM09 Corollaries 16 & 21 (`bkm09_cor16_and_cor21_strict_hierarchy`):**
Strict inclusions `NP/log ⊊ NIC[log, poly] ⊊ NP/poly` and strict proof-system separations
`PS/1`-in `⊄` `PS/log`-out and `PS/poly`-out `⊄` `PS/log`-in. -/
theorem bkm09_cor16_and_cor21_strict_hierarchy :
    (∃ A : Word → Bool, InNICLogPoly A ∧ ¬InNPWithLogAdvice A) ∧
    (∃ B : Word → Bool, InNPWithPolyAdvice B ∧ ¬InNICLogPoly B) ∧
    (∃ A : Word → Bool, (∃ f : InputAdvicePS A (fun _ => 1), f.toSemantic.IsPolyBounded) ∧
      ¬∃ c : Nat, ∃ S : AdviceProofSystemFor A (fun n => c * (Nat.log2 (n + 1) + 1)), S.PolyBounded) ∧
    (∃ B : Word → Bool, (∃ ca da : Nat, ∃ S : AdviceProofSystemFor B (fun n => ca * (n + 1) ^ da), S.PolyBounded) ∧
      ¬∃ c : Nat, ∃ f : SelectorAdvicePS B (kLogBound c), f.toSemantic.IsPolyBounded) := by
  obtain ⟨A, hAnic, hAnp2⟩ := bkm09_thm15_1_not_nic_log_subset_np_poly_fixed 2
  have hAnotLog : ¬InNPWithLogAdvice A := fun ⟨c, hc⟩ => hAnp2 (inNPWithAdvice_of_eventually_le (N := 2 * c + 2)
    (fun n hn => by have := log2_le_self (n + 1); nlinarith) hc)
  obtain ⟨B, hBp, hBnotNic⟩ := bkm09_thm15_2_not_p_lin_subset_nic_log
  have hBpoly : InNPWithPolyAdvice B :=
    ⟨1, 1, inNPWithAdvice_mono (fun _ => by simp) (inPWithAdvice_implies_inNPWithAdvice hBp)⟩
  let h19A := bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly A
  exact ⟨⟨A, hAnic, hAnotLog⟩, ⟨B, hBpoly, hBnotNic⟩,
    ⟨A, h19A.1.mpr (h19A.2.1.mpr hAnic),
      fun ⟨c, hS⟩ => hAnotLog ⟨c, (bkm09_thm17_output_advice_iff_inNPWithAdvice A _).mpr hS⟩⟩,
    ⟨B, let ⟨ca, da, h⟩ := hBpoly; ⟨ca, da, (bkm09_thm17_output_advice_iff_inNPWithAdvice B _).mp h⟩,
      fun h => hBnotNic ((bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly B).2.1.mp h)⟩⟩
/-- **Inline Yap (1983) Bounded-Quantifier Swap (`bkm09_yap_quantifier_swap`):**
Swaps `∀ u ≤ B₁, ∃ v ≤ B₂, ∀ w ≤ B₃, Q x u v w` into `∃ a ≤ A(M), (∀ φ y, soundGate) ∧ (∀ u, ∃ v y, V ...)`
whenever the inner `coNP` condition reduces to fixed-length slice `M(|x|)` of `coSatWord ∈ NP / A`. -/
theorem bkm09_yap_quantifier_swap {B₁ B₂ B₃ M A W : Nat → Nat} {Q : Word → Word → Word → Word → Bool}
    {red : Word → Word} {V : Word → Bool} {adv : Nat → Word} (hadv : ∀ m, (adv m).length ≤ A m)
    (hV : ∀ φ : Word, coSatWord φ = true ↔
      ∃ y : Word, y.length ≤ W φ.length ∧ V (pairWord (pairWord φ (adv φ.length)) y) = true)
    (hredLen : ∀ x u v, u.length ≤ B₁ x.length → v.length ≤ B₂ x.length →
      (red (pairWord x (pairWord u v))).length = M x.length)
    (hredSpec : ∀ x u v, u.length ≤ B₁ x.length → v.length ≤ B₂ x.length →
      (coSatWord (red (pairWord x (pairWord u v))) = true ↔ ∀ w : Word, w.length ≤ B₃ x.length → Q x u v w = true))
    (x : Word) :
    (∀ u : Word, u.length ≤ B₁ x.length → ∃ v : Word, v.length ≤ B₂ x.length ∧
        ∀ w : Word, w.length ≤ B₃ x.length → Q x u v w = true) ↔
    (∃ a : Word, a.length ≤ A (M x.length) ∧
      (∀ φ y : Word, φ.length = M x.length → y.length ≤ W (M x.length) → V (pairWord (pairWord φ a) y) = true →
        ∀ α : Word, α.length ≤ φ.length → CookKrajicekKPTAdvice.evalFormulaOk φ α = false) ∧
      (∀ u : Word, u.length ≤ B₁ x.length → ∃ v y : Word, v.length ≤ B₂ x.length ∧ y.length ≤ W (M x.length) ∧
        V (pairWord (pairWord (red (pairWord x (pairWord u v))) a) y) = true)) := by
  have hco_iff : ∀ φ : Word, coSatWord φ = true ↔
      ∀ α : Word, α.length ≤ φ.length → CookKrajicekKPTAdvice.evalFormulaOk φ α = false := fun φ => by
    rw [coSatWord_eq_true_iff, Bool.eq_false_iff, Ne, CookKrajicekKPTAdvice.satWord_iff_exists_evalFormulaOk]
    exact ⟨fun hn α hα => Bool.eq_false_iff.mpr fun h => hn ⟨α, hα, h⟩,
      fun hall ⟨α, hα, hok⟩ => by rw [hall α hα] at hok; cases hok⟩
  exact ⟨fun hpi => ⟨adv (M x.length), hadv (M x.length), fun φ y hφl hyl hVy =>
        (hco_iff φ).mp ((hV φ).mpr ⟨y, by rwa [hφl], by rwa [hφl]⟩),
      fun u hu => let ⟨v, hv, hQ⟩ := hpi u hu; let hlen := hredLen x u v hu hv
        let ⟨y, hyl, hVy⟩ := (hV _).mp ((hredSpec x u v hu hv).mpr hQ)
        ⟨v, y, hv, by rwa [hlen] at hyl, by rwa [hlen] at hVy⟩⟩,
    fun ⟨a, _, hgate, hsim⟩ u hu => let ⟨v, y, hv, hyl, hVy⟩ := hsim u hu
      ⟨v, hv, (hredSpec x u v hu hv).mp ((hco_iff _).mpr (hgate _ y (hredLen x u v hu hv) hyl hVy))⟩⟩
/-- **BKM09 Theorem 20 & `S_2^P` Transfer (`bkm09_thm20_taut_ps_poly_collapse_sigma3_and_s2p`):**
Poly-bounded `PS/poly` for `TAUT` (input or output advice) implies `coNP ⊆ NP/poly` and collapses
`Σ_3^P = Π_3^P` (`YapThirdLevelCollapseCore`), paired with Cai's `SAT ∈ P/poly → PH = S_2^P ⊆ ZPP^{NP}`. -/
theorem bkm09_thm20_taut_ps_poly_collapse_sigma3_and_s2p :
    ((∃ ca da : Nat, ∃ f : InputAdvicePS coSatWord (fun n => ca * (n + 1) ^ da), f.toSemantic.IsPolyBounded) ↔
      (∃ ca da : Nat, ∃ S : AdviceProofSystem (fun n => ca * (n + 1) ^ da), S.PolyBounded)) ∧
    ((∃ ca da : Nat, ∃ f : InputAdvicePS coSatWord (fun n => ca * (n + 1) ^ da), f.toSemantic.IsPolyBounded) →
      (∀ L : Word → Bool, InBM_PiP 1 L → InNPWithPolyAdvice L) ∧ InCoNPPoly SATCertificate.satWord ∧
      (∀ L : Word → Bool, ClockedAlternationCore.InBM_Sigma3 L ↔ YapThirdLevelCollapseCore.InBM_Pi3 L)) ∧
    (ConstructiveKarpLipton.InPPoly SATCertificate.satWord →
      (∀ L : Cai01SymAltAndZPPNPCore.Lang, Cai01SymAltAndZPPNPCore.InPH L ↔ Cai01SymAltAndZPPNPCore.InSym2P L) ∧
      (∀ L : Cai01SymAltAndZPPNPCore.Lang, Cai01SymAltAndZPPNPCore.InPH L → Cai01SymAltAndZPPNPCore.InZPPNP L)) := by
  have h1 := bkm09_thm18_ps_poly_input_iff_output coSatWord
  exact ⟨h1.trans ⟨fun ⟨ca, da, h⟩ => ⟨ca, da, (bkm09_thm17_output_advice_iff_inNPWithAdvice _ _).mp h⟩,
      fun ⟨ca, da, h⟩ => ⟨ca, da, (bkm09_thm17_output_advice_iff_inNPWithAdvice _ _).mpr h⟩⟩, fun hps =>
    let hsat := (inCoNPWithPolyAdvice_iff_inCoNPPoly SATCertificate.satWord).mp (h1.mp hps)
    ⟨coSatWord_inNPWithPolyAdvice_implies_coNP (h1.mp hps), hsat,
      YapThirdLevelCollapseCore.satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3 hsat⟩,
    Cai01S2PInZPPNPAndKarpLiptonTheorem.inPPoly_satWord_implies_ph_eq_s2p_subset_zppnp⟩
/-! ## Section 2: `Thm 22` (`|y| ≤ |x|`), `Cor 23`, `[BKM09-E4]` `(2^(k+1) - 1)` `BH` Chain, `CK96`, & `Prop 25` -/
/-- **BKM09 Theorem 22 (`bkm09_thm22_conp_nic_log_iff_np_log`):**
For every `L ∈ coNP` (`InBM_PiP 1`), `L ∈ NP / O(log n)` iff `L ∈ NIC[log, poly]`, via explicit census of
descriptions inconsistent on strings `y` of length `|y| ≤ |x|`. -/
theorem bkm09_thm22_conp_nic_log_iff_np_log {L : Word → Bool} (hcoNP : InBM_PiP 1 L) :
    InNPWithLogAdvice L ↔ InNICLogPoly L := by
  refine ⟨(bkm09_prop13_np_log_subset_nic_subset_np_poly L).1, fun ⟨c, ct, dt, hnic⟩ => ?_⟩
  rcases (inBM_SigmaP_compl_iff_inBM_PiP 1 L).mpr hcoNP with ⟨degsN, RN, hRN, hspecN⟩; let dN := degsN 0
  let B (n : Nat) : Nat := (kLogWord c (List.replicate n true)).length
  have hB_eq : ∀ x : Word, (kLogWord c x).length = B x.length := fun _ => by simp [B]
  have hB_lo : ∀ n, kLogBound c n ≤ B n := fun n => by
    simpa [B] using (kLogWord_length_sandwich c (List.replicate n true)).1
  have hB_hi : ∀ n, B n ≤ kLogBound (2 * c) n := fun n => by
    simpa [B] using (kLogWord_length_sandwich c (List.replicate n true)).2
  let BadDesc (d : Word) (n : Nat) : Prop :=
    ∃ y w₁ w₂ : Word, y.length ≤ n ∧ w₁.length ≤ ct * (y.length + 1) ^ dt ∧
      evalNICDesc d (pairWord y w₁) (ct * (y.length + 1) ^ dt) = some true ∧
      w₂.length ≤ (y.length + 2) ^ dN ∧ RN (pairWord y w₂) = true
  let badList (n : Nat) : List Word :=
    (ConstructiveKarpLipton.wordsUpTo (B n)).filter (fun d => classicalDecide (BadDesc d n))
  let adv (n : Nat) : Word := natToBinMin (badList n).length
  have hbad_lt : ∀ n, (badList n).length < 2 ^ (kLogBound (2 * c) n + 1) := fun n => by
    have h1 := List.length_filter_le (fun d => classicalDecide (BadDesc d n)) (ConstructiveKarpLipton.wordsUpTo (B n))
    rw [wordsUpTo_length_eq (B n)] at h1; have := Nat.one_le_pow (B n + 1) 2 (by omega)
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.add_le_add_right (hB_hi n) 1); dsimp only [badList]; omega
  have hadv_len : ∀ n, (adv n).length ≤ (4 * c + 1) * (Nat.log2 (n + 1) + 1) := fun n => by
    have h1 := natToBinMin_length_le_of_lt_two_pow (hbad_lt n); have := nat_log2_add_two_le_succ n
    dsimp only [kLogBound] at h1; nlinarith
  let checkBad (x ent : Word) : Bool :=
    let d := fstWord ent; let ref := sndWord ent; let y := fstWord ref
    let w₁ := fstWord (sndWord ref); let w₂ := sndWord (sndWord ref)
    decide (d.length ≤ (kLogWord c x).length) && decide (y.length ≤ x.length) &&
      decide (w₁.length ≤ ct * (y.length + 1) ^ dt) &&
      (encodeOptBool (evalNICDesc d (pairWord y w₁) (ct * (y.length + 1) ^ dt)) == [true]) &&
      decide (w₂.length ≤ (y.length + 2) ^ dN) && RN (pairWord y w₂)
  let slot (j : Nat) (z : Word) : Word := getPackedSlot j (sndWord (fstWord (sndWord z)))
  let V : Word → Bool := fun z =>
    let x := fstWord (fstWord z); let mU := fstWord (fstWord (sndWord z))
    let dStar := fstWord (sndWord (sndWord z)); let wStar := sndWord (sndWord (sndWord z))
    decide (mU.length = wordToNat (sndWord (fstWord z))) &&
      ((List.range mU.length).all fun j => checkBad x (slot j z)) &&
      ((List.range mU.length).all fun j => (List.range j).all fun i => fstWord (slot i z) != fstWord (slot j z)) &&
      decide (dStar.length ≤ (kLogWord c x).length) &&
      ((List.range mU.length).all fun j => fstWord (slot j z) != dStar) &&
      decide (wStar.length ≤ ct * (x.length + 1) ^ dt) &&
      (encodeOptBool (evalNICDesc dStar (pairWord x wStar) (ct * (x.length + 1) ^ dt)) == [true])
  have hV : InBM_P V := (inBM_P_iff_corePolyTimeFn _).mpr (by
    have hx := core_fst_of core_fst; have hmU := core_fst_of (core_fst_of core_snd)
    have hdS := core_fst_of (core_snd_of core_snd); have hwS := core_snd_of (core_snd_of core_snd)
    have hE1 := core_snd_of (core_fst_of (core_snd_of core_fst))
    have hBadBody : CorePolyTimeFn (fun p =>
        [checkBad (fstWord (fstWord (fstWord p))) (slot (sndWord p).length (fstWord p))]) := by
      have hx' := core_fst_of (core_fst_of core_fst); have he' := core_getPackedSlot core_snd hE1
      have hd' := core_fst_of he'; have hr' := core_snd_of he'; have hy' := core_fst_of hr'
      have hw1' := core_fst_of (core_snd_of hr'); have hw2' := core_snd_of (core_snd_of hr')
      have htY := BogdanovTrevisanAMDerandCore.core_polyUnary ct dt hy'
      have hev' := core_evalBMCodeDecision_of_budget (core_fst_of hd')
        (core_pair (core_snd_of hd') (core_pair hy' hw1')) htY
      exact (core_andBool (core_andBool (core_andBool (core_andBool (core_andBool
        (core_lenLe hd' (core_comp (core_kLogWord c) hx')) (core_lenLe hy' hx')) (core_lenLe hw1' htY))
        (core_eq hev' (core_const [true]))) (core_lenLe hw2' (core_polyPlusTwoUnary hy' dN)))
        (core_comp_pred ((inBM_P_iff_corePolyTimeFn RN).mp hRN) (core_pair hy' hw2'))).of_eq fun _ => by
          simp only [checkBad, slot, evalNICDesc, List.length_replicate]
    have hDistIn : CorePolyTimeFn (fun q => [(List.range (sndWord q).length).all fun i =>
        fstWord (slot i (fstWord q)) != fstWord (slot (sndWord q).length (fstWord q))]) :=
      let hE := core_snd_of (core_fst_of (core_snd_of (core_fst_of core_fst)))
      core_boundedAll (P := fun q i => fstWord (slot i (fstWord q)) != fstWord (slot (sndWord q).length (fstWord q)))
        core_snd ((core_notBool (core_eq (core_fst_of (core_getPackedSlot core_snd hE))
          (core_fst_of (core_getPackedSlot (core_snd_of core_fst) hE)))).of_eq fun _ => by simp only [slot, bne])
    have hNeStar : CorePolyTimeFn (fun p =>
        [fstWord (slot (sndWord p).length (fstWord p)) != fstWord (sndWord (sndWord (fstWord p)))]) :=
      (core_notBool (core_eq (core_fst_of (core_getPackedSlot core_snd hE1))
        (core_fst_of (core_snd_of (core_snd_of core_fst))))).of_eq fun _ => by simp only [slot, bne]
    have htX := BogdanovTrevisanAMDerandCore.core_polyUnary ct dt hx
    have hevS := core_evalBMCodeDecision_of_budget (core_fst_of hdS)
      (core_pair (core_snd_of hdS) (core_pair hx hwS)) htX
    exact (core_andBool (core_andBool (core_andBool (core_andBool (core_andBool (core_andBool
      (core_comp_pred core_lenEqWordToNat (core_pair hmU (core_snd_of core_fst)))
      (core_boundedAll (P := fun z j => checkBad (fstWord (fstWord z)) (slot j z)) hmU hBadBody))
      (core_boundedAll (P := fun z j =>
        (List.range j).all fun i => fstWord (slot i z) != fstWord (slot j z)) hmU hDistIn))
      (core_lenLe hdS (core_comp (core_kLogWord c) hx)))
      (core_boundedAll (P := fun z j => fstWord (slot j z) != fstWord (sndWord (sndWord z))) hmU hNeStar))
      (core_lenLe hwS htX)) (core_eq hevS (core_const [true]))).of_eq fun _ => by
        simp only [V, slot, evalNICDesc, List.length_replicate, fstWord_pairWord, sndWord_pairWord])
  let cM := 2 * 4 ^ (2 * c); let dM := 2 * c
  let cE := 2 * (3 * (2 * c)) + (2 * 1 + (2 * ct + 3 ^ dN + 1) + 1) + 1; let dE := max 1 (max 1 (max dt dN))
  let cP := cM * (2 * cE + 1); let dP := dM + dE
  let cW := 2 * (2 * cM + cP + 1) + (2 * (3 * (2 * c)) + ct + 1) + 1; let dW := max (max dM dP) (max 1 dt)
  refine ⟨4 * c + 1, V, cW, dW, adv, hV, hadv_len, fun x => ⟨fun hLx => ?_, fun ⟨wit, _, hVw⟩ => ?_⟩⟩
  · let n := x.length; let bl := badList n; let m := bl.length
    have hm_le := Nat.le_trans (Nat.le_of_lt (hbad_lt n)) (two_pow_kLogBound_succ_le (2 * c) n)
    obtain ⟨dStar, hdSl, hcons, hacc⟩ := hnic x; obtain ⟨wStar, hwSl, hevS⟩ := hacc hLx
    have hEntEx : ∀ j < m, ∃ ent : Word, ent.length ≤ cE * (n + 1) ^ dE ∧
        fstWord ent = bl.getD j [] ∧ checkBad x ent = true := fun j hj => by
      have hmem := List.mem_filter.mp (List.getElem_mem hj)
      obtain ⟨y, w₁, w₂, hyl, hw1l, hev1, hw2l, hRN2⟩ := (classicalDecide_eq_true_iff _).mp hmem.2
      have hdl : bl[j].length ≤ (kLogWord c x).length := by
        rw [hB_eq]; exact (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mp hmem.1
      have hdl' := Nat.le_trans ((ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mp hmem.1)
        (Nat.le_trans (hB_hi n) (kLogBound_le_lin (2 * c) n))
      have hw1n := Nat.le_trans hw1l (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega : y.length + 1 ≤ n + 1) dt))
      exact ⟨pairWord bl[j] (pairWord y (pairWord w₁ w₂)), pairWord_poly_bound hdl'
        (pairWord_poly_bound (by simp; omega : y.length ≤ 1 * (n + 1) ^ 1)
          (pairWord_poly_bound hw1n (Nat.le_trans hw2l (plusTwo_pow_le dN _ n hyl)))),
        by rw [fstWord_pairWord, List.getD_eq_getElem _ _ hj], by
          simp only [checkBad, n, fstWord_pairWord, sndWord_pairWord, hdl, hyl, hw1l, hev1, hw2l, hRN2,
            encodeOptBool, decide_true, beq_self_eq_true, Bool.and_self]⟩
    obtain ⟨ents, hents_len, hents_spec⟩ := ConstructiveKarpLipton.finite_choice_list m fun j hj => hEntEx j hj
    let entsP := packWordList ents; let wit := pairWord (pairWord (List.replicate m true) entsP) (pairWord dStar wStar)
    have hentsP_len : entsP.length ≤ cP * (n + 1) ^ dP := by
      have h1 := packWordList_length_le (cE * (n + 1) ^ dE) ents fun r hr =>
        let ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hr; hje ▸ (hents_spec j hj).1
      have := Nat.one_le_pow dE (n + 1) (Nat.succ_pos _)
      calc entsP.length ≤ (cM * (n + 1) ^ dM) * ((2 * cE + 1) * (n + 1) ^ dE) :=
            Nat.le_trans (by simpa [hents_len] using h1) (Nat.mul_le_mul hm_le (by nlinarith))
        _ = cP * (n + 1) ^ dP := by dsimp only [cP, dP]; rw [Nat.pow_add]; ring
    have hdS_lin := Nat.le_trans hdSl (Nat.le_trans (Nat.le_trans (hB_lo n) (hB_hi n)) (kLogBound_le_lin (2 * c) n))
    have hgetFst : ∀ j (hj : j < m), fstWord (getPackedSlot j entsP) = bl[j] := fun j hj => by
      rw [getPackedSlot_packWordList ents j (by omega), (hents_spec j (by omega)).2.1, List.getD_eq_getElem bl [] hj]
    refine ⟨wit, pairWord_poly_bound (pairWord_poly_bound (by simpa using hm_le) hentsP_len)
        (pairWord_poly_bound hdS_lin hwSl), ?_⟩
    simp only [V, slot, wit, adv, fstWord_pairWord, sndWord_pairWord, List.length_replicate, wordToNat_natToBinMin,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, bne_iff_ne, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨rfl, fun j hj => by
        rw [getPackedSlot_packWordList ents j (by omega)]; exact (hents_spec j (by omega)).2.2⟩,
      fun j hj i hi => by
        rw [hgetFst i (by omega), hgetFst j hj]; intro heq
        have := (List.Nodup.getElem_inj_iff ((wordsUpTo_nodup (B n)).filter _)).mp heq; omega⟩,
      Nat.le_trans hdSl (by rw [hB_eq]; exact hB_lo n)⟩, fun j hj => ?_⟩, hwSl⟩, by simp [hevS, encodeOptBool]⟩
    rw [hgetFst j hj]; intro heq
    obtain ⟨y, w₁, w₂, _, hw1l, hev1, hw2l, hRN2⟩ :=
      (classicalDecide_eq_true_iff _).mp (List.mem_filter.mp (heq ▸ List.getElem_mem hj : dStar ∈ badList n)).2
    have hnotL : (!L y) = true := (hspecN y).mpr (by dsimp only [altQuantSat]; exact ⟨w₂, hw2l, hRN2⟩)
    rw [hcons y ⟨w₁, hw1l, hev1⟩] at hnotL; cases hnotL
  · simp only [V, slot, adv, fstWord_pairWord, sndWord_pairWord, wordToNat_natToBinMin, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, bne_iff_ne, beq_iff_eq] at hVw
    rcases hVw with ⟨⟨⟨⟨⟨⟨hmEq, hAllBad⟩, hAllDist⟩, hdSl⟩, hNeStar⟩, hwSl⟩, hevS⟩
    let ds := (List.range (badList x.length).length).map fun j => fstWord (getPackedSlot j (sndWord (fstWord wit)))
    have hds_nd : ds.Nodup := List.nodup_iff_injective_getElem.mpr fun a b heq => by
      rcases a with ⟨i, hi⟩; rcases b with ⟨j, hj⟩
      have hi' : i < (badList x.length).length := by simpa [ds] using hi
      have hj' : j < (badList x.length).length := by simpa [ds] using hj
      simp only [ds, List.getElem_map, List.getElem_range] at heq; ext; by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hAllDist j (by omega) i hlt heq
      · exact hAllDist i (by omega) j hgt heq.symm
    have hds_sub : ∀ d ∈ ds, d ∈ badList x.length := fun d hd => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd; rw [List.mem_range] at hj
      have hb := hAllBad j (by omega); simp only [checkBad, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      exact List.mem_filter.mpr
        ⟨(ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr (by rw [← hB_eq]; exact hb.1.1.1.1.1),
         (classicalDecide_eq_true_iff _).mpr
           ⟨_, _, _, hb.1.1.1.1.2, hb.1.1.1.2, encodeOptBool_inj hb.1.1.2, hb.1.2, hb.2⟩⟩
    have hStar_not_bad : fstWord (sndWord wit) ∉ badList x.length := fun hmem =>
      let ⟨j, hj, heq⟩ := List.mem_map.mp
        ((list_mem_iff_of_nodup_subset_eq_len hds_nd hds_sub (by simp [ds]) _).mpr hmem)
      hNeStar j (by rw [List.mem_range] at hj; omega) heq
    by_contra hLxF
    have hnotL : (!L x) = true := by cases h : L x <;> [rfl; exact absurd h hLxF]
    obtain ⟨w₂, hw2l, hRN2⟩ := (hspecN x).mp hnotL; dsimp only [altQuantSat] at hRN2
    exact hStar_not_bad (List.mem_filter.mpr
      ⟨(ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr (by rw [← hB_eq]; exact hdSl),
       (classicalDecide_eq_true_iff _).mpr ⟨x, sndWord (sndWord wit), w₂, Nat.le_refl _, hwSl,
         encodeOptBool_inj hevS, hw2l, hRN2⟩⟩)
/-- **BKM09 Corollary 23 (`bkm09_cor23_taut_ps_log_input_iff_output`):**
For `TAUT` (`coSatWord`), poly-bounded `PS/1`-in ↔ `PS/log`-in ↔ `NIC[log, poly]` ↔ `NP/log` ↔ `PS/log`-out. -/
theorem bkm09_cor23_taut_ps_log_input_iff_output :
    ((∃ f : InputAdvicePS coSatWord (fun _ => 1), f.toSemantic.IsPolyBounded) ↔
      (∃ c : Nat, ∃ f : SelectorAdvicePS coSatWord (kLogBound c), f.toSemantic.IsPolyBounded)) ∧
    ((∃ c : Nat, ∃ f : SelectorAdvicePS coSatWord (kLogBound c), f.toSemantic.IsPolyBounded) ↔ InNICLogPoly coSatWord) ∧
    (InNICLogPoly coSatWord ↔ InNPWithLogAdvice coSatWord) ∧
    (InNPWithLogAdvice coSatWord ↔
      ∃ c : Nat, ∃ S : AdviceProofSystem (fun n => c * (Nat.log2 (n + 1) + 1)), S.PolyBounded) := by
  have h19 := bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly coSatWord
  exact ⟨h19.1, h19.2.1, (bkm09_thm22_conp_nic_log_iff_np_log
      ((inBM_PiP_compl_iff_inBM_SigmaP 1 _).mpr ((inBM_SigmaP1_iff_inNP _).mpr inNP_satWord))).symm,
    ⟨fun ⟨c, h⟩ => ⟨c, (bkm09_thm17_output_advice_iff_inNPWithAdvice _ _).mp h⟩,
     fun ⟨c, h⟩ => ⟨c, (bkm09_thm17_output_advice_iff_inNPWithAdvice _ _).mpr h⟩⟩⟩
private def sublistsOfLen {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]] | _ + 1, [] => [] | t + 1, a :: xs => (sublistsOfLen t xs).map (a :: ·) ++ sublistsOfLen (t + 1) xs
private theorem mem_sublistsOfLen_iff {α : Type} :
    ∀ {t : Nat} {l s : List α}, s ∈ sublistsOfLen t l ↔ s.Sublist l ∧ s.length = t
  | 0, l, _ => by
      simp only [sublistsOfLen, List.mem_singleton, List.length_eq_zero_iff]; exact ⟨by rintro rfl; simp, (·.2)⟩
  | _ + 1, [], _ => by simp only [sublistsOfLen, List.not_mem_nil, false_iff, not_and]; intro h; cases h; simp
  | t + 1, a :: xs, s => by
      simp only [sublistsOfLen, List.mem_append, List.mem_map, mem_sublistsOfLen_iff]
      exact ⟨fun h => h.elim (fun ⟨_, ⟨hs', hl'⟩, he⟩ => he ▸ ⟨hs'.cons_cons a, by simp [hl']⟩)
          (fun ⟨hs, hl⟩ => ⟨hs.cons a, hl⟩),
        fun ⟨hsub, hlen⟩ => match hsub with
          | .cons _ hs => Or.inr ⟨hs, hlen⟩ | .cons_cons _ hs => Or.inl ⟨_, ⟨hs, by simp at hlen; omega⟩, rfl⟩⟩
private theorem filter_sublist {α : Type} (p : α → Bool) : ∀ l : List α, (l.filter p).Sublist l
  | [] => .slnil | a :: xs => by
      simp only [List.filter_cons]; cases p a <;>
        [exact (filter_sublist p xs).cons a; exact (filter_sublist p xs).cons_cons a]
/-- **`[BKM09-E4]` Unconditional `(2 ^ (k + 1) - 1)`-Level Nested `NP` Boolean-Hierarchy Chain:**
Every `L ∈ coNP` with exact `k`-bit `NP` advice (`∀ n, |(adv n)| = k`) lies unconditionally in
`InBM_BHLevel (2 ^ (k + 1) - 1)` (`k = 1 → BH_3`, `k = 2 → BH_7`) and `InBM_PNPLog` (`P^{NP[log n]}`). -/
theorem bkm09_e4_const_advice_conp_in_bh_chain {k : Nat} {L : Word → Bool} (hcoNP : InBM_PiP 1 L)
    (V : Word → Bool) (cw kw : Nat) (adv : Nat → Word) (hV : InBM_P V) (hadv : ∀ n, (adv n).length = k)
    (hspec : ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧
      V (pairWord (pairWord x (adv x.length)) w) = true) :
    InBM_BHLevel (2 ^ (k + 1) - 1) L ∧ InBM_BH L ∧ InBM_PNPLog L := by
  rcases (inBM_SigmaP_compl_iff_inBM_PiP 1 L).mpr hcoNP with ⟨degsN, RN, hRN, hspecN⟩; let dN := degsN 0
  let pool := ConstructiveKarpLipton.wordsOfLen k
  have hpool_nd : pool.Nodup := ConstructiveKarpLipton.wordsOfLen_nodup k
  have hpool_len : pool.length = 2 ^ k := ConstructiveKarpLipton.wordsOfLen_length k
  let isBad (a x : Word) : Bool := classicalDecide (∃ y w₁ w₂ : Word, y.length = x.length ∧
    w₁.length ≤ cw * (x.length + 1) ^ kw ∧ V (pairWord (pairWord y a) w₁) = true ∧
    w₂.length ≤ (x.length + 2) ^ dN ∧ RN (pairWord y w₂) = true)
  let accWith (a x : Word) : Bool := classicalDecide (∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧
    V (pairWord (pairWord x a) w) = true)
  have hisBad_NP : ∀ a : Word, InBM_SigmaP 1 (isBad a) := fun a => by
    let RB : Word → Bool := fun z =>
      let x := fstWord z; let q := sndWord z; let y := fstWord q
      let w₁ := fstWord (sndWord q); let w₂ := sndWord (sndWord q)
      decide (y.length = x.length) && decide (w₁.length ≤ cw * (x.length + 1) ^ kw) &&
        V (pairWord (pairWord y a) w₁) && decide (w₂.length ≤ (x.length + 2) ^ dN) && RN (pairWord y w₂)
    have hRB : InBM_P RB := (inBM_P_iff_corePolyTimeFn _).mpr (by
      have hy := core_fst_of core_snd; have hw1 := core_fst_of (core_snd_of core_snd)
      have hw2 := core_snd_of (core_snd_of core_snd)
      exact (core_andBool (core_andBool (core_andBool (core_andBool (core_lenEq hy core_fst)
        (core_lenLe hw1 (BogdanovTrevisanAMDerandCore.core_polyUnary cw kw core_fst)))
        (core_comp_pred ((inBM_P_iff_corePolyTimeFn V).mp hV) (core_pair (core_pair hy (core_const a)) hw1)))
        (core_lenLe hw2 (core_polyPlusTwoUnary core_fst dN)))
        (core_comp_pred ((inBM_P_iff_corePolyTimeFn RN).mp hRN) (core_pair hy hw2))).of_eq fun _ => by
          simp only [RB, List.length_replicate])
    refine ⟨fun _ => (2 * 1 + (2 * cw + 3 ^ dN + 1) + 1) + max 1 (max kw dN), RB, hRB, fun x => by
      dsimp only [altQuantSat]
      simp only [isBad, classicalDecide_eq_true_iff, RB, fstWord_pairWord, sndWord_pairWord,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨y, w₁, w₂, hyl, hw1l, hV1, hw2l, hR2⟩ => ⟨pairWord y (pairWord w₁ w₂),
          Nat.le_trans (pairWord_poly_bound (show y.length ≤ 1 * (x.length + 1) ^ 1 by simp [hyl])
            (pairWord_poly_bound hw1l (Nat.le_trans hw2l (plusTwo_pow_le dN _ _ (Nat.le_refl _)))))
            (coeff_pow_le_plus_two _ _ _),
          by simp only [fstWord_pairWord, sndWord_pairWord]; exact ⟨⟨⟨⟨hyl, hw1l⟩, hV1⟩, hw2l⟩, hR2⟩⟩,
        fun ⟨_, _, h⟩ => ⟨_, _, _, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩⟩
  have haccWith_NP : ∀ a : Word, InBM_SigmaP 1 (accWith a) := fun a => by
    let RA : Word → Bool := fun z => decide ((sndWord z).length ≤ cw * ((fstWord z).length + 1) ^ kw) &&
      V (pairWord (pairWord (fstWord z) a) (sndWord z))
    have hRA : InBM_P RA := (inBM_P_iff_corePolyTimeFn _).mpr ((core_andBool
      (core_lenLe core_snd (BogdanovTrevisanAMDerandCore.core_polyUnary cw kw core_fst))
      (core_comp_pred ((inBM_P_iff_corePolyTimeFn V).mp hV)
        (core_pair (core_pair core_fst (core_const a)) core_snd))).of_eq fun _ => by
          simp only [RA, List.length_replicate])
    refine ⟨fun _ => cw + kw, RA, hRA, fun x => by
      dsimp only [altQuantSat]
      simp only [accWith, classicalDecide_eq_true_iff, RA, fstWord_pairWord, sndWord_pairWord,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨w, hwl, hVw⟩ => ⟨w, Nat.le_trans hwl (coeff_pow_le_plus_two cw kw x.length), hwl, hVw⟩,
        fun ⟨w, _, hwl, hVw⟩ => ⟨w, hwl, hVw⟩⟩⟩
  let G (t : Nat) (x : Word) : Bool := (sublistsOfLen t pool).any fun S => S.all fun a => isBad a x
  let Acc (t : Nat) (x : Word) : Bool := (sublistsOfLen t pool).any fun S =>
    (S.all fun a => isBad a x) && ((pool.filter fun a => decide (a ∉ S)).any fun a => accWith a x)
  have hG_NP : ∀ t ≤ 2 ^ k - 1, InBM_SigmaP 1 (G t) := fun _ _ =>
    inBM_SigmaP1_list_any _ _ fun S _ => inBM_SigmaP1_list_all S _ fun a _ => hisBad_NP a
  have hAcc_NP : ∀ t ≤ 2 ^ k - 1, InBM_SigmaP 1 (Acc t) := fun _ _ =>
    inBM_SigmaP1_list_any _ _ fun S _ => by
      have h1 := inBM_SigmaP1_list_all S _ fun a _ => hisBad_NP a
      have h2 := inBM_SigmaP1_list_any (pool.filter fun a => decide (a ∉ S)) _ fun a _ => haccWith_NP a
      have h3 := inBM_SigmaP1_list_all [true, false] (fun b x => if b then S.all (fun a => isBad a x)
        else (pool.filter fun a => decide (a ∉ S)).any (fun a => accWith a x)) (fun b _ => by cases b <;> assumption)
      exact (show (fun x => [true, false].all fun b => if b then S.all (fun a => isBad a x)
          else (pool.filter fun a => decide (a ∉ S)).any (fun a => accWith a x)) =
        (fun x => (S.all fun a => isBad a x) && ((pool.filter fun a => decide (a ∉ S)).any fun a => accWith a x)) from
        funext fun _ => by simp) ▸ h3
  have hchain := inBM_BHLevel_nestedBHChain Acc G (2 ^ k - 1) hAcc_NP hG_NP
  rw [show 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 by
    have := Nat.one_le_pow k 2 (by omega); rw [Nat.pow_succ]; omega] at hchain
  have hEqL : ∀ x : Word, L x = nestedBHChain Acc G (2 ^ k - 1) x := fun x => by
    let bad := pool.filter fun a => isBad a x
    have hadv_mem : adv x.length ∈ pool := (ConstructiveKarpLipton.mem_wordsOfLen_iff k _).mpr (hadv x.length)
    have hadv_good : isBad (adv x.length) x = false := Bool.eq_false_iff.mpr fun hb => by
      obtain ⟨y, w₁, w₂, hyl, hw1l, hV1, hw2l, hR2⟩ := (classicalDecide_eq_true_iff _).mp hb
      have hny : (!L y) = true := (hspecN y).mpr (by dsimp only [altQuantSat]; exact ⟨w₂, by rwa [hyl], hR2⟩)
      rw [(hspec y).mpr ⟨w₁, by rwa [hyl], by rwa [hyl]⟩] at hny; cases hny
    have hbad_le : bad.length ≤ 2 ^ k - 1 := by
      have hlt : bad.length < pool.length := by
        by_contra hge
        have hm := (list_mem_iff_of_nodup_subset_eq_len (hpool_nd.filter _) (fun _ h => (List.mem_filter.mp h).1)
          (Nat.le_of_not_lt hge) (adv x.length)).mpr hadv_mem
        have := (List.mem_filter.mp hm).2; rw [hadv_good] at this; cases this
      omega
    have hnoBig : ∀ t, bad.length < t → ∀ S ∈ sublistsOfLen t pool, ¬(∀ a ∈ S, isBad a x = true) :=
      fun _ hlt S hSm hall => by
        obtain ⟨hsub, hlen⟩ := mem_sublistsOfLen_iff.mp hSm
        have := list_nodup_length_le_of_subset (hpool_nd.sublist hsub) (l₂ := bad) fun a ha =>
          List.mem_filter.mpr ⟨hsub.subset ha, hall a ha⟩; omega
    rw [nestedBHChain_eval_at_max Acc G x (2 ^ k - 1) bad.length hbad_le
      (fun t _ htl => by
        simp only [G, List.any_eq_true, mem_sublistsOfLen_iff, List.all_eq_true]
        exact ⟨bad.take t, ⟨(List.take_sublist t bad).trans (filter_sublist _ pool), by simp [Nat.min_eq_left htl]⟩,
          fun a ha => (List.mem_filter.mp (List.mem_of_mem_take ha)).2⟩)
      (fun t hlt _ => Bool.eq_false_iff.mpr fun hGt => by
        simp only [G, List.any_eq_true, List.all_eq_true] at hGt; exact let ⟨S, hSm, h⟩ := hGt; hnoBig t hlt S hSm h)
      (fun t hlt _ => Bool.eq_false_iff.mpr fun hAt => by
        simp only [Acc, List.any_eq_true, Bool.and_eq_true, List.all_eq_true] at hAt
        exact let ⟨S, hSm, h, _⟩ := hAt; hnoBig t hlt S hSm h)]
    apply Bool.eq_iff_iff.mpr
    simp only [Acc, List.any_eq_true, Bool.and_eq_true, mem_sublistsOfLen_iff, List.all_eq_true, List.mem_filter,
      decide_eq_true_eq]
    refine ⟨fun hLx => ⟨bad, ⟨filter_sublist _ pool, rfl⟩, fun a ha => (List.mem_filter.mp ha).2, adv x.length,
        ⟨hadv_mem, fun hmem => by have := (List.mem_filter.mp hmem).2; rw [hadv_good] at this; cases this⟩,
        (classicalDecide_eq_true_iff _).mpr ((hspec x).mp hLx)⟩,
      fun ⟨S, ⟨hsub, hlen⟩, hall, aStar, ⟨haP, haNotS⟩, haccA⟩ => ?_⟩
    have hS_eq := list_mem_iff_of_nodup_subset_eq_len (hpool_nd.sublist hsub)
      (fun a ha => List.mem_filter.mpr ⟨hsub.subset ha, hall a ha⟩) (Nat.le_of_eq hlen.symm)
    obtain ⟨w₁, hw1l, hV1⟩ := (classicalDecide_eq_true_iff _).mp haccA; by_contra hLxF
    have hnx : (!L x) = true := by cases h : L x <;> [rfl; exact absurd h hLxF]
    obtain ⟨w₂, hw2l, hR2⟩ := (hspecN x).mp hnx; dsimp only [altQuantSat] at hR2
    exact haNotS ((hS_eq aStar).mpr (List.mem_filter.mpr ⟨haP,
      (classicalDecide_eq_true_iff _).mpr ⟨x, w₁, w₂, rfl, hw1l, hV1, hw2l, hR2⟩⟩))
  let hBHk := inBM_BHLevel_congr (fun x => (hEqL x).symm) hchain
  exact ⟨hBHk, ⟨_, hBHk⟩, inBM_BH_subset_inBM_PNPLog ⟨_, hBHk⟩⟩
/-- **`[BKM09-E4]` `CK96` Boolean-Hierarchy & `PH ⊆ P^{Σ_2^P[O(log n)]}` Bridge:**
Wires `CK96.inBHNested_imp_inBH`, `CK96.ck96_bh_np_in_bounded_log_queries`,
`CK96.ck96_bh_sigma2_in_log_queries_and_sigma3_pi3`, and `CK96.Atlas.ck96_karp_lipton_bridge`. -/
theorem bkm09_e4_ck96_bh_and_ph_log_query_bridge :
    (∀ {k : Nat}, 1 ≤ k → ∀ {L : CK96.Lang}, CK96.InBHNested CK96.InNP k L →
      CK96.InPBoundedQuery CK96.InNP (Nat.clog 2 (k + 1)) L) ∧
    (∀ {k : Nat}, 1 ≤ k → ∀ {L : CK96.Lang}, CK96.InBH (CK96.InSigmaP 2) k L →
      CK96.InPBoundedQuery (CK96.InSigmaP 2) (Nat.clog 2 (k + 1)) L ∧ CK96.InDeltaP 3 L ∧
        CK96.InSigmaP 3 L ∧ CK96.InPiP 3 L) ∧
    (∀ {k : Nat}, 1 ≤ k → (∀ L : CK96.Lang, CK96.InCoBH CK96.InNP k L → CK96.InBH CK96.InNP k L) →
      (∀ L : CK96.Lang, CK96.InPH L ↔ CK96.InBH (CK96.InSigmaP 2) (2 * k - 1) L) ∧
      (∀ L : CK96.Lang, CK96.InPH L → CK96.InPBoundedQuery (CK96.InSigmaP 2) (Nat.clog 2 (2 * k)) L) ∧
      (∀ L : CK96.Lang, CK96.InPH L → CK96.InDeltaP 3 L)) :=
  ⟨fun {_} hk {_} h => CK96.ck96_bh_np_in_bounded_log_queries hk (CK96.inBHNested_imp_inBH hk h),
   fun {_} hk {_} h => CK96.ck96_bh_sigma2_in_log_queries_and_sigma3_pi3 hk h,
   fun {_} hk h => let hkl := CK96.Atlas.ck96_karp_lipton_bridge.2.2 hk h; ⟨hkl.2.1, hkl.2.2.1, hkl.2.2.2⟩⟩
/-- **BKM09 Proposition 25 (`bkm09_prop25_conditional_bcf03_collapse`):**
Parameterized by `[BCF03]` (`∀ k ≥ 1, coNP ⊆ NP/k ↔ PH ⊆ BH_{2^k}`): if `TAUT ∈ PS/1`-in implies
`TAUT ∈ PS/1`-out, then any collapse `PH ⊆ BH_m` already collapses `PH` to `D^p = BH_2`. -/
theorem bkm09_prop25_conditional_bcf03_collapse
    (hBCF03 : ∀ k : Nat, 1 ≤ k →
      ((∀ L : Word → Bool, InBM_PiP 1 L → InNPWithAdvice (fun _ => k) L) ↔
       (∀ L : Word → Bool, InBM_PH L → InBM_BHLevel (2 ^ k) L)))
    (hElim : (∃ f : InputAdvicePS coSatWord (fun _ => 1), f.toSemantic.IsPolyBounded) →
      (∃ S : AdviceProofSystem (fun _ => 1), S.PolyBounded)) :
    (∃ m : Nat, ∀ L : Word → Bool, InBM_PH L → InBM_BHLevel m L) →
      ∀ L : Word → Bool, InBM_PH L → InBM_BHLevel 2 L := by
  rintro ⟨m, hm⟩
  have hcoNP_k := (hBCF03 (m + 1) (by omega)).mpr fun L hL =>
    inBM_BHLevel_mono (Nat.le_trans (Nat.le_succ m) (Nat.le_of_lt (Nat.lt_two_pow_self (n := m + 1)))) (hm L hL)
  have hlog : InNPWithLogAdvice coSatWord := ⟨m + 1, inNPWithAdvice_mono
    (fun _ => Nat.le_mul_of_pos_right (m + 1) (Nat.succ_pos _))
    (hcoNP_k _ ((inBM_PiP_compl_iff_inBM_SigmaP 1 _).mpr ((inBM_SigmaP1_iff_inNP _).mpr inNP_satWord)))⟩
  have hnp1 := (bkm09_thm17_output_advice_iff_inNPWithAdvice _ _).mpr (hElim
    (bkm09_cor23_taut_ps_log_input_iff_output.1.mpr (bkm09_cor23_taut_ps_log_input_iff_output.2.1.mpr
      (bkm09_cor23_taut_ps_log_input_iff_output.2.2.1.mpr hlog))))
  simpa using (hBCF03 1 (Nat.le_refl 1)).mp fun L hL =>
    let ⟨_, _, _, hΦ, hLen, hRed⟩ := inBM_PiP1_uniform_reduces_coSatWord hL
    inNPWithAdvice_of_uniform_reduces hΦ hLen hRed hnp1
/-! ## Section 3: `DisjNP/k`, `DisjCoNP/k`, `TFNP/k`, Canonical Reflection Pairs, and `TFNPGrandAtlas` Bridge -/
/-- Disjoint pair `(A, B)` of binary languages (`A ∩ B = ∅`). -/
structure DisjPair where
  A : Word → Bool
  B : Word → Bool
  disj : ∀ x : Word, ¬(A x = true ∧ B x = true)
/-- Disjoint `NP` pair (`A, B ∈ NP`). -/
def InDisjNP (P : DisjPair) : Prop := InBM_SigmaP 1 P.A ∧ InBM_SigmaP 1 P.B
/-- Disjoint `coNP` pair (`A, B ∈ coNP`). -/
def InDisjCoNP (P : DisjPair) : Prop := InBM_PiP 1 P.A ∧ InBM_PiP 1 P.B
/-- `P / k(n)`-separability of a disjoint pair `(A, B)`: separator `S ∈ P / k` with `A ⊆ S` and `B ⊆ ¬S`. -/
def SeparableInPWithAdvice (k : Nat → Nat) (P : DisjPair) : Prop :=
  ∃ S : Word → Bool, InPWithAdvice k S ∧ (∀ x : Word, P.A x = true → S x = true) ∧
    (∀ x : Word, P.B x = true → S x = false)
/-- Total `NP` search problem (`TFNP`) over clocked `BinaryMachine`s. -/
structure TFNPSearchProblem where
  R : Word → Bool
  R_inP : InBM_P R
  cw : Nat
  kw : Nat
  total : ∀ x : Word, ∃ y : Word, y.length ≤ cw * (x.length + 1) ^ kw ∧ R (pairWord x y) = true
/-- `FP / k(n)`-solvability of a `TFNPSearchProblem`. -/
def SolvableInFPWithAdvice (k : Nat → Nat) (T : TFNPSearchProblem) : Prop :=
  ∃ (f : Word → Word) (adv : Nat → Word), CorePolyTimeFn f ∧ (∀ n, (adv n).length ≤ k n) ∧
    ∀ x : Word, let y := f (pairWord x (adv x.length))
      y.length ≤ T.cw * (x.length + 1) ^ T.kw ∧ T.R (pairWord x y) = true
/-- Canonical `DisjNP` reflection pair `(SAT, Prov_V(·, ≤ c(|φ|+1)^d))` of a `CookReckhowVerifier`. -/
noncomputable def canonicalRefPair (V : CookReckhowVerifier) (c d : Nat) : DisjPair where
  A := SATCertificate.satWord
  B := fun φ => classicalDecide (∃ pf : Word, pf.length ≤ c * (φ.length + 1) ^ d ∧
    evalBMCodeDecision (encBMProg V.prog) (pairProof φ pf) (V.c * ((pairProof φ pf).length + 1) ^ V.k) = some true)
  disj := fun φ ⟨hsat, hprov⟩ => by
    obtain ⟨pf, _, hacc⟩ := (classicalDecide_eq_true_iff _).mp hprov; rw [evalBMCodeDecision_encBMProg] at hacc
    have hco := V.sound φ pf hacc; rw [coSatWord_eq_true_iff, hsat] at hco; cases hco
/-- **BKM09 `TFNP/k`, `DisjCoNP/k`, and `(NP ∩ coNP)/k` Structural Reductions:**
(1) `SeparableInPWithAdvice k P ↔ InPromisePWithAdvice k ⟨P.A, P.B, P.disj⟩`;
(2) `∀ T ∈ TFNP, SolvableInFPWithAdvice k T → (NP ∩ coNP ⊆ P/k ∧ DisjCoNP ⊆ P/k-sep)`;
(3) Every `CookReckhowVerifier` induces `canonicalRefPair V c d ∈ DisjNP`, separable in `P/k` from `coSatWord ∈ P/k`. -/
theorem bkm09_tfnp_advice_implies_disjCoNP_and_np_inter_conp (k : Nat → Nat) :
    (∀ P : DisjPair, SeparableInPWithAdvice k P ↔ InPromisePWithAdvice k ⟨P.A, P.B, P.disj⟩) ∧
    ((∀ T : TFNPSearchProblem, SolvableInFPWithAdvice k T) →
      (∀ L : Word → Bool, InBM_SigmaP 1 L → InBM_PiP 1 L → InPWithAdvice k L) ∧
      (∀ P : DisjPair, InDisjCoNP P → SeparableInPWithAdvice k P)) ∧
    (∀ (V : CookReckhowVerifier) (c d : Nat), InDisjNP (canonicalRefPair V c d) ∧
      (InPWithAdvice k coSatWord → SeparableInPWithAdvice k (canonicalRefPair V c d))) := by
  have hTFNP_sep : ∀ (P : DisjPair), InDisjCoNP P →
      (∀ T : TFNPSearchProblem, SolvableInFPWithAdvice k T) → SeparableInPWithAdvice k P := fun P ⟨hPA, hPB⟩ hAll => by
    rcases (inBM_SigmaP_compl_iff_inBM_PiP 1 P.A).mpr hPA with ⟨dA, RA, hRA, hspA⟩
    rcases (inBM_SigmaP_compl_iff_inBM_PiP 1 P.B).mpr hPB with ⟨dB, RB, hRB, hspB⟩
    let D := max (dA 0) (dB 0)
    let R : Word → Bool := fun z => let x := fstWord z; let y := sndWord z
      !y.isEmpty && (if y.headD false then decide (y.tail.length ≤ (x.length + 2) ^ dB 0) && RB (pairWord x y.tail)
        else decide (y.tail.length ≤ (x.length + 2) ^ dA 0) && RA (pairWord x y.tail))
    have hR : InBM_P R := (inBM_P_iff_corePolyTimeFn _).mpr (by
      have ht := core_tailW_of core_snd
      have hbr : CorePolyTimeFn (fun z =>
          [if (sndWord z).headD false then
              decide ((sndWord z).tail.length ≤ ((fstWord z).length + 2) ^ dB 0) &&
                RB (pairWord (fstWord z) (sndWord z).tail)
            else decide ((sndWord z).tail.length ≤ ((fstWord z).length + 2) ^ dA 0) &&
                RA (pairWord (fstWord z) (sndWord z).tail)]) :=
        (core_iteBool (core_headBool core_snd)
          (core_andBool (core_lenLe ht (core_polyPlusTwoUnary core_fst (dB 0)))
            (core_comp_pred ((inBM_P_iff_corePolyTimeFn RB).mp hRB) (core_pair core_fst ht)))
          (core_andBool (core_lenLe ht (core_polyPlusTwoUnary core_fst (dA 0)))
            (core_comp_pred ((inBM_P_iff_corePolyTimeFn RA).mp hRA) (core_pair core_fst ht)))).of_eq fun _ => by
              simp only [List.length_replicate]; cases (sndWord _).headD false <;> rfl
      exact (core_andBool (core_notBool (core_isNil_of core_snd)) hbr).of_eq fun _ => rfl)
    let T : TFNPSearchProblem :=
      { R := R, R_inP := hR, cw := 3 ^ D + 1, kw := D, total := fun x => by
          have hbd : ∀ m ≤ D, (x.length + 2) ^ m + 1 ≤ (3 ^ D + 1) * (x.length + 1) ^ D := fun m hm => by
            have := Nat.pow_le_pow_right (show 1 ≤ x.length + 2 by omega) hm
            have := plusTwo_pow_le D x.length x.length (Nat.le_refl _)
            have := Nat.one_le_pow D (x.length + 1) (Nat.succ_pos _); rw [Nat.add_mul]; nlinarith
          cases hB : P.B x with
          | false =>
            obtain ⟨w, hwl, hRw⟩ := (hspB x).mp (by simp [hB]); dsimp only [altQuantSat] at hRw
            exact ⟨true :: w, Nat.le_trans (Nat.add_le_add_right hwl 1) (hbd (dB 0) (le_max_right ..)),
              by simp [R, hwl, hRw]⟩
          | true =>
            obtain ⟨w, hwl, hRw⟩ := (hspA x).mp (by simp [Bool.eq_false_iff.mpr fun hAt => P.disj x ⟨hAt, hB⟩])
            dsimp only [altQuantSat] at hRw
            exact ⟨false :: w, Nat.le_trans (Nat.add_le_add_right hwl 1) (hbd (dA 0) (le_max_left ..)),
              by simp [R, hwl, hRw]⟩ }
    obtain ⟨f, adv, hf, hadv, hsol⟩ := hAll T
    refine ⟨fun x => (f (pairWord x (adv x.length))).headD false,
      ⟨fun z => (f z).headD false, adv, (inBM_P_iff_corePolyTimeFn _).mpr (core_headBool hf), hadv, fun _ => rfl⟩,
      fun x hAx => ?_, fun x hBx => ?_⟩
    · have hRx := (hsol x).2; dsimp only [T, R] at hRx
      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at hRx
      cases hb : (f (pairWord x (adv x.length))).headD false with
      | true => exact hb
      | false =>
        rw [hb] at hRx; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hRx
        have hnA : (!P.A x) = true := (hspA x).mpr (by dsimp only [altQuantSat]; exact ⟨_, hRx.2.1, hRx.2.2⟩)
        rw [hAx] at hnA; cases hnA
    · have hRx := (hsol x).2; dsimp only [T, R] at hRx
      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at hRx
      cases hb : (f (pairWord x (adv x.length))).headD false with
      | false => exact hb
      | true =>
        rw [hb] at hRx; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hRx
        have hnB : (!P.B x) = true := (hspB x).mpr (by dsimp only [altQuantSat]; exact ⟨_, hRx.2.1, hRx.2.2⟩)
        rw [hBx] at hnB; cases hnB
  refine ⟨fun _ => Iff.rfl, fun hAll => ⟨fun L hNP hcoNP => ?_, fun P hP => hTFNP_sep P hP hAll⟩, fun V c d => ?_⟩
  · let P : DisjPair := ⟨L, fun x => !L x, fun x ⟨h1, h2⟩ => by rw [h1] at h2; cases h2⟩
    obtain ⟨S, hSp, hSA, hSB⟩ := hTFNP_sep P ⟨hcoNP, (inBM_PiP_compl_iff_inBM_SigmaP 1 L).mpr hNP⟩ hAll
    have hEq : L = S := funext fun x => by cases h : L x <;> [exact (hSB x (by simp [P, h])).symm; exact (hSA x h).symm]
    rwa [hEq]
  · refine ⟨⟨(inBM_SigmaP1_iff_inNP _).mpr inNP_satWord, ?_⟩, fun ⟨V0, adv, hV0, hadv, hspec⟩ =>
      ⟨fun φ => !coSatWord φ, ⟨fun z => !V0 z, adv, inBM_P_not hV0, hadv, fun φ => by simp [hspec φ]⟩,
        fun φ h => by simpa [canonicalRefPair, coSatWord] using h, fun φ h => by
          obtain ⟨pf, _, hacc⟩ := (classicalDecide_eq_true_iff _).mp h
          rw [evalBMCodeDecision_encBMProg] at hacc; simp [V.sound φ pf hacc]⟩⟩
    let R : Word → Bool := fun z => decide ((sndWord z).length ≤ c * ((fstWord z).length + 1) ^ d) &&
      (encodeOptBool (evalBMCodeDecision (encBMProg V.prog) (pairProof (fstWord z) (sndWord z))
        (V.c * ((pairProof (fstWord z) (sndWord z)).length + 1) ^ V.k)) == [true])
    have hR : InBM_P R := (inBM_P_iff_corePolyTimeFn _).mpr (by
      have hpp : CorePolyTimeFn (fun z => pairProof (fstWord z) (sndWord z)) :=
        (core_append (core_append (core_append (core_toUnary core_fst) (core_const [false])) core_fst) core_snd).of_eq
          fun _ => by simp [pairProof, SATCertificate.unary, List.append_assoc]
      have hev := core_evalBMCodeDecision_of_budget (core_const (encBMProg V.prog)) hpp
        (BogdanovTrevisanAMDerandCore.core_polyUnary V.c V.k hpp)
      exact (core_andBool (core_lenLe core_snd (BogdanovTrevisanAMDerandCore.core_polyUnary c d core_fst))
        (core_eq hev (core_const [true]))).of_eq fun _ => by simp only [R, List.length_replicate])
    refine ⟨fun _ => c + d, R, hR, fun φ => by
      dsimp only [altQuantSat]
      simp only [canonicalRefPair, classicalDecide_eq_true_iff, R, fstWord_pairWord, sndWord_pairWord,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun ⟨pf, hl, hacc⟩ => ⟨pf, Nat.le_trans hl (coeff_pow_le_plus_two c d φ.length), hl,
          by simp only [hacc, encodeOptBool]⟩, fun ⟨pf, _, hl, hacc⟩ => ⟨pf, hl, encodeOptBool_inj hacc⟩⟩⟩
/-- **Live `TFNPGrandAtlas` Bridge:** Unites BKM09 `TFNP/k`, `DisjCoNP/k`, & reflection pairs with `TFNPGrandAtlas`. -/
theorem bkm09_tfnp_grand_atlas_bridge : type_of% @bkm09_tfnp_advice_implies_disjCoNP_and_np_inter_conp ∧
    type_of% @PNP.TFNPGrandAtlas.tfnp_pentagram_and_proof_complexity_grand_atlas :=
  ⟨@bkm09_tfnp_advice_implies_disjCoNP_and_np_inter_conp,
   @PNP.TFNPGrandAtlas.tfnp_pentagram_and_proof_complexity_grand_atlas⟩
/-! ## Section 4: `Real.log`-Free `Theorem 26` (`[BKM09-E5]`, `[BKM09-E5b]`) and `∧`-Non-Closure -/
/-- **`[BKM09-E5]` Pure-`Nat` Exponential Halving Bound (`2 * (D - 1) ^ D ≤ D ^ D`, zero `Real.log`):**
Replaces real `(1 - 1/D)^D ≤ 1/e < 1/2` by exact integer induction `m^(k+1) + (k+1)*m^k ≤ (m+1)^(k+1)`. -/
theorem bkm09_e5_nat_exp_half_bound (D : Nat) (hD : 1 ≤ D) : 2 * (D - 1) ^ D ≤ D ^ D := by
  let m := D - 1; have hDm : D = m + 1 := by omega
  have hbin : ∀ k : Nat, m ^ (k + 1) + (k + 1) * m ^ k ≤ (m + 1) ^ (k + 1) := fun k => by
    induction k with | zero => simp | succ k ih =>
      have : (m ^ (k + 1) + (k + 1) * m ^ k) * (m + 1) =
          m ^ (k + 1 + 1) + (k + 1 + 1) * m ^ (k + 1) + (k + 1) * m ^ k := by ring
      have := Nat.mul_le_mul_right (m + 1) ih; rw [Nat.pow_succ (m + 1)]; omega
  rw [hDm]; calc 2 * m ^ (m + 1) = m ^ (m + 1) + m * m ^ m := by rw [Nat.pow_succ]; ring
    _ ≤ m ^ (m + 1) + (m + 1) * m ^ m := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ m)) _
    _ ≤ (m + 1) ^ (m + 1) := hbin m
/-- **`[BKM09-E5]` Nonempty-Slice-Guarded Pure-`Nat` Greedy Covering Theorem (`0` `Real.log`):**
For any finite `U` (`U.card ≤ 2 ^ n`) and `1 ≤ D`, if every nonempty `S ⊆ U` has `m ≤ M` covering at least
a `1 / D` fraction (`S.card ≤ D * (S ∩ cov m).card`), then `(n + 1) * D` indices cover all of `U`. -/
theorem bkm09_thm26_greedy_covering {α : Type} [DecidableEq α] {U : Finset α} {n D M : Nat}
    (hU : U.card ≤ 2 ^ n) (hD : 1 ≤ D) (cov : Nat → Finset α)
    (hheavy : ∀ S : Finset α, S ⊆ U → S.Nonempty → ∃ m ≤ M, S.card ≤ D * (S ∩ cov m).card) :
    ∃ ms : List Nat, ms.length = (n + 1) * D ∧ (∀ m ∈ ms, m ≤ M) ∧ ∀ x ∈ U, ∃ m ∈ ms, x ∈ cov m := by
  have hstep : ∀ S : Finset α, S ⊆ U → ∃ m ≤ M, D * (S \ cov m).card ≤ (D - 1) * S.card := fun S hS => by
    by_cases hne : S.Nonempty
    · obtain ⟨m, hm, hcard⟩ := hheavy S hS hne
      have hdiff : (S \ cov m).card = S.card - (S ∩ cov m).card := by
        rw [← Finset.card_sdiff_add_card_inter S (cov m)]; omega
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := cov m))
      have : (D - 1) * S.card = D * S.card - S.card := by cases D with | zero => omega | succ d => simp [Nat.succ_mul]
      exact ⟨m, hm, by rw [hdiff, Nat.mul_sub_left_distrib]; omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨0, Nat.zero_le M, by simp⟩
  have hiter : ∀ r : Nat, ∃ (S : Finset α) (ms : List Nat), S ⊆ U ∧ ms.length = r ∧ (∀ m ∈ ms, m ≤ M) ∧
      (∀ x ∈ U, x ∉ S → ∃ m ∈ ms, x ∈ cov m) ∧ D ^ r * S.card ≤ (D - 1) ^ r * U.card := fun r => by
    induction r with
    | zero => exact ⟨U, [], Finset.Subset.rfl, rfl, (fun _ h => nomatch h), fun _ hx h => absurd hx h, by simp⟩
    | succ r ih =>
      obtain ⟨S, ms, hSU, hml, hmM, hcov, hbd⟩ := ih; obtain ⟨m, hm, hst⟩ := hstep S hSU
      refine ⟨S \ cov m, ms ++ [m], Finset.sdiff_subset.trans hSU, by simp [hml],
        fun x hx => by rcases List.mem_append.mp hx with h | h; exact hmM x h; simp at h; omega,
        fun x hxU hxNot => if hxS : x ∈ S then
            ⟨m, by simp, by by_contra hnc; exact hxNot (Finset.mem_sdiff.mpr ⟨hxS, hnc⟩)⟩
          else let ⟨m', hm', hxm'⟩ := hcov x hxU hxS; ⟨m', List.mem_append_left _ hm', hxm'⟩, ?_⟩
      rw [Nat.pow_succ, Nat.pow_succ]
      have : D ^ r * D * (S \ cov m).card ≤ D ^ r * ((D - 1) * S.card) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hst
      nlinarith
  obtain ⟨S, ms, _, hml, hmM, hcov, hbd⟩ := hiter ((n + 1) * D)
  have h2pow : 2 ^ (n + 1) * ((D - 1) ^ D) ^ (n + 1) ≤ (D ^ D) ^ (n + 1) := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (bkm09_e5_nat_exp_half_bound D hD) (n + 1)
  have hS0 : S.card = 0 := by
    have hmul := Nat.mul_le_mul_left (2 ^ (n + 1)) hbd; rw [Nat.mul_comm (n + 1) D, Nat.pow_mul, Nat.pow_mul] at hmul
    have h2 := Nat.le_of_mul_le_mul_left (show (D ^ D) ^ (n + 1) * (2 ^ (n + 1) * S.card) ≤ (D ^ D) ^ (n + 1) * 2 ^ n by
      have := Nat.mul_le_mul h2pow hU; nlinarith) (Nat.pow_pos (Nat.pow_pos (by omega : 0 < D)))
    have : 2 ^ n < 2 ^ (n + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_pow n 2 (by omega); omega
    by_contra hne; have := Nat.pos_of_ne_zero hne; nlinarith
  exact ⟨ms, hml, hmM, fun x hx => hcov x hx (by rw [Finset.card_eq_zero.mp hS0]; exact Finset.notMem_empty x)⟩
/-- **`[BKM09-E5b]` Concrete Linear `OptimalProofSystems.pairProof` vs. Quadratic `cantorPair` Blowup Witness:**
`cantorPair 10 1000 = 511555 > 500000`, whereas `(pairProof 1^10 1^1000).length = 2*10 + 1000 + 1 = 1021`. -/
theorem bkm09_e5b_linear_pairProof_vs_cantor_blowup :
    cantorPair 10 1000 = 511555 ∧ 500000 < cantorPair 10 1000 ∧
    (pairProof (List.replicate 10 true) (List.replicate 1000 true)).length = 1021 ∧
    (∀ a b : Word, (pairProof a b).length = 2 * a.length + b.length + 1) :=
  ⟨by decide, by decide, by rw [pairProof_length, List.length_replicate, List.length_replicate], pairProof_length⟩
private def dropPackedSlot : Nat → Word → Word | 0, w => w | t + 1, w => dropPackedSlot t (sndWord w)
private theorem foldl_sndWord_drop : ∀ (ts w : Word), ts.foldl (fun a _ => sndWord a) w = dropPackedSlot ts.length w
  | [], _ => rfl | _ :: ts, w => by simpa [dropPackedSlot] using foldl_sndWord_drop ts (sndWord w)
private theorem core_dropPackedSlot {tFn wFn : Word → Word} (ht : CorePolyTimeFn tFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => dropPackedSlot (tFn u).length (wFn u)) := by
  rcases hw with ⟨ww⟩
  exact (core_loopBits_bounded ht ⟨ww⟩ (core_snd_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (wFn u).length) ww.coeff ww.deg (fun _ => Nat.le_refl _)
    (fun u _ acc hacc => ⟨Nat.le_trans hacc
      (let ⟨_, hr⟩ := ww.spec u; Nat.le_trans (evalExpr_length_le hr) (Nat.sub_le _ _)),
      Nat.le_trans (sndWord_length_le acc) hacc⟩)).of_eq fun u => foldl_sndWord_drop (tFn u) (wFn u)
/-- Decidable check that `w` is a canonical right-nested `packWordList` of exact length `n`. -/
def isPackOfLen (n : Nat) (w : Word) : Bool :=
  ((List.range n).all fun r =>
      dropPackedSlot r w == pairWord (fstWord (dropPackedSlot r w)) (sndWord (dropPackedSlot r w))) &&
    (dropPackedSlot n w).isEmpty
/-- Canonical characterization of `isPackOfLen`: `w` equals `packWordList` of its `n` extracted slots. -/
theorem isPackOfLen_iff : ∀ (n : Nat) (w : Word),
    isPackOfLen n w = true ↔ w = packWordList ((List.range n).map fun r => getPackedSlot r w)
  | 0, w => by simp [isPackOfLen, dropPackedSlot, packWordList]
  | n + 1, w => by
      have ih := isPackOfLen_iff n (sndWord w)
      rw [show ((List.range (n + 1)).map fun r => getPackedSlot r w) =
          fstWord w :: (List.range n).map fun r => getPackedSlot r (sndWord w) from by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl, packWordList]
      simp only [isPackOfLen, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, List.isEmpty_iff] at ih ⊢
      exact ⟨fun ⟨hall, hnil⟩ => by
          rw [← ih.mp ⟨fun r hr => hall (r + 1) (Nat.succ_lt_succ hr), hnil⟩]; exact hall 0 (Nat.succ_pos n),
        fun heq =>
          let hsnd : sndWord w = packWordList ((List.range n).map fun r => getPackedSlot r (sndWord w)) := by
            conv_lhs => rw [heq]; rw [sndWord_pairWord]
          let ⟨htl, hnil⟩ := ih.mpr hsnd
          ⟨fun r hr => by
              cases r with
              | zero => dsimp only [dropPackedSlot]; rw [hsnd]; exact heq
              | succ r => exact htl r (by omega), hnil⟩⟩
/-- Every `packWordList ψs` satisfies `isPackOfLen ψs.length`. -/
theorem isPackOfLen_packWordList (ψs : List Word) : isPackOfLen ψs.length (packWordList ψs) = true := by
  rw [isPackOfLen_iff]; congr 1; apply List.ext_getElem (by simp); intro i hi _
  simpa using (getPackedSlot_packWordList ψs i (by simpa using hi)).symm
private theorem core_memConstList (ys : List Word) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [ys.any fun y => f u == y]) := by
  induction ys with
  | nil => exact core_const [false]
  | cons y ys ih =>
    exact (core_iteBool (core_eq hf (core_const y)) (core_const [true]) ih).of_eq fun u => by
      simp only [List.any_cons]; cases f u == y <;> rfl
private theorem sq_le_two_pow_of_ge4 : ∀ r : Nat, 4 ≤ r → r ^ 2 ≤ 2 ^ r
  | 4, _ => by decide | r + 5, _ => by have := sq_le_two_pow_of_ge4 (r + 4) (by omega); rw [Nat.pow_succ 2]; nlinarith
private theorem log_lin_le_of_ge (K n : Nat) (hn : 2 ^ (K + 5) ≤ n) : K * (Nat.log2 (n + 1) + 1) + 1 ≤ n := by
  have hlt := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
    (Nat.lt_of_le_of_lt (Nat.le_trans hn (Nat.le_succ n)) (lt_two_pow_log2_succ (n + 1)))
  have := two_pow_log2_le (m := n + 1) (by omega); have := sq_le_two_pow_of_ge4 (Nat.log2 (n + 1)) (by omega); nlinarith
private theorem poly_add_one_lt_two_pow_log (c d n : Nat) :
    c * (n + 1) ^ d + 1 < 2 ^ ((c + d + 1) * (Nat.log2 (n + 1) + 1)) := by
  have h1 : c * (n + 1) ^ d + 1 ≤ (c + 1) * (n + 1) ^ d := by
    have := Nat.one_le_pow d (n + 1) (Nat.succ_pos n); rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (n + 1) ^ d ≤ 2 ^ (d * (Nat.log2 (n + 1) + 1)) := by
    rw [Nat.mul_comm d, Nat.pow_mul 2]; exact Nat.pow_le_pow_left (Nat.le_of_lt (lt_two_pow_log2_succ (n + 1))) d
  have hmul := Nat.mul_lt_mul_of_lt_of_le (Nat.lt_two_pow_self (n := c + 1)) h2 (Nat.pow_pos (by omega : 0 < 2))
  rw [← Nat.pow_add] at hmul
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) (by nlinarith)))
private theorem poly_add_one_le_two_pow_of_ge (c d n : Nat) (hn : 2 ^ (c + d + 6) ≤ n) : c * (n + 1) ^ d + 1 ≤ 2 ^ n :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (poly_add_one_lt_two_pow_log c d n)
    (Nat.pow_le_pow_right (by omega) (Nat.le_of_succ_le (log_lin_le_of_ge (c + d + 1) n hn))))
private theorem bkm09_thm26_core {L L_and : Word → Bool}
    (conjN : Word → Word) (hconj : CorePolyTimeFn conjN) (d : Nat)
    (hconj_spec : ∀ n ψs, 1 ≤ n → ψs.length = n → (∀ ψ ∈ ψs, ψ.length = n) →
      (L_and (conjN (packWordList ψs)) = true ↔ ∀ ψ ∈ ψs, L ψ = true))
    (hconj_len : ∀ n ψs, 1 ≤ n → ψs.length = n → (∀ ψ ∈ ψs, ψ.length = n) →
      (conjN (packWordList ψs)).length ≤ d * (n + 1) ^ 2)
    {N0 D : Nat} (hN0 : 1 ≤ N0) (hD : 1 ≤ D)
    (t kA : Nat → Nat) (ht_mono : ∀ {u v}, u ≤ v → t u ≤ t v) (hkA_mono : ∀ {u v}, u ≤ v → kA u ≤ kA v)
    (ht_subexp : ∀ n, N0 ≤ n → t (d * (n + 1) ^ 2) + 1 ≤ D ^ n)
    (f : InputAdvicePS L_and kA) (hf_tb : f.toSemantic.tBounded t) :
    ∃ (V : Word → Bool) (adv : Nat → Word), InBM_P V ∧ (∀ n < N0, adv n = []) ∧
      (∀ n, N0 ≤ n → (adv n).length ≤ ((n + 1) * D) *
        (2 * (2 * (Nat.log2 (t (d * (n + 1) ^ 2) + 1) + 1) + kA (t (d * (n + 1) ^ 2)) + 1) + 1)) ∧
      (∀ x pf : Word, V (pairWord (pairWord x (adv x.length)) pf) = true → L x = true) ∧
      (∀ x : Word, L x = true → ∃ pf : Word,
        pf.length ≤ (4 * D + 15) * (x.length + 1) ^ 2 + t (d * (x.length + 1) ^ 2) ∧
        V (pairWord (pairWord x (adv x.length)) pf) = true) := by
  classical
  have hex_cover : ∀ n, N0 ≤ n → ∃ ms : List Nat, ms.length = (n + 1) * D ∧ (∀ m ∈ ms, m ≤ t (d * (n + 1) ^ 2)) ∧
      ∀ φ : Word, φ.length = n → L φ = true → ∃ m ∈ ms, ∃ (ψs : List Word) (j : Nat) (π : Word),
        ψs.length = n ∧ (∀ ψ ∈ ψs, ψ.length = n) ∧ j < n ∧ getPackedSlot j (packWordList ψs) = φ ∧
        π.length = m ∧ f.eval π = some (conjN (packWordList ψs)) := fun n hn => by
    have hn1 : 1 ≤ n := Nat.le_trans hN0 hn; let M := t (d * (n + 1) ^ 2)
    let U : Finset Word := (ConstructiveKarpLipton.wordsOfLen n).toFinset.filter fun φ => L φ = true
    have hU_card : U.card ≤ 2 ^ n := Nat.le_trans (Finset.card_filter_le _ _)
      (Nat.le_trans (List.toFinset_card_le _) (by rw [ConstructiveKarpLipton.wordsOfLen_length]))
    let cov (m : Nat) : Finset Word := U.filter fun φ =>
      ∃ (ψs : List Word) (j : Nat) (π : Word), ψs.length = n ∧ (∀ ψ ∈ ψs, ψ.length = n) ∧ j < n ∧
        getPackedSlot j (packWordList ψs) = φ ∧ π.length = m ∧ f.eval π = some (conjN (packWordList ψs))
    have hheavy : ∀ S : Finset Word, S ⊆ U → S.Nonempty → ∃ m ≤ M, S.card ≤ D * (S ∩ cov m).card := fun S hSU _ => by
      let tupAll : Finset (Fin n → S) := Finset.univ
      let tupOf (m : Nat) : Finset (Fin n → S) := tupAll.filter fun g =>
        ∃ π : Word, π.length = m ∧ f.eval π = some (conjN (packWordList (List.ofFn fun i => (g i).1)))
      have hml : ∀ (g : Fin n → S) ψ, ψ ∈ List.ofFn (fun i : Fin n => (g i).1) → ψ.length = n := fun g _ hψ =>
        let ⟨i, hi⟩ := List.mem_ofFn.mp hψ
        hi ▸ (ConstructiveKarpLipton.mem_wordsOfLen_iff n _).mp
          (List.mem_toFinset.mp (Finset.mem_filter.mp (hSU (g i).2)).1)
      have hcover_tup : tupAll ⊆ (Finset.range (M + 1)).biUnion tupOf := fun g _ => by
        let ψs := List.ofFn fun i : Fin n => (g i).1
        obtain ⟨π, hπl, hev⟩ := hf_tb _ ((hconj_spec n ψs hn1 List.length_ofFn (hml g)).mpr fun ψ hψ =>
          let ⟨i, hi⟩ := List.mem_ofFn.mp hψ; hi ▸ (Finset.mem_filter.mp (hSU (g i).2)).2)
        have := Nat.le_trans hπl (ht_mono (hconj_len n ψs hn1 List.length_ofFn (hml g)))
        exact Finset.mem_biUnion.mpr ⟨π.length, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨Finset.mem_univ g, π, rfl, hev⟩⟩
      have hcard_of : ∀ m ≤ M, (tupOf m).card ≤ (S ∩ cov m).card ^ n := fun m _ => by
        let SC : Finset Word := S ∩ cov m; let T : Finset (Fin n → SC) := Finset.univ
        have hinj : ∀ g ∈ tupOf m, ∀ i : Fin n, (g i).1 ∈ SC := fun g hg i => by
          obtain ⟨π, hπm, hev⟩ := (Finset.mem_filter.mp hg).2; let ψs := List.ofFn fun r : Fin n => (g r).1
          exact Finset.mem_inter.mpr ⟨(g i).2, Finset.mem_filter.mpr ⟨hSU (g i).2, ψs, i.val, π, List.length_ofFn,
            hml g, i.isLt, by rw [getPackedSlot_packWordList ψs i.val (by simp [ψs])]; simp [ψs], hπm, hev⟩⟩
        by_cases hneT : (tupOf m).Nonempty
        · obtain ⟨g0, hg0⟩ := hneT; let defSC : SC := ⟨(g0 ⟨0, hn1⟩).1, hinj g0 hg0 ⟨0, hn1⟩⟩
          have hle := Finset.card_le_card_of_injOn (s := tupOf m) (t := T)
            (fun g => if hg : g ∈ tupOf m then fun i => ⟨(g i).1, hinj g hg i⟩ else fun _ => defSC)
            (fun _ _ => Finset.mem_univ _) (fun g₁ hg₁ g₂ hg₂ heq => by
              simp only [Finset.mem_coe] at hg₁ hg₂; dsimp only at heq; simp only [hg₁, hg₂, ↓reduceDIte] at heq
              funext i; exact Subtype.ext (congrArg (Subtype.val : SC → Word) (congrFun heq i)))
          simpa [T, SC, Fintype.card_fun, Fintype.card_coe] using hle
        · rw [Finset.not_nonempty_iff_eq_empty] at hneT; rw [hneT]; exact Nat.zero_le _
      obtain ⟨mStar, hmStarR, hmax⟩ := Finset.exists_max_image (Finset.range (M + 1)) (fun m => (S ∩ cov m).card)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
      have hsum : S.card ^ n ≤ (M + 1) * (S ∩ cov mStar).card ^ n := by
        rw [show S.card ^ n = tupAll.card by simp [tupAll, Fintype.card_fun, Fintype.card_coe]]
        calc tupAll.card ≤ ∑ m ∈ Finset.range (M + 1), (tupOf m).card :=
                Nat.le_trans (Finset.card_le_card hcover_tup) Finset.card_biUnion_le
          _ ≤ (M + 1) * (S ∩ cov mStar).card ^ n := by
                simpa using Finset.sum_le_sum fun m hm => Nat.le_trans
                  (hcard_of m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) (Nat.pow_le_pow_left (hmax m hm) n)
      exact ⟨mStar, Nat.lt_succ_iff.mp (Finset.mem_range.mp hmStarR), (Nat.pow_le_pow_iff_left (by omega : n ≠ 0)).mp
        (by rw [Nat.mul_pow]; exact Nat.le_trans hsum (Nat.mul_le_mul_right _ (ht_subexp n hn)))⟩
    obtain ⟨ms, hml, hmM, hcovU⟩ := bkm09_thm26_greedy_covering hU_card hD cov hheavy
    exact ⟨ms, hml, hmM, fun φ hφl hLφ => let ⟨m, hm, hφc⟩ := hcovU φ (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((ConstructiveKarpLipton.mem_wordsOfLen_iff n φ).mpr hφl), hLφ⟩)
      ⟨m, hm, (Finset.mem_filter.mp hφc).2⟩⟩
  let coverList (n : Nat) : List Nat := if h : N0 ≤ n then Classical.choose (hex_cover n h) else []
  let adv (n : Nat) : Word := if n < N0 then []
    else packWordList ((coverList n).map fun m => pairWord (natToBinMin m) (f.adv m))
  let smallYes : List Word := (ConstructiveKarpLipton.wordsUpTo N0).filter fun w => L w
  let pslot (z : Word) : Word := sndWord (sndWord (fstWord (sndWord z)))
  let V : Word → Bool := fun z =>
    let x := fstWord (fstWord z); let a := sndWord (fstWord z); let pf := sndWord z
    if x.length < N0 then smallYes.any fun y => x == y else
      let iU := fstWord (fstWord pf); let jU := fstWord (sndWord (fstWord pf)); let π := sndWord pf
      let ent := getPackedSlot iU.length a
      decide (iU.length < D * (x.length + 1) ^ 1) && decide (jU.length < x.length) && isPackOfLen x.length (pslot z) &&
        ((List.range x.length).all fun r => (getPackedSlot r (pslot z)).length == x.length) &&
        (getPackedSlot jU.length (pslot z) == x) && decide (π.length = wordToNat (fstWord ent)) &&
        (encodeOptWord (f.trans (pairWord π (sndWord ent))) == encodeOptWord (some (conjN (pslot z))))
  have hV : InBM_P V := (inBM_P_iff_corePolyTimeFn _).mpr (by
    have hx := core_fst_of core_fst; have hhdr := core_fst_of core_snd; have hπ := core_snd_of core_snd
    have hiU := core_fst_of hhdr; have hjU := core_fst_of (core_snd_of hhdr)
    have hψs := core_snd_of (core_snd_of hhdr); have hent := core_getPackedSlot hiU (core_snd_of core_fst)
    have hψs' := core_snd_of (core_snd_of (core_fst_of (core_snd_of core_fst)))
    have hw := core_dropPackedSlot core_snd hψs'
    have hIsPack : CorePolyTimeFn (fun z => [isPackOfLen (fstWord (fstWord z)).length (pslot z)]) :=
      (core_andBool (core_boundedAll (P := fun z r =>
          let w := dropPackedSlot r (pslot z); w == pairWord (fstWord w) (sndWord w)) hx
        (core_eq hw (core_pair (core_fst_of hw) (core_snd_of hw))))
        (core_isNil_of (core_dropPackedSlot hx hψs))).of_eq fun _ => rfl
    have hAllLen : CorePolyTimeFn (fun z => [(List.range (fstWord (fstWord z)).length).all fun r =>
        (getPackedSlot r (pslot z)).length == (fstWord (fstWord z)).length]) :=
      core_boundedAll (P := fun z r => (getPackedSlot r (pslot z)).length == (fstWord (fstWord z)).length) hx
        ((core_lenEq (core_getPackedSlot core_snd hψs') (core_fst_of (core_fst_of core_fst))).of_eq fun _ => by
          simp only [pslot, beq_eq_decide])
    exact (core_iteBool (core_lenLt hx (core_const (List.replicate N0 true))) (core_memConstList smallYes hx)
      (core_andBool (core_andBool (core_andBool (core_andBool (core_andBool (core_andBool
        (core_lenLt hiU (BogdanovTrevisanAMDerandCore.core_polyUnary D 1 hx)) (core_lenLt hjU hx)) hIsPack) hAllLen)
        (core_eq (core_getPackedSlot hjU hψs) hx))
        (core_comp_pred core_lenEqWordToNat (core_pair hπ (core_fst_of hent))))
        (core_eq (core_comp ((bmPartialPolyTimeFn_iff_core f.trans).mp f.trans_fp) (core_pair hπ (core_snd_of hent)))
          (core_consBit_of (core_comp hconj hψs) true)))).of_eq fun _ => by
            dsimp only [V, pslot]; simp only [List.length_replicate, decide_eq_true_eq, fstWord_pairWord,
              sndWord_pairWord]; split_ifs <;> rfl)
  refine ⟨V, adv, hV, fun n hn => by simp [adv, hn], fun n hn => ?_, fun x pf h => ?_, fun x hLx => ?_⟩
  · have hspec_c := Classical.choose_spec (hex_cover n hn)
    have hcl_len : (coverList n).length = (n + 1) * D := by simp only [coverList, hn, ↓reduceDIte]; exact hspec_c.1
    dsimp only [adv]; simp only [show ¬n < N0 by omega, ↓reduceIte]
    have hpk := packWordList_length_le (2 * (Nat.log2 (t (d * (n + 1) ^ 2) + 1) + 1) + kA (t (d * (n + 1) ^ 2)) + 1)
      ((coverList n).map fun m => pairWord (natToBinMin m) (f.adv m)) fun u hu => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu; have hmM := hspec_c.2.1 m (by simpa [coverList, hn] using hm)
        have h1 : (natToBinMin m).length ≤ Nat.log2 (t (d * (n + 1) ^ 2) + 1) + 1 :=
          Nat.le_trans (natToBinMin_length_le_log2 m) (Nat.add_le_add_right (log2_mono (by omega)) 1)
        have := Nat.le_trans (f.adv_len m) (hkA_mono hmM); rw [pairWord_length]; omega
    simpa [List.length_map, hcl_len] using hpk
  · dsimp only [V, pslot] at h; simp only [fstWord_pairWord, sndWord_pairWord] at h
    by_cases hlt : x.length < N0
    · simp only [hlt, ↓reduceIte, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨_, hy, rfl⟩ := h; exact (List.mem_filter.mp hy).2
    · have hge : N0 ≤ x.length := by omega
      have hspec_c := Classical.choose_spec (hex_cover x.length hge); let cl := coverList x.length
      have hcl_len : cl.length = (x.length + 1) * D := by simp only [cl, coverList, hge, ↓reduceDIte]; exact hspec_c.1
      simp only [hlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨hiLt, hjLt⟩, hPack⟩, hAllL⟩, hGetX⟩, hπLen⟩, hTr⟩
      have hiLt' : (fstWord (fstWord pf)).length < cl.length := by rw [hcl_len]; rw [Nat.pow_one] at hiLt; nlinarith
      have hent : getPackedSlot (fstWord (fstWord pf)).length (adv x.length) =
          pairWord (natToBinMin cl[(fstWord (fstWord pf)).length]) (f.adv cl[(fstWord (fstWord pf)).length]) := by
        dsimp only [adv]; simp only [hlt, ↓reduceIte]
        rw [getPackedSlot_packWordList _ _ (by simpa [cl] using hiLt'), List.getElem_map]
      rw [hent, fstWord_pairWord, wordToNat_natToBinMin] at hπLen; rw [hent, sndWord_pairWord] at hTr
      have hLand := f.sound (sndWord pf) _ (by show f.trans _ = _; rw [hπLen]; exact encodeOptWord_inj hTr)
      let ψs := (List.range x.length).map fun r => getPackedSlot r (sndWord (sndWord (fstWord pf)))
      rw [(isPackOfLen_iff _ _).mp hPack] at hLand
      have hAllLx := (hconj_spec x.length ψs (Nat.le_trans hN0 hge) (by simp [ψs]) (fun ψ hψ =>
        let ⟨r, hr, hreq⟩ := List.mem_map.mp hψ; hreq ▸ hAllL r (List.mem_range.mp hr))).mp hLand
      exact hAllLx x (hGetX ▸ List.mem_map.mpr ⟨(fstWord (sndWord (fstWord pf))).length, List.mem_range.mpr hjLt, rfl⟩)
  · by_cases hlt : x.length < N0
    · exact ⟨[], Nat.zero_le _, by
        dsimp only [V]; simp only [fstWord_pairWord, sndWord_pairWord, hlt, ↓reduceIte, List.any_eq_true, beq_iff_eq]
        exact ⟨x, List.mem_filter.mpr ⟨(ConstructiveKarpLipton.mem_wordsUpTo_iff N0 x).mpr (by omega), hLx⟩, rfl⟩⟩
    · have hge : N0 ≤ x.length := by omega
      have hspec_c := Classical.choose_spec (hex_cover x.length hge)
      obtain ⟨m, hm, ψs, j, π, hψl, hψm, hjlt, hgetJ, hπl, hev⟩ := hspec_c.2.2 x rfl hLx
      obtain ⟨i, hilt, hgetI⟩ := List.mem_iff_getElem.mp
        (show m ∈ coverList x.length by simp only [coverList, hge, ↓reduceDIte]; exact hm)
      have hcl_len : (coverList x.length).length = (x.length + 1) * D := by
        simp only [coverList, hge, ↓reduceDIte]; exact hspec_c.1
      let hdr := pairWord (List.replicate i true) (pairWord (List.replicate j true) (packWordList ψs))
      have hpk_le : (packWordList ψs).length ≤ x.length * (2 * x.length + 1) := by
        simpa [hψl] using packWordList_length_le x.length ψs fun ψ hψ => Nat.le_of_eq (hψm ψ hψ)
      have hhdr_le : hdr.length ≤ (2 * D + 7) * (x.length + 1) ^ 2 := by
        dsimp only [hdr]; rw [pairWord_length, pairWord_length, List.length_replicate, List.length_replicate]
        have : i ≤ (x.length + 1) * D := by omega
        nlinarith
      refine ⟨pairWord hdr π, by have := hspec_c.2.1 m hm; rw [pairWord_length]; nlinarith, ?_⟩
      dsimp only [V, pslot, hdr, adv]; simp only [fstWord_pairWord, sndWord_pairWord, hlt, ↓reduceIte,
        List.length_replicate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
      rw [getPackedSlot_packWordList ((coverList x.length).map fun m => pairWord (natToBinMin m) (f.adv m)) i
        (by simpa using hilt), List.getElem_map, hgetI, fstWord_pairWord, sndWord_pairWord, wordToNat_natToBinMin]
      refine ⟨⟨⟨⟨⟨⟨by rw [Nat.pow_one]; nlinarith, hjlt⟩, by rw [← hψl]; exact isPackOfLen_packWordList ψs⟩,
        fun r hr => by rw [getPackedSlot_packWordList ψs r (by omega)]; exact hψm _ (List.getElem_mem _)⟩,
        hgetJ⟩, hπl⟩, by dsimp only [InputAdvicePS.eval] at hev; rw [← hπl, hev]⟩
/-- **BKM09 Theorem 26 (`bkm09_thm26_subexp_polylog_to_poly_output_advice`, `Real.log`-free):**
For any `∧`-closed language `L` (`conjN ∈ CorePolyTimeFn`, `|conjN(ψ_1,…,ψ_n)| ≤ d * (n+1)^2`) and `t`-bounded
`f : InputAdvicePS L polylog` with `t (d * (n+1)^2) + 1 ≤ D ^ n`, yields output-advice `AdviceProofSystemFor L poly`
using linear `pairProof` (`pairWord`) with proof size `≤ C * (n+1)^2 + t (d * (n+1)^2)`. -/
theorem bkm09_thm26_subexp_polylog_to_poly_output_advice {L : Word → Bool}
    (conjN : Word → Word) (hconj : CorePolyTimeFn conjN) (d : Nat)
    (hconj_spec : ∀ n ψs, 1 ≤ n → ψs.length = n → (∀ ψ ∈ ψs, ψ.length = n) →
      (L (conjN (packWordList ψs)) = true ↔ ∀ ψ ∈ ψs, L ψ = true))
    (hconj_len : ∀ n ψs, 1 ≤ n → ψs.length = n → (∀ ψ ∈ ψs, ψ.length = n) →
      (conjN (packWordList ψs)).length ≤ d * (n + 1) ^ 2)
    {ca a D : Nat} (hD : 1 ≤ D) (t : Nat → Nat) (ht_mono : ∀ {u v}, u ≤ v → t u ≤ t v)
    (ht_subexp : ∀ n, 1 ≤ n → t (d * (n + 1) ^ 2) + 1 ≤ D ^ n)
    (f : InputAdvicePS L (fun m => ca * (Nat.log2 (m + 2) + 1) ^ a)) (hf_tb : f.toSemantic.tBounded t) :
    ∃ (cA dA cS : Nat) (g : AdviceProofSystemFor L (fun n => cA * (n + 1) ^ dA)),
      ∀ x : Word, L x = true → ∃ pf : Word,
        pf.length ≤ cS * (x.length + 1) ^ 2 + t (d * (x.length + 1) ^ 2) ∧ g.accepts x pf = true := by
  obtain ⟨V, adv, hV, hadv0, hadv1, hsound, hcomp⟩ := bkm09_thm26_core conjN hconj d hconj_spec hconj_len
    (Nat.le_refl 1) hD t _ ht_mono
    (fun huv => Nat.mul_le_mul_left ca (Nat.pow_le_pow_left (Nat.add_le_add_right (log2_mono (by omega)) 1) a))
    ht_subexp f hf_tb
  let Klog := Nat.log2 (D + 2) + 3; let cEnt := 2 * Klog + ca * Klog ^ a + 1; let dEnt := max 1 a
  let cA := D * (2 * cEnt + 1) + 1; let dA := dEnt + 1
  have hadv_len : ∀ n : Nat, (adv n).length ≤ cA * (n + 1) ^ dA := fun n => by
    by_cases hn0 : n = 0
    · subst hn0; rw [hadv0 0 (by omega)]; exact Nat.zero_le _
    · have hn1 : 1 ≤ n := by omega
      have hM : t (d * (n + 1) ^ 2) ≤ D ^ n := by have := ht_subexp n hn1; omega
      have hlogm : Nat.log2 (t (d * (n + 1) ^ 2) + 2) + 1 ≤ Klog * (n + 1) := by
        have h1 : t (d * (n + 1) ^ 2) + 2 ≤ (D + 2) ^ (n + 1) := by
          have := Nat.pow_le_pow_left (by omega : D ≤ D + 2) n; have := Nat.one_le_pow n (D + 2) (by omega)
          rw [Nat.pow_succ (D + 2)]; nlinarith
        have h2 : (D + 2) ^ (n + 1) < 2 ^ ((Nat.log2 (D + 2) + 1) * (n + 1)) := by
          rw [Nat.pow_mul]; exact Nat.pow_lt_pow_left (lt_two_pow_log2_succ (D + 2)) (by omega)
        have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
          (Nat.lt_of_le_of_lt (Nat.le_trans (two_pow_log2_le (m := t (d * (n + 1) ^ 2) + 2) (by omega)) h1) h2)
        dsimp only [Klog]; nlinarith
      have hlog1 := Nat.le_trans (Nat.le_trans (Nat.add_le_add_right
        (log2_mono (by omega : t (d * (n + 1) ^ 2) + 1 ≤ _)) 1) hlogm) (Nat.mul_le_mul_left Klog
          (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left 1 a)))
      have hkM : ca * (Nat.log2 (t (d * (n + 1) ^ 2) + 2) + 1) ^ a ≤ (ca * Klog ^ a) * (n + 1) ^ dEnt := by
        have hp := Nat.pow_le_pow_left hlogm a; rw [Nat.mul_pow] at hp
        exact Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left ca hp)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right 1 a)))
      have := Nat.one_le_pow dEnt (n + 1) (Nat.succ_pos n)
      calc (adv n).length ≤ ((n + 1) * D) * ((2 * cEnt + 1) * (n + 1) ^ dEnt) :=
            Nat.le_trans (hadv1 n hn1) (Nat.mul_le_mul_left _ (by dsimp only [cEnt]; nlinarith))
        _ ≤ cA * (n + 1) ^ dA := by
            rw [show ((n + 1) * D) * ((2 * cEnt + 1) * (n + 1) ^ dEnt) = (D * (2 * cEnt + 1)) * (n + 1) ^ (dEnt + 1) by
              rw [Nat.pow_succ]; ring]; exact Nat.mul_le_mul_right _ (by dsimp only [cA]; omega)
  exact ⟨cA, dA, 4 * D + 15, ⟨V, hV, adv, hadv_len, hsound, fun x hx => let ⟨pf, _, h⟩ := hcomp x hx; ⟨pf, h⟩⟩, hcomp⟩
/-- **BKM09 `2 ^ (c * √m)` Subexponential Specialization of Theorem 26 (`bkm09_thm26_sqrt_exp_corollary`):**
Instantiates `bkm09_thm26_subexp_polylog_to_poly_output_advice` at `t(m) = 2^(c * Nat.sqrt m)` (`D = 2^(2c(d+1)+1)`). -/
theorem bkm09_thm26_sqrt_exp_corollary {L : Word → Bool}
    (conjN : Word → Word) (hconj : CorePolyTimeFn conjN) (d c ca a : Nat)
    (hconj_spec : ∀ n ψs, 1 ≤ n → ψs.length = n → (∀ ψ ∈ ψs, ψ.length = n) →
      (L (conjN (packWordList ψs)) = true ↔ ∀ ψ ∈ ψs, L ψ = true))
    (hconj_len : ∀ n ψs, 1 ≤ n → ψs.length = n → (∀ ψ ∈ ψs, ψ.length = n) →
      (conjN (packWordList ψs)).length ≤ d * (n + 1) ^ 2)
    (f : InputAdvicePS L (fun m => ca * (Nat.log2 (m + 2) + 1) ^ a))
    (hf_tb : f.toSemantic.tBounded (fun m => 2 ^ (c * Nat.sqrt m))) :
    ∃ (cA dA cS : Nat) (g : AdviceProofSystemFor L (fun n => cA * (n + 1) ^ dA)),
      ∀ x : Word, L x = true → ∃ pf : Word,
        pf.length ≤ cS * (x.length + 1) ^ 2 + 2 ^ (c * Nat.sqrt (d * (x.length + 1) ^ 2)) ∧ g.accepts x pf = true := by
  refine bkm09_thm26_subexp_polylog_to_poly_output_advice (D := 2 ^ (2 * c * (d + 1) + 1)) conjN hconj d hconj_spec
    hconj_len (Nat.one_le_pow _ 2 (by omega)) (fun m => 2 ^ (c * Nat.sqrt m))
    (fun huv => Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left c (Nat.sqrt_le_sqrt huv))) (fun n hn => ?_) f hf_tb
  have hsq : Nat.sqrt (d * (n + 1) ^ 2) ≤ (d + 1) * (n + 1) := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by nlinarith))
  have hexp : c * Nat.sqrt (d * (n + 1) ^ 2) + 1 ≤ (2 * c * (d + 1) + 1) * n := by
    have := Nat.mul_le_mul_left c (Nat.le_trans hsq (Nat.mul_le_mul_left (d + 1) (by omega : n + 1 ≤ 2 * n))); nlinarith
  have h1 : 2 ^ (c * Nat.sqrt (d * (n + 1) ^ 2)) + 1 ≤ 2 ^ (c * Nat.sqrt (d * (n + 1) ^ 2) + 1) := by
    rw [Nat.pow_succ 2]; have := Nat.one_le_pow (c * Nat.sqrt (d * (n + 1) ^ 2)) 2 (by omega); omega
  exact Nat.le_trans h1 (by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) hexp)
/-- Unbounded-arity conjunction closure `A^∧` encoded as `pairWord 1^n (packWordList [x_1, …, x_n])`. -/
def andClosureLang (A : Word → Bool) (z : Word) : Bool :=
  isPackOfLen (fstWord z).length (sndWord z) &&
    ((List.range (fstWord z).length).all fun r => A (getPackedSlot r (sndWord z)))
/-- **Unconditional `∧`-Non-Closure of `PS/1` and `PS/log` (`NIC[log, poly]`) via Theorem 26 & Theorem 15(1):**
There exists `A ∈ NIC[log, poly]` (poly-bounded `PS/1`-in & `PS/log`-in) whose conjunction closure `andClosureLang A`
has NO poly-bounded `PS/1`-in or `PS/log`-in (`¬InNICLogPoly (andClosureLang A)`). -/
theorem bkm09_thm26_unconditional_ps_log_and_nonclosure :
    ∃ A : Word → Bool,
      (∃ f : InputAdvicePS A (fun _ => 1), f.toSemantic.IsPolyBounded) ∧
      (∃ c : Nat, ∃ f : SelectorAdvicePS A (kLogBound c), f.toSemantic.IsPolyBounded) ∧
      InNICLogPoly A ∧ ¬InNICLogPoly (andClosureLang A) ∧
      ¬(∃ f : InputAdvicePS (andClosureLang A) (fun _ => 1), f.toSemantic.IsPolyBounded) ∧
      ¬(∃ c : Nat, ∃ f : SelectorAdvicePS (andClosureLang A) (kLogBound c), f.toSemantic.IsPolyBounded) := by
  obtain ⟨A, hAnic, hAnot2⟩ := bkm09_thm15_1_not_nic_log_subset_np_poly_fixed 2
  have hNotAnd : ¬InNICLogPoly (andClosureLang A) := fun hAndNic => by
    obtain ⟨f, ct, dt, hftb⟩ := (bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly _).1.mpr
      ((bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly _).2.1.mpr hAndNic)
    let conjN : Word → Word := fun wsP => pairWord (List.replicate (fstWord wsP).length true) wsP
    have hcspec : ∀ n ψs, 1 ≤ n → ψs.length = n → (∀ ψ ∈ ψs, ψ.length = n) →
        (andClosureLang A (conjN (packWordList ψs)) = true ↔ ∀ ψ ∈ ψs, A ψ = true) := fun n ψs _ hlen hml => by
      cases ψs with | nil => simp at hlen; omega | cons ψ₀ rest =>
        have h0 := hml ψ₀ List.mem_cons_self
        have hfst : fstWord (packWordList (ψ₀ :: rest)) = ψ₀ := fstWord_pairWord _ _
        simp only [andClosureLang, conjN, fstWord_pairWord, sndWord_pairWord, hfst,
          List.length_replicate, h0, Bool.and_eq_true, List.all_eq_true, List.mem_range]
        exact ⟨fun ⟨_, hall⟩ ψ hψ => let ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp hψ
            by simpa [hreq, getPackedSlot_packWordList (ψ₀ :: rest) r hr] using hall r (by omega),
          fun hall => ⟨by rw [← hlen]; exact isPackOfLen_packWordList _, fun r hr => by
            rw [getPackedSlot_packWordList (ψ₀ :: rest) r (by omega)]; exact hall _ (List.getElem_mem _)⟩⟩
    have hclen : ∀ n ψs, 1 ≤ n → ψs.length = n → (∀ ψ ∈ ψs, ψ.length = n) →
        (conjN (packWordList ψs)).length ≤ 3 * (n + 1) ^ 2 := fun n ψs _ hlen hml => by
      cases ψs with | nil => simp at hlen; omega | cons ψ₀ rest =>
        have h0 := hml ψ₀ List.mem_cons_self
        have hfst : fstWord (packWordList (ψ₀ :: rest)) = ψ₀ := fstWord_pairWord _ _
        have hpk := packWordList_length_le n (ψ₀ :: rest) fun ψ hψ => Nat.le_of_eq (hml ψ hψ)
        dsimp only [conjN]; rw [pairWord_length, hfst, List.length_replicate, h0]; rw [hlen] at hpk; nlinarith
    let C0 := ct * 4 ^ dt; let N0 := 2 ^ (C0 + 2 * dt + 6)
    have hquad : ∀ k : Nat, ct * (3 * (k + 1) ^ 2 + 1) ^ dt ≤ C0 * (k + 1) ^ (2 * dt) := fun k => by
      have := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
      have h2 := Nat.pow_le_pow_left (show 3 * (k + 1) ^ 2 + 1 ≤ 4 * (k + 1) ^ 2 by nlinarith) dt
      rw [Nat.mul_pow, ← Nat.pow_mul] at h2; dsimp only [C0]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left ct h2
    obtain ⟨V, adv, hV, _, hadv1, hsound, hcomp⟩ := bkm09_thm26_core conjN (core_pair (core_toUnary core_fst) core_id) 3
      hcspec hclen (Nat.one_le_pow _ 2 (by omega)) (by omega : 1 ≤ 2) (fun m => ct * (m + 1) ^ dt) (fun _ => 1)
      (fun huv => Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) dt)) (fun _ => Nat.le_refl 1)
      (fun n hn => Nat.le_trans (Nat.add_le_add_right (hquad n) 1) (poly_add_one_le_two_pow_of_ge C0 (2 * dt) n hn))
      f hftb
    let B0 := C0 + 2 * dt + 1; let K := 2 * (4 * B0 + 5); let N1 := max N0 (2 ^ (2 * K + 5))
    have hadv_ev : ∀ n, N1 ≤ n → (adv n).length ≤ n ^ 2 := fun n hn => by
      have hn0 := Nat.le_trans (le_max_left ..) hn; have hnK := Nat.le_trans (le_max_right ..) hn
      have hlogM : Nat.log2 (ct * (3 * (n + 1) ^ 2 + 1) ^ dt + 1) + 1 ≤ B0 * (Nat.log2 (n + 1) + 1) := by
        have hlt := Nat.lt_of_le_of_lt (two_pow_log2_le (m := ct * (3 * (n + 1) ^ 2 + 1) ^ dt + 1) (by omega))
          (Nat.lt_of_le_of_lt (Nat.add_le_add_right (hquad n) 1) (poly_add_one_lt_two_pow_log C0 (2 * dt) n))
        have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt; dsimp only [B0]; omega
      have hKL := Nat.le_of_succ_le (log_lin_le_of_ge (2 * K) n hnK)
      have h1 : (adv n).length ≤ (n + 1) * (K * (Nat.log2 (n + 1) + 1)) :=
        Nat.le_trans (by simpa [Nat.mul_assoc] using hadv1 n hn0) (Nat.mul_le_mul_left _ (by dsimp only [K]; nlinarith))
      have hn1 : 1 ≤ n := Nat.le_trans (Nat.one_le_pow _ 2 (by omega)) hn0
      have hmul : (adv n).length ≤ n * (2 * K * (Nat.log2 (n + 1) + 1)) := by
        rw [show n * (2 * K * (Nat.log2 (n + 1) + 1)) = (2 * n) * (K * (Nat.log2 (n + 1) + 1)) by ring]
        exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by omega))
      exact Nat.le_trans hmul (by rw [Nat.pow_two]; exact Nat.mul_le_mul_left n hKL)
    exact hAnot2 (inNPWithAdvice_of_eventually_le hadv_ev ⟨V, 23 + C0, max 2 (2 * dt), adv, hV, fun _ => Nat.le_refl _,
      fun x => ⟨fun hAx => by
        obtain ⟨pf, hpl, hacc⟩ := hcomp x hAx; have hq := hquad x.length
        have := Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_left 2 (2 * dt))
        have := Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right 2 (2 * dt))
        exact ⟨pf, Nat.le_trans hpl (by rw [Nat.add_mul]; nlinarith), hacc⟩, fun ⟨pf, _, hacc⟩ => hsound x pf hacc⟩⟩)
  let h19A := bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly A
  let h19And := bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly (andClosureLang A)
  exact ⟨A, h19A.1.mpr (h19A.2.1.mpr hAnic), h19A.2.1.mpr hAnic, hAnic, hNotAnd,
    fun h => hNotAnd (h19And.2.1.mp (h19And.1.mp h)), fun h => hNotAnd (h19And.2.1.mp h)⟩
/-- **BKM09 `Book74` `NE ∩ coNE ≠ E` & `PS/log` `∧`-Non-Closure Synthesis Bridge:**
Proves `NE ∩ coNE ≠ E ↔ ∃ T tally ∈ (NP ∩ coNP) \ P` via `Book74` and pairs it with `PS/log` `∧`-non-closure. -/
theorem bkm09_book74_ne_inter_cone_ne_e_and_closure_bridge :
    ((∃ L : Book74.Language, Book74.InNE L ∧ Book74InCoNE L ∧ ¬Book74.InE L) ↔
     (∃ T : Book74.Language, Book74.IsTally T ∧ Book74.InNP T ∧ Book74.InNP (Book74TallyCompl T) ∧ ¬Book74.InP T)) ∧
    ((∃ L : Book74.Language, Book74.InNE L ∧ Book74InCoNE L ∧ ¬Book74.InE L) →
      ∃ A : Word → Bool, InNICLogPoly A ∧ ¬InNICLogPoly (andClosureLang A)) := by
  have htc : ∀ M : Book74.Language, Book74TallyCompl (Book74.toTally M) = Book74.toTally (fun w => !M w) := fun M =>
    funext fun u => by
      cases hu : Book74.isUnaryWord u
      · simp [Book74TallyCompl, Book74.toTally, hu]
      · rw [Book74.eq_unary_length_of_isUnaryWord hu]; simp [Book74TallyCompl, Book74.toTally]
  exact ⟨⟨fun ⟨L, hNE, hcoNE, hnotE⟩ => ⟨Book74.toTally L, Book74.isTally_toTally L,
        (Book74.inNE_iff_toTally_inNP L).mp hNE, by rw [htc]; exact (Book74.inNE_iff_toTally_inNP _).mp hcoNE,
        fun hP => hnotE ((Book74.inE_iff_toTally_inP L).mpr hP)⟩,
    fun ⟨T, hT, hNP, hcoNP, hnotP⟩ => ⟨Book74.fromTally T,
      (Book74.inNE_iff_toTally_inNP _).mpr (by rwa [Book74.toTally_fromTally hT]),
      (Book74.inNE_iff_toTally_inNP _).mpr (by rw [← htc, Book74.toTally_fromTally hT]; exact hcoNP),
      fun hE => hnotP (by have hP := (Book74.inE_iff_toTally_inP _).mp hE; rwa [Book74.toTally_fromTally hT] at hP)⟩⟩,
    fun _ => let ⟨A, _, _, hA, hNot, _, _⟩ := bkm09_thm26_unconditional_ps_log_and_nonclosure; ⟨A, hA, hNot⟩⟩
end PNP.BKM09TautAdviceCollapseAndConjTheorem

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BFP05UpwardPaddingAndWitnessSearchCore

/-!
# Buhrman–Fortnow–Pavan (2005) Derandomization Web, `ZPP` Equivalence, and Sharpness Witnesses

This module completes the main theorem package and sharpness separation witnesses for
Harry Buhrman, Lance Fortnow, and Aduri Pavan, *"Some Results on Derandomization"* (*Theory of
Computing Systems* 38(2):211–227, 2005, `doi:10.1007/s00224-004-1194-y`; STACS 2003,
`doi:10.1007/3-540-36494-3_20`):

1. **Zero-Error Las Vegas Equivalence (`Section 1`):**
   - Proves `bfp05_las_vegas_zpp_iff_rp_inter_corp : InLasVegasZPP L ↔ InRP L ∧ InCoRP L`
     constructively, compiling any `RP` and `co-RP` pair into a single shared-tape certifying
     Las Vegas pair `(pYes, pNo)` with disjoint acceptance events and success probability `≥ 1 / 2`.
2. **Advice-vs-Uniformity Hierarchy and Collapse Chains (`Section 2`):**
   - Defines polynomial-advice randomized classes `InBPPAdvice`, `InTotalGapBPPAdvice`, and
     deterministic advice `InPAdvice`.
   - Proves the exact promise-vs-uniform advice dichotomy: `PromiseBPP ⊆ PromiseP` derandomizes
     all `InBPPAdvice aLen` to `InPAdvice aLen` (`bfp05_promise_bpp_implies_bpp_advice_eq_p_advice`),
     while uniform `BPP = P` alone suffices for `InTotalGapBPPAdvice aLen`
     (`bfp05_uniform_bpp_implies_total_gap_bpp_advice_eq_p_advice`).
   - Proves the complete hypothesis implication chain `PromiseBPP ⊆ PromiseP ⇒ BPP = P ⇒ RP = P
     ⇔ co-RP = P ⇒ ZPP = P` and the `NP ⊆ BPP` collapse consequences.
3. **Flagship Master Package (`Section 3`):**
   - `bfp05_derandomization_master_web` packaging all four core BFP05 pillars:
     1. `ZPP = RP ∩ co-RP` and Adleman's `BPP ⊆ P/poly`;
     2. `PromiseBPPInPromiseP → BPP = P ∧ RP = P ∧ ZPP = P ∧ MA = NP`;
     3. `BPP = P → BPEXP = EXP ∧ RPEXP = EXP ∧ ZPEXP = EXP ∧ TotalGapMA = NP`;
     4. `NP ⊆ BPP → NP = RP ∧ co-NP = co-RP ∧ (RP = P → NP = P) ∧ (BPP = P → NP = P)`.
4. **Sharpness and Kernel-Verified (`decide`) Concrete Witnesses (`Section 4`):**
   - `bfp05_cheated_witness_breaks_total_bpp`: explicit `MA` verifier (`cheatedMAVerifier`)
     deciding `singletonTrueLang` that achieves `accProb = 1 ≥ 2/3` on `w_good = [true]` and
     `accProb = 0 ≤ 1/3` on every `x ∉ L`, yet yields `accProb = 1 / 2 ∉ [0, 1/3] ∪ [2/3, 1]`
     on the cheated witness `w_bad = [false]`.
   - `bfp05_sat_cert_filter_zero_false_pos_witness`: explicit unsatisfiable `CNF` `unsatCNF1`
     where even adversarial `BPP` bit-oracles achieve `acceptCount = 0` after deterministic
     `evalCNF` verification, contrasted with unique satisfaction on `satCNF2`.
   - `bfp05_adleman_universal_seed_n2_witness`: explicit 2-bit family (`4` inputs, `8` seeds,
     per-input error `1 / 8 < 1 / 4 = 2^{-2}`) and a single universal seed `r* = [false, false,
     true]` deciding all `4` inputs simultaneously.
   - `bfp05_padding_malformed_reject_witness`: explicit `decide` witnesses verifying canonical
     `encodePad`/`decodePad` acceptance and probability-`1` rejection of malformed and
     wrong-length padded words.
-/

namespace PNP

namespace BFP05DerandomizationWebAndSharpnessTheorem

open scoped BigOperators
open BFP05RandomizedAndPromiseModelCore
open BFP05UpwardPaddingAndWitnessSearchCore

/-! ## Section 1: Constructive Las Vegas Equivalence (`ZPP = RP ∩ co-RP`) -/

/-- Helper: `WordProg.andRepeat (PolyBound.const 1) rPoly p` evaluates `p` on the `rPoly(|x|)`-bit
prefix of the random tape `R`. -/
theorem andRepeat_one_eval (rPoly : PolyBound) (p : WordProg) (x R : Word) :
    (WordProg.andRepeat (PolyBound.const 1) rPoly p).eval (pairWord x R) =
      p.eval (pairWord x (R.take (rPoly.eval x.length))) := by
  simp [WordProg.eval, unpairWord_pairWord, PolyBound.eval_const, List.range_succ]

/-- Step-cost bound for the 1-trial coin-truncation wrapper `andRepeat (const 1) rPoly p`. -/
theorem andRepeat_one_steps_le {rPoly rShared T : PolyBound} {p : WordProg}
    (hrle : ∀ n, rPoly.eval n ≤ rShared.eval n)
    (hsteps : ∀ x r : Word, r.length = rPoly.eval x.length →
      p.steps (pairWord x r) ≤ T.eval x.length)
    (x R : Word) (hR : R.length = rShared.eval x.length) :
    (WordProg.andRepeat (PolyBound.const 1) rPoly p).steps (pairWord x R) ≤
      (((PolyBound.linear 2).add (rShared.add rPoly)).add (T.add (PolyBound.const 4))).eval x.length := by
  simp only [WordProg.steps, unpairWord_pairWord, pairWord_length, hR, PolyBound.eval_const,
    List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, zero_mul, List.drop_zero, add_zero, one_mul]
  have htake : (R.take (rPoly.eval x.length)).length = rPoly.eval x.length := by
    rw [List.length_take, hR]
    exact min_eq_left (hrle x.length)
  have hp := hsteps x _ htake
  have h1 := ((PolyBound.linear 2).add (rShared.add rPoly)).eval_add_le
    (T.add (PolyBound.const 4)) x.length
  have h2 := (PolyBound.linear 2).eval_add_le (rShared.add rPoly) x.length
  have h3 := rShared.eval_add_le rPoly x.length
  have h4 := T.eval_add_le (PolyBound.const 4) x.length
  simp only [PolyBound.eval_linear, PolyBound.eval_const] at h1 h2 h3 h4
  omega

/-- **Zero-Error Las Vegas Equivalence (`bfp05_las_vegas_zpp_iff_rp_inter_corp`):**
A language `L` has a polynomial-time certifying Las Vegas decider (`InLasVegasZPP L`) if and only
if it lies in `InRP L ∧ InCoRP L` (`InZPP L`). -/
theorem bfp05_las_vegas_zpp_iff_rp_inter_corp (L : Language) :
    InLasVegasZPP L ↔ InRP L ∧ InCoRP L := by
  constructor
  · rintro ⟨pYes, pNo, rPoly, T, hbounds, hprob⟩
    refine ⟨⟨pYes, rPoly, T, fun x r hr => (hbounds x r hr).1, fun x =>
      ⟨fun ht => ((hprob x).1 ht).1, fun hf => ((hprob x).2 hf).2⟩⟩, ?_⟩
    refine ⟨.not pNo, rPoly, T.add (PolyBound.const 1), ?_, ?_⟩
    · intro x r hr
      simp only [WordProg.steps]
      have h2 := (hbounds x r hr).2.1
      have ha := T.eval_add_le (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at ha
      omega
    · intro x
      rw [accProb_not]
      constructor
      · intro hLx
        rw [((hprob x).1 hLx).2]; norm_num
      · intro hLx
        linarith [((hprob x).2 hLx).1]
  · rintro ⟨⟨p₁, r₁, T₁, hs₁, hp₁⟩, ⟨p₂, r₂, T₂, hs₂, hp₂⟩⟩
    let rShared : PolyBound := r₁.add r₂
    have hr₁ : ∀ n, r₁.eval n ≤ rShared.eval n := fun n =>
      Nat.le_trans (Nat.le_add_right _ _) (r₁.eval_add_le r₂ n)
    have hr₂ : ∀ n, r₂.eval n ≤ rShared.eval n := fun n =>
      Nat.le_trans (Nat.le_add_left _ _) (r₁.eval_add_le r₂ n)
    let qYes : WordProg := WordProg.andRepeat (PolyBound.const 1) r₁ p₁
    let qNoRaw : WordProg := WordProg.andRepeat (PolyBound.const 1) r₂ (.not p₂)
    let qNo : WordProg := WordProg.and (.not qYes) qNoRaw
    let TYes : PolyBound :=
      ((PolyBound.linear 2).add (rShared.add r₁)).add (T₁.add (PolyBound.const 4))
    let TNoRaw : PolyBound :=
      ((PolyBound.linear 2).add (rShared.add r₂)).add ((T₂.add (PolyBound.const 1)).add (PolyBound.const 4))
    let TBoth : PolyBound := (TYes.add TNoRaw).add (PolyBound.const 2)
    have hs2not : ∀ x r : Word, r.length = r₂.eval x.length →
        (WordProg.not p₂).steps (pairWord x r) ≤ (T₂.add (PolyBound.const 1)).eval x.length := by
      intro x r hr
      simp only [WordProg.steps]
      have h2 := hs₂ x r hr
      have ha := T₂.eval_add_le (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at ha
      omega
    refine ⟨qYes, qNo, rShared, TBoth, ?_, ?_⟩
    · intro x R hR
      have hqYes_st : qYes.steps (pairWord x R) ≤ TYes.eval x.length :=
        andRepeat_one_steps_le hr₁ hs₁ x R hR
      have hqNoRaw_st : qNoRaw.steps (pairWord x R) ≤ TNoRaw.eval x.length :=
        andRepeat_one_steps_le hr₂ hs2not x R hR
      have ha1 := (TYes.add TNoRaw).eval_add_le (PolyBound.const 2) x.length
      have ha2 := TYes.eval_add_le TNoRaw x.length
      simp only [PolyBound.eval_const] at ha1 ha2
      refine ⟨by dsimp only [TBoth]; omega, ?_, ?_⟩
      · simp only [qNo, WordProg.steps]
        dsimp only [TBoth]; omega
      · simp only [qNo, WordProg.eval, Bool.and_eq_true, Bool.not_eq_true']
        rintro ⟨ht, hf, _⟩
        rw [ht] at hf
        exact Bool.noConfusion hf
    · intro x
      have haccYes : accProb qYes x (rShared.eval x.length) = accProb p₁ x (r₁.eval x.length) :=
        accProb_eq_of_take (hr₁ x.length) fun R _ => andRepeat_one_eval r₁ p₁ x R
      have haccNoRaw : accProb qNoRaw x (rShared.eval x.length) =
          accProb (WordProg.not p₂) x (r₂.eval x.length) :=
        accProb_eq_of_take (hr₂ x.length) fun R _ => andRepeat_one_eval r₂ (.not p₂) x R
      constructor
      · intro hLx
        refine ⟨by rw [haccYes]; exact (hp₁ x).1 hLx, ?_⟩
        have hnot2 : accProb (WordProg.not p₂) x (r₂.eval x.length) = 0 := by
          rw [accProb_not, (hp₂ x).1 hLx]; norm_num
        have hall_false : ∀ R : Word, R.length = rShared.eval x.length →
            qNoRaw.eval (pairWord x R) = false :=
          forall_reject_of_accProb_eq_zero (haccNoRaw.trans hnot2)
        exact accProb_eq_zero_of_forall fun R hR => by
          simp [qNo, WordProg.eval, hall_false R hR]
      · intro hLx
        have hzeroYes : accProb qYes x (rShared.eval x.length) = 0 :=
          haccYes.trans ((hp₁ x).2 hLx)
        have hall_false_yes : ∀ R : Word, R.length = rShared.eval x.length →
            qYes.eval (pairWord x R) = false :=
          forall_reject_of_accProb_eq_zero hzeroYes
        have hqNo_eq : accProb qNo x (rShared.eval x.length) =
            accProb qNoRaw x (rShared.eval x.length) := by
          unfold accProb acceptCount
          congr 3; ext r
          simp [qNo, WordProg.eval, hall_false_yes _ (natToBits_length _ _)]
        refine ⟨?_, hzeroYes⟩
        rw [hqNo_eq, haccNoRaw, accProb_not]
        linarith [(hp₂ x).2 hLx]

/-- Direct corollary equating `InLasVegasZPP L` and `InZPP L`. -/
theorem bfp05_las_vegas_iff_zpp (L : Language) : InLasVegasZPP L ↔ InZPP L :=
  bfp05_las_vegas_zpp_iff_rp_inter_corp L

/-! ## Section 2: Advice-vs-Uniformity Hierarchy and Collapse Chains -/

/-- Deterministic polynomial time with `aLen`-bit advice (`P / aLen`). -/
def InPAdvice (aLen : PolyBound) (L : Language) : Prop :=
  ∃ (D : WordProg) (T : PolyBound) (advice : Nat → Word),
    (∀ n : Nat, (advice n).length = aLen.eval n) ∧
    (∀ x a : Word, a.length = aLen.eval x.length →
      D.steps (pairWord x a) ≤ T.eval x.length) ∧
    (∀ x : Word, D.eval (pairWord x (advice x.length)) = L x)

/-- Bounded-error randomized polynomial time with `aLen`-bit advice (`BPP / aLen`).
Note that on wrong advice strings `a' ≠ advice |x|`, the acceptance probability is unconstrained
(creating the exact same promise barrier as cheated `MA` witnesses!). -/
def InBPPAdvice (aLen : PolyBound) (L : Language) : Prop :=
  ∃ (M : WordProg) (rPoly T : PolyBound) (advice : Nat → Word),
    (∀ n : Nat, (advice n).length = aLen.eval n) ∧
    (∀ x a r : Word, a.length = aLen.eval x.length →
      r.length = rPoly.eval (pairWord x a).length →
      M.steps (pairWord (pairWord x a) r) ≤ T.eval x.length) ∧
    (∀ x : Word,
      (L x = true →
        (2 : ℚ) / 3 ≤ accProb M (pairWord x (advice x.length))
          (rPoly.eval (pairWord x (advice x.length)).length)) ∧
      (L x = false →
        accProb M (pairWord x (advice x.length))
          (rPoly.eval (pairWord x (advice x.length)).length) ≤ (1 : ℚ) / 3))

/-- Total-gap randomized polynomial time with `aLen`-bit advice (`TotalGapBPP / aLen`):
the randomized machine obeys `[0, 1/3] ∪ [2/3, 1]` on EVERY `(x, a)` pair (not only on the true
advice string `advice |x|`). -/
def InTotalGapBPPAdvice (aLen : PolyBound) (L : Language) : Prop :=
  ∃ (M : WordProg) (rPoly T : PolyBound) (advice : Nat → Word),
    (∀ n : Nat, (advice n).length = aLen.eval n) ∧
    (∀ z r : Word, r.length = rPoly.eval z.length →
      M.steps (pairWord z r) ≤ T.eval z.length) ∧
    (∀ z : Word,
      (2 : ℚ) / 3 ≤ accProb M z (rPoly.eval z.length) ∨
      accProb M z (rPoly.eval z.length) ≤ (1 : ℚ) / 3) ∧
    (∀ x : Word,
      (L x = true →
        (2 : ℚ) / 3 ≤ accProb M (pairWord x (advice x.length))
          (rPoly.eval (pairWord x (advice x.length)).length)) ∧
      (L x = false →
        accProb M (pairWord x (advice x.length))
          (rPoly.eval (pairWord x (advice x.length)).length) ≤ (1 : ℚ) / 3))

/-- Every `InPAdvice aLen` language lies in `InPPoly`. -/
theorem bfp05_inPAdvice_subset_inPPoly {aLen : PolyBound} {L : Language}
    (h : InPAdvice aLen L) : InPPoly L := by
  rcases h with ⟨D, T, advice, hlen, hsteps, heval⟩
  exact ⟨D, aLen, T, advice, hlen, fun x => ⟨hsteps x _ (hlen x.length), heval x⟩⟩

/-- Every `InPAdvice aLen` language lies in `InTotalGapBPPAdvice aLen` via `pairLenGuardR` with `0`
coins. -/
theorem bfp05_inPAdvice_subset_inTotalGapBPPAdvice {aLen : PolyBound} {L : Language}
    (h : InPAdvice aLen L) : InTotalGapBPPAdvice aLen L := by
  rcases h with ⟨D, T, advice, hlen, hsteps, heval⟩
  let M := WordProg.pairLenGuardR aLen (.fstProj D)
  let T' := (PolyBound.linear 6).add T
  refine ⟨M, PolyBound.const 0, T', advice, hlen, ?_, ?_, ?_⟩
  · intro z r hr
    simp only [PolyBound.eval_const] at hr
    simp only [M, WordProg.steps, unpairWord_pairWord, pairWord_length, hr]
    cases hu : unpairWord z with
    | none =>
      simp only
      have ha := (PolyBound.linear 6).eval_add_le T z.length
      simp only [PolyBound.eval_linear] at ha
      dsimp only [T']; omega
    | some pr =>
      rcases pr with ⟨x, a⟩
      simp only
      by_cases ha_len : a.length = aLen.eval x.length
      · simp only [ha_len, ↓reduceIte]
        have hz : z = pairWord x a := unpairWord_sound z x a hu
        have hxle : x.length ≤ (pairWord x a).length := fst_le_pairWord_length x a
        have hD : D.steps z ≤ T.eval z.length := by
          rw [hz]
          exact Nat.le_trans (hsteps x a ha_len) (T.eval_mono hxle)
        have ha := (PolyBound.linear 6).eval_add_le T z.length
        simp only [PolyBound.eval_linear] at ha
        dsimp only [T']; omega
      · simp only [ha_len, ↓reduceIte]
        have ha := (PolyBound.linear 6).eval_add_le T z.length
        simp only [PolyBound.eval_linear] at ha
        dsimp only [T']; omega
  · intro z
    simp only [PolyBound.eval_const, accProb_zero_coins]
    split_ifs <;> [left; right] <;> norm_num
  · intro x
    have hal := hlen x.length
    simp only [PolyBound.eval_const, accProb_zero_coins, M, WordProg.eval, unpairWord_pairWord,
      hal, ↓reduceIte, heval x]
    constructor
    · intro ht; simp [ht]; norm_num
    · intro hf; simp [hf]

/-- Every `InTotalGapBPPAdvice aLen` language lies in `InBPPAdvice aLen`. -/
theorem bfp05_inTotalGapBPPAdvice_subset_inBPPAdvice {aLen : PolyBound} {L : Language}
    (h : InTotalGapBPPAdvice aLen L) : InBPPAdvice aLen L := by
  rcases h with ⟨M, rPoly, T, advice, hlen, hsteps, _, hprob⟩
  let lenBound : PolyBound := (PolyBound.linear 2).add (aLen.add (PolyBound.const 2))
  refine ⟨M, rPoly, T.comp lenBound, advice, hlen, ?_, hprob⟩
  intro x a r ha hr
  have h1 := hsteps (pairWord x a) r hr
  have hlen_le : (pairWord x a).length ≤ lenBound.eval x.length := by
    rw [pairWord_length, ha]
    have ha1 := (PolyBound.linear 2).eval_add_le (aLen.add (PolyBound.const 2)) x.length
    have ha2 := aLen.eval_add_le (PolyBound.const 2) x.length
    simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha1 ha2
    dsimp only [lenBound]; omega
  exact Nat.le_trans h1 (Nat.le_trans (T.eval_mono hlen_le) (T.eval_comp_le lenBound x.length))

/-- Every uniform `InP` language lies in `InPAdvice aLen` for any advice length `aLen`. -/
theorem bfp05_inP_subset_inPAdvice (aLen : PolyBound) {L : Language} (h : InP L) :
    InPAdvice aLen L := by
  rcases h with ⟨p, T, hp⟩
  refine ⟨.fstProj p, ((PolyBound.linear 3).add aLen).add T,
    fun n => List.replicate (aLen.eval n) false, fun _ => List.length_replicate, ?_, fun x => ?_⟩
  · intro x a ha
    simp only [WordProg.steps, unpairWord_pairWord, pairWord_length, ha]
    have hpx := (hp x).1
    have ha1 := ((PolyBound.linear 3).add aLen).eval_add_le T x.length
    have ha2 := (PolyBound.linear 3).eval_add_le aLen x.length
    simp only [PolyBound.eval_linear] at ha1 ha2
    omega
  · simp [WordProg.eval, unpairWord_pairWord, (hp x).2]

/-- **Promise Derandomization of Advice (`bfp05_promise_bpp_implies_bpp_advice_eq_p_advice`):**
Under `PromiseBPP ⊆ PromiseP`, `BPP / aLen = P / aLen` with the exact same advice length `aLen`. -/
theorem bfp05_promise_bpp_implies_bpp_advice_eq_p_advice
    (hProm : PromiseBPPInPromiseP) (aLen : PolyBound) (L : Language) :
    InBPPAdvice aLen L ↔ InPAdvice aLen L := by
  constructor
  · intro h
    rcases h with ⟨M, rPoly, T, advice, hlen, hsteps, hprob⟩
    obtain ⟨D, TD, hDsteps, hDyes, hDno⟩ :=
      hProm (maPromiseProblem M aLen rPoly) (maPromiseProblem_inPromiseBPP hsteps)
    let lenBound : PolyBound := (PolyBound.linear 2).add (aLen.add (PolyBound.const 2))
    refine ⟨D, TD.comp lenBound, advice, hlen, ?_, fun x => ?_⟩
    · intro x a ha
      have hlen_le : (pairWord x a).length ≤ lenBound.eval x.length := by
        rw [pairWord_length, ha]
        have ha1 := (PolyBound.linear 2).eval_add_le (aLen.add (PolyBound.const 2)) x.length
        have ha2 := aLen.eval_add_le (PolyBound.const 2) x.length
        simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha1 ha2
        dsimp only [lenBound]; omega
      exact Nat.le_trans (hDsteps _)
        (Nat.le_trans (TD.eval_mono hlen_le) (TD.eval_comp_le lenBound x.length))
    · cases hLx : L x with
      | true => exact hDyes _ ⟨x, advice x.length, rfl, hlen x.length, (hprob x).1 hLx⟩
      | false => exact hDno _ ⟨x, advice x.length, rfl, hlen x.length, (hprob x).2 hLx⟩
  · intro hP
    exact bfp05_inTotalGapBPPAdvice_subset_inBPPAdvice
      (bfp05_inPAdvice_subset_inTotalGapBPPAdvice hP)

/-- **Uniform `BPP = P` Derandomization of Total-Gap Advice
(`bfp05_uniform_bpp_implies_total_gap_bpp_advice_eq_p_advice`):**
Even under uniform `BPP = P` alone (without `PromiseBPP ⊆ PromiseP`),
`TotalGapBPP / aLen = P / aLen`. -/
theorem bfp05_uniform_bpp_implies_total_gap_bpp_advice_eq_p_advice
    (hBPP : ∀ L : Language, InBPP L → InP L) (aLen : PolyBound) (L : Language) :
    InTotalGapBPPAdvice aLen L ↔ InPAdvice aLen L := by
  constructor
  · intro h
    rcases h with ⟨M, rPoly, T, advice, hlen, hsteps, hgap, hprob⟩
    let LM : Language := fun z => decide ((2 : ℚ) / 3 ≤ accProb M z (rPoly.eval z.length))
    have hLM_bpp : InBPP LM := by
      refine ⟨M, rPoly, T, hsteps, fun z => ?_⟩
      constructor
      · intro ht; simp only [LM, decide_eq_true_eq] at ht; exact ht
      · intro hf
        simp only [LM, decide_eq_false_iff_not] at hf
        rcases hgap z with hge | hle
        · exact absurd hge hf
        · exact hle
    obtain ⟨D, TD, hD⟩ := hBPP LM hLM_bpp
    let lenBound : PolyBound := (PolyBound.linear 2).add (aLen.add (PolyBound.const 2))
    refine ⟨D, TD.comp lenBound, advice, hlen, ?_, fun x => ?_⟩
    · intro x a ha
      have hlen_le : (pairWord x a).length ≤ lenBound.eval x.length := by
        rw [pairWord_length, ha]
        have ha1 := (PolyBound.linear 2).eval_add_le (aLen.add (PolyBound.const 2)) x.length
        have ha2 := aLen.eval_add_le (PolyBound.const 2) x.length
        simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha1 ha2
        dsimp only [lenBound]; omega
      exact Nat.le_trans (hD _).1
        (Nat.le_trans (TD.eval_mono hlen_le) (TD.eval_comp_le lenBound x.length))
    · rw [(hD _).2]
      cases hLx : L x with
      | true =>
        simp only [LM, decide_eq_true_eq]
        exact (hprob x).1 hLx
      | false =>
        simp only [LM, decide_eq_false_iff_not]
        linarith [(hprob x).2 hLx]
  · exact bfp05_inPAdvice_subset_inTotalGapBPPAdvice

/-- Exact symmetry between `RP = P` and `co-RP = P` via complement closure of `InP`. -/
theorem bfp05_rp_eq_p_iff_corp_eq_p :
    (∀ L : Language, InRP L → InP L) ↔ (∀ L : Language, InCoRP L → InP L) := by
  constructor
  · intro hRP L hCoRP
    have h1 : InP (complLang L) := hRP (complLang L) ((inCoRP_iff_rp_compl L).mp hCoRP)
    have h2 := inP_compl h1
    have hcc : complLang (complLang L) = L := by funext x; simp [complLang]
    rwa [hcc] at h2
  · intro hCoRP L hRP
    have h1 : InP (complLang L) := hCoRP (complLang L) ((inRP_iff_coRP_compl L).mp hRP)
    have h2 := inP_compl h1
    have hcc : complLang (complLang L) = L := by funext x; simp [complLang]
    rwa [hcc] at h2

/-- Complete derandomization hypothesis implication chain:
`PromiseBPP ⊆ PromiseP ⇒ BPP = P ⇒ RP = P ⇔ co-RP = P ⇒ ZPP = P`. -/
theorem bfp05_derand_hypothesis_chain :
    (PromiseBPPInPromiseP → ∀ L : Language, InBPP L → InP L) ∧
    ((∀ L : Language, InBPP L → InP L) → ∀ L : Language, InRP L → InP L) ∧
    ((∀ L : Language, InRP L → InP L) ↔ ∀ L : Language, InCoRP L → InP L) ∧
    ((∀ L : Language, InRP L → InP L) → ∀ L : Language, InZPP L → InP L) :=
  ⟨fun hProm L hBPP => (bfp05_promise_bpp_implies_bpp_eq_p hProm L).mp hBPP,
   fun hBPP L hRP => hBPP L (inRP_subset_inBPP hRP),
   bfp05_rp_eq_p_iff_corp_eq_p,
   fun hRP L hZPP => hRP L hZPP.1⟩

/-- Under `NP ⊆ BPP`, `RP = P` is *equivalent* to `NP = P` (since `NP = RP` unconditionally under
`NP ⊆ BPP`). -/
theorem bfp05_np_subset_bpp_rp_eq_p_iff_np_eq_p
    (hNPBPP : ∀ L : Language, InNP L → InBPP L) :
    (∀ L : Language, InRP L → InP L) ↔ (∀ L : Language, InNP L → InP L) := by
  constructor
  · intro hRP L hNP
    exact hRP L ((bfp05_np_subset_bpp_implies_np_eq_rp hNPBPP L).mp hNP)
  · intro hNP L hRP
    exact hNP L (inRP_subset_inNP hRP)

/-! ## Section 3: Flagship Master Package (`bfp05_derandomization_master_web`) -/

/-- **Flagship Master Package (`bfp05_derandomization_master_web`):**
Unites the complete structural derandomization web of Buhrman, Fortnow, and Pavan (2005):
1. Constructive zero-error equivalence `LasVegasZPP = RP ∩ co-RP` and Adleman's non-uniform
   derandomization `BPP ⊆ P/poly`.
2. Promise derandomization `PromiseBPP ⊆ PromiseP` collapses `BPP = P`, `RP = P`, `ZPP = P`,
   `MA = NP`, and `BPP / aLen = P / aLen` for every polynomial advice bound `aLen`.
3. Uniform derandomization `BPP = P` alone (without `PromiseBPP ⊆ PromiseP`) collapses
   `BPEXP = EXP`, `RPEXP = EXP`, `ZPEXP = EXP`, `TotalGapMA = NP`, and
   `TotalGapBPP / aLen = P / aLen`.
4. `NP ⊆ BPP` collapses `NP = RP` and `co-NP = co-RP`, making `RP = P ↔ NP = P` and collapsing
   `NP = P` under either `RP = P` or `BPP = P` with zero promise assumption. -/
theorem bfp05_derandomization_master_web :
    -- (1) Zero-error Las Vegas equivalence and Adleman's `BPP ⊆ P/poly`
    ((∀ L : Language, InLasVegasZPP L ↔ InRP L ∧ InCoRP L) ∧
      (∀ L : Language, InBPP L → InPPoly L)) ∧
    -- (2) Promise derandomization `PromiseBPP ⊆ PromiseP` consequences
    (PromiseBPPInPromiseP →
      (∀ L : Language, InBPP L ↔ InP L) ∧
      (∀ L : Language, InRP L ↔ InP L) ∧
      (∀ L : Language, InZPP L ↔ InP L) ∧
      (∀ L : Language, InMA L ↔ InNP L) ∧
      (∀ (aLen : PolyBound) (L : Language), InBPPAdvice aLen L ↔ InPAdvice aLen L)) ∧
    -- (3) Uniform `BPP = P` upward exponential and total-gap consequences
    ((∀ L : Language, InBPP L → InP L) →
      (∀ L : Language, InBPEXP L ↔ InEXP L) ∧
      (∀ L : Language, InRPEXP L ↔ InEXP L) ∧
      (∀ L : Language, InZPEXP L ↔ InEXP L) ∧
      (∀ L : Language, InTotalGapMA L ↔ InNP L) ∧
      (∀ (aLen : PolyBound) (L : Language), InTotalGapBPPAdvice aLen L ↔ InPAdvice aLen L)) ∧
    -- (4) Ko–Zachos self-reducibility consequences of `NP ⊆ BPP`
    ((∀ L : Language, InNP L → InBPP L) →
      (∀ L : Language, InNP L ↔ InRP L) ∧
      (∀ L : Language, InCoNP L ↔ InCoRP L) ∧
      ((∀ L : Language, InRP L → InP L) → ∀ L : Language, InNP L ↔ InP L) ∧
      ((∀ L : Language, InBPP L → InP L) → ∀ L : Language, InNP L ↔ InP L)) :=
  ⟨⟨bfp05_las_vegas_zpp_iff_rp_inter_corp, fun _ h => bfp05_bpp_subset_ppoly h⟩,
   fun hProm =>
     ⟨bfp05_promise_bpp_implies_bpp_eq_p hProm,
      bfp05_promise_bpp_implies_rp_eq_p hProm,
      bfp05_promise_bpp_implies_zpp_eq_p hProm,
      bfp05_promise_bpp_implies_ma_eq_np hProm,
      bfp05_promise_bpp_implies_bpp_advice_eq_p_advice hProm⟩,
   fun hBPP =>
     ⟨bfp05_p_eq_bpp_implies_bpexp_eq_exp hBPP,
      bfp05_p_eq_rp_implies_rpexp_eq_exp (fun L hRP => hBPP L (inRP_subset_inBPP hRP)),
      bfp05_p_eq_zpp_implies_zpexp_eq_exp (fun L hZPP => hBPP L (inZPP_subset_inBPP hZPP)),
      bfp05_uniform_bpp_implies_total_gap_ma_eq_np hBPP,
      bfp05_uniform_bpp_implies_total_gap_bpp_advice_eq_p_advice hBPP⟩,
   fun hNPBPP =>
     ⟨bfp05_np_subset_bpp_implies_np_eq_rp hNPBPP,
      bfp05_np_subset_bpp_implies_conp_eq_corp hNPBPP,
      bfp05_np_subset_bpp_and_rp_eq_p_implies_p_eq_np hNPBPP,
      bfp05_np_subset_bpp_and_bpp_eq_p_implies_p_eq_np hNPBPP⟩⟩

/-! ## Section 4: Sharpness and Kernel-Verified (`decide`) Concrete Witnesses -/

/-- Concrete singleton language `{[true]}` used for the cheated-witness `MA` obstruction. -/
def singletonTrueLang : Language := fun x => decide (x = [true])

/-- Concrete `MA` verifier `cheatedMAVerifier` on `pairWord (pairWord x w) r`:
- if `x ≠ [true]`, rejects for every `(w, r)` (`accProb = 0 ≤ 1/3`);
- if `x = [true]` and `w = [true]` (honest witness), accepts for every `r` (`accProb = 1 ≥ 2/3`);
- if `x = [true]` and `w = [false]` (cheated witness), outputs bit `0` of `r` (`accProb = 1 / 2`),
  violating the `[0, 1/3] ∪ [2/3, 1]` total-`BPP` gap! -/
def cheatedMAVerifier : WordProg :=
  WordProg.and
    (.fstProj (.fstProj (.eqWord [true])))
    (.ite (.fstProj (.sndProj (.eqWord [true]))) (.const true) (.sndProj (.bitAt 0)))

/-- Kernel-verified (`decide`) acceptance counts for `cheatedMAVerifier` on honest, cheated, and
NO-instance inputs with `1` random bit (`2` equiprobable coin outcomes). -/
theorem cheatedMAVerifier_counts_decide :
    acceptCount cheatedMAVerifier (pairWord [true] [true]) 1 = 2 ∧
    acceptCount cheatedMAVerifier (pairWord [true] [false]) 1 = 1 ∧
    acceptCount cheatedMAVerifier (pairWord [false] [true]) 1 = 0 ∧
    acceptCount cheatedMAVerifier (pairWord [false] [false]) 1 = 0 := by
  decide

/-- **Sharpness Witness 1 (`bfp05_cheated_witness_breaks_total_bpp`):**
`cheatedMAVerifier` is a valid polynomial-time `InMA` verifier for `singletonTrueLang` (achieving
`accProb = 1 ≥ 2/3` on `w_good = [true]` for `x = [true]` and `accProb = 0 ≤ 1/3` for every
`x ≠ [true]` and every witness `w`), yet on the cheated witness `w_bad = [false]` for `x = [true]`,
`accProb = 1 / 2 ∉ [0, 1/3] ∪ [2/3, 1]` — exhibiting why uniform `BPP = P` does not directly
derandomize arbitrary `MA` verifiers without either `PromiseBPP ⊆ PromiseP` or a total-gap check. -/
theorem bfp05_cheated_witness_breaks_total_bpp :
    InMA singletonTrueLang ∧
    accProb cheatedMAVerifier (pairWord [true] [true]) 1 = 1 ∧
    accProb cheatedMAVerifier (pairWord [true] [false]) 1 = (1 : ℚ) / 2 ∧
    ¬ ((2 : ℚ) / 3 ≤ accProb cheatedMAVerifier (pairWord [true] [false]) 1 ∨
        accProb cheatedMAVerifier (pairWord [true] [false]) 1 ≤ (1 : ℚ) / 3) := by
  have hc := cheatedMAVerifier_counts_decide
  have hprob_good : accProb cheatedMAVerifier (pairWord [true] [true]) 1 = 1 := by
    unfold accProb; rw [hc.1]; norm_num
  have hprob_bad : accProb cheatedMAVerifier (pairWord [true] [false]) 1 = (1 : ℚ) / 2 := by
    unfold accProb; rw [hc.2.1]; norm_num
  refine ⟨?_, hprob_good, hprob_bad, ?_⟩
  · refine ⟨cheatedMAVerifier, PolyBound.const 1, PolyBound.const 1, PolyBound.linear 50, ?_, ?_⟩
    · intro x w r hw hr
      simp only [PolyBound.eval_const] at hw hr
      by_cases hwt : w = [true]
      · subst hwt
        simp only [cheatedMAVerifier, WordProg.steps, WordProg.eval, unpairWord_pairWord,
          pairWord_length, hr, PolyBound.eval_linear, List.length_singleton, decide_true, ↓reduceIte]
        omega
      · have hceval :
            (WordProg.fstProj (WordProg.sndProj (WordProg.eqWord [true]))).eval
              (pairWord (pairWord x w) r) = false := by
          simp [WordProg.eval, hwt]
        simp only [cheatedMAVerifier, WordProg.steps, hceval, Bool.false_eq_true, ↓reduceIte,
          unpairWord_pairWord, pairWord_length, hw, hr, PolyBound.eval_linear,
          List.length_singleton]
        omega
    · intro x
      simp only [PolyBound.eval_const]
      constructor
      · intro hLx
        simp only [singletonTrueLang, decide_eq_true_eq] at hLx
        subst hLx
        refine ⟨[true], rfl, ?_⟩
        rw [hprob_good]; norm_num
      · intro hLx w _
        simp only [singletonTrueLang, decide_eq_false_iff_not] at hLx
        have hzero : accProb cheatedMAVerifier (pairWord x w) 1 = 0 :=
          accProb_eq_zero_of_forall fun r _ => by
            simp [cheatedMAVerifier, WordProg.eval, unpairWord_pairWord, hLx]
        rw [hzero]; norm_num
  · rw [hprob_bad]
    rintro (hge | hle) <;> linarith

/-- Concrete unsatisfiable 1-variable 2-clause `CNF`: `x_0 ∧ ¬ x_0`. -/
def unsatCNF1 : SizedCNF := ⟨1, [[⟨0, true⟩], [⟨0, false⟩]]⟩

/-- Concrete satisfiable 2-variable 3-clause `CNF` uniquely satisfied by `[true, true]`. -/
def satCNF2 : SizedCNF :=
  ⟨2, [[⟨0, true⟩, ⟨1, false⟩], [⟨0, false⟩, ⟨1, true⟩], [⟨0, true⟩, ⟨1, true⟩]]⟩

/-- Adversarial constant-`true` bit-oracle used to test `prefixSearch` soundness on `unsatCNF1`. -/
def adversarialTrueOracle : WordProg := WordProg.const true

/-- Adversarial random coin-flip bit-oracle used to test `prefixSearch` soundness on `unsatCNF1`. -/
def adversarialFlipOracle : WordProg := WordProg.sndProj (.bitAt 0)

/-- **Sharpness Witness 2 (`bfp05_sat_cert_filter_zero_false_pos_witness`):**
Kernel-verified (`decide`) demonstration of zero false positives in Ko–Zachos `CNF-SAT` witness
search:
- `unsatCNF1` is unsatisfiable (`decideCNF unsatCNF1 = false` and `evalCNF unsatCNF1 α = false` on
  every 1-bit assignment);
- even when driven by adversarial bit-oracles (`adversarialTrueOracle` or `adversarialFlipOracle`),
  `WordProg.prefixSearch` with final deterministic `WordProg.cnfEval` check has `acceptCount = 0`
  (`accProb = 0`, strict `RP` one-sidedness!);
- on `satCNF2`, `decideCNF satCNF2 = true`, `[true, true]` is the unique satisfying assignment,
  and `prefixSearch` with `adversarialTrueOracle` accepts with probability `1`. -/
theorem bfp05_sat_cert_filter_zero_false_pos_witness :
    decideCNF unsatCNF1 = false ∧
    evalCNF unsatCNF1 [false] = false ∧
    evalCNF unsatCNF1 [true] = false ∧
    acceptCount
      (WordProg.prefixSearch (PolyBound.const 1) (PolyBound.const 1) (PolyBound.const 1)
        .cnfEval adversarialTrueOracle) (encodeCNF unsatCNF1) 1 = 0 ∧
    acceptCount
      (WordProg.prefixSearch (PolyBound.const 1) (PolyBound.const 1) (PolyBound.const 1)
        .cnfEval adversarialFlipOracle) (encodeCNF unsatCNF1) 1 = 0 ∧
    decideCNF satCNF2 = true ∧
    evalCNF satCNF2 [true, true] = true ∧
    evalCNF satCNF2 [false, false] = false ∧
    evalCNF satCNF2 [true, false] = false ∧
    evalCNF satCNF2 [false, true] = false ∧
    acceptCount
      (WordProg.prefixSearch (PolyBound.const 2) (PolyBound.const 1) (PolyBound.const 1)
        .cnfEval adversarialTrueOracle) (encodeCNF satCNF2) 2 = 4 := by
  decide

/-- Target 2-bit conjunction language `and2Lang x := x[0] ∧ x[1]` for the concrete `n = 2` Adleman
universal-seed witness. -/
def and2Lang : Language := fun x => x.getD 0 false && x.getD 1 false

/-- Concrete 3-bit randomized decider for `and2Lang` on `{0, 1}^2`: errs on *exactly one* of the
`8` seeds for each input `x ∈ {0, 1}^2` (specifically when `r = [x₀, x₁, false]`, giving error
`1 / 8 < 1 / 4 = 2 ^ (-2)`), while every seed with `r₂ = true` decides all `4` inputs correctly. -/
def adlemanDemoProg : WordProg :=
  let correct : WordProg :=
    WordProg.and (.fstProj (.bitAt 0)) (.fstProj (.bitAt 1))
  let bit0Match : WordProg :=
    WordProg.ite (.fstProj (.bitAt 0)) (.sndProj (.bitAt 0)) (.not (.sndProj (.bitAt 0)))
  let bit1Match : WordProg :=
    WordProg.ite (.fstProj (.bitAt 1)) (.sndProj (.bitAt 1)) (.not (.sndProj (.bitAt 1)))
  let isBadSeed : WordProg :=
    WordProg.and (WordProg.and bit0Match bit1Match) (.not (.sndProj (.bitAt 2)))
  WordProg.ite isBadSeed (.not correct) correct

/-- Concrete universal advice seed `r* = [false, false, true]` of length `3` for `adlemanDemoProg`. -/
def adlemanUniversalSeed : Word := [false, false, true]

/-- **Sharpness Witness 3 (`bfp05_adleman_universal_seed_n2_witness`):**
Kernel-verified (`decide`) concrete instantiation of Adleman's theorem on `{0, 1}^2`:
- each of the `4` inputs of length `2` has error count `1` out of `8` seeds (acceptance counts
  `1, 1, 1, 7` matching target outputs `false, false, false, true`, i.e. error `1 / 8 < 2^{-2}`);
- the single universal advice seed `adlemanUniversalSeed = [false, false, true]` simultaneously
  decides all `4` inputs of length `2` with zero errors. -/
theorem bfp05_adleman_universal_seed_n2_witness :
    acceptCount adlemanDemoProg [false, false] 3 = 1 ∧
    acceptCount adlemanDemoProg [false, true] 3 = 1 ∧
    acceptCount adlemanDemoProg [true, false] 3 = 1 ∧
    acceptCount adlemanDemoProg [true, true] 3 = 7 ∧
    adlemanDemoProg.eval (pairWord [false, false] adlemanUniversalSeed) =
      and2Lang [false, false] ∧
    adlemanDemoProg.eval (pairWord [false, true] adlemanUniversalSeed) =
      and2Lang [false, true] ∧
    adlemanDemoProg.eval (pairWord [true, false] adlemanUniversalSeed) =
      and2Lang [true, false] ∧
    adlemanDemoProg.eval (pairWord [true, true] adlemanUniversalSeed) =
      and2Lang [true, true] := by
  decide

/-- **Sharpness Witness 4 (`bfp05_padding_malformed_reject_witness`):**
Kernel-verified (`decide`) witness for total-language exponential padding:
- `decodePad` uniquely recovers `([true, false], 2)` from `encodePad [true, false] 2`;
- malformed words with no `false` delimiter (`[true, true, true]`) or wrong padding length
  (`encodePad [true, false] 1` for `padPoly = const 1`, which requires `2 ^ 1 = 2` trailing ones)
  yield `acceptCount = 0` (`accProb = 0 ≤ 1/3`), preserving the total-`BPP` gap;
- the canonical well-formed padded word `encodePad [true, false] 2` yields `acceptCount = 16`
  (`accProb = 1`) over `4`-bit random tapes. -/
theorem bfp05_padding_malformed_reject_witness :
    decodePad (encodePad [true, false] 2) = some ([true, false], 2) ∧
    decodePad [true, true, true] = none ∧
    acceptCount (WordProg.unpadExp (PolyBound.const 1) (PolyBound.const 0) (.const true))
      [true, true, true] 4 = 0 ∧
    acceptCount (WordProg.unpadExp (PolyBound.const 1) (PolyBound.const 0) (.const true))
      (encodePad [true, false] 1) 4 = 0 ∧
    acceptCount (WordProg.unpadExp (PolyBound.const 1) (PolyBound.const 0) (.const true))
      (encodePad [true, false] 2) 4 = 16 := by
  decide

end BFP05DerandomizationWebAndSharpnessTheorem

end PNP

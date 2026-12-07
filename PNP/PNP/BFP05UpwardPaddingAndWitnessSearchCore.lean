/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BFP05RandomizedAndPromiseModelCore

/-!
# Upward Exponential Padding, Promise vs. Total-Gap `MA` Collapse, and Ko–Zachos Witness Search

This module formalizes the three core structural derandomization and self-reducibility engines of
Harry Buhrman, Lance Fortnow, and Aduri Pavan, *"Some Results on Derandomization"* (*Theory of
Computing Systems* 38(2):211–227, 2005, `doi:10.1007/s00224-004-1194-y`; STACS 2003,
`doi:10.1007/3-540-36494-3_20`):

1. **Total-Language Exponential Padding (`Section 1`):**
   - Defines `padExpLang padPoly L` (`⟨x, 1^{2^{padPoly(|x|)}}⟩`), proves malformed encodings are
     rejected deterministically with probability `1` (`accProb = 0`) so the padded language is a
     *total* `BPP` (resp. `RP`, `co-RP`, `ZPP`) language rather than merely a promise problem.
   - Proves the upward exponential derandomization theorems:
     * `bfp05_p_eq_bpp_implies_bpexp_eq_exp`: `(∀ L, InBPP L → InP L) → ∀ L, InBPEXP L ↔ InEXP L`.
     * `bfp05_p_eq_rp_implies_rpexp_eq_exp`: `(∀ L, InRP L → InP L) → ∀ L, InRPEXP L ↔ InEXP L`.
     * `bfp05_p_eq_zpp_implies_zpexp_eq_exp`: `(∀ L, InZPP L → InP L) → ∀ L, InZPEXP L ↔ InEXP L`.
2. **Promise vs. Uniform Derandomization of `MA` (`Section 2`):**
   - Constructs `maPromiseProblem V wLen rPoly ∈ InPromiseBPP` for any `MA` verifier and proves
     `bfp05_promise_bpp_implies_ma_eq_np : PromiseBPPInPromiseP → ∀ L, InMA L ↔ InNP L`, together
     with `PromiseBPPInPromiseP → (BPP = P ∧ RP = P ∧ ZPP = P)`.
   - Proves `bfp05_uniform_bpp_implies_total_gap_ma_eq_np`: even under *uniform* `BPP = P` (without
     any promise derandomization assumption), `TotalGapMA = NP`.
3. **Ko–Zachos Self-Reducible Witness Search (`Section 3`):**
   - Defines the prefix-extension language `prefixLang V wLen` for any `NP` verifier `V`, proves
     `prefixLang_inNP` unconditionally, and proves the exact step-by-step finite-counting error
     bound (`prefixSearch_bad_card_le`) and zero-false-positive soundness
     (`prefixSearch_zero_false_positives`) for `WordProg.prefixSearch`.
   - Proves `bfp05_np_subset_bpp_implies_np_eq_rp : (∀ L, InNP L → InBPP L) → ∀ L, InNP L ↔ InRP L`,
     the dual `bfp05_np_subset_bpp_implies_conp_eq_corp`, the `P = NP` collapse corollaries under
     `RP = P` or `BPP = P`, and the explicit `CNF-SAT` specialization `bfp05_cnf_sat_bpp_implies_rp`.
-/

namespace PNP

namespace BFP05UpwardPaddingAndWitnessSearchCore

open scoped BigOperators
open BFP05RandomizedAndPromiseModelCore

/-! ## Section 1: Total-Language Exponential Padding (`BPP = P → BPEXP = EXP`) -/

/-- Unary exponential-padding language `padExpLang padPoly L`: accepts `y` iff `y` is the exact
canonical encoding `encodePad x (2 ^ padPoly.eval x.length)` of some word `x` with `L x = true`.
Every malformed word is deterministically excluded. -/
def padExpLang (padPoly : PolyBound) (L : Language) : Language := fun y =>
  match decodePad y with
  | some (x, m) => if m = 2 ^ (padPoly.eval x.length) then L x else false
  | none => false

/-- Evaluation of `padExpLang` on a well-formed padded word `encodePad x (2 ^ padPoly.eval |x|)`. -/
@[simp] theorem padExpLang_encodePad (padPoly : PolyBound) (L : Language) (x : Word) :
    padExpLang padPoly L (encodePad x (2 ^ (padPoly.eval x.length))) = L x := by
  simp [padExpLang, decodePad_encodePad]

/-- Evaluation of `padExpLang` on a malformed word: always `false`. -/
theorem padExpLang_malformed (padPoly : PolyBound) (L : Language) {y : Word}
    (hmal : ∀ x : Word, y ≠ encodePad x (2 ^ (padPoly.eval x.length))) :
    padExpLang padPoly L y = false := by
  unfold padExpLang
  cases hd : decodePad y with
  | none => rfl
  | some p =>
    rcases p with ⟨x, m⟩
    by_cases hm : m = 2 ^ (padPoly.eval x.length)
    · exfalso
      have hy : y = encodePad x m := decodePad_sound hd
      exact hmal x (hm ▸ hy)
    · simp [hm]

/-- Step-cost bound for `WordProg.unpadExp` whenever `padPoly` dominates both the coin exponent
`rExp.exponent` and the runtime exponent `T.exponent`: total steps on `(y, R)` with
`R.length = y.length + 1` are bounded linearly by `6 * (y.length + 1)`. -/
theorem unpadExp_steps_le {p : WordProg} {rExp T : ExpBound} {padPoly : PolyBound}
    (hrle : ∀ n : Nat, rExp.exponent.eval n ≤ padPoly.eval n)
    (htle : ∀ n : Nat, T.exponent.eval n ≤ padPoly.eval n)
    (hsteps : ∀ x r : Word, r.length = rExp.eval x.length →
      p.steps (pairWord x r) ≤ T.eval x.length)
    (y R : Word) (hR : R.length = (PolyBound.linear 1).eval y.length) :
    (WordProg.unpadExp padPoly rExp.exponent p).steps (pairWord y R) ≤
      (PolyBound.linear 6).eval y.length := by
  simp only [PolyBound.eval_linear, one_mul] at hR
  simp only [WordProg.steps, unpairWord_pairWord, pairWord_length, hR, PolyBound.eval_linear]
  cases hd : decodePad y with
  | none => simp only; omega
  | some pr =>
    rcases pr with ⟨x, m⟩
    by_cases hm : m = 2 ^ (padPoly.eval x.length)
    · simp only [hm, ↓reduceIte]
      have hy : y = encodePad x m := decodePad_sound hd
      have hylen : y.length = x.length + 1 + m := by rw [hy, encodePad_length]
      have hr_need : rExp.eval x.length ≤ R.length := by
        have h1 : rExp.eval x.length ≤ 2 ^ (padPoly.eval x.length) :=
          Nat.pow_le_pow_right (by omega) (hrle x.length)
        simp only [ExpBound.eval] at h1 ⊢
        omega
      have htake_len : (R.take (2 ^ (rExp.exponent.eval x.length))).length = rExp.eval x.length := by
        rw [List.length_take]
        simp only [ExpBound.eval] at hr_need ⊢
        omega
      have hpst : p.steps (pairWord x (R.take (2 ^ (rExp.exponent.eval x.length)))) ≤
          T.eval x.length := hsteps x _ htake_len
      have htle2 : T.eval x.length ≤ 2 ^ (padPoly.eval x.length) :=
        Nat.pow_le_pow_right (by omega) (htle x.length)
      omega
    · simp only [hm, ↓reduceIte]
      omega

/-- Exact acceptance probability of `WordProg.unpadExp`:
- on well-formed `y = encodePad x (2 ^ padPoly.eval |x|)`, it equals `accProb p x (rExp.eval |x|)`;
- on every malformed `y`, it equals `0` (deterministic rejection with probability `1`). -/
theorem unpadExp_accProb {p : WordProg} {rExp : ExpBound} {padPoly : PolyBound}
    (hrle : ∀ n : Nat, rExp.exponent.eval n ≤ padPoly.eval n) (y : Word) :
    accProb (WordProg.unpadExp padPoly rExp.exponent p) y ((PolyBound.linear 1).eval y.length) =
      match decodePad y with
      | some (x, m) =>
        if m = 2 ^ (padPoly.eval x.length) then accProb p x (rExp.eval x.length) else 0
      | none => 0 := by
  simp only [PolyBound.eval_linear, one_mul]
  cases hd : decodePad y with
  | none =>
    exact accProb_eq_zero_of_forall fun R _ => by
      simp [WordProg.eval, unpairWord_pairWord, hd]
  | some pr =>
    rcases pr with ⟨x, m⟩
    by_cases hm : m = 2 ^ (padPoly.eval x.length)
    · simp only [hm, ↓reduceIte]
      have hy : y = encodePad x m := decodePad_sound hd
      have hylen : y.length = x.length + 1 + m := by rw [hy, encodePad_length]
      have hle : rExp.eval x.length ≤ y.length + 1 := by
        have h1 : rExp.eval x.length ≤ 2 ^ (padPoly.eval x.length) :=
          Nat.pow_le_pow_right (by omega) (hrle x.length)
        omega
      exact accProb_eq_of_take hle fun R _ => by
        simp [WordProg.eval, unpairWord_pairWord, hd, hm, ExpBound.eval]
    · simp only [hm, ↓reduceIte]
      exact accProb_eq_zero_of_forall fun R _ => by
        simp [WordProg.eval, unpairWord_pairWord, hd, hm]

/-- **Total-Language Padding (`BPEXP → BPP`):**
For every `L ∈ InBPEXP`, there is an explicit padding exponent `padPoly` such that
`padExpLang padPoly L` is a *total* language in `InBPP` (preserving the `[0, 1/3] ∪ [2/3, 1]` gap
on every word by deterministically rejecting malformed encodings). -/
theorem bfp05_bpexp_pad_in_bpp {L : Language} (h : InBPEXP L) :
    ∃ padPoly : PolyBound, InBPP (padExpLang padPoly L) := by
  rcases h with ⟨p, rExp, T, hsteps, hprob⟩
  let padPoly : PolyBound := rExp.exponent.add T.exponent
  have hrle : ∀ n, rExp.exponent.eval n ≤ padPoly.eval n := fun n =>
    Nat.le_trans (Nat.le_add_right _ _) (rExp.exponent.eval_add_le T.exponent n)
  have htle : ∀ n, T.exponent.eval n ≤ padPoly.eval n := fun n =>
    Nat.le_trans (Nat.le_add_left _ _) (rExp.exponent.eval_add_le T.exponent n)
  refine ⟨padPoly, .unpadExp padPoly rExp.exponent p, PolyBound.linear 1, PolyBound.linear 6,
    unpadExp_steps_le hrle htle hsteps, fun y => ?_⟩
  rw [unpadExp_accProb hrle y]
  unfold padExpLang
  cases hd : decodePad y with
  | none =>
    simp only [Bool.false_eq_true, false_implies, true_and]
    intro _; norm_num
  | some pr =>
    rcases pr with ⟨x, m⟩
    by_cases hm : m = 2 ^ (padPoly.eval x.length)
    · simp only [hm, ↓reduceIte]
      exact hprob x
    · simp only [hm, ↓reduceIte, Bool.false_eq_true, false_implies, true_and]
      intro _; norm_num

/-- **Total-Language Padding (`RPEXP → RP`):**
For every `L ∈ InRPEXP`, there is an explicit padding exponent `padPoly` such that
`padExpLang padPoly L ∈ InRP`. -/
theorem bfp05_rpexp_pad_in_rp {L : Language} (h : InRPEXP L) :
    ∃ padPoly : PolyBound, InRP (padExpLang padPoly L) := by
  rcases h with ⟨p, rExp, T, hsteps, hprob⟩
  let padPoly : PolyBound := rExp.exponent.add T.exponent
  have hrle : ∀ n, rExp.exponent.eval n ≤ padPoly.eval n := fun n =>
    Nat.le_trans (Nat.le_add_right _ _) (rExp.exponent.eval_add_le T.exponent n)
  have htle : ∀ n, T.exponent.eval n ≤ padPoly.eval n := fun n =>
    Nat.le_trans (Nat.le_add_left _ _) (rExp.exponent.eval_add_le T.exponent n)
  refine ⟨padPoly, .unpadExp padPoly rExp.exponent p, PolyBound.linear 1, PolyBound.linear 6,
    unpadExp_steps_le hrle htle hsteps, fun y => ?_⟩
  rw [unpadExp_accProb hrle y]
  unfold padExpLang
  cases hd : decodePad y with
  | none =>
    simp
  | some pr =>
    rcases pr with ⟨x, m⟩
    by_cases hm : m = 2 ^ (padPoly.eval x.length)
    · simp only [hm, ↓reduceIte]
      exact hprob x
    · simp [hm]

/-- **Total-Language Padding (`co-RPEXP → co-RP`):**
For every `L ∈ InCoRPEXP`, any padding exponent `padPoly` dominating `rExp` and `T` places
`padExpLang padPoly L ∈ InCoRP` (since malformed strings are NO instances and reject with
probability `1`, giving `accProb = 0 ≤ 1 / 2`). -/
theorem bfp05_corpexp_pad_in_corp_of_ge {L : Language} {p : WordProg} {rExp T : ExpBound}
    {padPoly : PolyBound}
    (hrle : ∀ n, rExp.exponent.eval n ≤ padPoly.eval n)
    (htle : ∀ n, T.exponent.eval n ≤ padPoly.eval n)
    (hsteps : ∀ x r : Word, r.length = rExp.eval x.length →
      p.steps (pairWord x r) ≤ T.eval x.length)
    (hprob : ∀ x : Word,
      (L x = true → accProb p x (rExp.eval x.length) = 1) ∧
      (L x = false → accProb p x (rExp.eval x.length) ≤ (1 : ℚ) / 2)) :
    InCoRP (padExpLang padPoly L) := by
  refine ⟨.unpadExp padPoly rExp.exponent p, PolyBound.linear 1, PolyBound.linear 6,
    unpadExp_steps_le hrle htle hsteps, fun y => ?_⟩
  rw [unpadExp_accProb hrle y]
  unfold padExpLang
  cases hd : decodePad y with
  | none =>
    simp only [Bool.false_eq_true, false_implies, true_and]
    intro _; norm_num
  | some pr =>
    rcases pr with ⟨x, m⟩
    by_cases hm : m = 2 ^ (padPoly.eval x.length)
    · simp only [hm, ↓reduceIte]
      exact hprob x
    · simp only [hm, ↓reduceIte, Bool.false_eq_true, false_implies, true_and]
      intro _; norm_num

/-- **Total-Language Padding (`ZPEXP → ZPP`):**
For every `L ∈ InZPEXP`, a single shared padding exponent `padPoly` places
`padExpLang padPoly L ∈ InZPP`. -/
theorem bfp05_zpexp_pad_in_zpp {L : Language} (h : InZPEXP L) :
    ∃ padPoly : PolyBound, InZPP (padExpLang padPoly L) := by
  rcases h.1 with ⟨p₁, r₁, T₁, hs₁, hp₁⟩
  rcases h.2 with ⟨p₂, r₂, T₂, hs₂, hp₂⟩
  let padPoly : PolyBound := (r₁.exponent.add T₁.exponent).add (r₂.exponent.add T₂.exponent)
  have h1r : ∀ n, r₁.exponent.eval n ≤ padPoly.eval n := fun n => by
    have ha1 := r₁.exponent.eval_add_le T₁.exponent n
    have ha2 := (r₁.exponent.add T₁.exponent).eval_add_le (r₂.exponent.add T₂.exponent) n
    dsimp only [padPoly]; omega
  have h1t : ∀ n, T₁.exponent.eval n ≤ padPoly.eval n := fun n => by
    have ha1 := r₁.exponent.eval_add_le T₁.exponent n
    have ha2 := (r₁.exponent.add T₁.exponent).eval_add_le (r₂.exponent.add T₂.exponent) n
    dsimp only [padPoly]; omega
  have h2r : ∀ n, r₂.exponent.eval n ≤ padPoly.eval n := fun n => by
    have ha1 := r₂.exponent.eval_add_le T₂.exponent n
    have ha2 := (r₁.exponent.add T₁.exponent).eval_add_le (r₂.exponent.add T₂.exponent) n
    dsimp only [padPoly]; omega
  have h2t : ∀ n, T₂.exponent.eval n ≤ padPoly.eval n := fun n => by
    have ha1 := r₂.exponent.eval_add_le T₂.exponent n
    have ha2 := (r₁.exponent.add T₁.exponent).eval_add_le (r₂.exponent.add T₂.exponent) n
    dsimp only [padPoly]; omega
  refine ⟨padPoly, ?_, bfp05_corpexp_pad_in_corp_of_ge h2r h2t hs₂ hp₂⟩
  refine ⟨.unpadExp padPoly r₁.exponent p₁, PolyBound.linear 1, PolyBound.linear 6,
    unpadExp_steps_le h1r h1t hs₁, fun y => ?_⟩
  rw [unpadExp_accProb h1r y]
  unfold padExpLang
  cases hd : decodePad y with
  | none =>
    simp
  | some pr =>
    rcases pr with ⟨x, m⟩
    by_cases hm : m = 2 ^ (padPoly.eval x.length)
    · simp only [hm, ↓reduceIte]
      exact hp₁ x
    · simp [hm]

/-- **Deterministic Unpadding (`padExpLang padPoly L ∈ P → L ∈ EXP`):**
If a polynomial-time `WordProg` `D` decides `padExpLang padPoly L`, then `WordProg.padExpCall
padPoly D` decides `L` in deterministic exponential time (`InEXP`). -/
theorem bfp05_pad_in_p_implies_in_exp {padPoly : PolyBound} {L : Language}
    (hP : InP (padExpLang padPoly L)) : InEXP L := by
  rcases hP with ⟨D, TD, hD⟩
  let eLen : ExpBound := ⟨padPoly.add (PolyBound.linear 2)⟩
  let pTotal : PolyBound := (PolyBound.linear 1).add TD
  let TExp : ExpBound := eLen.polyComp pTotal
  refine ⟨.padExpCall padPoly D, TExp, fun x => ?_⟩
  set y := encodePad x (2 ^ (padPoly.eval x.length))
  have hylen : y.length ≤ eLen.eval x.length := by
    have hl : y.length = x.length + 1 + 2 ^ (padPoly.eval x.length) := encodePad_length x _
    have h1 : x.length + 1 ≤ 2 ^ (x.length + 1) := le_two_pow_self (x.length + 1)
    have hsum : 2 ^ (x.length + 1) + 2 ^ (padPoly.eval x.length) ≤
        2 ^ (padPoly.eval x.length + (x.length + 1) + 1) := by
      have ha : 2 ^ (x.length + 1) ≤ 2 ^ (padPoly.eval x.length + (x.length + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hb : 2 ^ (padPoly.eval x.length) ≤ 2 ^ (padPoly.eval x.length + (x.length + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ]; omega
    have hpa := padPoly.eval_add_le (PolyBound.linear 2) x.length
    simp only [PolyBound.eval_linear] at hpa
    have hexp : padPoly.eval x.length + (x.length + 1) + 1 ≤ eLen.exponent.eval x.length := by
      dsimp only [eLen]; omega
    exact Nat.le_trans (by omega) (Nat.le_trans hsum (Nat.pow_le_pow_right (by omega) hexp))
  refine ⟨?_, ?_⟩
  · simp only [WordProg.steps]
    have hDy := (hD y).1
    have hpa := (PolyBound.linear 1).eval_add_le TD y.length
    simp only [PolyBound.eval_linear, one_mul] at hpa
    have hstep1 : y.length + 1 + D.steps y ≤ pTotal.eval y.length := by
      dsimp only [pTotal]; omega
    exact Nat.le_trans hstep1
      (Nat.le_trans (pTotal.eval_mono hylen) (eLen.poly_of_exp_le pTotal x.length))
  · simp only [WordProg.eval]
    rw [(hD y).2]
    exact padExpLang_encodePad padPoly L x

/-- **Theorem 1a (`bfp05_p_eq_bpp_implies_bpexp_eq_exp`):**
Uniform derandomization `BPP = P` (without assuming `PromiseBPP = PromiseP`) implies upward
exponential derandomization `BPEXP = EXP`. -/
theorem bfp05_p_eq_bpp_implies_bpexp_eq_exp
    (hBPP : ∀ L : Language, InBPP L → InP L) :
    ∀ L : Language, InBPEXP L ↔ InEXP L := by
  intro L
  constructor
  · intro hL
    obtain ⟨padPoly, hPad⟩ := bfp05_bpexp_pad_in_bpp hL
    exact bfp05_pad_in_p_implies_in_exp (hBPP _ hPad)
  · exact inEXP_subset_inBPEXP

/-- **Theorem 1b (`bfp05_p_eq_rp_implies_rpexp_eq_exp`):**
Uniform one-sided derandomization `RP = P` implies upward exponential derandomization
`RPEXP = EXP`. -/
theorem bfp05_p_eq_rp_implies_rpexp_eq_exp
    (hRP : ∀ L : Language, InRP L → InP L) :
    ∀ L : Language, InRPEXP L ↔ InEXP L := by
  intro L
  constructor
  · intro hL
    obtain ⟨padPoly, hPad⟩ := bfp05_rpexp_pad_in_rp hL
    exact bfp05_pad_in_p_implies_in_exp (hRP _ hPad)
  · exact inEXP_subset_inRPEXP

/-- **Theorem 1c (`bfp05_p_eq_zpp_implies_zpexp_eq_exp`):**
Uniform zero-error derandomization `ZPP = P` implies upward exponential derandomization
`ZPEXP = EXP`. -/
theorem bfp05_p_eq_zpp_implies_zpexp_eq_exp
    (hZPP : ∀ L : Language, InZPP L → InP L) :
    ∀ L : Language, InZPEXP L ↔ InEXP L := by
  intro L
  constructor
  · intro hL
    obtain ⟨padPoly, hPad⟩ := bfp05_zpexp_pad_in_zpp hL
    exact bfp05_pad_in_p_implies_in_exp (hZPP _ hPad)
  · exact inEXP_subset_inZPEXP

/-! ## Section 2: Promise vs. Uniform Derandomization of `MA` -/

/-- The promise problem associated with an `MA` verifier `(V, wLen, rPoly)`:
- `yes z`: `z = pairWord x w` with `w.length = wLen(|x|)` and `accProb V z (rPoly |z|) ≥ 2 / 3`;
- `no z`: `z = pairWord x w` with `w.length = wLen(|x|)` and `accProb V z (rPoly |z|) ≤ 1 / 3`.
Intermediate acceptance probabilities `(1 / 3, 2 / 3)` on cheated witnesses fall strictly outside
the promise! -/
def maPromiseProblem (V : WordProg) (wLen rPoly : PolyBound) : PromiseProblem where
  yes := fun z =>
    ∃ x w : Word, z = pairWord x w ∧ w.length = wLen.eval x.length ∧
      (2 : ℚ) / 3 ≤ accProb V z (rPoly.eval z.length)
  no := fun z =>
    ∃ x w : Word, z = pairWord x w ∧ w.length = wLen.eval x.length ∧
      accProb V z (rPoly.eval z.length) ≤ (1 : ℚ) / 3
  disjoint := by
    intro z ⟨⟨_, _, _, _, hge⟩, ⟨_, _, _, _, hle⟩⟩
    linarith

/-- Every `MA` verifier induces a promise problem in `InPromiseBPP`, witnessed by
`WordProg.pairLenGuardR wLen V`. -/
theorem maPromiseProblem_inPromiseBPP {V : WordProg} {wLen rPoly T : PolyBound}
    (hsteps : ∀ x w r : Word, w.length = wLen.eval x.length →
      r.length = rPoly.eval (pairWord x w).length →
      V.steps (pairWord (pairWord x w) r) ≤ T.eval x.length) :
    InPromiseBPP (maPromiseProblem V wLen rPoly) := by
  let V' := WordProg.pairLenGuardR wLen V
  let T' := ((PolyBound.linear 3).add rPoly).add T
  refine ⟨V', rPoly, T', ?_, ?_, ?_⟩
  · intro z r hr
    simp only [V', WordProg.steps, unpairWord_pairWord, pairWord_length, hr]
    cases hu : unpairWord z with
    | none =>
      have ha1 := ((PolyBound.linear 3).add rPoly).eval_add_le T z.length
      have ha2 := (PolyBound.linear 3).eval_add_le rPoly z.length
      simp only [PolyBound.eval_linear] at ha1 ha2
      dsimp only [T']
      omega
    | some pr =>
      rcases pr with ⟨x, w⟩
      by_cases hw : w.length = wLen.eval x.length
      · simp only [hw, ↓reduceIte]
        have hz : z = pairWord x w := unpairWord_sound z x w hu
        have hxle : x.length ≤ (pairWord x w).length := fst_le_pairWord_length x w
        have hV : V.steps (pairWord z r) ≤ T.eval z.length := by
          rw [hz] at hr ⊢
          exact Nat.le_trans (hsteps x w r hw hr) (T.eval_mono hxle)
        have ha1 := ((PolyBound.linear 3).add rPoly).eval_add_le T z.length
        have ha2 := (PolyBound.linear 3).eval_add_le rPoly z.length
        simp only [PolyBound.eval_linear] at ha1 ha2
        dsimp only [T']
        omega
      · simp only [hw, ↓reduceIte]
        have ha1 := ((PolyBound.linear 3).add rPoly).eval_add_le T z.length
        have ha2 := (PolyBound.linear 3).eval_add_le rPoly z.length
        simp only [PolyBound.eval_linear] at ha1 ha2
        dsimp only [T']
        omega
  · intro z ⟨x, w, hz, hw, hge⟩
    have heq : accProb V' z (rPoly.eval z.length) = accProb V z (rPoly.eval z.length) := by
      unfold accProb acceptCount
      congr 3; ext r
      simp [V', WordProg.eval, hz, hw]
    rw [heq]; exact hge
  · intro z ⟨x, w, hz, hw, hle⟩
    have heq : accProb V' z (rPoly.eval z.length) = accProb V z (rPoly.eval z.length) := by
      unfold accProb acceptCount
      congr 3; ext r
      simp [V', WordProg.eval, hz, hw]
    rw [heq]; exact hle

/-- **Theorem 2a (`bfp05_promise_bpp_implies_ma_eq_np`):**
Promise derandomization `PromiseBPP ⊆ PromiseP` collapses `MA = NP`: a deterministic `PromiseP`
solver for `maPromiseProblem V wLen rPoly` directly serves as a deterministic `NP` verifier. -/
theorem bfp05_promise_bpp_implies_ma_eq_np (hProm : PromiseBPPInPromiseP) :
    ∀ L : Language, InMA L ↔ InNP L := by
  intro L
  constructor
  · intro hMA
    rcases hMA with ⟨V, wLen, rPoly, T, hsteps, hspec⟩
    obtain ⟨D, TD, hDsteps, hDyes, hDno⟩ :=
      hProm (maPromiseProblem V wLen rPoly) (maPromiseProblem_inPromiseBPP hsteps)
    let lenBound : PolyBound := (PolyBound.linear 2).add (wLen.add (PolyBound.const 2))
    refine ⟨D, wLen, TD.comp lenBound, ?_, ?_⟩
    · intro x w hw
      have h1 := hDsteps (pairWord x w)
      have hlen : (pairWord x w).length ≤ lenBound.eval x.length := by
        rw [pairWord_length, hw]
        have ha1 := (PolyBound.linear 2).eval_add_le (wLen.add (PolyBound.const 2)) x.length
        have ha2 := wLen.eval_add_le (PolyBound.const 2) x.length
        simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha1 ha2
        dsimp only [lenBound]; omega
      exact Nat.le_trans h1
        (Nat.le_trans (TD.eval_mono hlen) (TD.eval_comp_le lenBound x.length))
    · intro x
      rcases hspec x with ⟨ht, hf⟩
      constructor
      · intro hLx
        obtain ⟨w, hw, hge⟩ := ht hLx
        refine ⟨w, hw, hDyes (pairWord x w) ⟨x, w, rfl, hw, hge⟩⟩
      · rintro ⟨w, hw, hDw⟩
        cases hLx : L x with
        | true => rfl
        | false =>
          have hno := hDno (pairWord x w) ⟨x, w, rfl, hw, hf hLx w hw⟩
          rw [hDw] at hno
          exact Bool.noConfusion hno
  · exact inNP_subset_inMA

/-- Promise derandomization implies uniform `BPP = P`. -/
theorem bfp05_promise_bpp_implies_bpp_eq_p (hProm : PromiseBPPInPromiseP) :
    ∀ L : Language, InBPP L ↔ InP L := by
  intro L
  constructor
  · intro hBPP
    rcases hBPP with ⟨p, rPoly, T, hsteps, hprob⟩
    have hInProm : InPromiseBPP (languageToPromise L) :=
      ⟨p, rPoly, T, hsteps, fun x hx => (hprob x).1 hx, fun x hx => (hprob x).2 hx⟩
    obtain ⟨D, TD, hDsteps, hDyes, hDno⟩ := hProm (languageToPromise L) hInProm
    refine ⟨D, TD, fun x => ⟨hDsteps x, ?_⟩⟩
    cases hLx : L x with
    | true => exact hDyes x hLx
    | false => exact hDno x hLx
  · intro hP
    exact inRP_subset_inBPP (inP_subset_inRP hP)

/-- Promise derandomization implies `RP = P`. -/
theorem bfp05_promise_bpp_implies_rp_eq_p (hProm : PromiseBPPInPromiseP) :
    ∀ L : Language, InRP L ↔ InP L := fun L =>
  ⟨fun hRP => (bfp05_promise_bpp_implies_bpp_eq_p hProm L).mp (inRP_subset_inBPP hRP),
   inP_subset_inRP⟩

/-- Promise derandomization implies `ZPP = P`. -/
theorem bfp05_promise_bpp_implies_zpp_eq_p (hProm : PromiseBPPInPromiseP) :
    ∀ L : Language, InZPP L ↔ InP L := fun L =>
  ⟨fun hZPP => (bfp05_promise_bpp_implies_rp_eq_p hProm L).mp hZPP.1,
   inP_subset_inZPP⟩

/-- **Theorem 2b (`bfp05_uniform_bpp_implies_total_gap_ma_eq_np`):**
Even under *uniform* `BPP = P` alone (without `PromiseBPP = PromiseP`), every total-gap `MA`
language collapses to `NP`: because the verifier obeys `[0, 1/3] ∪ [2/3, 1]` on *all* strings `z`,
`z ↦ decide (2/3 ≤ accProb V z)` is a total `BPP` language, which `BPP = P` converts directly into
a deterministic polynomial-time `NP` verifier. -/
theorem bfp05_uniform_bpp_implies_total_gap_ma_eq_np
    (hBPP : ∀ L : Language, InBPP L → InP L) :
    ∀ L : Language, InTotalGapMA L ↔ InNP L := by
  intro L
  constructor
  · intro hTG
    rcases hTG with ⟨V, wLen, rPoly, T, hsteps, hgap, hspec⟩
    let LV : Language := fun z => decide ((2 : ℚ) / 3 ≤ accProb V z (rPoly.eval z.length))
    have hLV_bpp : InBPP LV := by
      refine ⟨V, rPoly, T, hsteps, fun z => ?_⟩
      constructor
      · intro ht
        simp only [LV, decide_eq_true_eq] at ht
        exact ht
      · intro hf
        simp only [LV, decide_eq_false_iff_not] at hf
        rcases hgap z with hge | hle
        · exact absurd hge hf
        · exact hle
    obtain ⟨D, TD, hD⟩ := hBPP LV hLV_bpp
    let lenBound : PolyBound := (PolyBound.linear 2).add (wLen.add (PolyBound.const 2))
    refine ⟨D, wLen, TD.comp lenBound, ?_, ?_⟩
    · intro x w hw
      have h1 := (hD (pairWord x w)).1
      have hlen : (pairWord x w).length ≤ lenBound.eval x.length := by
        rw [pairWord_length, hw]
        have ha1 := (PolyBound.linear 2).eval_add_le (wLen.add (PolyBound.const 2)) x.length
        have ha2 := wLen.eval_add_le (PolyBound.const 2) x.length
        simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha1 ha2
        dsimp only [lenBound]; omega
      exact Nat.le_trans h1
        (Nat.le_trans (TD.eval_mono hlen) (TD.eval_comp_le lenBound x.length))
    · intro x
      rcases hspec x with ⟨ht, hf⟩
      constructor
      · intro hLx
        obtain ⟨w, hw, hge⟩ := ht hLx
        refine ⟨w, hw, ?_⟩
        rw [(hD (pairWord x w)).2]
        simp [LV, hge]
      · rintro ⟨w, hw, hDw⟩
        rw [(hD (pairWord x w)).2] at hDw
        simp only [LV, decide_eq_true_eq] at hDw
        cases hLx : L x with
        | true => rfl
        | false =>
          have hle := hf hLx w hw
          linarith
  · exact inNP_subset_inTotalGapMA

/-! ## Section 3: Ko–Zachos Self-Reducible Witness Search (`NP ⊆ BPP → NP = RP`) -/

/-- Decidable check whether prefix `pref` can be extended by a `rem`-bit suffix to satisfy `V` on
`x`. -/
def hasValidSuffix (V : WordProg) (x pref : Word) (rem : Nat) : Bool :=
  (List.range (2 ^ rem)).any fun a => V.eval (pairWord x (pref ++ natToBits rem a))

/-- Exact specification of `hasValidSuffix`. -/
theorem hasValidSuffix_iff (V : WordProg) (x pref : Word) (rem : Nat) :
    hasValidSuffix V x pref rem = true ↔
      ∃ suff : Word, suff.length = rem ∧ V.eval (pairWord x (pref ++ suff)) = true := by
  unfold hasValidSuffix
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨natToBits rem a, natToBits_length rem a, ha⟩
  · rintro ⟨suff, hlen, hsuff⟩
    refine ⟨bitsToNat suff, by rw [← hlen]; exact bitsToNat_lt_two_pow suff, ?_⟩
    simpa [← hlen, natToBits_bitsToNat] using hsuff

/-- Extendability predicate for a partial witness `pref` of `V` on input `x` with target length
`wLen.eval x.length`. -/
def ExtendablePrefix (V : WordProg) (wLen : PolyBound) (x pref : Word) : Prop :=
  pref.length ≤ wLen.eval x.length ∧
    ∃ suff : Word, suff.length = wLen.eval x.length - pref.length ∧
      V.eval (pairWord x (pref ++ suff)) = true

/-- Total prefix-witness language `prefixLang V wLen`: accepts `z = pairWord x pref` iff `pref`
is extendable to a valid `wLen(|x|)`-bit witness for `V` on `x`. -/
def prefixLang (V : WordProg) (wLen : PolyBound) : Language := fun z =>
  match unpairWord z with
  | some (x, pref) =>
    if pref.length ≤ wLen.eval x.length then
      hasValidSuffix V x pref (wLen.eval x.length - pref.length)
    else false
  | none => false

/-- Characterization of `prefixLang V wLen` on paired inputs `pairWord x pref`. -/
theorem prefixLang_pairWord_iff (V : WordProg) (wLen : PolyBound) (x pref : Word) :
    prefixLang V wLen (pairWord x pref) = true ↔ ExtendablePrefix V wLen x pref := by
  unfold prefixLang ExtendablePrefix
  simp only [unpairWord_pairWord]
  by_cases hle : pref.length ≤ wLen.eval x.length
  · simp only [hle, ↓reduceIte, hasValidSuffix_iff, true_and]
  · simp only [hle, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    exact fun h => False.elim h

/-- Computable `Decidable` instance for `ExtendablePrefix` via `prefixLang_pairWord_iff`. -/
instance decidableExtendablePrefix (V : WordProg) (wLen : PolyBound) (x pref : Word) :
    Decidable (ExtendablePrefix V wLen x pref) :=
  decidable_of_iff (prefixLang V wLen (pairWord x pref) = true)
    (prefixLang_pairWord_iff V wLen x pref)

/-- Every `NP` verifier `(V, wLen, T)` yields a prefix-witness language `prefixLang V wLen ∈ InNP`
unconditionally, verified by `WordProg.prefixVerify wLen V`. -/
theorem prefixLang_inNP {V : WordProg} {wLen T : PolyBound}
    (hsteps : ∀ x w : Word, w.length = wLen.eval x.length →
      V.steps (pairWord x w) ≤ T.eval x.length) :
    InNP (prefixLang V wLen) := by
  let TV : PolyBound := ((PolyBound.linear 3).add wLen).add T
  refine ⟨.prefixVerify wLen V, wLen, TV, ?_, ?_⟩
  · intro z u hu
    simp only [WordProg.steps, unpairWord_pairWord, pairWord_length, hu]
    cases hz : unpairWord z with
    | none =>
      simp only
      have ha1 := ((PolyBound.linear 3).add wLen).eval_add_le T z.length
      have ha2 := (PolyBound.linear 3).eval_add_le wLen z.length
      simp only [PolyBound.eval_linear] at ha1 ha2
      dsimp only [TV]; omega
    | some pr =>
      rcases pr with ⟨x, pref⟩
      simp only
      split_ifs with hcond
      · have hxle : x.length ≤ z.length := (unpairWord_length_le hz).1
        have hwlen : (pref ++ u.take (wLen.eval x.length - pref.length)).length = wLen.eval x.length := by
          rw [List.length_append, List.length_take]
          omega
        have hV : V.steps (pairWord x (pref ++ u.take (wLen.eval x.length - pref.length))) ≤
            T.eval z.length :=
          Nat.le_trans (hsteps x _ hwlen) (T.eval_mono hxle)
        have ha1 := ((PolyBound.linear 3).add wLen).eval_add_le T z.length
        have ha2 := (PolyBound.linear 3).eval_add_le wLen z.length
        simp only [PolyBound.eval_linear] at ha1 ha2
        dsimp only [TV]; omega
      · have ha1 := ((PolyBound.linear 3).add wLen).eval_add_le T z.length
        have ha2 := (PolyBound.linear 3).eval_add_le wLen z.length
        simp only [PolyBound.eval_linear] at ha1 ha2
        dsimp only [TV]; omega
  · intro z
    unfold prefixLang
    simp only [WordProg.eval, unpairWord_pairWord]
    cases hz : unpairWord z with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro u _ h; exact False.elim h
    | some pr =>
      rcases pr with ⟨x, pref⟩
      simp only
      have hxle : x.length ≤ z.length := (unpairWord_length_le hz).1
      have hwmono : wLen.eval x.length ≤ wLen.eval z.length := wLen.eval_mono hxle
      by_cases hple : pref.length ≤ wLen.eval x.length
      · simp only [hple, ↓reduceIte, hasValidSuffix_iff]
        constructor
        · rintro ⟨suff, hsuff, hV⟩
          let u : Word := suff ++ List.replicate (wLen.eval z.length - suff.length) false
          have hulen : u.length = wLen.eval z.length := by
            simp only [u, List.length_append, List.length_replicate]; omega
          have hcond2 : wLen.eval x.length - pref.length ≤ u.length := by omega
          have htake : u.take (wLen.eval x.length - pref.length) = suff := by
            simp only [u]
            rw [List.take_append_of_le_length (by omega), ← hsuff, List.take_length]
          refine ⟨u, hulen, ?_⟩
          simp only [hcond2, and_self, ↓reduceIte, htake, hV]
        · rintro ⟨u, hulen, hV⟩
          have hcond2 : wLen.eval x.length - pref.length ≤ u.length := by omega
          simp only [hcond2, and_self, ↓reduceIte] at hV
          refine ⟨u.take (wLen.eval x.length - pref.length), ?_, hV⟩
          rw [List.length_take]; omega
      · simp only [hple, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro u _ hV
        simp only [false_and, ↓reduceIte] at hV
        exact Bool.noConfusion hV

/-- Splitting an extendable prefix strictly shorter than `wLen(|x|)`: at least one of
`pref ++ [true]` or `pref ++ [false]` is extendable! -/
theorem extendablePrefix_step {V : WordProg} {wLen : PolyBound} {x pref : Word}
    (hext : ExtendablePrefix V wLen x pref) (hlt : pref.length < wLen.eval x.length) :
    ExtendablePrefix V wLen x (pref ++ [true]) ∨ ExtendablePrefix V wLen x (pref ++ [false]) := by
  rcases hext with ⟨_, suff, hsuff, hV⟩
  cases suff with
  | nil => simp at hsuff; omega
  | cons b tl =>
    simp only [List.length_cons] at hsuff
    have hcat : pref ++ (b :: tl) = (pref ++ [b]) ++ tl := by simp
    rw [hcat] at hV
    cases b
    · right
      exact ⟨by simp; omega, tl, by simp; omega, hV⟩
    · left
      exact ⟨by simp; omega, tl, by simp; omega, hV⟩

/-- Length invariant of `runPrefixLoop`: each iteration appends exactly one bit. -/
theorem runPrefixLoop_length (evalM : Word → Bool) (rM : PolyBound) (x R : Word) (b : Nat) :
    ∀ (t idx : Nat) (pref : Word),
      (runPrefixLoop evalM rM x R b t idx pref).length = pref.length + t
  | 0, _, pref => by simp [runPrefixLoop]
  | t + 1, idx, pref => by
    simp only [runPrefixLoop]
    rw [runPrefixLoop_length evalM rM x R b t (idx + 1) _]
    simp; omega

/-- Additive composition law for `runPrefixLoop`: running `t₁ + t₂` steps equals running `t₁` steps
followed by `t₂` steps from index `idx + t₁`. -/
theorem runPrefixLoop_add (evalM : Word → Bool) (rM : PolyBound) (x R : Word) (b : Nat) :
    ∀ (t₁ t₂ idx : Nat) (pref : Word),
      runPrefixLoop evalM rM x R b (t₁ + t₂) idx pref =
        runPrefixLoop evalM rM x R b t₂ (idx + t₁) (runPrefixLoop evalM rM x R b t₁ idx pref)
  | 0, t₂, idx, pref => by simp [runPrefixLoop]
  | t₁ + 1, t₂, idx, pref => by
    have hadd : t₁ + 1 + t₂ = (t₁ + t₂) + 1 := by omega
    rw [hadd, runPrefixLoop, runPrefixLoop]
    rw [runPrefixLoop_add evalM rM x R b t₁ t₂ (idx + 1) _]
    have hidx : idx + 1 + t₁ = idx + (t₁ + 1) := by omega
    rw [hidx]

/-- Prefix-dependence locality of `runPrefixLoop`: `t` steps starting from `idx` depend only on
the slices `idx, ..., idx + t - 1` of `R`, so appending extra bits `pad` after `(idx + t) * b`
leaves the output unchanged. -/
theorem runPrefixLoop_append_pad (evalM : Word → Bool) (rM : PolyBound) (x : Word) (b : Nat) :
    ∀ (t idx : Nat) (R pad pref : Word),
      (idx + t) * b ≤ R.length →
      runPrefixLoop evalM rM x (R ++ pad) b t idx pref =
        runPrefixLoop evalM rM x R b t idx pref
  | 0, _, _, _, _, _ => rfl
  | t + 1, idx, R, pad, pref, hlen => by
    simp only [runPrefixLoop]
    have hblk : idx * b + b ≤ R.length := by
      have h1 : idx * b + b = (idx + 1) * b := by ring
      have h2 : (idx + 1) * b ≤ (idx + (t + 1)) * b := Nat.mul_le_mul_right b (by omega)
      omega
    rw [take_drop_append_of_le R pad hblk]
    exact runPrefixLoop_append_pad evalM rM x b t (idx + 1) R pad _ (by
      have hEq : idx + 1 + t = idx + (t + 1) := by omega
      rw [hEq]; exact hlen)

/-- Step-cost bound for `stepsPrefixLoop`: if every query to `M` takes at most `B` steps and every
query word has length at most `Q`, then `t` iterations cost at most `t * (B + Q + b + 1)`. -/
theorem stepsPrefixLoop_le (evalM : Word → Bool) (stepsM : Word → Nat) (rM : PolyBound)
    (x R : Word) (b B Q : Nat) :
    ∀ (t idx : Nat) (pref : Word),
      (idx + t) * b ≤ R.length →
      (∀ (p : Word), p.length < pref.length + t →
        (pairWord x (p ++ [true])).length ≤ Q ∧
        rM.eval (pairWord x (p ++ [true])).length ≤ b ∧
        ∀ r : Word, r.length = rM.eval (pairWord x (p ++ [true])).length →
          stepsM (pairWord (pairWord x (p ++ [true])) r) ≤ B) →
      stepsPrefixLoop evalM stepsM rM x R b t idx pref ≤ t * (B + Q + b + 1)
  | 0, _, _, _, _ => by simp [stepsPrefixLoop]
  | t + 1, idx, pref, hlen, hbound => by
    simp only [stepsPrefixLoop]
    have h0 := hbound pref (by omega)
    have hblk_len : ((R.drop (idx * b)).take b).length = b := by
      rw [List.length_take, List.length_drop]
      have h1 : idx * b + b = (idx + 1) * b := by ring
      have h2 : (idx + 1) * b ≤ (idx + (t + 1)) * b := Nat.mul_le_mul_right b (by omega)
      omega
    have hrused_len : (((R.drop (idx * b)).take b).take
        (rM.eval (pairWord x (pref ++ [true])).length)).length =
        rM.eval (pairWord x (pref ++ [true])).length := by
      rw [List.length_take, hblk_len]; exact min_eq_left h0.2.1
    have hM := h0.2.2 _ hrused_len
    have hEqIdx : idx + 1 + t = idx + (t + 1) := by omega
    have hrec := stepsPrefixLoop_le evalM stepsM rM x R b B Q t (idx + 1)
      (pref ++ [evalM (pairWord (pairWord x (pref ++ [true]))
        (((R.drop (idx * b)).take b).take (rM.eval (pairWord x (pref ++ [true])).length)))])
      (by rw [hEqIdx]; exact hlen)
      (fun p hp => hbound p (by simp at hp; omega))
    have hmul : (t + 1) * (B + Q + b + 1) = (B + Q + b + 1) + t * (B + Q + b + 1) := by ring
    omega

/-- **Zero False Positives (`prefixSearch_zero_false_positives`):**
Because `WordProg.prefixSearch` always runs the deterministic verifier `V` on the constructed
candidate witness `pref` (which has exact length `wLen(|x|)`), if `L x = false` then `prefixSearch`
outputs `false` on *every* random tape (`accProb = 0`). -/
theorem prefixSearch_zero_false_positives {V M : WordProg} {wLen bLen rM : PolyBound}
    {x : Word} (hno : ∀ w : Word, w.length = wLen.eval x.length → V.eval (pairWord x w) = false) :
    accProb (WordProg.prefixSearch wLen bLen rM V M) x
      (wLen.eval x.length * bLen.eval x.length) = 0 := by
  refine accProb_eq_zero_of_forall fun R _ => ?_
  simp only [WordProg.eval, unpairWord_pairWord]
  refine hno _ ?_
  rw [runPrefixLoop_length]
  simp

/-- **Exact Step-by-Step Bad-Fraction Induction (`prefixSearch_bad_card_le`):**
Suppose `[]` is extendable (`L x = true`), and at every step `pref` with `pref.length < m`, the
randomized decider `M` uses `rM.eval |q| ≤ b` coins and errs on `q = pairWord x (pref ++ [true])`
with probability at most `ε`. Then after `t ≤ m` iterations of `runPrefixLoop`, the fraction of
coin strings `r ∈ Fin (2 ^ (t * b))` producing a non-extendable prefix is at most `t * ε`. -/
theorem prefixSearch_bad_card_le {V M : WordProg} {wLen rM : PolyBound} {x : Word}
    {b : Nat} {ε : ℚ} (hε : 0 ≤ ε)
    (hbase : ExtendablePrefix V wLen x [])
    (herr : ∀ pref : Word, pref.length < wLen.eval x.length →
      let q := pairWord x (pref ++ [true])
      rM.eval q.length ≤ b ∧
      ((Finset.univ.filter fun r : Fin (2 ^ b) =>
        M.eval (pairWord q ((natToBits b r.val).take (rM.eval q.length))) ≠
          prefixLang V wLen q).card : ℚ) ≤ ε * (2 ^ b : ℚ)) :
    ∀ t : Nat, t ≤ wLen.eval x.length →
      ((Finset.univ.filter fun r : Fin (2 ^ (t * b)) =>
        ¬ ExtendablePrefix V wLen x
            (runPrefixLoop M.eval rM x (natToBits (t * b) r.val) b t 0 [])).card : ℚ) ≤
        (t : ℚ) * ε * (2 ^ (t * b) : ℚ) := by
  intro t
  induction t with
  | zero =>
    intro _
    have hempty :
        (Finset.univ.filter fun r : Fin (2 ^ (0 * b)) =>
          ¬ ExtendablePrefix V wLen x
              (runPrefixLoop M.eval rM x (natToBits (0 * b) r.val) b 0 0 [])) = ∅ := by
      ext r
      simp [runPrefixLoop, hbase]
    rw [hempty]
    simp
  | succ t ih =>
    intro htle
    have hih := ih (by omega)
    let badPrev : Finset (Fin (2 ^ (t * b))) :=
      Finset.univ.filter fun r =>
        ¬ ExtendablePrefix V wLen x
            (runPrefixLoop M.eval rM x (natToBits (t * b) r.val) b t 0 [])
    let goodPrev : Finset (Fin (2 ^ (t * b))) :=
      Finset.univ.filter fun r =>
        ExtendablePrefix V wLen x
            (runPrefixLoop M.eval rM x (natToBits (t * b) r.val) b t 0 [])
    let prefOf : Fin (2 ^ (t * b)) → Word := fun r =>
      runPrefixLoop M.eval rM x (natToBits (t * b) r.val) b t 0 []
    let badNextPair : Finset (Fin (2 ^ (t * b)) × Fin (2 ^ b)) :=
      Finset.univ.filter fun p =>
        let pref := prefOf p.1
        let q := pairWord x (pref ++ [true])
        let bit := M.eval (pairWord q ((natToBits b p.2.val).take (rM.eval q.length)))
        ¬ ExtendablePrefix V wLen x (pref ++ [bit])
    -- Biject `Fin (2 ^ ((t + 1) * b))` with `Fin (2 ^ (t * b)) × Fin (2 ^ b)` via `pairCoinsEquiv`:
    have hbij :
        (Finset.univ.filter fun r : Fin (2 ^ ((t + 1) * b)) =>
          ¬ ExtendablePrefix V wLen x
              (runPrefixLoop M.eval rM x (natToBits ((t + 1) * b) r.val) b (t + 1) 0 [])).card =
        badNextPair.card := by
      have hexp : (t + 1) * b = t * b + b := by ring
      have hnat_bits : ∀ {m₁ m₂ k : Nat}, m₁ = m₂ → natToBits m₁ k = natToBits m₂ k := by
        rintro _ _ _ rfl; rfl
      have htake_drop : ∀ (a c : Word), ((a ++ c).drop a.length).take c.length = c := fun a c => by
        rw [List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append,
          List.take_length]
      let e : Fin (2 ^ ((t + 1) * b)) ≃ Fin (2 ^ (t * b)) × Fin (2 ^ b) :=
        (finCongr (by rw [hexp])).trans (pairCoinsEquiv (t * b) b).symm
      refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [badNextPair, Finset.mem_filter, Finset.mem_univ, true_and]
        have hr_eq : natToBits ((t + 1) * b) r.val =
            natToBits (t * b) (e r).1.val ++ natToBits b (e r).2.val := by
          have hval : r.val = (e r).1.val + 2 ^ (t * b) * (e r).2.val := by
            have hinv := (pairCoinsEquiv (t * b) b).apply_symm_apply (finCongr (by rw [hexp]) r)
            have hvv := congrArg Fin.val hinv
            simpa [e, pairCoinsEquiv, pairCoins, finCongr_apply] using hvv.symm
          rw [hnat_bits hexp, hval]
          exact natToBits_append (e r).1.isLt
        have hstep :
            runPrefixLoop M.eval rM x (natToBits ((t + 1) * b) r.val) b (t + 1) 0 [] =
            prefOf (e r).1 ++
              [M.eval (pairWord (pairWord x (prefOf (e r).1 ++ [true]))
                ((natToBits b (e r).2.val).take
                  (rM.eval (pairWord x (prefOf (e r).1 ++ [true])).length)))] := by
          rw [runPrefixLoop_add M.eval rM x _ b t 1 0 [], zero_add, runPrefixLoop, runPrefixLoop]
          rw [hr_eq]
          have hlo : runPrefixLoop M.eval rM x
              (natToBits (t * b) (e r).1.val ++ natToBits b (e r).2.val) b t 0 [] =
              prefOf (e r).1 := by
            exact runPrefixLoop_append_pad M.eval rM x b t 0 _ _ [] (by simp)
          have hhi : ((natToBits (t * b) (e r).1.val ++ natToBits b (e r).2.val).drop (t * b)).take b =
              natToBits b (e r).2.val := by
            simpa only [natToBits_length] using
              htake_drop (natToBits (t * b) (e r).1.val) (natToBits b (e r).2.val)
          rw [hlo, hhi]
        rw [← hstep]
        exact hr
      · intro r₁ _ r₂ _ hEq
        exact e.injective hEq
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [badNextPair, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hr_eq : natToBits ((t + 1) * b) (e.symm p).val =
            natToBits (t * b) p.1.val ++ natToBits b p.2.val := by
          have hval : (e.symm p).val = p.1.val + 2 ^ (t * b) * p.2.val := by
            simp [e, pairCoinsEquiv, pairCoins, finCongr_apply]
          rw [hnat_bits hexp, hval]
          exact natToBits_append p.1.isLt
        have hstep :
            runPrefixLoop M.eval rM x (natToBits ((t + 1) * b) (e.symm p).val) b (t + 1) 0 [] =
            prefOf p.1 ++
              [M.eval (pairWord (pairWord x (prefOf p.1 ++ [true]))
                ((natToBits b p.2.val).take
                  (rM.eval (pairWord x (prefOf p.1 ++ [true])).length)))] := by
          rw [runPrefixLoop_add M.eval rM x _ b t 1 0 [], zero_add, runPrefixLoop, runPrefixLoop]
          rw [hr_eq]
          have hlo : runPrefixLoop M.eval rM x
              (natToBits (t * b) p.1.val ++ natToBits b p.2.val) b t 0 [] = prefOf p.1 :=
            runPrefixLoop_append_pad M.eval rM x b t 0 _ _ [] (by simp)
          have hhi : ((natToBits (t * b) p.1.val ++ natToBits b p.2.val).drop (t * b)).take b =
              natToBits b p.2.val := by
            simpa only [natToBits_length] using
              htake_drop (natToBits (t * b) p.1.val) (natToBits b p.2.val)
          rw [hlo, hhi]
        rw [hstep]
        exact hp
    rw [hbij]
    -- Split `badNextPair` into `(r₁ ∈ badPrev)` and `(r₁ ∈ goodPrev ∧ step t errs)`:
    let errAt : Fin (2 ^ (t * b)) → Finset (Fin (2 ^ b)) := fun r₁ =>
      let q := pairWord x (prefOf r₁ ++ [true])
      Finset.univ.filter fun r₂ : Fin (2 ^ b) =>
        M.eval (pairWord q ((natToBits b r₂.val).take (rM.eval q.length))) ≠ prefixLang V wLen q
    have hsub : badNextPair ⊆
        (badPrev ×ˢ (Finset.univ : Finset (Fin (2 ^ b)))) ∪
        (goodPrev.biUnion fun r₁ => (errAt r₁).map ⟨fun r₂ => (r₁, r₂), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro p hp
      simp only [badNextPair, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_cases hgood : ExtendablePrefix V wLen x (prefOf p.1)
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨p.1, (by
          simp only [goodPrev, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hgood), ?_⟩
        refine Finset.mem_map.mpr ⟨p.2, ?_, rfl⟩
        simp only [errAt, Finset.mem_filter, Finset.mem_univ, true_and]
        intro heq
        have hlen_lt : (prefOf p.1).length < wLen.eval x.length := by
          have hl := runPrefixLoop_length M.eval rM x (natToBits (t * b) p.1.val) b t 0 []
          simp only [List.length_nil, zero_add] at hl
          change (runPrefixLoop M.eval rM x (natToBits (t * b) p.1.val) b t 0 []).length < _
          omega
        set q := pairWord x (prefOf p.1 ++ [true])
        set bit := M.eval (pairWord q ((natToBits b p.2.val).take (rM.eval q.length)))
        have hbit_eq : bit = prefixLang V wLen q := heq
        cases hqL : prefixLang V wLen q with
        | true =>
          have hbt : bit = true := hbit_eq.trans hqL
          have hext_true : ExtendablePrefix V wLen x (prefOf p.1 ++ [true]) :=
            (prefixLang_pairWord_iff V wLen x (prefOf p.1 ++ [true])).mp hqL
          exact hp (hbt.symm ▸ hext_true)
        | false =>
          have hbf : bit = false := hbit_eq.trans hqL
          have hnot_true : ¬ ExtendablePrefix V wLen x (prefOf p.1 ++ [true]) := by
            intro ht
            have := (prefixLang_pairWord_iff V wLen x (prefOf p.1 ++ [true])).mpr ht
            rw [hqL] at this
            exact Bool.noConfusion this
          have hext_false : ExtendablePrefix V wLen x (prefOf p.1 ++ [false]) :=
            (extendablePrefix_step hgood hlen_lt).resolve_left hnot_true
          exact hp (hbf.symm ▸ hext_false)
      · apply Finset.mem_union_left
        exact Finset.mem_product.mpr ⟨(by
          simp only [badPrev, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hgood), Finset.mem_univ _⟩
    have hcard_le :
        badNextPair.card ≤
          badPrev.card * 2 ^ b + ∑ r₁ ∈ goodPrev, (errAt r₁).card := by
      calc badNextPair.card
          ≤ ((badPrev ×ˢ (Finset.univ : Finset (Fin (2 ^ b)))) ∪
              (goodPrev.biUnion fun r₁ =>
                (errAt r₁).map ⟨fun r₂ => (r₁, r₂), fun _ _ h => (Prod.mk.inj h).2⟩)).card :=
            Finset.card_le_card hsub
        _ ≤ (badPrev ×ˢ (Finset.univ : Finset (Fin (2 ^ b)))).card +
            (goodPrev.biUnion fun r₁ =>
              (errAt r₁).map ⟨fun r₂ => (r₁, r₂), fun _ _ h => (Prod.mk.inj h).2⟩).card :=
            Finset.card_union_le _ _
        _ ≤ badPrev.card * 2 ^ b +
            ∑ r₁ ∈ goodPrev, ((errAt r₁).map
              ⟨fun r₂ => (r₁, r₂), fun _ _ h => (Prod.mk.inj h).2⟩).card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
            exact Nat.add_le_add_left Finset.card_biUnion_le _
        _ = badPrev.card * 2 ^ b + ∑ r₁ ∈ goodPrev, (errAt r₁).card := by
            simp [Finset.card_map]
    have hsum_err : (∑ r₁ ∈ goodPrev, ((errAt r₁).card : ℚ)) ≤
        (2 ^ (t * b) : ℚ) * (ε * (2 ^ b : ℚ)) := by
      have hterm : ∀ r₁ ∈ goodPrev, ((errAt r₁).card : ℚ) ≤ ε * (2 ^ b : ℚ) := by
        intro r₁ _
        have hlen_lt : (prefOf r₁).length < wLen.eval x.length := by
          have hl := runPrefixLoop_length M.eval rM x (natToBits (t * b) r₁.val) b t 0 []
          simp only [List.length_nil, zero_add] at hl
          change (runPrefixLoop M.eval rM x (natToBits (t * b) r₁.val) b t 0 []).length < _
          omega
        exact (herr (prefOf r₁) hlen_lt).2
      calc (∑ r₁ ∈ goodPrev, ((errAt r₁).card : ℚ))
          ≤ ∑ _r₁ ∈ goodPrev, (ε * (2 ^ b : ℚ)) := Finset.sum_le_sum hterm
        _ = (goodPrev.card : ℚ) * (ε * (2 ^ b : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ (t * b) : ℚ) * (ε * (2 ^ b : ℚ)) := by
            have hg : (goodPrev.card : ℚ) ≤ (2 ^ (t * b) : ℚ) := by
              have h1 : goodPrev.card ≤ (Finset.univ : Finset (Fin (2 ^ (t * b)))).card :=
                Finset.card_le_univ _
              rw [Finset.card_univ, Fintype.card_fin] at h1
              exact_mod_cast h1
            exact mul_le_mul_of_nonneg_right hg (by positivity)
    have hcardQ : (badNextPair.card : ℚ) ≤
        (badPrev.card : ℚ) * (2 ^ b : ℚ) + ∑ r₁ ∈ goodPrev, ((errAt r₁).card : ℚ) := by
      exact_mod_cast hcard_le
    have hpow : (2 ^ ((t + 1) * b) : ℚ) = (2 ^ (t * b) : ℚ) * (2 ^ b : ℚ) := by
      rw [add_mul, one_mul, pow_add]
    calc (badNextPair.card : ℚ)
        ≤ (badPrev.card : ℚ) * (2 ^ b : ℚ) + (2 ^ (t * b) : ℚ) * (ε * (2 ^ b : ℚ)) := by
          linarith
      _ ≤ ((t : ℚ) * ε * (2 ^ (t * b) : ℚ)) * (2 ^ b : ℚ) +
          (2 ^ (t * b) : ℚ) * (ε * (2 ^ b : ℚ)) := by
          have hmul := mul_le_mul_of_nonneg_right hih (by positivity : (0 : ℚ) ≤ (2 ^ b : ℚ))
          linarith
      _ = ((t + 1 : Nat) : ℚ) * ε * ((2 ^ (t * b) : ℚ) * (2 ^ b : ℚ)) := by push_cast; ring
      _ = ((t + 1 : Nat) : ℚ) * ε * (2 ^ ((t + 1) * b) : ℚ) := by rw [← hpow]

/-- Core Ko–Zachos lifting lemma: for any `NP` verifier `(V, wLen, T)` of `L`, if its
prefix-witness language `prefixLang V wLen` lies in `InBPP`, then `L ∈ InRP`. -/
theorem ko_zachos_lift_of_prefixLang_inBPP {L : Language} {V : WordProg} {wLen T : PolyBound}
    (hVsteps : ∀ x w : Word, w.length = wLen.eval x.length →
      V.steps (pairWord x w) ≤ T.eval x.length)
    (hVspec : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length = wLen.eval x.length ∧ V.eval (pairWord x w) = true)
    (hPrefBPP : InBPP (prefixLang V wLen)) :
    InRP L := by
  rcases hPrefBPP with ⟨M, rM, TM, hMsteps, hMprob⟩
  -- Amplify `M` via `majRepeat` with `kHalf(N) = 6 * (wLen(N) + 2)` so error on every query `q`
  -- of length `≥ |x|` is strictly `< 1 / 2 ^ (wLen(|x|) + 2)`.
  let kHalf : PolyBound := (PolyBound.const 6).mul (wLen.add (PolyBound.const 2))
  let nCap : PolyBound := ((PolyBound.const 12).mul (wLen.add (PolyBound.const 2))).add (PolyBound.const 1)
  let rAmp : PolyBound := nCap.mul rM
  let MAmp : WordProg := WordProg.majRepeat kHalf rM M
  let qLenMax : PolyBound := (PolyBound.linear 2).add (wLen.add (PolyBound.const 4))
  let bLen : PolyBound := rAmp.comp qLenMax
  let rTotal : PolyBound := wLen.mul bLen
  -- Step bound for `MAmp` on `(q, r)` with `r.length = rAmp.eval q.length`:
  let TAmp : PolyBound :=
    ((PolyBound.linear 2).add ((PolyBound.const 2).mul rAmp)).add
      ((nCap.mul (rM.add (PolyBound.const 1))).add ((PolyBound.const 3).add (nCap.mul TM)))
  have htrials_le : ∀ N : Nat, 2 * kHalf.eval N + 1 ≤ nCap.eval N := by
    intro N
    have h1 := ((PolyBound.const 12).mul (wLen.add (PolyBound.const 2))).eval_add_le
      (PolyBound.const 1) N
    have h2 := (PolyBound.const 12).eval_mul (wLen.add (PolyBound.const 2)) N
    have h3 := (PolyBound.const 6).eval_mul (wLen.add (PolyBound.const 2)) N
    simp only [PolyBound.eval_const] at h1 h2 h3
    dsimp only [kHalf, nCap]
    omega
  have hMAmp_steps : ∀ q r : Word, r.length = rAmp.eval q.length →
      MAmp.steps (pairWord q r) ≤ TAmp.eval q.length := by
    intro q r hr
    have htr := htrials_le q.length
    simp only [MAmp, WordProg.steps, unpairWord_pairWord, pairWord_length, hr]
    have hsum :
        ((List.range (2 * kHalf.eval q.length + 1)).map fun j =>
          M.steps (pairWord q ((r.drop (j * rM.eval q.length)).take (rM.eval q.length)))).sum ≤
        nCap.eval q.length * TM.eval q.length := by
      have hs1 :
          ((List.range (2 * kHalf.eval q.length + 1)).map fun j =>
            M.steps (pairWord q ((r.drop (j * rM.eval q.length)).take (rM.eval q.length)))).sum ≤
          (2 * kHalf.eval q.length + 1) * TM.eval q.length := by
        refine sum_map_range_le fun j hj => ?_
        refine hMsteps q _ ?_
        rw [List.length_take, List.length_drop, hr]
        simp only [rAmp, PolyBound.eval_mul]
        have hj1 : j + 1 ≤ nCap.eval q.length := Nat.le_trans hj htr
        have hmul1 : (j + 1) * rM.eval q.length ≤ nCap.eval q.length * rM.eval q.length :=
          Nat.mul_le_mul_right _ hj1
        have hmul2 : j * rM.eval q.length + rM.eval q.length = (j + 1) * rM.eval q.length := by
          ring
        omega
      exact Nat.le_trans hs1 (Nat.mul_le_mul_right _ htr)
    have h1 := ((PolyBound.linear 2).add ((PolyBound.const 2).mul rAmp)).eval_add_le
      ((nCap.mul (rM.add (PolyBound.const 1))).add ((PolyBound.const 3).add (nCap.mul TM))) q.length
    have h2 := (PolyBound.linear 2).eval_add_le ((PolyBound.const 2).mul rAmp) q.length
    have h3 := (PolyBound.const 2).eval_mul rAmp q.length
    have h4 := (nCap.mul (rM.add (PolyBound.const 1))).eval_add_le
      ((PolyBound.const 3).add (nCap.mul TM)) q.length
    have h5 := nCap.eval_mul (rM.add (PolyBound.const 1)) q.length
    have h6 := rM.eval_add_le (PolyBound.const 1) q.length
    have h7 := (PolyBound.const 3).eval_add_le (nCap.mul TM) q.length
    have h8 := nCap.eval_mul TM q.length
    simp only [PolyBound.eval_linear, PolyBound.eval_const] at h1 h2 h3 h4 h5 h6 h7 h8
    have hmul_le : (2 * kHalf.eval q.length + 1) * (rM.eval q.length + 1) ≤
        nCap.eval q.length * (rM.add (PolyBound.const 1)).eval q.length :=
      Nat.mul_le_mul htr h6
    dsimp only [TAmp]
    omega
  -- Total step bound for `WordProg.prefixSearch wLen bLen rAmp V MAmp`:
  let BPoly : PolyBound := TAmp.comp qLenMax
  let TSearch : PolyBound :=
    ((PolyBound.linear 3).add rTotal).add
      ((wLen.mul ((BPoly.add qLenMax).add (bLen.add (PolyBound.const 1)))).add T)
  refine ⟨.prefixSearch wLen bLen rAmp V MAmp, rTotal, TSearch, ?_, ?_⟩
  · intro x R hR
    have hRlen : R.length = wLen.eval x.length * bLen.eval x.length := by
      simpa [rTotal, PolyBound.eval_mul] using hR
    simp only [WordProg.steps, unpairWord_pairWord, pairWord_length, hR]
    have hloop :
        stepsPrefixLoop MAmp.eval MAmp.steps rAmp x R (bLen.eval x.length)
          (wLen.eval x.length) 0 [] ≤
        wLen.eval x.length * (BPoly.eval x.length + qLenMax.eval x.length + bLen.eval x.length + 1) := by
      refine stepsPrefixLoop_le MAmp.eval MAmp.steps rAmp x R (bLen.eval x.length)
        (BPoly.eval x.length) (qLenMax.eval x.length) (wLen.eval x.length) 0 []
        (by simp [hRlen]) ?_
      intro pref hpref
      simp only [List.length_nil, zero_add] at hpref
      have hqle : (pairWord x (pref ++ [true])).length ≤ qLenMax.eval x.length := by
        rw [pairWord_length, List.length_append, List.length_singleton]
        have ha1 := (PolyBound.linear 2).eval_add_le (wLen.add (PolyBound.const 4)) x.length
        have ha2 := wLen.eval_add_le (PolyBound.const 4) x.length
        simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha1 ha2
        dsimp only [qLenMax]; omega
      refine ⟨hqle, ?_, ?_⟩
      · exact Nat.le_trans (rAmp.eval_mono hqle) (rAmp.eval_comp_le qLenMax x.length)
      · intro r hr
        exact Nat.le_trans (hMAmp_steps _ r hr)
          (Nat.le_trans (TAmp.eval_mono hqle) (TAmp.eval_comp_le qLenMax x.length))
    have hV : V.steps (pairWord x (runPrefixLoop MAmp.eval rAmp x R (bLen.eval x.length)
        (wLen.eval x.length) 0 [])) ≤ T.eval x.length := by
      refine hVsteps x _ ?_
      rw [runPrefixLoop_length]; simp
    have h1 := ((PolyBound.linear 3).add rTotal).eval_add_le
      ((wLen.mul ((BPoly.add qLenMax).add (bLen.add (PolyBound.const 1)))).add T) x.length
    have h2 := (PolyBound.linear 3).eval_add_le rTotal x.length
    have h3 := (wLen.mul ((BPoly.add qLenMax).add (bLen.add (PolyBound.const 1)))).eval_add_le
      T x.length
    have h4 := wLen.eval_mul ((BPoly.add qLenMax).add (bLen.add (PolyBound.const 1))) x.length
    have h5 := (BPoly.add qLenMax).eval_add_le (bLen.add (PolyBound.const 1)) x.length
    have h6 := BPoly.eval_add_le qLenMax x.length
    have h7 := bLen.eval_add_le (PolyBound.const 1) x.length
    simp only [PolyBound.eval_linear, PolyBound.eval_const] at h1 h2 h3 h4 h5 h6 h7
    have hmul_le : wLen.eval x.length * (BPoly.eval x.length + qLenMax.eval x.length + bLen.eval x.length + 1) ≤
        wLen.eval x.length * ((BPoly.add qLenMax).add (bLen.add (PolyBound.const 1))).eval x.length :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [TSearch]
    omega
  · intro x
    have hrt : rTotal.eval x.length = wLen.eval x.length * bLen.eval x.length := by
      simp [rTotal, PolyBound.eval_mul]
    rw [hrt]
    constructor
    · -- Completeness: `L x = true → accProb ≥ 1 / 2`
      intro hLx
      obtain ⟨w₀, hw₀, hVw₀⟩ := (hVspec x).mp hLx
      have hbase : ExtendablePrefix V wLen x [] :=
        ⟨Nat.zero_le _, w₀, by simp [hw₀], by simpa using hVw₀⟩
      set m := wLen.eval x.length
      set b := bLen.eval x.length
      let ε : ℚ := ((1 : ℚ) / 2) ^ (m + 2)
      have hε_nonneg : 0 ≤ ε := by positivity
      have herr : ∀ pref : Word, pref.length < m →
          let q := pairWord x (pref ++ [true])
          rAmp.eval q.length ≤ b ∧
          ((Finset.univ.filter fun r : Fin (2 ^ b) =>
            MAmp.eval (pairWord q ((natToBits b r.val).take (rAmp.eval q.length))) ≠
              prefixLang V wLen q).card : ℚ) ≤ ε * (2 ^ b : ℚ) := by
        intro pref hpref
        set q := pairWord x (pref ++ [true])
        have hqle : q.length ≤ qLenMax.eval x.length := by
          rw [pairWord_length, List.length_append, List.length_singleton]
          have ha1 := (PolyBound.linear 2).eval_add_le (wLen.add (PolyBound.const 4)) x.length
          have ha2 := wLen.eval_add_le (PolyBound.const 4) x.length
          simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha1 ha2
          dsimp only [qLenMax]; omega
        have hr_le_b : rAmp.eval q.length ≤ b :=
          Nat.le_trans (rAmp.eval_mono hqle) (rAmp.eval_comp_le qLenMax x.length)
        refine ⟨hr_le_b, ?_⟩
        -- Because `MAmp` only reads its first `M_used = (2 * kHalf(|q|) + 1) * rM(|q|)` bits:
        set M_used := (2 * kHalf.eval q.length + 1) * rM.eval q.length
        have hM_le_rAmp : M_used ≤ rAmp.eval q.length := by
          simp only [M_used, rAmp, PolyBound.eval_mul]
          exact Nat.mul_le_mul_right _ (htrials_le q.length)
        have hM_le_b : M_used ≤ b := Nat.le_trans hM_le_rAmp hr_le_b
        have hagree : ∀ r : Fin (2 ^ b),
            MAmp.eval (pairWord q ((natToBits b r.val).take (rAmp.eval q.length))) =
            MAmp.eval (pairWord q (natToBits M_used (truncCoins hM_le_b r).val)) := by
          intro r
          have htake1 : (natToBits b r.val).take (rAmp.eval q.length) =
              natToBits M_used (truncCoins hM_le_b r).val ++
              ((natToBits b r.val).take (rAmp.eval q.length)).drop M_used := by
            have hprefix : ((natToBits b r.val).take (rAmp.eval q.length)).take M_used =
                natToBits M_used (truncCoins hM_le_b r).val := by
              rw [List.take_take, min_eq_left hM_le_rAmp, natToBits_take hM_le_b]
              rfl
            rw [← hprefix, List.take_append_drop]
          rw [htake1]
          simp only [MAmp, WordProg.eval, unpairWord_pairWord]
          congr 3
          refine List.filter_congr fun j hj => ?_
          have hlt : j < 2 * kHalf.eval q.length + 1 := List.mem_range.mp hj
          have hbd : j * rM.eval q.length + rM.eval q.length ≤
              (natToBits M_used (truncCoins hM_le_b r).val).length := by
            rw [natToBits_length]
            have hj1 : j + 1 ≤ 2 * kHalf.eval q.length + 1 := hlt
            calc j * rM.eval q.length + rM.eval q.length = (j + 1) * rM.eval q.length := by ring
              _ ≤ (2 * kHalf.eval q.length + 1) * rM.eval q.length := Nat.mul_le_mul_right _ hj1
          rw [take_drop_append_of_le _ _ hbd]
        have hcard_trunc :
            (Finset.univ.filter fun r : Fin (2 ^ b) =>
              MAmp.eval (pairWord q ((natToBits b r.val).take (rAmp.eval q.length))) ≠
                prefixLang V wLen q).card =
            (Finset.univ.filter fun y : Fin (2 ^ M_used) =>
              MAmp.eval (pairWord q (natToBits M_used y.val)) ≠ prefixLang V wLen q).card *
              2 ^ (b - M_used) := by
          let Pdec : Fin (2 ^ M_used) → Bool := fun y =>
            decide (MAmp.eval (pairWord q (natToBits M_used y.val)) ≠ prefixLang V wLen q)
          have hflt :
              (Finset.univ.filter fun r : Fin (2 ^ b) =>
                MAmp.eval (pairWord q ((natToBits b r.val).take (rAmp.eval q.length))) ≠
                  prefixLang V wLen q) =
              (Finset.univ.filter fun r : Fin (2 ^ b) => Pdec (truncCoins hM_le_b r) = true) := by
            ext r; simp [Pdec, hagree r]
          rw [hflt, card_filter_truncCoins hM_le_b Pdec]
          congr 2; ext y; simp [Pdec]
        -- Bound error on `Fin (2 ^ M_used)` by `ε * 2 ^ M_used`:
        have hkx : 6 * (m + 2) ≤ kHalf.eval q.length := by
          have hxq : x.length ≤ q.length := fst_le_pairWord_length x (pref ++ [true])
          have hwm : wLen.eval x.length ≤ wLen.eval q.length := wLen.eval_mono hxq
          have h1 := (PolyBound.const 6).eval_mul (wLen.add (PolyBound.const 2)) q.length
          have h2 := wLen.eval_add_le (PolyBound.const 2) q.length
          simp only [PolyBound.eval_const] at h1 h2
          dsimp only [kHalf, m]; omega
        have hdecay : ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ (kHalf.eval q.length) ≤ ε := by
          have hpow : ((8 : ℚ) / 9) ^ (kHalf.eval q.length) ≤ ((8 : ℚ) / 9) ^ (6 * (m + 2)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hkx
          have hlt := chernoff_decay_lt_half_pow (m + 2)
          exact le_trans (mul_le_mul_of_nonneg_left hpow (by norm_num)) (le_of_lt hlt)
        have herr_M :
            ((Finset.univ.filter fun y : Fin (2 ^ M_used) =>
              MAmp.eval (pairWord q (natToBits M_used y.val)) ≠ prefixLang V wLen q).card : ℚ) ≤
            ε * (2 ^ M_used : ℚ) := by
          have hposM : (0 : ℚ) < (2 ^ M_used : ℚ) := by positivity
          cases hLq : prefixLang V wLen q with
          | false =>
            have hle := majRepeat_accProb_le kHalf rM M q ((hMprob q).2 hLq)
            have hce :
                (Finset.univ.filter fun y : Fin (2 ^ M_used) =>
                  MAmp.eval (pairWord q (natToBits M_used y.val)) ≠ false).card =
                acceptCount MAmp q M_used := by
              unfold acceptCount; congr 1; ext y; simp
            rw [hce]
            have hprob_le : (acceptCount MAmp q M_used : ℚ) / (2 ^ M_used : ℚ) ≤ ε :=
              le_trans hle hdecay
            exact (div_le_iff₀ hposM).mp hprob_le
          | true =>
            have hge := majRepeat_accProb_ge kHalf rM M q ((hMprob q).1 hLq)
            have hsum :
                (Finset.univ.filter fun y : Fin (2 ^ M_used) =>
                  MAmp.eval (pairWord q (natToBits M_used y.val)) ≠ true).card +
                acceptCount MAmp q M_used = 2 ^ M_used := by
              unfold acceptCount
              rw [add_comm]
              have hfl :
                  (Finset.univ.filter fun y : Fin (2 ^ M_used) =>
                    MAmp.eval (pairWord q (natToBits M_used y.val)) ≠ true) =
                  (Finset.univ.filter fun y : Fin (2 ^ M_used) =>
                    ¬ (MAmp.eval (pairWord q (natToBits M_used y.val)) = true)) := by
                ext y; simp
              rw [hfl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
            have hsubQ :
                ((Finset.univ.filter fun y : Fin (2 ^ M_used) =>
                  MAmp.eval (pairWord q (natToBits M_used y.val)) ≠ true).card : ℚ) /
                (2 ^ M_used : ℚ) = 1 - accProb MAmp q M_used := by
              unfold accProb
              have hq : ((Finset.univ.filter fun y : Fin (2 ^ M_used) =>
                    MAmp.eval (pairWord q (natToBits M_used y.val)) ≠ true).card : ℚ) +
                  (acceptCount MAmp q M_used : ℚ) = (2 ^ M_used : ℚ) := by
                exact_mod_cast hsum
              field_simp [ne_of_gt hposM]
              linarith
            have hprob_le :
                ((Finset.univ.filter fun y : Fin (2 ^ M_used) =>
                  MAmp.eval (pairWord q (natToBits M_used y.val)) ≠ true).card : ℚ) /
                (2 ^ M_used : ℚ) ≤ ε := by
              rw [hsubQ]; linarith
            exact (div_le_iff₀ hposM).mp hprob_le
        rw [hcard_trunc]
        push_cast
        have hpow_split : (2 ^ b : ℚ) = (2 ^ M_used : ℚ) * (2 ^ (b - M_used) : ℚ) := by
          rw [← pow_add, Nat.add_sub_of_le hM_le_b]
        rw [hpow_split]
        calc ((Finset.univ.filter fun y : Fin (2 ^ M_used) =>
                MAmp.eval (pairWord q (natToBits M_used y.val)) ≠ prefixLang V wLen q).card : ℚ) *
              (2 ^ (b - M_used) : ℚ)
            ≤ (ε * (2 ^ M_used : ℚ)) * (2 ^ (b - M_used) : ℚ) :=
              mul_le_mul_of_nonneg_right herr_M (by positivity)
          _ = ε * ((2 ^ M_used : ℚ) * (2 ^ (b - M_used) : ℚ)) := by ring
      -- Apply the exact step-by-step bad-fraction induction at `t = m`:
      have hbad := prefixSearch_bad_card_le hε_nonneg hbase herr m (le_refl m)
      -- Any extendable `m`-bit prefix satisfies `V.eval (pairWord x pref) = true`!
      have hgood_subset :
          (Finset.univ.filter fun r : Fin (2 ^ (m * b)) =>
            ExtendablePrefix V wLen x
              (runPrefixLoop MAmp.eval rAmp x (natToBits (m * b) r.val) b m 0 [])) ⊆
          (Finset.univ.filter fun r : Fin (2 ^ (m * b)) =>
            (WordProg.prefixSearch wLen bLen rAmp V MAmp).eval
              (pairWord x (natToBits (m * b) r.val)) = true) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        simp only [WordProg.eval, unpairWord_pairWord]
        rcases hr with ⟨_, suff, hsuff, hVtrue⟩
        have hplen : (runPrefixLoop MAmp.eval rAmp x (natToBits (m * b) r.val) b m 0 []).length = m := by
          rw [runPrefixLoop_length]; simp
        have hsnil : suff = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hsnil
        simpa [m, b] using hVtrue
      have hgood_plus_bad :
          (Finset.univ.filter fun r : Fin (2 ^ (m * b)) =>
            ExtendablePrefix V wLen x
              (runPrefixLoop MAmp.eval rAmp x (natToBits (m * b) r.val) b m 0 [])).card +
          (Finset.univ.filter fun r : Fin (2 ^ (m * b)) =>
            ¬ ExtendablePrefix V wLen x
              (runPrefixLoop MAmp.eval rAmp x (natToBits (m * b) r.val) b m 0 [])).card =
          2 ^ (m * b) := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      have hacc_ge :
          (2 ^ (m * b) : ℚ) - (m : ℚ) * ε * (2 ^ (m * b) : ℚ) ≤
            (acceptCount (WordProg.prefixSearch wLen bLen rAmp V MAmp) x (m * b) : ℚ) := by
        have hle_card :
            ((Finset.univ.filter fun r : Fin (2 ^ (m * b)) =>
              ExtendablePrefix V wLen x
                (runPrefixLoop MAmp.eval rAmp x (natToBits (m * b) r.val) b m 0 [])).card : ℚ) ≤
            (acceptCount (WordProg.prefixSearch wLen bLen rAmp V MAmp) x (m * b) : ℚ) := by
          exact_mod_cast Finset.card_le_card hgood_subset
        have hsumQ :
            ((Finset.univ.filter fun r : Fin (2 ^ (m * b)) =>
              ExtendablePrefix V wLen x
                (runPrefixLoop MAmp.eval rAmp x (natToBits (m * b) r.val) b m 0 [])).card : ℚ) +
            ((Finset.univ.filter fun r : Fin (2 ^ (m * b)) =>
              ¬ ExtendablePrefix V wLen x
                (runPrefixLoop MAmp.eval rAmp x (natToBits (m * b) r.val) b m 0 [])).card : ℚ) =
            (2 ^ (m * b) : ℚ) := by exact_mod_cast hgood_plus_bad
        linarith
      have hme_le : (m : ℚ) * ε ≤ (1 : ℚ) / 2 := by
        have hmlt : (m : ℚ) ≤ (2 ^ m : ℚ) := by exact_mod_cast le_two_pow_self m
        have hpos2m : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
        have hε_eq : ε = (1 : ℚ) / ((2 ^ m : ℚ) * 4) := by
          simp only [ε, one_div_pow, pow_add]
          have h4 : (2 : ℚ) ^ 2 = 4 := by norm_num
          rw [h4]
          ring
        rw [hε_eq]
        calc (m : ℚ) * (1 / ((2 ^ m : ℚ) * 4))
            ≤ (2 ^ m : ℚ) * (1 / ((2 ^ m : ℚ) * 4)) := by
              refine mul_le_mul_of_nonneg_right hmlt (by positivity)
          _ = (1 : ℚ) / 4 := by field_simp [ne_of_gt hpos2m]
          _ ≤ (1 : ℚ) / 2 := by norm_num
      unfold accProb
      have hpos : (0 : ℚ) < (2 ^ (m * b) : ℚ) := by positivity
      rw [le_div_iff₀ hpos]
      have h1 : ((1 : ℚ) / 2) * (2 ^ (m * b) : ℚ) ≤
          (2 ^ (m * b) : ℚ) - (m : ℚ) * ε * (2 ^ (m * b) : ℚ) := by
        have h2 : (m : ℚ) * ε * (2 ^ (m * b) : ℚ) ≤ ((1 : ℚ) / 2) * (2 ^ (m * b) : ℚ) :=
          mul_le_mul_of_nonneg_right hme_le (le_of_lt hpos)
        linarith
      exact le_trans h1 hacc_ge
    · -- Soundness: `L x = false → accProb = 0`
      intro hLxf
      refine prefixSearch_zero_false_positives fun w hw => ?_
      cases hVe : V.eval (pairWord x w) with
      | false => rfl
      | true =>
        have ht := (hVspec x).mpr ⟨w, hw, hVe⟩
        rw [hLxf] at ht
        exact Bool.noConfusion ht

/-- **Theorem 3a (`bfp05_np_subset_bpp_implies_np_eq_rp`, Ko 1982 / Zachos 1988 / BFP05):**
If `NP ⊆ BPP`, then `NP = RP`: every `NP` language `L` has its prefix-witness language
`prefixLang V wLen ∈ InNP ⊆ InBPP`, and Ko–Zachos bit-by-bit self-reduction plus deterministic
verification turns that `BPP` decider into a zero-false-positive `RP` decider for `L`. -/
theorem bfp05_np_subset_bpp_implies_np_eq_rp
    (hNPBPP : ∀ L : Language, InNP L → InBPP L) :
    ∀ L : Language, InNP L ↔ InRP L := by
  intro L
  constructor
  · intro hNP
    rcases hNP with ⟨V, wLen, T, hVsteps, hVspec⟩
    exact ko_zachos_lift_of_prefixLang_inBPP hVsteps hVspec (hNPBPP _ (prefixLang_inNP hVsteps))
  · exact inRP_subset_inNP

/-- **Theorem 3b (`bfp05_np_subset_bpp_implies_conp_eq_corp`):**
Dual consequence of `NP ⊆ BPP`: `co-NP = co-RP`. -/
theorem bfp05_np_subset_bpp_implies_conp_eq_corp
    (hNPBPP : ∀ L : Language, InNP L → InBPP L) :
    ∀ L : Language, InCoNP L ↔ InCoRP L := by
  intro L
  unfold InCoNP
  rw [bfp05_np_subset_bpp_implies_np_eq_rp hNPBPP (complLang L), ← inCoRP_iff_rp_compl]

/-- **Theorem 3c (`bfp05_np_subset_bpp_and_rp_eq_p_implies_p_eq_np`):**
Combining `NP ⊆ BPP` with uniform `RP = P` collapses `NP = P` with zero promise assumption. -/
theorem bfp05_np_subset_bpp_and_rp_eq_p_implies_p_eq_np
    (hNPBPP : ∀ L : Language, InNP L → InBPP L)
    (hRP : ∀ L : Language, InRP L → InP L) :
    ∀ L : Language, InNP L ↔ InP L := fun L =>
  ⟨fun hNP => hRP L ((bfp05_np_subset_bpp_implies_np_eq_rp hNPBPP L).mp hNP),
   fun hP => inRP_subset_inNP (inP_subset_inRP hP)⟩

/-- **Theorem 3d (`bfp05_np_subset_bpp_and_bpp_eq_p_implies_p_eq_np`):**
Combining `NP ⊆ BPP` with uniform `BPP = P` collapses `NP = P` directly with zero promise
assumption. -/
theorem bfp05_np_subset_bpp_and_bpp_eq_p_implies_p_eq_np
    (hNPBPP : ∀ L : Language, InNP L → InBPP L)
    (hBPP : ∀ L : Language, InBPP L → InP L) :
    ∀ L : Language, InNP L ↔ InP L :=
  bfp05_np_subset_bpp_and_rp_eq_p_implies_p_eq_np hNPBPP
    (fun L hRP => hBPP L (inRP_subset_inBPP hRP))

/-- **Concrete `CNF-SAT` Specialization (`bfp05_cnf_sat_bpp_implies_rp`):**
If the concrete prefix-satisfiability language `prefixLang WordProg.cnfEval (PolyBound.linear 1)`
lies in `InBPP`, then `cnfSATLang ∈ InRP` with zero false positives on unsatisfiable formulas. -/
theorem bfp05_cnf_sat_bpp_implies_rp
    (hPref : InBPP (prefixLang WordProg.cnfEval (PolyBound.linear 1))) :
    InRP cnfSATLang := by
  have hVsteps : ∀ x w : Word, w.length = (PolyBound.linear 1).eval x.length →
      WordProg.cnfEval.steps (pairWord x w) ≤ (⟨16, 2⟩ : PolyBound).eval x.length := by
    intro x w hw
    simp only [WordProg.steps, pairWord_length, PolyBound.eval, PolyBound.linear,
      one_mul, pow_one] at hw ⊢
    rw [hw]
    nlinarith
  have hVspec : ∀ x : Word, cnfSATLang x = true ↔
      ∃ w : Word, w.length = (PolyBound.linear 1).eval x.length ∧
        WordProg.cnfEval.eval (pairWord x w) = true := by
    intro x
    simp only [cnfSATLang, WordProg.eval, unpairWord_pairWord]
    cases hd : decodeCNF x with
    | none =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w _ h; exact False.elim h
    | some φ =>
      rw [decideCNF_iff]
      have hnv : φ.numVars ≤ x.length := decodeCNF_numVars_le hd
      constructor
      · rintro ⟨α, hlen, heval⟩
        refine ⟨α ++ List.replicate (x.length + 1 - φ.numVars) false, ?_, ?_⟩
        · simp [PolyBound.eval_linear, hlen]; omega
        · have hle : φ.numVars ≤ (α ++ List.replicate (x.length + 1 - φ.numVars) false).length := by
            simp [hlen]
          have htake : (α ++ List.replicate (x.length + 1 - φ.numVars) false).take φ.numVars = α := by
            rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]
          simp only [hle, ↓reduceIte, htake, heval]
      · rintro ⟨w, hw, heval⟩
        simp only [PolyBound.eval_linear, one_mul] at hw
        have hle : φ.numVars ≤ w.length := by omega
        simp only [hle, ↓reduceIte] at heval
        exact ⟨w.take φ.numVars, by rw [List.length_take]; omega, heval⟩
  exact ko_zachos_lift_of_prefixLang_inBPP hVsteps hVspec hPref

end BFP05UpwardPaddingAndWitnessSearchCore

end PNP

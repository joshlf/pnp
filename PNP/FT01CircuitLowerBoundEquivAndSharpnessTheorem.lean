/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FT01NonBlackBoxOracleSeparationCore

/-!
# Circuit Lower-Bound Equivalence and Relativized Sharpness (Fortnow 2001)

This module packages the quantitative sharpness, non-relativizing barrier consequences, and
executable `decide` witnesses for Lance Fortnow, *"Comparing Notions of Full Derandomization"*
(*16th IEEE Conference on Computational Complexity (CCC '01)*, pp. 28–34, 2001,
`doi:10.1109/ccc.2001.933869`).

## Main Contents

1. **Quantitative Evasion and `CAPP` Decision-Gap Analysis (`Section 1`):**
   - `evadeOracle` and `evadeOracle_one_gate_evasion`: for any finite generator image
     `S : Finset (BinVec m)` with `2 * S.card < 2 ^ m`, the `1`-oracle-gate circuit
     `oracleIdCircuit m` accepts strictly more than `1 / 2` of all `m`-bit inputs while rejecting
     every `y ∈ S`.
   - `capp_strict_sixth_separates_promise_gap` and `capp_sixth_boundary_ambiguous`: proves that
     strict `< 1 / 6` additive circuit approximation separates the `[2/3, 1]` vs. `[0, 1/3]`
     `PromiseBPP` gap around `1 / 2`, and that `1 / 6` is the exact sharp threshold.
2. **Strict Relativized Hierarchy and Black-Box Necessity Contrast (`Section 2`):**
   - `ft01_black_box_prg_strictly_stronger_than_capp`: `HasBlackBoxPRG A → CAPPInP A` holds
     unconditionally for all oracles `A`, yet `∃ A, CAPPInP A ∧ ¬ HasBlackBoxHSG A ∧ ¬ HasBlackBoxPRG A`.
   - `ft01_iw_black_box_vs_non_black_box_sharpness`: black-box HSGs/PRGs unconditionally force
     exponential-time circuit lower bounds (`E^A ⊄ SIZE^A(poly)`), whereas non-black-box
     circuit-introspection derandomization (`CAPPInP A`, `PromiseBPPeqPromiseP A`, `BPPEqP A`,
     `RPEqP A`, `MAEqNP A`) is relativizably consistent with `E^A ⊆ SIZE^A(poly)`.
   - `ft01_no_relativizing_reverse_implications`: explicit refutation of every relativizing
     attempt to derive black-box HSGs/PRGs or `E^A ⊄ SIZE^A(poly)` from `CAPPInP`,
     `PromiseBPPeqPromiseP`, `BPPEqP`, `RPEqP`, or `MAEqNP`.
   - `ft01_full_derandomization_sharpness_landscape`: three-way relativized sharpness theorem
     uniting the unconditional implication chain, `ft01Oracle`, and `failDerandOracle`.
3. **Executable `decide` Witnesses (`Section 3`):**
   - `witness1_one_gate_oracle_circuit_evades_generator`: `1`-gate oracle-circuit evasion of a
     `2`-element image in `{0, 1}^3` (`6 / 8 > 1 / 2`, rejects both image points).
   - `witness2_capp_sixth_approx_decides_promiseBPP`: concrete `CAPP` `< 1 / 6` approximation
     separating concrete `3`-input circuits with acceptance probabilities `6 / 8 ≥ 2 / 3` and
     `2 / 8 ≤ 1 / 3` across the `1 / 2` threshold.
   - `witness3_prg_diagonal_hard_function`: diagonal Boolean function vanishing on a `3`-element
     image in `{0, 1}^3` with support `5 / 8` and distinguishing advantage `5 / 8 ≥ 1 / 6`.
   - `witness4_ma_witness_filtering_via_promiseBPP`: `MA` witness-filtering reduction using any
     `PromiseBPP` decider on an explicit `2`-bit (`1`-bit witness, `2`-bit coin) verifier.
   - `witness5_capp_boundary_tightness_one_sixth`: exact sharpness of the `1 / 6` boundary.
-/

namespace PNP.FT01

/-! ## Section 1: Quantitative Evasion and `CAPP` Decision-Gap Sharpness -/

/-- Evasion oracle for a finite generator image `S : Finset (BinVec m)`: accepts a word `w` iff
`w` has length `m` and its corresponding `m`-bit vector is NOT in `S`. -/
def evadeOracle {m : Nat} (S : Finset (BinVec m)) : Oracle :=
  fun w =>
    if w.length = m then
      decide ((fun i : Fin m => w.getD i.val false) ∉ S)
    else
      false

/-- On any `y : BinVec m`, `evadeOracle S (List.ofFn y) = true` iff `y ∉ S`. -/
theorem evadeOracle_ofFn {m : Nat} (S : Finset (BinVec m)) (y : BinVec m) :
    evadeOracle S (List.ofFn y) = decide (y ∉ S) := by
  unfold evadeOracle
  have hlen : (List.ofFn y).length = m := List.length_ofFn
  simp only [hlen, ↓reduceIte]
  have hvec : (fun i : Fin m => (List.ofFn y).getD i.val false) = y := by
    funext i
    simp [List.getD, i.isLt]
  rw [hvec]

/-- General `1`-oracle-gate evasion theorem: for any finite image `S : Finset (BinVec m)` with
`2 * S.card < 2 ^ m`, the explicit circuit `oracleIdCircuit m` under `evadeOracle S` has size
`3 * m + 2`, rejects every `y ∈ S`, and accepts strictly more than half of `{0, 1}^m`. -/
theorem evadeOracle_one_gate_evasion {m : Nat} (S : Finset (BinVec m))
    (hsmall : 2 * S.card < 2 ^ m) :
    (oracleIdCircuit m).size = 3 * m + 2 ∧
    (∀ y ∈ S, (oracleIdCircuit m).eval (evadeOracle S) y = false) ∧
    (1 : ℚ) / 2 < acceptProb (evadeOracle S) (oracleIdCircuit m) := by
  refine ⟨oracleIdCircuit_size m, ?_, ?_⟩
  · intro y hy
    rw [oracleIdCircuit_eval, evadeOracle_ofFn]
    simp [hy]
  · unfold acceptProb acceptCount
    have hcard :
        (Finset.univ.filter fun y : BinVec (oracleIdCircuit m).numInputs =>
          (oracleIdCircuit m).eval (evadeOracle S) y = true).card =
        2 ^ m - S.card := by
      have hbij :
          (Finset.univ.filter fun y : BinVec (oracleIdCircuit m).numInputs =>
            (oracleIdCircuit m).eval (evadeOracle S) y = true).card =
          (Finset.univ.filter fun y : BinVec m => y ∉ S).card := by
        refine Finset.card_bij (fun (y : BinVec (oracleIdCircuit m).numInputs) _ => (y : BinVec m))
          ?_ ?_ ?_
        · intro y hy
          let y' : BinVec m := y
          have hy' : (oracleIdCircuit m).eval (evadeOracle S) y' = true :=
            (Finset.mem_filter.mp hy).2
          have hdec : decide (y' ∉ S) = true :=
            ((oracleIdCircuit_eval (evadeOracle S) m y').trans
              (evadeOracle_ofFn S y')).symm.trans hy'
          have hnot : y' ∉ S := of_decide_eq_true hdec
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        · intro _ _ _ _ h; exact h
        · intro y hy
          have hnot : y ∉ S := (Finset.mem_filter.mp hy).2
          have hev : (oracleIdCircuit m).eval (evadeOracle S) y = true :=
            ((oracleIdCircuit_eval (evadeOracle S) m y).trans
              (evadeOracle_ofFn S y)).trans (decide_eq_true hnot)
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩, rfl⟩
      rw [hbij]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (BinVec m))) (p := fun y : BinVec m => y ∈ S)
      have hS_eq : (Finset.univ.filter fun y : BinVec m => y ∈ S) = S := by
        ext y; simp
      rw [hS_eq] at hpart
      have huniv : (Finset.univ : Finset (BinVec m)).card = 2 ^ m := by simp [BinVec]
      omega
    rw [hcard]
    have hnum : (oracleIdCircuit m).numInputs = m := rfl
    rw [hnum]
    have hpos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
    rw [div_lt_div_iff₀ (by positivity) hpos, one_mul]
    have hle : S.card ≤ 2 ^ m := by omega
    have hnat : 2 ^ m < (2 ^ m - S.card) * 2 := by omega
    exact_mod_cast hnat

/-- Strict `< 1 / 6` additive approximation cleanly separates the `PromiseBPP` thresholds
`[2 / 3, 1]` and `[0, 1 / 3]` across the midpoint `1 / 2`. -/
theorem capp_strict_sixth_separates_promise_gap {p q : ℚ}
    (happrox : |q - p| < (1 : ℚ) / 6) :
    ((2 : ℚ) / 3 ≤ p → (1 : ℚ) / 2 < q) ∧
    (p ≤ (1 : ℚ) / 3 → q < (1 : ℚ) / 2) := by
  have habs := abs_lt.mp happrox
  constructor
  · intro hyes; linarith
  · intro hno; linarith

/-- Exact tightness of the `1 / 6` `CAPP` error threshold: at additive error equal to `1 / 6`,
the single value `q = 1 / 2` lies within `1 / 6` of both `p_yes = 2 / 3` and `p_no = 1 / 3`. -/
theorem capp_sixth_boundary_ambiguous :
    |(1 : ℚ) / 2 - 2 / 3| = (1 : ℚ) / 6 ∧
    |(1 : ℚ) / 2 - 1 / 3| = (1 : ℚ) / 6 := by
  norm_num

/-! ## Section 2: Strict Relativized Hierarchy and Black-Box Necessity Contrast -/

/-- **Strict Strength of Black-Box Generators over `CAPPInP`:**
Unconditionally for every oracle `A`, a black-box PRG implies `CAPPInP A` (and hence full
promise/total/`MA` derandomization), yet there exists a concrete oracle (`ft01Oracle`) where
`CAPPInP A` holds while BOTH black-box HSGs and black-box PRGs fail. -/
theorem ft01_black_box_prg_strictly_stronger_than_capp :
    (∀ A : Oracle, HasBlackBoxPRG A → CAPPInP A) ∧
    (∃ A : Oracle, CAPPInP A ∧ ¬ HasBlackBoxHSG A ∧ ¬ HasBlackBoxPRG A) := by
  refine ⟨prg_implies_capp, ft01Oracle, ft01Oracle_cappInP, ft01Oracle_not_hsg, ft01Oracle_not_prg⟩

/-- **Impagliazzo–Wigderson / Black-Box Necessity vs. Non-Black-Box Sharpness:**
1. Unconditionally relative to EVERY oracle `A`, any black-box HSG (or PRG) forces an explicit
   language in `E^A` outside `SIZE^A(poly)`.
2. By contrast, relative to `ft01Oracle`, non-black-box circuit-introspection derandomization
   (`CAPPInP A`, `PromiseBPPeqPromiseP A`, `BPPEqP A`, `RPEqP A`, `MAEqNP A`) holds simultaneously
   with the exponential-time circuit collapse `E^A ⊆ SIZE^A(poly)` and the failure of all black-box
   HSGs and PRGs. -/
theorem ft01_iw_black_box_vs_non_black_box_sharpness :
    (∀ A : Oracle, HasBlackBoxHSG A → ¬ (∀ L : Language, InEA A L → InSIZEPolyA A L)) ∧
    (∀ A : Oracle, HasBlackBoxPRG A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L) ∧
    (∃ A : Oracle,
      CAPPInP A ∧
      PromiseBPPeqPromiseP A ∧
      BPPEqP A ∧
      RPEqP A ∧
      MAEqNP A ∧
      (∀ L : Language, InEA A L → InSIZEPolyA A L) ∧
      ¬ HasBlackBoxHSG A ∧
      ¬ HasBlackBoxPRG A) := by
  refine ⟨?_, ?_, ft01_non_black_box_oracle_separation⟩
  · intro A hhsg hcollapse
    obtain ⟨L, hE, hnotSize⟩ := hsg_implies_exp_not_size_poly A hhsg
    exact hnotSize (hcollapse L hE)
  · intro A hprg
    exact prg_implies_exp_not_size_poly A hprg

/-- **Impossibility of Relativizing Reverse Implications:**
No relativizing proof can derive `HasBlackBoxHSG A`, `HasBlackBoxPRG A`, or `E^A ⊄ SIZE^A(poly)`
from `CAPPInP A`, `PromiseBPPeqPromiseP A`, `BPPEqP A`, `RPEqP A`, or `MAEqNP A`. -/
theorem ft01_no_relativizing_reverse_implications :
    (¬ ∀ A : Oracle, CAPPInP A → HasBlackBoxHSG A) ∧
    (¬ ∀ A : Oracle, CAPPInP A → HasBlackBoxPRG A) ∧
    (¬ ∀ A : Oracle, CAPPInP A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L) ∧
    (¬ ∀ A : Oracle, PromiseBPPeqPromiseP A → HasBlackBoxHSG A) ∧
    (¬ ∀ A : Oracle, BPPEqP A ∧ RPEqP A ∧ MAEqNP A → HasBlackBoxHSG A) ∧
    (¬ ∀ A : Oracle, BPPEqP A ∧ MAEqNP A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L) := by
  obtain ⟨A, hCAPP, hPBPP, hBPP, hRP, hMA, hCollapse, hNoHSG, hNoPRG⟩ :=
    ft01_non_black_box_oracle_separation
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hNoHSG (h A hCAPP)
  · intro h; exact hNoPRG (h A hCAPP)
  · intro h; obtain ⟨L, hE, hNot⟩ := h A hCAPP; exact hNot (hCollapse L hE)
  · intro h; exact hNoHSG (h A hPBPP)
  · intro h; exact hNoHSG (h A ⟨hBPP, hRP, hMA⟩)
  · intro h; obtain ⟨L, hE, hNot⟩ := h A ⟨hBPP, hMA⟩; exact hNot (hCollapse L hE)

/-- **Non-Triviality of Every Full-Derandomization Notion:**
None of the seven derandomization hypotheses holds unconditionally across all oracles. -/
theorem ft01_no_unconditional_relativized_derandomization :
    (¬ ∀ A : Oracle, RPEqP A) ∧
    (¬ ∀ A : Oracle, BPPEqP A) ∧
    (¬ ∀ A : Oracle, PromiseRPeqPromiseP A) ∧
    (¬ ∀ A : Oracle, PromiseBPPeqPromiseP A) ∧
    (¬ ∀ A : Oracle, CAPPInP A) ∧
    (¬ ∀ A : Oracle, HasBlackBoxHSG A) ∧
    (¬ ∀ A : Oracle, HasBlackBoxPRG A) := by
  obtain ⟨B, hRP, hBPP, hPRP, hPBPP, hCAPP, hHSG, hPRG⟩ :=
    ft01_relativized_derandomization_failure
  exact ⟨fun h => hRP (h B), fun h => hBPP (h B), fun h => hPRP (h B),
    fun h => hPBPP (h B), fun h => hCAPP (h B), fun h => hHSG (h B), fun h => hPRG (h B)⟩

/-- **Three-Way Relativized Sharpness Landscape (`ft01_full_derandomization_sharpness_landscape`):**
Unites:
1. Fortnow's unconditional relativizing implication chain (for every oracle `A`),
2. Fortnow's non-black-box oracle separation (`ft01Oracle`, where `CAPPInP` and `E^A ⊆ SIZE^A(poly)`
   hold simultaneously while black-box HSGs and PRGs fail), and
3. The companion relativized failure oracle (`failDerandOracle`, where all seven derandomization
   notions fail simultaneously). -/
theorem ft01_full_derandomization_sharpness_landscape :
    (∀ A : Oracle,
      (HasBlackBoxPRG A → HasBlackBoxHSG A) ∧
      (HasBlackBoxPRG A → CAPPInP A) ∧
      (CAPPInP A → PromiseBPPeqPromiseP A) ∧
      (PromiseBPPeqPromiseP A → BPPEqP A ∧ RPEqP A ∧ MAEqNP A) ∧
      (HasBlackBoxHSG A → PromiseRPeqPromiseP A) ∧
      (PromiseRPeqPromiseP A → RPEqP A) ∧
      (HasBlackBoxHSG A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L) ∧
      (HasBlackBoxPRG A → ∃ L : Language, InEA A L ∧ ¬ InSIZEPolyA A L)) ∧
    (∃ A : Oracle,
      CAPPInP A ∧
      PromiseBPPeqPromiseP A ∧
      BPPEqP A ∧
      RPEqP A ∧
      MAEqNP A ∧
      (∀ L : Language, InEA A L → InSIZEPolyA A L) ∧
      ¬ HasBlackBoxHSG A ∧
      ¬ HasBlackBoxPRG A) ∧
    (∃ B : Oracle,
      ¬ RPEqP B ∧
      ¬ BPPEqP B ∧
      ¬ PromiseRPeqPromiseP B ∧
      ¬ PromiseBPPeqPromiseP B ∧
      ¬ CAPPInP B ∧
      ¬ HasBlackBoxHSG B ∧
      ¬ HasBlackBoxPRG B) :=
  ⟨ft01_unconditional_implication_chain,
   ft01_non_black_box_oracle_separation,
   ft01_relativized_derandomization_failure⟩

/-! ## Section 3: Executable `decide` Witnesses -/

/-- Concrete `2`-element generator image in `{0, 1}^3`: `[false, false, false]` and
`[true, true, true]`. -/
def witness1Image : List Word :=
  [[false, false, false], [true, true, true]]

/-- Concrete evasion oracle rejecting the `2` outputs of `witness1Image` and accepting all
remaining `6` strings of length `3`. -/
def witness1Oracle : Oracle :=
  fun w => w.length == 3 && !(witness1Image.contains w)

/-- **Executable Witness 1 (`witness1_one_gate_oracle_circuit_evades_generator`):**
Under `witness1Oracle`, the explicit `1`-oracle-gate circuit `oracleIdCircuit 3` (size `11`):
1. Evades a concrete generator image of size `2 < 2 ^ 3 / 2`,
2. Rejects BOTH generator outputs (`[false, false, false]` and `[true, true, true]`), and
3. Accepts `6` of `8` inputs (`6 / 8 = 3 / 4 > 1 / 2`). -/
theorem witness1_one_gate_oracle_circuit_evades_generator :
    witness1Image.length = 2 ∧
    2 * witness1Image.length < 2 ^ 3 ∧
    (oracleIdCircuit 3).size = 11 ∧
    (oracleIdCircuit 3).eval witness1Oracle (wordToBinVec 3 [false, false, false]) = false ∧
    (oracleIdCircuit 3).eval witness1Oracle (wordToBinVec 3 [true, true, true]) = false ∧
    acceptCount witness1Oracle (oracleIdCircuit 3) = 6 ∧
    2 * acceptCount witness1Oracle (oracleIdCircuit 3) > 2 ^ 3 := by
  decide

/-- Concrete `3`-input pure Boolean circuit accepting `x_0 ∨ x_1` (`6` of `8` inputs = `3/4 ≥ 2/3`). -/
def witness2YesCircuit : OracleBoolCircuit where
  numInputs := 3
  gates := [.input 0, .input 1, .or 0 1]
  outWire := 2

/-- Concrete `3`-input pure Boolean circuit accepting `x_0 ∧ x_1` (`2` of `8` inputs = `1/4 ≤ 1/3`). -/
def witness2NoCircuit : OracleBoolCircuit where
  numInputs := 3
  gates := [.input 0, .input 1, .and 0 1]
  outWire := 2

/-- Constant-false oracle for pure-circuit executable witnesses. -/
def zeroOracle : Oracle := fun _ => false

/-- **Executable Witness 2 (`witness2_capp_sixth_approx_decides_promiseBPP`):**
Concrete `PromiseBPP` circuits (`witness2YesCircuit` with acceptance count `6 / 8 ≥ 2 / 3` and
`witness2NoCircuit` with acceptance count `2 / 8 ≤ 1 / 3`) together with `< 1 / 6` `CAPP`
approximations (`q_yes = 8 / 12` and `q_no = 4 / 12`, and all `1 / 12`-grid points strictly within
`1 / 6` of `6 / 8` vs. `2 / 8`) cleanly separated by the `1 / 2 = 6 / 12` threshold. -/
theorem witness2_capp_sixth_approx_decides_promiseBPP :
    acceptCount zeroOracle witness2YesCircuit = 6 ∧
    acceptCount zeroOracle witness2NoCircuit = 2 ∧
    2 * 8 ≤ 3 * acceptCount zeroOracle witness2YesCircuit ∧
    3 * acceptCount zeroOracle witness2NoCircuit ≤ 8 ∧
    6 * Int.natAbs (2 * 8 - 3 * (acceptCount zeroOracle witness2YesCircuit : Int)) < 24 ∧
    6 < 8 ∧
    6 * Int.natAbs (2 * 4 - 3 * (acceptCount zeroOracle witness2NoCircuit : Int)) < 24 ∧
    4 < 6 ∧
    (∀ j : Fin 13,
      6 * Int.natAbs (2 * (j.val : Int) - 3 * (acceptCount zeroOracle witness2YesCircuit : Int)) < 24 →
      6 < j.val) ∧
    (∀ j : Fin 13,
      6 * Int.natAbs (2 * (j.val : Int) - 3 * (acceptCount zeroOracle witness2NoCircuit : Int)) < 24 →
      j.val < 6) := by
  decide

/-- Concrete `3`-element generator image in `Fin 8` (representing `{0, 1}^3`): `{0, 3, 5}`. -/
def witness3GenImage : List (Fin 8) := [0, 3, 5]

/-- Explicit diagonal Boolean function `f : Fin 8 → Bool` vanishing on `witness3GenImage`. -/
def witness3DiagFn (x : Fin 8) : Bool := !(witness3GenImage.contains x)

/-- **Executable Witness 3 (`witness3_prg_diagonal_hard_function`):**
For the `3`-element generator image `witness3GenImage ⊆ Fin 8`, the diagonal Boolean function
`witness3DiagFn`:
1. Vanishes on EVERY output in `witness3GenImage` (`0 / 3` generator acceptance),
2. Accepts `5` of `8` uniform inputs (`5 / 8 ≥ 5 / 8`), and
3. Achieves distinguishing advantage `5 / 8 > 1 / 6` (`6 * 5 = 30 > 8`), defeating the generator. -/
theorem witness3_prg_diagonal_hard_function :
    witness3GenImage.length = 3 ∧
    (∀ y ∈ witness3GenImage, witness3DiagFn y = false) ∧
    (Finset.univ.filter fun x : Fin 8 => witness3DiagFn x = true).card = 5 ∧
    5 ≤ (Finset.univ.filter fun x : Fin 8 => witness3DiagFn x = true).card ∧
    8 < 6 * (Finset.univ.filter fun x : Fin 8 => witness3DiagFn x = true).card := by
  decide

/-- Concrete `MA` verifier `V(x, w, r)` on `1`-bit instance `x : Bool`, `1`-bit witness `w : Bool`,
and `2`-bit coin string `r : Fin 4`:
- On `x = true` (YES-instance): witness `w = true` accepts on `3` of `4` coins (`r ≠ 0`, `3/4 ≥ 2/3`),
  while witness `w = false` accepts on `1` of `4` coins (`r = 0`, `1/4 ≤ 1/3`).
- On `x = false` (NO-instance): BOTH witnesses accept on `1` of `4` coins (`r = 0`, `1/4 ≤ 1/3`). -/
def witness4MAVerifier (x w : Bool) (r : Fin 4) : Bool :=
  if x && w then decide (r ≠ 0) else decide (r = 0)

/-- Number of accepting coins in `Fin 4` for `witness4MAVerifier x w`. -/
def witness4AcceptCount (x w : Bool) : Nat :=
  (Finset.univ.filter fun r : Fin 4 => witness4MAVerifier x w r = true).card

/-- Exact `PromiseBPP` separating decider for `(x, w)` based on the `1 / 2` coin threshold. -/
def witness4PromiseDecider (x w : Bool) : Bool :=
  decide (2 * witness4AcceptCount x w > 4)

/-- **Executable Witness 4 (`witness4_ma_witness_filtering_via_promiseBPP`):**
Verifies the complete `MA`-to-`NP` witness-filtering reduction on `witness4MAVerifier`:
1. `x = true` has witness `w = true` with acceptance `3 / 4 ≥ 2 / 3`,
2. `x = false` has BOTH witnesses with acceptance `1 / 4 ≤ 1 / 3`,
3. Any `PromiseBPP` decider `D : Bool → Bool → Bool` separating `≥ 2/3` from `≤ 1/3` satisfies
   `(∃ w : Bool, D x w = true) ↔ x = true` (checked concretely across ALL `16` functions
   `Bool → Bool → Bool`!). -/
theorem witness4_ma_witness_filtering_via_promiseBPP :
    witness4AcceptCount true true = 3 ∧
    witness4AcceptCount true false = 1 ∧
    witness4AcceptCount false true = 1 ∧
    witness4AcceptCount false false = 1 ∧
    (3 * witness4AcceptCount true true ≥ 2 * 4) ∧
    (∀ w : Bool, 3 * witness4AcceptCount false w ≤ 4) ∧
    (∃ w : Bool, witness4PromiseDecider true w = true) ∧
    (¬ ∃ w : Bool, witness4PromiseDecider false w = true) ∧
    (∀ D : Bool × Bool → Bool,
      (∀ p : Bool × Bool, 3 * witness4AcceptCount p.1 p.2 ≥ 2 * 4 → D p = true) →
      (∀ p : Bool × Bool, 3 * witness4AcceptCount p.1 p.2 ≤ 4 → D p = false) →
      ((∃ w : Bool, D (true, w) = true) ∧ (¬ ∃ w : Bool, D (false, w) = true))) := by
  decide

/-- **Executable Witness 5 (`witness5_capp_boundary_tightness_one_sixth`):**
Exact decidable check on the `1 / 12` rational grid (`1 / 2 = 6 / 12`, `2 / 3 = 8 / 12`,
`1 / 3 = 4 / 12`, `1 / 6 = 2 / 12`): `6 / 12` sits at exact distance `2 / 12 = 1 / 6` from both
`8 / 12` and `4 / 12`, whereas every `j / 12` strictly within `2 / 12` of `8 / 12` satisfies
`j > 6`, and every `j / 12` strictly within `2 / 12` of `4 / 12` satisfies `j < 6`. -/
theorem witness5_capp_boundary_tightness_one_sixth :
    Int.natAbs ((6 : Int) - 8) = 2 ∧
    Int.natAbs ((6 : Int) - 4) = 2 ∧
    (∀ j : Fin 13, Int.natAbs ((j.val : Int) - 8) < 2 → 6 < j.val) ∧
    (∀ j : Fin 13, Int.natAbs ((j.val : Int) - 4) < 2 → j.val < 6) := by
  decide

end PNP.FT01

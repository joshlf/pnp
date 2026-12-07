/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OptimalProofSystems
import PNP.YapThirdLevelCollapseCore
import PNP.SecondOrderPHDefinability
import PNP.ViCollapseAndPHSeparation

/-!
# Propositional Proof Systems with Advice, Boolean Hierarchy, and Bounded-Query `NP` Oracle Classes

This module lays the complexity-theoretic and proof-complexity foundation for the
Cook–Krajíček (2007) analysis of the provability of `NP ⊆ P/poly` (*The Journal of Symbolic
Logic* **72**(4):1353–1371, `doi:10.2178/jsl/1203350791`):

1. **Section 1 — Non-Uniform Advice Classes (`P / a(n)`, `NP / a(n)`, `coNP / a(n)`):**
   - Defines `InPWithAdvice a`, `InNPWithAdvice a`, and `InCoNPWithAdvice a` directly over
     clocked `BinaryMachine` polynomial-time predicates (`InBM_P`), together with the standard
     regimes `O(1)` (`InNPWithConstAdvice`), `O(log n)` (`InNPWithLogAdvice`), and `poly(n)`
     (`InNPWithPolyAdvice`).
   - Proves advice monotonicity, exact zero-advice equivalence `InNPWithAdvice (fun _ => 0) L ↔
     InBM_SigmaP 1 L`, exact equivalence `InBM_SigmaP 1 L ↔ SATCertificate.InNP L`, exact
     polynomial-advice equivalence `InNPWithPolyAdvice L ↔
     BogdanovTrevisanAMDerandCore.InNPPoly L`, `CorePolyTimeFn` formula well-formedness
     (`inBM_P_decodeFormula_isSome`), and exact `coSatWord` / `unSatWord` equivalence under every
     advice bound `a`.
   - Proves uniform-length Cook–Levin + padding `coNP`-completeness: every `L ∈ InBM_PiP 1`
     reduces in `InBM_FP` to `coSatWord` with exact length `M(|x|)`, transferring `coSatWord ∈
     NP / a` to all of `coNP` across `0`, `O(1)`, `O(log n)`, and `poly(n)` advice regimes.
2. **Section 2 — Propositional Proof Systems with Advice & Generalized Cook–Reckhow Theorem:**
   - Defines `AdviceProofSystemFor L a`, `AdviceProofSystem a` (for `coSatWord`),
     `ProperAdviceProofSystem a` (for `unSatWord`), and polynomial proof-size boundedness
     (`PolyBounded`).
   - Proves the exact generalized Cook–Reckhow equivalence for arbitrary advice functions `a`:
     `InNPWithAdvice a L ↔ ∃ S : AdviceProofSystemFor L a, S.PolyBounded`, specialized to
     `coSatWord`, `unSatWord`, and all four advice regimes (`a = 0` ↔ `NP = coNP` ↔
     `OptimalProofSystems.CookReckhowVerifier`, `a = O(1)`, `a = O(log n)`, and `a = poly`).
3. **Section 3 — The Boolean Hierarchy (`BH_k`, `BH`) & Mind-Change Normal Form:**
   - Formalizes the Hausdorff alternating Boolean hierarchy `InBM_BHLevel k` (`BH_0 = P`,
     `BH_1 = NP`, `BH_{2k+2} = BH_{2k+1} ∧ coNP`, `BH_{2k+3} = BH_{2k+2} ∨ NP`) and
     `InBM_BH := ⋃_k BH_k`.
   - Proves monotonicity, complement closure (`BH_k → ¬ ∈ BH_{k+1}`), `∧ NP` closure, the
     nested-chain elimination lemma `inBM_BHLevel_of_nested_chain`, and the exact
     Cai–Gundermann–Hartmanis–Hemachandra–Sewelson–Wagner–Wechsung (1988) characterization:
     `InBM_BH L` holds iff `L` is a finite Boolean combination of `InBM_SigmaP 1` (`NP`) languages.
4. **Section 4 — Bounded-Query Adaptive `NP` Oracle Classes (`P^{NP[log n]}`, `P^{NP}`):**
   - Defines adaptive polynomial-time oracle computation `runAdaptiveOracle`, `InBM_OracleP O q`,
     `InBM_PNPBounded q`, `InBM_PNPLog` (`Θ^p_2 = P^{NP[log n]}`), and `InBM_PNP` (`Δ^p_2 = P^{NP}`).
   - Proves monotonicity, complement/`∧`/`∨`/precomposition closure, and the complete inclusion
     chain `P ⊆ NP, coNP ⊆ BH ⊆ P^{NP[log n]} ⊆ P^{NP} ⊆ Σ^p_2 ∩ Π^p_2`.

## Scope Notes

All results in this module are unconditional theorems about the clocked `BinaryMachine` complexity
classes (`InBM_P`, `InBM_SigmaP`, `InBM_PiP`, `InBM_PH`) and advice proof systems defined here.
Whether `NP = coNP`, `PH = BH`, `PH = P^{NP[log n]}`, or `PH = P^{NP}` remains open; none of those
collapses is claimed unconditionally.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ProofSystemsWithAdvice

open PNP.SATCertificate hiding Word
open PNP.FiniteSearch
open PNP.OptimalProofSystems
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge
open PNP.BogdanovTrevisanAMDerandCore
open PNP.YapThirdLevelCollapseCore
open PNP.SecondOrderBoundedArith
open PNP.SecondOrderPHHierarchy
open PNP.ClockedAlternationCookLevin

/-- Binary word type (`List Bool`), shared across `BinaryMachine` and `CorePolyTimeFn`. -/
abbrev Word := List Bool

/-! ## Section 1: Non-Uniform Advice Classes (`P / a(n)`, `NP / a(n)`, `coNP / a(n)`) -/

/-- Non-uniform deterministic polynomial time with `a(n)` bits of advice (`P / a(n)`):
there exist an `InBM_P` decider `V` and an advice function `adv : Nat → Word` of length
`|(adv n)| ≤ a n` deciding `L x` via `V (pairWord x (adv x.length))`. -/
def InPWithAdvice (a : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Bool) (adv : Nat → Word),
    InBM_P V ∧
    (∀ n : Nat, (adv n).length ≤ a n) ∧
    ∀ x : Word, L x = V (pairWord x (adv x.length))

/-- Non-uniform nondeterministic polynomial time with `a(n)` bits of advice (`NP / a(n)`):
there exist an `InBM_P` verifier `V`, a polynomial witness length bound `cw * (|x| + 1)^kw`,
and an advice function `adv : Nat → Word` with `(adv n).length ≤ a n` such that `L x = true`
iff some witness `w` of length `≤ cw * (|x| + 1)^kw` satisfies
`V (pairWord (pairWord x (adv |x|)) w) = true`. -/
def InNPWithAdvice (a : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Bool) (cw kw : Nat) (adv : Nat → Word),
    InBM_P V ∧
    (∀ n : Nat, (adv n).length ≤ a n) ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧
        V (pairWord (pairWord x (adv x.length)) w) = true

/-- Non-uniform co-nondeterministic polynomial time with `a(n)` bits of advice (`coNP / a(n)`). -/
def InCoNPWithAdvice (a : Nat → Nat) (L : Word → Bool) : Prop :=
  InNPWithAdvice a (fun x => !L x)

/-- Constant-advice nondeterministic polynomial time `NP / O(1)`. -/
def InNPWithConstAdvice (L : Word → Bool) : Prop :=
  ∃ c : Nat, InNPWithAdvice (fun _ => c) L

/-- Logarithmic-advice nondeterministic polynomial time `NP / O(log n)`. -/
def InNPWithLogAdvice (L : Word → Bool) : Prop :=
  ∃ c : Nat, InNPWithAdvice (fun n => c * (Nat.log2 (n + 1) + 1)) L

/-- Polynomial-advice nondeterministic polynomial time `NP / poly`. -/
def InNPWithPolyAdvice (L : Word → Bool) : Prop :=
  ∃ ca ka : Nat, InNPWithAdvice (fun n => ca * (n + 1) ^ ka) L

/-- Constant-advice co-nondeterministic polynomial time `coNP / O(1)`. -/
def InCoNPWithConstAdvice (L : Word → Bool) : Prop :=
  InNPWithConstAdvice (fun x => !L x)

/-- Logarithmic-advice co-nondeterministic polynomial time `coNP / O(log n)`. -/
def InCoNPWithLogAdvice (L : Word → Bool) : Prop :=
  InNPWithLogAdvice (fun x => !L x)

/-- Polynomial-advice co-nondeterministic polynomial time `coNP / poly`. -/
def InCoNPWithPolyAdvice (L : Word → Bool) : Prop :=
  InNPWithPolyAdvice (fun x => !L x)

/-- Monotonicity of `InPWithAdvice` in the advice-length bound. -/
theorem inPWithAdvice_mono {a b : Nat → Nat} (hab : ∀ n, a n ≤ b n) {L : Word → Bool}
    (h : InPWithAdvice a L) : InPWithAdvice b L := by
  rcases h with ⟨V, adv, hV, hadv, hspec⟩
  exact ⟨V, adv, hV, fun n => Nat.le_trans (hadv n) (hab n), hspec⟩

/-- Monotonicity of `InNPWithAdvice` in the advice-length bound. -/
theorem inNPWithAdvice_mono {a b : Nat → Nat} (hab : ∀ n, a n ≤ b n) {L : Word → Bool}
    (h : InNPWithAdvice a L) : InNPWithAdvice b L := by
  rcases h with ⟨V, cw, kw, adv, hV, hadv, hspec⟩
  exact ⟨V, cw, kw, adv, hV, fun n => Nat.le_trans (hadv n) (hab n), hspec⟩

/-- Monotonicity of `InCoNPWithAdvice` in the advice-length bound. -/
theorem inCoNPWithAdvice_mono {a b : Nat → Nat} (hab : ∀ n, a n ≤ b n) {L : Word → Bool}
    (h : InCoNPWithAdvice a L) : InCoNPWithAdvice b L :=
  inNPWithAdvice_mono hab h

/-- Congruence for `InNPWithAdvice` under pointwise-equal languages. -/
theorem inNPWithAdvice_congr {a : Nat → Nat} {L₁ L₂ : Word → Bool}
    (heq : ∀ x, L₁ x = L₂ x) (h : InNPWithAdvice a L₁) : InNPWithAdvice a L₂ := by
  rcases h with ⟨V, cw, kw, adv, hV, hadv, hspec⟩
  exact ⟨V, cw, kw, adv, hV, hadv, fun x => by rw [← heq x]; exact hspec x⟩

/-- Every `P / a(n)` language belongs to `NP / a(n)`. -/
theorem inPWithAdvice_implies_inNPWithAdvice {a : Nat → Nat} {L : Word → Bool}
    (h : InPWithAdvice a L) : InNPWithAdvice a L := by
  rcases h with ⟨V, adv, hV, hadv, hspec⟩
  refine ⟨fun z => V (fstWord z), 0, 0, adv,
    (inBM_P_iff_corePolyTimeFn _).mpr
      (core_comp ((inBM_P_iff_corePolyTimeFn V).mp hV) core_fst),
    hadv, fun x => ?_⟩
  simp only [Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff, fstWord_pairWord]
  constructor
  · intro hL; exact ⟨[], rfl, by rw [← hspec x]; exact hL⟩
  · rintro ⟨w, rfl, hV'⟩; rw [hspec x]; exact hV'

private theorem nat_log2_le_self : ∀ n : Nat, Nat.log2 n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases h : 2 ≤ n
      · rw [Nat.log2_def]
        simp only [h, ↓reduceIte]
        have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
        have := ih (n / 2) hlt
        omega
      · rw [Nat.log2_def]; simp [h]

private theorem nat_log2_succ_le_self : ∀ n : Nat, Nat.log2 (n + 1) ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      match n with
      | 0 => decide
      | 1 => decide
      | m + 2 =>
          have hge : 2 ≤ m + 2 + 1 := by omega
          rw [Nat.log2_def]; simp only [hge, ↓reduceIte]
          have hq : 1 ≤ (m + 2 + 1) / 2 := by omega
          have hlt : (m + 2 + 1) / 2 - 1 < m + 2 := by omega
          have hih := ih ((m + 2 + 1) / 2 - 1) hlt
          rw [Nat.sub_add_cancel hq] at hih
          omega

/-- Advice hierarchy inclusions: `NP / 0 ⊆ NP / O(1) ⊆ NP / O(log n) ⊆ NP / poly`. -/
theorem inNPWithAdvice_hierarchy_chain {L : Word → Bool} :
    (InNPWithAdvice (fun _ => 0) L → InNPWithConstAdvice L) ∧
    (InNPWithConstAdvice L → InNPWithLogAdvice L) ∧
    (InNPWithLogAdvice L → InNPWithPolyAdvice L) := by
  refine ⟨fun h => ⟨0, h⟩, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, inNPWithAdvice_mono (fun n => Nat.le_mul_of_pos_right c (Nat.succ_pos _)) hc⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, 1, inNPWithAdvice_mono (fun n => ?_) hc⟩
    rw [Nat.pow_one]
    apply Nat.mul_le_mul_left c
    have hlog := nat_log2_succ_le_self n
    omega

/-- Exact zero-advice equivalence: `NP / 0` coincides with `InBM_SigmaP 1` (`NP`). -/
theorem inNPWithAdvice_zero_iff_inBM_SigmaP1 (L : Word → Bool) :
    InNPWithAdvice (fun _ => 0) L ↔ InBM_SigmaP 1 L := by
  constructor
  · rintro ⟨V, cw, kw, adv, hV, hadv, hspec⟩
    have hadvNil : ∀ n, adv n = [] := fun n =>
      List.length_eq_zero_iff.mp (Nat.le_zero.mp (hadv n))
    let d := cw + kw
    let R : Word → Bool := fun z =>
      decide ((sndWord z).length ≤ cw * ((fstWord z).length + 1) ^ kw) &&
        V (pairWord (pairWord (fstWord z) []) (sndWord z))
    have hR : InBM_P R := by
      rw [inBM_P_iff_corePolyTimeFn]
      have hlen : CorePolyTimeFn (fun z =>
          [decide ((sndWord z).length ≤ cw * ((fstWord z).length + 1) ^ kw)]) :=
        (core_lenLe core_snd (BogdanovTrevisanAMDerandCore.core_polyUnary cw kw
          (core_toUnary core_fst))).of_eq fun z => by
          simp [List.length_replicate]
      have hV' : CorePolyTimeFn (fun z =>
          [V (pairWord (pairWord (fstWord z) []) (sndWord z))]) :=
        core_comp ((inBM_P_iff_corePolyTimeFn V).mp hV)
          (core_pair (core_pair core_fst (core_const [])) core_snd)
      exact core_andBool hlen hV'
    refine ⟨fun _ => d, R, hR, fun x => ?_⟩
    rw [hspec x]
    show (∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧
        V (pairWord (pairWord x (adv x.length)) w) = true) ↔
      ∃ w : Word, w.length ≤ (x.length + 2) ^ d ∧ R (pairWord x w) = true
    simp only [hadvNil, R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, hVw⟩
      exact ⟨w, Nat.le_trans hw (coeff_poly_le_pow_plus_two cw kw x.length), hw, hVw⟩
    · rintro ⟨w, _, hw, hVw⟩
      exact ⟨w, hw, hVw⟩
  · rintro ⟨degs, R, hR, hspec⟩
    let d := degs 0
    let V : Word → Bool := fun z =>
      decide ((sndWord z).length ≤ ((fstWord (fstWord z)).length + 2) ^ d) &&
        R (pairWord (fstWord (fstWord z)) (sndWord z))
    have hV : InBM_P V := by
      rw [inBM_P_iff_corePolyTimeFn]
      have hlen : CorePolyTimeFn (fun z =>
          [decide ((sndWord z).length ≤ ((fstWord (fstWord z)).length + 2) ^ d)]) :=
        (core_lenLe core_snd (core_polyPlusTwoUnary (core_fst_of core_fst) d)).of_eq fun z => by
          simp [List.length_replicate]
      have hR' : CorePolyTimeFn (fun z => [R (pairWord (fstWord (fstWord z)) (sndWord z))]) :=
        core_comp ((inBM_P_iff_corePolyTimeFn R).mp hR) (core_pair (core_fst_of core_fst) core_snd)
      exact core_andBool hlen hR'
    refine ⟨V, 2 ^ d, d, fun _ => [], hV, fun _ => Nat.le_refl 0, fun x => ?_⟩
    rw [hspec x]
    show (∃ w : Word, w.length ≤ (x.length + 2) ^ d ∧ R (pairWord x w) = true) ↔
      ∃ w : Word, w.length ≤ 2 ^ d * (x.length + 1) ^ d ∧ V (pairWord (pairWord x []) w) = true
    simp only [V, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq]
    have hpow : (x.length + 2) ^ d ≤ 2 ^ d * (x.length + 1) ^ d := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by omega) d
    constructor
    · rintro ⟨w, hw, hRw⟩
      exact ⟨w, Nat.le_trans hw hpow, hw, hRw⟩
    · rintro ⟨w, _, hw, hRw⟩
      exact ⟨w, hw, hRw⟩

/-- Exact equivalence between `InNPWithPolyAdvice` and `BogdanovTrevisanAMDerandCore.InNPPoly`. -/
theorem inNPWithPolyAdvice_iff_inNPPoly (L : Word → Bool) :
    InNPWithPolyAdvice L ↔ InNPPoly L := by
  constructor
  · rintro ⟨ca, ka, V, cw, kw, adv, hV, hadv, hspec⟩
    refine ⟨fun z => [V z], ca, ka, cw, kw, adv,
      (bmPolyTimeFn_singleton_iff_inBM_P V).mpr hV, hadv, fun x => ?_⟩
    rw [hspec x]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    simp
  · rintro ⟨V, ca, ka, cw, kw, adv, hV, hadv, hspec⟩
    let Vb : Word → Bool := fun z => V z == [true]
    have hVb : InBM_P Vb := by
      rw [inBM_P_iff_corePolyTimeFn]
      exact core_eq ((corePolyTimeFn_iff_bmPolyTimeFn V).mpr hV) (core_const [true])
    refine ⟨ca, ka, Vb, cw, kw, adv, hVb, hadv, fun x => ?_⟩
    rw [hspec x]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    simp [Vb]

/-- Exact equivalence between `InCoNPWithPolyAdvice` and `BogdanovTrevisanAMDerandCore.InCoNPPoly`. -/
theorem inCoNPWithPolyAdvice_iff_inCoNPPoly (L : Word → Bool) :
    InCoNPWithPolyAdvice L ↔ InCoNPPoly L :=
  inNPWithPolyAdvice_iff_inNPPoly (fun x => !L x)

/-- `InNPWithAdvice a` is closed under conjunction with an `InBM_P` predicate. -/
theorem inNPWithAdvice_and_inBM_P {a : Nat → Nat} {L P : Word → Bool}
    (hL : InNPWithAdvice a L) (hP : InBM_P P) :
    InNPWithAdvice a (fun x => L x && P x) := by
  rcases hL with ⟨V, cw, kw, adv, hV, hadv, hspec⟩
  let V' : Word → Bool := fun z => P (fstWord (fstWord z)) && V z
  have hV' : InBM_P V' :=
    inBM_P_and ((inBM_P_iff_corePolyTimeFn _).mpr
      (core_comp ((inBM_P_iff_corePolyTimeFn P).mp hP) (core_fst_of core_fst))) hV
  refine ⟨V', cw, kw, adv, hV', hadv, fun x => ?_⟩
  simp only [Bool.and_eq_true, hspec x, V', fstWord_pairWord]
  constructor
  · rintro ⟨⟨w, hw, hVw⟩, hPx⟩; exact ⟨w, hw, hPx, hVw⟩
  · rintro ⟨w, hw, hPx, hVw⟩; exact ⟨⟨w, hw, hVw⟩, hPx⟩

/-- `InNPWithAdvice a` is closed under disjunction with an `InBM_P` predicate. -/
theorem inNPWithAdvice_or_inBM_P {a : Nat → Nat} {L P : Word → Bool}
    (hL : InNPWithAdvice a L) (hP : InBM_P P) :
    InNPWithAdvice a (fun x => L x || P x) := by
  rcases hL with ⟨V, cw, kw, adv, hV, hadv, hspec⟩
  let V' : Word → Bool := fun z => P (fstWord (fstWord z)) || V z
  have hV' : InBM_P V' :=
    inBM_P_or ((inBM_P_iff_corePolyTimeFn _).mpr
      (core_comp ((inBM_P_iff_corePolyTimeFn P).mp hP) (core_fst_of core_fst))) hV
  refine ⟨V', cw, kw, adv, hV', hadv, fun x => ?_⟩
  simp only [Bool.or_eq_true, hspec x, V', fstWord_pairWord]
  constructor
  · rintro (⟨w, hw, hVw⟩ | hPx)
    · exact ⟨w, hw, Or.inr hVw⟩
    · exact ⟨[], Nat.zero_le _, Or.inl hPx⟩
  · rintro ⟨w, hw, hPx | hVw⟩
    · exact Or.inr hPx
    · exact Or.inl ⟨w, hw, hVw⟩

/-- Insert `[false, true]` immediately after the first `false` bit (turning an encoded formula
`encodeFormula f` into `encodeFormula (.neg f)`). -/
def insertNegPrefix : Word → Word
  | [] => []
  | false :: xs => false :: false :: true :: xs
  | true :: xs => true :: insertNegPrefix xs

private def insertNegStep (b : Bool) (acc : Word) (_u : Word) : Word :=
  let rem := fstWord acc
  let st := sndWord acc
  let seen := fstWord st
  let out := sndWord st
  if rem.isEmpty then acc
  else if seen == [true] then
    pairWord rem.tail (pairWord [true] (out ++ [b]))
  else if b then
    pairWord rem.tail (pairWord [false] (out ++ [true]))
  else
    pairWord rem.tail (pairWord [true] (out ++ [false, false, true]))

private theorem foldl_insertNegStep_seen (ys rem pre : Word) (hlen : ys.length ≤ rem.length)
    (u : Word) :
    ys.foldl (fun a b => insertNegStep b a u) (pairWord rem (pairWord [true] pre)) =
      pairWord (rem.drop ys.length) (pairWord [true] (pre ++ ys)) := by
  induction ys generalizing rem pre with
  | nil => simp
  | cons b ys ih =>
      cases rem with
      | nil => simp at hlen
      | cons r rem' =>
          have hstep : insertNegStep b (pairWord (r :: rem') (pairWord [true] pre)) u =
              pairWord rem' (pairWord [true] (pre ++ [b])) := by
            simp [insertNegStep]
          rw [List.foldl_cons, hstep]
          have hlen' : ys.length ≤ rem'.length := by simp at hlen; omega
          rw [ih rem' (pre ++ [b]) hlen', List.length_cons, List.drop_succ_cons,
            List.append_assoc, List.singleton_append]

private theorem foldl_insertNegStep (xs rem out : Word) (hlen : xs.length ≤ rem.length)
    (u : Word) :
    xs.foldl (fun a b => insertNegStep b a u) (pairWord rem (pairWord [false] out)) =
      pairWord (rem.drop xs.length)
        (pairWord [xs.any (fun b => !b)] (out ++ insertNegPrefix xs)) := by
  induction xs generalizing rem out with
  | nil => simp [insertNegPrefix]
  | cons b xs ih =>
      cases rem with
      | nil => simp at hlen
      | cons r rem' =>
          have hlen' : xs.length ≤ rem'.length := by simp at hlen; omega
          cases b with
          | false =>
              have hstep : insertNegStep false (pairWord (r :: rem') (pairWord [false] out)) u =
                  pairWord rem' (pairWord [true] (out ++ [false, false, true])) := by
                simp [insertNegStep]
              rw [List.foldl_cons, hstep,
                foldl_insertNegStep_seen xs rem' (out ++ [false, false, true]) hlen' u]
              simp only [List.length_cons, List.drop_succ_cons, List.any_cons, Bool.not_false,
                Bool.true_or, insertNegPrefix, List.append_assoc]
              rfl
          | true =>
              have hstep : insertNegStep true (pairWord (r :: rem') (pairWord [false] out)) u =
                  pairWord rem' (pairWord [false] (out ++ [true])) := by
                simp [insertNegStep]
              rw [List.foldl_cons, hstep, ih rem' (out ++ [true]) hlen']
              simp only [List.length_cons, List.drop_succ_cons, List.any_cons, Bool.not_true,
                Bool.false_or, insertNegPrefix, List.append_assoc, List.singleton_append]

/-- `insertNegPrefix` is computable in `CorePolyTimeFn`. -/
theorem core_insertNegPrefix : CorePolyTimeFn insertNegPrefix := by
  have hstep : CorePolyTimeFn (fun p =>
      insertNegStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let bFn := core_headBool core_fst
    let accFn := core_fst_of core_snd
    let remFn := core_fst_of accFn
    let stFn := core_snd_of accFn
    let seenFn := core_fst_of stFn
    let outFn := core_snd_of stFn
    exact (core_iteBool (core_isNil_of remFn) accFn
      (core_iteBool (core_eq seenFn (core_const [true]))
        (core_pair (core_tailW_of remFn) (core_pair (core_const [true]) (core_append outFn bFn)))
        (core_iteBool (core_eq bFn (core_const [true]))
          (core_pair (core_tailW_of remFn)
            (core_pair (core_const [false]) (core_append outFn (core_const [true]))))
          (core_pair (core_tailW_of remFn)
            (core_pair (core_const [true])
              (core_append outFn (core_const [false, false, true]))))))).of_eq fun p => by
      dsimp only [insertNegStep]
      by_cases hem : (fstWord (fstWord (sndWord p))).isEmpty = true
      · simp [hem]
      · simp only [hem, ↓reduceIte]
        by_cases hs : fstWord (sndWord (fstWord (sndWord p))) = [true]
        · simp [hs]
        · simp only [hs, beq_iff_eq, ↓reduceIte]
          cases (fstWord p).headD false <;> rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ (rem out : Word) (seen : Bool),
      acc = pairWord rem (pairWord [seen] out) ∧
      rem.length + out.length + (if seen then 0 else 2) ≤ u.length + 2
  have hloop := core_loopBits_bounded core_id
    (core_pair core_id (core_const (pairWord [false] []))) hstep Inv 16 1
    (fun u => ⟨u, [], false, rfl, by simp⟩)
    (fun u b acc hacc => by
      rcases hacc with ⟨rem, out, seen, rfl, hbd⟩
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length, List.length_singleton, Nat.pow_one]
        cases seen <;> simp at hbd ⊢ <;> omega
      · cases rem with
        | nil =>
            exact ⟨[], out, seen, by simp [insertNegStep], hbd⟩
        | cons r rem' =>
            cases seen with
            | true =>
                refine ⟨rem', out ++ [b], true, by simp [insertNegStep], ?_⟩
                simp at hbd ⊢; omega
            | false =>
                cases b with
                | true =>
                    refine ⟨rem', out ++ [true], false, by simp [insertNegStep], ?_⟩
                    simp at hbd ⊢; omega
                | false =>
                    refine ⟨rem', out ++ [false, false, true], true, by simp [insertNegStep], ?_⟩
                    simp at hbd ⊢; omega)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun u => by
    rw [foldl_insertNegStep u u [] (Nat.le_refl _) u]
    simp [sndWord_pairWord]

private theorem insertNegPrefix_encodeFormula {n : Nat} (f : Formula n) :
    insertNegPrefix (encodeFormula f) = encodeFormula (.neg f) := by
  have hrep : ∀ k (rest : Word),
      insertNegPrefix (List.replicate k true ++ false :: rest) =
        List.replicate k true ++ false :: false :: true :: rest := by
    intro k rest
    induction k with
    | zero => rfl
    | succ k ih => simp only [List.replicate_succ, List.cons_append, insertNegPrefix, ih]
  simpa [encodeFormula, unary, encodeBody, List.append_assoc] using hrep n (encodeBody f)

private theorem parseUnary_none_all_true : ∀ xs : Word, parseUnary xs = none → ∀ b ∈ xs, b = true
  | [], _, _, h => by cases h
  | false :: _, hpu, _, _ => by simp [parseUnary] at hpu
  | true :: tl, hpu, c, hc => by
      rcases List.mem_cons.mp hc with rfl | hmem
      · rfl
      · cases htl : parseUnary tl with
        | none => exact parseUnary_none_all_true tl htl c hmem
        | some q => simp [parseUnary, htl] at hpu

private theorem insertNegPrefix_of_all_true : ∀ xs : Word, (∀ b ∈ xs, b = true) →
    insertNegPrefix xs = xs
  | [], _ => rfl
  | b :: tl, hall => by
      have hb : b = true := hall b List.mem_cons_self
      subst hb
      simp only [insertNegPrefix,
        insertNegPrefix_of_all_true tl fun c hc => hall c (List.mem_cons_of_mem _ hc)]

private theorem decodeFormula_insertNegPrefix_none {xs : Word} (hnone : decodeFormula xs = none) :
    decodeFormula (insertNegPrefix xs) = none := by
  cases hdec : decodeFormula (insertNegPrefix xs) with
  | none => rfl
  | some p =>
      rcases p with ⟨n, g⟩
      have heq := SATCertificate.decodeFormula_sound hdec
      cases hpu : parseUnary xs with
      | none =>
          have hid := insertNegPrefix_of_all_true xs (parseUnary_none_all_true xs hpu)
          rw [hid, hnone] at hdec; cases hdec
      | some q =>
          rcases q with ⟨m, body⟩
          have hxs := parseUnary_sound hpu
          have hins : insertNegPrefix xs = unary m ++ [false, true] ++ body := by
            rw [hxs]
            have hrep : ∀ k (rest : Word),
                insertNegPrefix (List.replicate k true ++ false :: rest) =
                  List.replicate k true ++ false :: false :: true :: rest := by
              intro k rest
              induction k with
              | zero => rfl
              | succ k ih => simp only [List.replicate_succ, List.cons_append, insertNegPrefix, ih]
            simpa [unary, List.append_assoc] using hrep m body
          rw [hins] at heq
          have hpu1 := parseUnary_append m ([false, true] ++ body)
          have hpu2 : parseUnary (encodeFormula g) = some (n, encodeBody g) :=
            parseUnary_append n (encodeBody g)
          rw [List.append_assoc] at heq
          rw [heq] at hpu1
          rw [hpu1] at hpu2
          simp only [Option.some.injEq, Prod.mk.injEq] at hpu2
          rcases hpu2 with ⟨rfl, hbody⟩
          cases g with
          | falsum => simp [encodeBody] at hbody
          | conj _ _ => simp [encodeBody] at hbody
          | var _ => simp [encodeBody] at hbody
          | neg f =>
              simp only [encodeBody, List.cons_append, List.nil_append, List.cons.injEq,
                true_and] at hbody
              have hxs_enc : xs = encodeFormula f := by
                rw [hxs, encodeFormula, hbody]
              rw [hxs_enc, SATCertificate.decodeFormula_encodeFormula] at hnone
              cases hnone

/-- Checking whether a raw binary word decodes to a well-formed propositional formula
(`(decodeFormula xs).isSome`) lies in `InBM_P`. -/
theorem inBM_P_decodeFormula_isSome :
    InBM_P (fun xs : Word => (decodeFormula xs).isSome) := by
  rw [inBM_P_iff_corePolyTimeFn]
  have h1 : CorePolyTimeFn (fun xs : Word => [evalFormulaWord xs [] == [true]]) :=
    core_eq (core_evalFormulaWord core_id (core_const [])) (core_const [true])
  have h2 : CorePolyTimeFn
      (fun xs : Word => [evalFormulaWord (insertNegPrefix xs) [] == [true]]) :=
    core_eq (core_evalFormulaWord core_insertNegPrefix (core_const [])) (core_const [true])
  refine (core_orBool h1 h2).of_eq fun xs => ?_
  congr 1
  cases hdec : decodeFormula xs with
  | none =>
      have h1e : evalFormulaWord xs [] = [false] := by
        rw [evalFormulaWord_eq, SATCertificate.evalFormulaNat_eq, hdec]
      have h2e : evalFormulaWord (insertNegPrefix xs) [] = [false] := by
        rw [evalFormulaWord_eq, SATCertificate.evalFormulaNat_eq,
          decodeFormula_insertNegPrefix_none hdec]
      simp [h1e, h2e]
  | some p =>
      rcases p with ⟨n, f⟩
      have hxs := SATCertificate.decodeFormula_sound hdec
      have h1e : evalFormulaWord xs [] = [f.eval (fun _ => false)] := by
        rw [hxs]; exact evalFormulaWord_encodeFormula f [] (fun _ => false) (fun _ => rfl)
      have h2e : evalFormulaWord (insertNegPrefix xs) [] = [!f.eval (fun _ => false)] := by
        rw [hxs, insertNegPrefix_encodeFormula]
        exact evalFormulaWord_encodeFormula (.neg f) [] (fun _ => false) (fun _ => rfl)
      cases hf : f.eval (fun _ => false) <;> simp [h1e, h2e, hf]

/-- Under EVERY advice bound `a : Nat → Nat`, `coSatWord ∈ NP / a` iff `unSatWord ∈ NP / a`. -/
theorem coSatWord_inNPWithAdvice_iff_unSatWord (a : Nat → Nat) :
    InNPWithAdvice a coSatWord ↔ InNPWithAdvice a unSatWord := by
  constructor
  · intro h
    refine inNPWithAdvice_congr (fun x => ?_)
      (inNPWithAdvice_and_inBM_P h inBM_P_decodeFormula_isSome)
    simp only [unSatWord, coSatWord, Bool.and_comm]
  · intro h
    refine inNPWithAdvice_congr (fun x => ?_)
      (inNPWithAdvice_or_inBM_P h (inBM_P_not inBM_P_decodeFormula_isSome))
    rw [coSatWord_eq_unSatWord_or_malformed]
    cases decodeFormula x <;> simp

/-- Exact equivalence between `InBM_SigmaP 1 L` and `SATCertificate.InNP L` on clocked
`BinaryMachine`s. -/
theorem inBM_SigmaP1_iff_inNP (L : Word → Bool) :
    InBM_SigmaP 1 L ↔ SATCertificate.InNP L := by
  constructor
  · rintro ⟨degs, R, hR, hspec⟩
    let d := degs 0
    -- Pad witness `w` (`|w| ≤ (|x|+2)^d`) to exact length `2 * (|x| + 2)^d + 2 ≤ 2^(d+2) * (|x|+1)^d`
    -- via `w' = pairWord w pad`, and recover `n = |x|` uniquely from `|x ++ w'| = n + 2^(d+2)*(n+1)^d`.
    let cw := 2 ^ (d + 2)
    let M (n : Nat) : Nat := cw * (n + 1) ^ d
    have hM_ge : ∀ n, 2 * (n + 2) ^ d + 1 ≤ M n := by
      intro n
      have h1 : (n + 2) ^ d ≤ 2 ^ d * (n + 1) ^ d := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) d
      have h2 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos _)
      have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      have h3 : cw = 4 * 2 ^ d := by simp [cw, Nat.pow_succ]; ring
      dsimp only [M]; rw [h3]; nlinarith
    have hM_mono : ∀ {n₁ n₂}, n₁ < n₂ → n₁ + M n₁ < n₂ + M n₂ := by
      intro n₁ n₂ hlt
      have hpow : (n₁ + 1) ^ d ≤ (n₂ + 1) ^ d := Nat.pow_le_pow_left (by omega) d
      have hmul : M n₁ ≤ M n₂ := Nat.mul_le_mul_left cw hpow
      omega
    -- Check `z = x ++ w'` in `CorePolyTimeFn` by searching `n ≤ |z|` with `n + M n = |z|`.
    let checkAt (z : Word) (n : Nat) : Bool :=
      decide (n + M n = z.length) &&
        let x := z.take n
        let wp := z.drop n
        let w := fstWord wp
        decide (w.length ≤ (x.length + 2) ^ d) && R (pairWord x w)
    have hcheckCore : CorePolyTimeFn (fun p => [checkAt (fstWord p) (sndWord p).length]) := by
      have hz := core_fst
      have hn := core_snd
      have hMn : CorePolyTimeFn (fun p => List.replicate (M (sndWord p).length) true) :=
        BogdanovTrevisanAMDerandCore.core_polyUnary cw d hn
      have hEqLen : CorePolyTimeFn
          (fun p => [decide ((sndWord p).length + M (sndWord p).length = (fstWord p).length)]) :=
        (core_lenEq (core_append (core_toUnary hn) hMn) hz).of_eq fun p => by
          simp [List.length_append, List.length_replicate]
      have hx := core_take hz hn
      have hwp := core_drop hz hn
      have hw := core_fst_of hwp
      have hwLen : CorePolyTimeFn
          (fun p => [decide ((fstWord ((fstWord p).drop (sndWord p).length)).length ≤
            (((fstWord p).take (sndWord p).length).length + 2) ^ d)]) :=
        (core_lenLe hw (core_polyPlusTwoUnary hx d)).of_eq fun p => by
          simp [List.length_replicate]
      have hRv : CorePolyTimeFn
          (fun p => [R (pairWord ((fstWord p).take (sndWord p).length)
            (fstWord ((fstWord p).drop (sndWord p).length)))]) :=
        core_comp ((inBM_P_iff_corePolyTimeFn R).mp hR) (core_pair hx hw)
      exact (core_andBool hEqLen (core_andBool hwLen hRv)).of_eq fun p => by
        simp [checkAt]
    have hdecP : InBM_P (fun z : Word => (List.range (z.length + 1)).any (checkAt z)) := by
      rw [inBM_P_iff_corePolyTimeFn]
      exact (core_boundedAny (core_consBit_of (core_toUnary core_id) true) hcheckCore).of_eq
        fun z => by simp [List.length_replicate]
    rcases hdecP with ⟨⟨p, ct, kt, hp⟩⟩
    -- Clock bound on `z = x ++ w'` (`|z| = |x| + M(|x|) ≤ (cw + 1) * (|x| + 1)^d`).
    let K := kt * d + kt
    let Ct := ct * (cw + 2) ^ kt
    refine ⟨p, cw, d, Ct, K, fun x => ?_⟩
    rw [hspec x]
    show (∃ w : Word, w.length ≤ (x.length + 2) ^ d ∧ R (pairWord x w) = true) ↔
      ∃ wp : Word, wp.length = M x.length ∧
        BinaryMachine.evaluate p (x ++ wp) (Ct * (x.length + 1) ^ K) = some true
    have hclock : ∀ wp : Word, wp.length = M x.length →
        ct * ((x ++ wp).length + 1) ^ kt ≤ Ct * (x.length + 1) ^ K := by
      intro wp hwp
      have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d (x.length + 1) (Nat.succ_pos _)
      have hx1 : x.length + 1 ≤ (x.length + 1) ^ (d + 1) := by
        calc x.length + 1 = (x.length + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (x.length + 1) * (x.length + 1) ^ d := Nat.mul_le_mul_left _ h1
          _ = (x.length + 1) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hMd : (x.length + 1) ^ d ≤ (x.length + 1) ^ (d + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)
      have hlen : (x ++ wp).length + 1 ≤ (cw + 2) * (x.length + 1) ^ (d + 1) := by
        simp only [List.length_append, hwp, M]
        calc x.length + cw * (x.length + 1) ^ d + 1
            = (x.length + 1) + cw * (x.length + 1) ^ d := by omega
          _ ≤ (x.length + 1) ^ (d + 1) + cw * (x.length + 1) ^ (d + 1) :=
              Nat.add_le_add hx1 (Nat.mul_le_mul_left cw hMd)
          _ ≤ (cw + 2) * (x.length + 1) ^ (d + 1) := by nlinarith
      have hpow : ((x ++ wp).length + 1) ^ kt ≤
          (cw + 2) ^ kt * (x.length + 1) ^ ((d + 1) * kt) := by
        calc ((x ++ wp).length + 1) ^ kt
            ≤ ((cw + 2) * (x.length + 1) ^ (d + 1)) ^ kt := Nat.pow_le_pow_left hlen kt
          _ = (cw + 2) ^ kt * (x.length + 1) ^ ((d + 1) * kt) := by
              rw [Nat.mul_pow, ← Nat.pow_mul]
      have hKeq : (d + 1) * kt = K := by dsimp only [K]; ring
      rw [hKeq] at hpow
      dsimp only [Ct]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left ct hpow
    have heval_eq : ∀ wp : Word, wp.length = M x.length →
        BinaryMachine.evaluate p (x ++ wp) (Ct * (x.length + 1) ^ K) =
          some ((List.range ((x ++ wp).length + 1)).any (checkAt (x ++ wp))) := by
      intro wp hwp
      have h1 := hp (x ++ wp)
      rw [← ClockedAlternationCore.bmEvaluate_eq_evaluate] at h1 ⊢
      exact ClockedAlternationCore.bmEvaluate_mono_fuel (hclock wp hwp) h1
    constructor
    · rintro ⟨w, hw, hRw⟩
      have hplen : 2 * w.length + 1 ≤ M x.length := by
        have := hM_ge x.length; omega
      let pad := List.replicate (M x.length - (2 * w.length + 1)) false
      let wp := pairWord w pad
      have hwp_len : wp.length = M x.length := by
        simp only [wp, pairWord_length, pad, List.length_replicate]; omega
      refine ⟨wp, hwp_len, ?_⟩
      rw [heval_eq wp hwp_len, Option.some.injEq, List.any_eq_true]
      refine ⟨x.length, List.mem_range.mpr (by simp [hwp_len]), ?_⟩
      simp only [checkAt, List.length_append, hwp_len, decide_true, Bool.true_and,
        List.take_left, List.drop_left, wp, fstWord_pairWord, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hw, hRw⟩
    · rintro ⟨wp, hwp_len, hev⟩
      rw [heval_eq wp hwp_len, Option.some.injEq, List.any_eq_true] at hev
      rcases hev with ⟨n, _, hchk⟩
      simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq, List.length_append, hwp_len] at hchk
      rcases hchk with ⟨heqN, hw, hRw⟩
      have hnx : n = x.length := by
        rcases lt_trichotomy n x.length with hlt | heq | hgt
        · exact absurd heqN (Nat.ne_of_lt (hM_mono hlt))
        · exact heq
        · exact absurd heqN (Nat.ne_of_gt (hM_mono hgt))
      subst hnx
      simp only [List.take_left, List.drop_left] at hw hRw
      exact ⟨fstWord wp, hw, hRw⟩
  · rintro ⟨p, cw, kw, ct, kt, hp⟩
    have hsatNP : InBM_SigmaP 1 satWord := by
      let R : Word → Bool := fun z => evalFormulaWord (fstWord z) (sndWord z) == [true]
      have hR : InBM_P R :=
        (inBM_P_iff_corePolyTimeFn R).mpr
          (core_eq (core_evalFormulaWord core_fst core_snd) (core_const [true]))
      refine ⟨fun _ => 1, R, hR, fun φ => ?_⟩
      show satWord φ = true ↔ ∃ w : Word, w.length ≤ (φ.length + 2) ^ 1 ∧ R (pairWord φ w) = true
      simp only [R, fstWord_pairWord, sndWord_pairWord, Nat.pow_one, beq_iff_eq]
      constructor
      · intro hsat
        rcases hdec : decodeFormula φ with _ | ⟨n, f⟩
        · rw [satWord_malformed hdec] at hsat; cases hsat
        · have hφ := SATCertificate.decodeFormula_sound hdec
          have hsat' : satWord (encodeFormula f) = true := by rwa [← hφ]
          obtain ⟨α, hα⟩ := (SATCertificate.satWord_encodeFormula_iff f).mp hsat'
          let w : Word := (List.range n).map fun j => if hj : j < n then α ⟨j, hj⟩ else false
          have hw_len : w.length ≤ φ.length + 2 := by
            have hle : n ≤ φ.length := by
              rw [hφ, encodeFormula, List.length_append, unary_length]; omega
            simp only [w, List.length_map, List.length_range]; omega
          refine ⟨w, hw_len, ?_⟩
          rw [hφ]
          have hα' : ∀ i : Fin n, w.getD i.val false = α i := fun ⟨i, hi⟩ => by
            simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
              (by simp [hi] : i < ((List.range n).map _).length), Option.getD_some,
              List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
          rw [evalFormulaWord_encodeFormula f w α hα', hα]
      · rintro ⟨w, _, hev⟩
        cases hs : satWord φ with
        | true => rfl
        | false =>
            rw [evalFormulaWord_of_satWord_false hs w] at hev
            cases hev
    let red : Word → Word := fun x =>
      bmTableauWord p x (cw * (x.length + 1) ^ kw) (ct * (x.length + 1) ^ kt)
    have hredFP : InBM_FP red :=
      (corePolyTimeFn_iff_bmPolyTimeFn red).mp (core_bmTableauWord_monomial p cw kw ct kt)
    have hcomp := inBM_Alt_precomp hsatNP hredFP
    rcases hcomp with ⟨degs, R, hR, hspec⟩
    refine ⟨degs, R, hR, fun x => ?_⟩
    rw [← hspec x, hp x]
    dsimp only [red]
    rw [bmTableauWord_eq, SATCertificate.satWord_encodeFormula_iff,
      satisfiable_bmTableauFormula_iff]

private theorem le_mul_assoc_left (a b c d : Nat) (h : b ≤ c * d) : a * b ≤ (a * c) * d := by
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left a h

/-- Uniform-length Cook–Levin reduction from any `InBM_PiP 1` (`coNP`) language to `coSatWord`:
there exist constants `C, d` and a polynomial-time transducer `Φ ∈ InBM_FP` such that
`|(Φ x)| = C * (|x| + 1) ^ d` depends solely on `|x|` and `L x = coSatWord (Φ x)`. -/
theorem inBM_PiP1_uniform_reduces_coSatWord {L : Word → Bool} (hL : InBM_PiP 1 L) :
    ∃ (Φ : Word → Word) (C d : Nat),
      InBM_FP Φ ∧
      (∀ x : Word, (Φ x).length = C * (x.length + 1) ^ d) ∧
      (∀ x : Word, L x = coSatWord (Φ x)) := by
  have hNP : SATCertificate.InNP (fun x => !L x) :=
    (inBM_SigmaP1_iff_inNP _).mp ((inBM_SigmaP_compl_iff_inBM_PiP 1 L).mpr hL)
  rcases hNP with ⟨p, cw, kw, ct, kt, hp⟩
  let D := max (max kw kt) 1
  let A := 15000 * (bmTabQ p + 4) ^ 2
  let C := A * (ct + cw + 3) ^ 4
  let d := 4 * D
  let raw (x : Word) : Word :=
    bmTableauWord p x (cw * (x.length + 1) ^ kw) (ct * (x.length + 1) ^ kt)
  let Φ (x : Word) : Word :=
    padSatFormula (raw x) (List.replicate (C * (x.length + 1) ^ d) true)
  have hrawLen : ∀ x : Word, (raw x).length ≤ C * (x.length + 1) ^ d := by
    intro x
    have hlen0 := bmTableauWord_length_le p x (cw * (x.length + 1) ^ kw) (ct * (x.length + 1) ^ kt)
    have hN1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hD_pos : 1 ≤ D := le_max_right _ _
    have h1D : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D (x.length + 1) hN1
    have hxD : x.length + 1 ≤ (x.length + 1) ^ D := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 hD_pos
    have hkwD : (x.length + 1) ^ kw ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hN1 (le_trans (le_max_left kw kt) (le_max_left _ _))
    have hktD : (x.length + 1) ^ kt ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hN1 (le_trans (le_max_right kw kt) (le_max_left _ _))
    have hsum : ct * (x.length + 1) ^ kt + x.length + cw * (x.length + 1) ^ kw + 2 ≤
        (ct + cw + 3) * (x.length + 1) ^ D := by
      have hct := Nat.mul_le_mul_left ct hktD
      have hcw := Nat.mul_le_mul_left cw hkwD
      calc ct * (x.length + 1) ^ kt + x.length + cw * (x.length + 1) ^ kw + 2
          ≤ ct * (x.length + 1) ^ D + (x.length + 1) ^ D + cw * (x.length + 1) ^ D +
              2 * (x.length + 1) ^ D := by omega
        _ = (ct + cw + 3) * (x.length + 1) ^ D := by ring
    have hpow4 : (ct * (x.length + 1) ^ kt + x.length + cw * (x.length + 1) ^ kw + 2) ^ 4 ≤
        (ct + cw + 3) ^ 4 * (x.length + 1) ^ (4 * D) := by
      calc _ ≤ ((ct + cw + 3) * (x.length + 1) ^ D) ^ 4 := Nat.pow_le_pow_left hsum 4
        _ = (ct + cw + 3) ^ 4 * (x.length + 1) ^ (4 * D) := by
            rw [Nat.mul_pow, ← Nat.pow_mul]; ring
    exact Nat.le_trans hlen0 (le_mul_assoc_left A _ _ _ hpow4)
  have hΦ_fp : InBM_FP Φ :=
    (corePolyTimeFn_iff_bmPolyTimeFn Φ).mp
      (core_padSatFormula (core_bmTableauWord_monomial p cw kw ct kt)
        (BogdanovTrevisanAMDerandCore.core_polyUnary C d core_id))
  refine ⟨Φ, C, d, hΦ_fp, fun x => ?_, fun x => ?_⟩
  · have hpad := padSatFormula_encodeFormula_spec
      (bmTableauFormula p x (cw * (x.length + 1) ^ kw) (ct * (x.length + 1) ^ kt))
      (C * (x.length + 1) ^ d)
      (by simpa only [raw, bmTableauWord_eq] using hrawLen x)
    simpa only [Φ, raw, bmTableauWord_eq] using hpad.2.1
  · have hpad := padSatFormula_encodeFormula_spec
      (bmTableauFormula p x (cw * (x.length + 1) ^ kw) (ct * (x.length + 1) ^ kt))
      (C * (x.length + 1) ^ d)
      (by simpa only [raw, bmTableauWord_eq] using hrawLen x)
    have hsat : satWord (Φ x) = !L x := by
      have h1 : satWord (Φ x) = satWord (raw x) := by
        simpa only [Φ, raw, bmTableauWord_eq] using hpad.2.2
      rw [h1]
      apply Bool.eq_iff_iff.mpr
      dsimp only [raw]
      rw [bmTableauWord_eq, SATCertificate.satWord_encodeFormula_iff,
        satisfiable_bmTableauFormula_iff, ← hp x]
    simp only [coSatWord, hsat, Bool.not_not]

/-- Transfer of `InNPWithAdvice` backward along any uniform-length `InBM_FP` reduction. -/
theorem inNPWithAdvice_of_uniform_reduces {a : Nat → Nat} {L₁ L₂ : Word → Bool}
    {Φ : Word → Word} {C d : Nat}
    (hΦ : InBM_FP Φ) (hLen : ∀ x, (Φ x).length = C * (x.length + 1) ^ d)
    (hRed : ∀ x, L₁ x = L₂ (Φ x)) (hL₂ : InNPWithAdvice a L₂) :
    InNPWithAdvice (fun n => a (C * (n + 1) ^ d)) L₁ := by
  rcases hL₂ with ⟨V, cw, kw, adv, hV, hadv, hspec⟩
  have hΦc := (corePolyTimeFn_iff_bmPolyTimeFn Φ).mpr hΦ
  let V' : Word → Bool := fun z =>
    let y := Φ (fstWord (fstWord z))
    decide ((sndWord z).length ≤ cw * (y.length + 1) ^ kw) &&
      V (pairWord (pairWord y (sndWord (fstWord z))) (sndWord z))
  have hV' : InBM_P V' := by
    rw [inBM_P_iff_corePolyTimeFn]
    have hy := core_comp hΦc (core_fst_of core_fst)
    have hlen : CorePolyTimeFn (fun z =>
        [decide ((sndWord z).length ≤ cw * ((Φ (fstWord (fstWord z))).length + 1) ^ kw)]) :=
      (core_lenLe core_snd (BogdanovTrevisanAMDerandCore.core_polyUnary cw kw hy)).of_eq
        fun z => by simp [List.length_replicate]
    have hVc : CorePolyTimeFn (fun z =>
        [V (pairWord (pairWord (Φ (fstWord (fstWord z))) (sndWord (fstWord z))) (sndWord z))]) :=
      core_comp ((inBM_P_iff_corePolyTimeFn V).mp hV)
        (core_pair (core_pair hy (core_snd_of core_fst)) core_snd)
    exact core_andBool hlen hVc
  let cw' := cw * (C + 1) ^ kw
  let kw' := d * kw
  refine ⟨V', cw', kw', fun n => adv (C * (n + 1) ^ d), hV',
    fun n => hadv (C * (n + 1) ^ d), fun x => ?_⟩
  rw [hRed x, hspec (Φ x)]
  simp only [V', fstWord_pairWord, sndWord_pairWord, hLen x, Bool.and_eq_true, decide_eq_true_eq]
  have hbound : cw * (C * (x.length + 1) ^ d + 1) ^ kw ≤ cw' * (x.length + 1) ^ kw' := by
    have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d (x.length + 1) (Nat.succ_pos _)
    have hsum : C * (x.length + 1) ^ d + 1 ≤ (C + 1) * (x.length + 1) ^ d := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc cw * (C * (x.length + 1) ^ d + 1) ^ kw
        ≤ cw * ((C + 1) * (x.length + 1) ^ d) ^ kw :=
          Nat.mul_le_mul_left cw (Nat.pow_le_pow_left hsum kw)
      _ = cw' * (x.length + 1) ^ kw' := by
          dsimp only [cw', kw']; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
  constructor
  · rintro ⟨w, hw, hVw⟩; exact ⟨w, Nat.le_trans hw hbound, hw, hVw⟩
  · rintro ⟨w, _, hw, hVw⟩; exact ⟨w, hw, hVw⟩


private theorem nat_log2_mul_le (a b : Nat) :
    Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have h1 : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
      have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
      have hprod : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
        calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
              Nat.mul_lt_mul_of_lt_of_lt h1 h2
          _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by rw [← Nat.pow_add]; congr 1; omega
      have hlt := (Nat.log2_lt (Nat.mul_ne_zero ha hb)).mpr hprod
      omega

private theorem nat_log2_mono {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · by_cases hb : b = 0
    · omega
    · by_contra hlt
      have hgt : Nat.log2 b < Nat.log2 a := Nat.lt_of_not_ge hlt
      have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
      have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
      have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
        Nat.pow_le_pow_right (by omega) hgt
      omega

private theorem nat_log2_pow_le (a : Nat) : ∀ d : Nat, Nat.log2 (a ^ d) ≤ d * (Nat.log2 a + 1)
  | 0 => by simp only [Nat.pow_zero, Nat.zero_mul]; decide
  | d + 1 => by
      rw [Nat.pow_succ]
      have h1 := nat_log2_mul_le (a ^ d) a
      have ih := nat_log2_pow_le a d
      rw [Nat.succ_mul]
      omega

private theorem nat_log2_poly_le (C d n : Nat) :
    Nat.log2 (C * (n + 1) ^ d + 1) + 1 ≤
      (Nat.log2 (C + 1) + d + 3) * (Nat.log2 (n + 1) + 1) := by
  have h1 : C * (n + 1) ^ d + 1 ≤ (C + 1) * (n + 1) ^ d := by
    have hp : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos _)
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hlog : Nat.log2 (C * (n + 1) ^ d + 1) ≤ Nat.log2 ((C + 1) * (n + 1) ^ d) :=
    nat_log2_mono h1
  have hmul := nat_log2_mul_le (C + 1) ((n + 1) ^ d)
  have hpow := nat_log2_pow_le (n + 1) d
  have hpos : 1 ≤ Nat.log2 (n + 1) + 1 := Nat.succ_pos _
  nlinarith

/-- `coSatWord ∈ NP` (`NP / 0`) implies `coNP ⊆ NP` (`InBM_PiP 1 ⊆ InBM_SigmaP 1`). -/
theorem coSatWord_inNP_implies_coNP_subset_NP (h : InNPWithAdvice (fun _ => 0) coSatWord) :
    ∀ L : Word → Bool, InBM_PiP 1 L → InBM_SigmaP 1 L := by
  intro L hL
  obtain ⟨Φ, C, d, hΦ, hLen, hRed⟩ := inBM_PiP1_uniform_reduces_coSatWord hL
  exact (inNPWithAdvice_zero_iff_inBM_SigmaP1 L).mp
    (inNPWithAdvice_of_uniform_reduces hΦ hLen hRed h)

/-- `coSatWord ∈ NP / O(1)` implies `coNP ⊆ NP / O(1)` (with the exact same constant `c`). -/
theorem coSatWord_inNPWithConstAdvice_implies_coNP (h : InNPWithConstAdvice coSatWord) :
    ∀ L : Word → Bool, InBM_PiP 1 L → InNPWithConstAdvice L := by
  rcases h with ⟨c, hc⟩
  intro L hL
  obtain ⟨Φ, C, d, hΦ, hLen, hRed⟩ := inBM_PiP1_uniform_reduces_coSatWord hL
  exact ⟨c, inNPWithAdvice_of_uniform_reduces hΦ hLen hRed hc⟩

/-- `coSatWord ∈ NP / O(log n)` implies `coNP ⊆ NP / O(log n)`. -/
theorem coSatWord_inNPWithLogAdvice_implies_coNP (h : InNPWithLogAdvice coSatWord) :
    ∀ L : Word → Bool, InBM_PiP 1 L → InNPWithLogAdvice L := by
  rcases h with ⟨c, hc⟩
  intro L hL
  obtain ⟨Φ, C, d, hΦ, hLen, hRed⟩ := inBM_PiP1_uniform_reduces_coSatWord hL
  have htr := inNPWithAdvice_of_uniform_reduces hΦ hLen hRed hc
  refine ⟨c * (Nat.log2 (C + 1) + d + 3), inNPWithAdvice_mono (fun n => ?_) htr⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c (nat_log2_poly_le C d n)

/-- `coSatWord ∈ NP / poly` implies `coNP ⊆ NP / poly`. -/
theorem coSatWord_inNPWithPolyAdvice_implies_coNP (h : InNPWithPolyAdvice coSatWord) :
    ∀ L : Word → Bool, InBM_PiP 1 L → InNPWithPolyAdvice L := by
  rcases h with ⟨ca, ka, ha⟩
  intro L hL
  obtain ⟨Φ, C, d, hΦ, hLen, hRed⟩ := inBM_PiP1_uniform_reduces_coSatWord hL
  have htr := inNPWithAdvice_of_uniform_reduces hΦ hLen hRed ha
  refine ⟨ca * (C + 1) ^ ka, d * ka, inNPWithAdvice_mono (fun n => ?_) htr⟩
  have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos _)
  have hsum : C * (n + 1) ^ d + 1 ≤ (C + 1) * (n + 1) ^ d := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  calc ca * (C * (n + 1) ^ d + 1) ^ ka
      ≤ ca * ((C + 1) * (n + 1) ^ d) ^ ka :=
        Nat.mul_le_mul_left ca (Nat.pow_le_pow_left hsum ka)
    _ = ca * (C + 1) ^ ka * (n + 1) ^ (d * ka) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

/-! ## Section 2: Propositional Proof Systems with Advice & Generalized Cook–Reckhow Theorem -/

/-- A propositional proof system with `a(n)` bits of non-uniform advice for language `L`:
a polynomial-time `InBM_P` verification predicate `verify` evaluated on
`pairWord (pairWord x (adv |x|)) pf` together with advice `adv : Nat → Word` of length
`≤ a n`, satisfying soundness and completeness for `L`. -/
structure AdviceProofSystemFor (L : Word → Bool) (a : Nat → Nat) where
  -- Polynomial-time verifier predicate on `pairWord (pairWord x adv) pf`.
  verify : Word → Bool
  -- Uniform polynomial-time computability of `verify` on clocked `BinaryMachine`s.
  verify_inP : InBM_P verify
  -- Non-uniform advice string per input length `n`.
  adv : Nat → Word
  -- Advice bit-length bound `|(adv n)| ≤ a n`.
  adv_len : ∀ n : Nat, (adv n).length ≤ a n
  -- Soundness under `adv`: any accepted proof certifies `L x = true`.
  sound : ∀ x pf : Word, verify (pairWord (pairWord x (adv x.length)) pf) = true → L x = true
  -- Completeness under `adv`: every `x` with `L x = true` has an accepted proof.
  complete : ∀ x : Word, L x = true → ∃ pf : Word,
    verify (pairWord (pairWord x (adv x.length)) pf) = true

/-- Boolean acceptance relation of an `AdviceProofSystemFor L a` on `(x, pf)`. -/
def AdviceProofSystemFor.accepts {L : Word → Bool} {a : Nat → Nat}
    (S : AdviceProofSystemFor L a) (x pf : Word) : Bool :=
  S.verify (pairWord (pairWord x (S.adv x.length)) pf)

/-- Polynomial proof-size bound for an `AdviceProofSystemFor L a`: every `x` with `L x = true`
admits a proof `pf` of length `≤ cp * (|x| + 1)^kp` accepted under `S.adv |x|`. -/
def AdviceProofSystemFor.PolyBounded {L : Word → Bool} {a : Nat → Nat}
    (S : AdviceProofSystemFor L a) : Prop :=
  ∃ cp kp : Nat, ∀ x : Word, L x = true →
    ∃ pf : Word, pf.length ≤ cp * (x.length + 1) ^ kp ∧ S.accepts x pf = true

/-- Stronger universal-soundness property: `S.verify` is sound for *every* candidate advice
string `α` of length `≤ a |x|`, not only the designated advice `S.adv |x|`. -/
def AdviceProofSystemFor.UniversallySound {L : Word → Bool} {a : Nat → Nat}
    (S : AdviceProofSystemFor L a) : Prop :=
  ∀ (x α pf : Word), α.length ≤ a x.length →
    S.verify (pairWord (pairWord x α) pf) = true → L x = true

/-- Propositional proof system with `a(n)` bits of advice for `coSatWord` (`!satWord x`). -/
abbrev AdviceProofSystem (a : Nat → Nat) : Type :=
  AdviceProofSystemFor coSatWord a

/-- Propositional proof system with `a(n)` bits of advice for proper unsatisfiable formulas
`unSatWord` (`(decodeFormula x).isSome && !satWord x`). -/
abbrev ProperAdviceProofSystem (a : Nat → Nat) : Type :=
  AdviceProofSystemFor unSatWord a

/-- Relaxing the advice bound `a ≤ b` preserves existence of a polynomially bounded
`AdviceProofSystemFor L`. -/
theorem adviceProofSystemFor_mono {L : Word → Bool} {a b : Nat → Nat} (hab : ∀ n, a n ≤ b n)
    (h : ∃ S : AdviceProofSystemFor L a, S.PolyBounded) :
    ∃ S : AdviceProofSystemFor L b, S.PolyBounded := by
  rcases h with ⟨S, hpoly⟩
  exact ⟨⟨S.verify, S.verify_inP, S.adv, fun n => Nat.le_trans (S.adv_len n) (hab n),
    S.sound, S.complete⟩, hpoly⟩

/-- **Generalized Cook–Reckhow Equivalence with Advice (Cook–Krajíček 2007, Prop. 2.2):**
For every language `L` and every advice bound `a : Nat → Nat`, `L ∈ NP / a(n)` if and only if
there exists a polynomially bounded proof system for `L` taking `a(n)` bits of advice. -/
theorem inNPWithAdvice_iff_exists_polyBounded_adviceProofSystemFor
    (L : Word → Bool) (a : Nat → Nat) :
    InNPWithAdvice a L ↔ ∃ S : AdviceProofSystemFor L a, S.PolyBounded := by
  constructor
  · rintro ⟨V, cw, kw, adv, hV, hadv, hspec⟩
    let V' : Word → Bool := fun z =>
      decide ((sndWord z).length ≤ cw * ((fstWord (fstWord z)).length + 1) ^ kw) && V z
    have hV' : InBM_P V' := by
      rw [inBM_P_iff_corePolyTimeFn]
      have hlen : CorePolyTimeFn (fun z =>
          [decide ((sndWord z).length ≤ cw * ((fstWord (fstWord z)).length + 1) ^ kw)]) :=
        (core_lenLe core_snd (BogdanovTrevisanAMDerandCore.core_polyUnary cw kw
          (core_fst_of core_fst))).of_eq fun z => by simp [List.length_replicate]
      exact core_andBool hlen ((inBM_P_iff_corePolyTimeFn V).mp hV)
    refine ⟨⟨V', hV', adv, hadv, ?_, ?_⟩, cw, kw, ?_⟩
    · intro x pf hacc
      simp only [V', fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
        decide_eq_true_eq] at hacc
      exact (hspec x).mpr ⟨pf, hacc.1, hacc.2⟩
    · intro x hL
      obtain ⟨pf, hlen, hacc⟩ := (hspec x).mp hL
      exact ⟨pf, by simp only [V', fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
        decide_eq_true_eq]; exact ⟨hlen, hacc⟩⟩
    · intro x hL
      obtain ⟨pf, hlen, hacc⟩ := (hspec x).mp hL
      exact ⟨pf, hlen, by simp only [AdviceProofSystemFor.accepts, V', fstWord_pairWord,
        sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlen, hacc⟩⟩
  · rintro ⟨S, cp, kp, hpoly⟩
    refine ⟨S.verify, cp, kp, S.adv, S.verify_inP, S.adv_len, fun x => ?_⟩
    constructor
    · intro hL; exact hpoly x hL
    · rintro ⟨pf, _, hacc⟩; exact S.sound x pf hacc

/-- Exact generalized Cook–Reckhow theorem for `coSatWord` at arbitrary advice bound `a`. -/
theorem coSatWord_inNPWithAdvice_iff_exists_polyBounded_adviceProofSystem (a : Nat → Nat) :
    InNPWithAdvice a coSatWord ↔ ∃ S : AdviceProofSystem a, S.PolyBounded :=
  inNPWithAdvice_iff_exists_polyBounded_adviceProofSystemFor coSatWord a

/-- Exact generalized Cook–Reckhow theorem for proper `unSatWord` at arbitrary advice bound `a`. -/
theorem unSatWord_inNPWithAdvice_iff_exists_polyBounded_properAdviceProofSystem (a : Nat → Nat) :
    InNPWithAdvice a unSatWord ↔ ∃ S : ProperAdviceProofSystem a, S.PolyBounded :=
  inNPWithAdvice_iff_exists_polyBounded_adviceProofSystemFor unSatWord a

/-- Exact equivalence between polynomially bounded `AdviceProofSystem a` (`coSatWord`) and
`ProperAdviceProofSystem a` (`unSatWord`) at every advice length `a`. -/
theorem adviceProofSystem_polyBounded_iff_proper (a : Nat → Nat) :
    (∃ S : AdviceProofSystem a, S.PolyBounded) ↔
      (∃ S : ProperAdviceProofSystem a, S.PolyBounded) := by
  rw [← coSatWord_inNPWithAdvice_iff_exists_polyBounded_adviceProofSystem,
    ← unSatWord_inNPWithAdvice_iff_exists_polyBounded_properAdviceProofSystem]
  exact coSatWord_inNPWithAdvice_iff_unSatWord a

/-- Zero-advice specialization (`a = 0`): exact equivalence between `coNP ⊆ NP` (`NP = coNP`),
a polynomially bounded zero-advice proof system, and a polynomially bounded Cook–Reckhow
`BinaryMachine` verifier (`OptimalProofSystems.CookReckhowVerifier`). -/
theorem advice_zero_iff_coNP_eq_NP_and_cookReckhow :
    (∃ S : AdviceProofSystem (fun _ => 0), S.PolyBounded) ↔
      (∀ L : Word → Bool, InBM_PiP 1 L → InBM_SigmaP 1 L) ∧
      (∃ V : CookReckhowVerifier, PolyBoundedProofs V) := by
  rw [← coSatWord_inNPWithAdvice_iff_exists_polyBounded_adviceProofSystem]
  constructor
  · intro h
    refine ⟨coSatWord_inNP_implies_coNP_subset_NP h, ?_⟩
    exact (inNP_coSatWord_iff_exists_polyBounded_verifier).mp
      ((inBM_SigmaP1_iff_inNP coSatWord).mp ((inNPWithAdvice_zero_iff_inBM_SigmaP1 coSatWord).mp h))
  · rintro ⟨_, hCR⟩
    exact (inNPWithAdvice_zero_iff_inBM_SigmaP1 coSatWord).mpr
      ((inBM_SigmaP1_iff_inNP coSatWord).mpr
        ((inNP_coSatWord_iff_exists_polyBounded_verifier).mpr hCR))

/-- Constant-advice specialization (`a = O(1)`): `coNP ⊆ NP / O(1)` iff there exists a
polynomially bounded propositional proof system with `O(1)` bits of advice. -/
theorem coNP_subset_NPWithConstAdvice_iff_exists_constAdviceProofSystem :
    (∀ L : Word → Bool, InBM_PiP 1 L → InNPWithConstAdvice L) ↔
      ∃ c : Nat, ∃ S : AdviceProofSystem (fun _ => c), S.PolyBounded := by
  have hcoSatPi1 : InBM_PiP 1 coSatWord := by
    refine (inBM_PiP_compl_iff_inBM_SigmaP 1 satWord).mpr ?_
    exact (inBM_SigmaP1_iff_inNP satWord).mpr inNP_satWord
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h coSatWord hcoSatPi1
    exact ⟨c, (coSatWord_inNPWithAdvice_iff_exists_polyBounded_adviceProofSystem _).mp hc⟩
  · rintro ⟨c, hS⟩
    exact coSatWord_inNPWithConstAdvice_implies_coNP
      ⟨c, (coSatWord_inNPWithAdvice_iff_exists_polyBounded_adviceProofSystem _).mpr hS⟩

/-- Logarithmic-advice specialization (`a = O(log n)`): `coNP ⊆ NP / O(log n)` iff there exists a
polynomially bounded propositional proof system with `O(log n)` bits of advice. -/
theorem coNP_subset_NPWithLogAdvice_iff_exists_logAdviceProofSystem :
    (∀ L : Word → Bool, InBM_PiP 1 L → InNPWithLogAdvice L) ↔
      ∃ c : Nat, ∃ S : AdviceProofSystem (fun n => c * (Nat.log2 (n + 1) + 1)), S.PolyBounded := by
  have hcoSatPi1 : InBM_PiP 1 coSatWord :=
    (inBM_PiP_compl_iff_inBM_SigmaP 1 satWord).mpr ((inBM_SigmaP1_iff_inNP satWord).mpr inNP_satWord)
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h coSatWord hcoSatPi1
    exact ⟨c, (coSatWord_inNPWithAdvice_iff_exists_polyBounded_adviceProofSystem _).mp hc⟩
  · rintro ⟨c, hS⟩
    exact coSatWord_inNPWithLogAdvice_implies_coNP
      ⟨c, (coSatWord_inNPWithAdvice_iff_exists_polyBounded_adviceProofSystem _).mpr hS⟩

/-- Polynomial-advice specialization (`a = poly`): `coNP ⊆ NP / poly` iff there exists a
polynomially bounded propositional proof system with `poly(n)` bits of advice. -/
theorem coNP_subset_NPWithPolyAdvice_iff_exists_polyAdviceProofSystem :
    (∀ L : Word → Bool, InBM_PiP 1 L → InNPWithPolyAdvice L) ↔
      ∃ ca ka : Nat, ∃ S : AdviceProofSystem (fun n => ca * (n + 1) ^ ka), S.PolyBounded := by
  have hcoSatPi1 : InBM_PiP 1 coSatWord :=
    (inBM_PiP_compl_iff_inBM_SigmaP 1 satWord).mpr ((inBM_SigmaP1_iff_inNP satWord).mpr inNP_satWord)
  constructor
  · intro h
    obtain ⟨ca, ka, ha⟩ := h coSatWord hcoSatPi1
    exact ⟨ca, ka, (coSatWord_inNPWithAdvice_iff_exists_polyBounded_adviceProofSystem _).mp ha⟩
  · rintro ⟨ca, ka, hS⟩
    exact coSatWord_inNPWithPolyAdvice_implies_coNP
      ⟨ca, ka, (coSatWord_inNPWithAdvice_iff_exists_polyBounded_adviceProofSystem _).mpr hS⟩

/-! ## Section 3: The Boolean Hierarchy (`BH_k`, `BH`) & Mind-Change Normal Form -/

/-- Level `k` of the Hausdorff alternating Boolean Hierarchy over `NP` (`InBM_SigmaP 1`):
- `InBM_BHLevel 0 = P`,
- `InBM_BHLevel 1 = NP`,
- `InBM_BHLevel (2k + 2) = { X ∧ ¬B | X ∈ BH_{2k+1}, B ∈ NP }`,
- `InBM_BHLevel (2k + 3) = { X ∨ A | X ∈ BH_{2k+2}, A ∈ NP }`. -/
def InBM_BHLevel : Nat → (Word → Bool) → Prop
  | 0, L => InBM_P L
  | 1, L => InBM_SigmaP 1 L
  | k + 2, L =>
      if k % 2 = 0 then
        ∃ X B : Word → Bool, InBM_BHLevel (k + 1) X ∧ InBM_SigmaP 1 B ∧
          ∀ x : Word, L x = (X x && !B x)
      else
        ∃ X A : Word → Bool, InBM_BHLevel (k + 1) X ∧ InBM_SigmaP 1 A ∧
          ∀ x : Word, L x = (X x || A x)

/-- The full Boolean Hierarchy `BH = ⋃_{k : Nat} BH_k` over `InBM_SigmaP 1` (`NP`). -/
def InBM_BH (L : Word → Bool) : Prop :=
  ∃ k : Nat, InBM_BHLevel k L

private theorem inBM_P_const (b : Bool) : InBM_P (fun _ : Word => b) :=
  (inBM_P_iff_corePolyTimeFn _).mpr (core_const [b])

private theorem inBM_SigmaP1_const (b : Bool) : InBM_SigmaP 1 (fun _ : Word => b) :=
  inBM_P_to_alt true 1 (inBM_P_const b)

/-- Pointwise congruence for `InBM_BHLevel k`. -/
theorem inBM_BHLevel_congr {k : Nat} {L₁ L₂ : Word → Bool}
    (heq : ∀ x, L₁ x = L₂ x) (h : InBM_BHLevel k L₁) : InBM_BHLevel k L₂ := by
  have hfun : L₁ = L₂ := funext heq
  rwa [← hfun]

/-- Single-step monotonicity `BH_k ⊆ BH_{k+1}`. -/
theorem inBM_BHLevel_succ {k : Nat} {L : Word → Bool} (h : InBM_BHLevel k L) :
    InBM_BHLevel (k + 1) L := by
  cases k with
  | zero => exact inBM_P_to_alt true 1 h
  | succ m =>
      unfold InBM_BHLevel
      split_ifs
      · exact ⟨L, fun _ => false, h, inBM_SigmaP1_const false, fun x => by simp⟩
      · exact ⟨L, fun _ => false, h, inBM_SigmaP1_const false, fun x => by simp⟩

/-- Arbitrary-step monotonicity `BH_k ⊆ BH_m` for `k ≤ m`. -/
theorem inBM_BHLevel_mono {k m : Nat} (hkm : k ≤ m) {L : Word → Bool}
    (h : InBM_BHLevel k L) : InBM_BHLevel m L := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact inBM_BHLevel_succ ih

/-- `InBM_BHLevel` is closed under complement at the next level: `L ∈ BH_k → !L ∈ BH_{k+1}`. -/
theorem inBM_BHLevel_compl : ∀ {k : Nat} {L : Word → Bool},
    InBM_BHLevel k L → InBM_BHLevel (k + 1) (fun x => !L x)
  | 0, _, h => inBM_P_to_alt true 1 (inBM_P_not h)
  | 1, L, h => by
      show ∃ X B, InBM_SigmaP 1 X ∧ InBM_SigmaP 1 B ∧ ∀ x, (!L x) = (X x && !B x)
      exact ⟨fun _ => true, L, inBM_SigmaP1_const true, h, fun x => by simp⟩
  | k + 2, L, h => by
      unfold InBM_BHLevel at h ⊢
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [hk, ↓reduceIte] at h
        simp only [hk1, ↓reduceIte]
        rcases h with ⟨X, B, hX, hB, hspec⟩
        refine ⟨fun x => !X x, B, inBM_BHLevel_compl hX, hB, fun x => ?_⟩
        dsimp only
        rw [hspec x]
        cases X x <;> cases B x <;> rfl
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, ↓reduceIte] at h
        simp only [hk1, ↓reduceIte]
        rcases h with ⟨X, A, hX, hA, hspec⟩
        refine ⟨fun x => !X x, A, inBM_BHLevel_compl hX, hA, fun x => ?_⟩
        dsimp only
        rw [hspec x]
        cases X x <;> cases A x <;> rfl

/-- `InBM_BH` is closed under complement. -/
theorem inBM_BH_compl {L : Word → Bool} (h : InBM_BH L) : InBM_BH (fun x => !L x) :=
  let ⟨k, hk⟩ := h; ⟨k + 1, inBM_BHLevel_compl hk⟩

/-- `P ⊆ BH`. -/
theorem inBM_P_subset_BH {L : Word → Bool} (h : InBM_P L) : InBM_BH L := ⟨0, h⟩

/-- `NP ⊆ BH` (`BH_1`). -/
theorem inBM_SigmaP1_subset_BH {L : Word → Bool} (h : InBM_SigmaP 1 L) : InBM_BH L := ⟨1, h⟩

/-- `coNP ⊆ BH` (`BH_2`). -/
theorem inBM_PiP1_subset_BH {L : Word → Bool} (h : InBM_PiP 1 L) : InBM_BH L := by
  have h1 : InBM_SigmaP 1 (fun x => !L x) := (inBM_SigmaP_compl_iff_inBM_PiP 1 L).mpr h
  exact ⟨2, inBM_BHLevel_congr (fun x => by simp) (inBM_BHLevel_compl (k := 1) h1)⟩

/-- **Nested-Chain `BH` Lemma:** Given `m` `NP` acceptance languages `Acc_0, ..., Acc_{m-1}` and
`m` `NP` guard languages `G_0, ..., G_{m-1}`, the alternating chain
`H_0 = Acc_0`, `H_{t+1} = (H_t ∧ ¬G_{t+1}) ∨ Acc_{t+1}` lies in `InBM_BHLevel (2 * m + 1)`. -/
def nestedBHChain (Acc G : Nat → Word → Bool) : Nat → Word → Bool
  | 0, x => Acc 0 x
  | t + 1, x => (nestedBHChain Acc G t x && !G (t + 1) x) || Acc (t + 1) x

/-- Every `nestedBHChain Acc G m` over `InBM_SigmaP 1` languages lies in `InBM_BHLevel (2 * m + 1)`. -/
theorem inBM_BHLevel_nestedBHChain (Acc G : Nat → Word → Bool) (m : Nat)
    (hAcc : ∀ t ≤ m, InBM_SigmaP 1 (Acc t)) (hG : ∀ t ≤ m, InBM_SigmaP 1 (G t)) :
    InBM_BHLevel (2 * m + 1) (nestedBHChain Acc G m) := by
  induction m with
  | zero => exact hAcc 0 (Nat.le_refl 0)
  | succ m ih =>
      have hprev := ih (fun t ht => hAcc t (Nat.le_succ_of_le ht))
        (fun t ht => hG t (Nat.le_succ_of_le ht))
      have hdiff : InBM_BHLevel (2 * m + 2) (fun x => nestedBHChain Acc G m x && !G (m + 1) x) := by
        unfold InBM_BHLevel
        have hev : (2 * m) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte]
        exact ⟨nestedBHChain Acc G m, G (m + 1), hprev, hG (m + 1) (Nat.le_refl _), fun _ => rfl⟩
      show InBM_BHLevel (2 * m + 3) (nestedBHChain Acc G (m + 1))
      unfold InBM_BHLevel
      have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte]
      exact ⟨fun x => nestedBHChain Acc G m x && !G (m + 1) x, Acc (m + 1),
        hdiff, hAcc (m + 1) (Nat.le_refl _), fun _ => rfl⟩

/-- Exact evaluation of `nestedBHChain Acc G m x` at the maximum active index `k ≤ m`:
if `G t x = true` for all `1 ≤ t ≤ k`, and `G t x = false ∧ Acc t x = false` for all
`k < t ≤ m`, then `nestedBHChain Acc G m x = Acc k x`. -/
theorem nestedBHChain_eval_at_max (Acc G : Nat → Word → Bool) (x : Word) (m k : Nat)
    (hkm : k ≤ m)
    (hGhi : ∀ t, 1 ≤ t → t ≤ k → G t x = true)
    (hGlo : ∀ t, k < t → t ≤ m → G t x = false)
    (hAlo : ∀ t, k < t → t ≤ m → Acc t x = false) :
    nestedBHChain Acc G m x = Acc k x := by
  have hatK : nestedBHChain Acc G k x = Acc k x := by
    cases k with
    | zero => rfl
    | succ k' =>
        simp only [nestedBHChain, hGhi (k' + 1) (by omega) (Nat.le_refl _),
          Bool.not_true, Bool.and_false, Bool.false_or]
  induction m with
  | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | succ m ih =>
      by_cases hle : k ≤ m
      · have ih' := ih hle (fun t h1 h2 => hGlo t h1 (Nat.le_succ_of_le h2))
          (fun t h1 h2 => hAlo t h1 (Nat.le_succ_of_le h2))
        simp only [nestedBHChain, ih',
          hGlo (m + 1) (by omega) (Nat.le_refl _), Bool.not_false, Bool.and_true,
          hAlo (m + 1) (by omega) (Nat.le_refl _), Bool.or_false]
      · have hkeq : k = m + 1 := by omega
        subst hkeq; exact hatK

/-- Every finite conjunction of `InBM_SigmaP 1` languages indexed by a list lies in `InBM_SigmaP 1`. -/
theorem inBM_SigmaP1_list_all {α : Type} (l : List α) (P : α → Word → Bool)
    (hP : ∀ a ∈ l, InBM_SigmaP 1 (P a)) :
    InBM_SigmaP 1 (fun x => l.all fun a => P a x) := by
  induction l with
  | nil => exact inBM_SigmaP1_const true
  | cons a tl ih =>
      have h1 := hP a List.mem_cons_self
      have h2 := ih fun b hb => hP b (List.mem_cons_of_mem _ hb)
      have hand := inBM_Alt_and h1 h2
      rcases hand with ⟨degs, R, hR, hspec⟩
      exact ⟨degs, R, hR, fun x => by simpa [List.all_cons] using hspec x⟩

/-- Every finite disjunction of `InBM_SigmaP 1` languages indexed by a list lies in `InBM_SigmaP 1`. -/
theorem inBM_SigmaP1_list_any {α : Type} (l : List α) (P : α → Word → Bool)
    (hP : ∀ a ∈ l, InBM_SigmaP 1 (P a)) :
    InBM_SigmaP 1 (fun x => l.any fun a => P a x) := by
  induction l with
  | nil => exact inBM_SigmaP1_const false
  | cons a tl ih =>
      have h1 := hP a List.mem_cons_self
      have h2 := ih fun b hb => hP b (List.mem_cons_of_mem _ hb)
      have hor := inBM_Alt_or h1 h2
      rcases hor with ⟨degs, R, hR, hspec⟩
      exact ⟨degs, R, hR, fun x => by simpa [List.any_cons] using hspec x⟩

/-- Hamming weight of a Boolean tuple `v : Fin m → Bool`. -/
def tupleWeight {m : Nat} (v : Fin m → Bool) : Nat :=
  ((List.finRange m).filter fun i => v i).length

private theorem tupleWeight_le {m : Nat} (v : Fin m → Bool) : tupleWeight v ≤ m := by
  unfold tupleWeight
  calc ((List.finRange m).filter fun i => v i).length
      ≤ (List.finRange m).length := List.length_filter_le _ _
    _ = m := List.length_finRange

private theorem eq_of_le_of_tupleWeight_eq {m : Nat} {v a : Fin m → Bool}
    (hle : ∀ i : Fin m, v i = true → a i = true) (hwt : tupleWeight v = tupleWeight a) :
    v = a := by
  funext i
  by_cases hvi : v i = true
  · rw [hvi, hle i hvi]
  · have hvfalse : v i = false := Bool.eq_false_iff.mpr hvi
    rw [hvfalse]
    by_contra hne
    have hai : a i = true := by cases ha : a i <;> simp_all
    -- Then `filter v` is a strict sublist-cardinality subset of `filter a`, contradicting `hwt`.
    have hcard : ∀ (l : List (Fin m)), l.Nodup → i ∈ l →
        (l.filter fun j => v j).length < (l.filter fun j => a j).length := by
      intro l hnd hmem
      induction l with
      | nil => cases hmem
      | cons x tl ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter_cons]
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · simp only [hvfalse, hai, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            have hle_tl : (tl.filter fun j => v j).length ≤ (tl.filter fun j => a j).length := by
              clear ih hmem hnd
              induction tl with
              | nil => exact Nat.le_refl 0
              | cons y ys ihy =>
                  simp only [List.filter_cons]
                  cases hvy : v y with
                  | false =>
                      cases hay : a y
                      · simp [ihy]
                      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                  | true =>
                      rw [hle y hvy]; simp [ihy]
            omega
          · have hlt_tl := ih hnd.2 hmem'
            cases hvx : v x with
            | false =>
                cases hax : a x <;> simp <;> omega
            | true =>
                rw [hle x hvx]; simp; omega
    have hlt := hcard (List.finRange m) (List.nodup_finRange m) (List.mem_finRange i)
    unfold tupleWeight at hwt
    omega

private theorem tupleWeight_le_of_imp {m : Nat} {v a : Fin m → Bool}
    (hle : ∀ i : Fin m, v i = true → a i = true) : tupleWeight v ≤ tupleWeight a := by
  unfold tupleWeight
  have hgen : ∀ l : List (Fin m),
      (l.filter fun j => v j).length ≤ (l.filter fun j => a j).length := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons x tl ih =>
        simp only [List.filter_cons]
        cases hvx : v x with
        | false => cases hax : a x <;> simp <;> omega
        | true => rw [hle x hvx]; simp [ih]
  exact hgen (List.finRange m)

private def allBoolTuples : (m : Nat) → List (Fin m → Bool)
  | 0 => [Fin.elim0]
  | m + 1 =>
      (allBoolTuples m).map (fun f => Fin.cases false f) ++
      (allBoolTuples m).map (fun f => Fin.cases true f)

private theorem mem_allBoolTuples : ∀ {m : Nat} (v : Fin m → Bool), v ∈ allBoolTuples m
  | 0, v => by
      simp only [allBoolTuples, List.mem_singleton]
      funext i; exact i.elim0
  | m + 1, v => by
      simp only [allBoolTuples, List.mem_append, List.mem_map]
      cases hv0 : v 0 with
      | false =>
          left
          refine ⟨fun j => v j.succ, mem_allBoolTuples _, ?_⟩
          funext i; cases i using Fin.cases with
          | zero => simpa using hv0.symm
          | succ j => rfl
      | true =>
          right
          refine ⟨fun j => v j.succ, mem_allBoolTuples _, ?_⟩
          funext i; cases i using Fin.cases with
          | zero => simpa using hv0.symm
          | succ j => rfl

/-- **Finite Boolean Combination Characterization of `BH` (Cai et al. 1988 / Wagner 1987):**
A language `L` lies in `InBM_BH` if and only if `L` is a finite Boolean combination of finitely
many `InBM_SigmaP 1` (`NP`) languages. Moreover, any Boolean combination of `m` `NP` languages
belongs to `InBM_BHLevel (2 * m + 1)`. -/
theorem inBM_BH_iff_boolComb_sigmaP1 (L : Word → Bool) :
    InBM_BH L ↔
      ∃ (m : Nat) (As : Fin m → Word → Bool) (f : (Fin m → Bool) → Bool),
        (∀ i : Fin m, InBM_SigmaP 1 (As i)) ∧
        ∀ x : Word, L x = f (fun i => As i x) := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing L with
    | zero =>
        refine ⟨1, fun _ => L, fun v => v 0, fun _ => inBM_P_to_alt true 1 hk, fun _ => rfl⟩
    | succ k ih =>
        cases k with
        | zero =>
            exact ⟨1, fun _ => L, fun v => v 0, fun _ => hk, fun _ => rfl⟩
        | succ k' =>
            unfold InBM_BHLevel at hk
            split_ifs at hk with hpar
            · rcases hk with ⟨X, B, hX, hB, hspec⟩
              obtain ⟨m, As, f, hAs, hXf⟩ := ih X hX
              refine ⟨m + 1, Fin.cases B As, fun v => f (fun j => v j.succ) && !v 0,
                fun i => Fin.cases hB hAs i, fun x => ?_⟩
              simp [hspec x, hXf x]
            · rcases hk with ⟨X, A, hX, hA, hspec⟩
              obtain ⟨m, As, f, hAs, hXf⟩ := ih X hX
              refine ⟨m + 1, Fin.cases A As, fun v => f (fun j => v j.succ) || v 0,
                fun i => Fin.cases hA hAs i, fun x => ?_⟩
              simp [hspec x, hXf x]
  · rintro ⟨m, As, f, hAs, hLf⟩
    -- Group truth tables by Hamming weight `t ∈ {0, ..., m}` via `nestedBHChain`.
    let matchVec (v : Fin m → Bool) (x : Word) : Bool :=
      (List.finRange m).all fun i => if v i then As i x else true
    have hmatchNP : ∀ v : Fin m → Bool, InBM_SigmaP 1 (matchVec v) := fun v => by
      refine inBM_SigmaP1_list_all (List.finRange m)
        (fun i x => if v i then As i x else true) fun i _ => ?_
      cases v i
      · exact inBM_SigmaP1_const true
      · exact hAs i
    let Acc (t : Nat) (x : Word) : Bool :=
      ((allBoolTuples m).filter fun v => decide (tupleWeight v = t) && f v).any fun v =>
        matchVec v x
    let G (t : Nat) (x : Word) : Bool :=
      ((allBoolTuples m).filter fun v => decide (tupleWeight v = t)).any fun v =>
        matchVec v x
    have hAccNP : ∀ t ≤ m, InBM_SigmaP 1 (Acc t) := fun t _ =>
      inBM_SigmaP1_list_any _ matchVec fun v _ => hmatchNP v
    have hGNP : ∀ t ≤ m, InBM_SigmaP 1 (G t) := fun t _ =>
      inBM_SigmaP1_list_any _ matchVec fun v _ => hmatchNP v
    refine ⟨2 * m + 1, inBM_BHLevel_congr (fun x => ?_)
      (inBM_BHLevel_nestedBHChain Acc G m hAccNP hGNP)⟩
    let a : Fin m → Bool := fun i => As i x
    let k := tupleWeight a
    have hkm : k ≤ m := tupleWeight_le a
    have hmatch_iff : ∀ v : Fin m → Bool, matchVec v x = true ↔ ∀ i, v i = true → a i = true := by
      intro v
      simp only [matchVec, List.all_eq_true, List.mem_finRange, true_implies]
      constructor
      · intro h i hvi; have hi := h i; rw [hvi] at hi; exact hi
      · intro h i; cases hvi : v i; rfl; exact h i hvi
    have hGhi : ∀ t, 1 ≤ t → t ≤ k → G t x = true := by
      intro t _ htk
      -- Choose a weight-`t` sub-tuple `v ≤ a` by taking the first `t` true positions of `a`.
      let pos := (List.finRange m).filter fun i => a i
      have hposLen : pos.length = k := rfl
      let sub := pos.take t
      have hsubLen : sub.length = t := by simp [sub, hposLen, Nat.min_eq_left htk]
      have hsubNd : sub.Nodup := ((List.nodup_finRange m).filter _).take
      let v : Fin m → Bool := fun i => decide (i ∈ sub)
      have hv_imp : ∀ i, v i = true → a i = true := fun i hvi => by
        have hmem : i ∈ sub := by simpa [v] using hvi
        have hmemP : i ∈ pos := List.mem_of_mem_take hmem
        exact (List.mem_filter.mp hmemP).2
      have hv_wt : tupleWeight v = t := by
        unfold tupleWeight
        have hfilt : (List.finRange m).filter (fun i => v i) =
            (List.finRange m).filter (fun i => decide (i ∈ sub)) := rfl
        rw [hfilt]
        have h1 : ∀ (l s : List (Fin m)), l.Nodup → s.Nodup → (∀ j ∈ s, j ∈ l) →
            (l.filter fun i => decide (i ∈ s)).length = s.length := by
          intro l
          induction l with
          | nil =>
              intro s _ _ hsin
              cases s with
              | nil => rfl
              | cons y ys => exfalso; exact List.not_mem_nil (hsin y List.mem_cons_self)
          | cons y ys ihl =>
              intro s hnd hsnd hsin
              rw [List.nodup_cons] at hnd
              simp only [List.filter_cons]
              by_cases hy : y ∈ s
              · simp only [hy, decide_true, ↓reduceIte, List.length_cons]
                let s' := s.erase y
                have hs'nd : s'.Nodup := hsnd.erase y
                have hs'in : ∀ j ∈ s', j ∈ ys := fun j hj => by
                  have hne : j ≠ y := by
                    intro hjeq; subst hjeq
                    have hnot : j ∉ s.erase j := List.Nodup.not_mem_erase hsnd
                    exact hnot hj
                  have hmemS : j ∈ s := List.mem_of_mem_erase hj
                  rcases List.mem_cons.mp (hsin j hmemS) with rfl | hys
                  · exact absurd rfl hne
                  · exact hys
                have heqF : ys.filter (fun i => decide (i ∈ s)) =
                    ys.filter (fun i => decide (i ∈ s')) := by
                  refine List.filter_congr fun j hj => ?_
                  have hne : j ≠ y := fun h => hnd.1 (h ▸ hj)
                  simp [s', List.mem_erase_of_ne hne]
                rw [heqF, ihl s' hnd.2 hs'nd hs'in, List.length_erase_of_mem hy]
                have hposS : 0 < s.length := List.length_pos_of_mem hy
                omega
              · simp only [hy, decide_false, ↓reduceIte]
                refine ihl s hnd.2 hsnd fun j hj => ?_
                rcases List.mem_cons.mp (hsin j hj) with rfl | hys
                · exact absurd hj hy
                · exact hys
        rw [h1 (List.finRange m) sub (List.nodup_finRange m) hsubNd
          (fun j _ => List.mem_finRange j), hsubLen]
      simp only [G, List.any_eq_true, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨v, ⟨mem_allBoolTuples v, hv_wt⟩, (hmatch_iff v).mpr hv_imp⟩
    have hGlo : ∀ t, k < t → t ≤ m → G t x = false := by
      intro t hkt _
      apply Bool.eq_false_iff.mpr
      intro hGt
      simp only [G, List.any_eq_true, List.mem_filter, decide_eq_true_eq] at hGt
      rcases hGt with ⟨v, ⟨_, hvwt⟩, hmv⟩
      have hle := tupleWeight_le_of_imp ((hmatch_iff v).mp hmv)
      omega
    have hAlo : ∀ t, k < t → t ≤ m → Acc t x = false := by
      intro t hkt _
      apply Bool.eq_false_iff.mpr
      intro hAt
      simp only [Acc, List.any_eq_true, List.mem_filter, Bool.and_eq_true,
        decide_eq_true_eq] at hAt
      rcases hAt with ⟨v, ⟨_, hvwt, _⟩, hmv⟩
      have hle := tupleWeight_le_of_imp ((hmatch_iff v).mp hmv)
      omega
    rw [nestedBHChain_eval_at_max Acc G x m k hkm hGhi hGlo hAlo, hLf x]
    apply Bool.eq_iff_iff.mpr
    simp only [Acc, List.any_eq_true, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨v, ⟨_, hvwt, hfv⟩, hmv⟩
      have hveq : v = a := eq_of_le_of_tupleWeight_eq ((hmatch_iff v).mp hmv) hvwt
      subst hveq; exact hfv
    · intro hfa
      exact ⟨a, ⟨mem_allBoolTuples a, rfl, hfa⟩, (hmatch_iff a).mpr fun _ h => h⟩

/-- `InBM_BH` is closed under conjunction (`∧`). -/
theorem inBM_BH_and {L₁ L₂ : Word → Bool} (h₁ : InBM_BH L₁) (h₂ : InBM_BH L₂) :
    InBM_BH (fun x => L₁ x && L₂ x) := by
  obtain ⟨m₁, As₁, f₁, hAs₁, hL₁⟩ := (inBM_BH_iff_boolComb_sigmaP1 L₁).mp h₁
  obtain ⟨m₂, As₂, f₂, hAs₂, hL₂⟩ := (inBM_BH_iff_boolComb_sigmaP1 L₂).mp h₂
  let As : Fin (m₁ + m₂) → Word → Bool := fun i =>
    if h : i.val < m₁ then As₁ ⟨i.val, h⟩ else As₂ ⟨i.val - m₁, by omega⟩
  refine (inBM_BH_iff_boolComb_sigmaP1 _).mpr ⟨m₁ + m₂, As,
    fun v => f₁ (fun i => v ⟨i.val, by omega⟩) && f₂ (fun j => v ⟨m₁ + j.val, by omega⟩),
    fun i => ?_, fun x => ?_⟩
  · dsimp only [As]; split_ifs with hi
    · exact hAs₁ ⟨i.val, hi⟩
    · exact hAs₂ ⟨i.val - m₁, by omega⟩
  · rw [hL₁ x, hL₂ x]
    congr 2
    · funext i; dsimp only [As]; simp [i.isLt]
    · funext j; dsimp only [As]; simp [show ¬(m₁ + j.val < m₁) by omega]

/-- `InBM_BH` is closed under disjunction (`∨`). -/
theorem inBM_BH_or {L₁ L₂ : Word → Bool} (h₁ : InBM_BH L₁) (h₂ : InBM_BH L₂) :
    InBM_BH (fun x => L₁ x || L₂ x) := by
  have h := inBM_BH_compl (inBM_BH_and (inBM_BH_compl h₁) (inBM_BH_compl h₂))
  rcases h with ⟨k, hk⟩
  exact ⟨k, inBM_BHLevel_congr (fun x => by cases L₁ x <;> cases L₂ x <;> rfl) hk⟩

/-! ## Section 4: Bounded-Query Adaptive `NP` Oracle Classes (`P^{NP[log n]}`, `P^{NP}`) -/

/-- Run an adaptive polynomial-time query generator `nextQuery` against oracle `O : Word → Bool`
for `t` steps on input `x`, returning the `t`-bit history of oracle answers. -/
def runAdaptiveOracle (nextQuery : Word → Word) (O : Word → Bool) (x : Word) : Nat → Word
  | 0 => []
  | t + 1 =>
      let h := runAdaptiveOracle nextQuery O x t
      h ++ [O (nextQuery (pairWord x h))]

/-- `runAdaptiveOracle` after `t` steps produces an answer history of exact length `t`. -/
@[simp] theorem runAdaptiveOracle_length (nextQuery : Word → Word) (O : Word → Bool)
    (x : Word) (t : Nat) :
    (runAdaptiveOracle nextQuery O x t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runAdaptiveOracle, ih]

/-- Taking the first `j` bits of a `t`-step oracle history (`j ≤ t`) recovers the `j`-step
history. -/
theorem runAdaptiveOracle_take (nextQuery : Word → Word) (O : Word → Bool) (x : Word) :
    ∀ {j t : Nat}, j ≤ t →
      (runAdaptiveOracle nextQuery O x t).take j = runAdaptiveOracle nextQuery O x j := by
  intro j t hjt
  induction t with
  | zero =>
      have hj0 : j = 0 := by omega
      subst hj0; rfl
  | succ t ih =>
      by_cases hle : j ≤ t
      · simp only [runAdaptiveOracle]
        rw [List.take_append_of_le_length (by simp [hle]), ih hle]
      · have hjeq : j = t + 1 := by omega
        subst hjeq
        exact List.take_of_length_le (by rw [runAdaptiveOracle_length])

/-- Exact characterization of the `t`-step adaptive oracle history: a word `hist` equals
`runAdaptiveOracle nextQuery O x t` iff `hist.length = t` and for every `j < t`,
`hist.getD j false = O (nextQuery (pairWord x (hist.take j)))`. -/
theorem eq_runAdaptiveOracle_iff (nextQuery : Word → Word) (O : Word → Bool)
    (x hist : Word) (t : Nat) :
    hist = runAdaptiveOracle nextQuery O x t ↔
      hist.length = t ∧
      ∀ j : Nat, j < t → hist.getD j false = O (nextQuery (pairWord x (hist.take j))) := by
  constructor
  · rintro rfl
    refine ⟨runAdaptiveOracle_length nextQuery O x t, fun j hj => ?_⟩
    have htake := runAdaptiveOracle_take nextQuery O x (Nat.le_of_lt hj)
    have htake1 := runAdaptiveOracle_take nextQuery O x (Nat.succ_le_of_lt hj)
    have hget : (runAdaptiveOracle nextQuery O x t).getD j false =
        (runAdaptiveOracle nextQuery O x (j + 1)).getD j false := by
      rw [← htake1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_self j)]
    rw [hget, htake]
    simp only [runAdaptiveOracle, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp), runAdaptiveOracle_length, Nat.sub_self]
    rfl
  · rintro ⟨hlen, hstep⟩
    induction t generalizing hist with
    | zero => exact List.length_eq_zero_iff.mp hlen
    | succ t ih =>
        have hlenT : (hist.take t).length = t := by rw [List.length_take]; omega
        have hpre : hist.take t = runAdaptiveOracle nextQuery O x t := by
          refine ih (hist.take t) hlenT fun j hj => ?_
          have hj1 : j < t + 1 := Nat.lt_succ_of_lt hj
          have h1 := hstep j hj1
          have htake_j : (hist.take t).take j = hist.take j := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hj)]
          have hget_j : (hist.take t).getD j false = hist.getD j false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
          rw [hget_j, htake_j, h1]
        have hlast := hstep t (Nat.lt_succ_self t)
        rw [hpre] at hlast
        have hsplit : hist = hist.take t ++ [hist.getD t false] := by
          refine List.ext_getElem (by simp [hlen, hlenT]) fun j hj1 hj2 => ?_
          by_cases hjt : j < t
          · rw [List.getElem_append_left (by omega), List.getElem_take]
          · have hjeq : j = t := by omega
            subst hjeq
            have hidx : (hist.take j).length ≤ j := by omega
            rw [List.getElem_append_right hidx]
            have hsub : j - (hist.take j).length = 0 := by omega
            simp only [hsub, List.getElem_singleton, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hj1, Option.getD_some]
        rw [hsplit, hpre, hlast]; rfl

/-- Polynomial-time language decided with `≤ q(|x|)` adaptive queries to oracle `O`:
there exist polynomial-time `budget`, `nextQuery ∈ InBM_FP` and `decideOut ∈ InBM_P` such that
`|(budget x)| ≤ q(|x|)` and `L x = decideOut (pairWord x (runAdaptiveOracle nextQuery O x |(budget x)|))`. -/
def InBM_OracleP (O : Word → Bool) (q : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (budget nextQuery : Word → Word) (decideOut : Word → Bool),
    InBM_FP budget ∧ InBM_FP nextQuery ∧ InBM_P decideOut ∧
    (∀ x : Word, (budget x).length ≤ q x.length) ∧
    ∀ x : Word, L x = decideOut (pairWord x (runAdaptiveOracle nextQuery O x (budget x).length))

/-- `P^{NP[q(n)]}`: polynomial-time computation with at most `q(n)` adaptive queries to an
`InBM_SigmaP 1` (`NP`) oracle. -/
def InBM_PNPBounded (q : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ O : Word → Bool, InBM_SigmaP 1 O ∧ InBM_OracleP O q L

/-- `P^{NP[log n]}` (`Θ^p_2`): polynomial time with `O(log n)` adaptive `NP` oracle queries. -/
def InBM_PNPLog (L : Word → Bool) : Prop :=
  ∃ c : Nat, InBM_PNPBounded (fun n => c * (Nat.log2 (n + 1) + 1)) L

/-- `P^{NP}` (`Δ^p_2`): polynomial time with `poly(n)` adaptive `NP` oracle queries. -/
def InBM_PNP (L : Word → Bool) : Prop :=
  ∃ c k : Nat, InBM_PNPBounded (fun n => c * (n + 1) ^ k) L

/-- Monotonicity of `InBM_OracleP` in the query-count bound `q`. -/
theorem inBM_OracleP_mono {O : Word → Bool} {q₁ q₂ : Nat → Nat} (hq : ∀ n, q₁ n ≤ q₂ n)
    {L : Word → Bool} (h : InBM_OracleP O q₁ L) : InBM_OracleP O q₂ L := by
  rcases h with ⟨budget, nextQuery, decideOut, hB, hQ, hD, hlen, hspec⟩
  exact ⟨budget, nextQuery, decideOut, hB, hQ, hD,
    fun x => Nat.le_trans (hlen x) (hq x.length), hspec⟩

/-- Monotonicity of `InBM_PNPBounded` in the query-count bound `q`. -/
theorem inBM_PNPBounded_mono {q₁ q₂ : Nat → Nat} (hq : ∀ n, q₁ n ≤ q₂ n)
    {L : Word → Bool} (h : InBM_PNPBounded q₁ L) : InBM_PNPBounded q₂ L :=
  let ⟨O, hO, hrun⟩ := h; ⟨O, hO, inBM_OracleP_mono hq hrun⟩

/-- `InBM_OracleP O q` is closed under complement. -/
theorem inBM_OracleP_compl {O : Word → Bool} {q : Nat → Nat} {L : Word → Bool}
    (h : InBM_OracleP O q L) : InBM_OracleP O q (fun x => !L x) := by
  rcases h with ⟨budget, nextQuery, decideOut, hB, hQ, hD, hlen, hspec⟩
  exact ⟨budget, nextQuery, fun u => !decideOut u, hB, hQ, inBM_P_not hD, hlen,
    fun x => by dsimp only; rw [hspec x]⟩

/-- `InBM_PNPBounded q` is closed under complement. -/
theorem inBM_PNPBounded_compl {q : Nat → Nat} {L : Word → Bool}
    (h : InBM_PNPBounded q L) : InBM_PNPBounded q (fun x => !L x) :=
  let ⟨O, hO, hrun⟩ := h; ⟨O, hO, inBM_OracleP_compl hrun⟩

/-- `P^{NP[log n]}` (`InBM_PNPLog`) is closed under complement. -/
theorem inBM_PNPLog_compl {L : Word → Bool} (h : InBM_PNPLog L) :
    InBM_PNPLog (fun x => !L x) :=
  let ⟨c, hc⟩ := h; ⟨c, inBM_PNPBounded_compl hc⟩

/-- `P^{NP}` (`InBM_PNP`) is closed under complement. -/
theorem inBM_PNP_compl {L : Word → Bool} (h : InBM_PNP L) :
    InBM_PNP (fun x => !L x) :=
  let ⟨c, k, hck⟩ := h; ⟨c, k, inBM_PNPBounded_compl hck⟩

/-- Inclusion `P^{NP[log n]} ⊆ P^{NP}` (`Θ^p_2 ⊆ Δ^p_2`). -/
theorem inBM_PNPLog_subset_inBM_PNP {L : Word → Bool} (h : InBM_PNPLog L) : InBM_PNP L := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, 1, inBM_PNPBounded_mono (fun n => ?_) hc⟩
  rw [Nat.pow_one]
  exact Nat.mul_le_mul_left c (by have := nat_log2_succ_le_self n; omega)

/-- Constant-query `P^{NP[m]}` embeds into `P^{NP[log n]}`. -/
theorem inBM_PNPBounded_const_subset_PNPLog {m : Nat} {L : Word → Bool}
    (h : InBM_PNPBounded (fun _ => m) L) : InBM_PNPLog L :=
  ⟨m, inBM_PNPBounded_mono (fun _ => Nat.le_mul_of_pos_right m (Nat.succ_pos _)) h⟩

private theorem core_getBitConst {f : Word → Word} (hf : CorePolyTimeFn f) (j : Nat) :
    CorePolyTimeFn (fun u => [(f u).getD j false]) :=
  (core_headBool (core_drop hf (core_const (List.replicate j true)))).of_eq fun u => by
    simp only [List.length_replicate, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD,
      List.head?_drop]

private theorem core_boolFunc_eval {m : Nat} (f : (Fin m → Bool) → Bool) :
    CorePolyTimeFn (fun u : Word => [f (fun i => u.getD i.val false)]) := by
  have hgen : ∀ (l : List (Fin m → Bool)),
      CorePolyTimeFn (fun u : Word =>
        [l.any fun v => (List.finRange m).all fun i => (u.getD i.val false == v i)]) := by
    intro l
    induction l with
    | nil => exact core_const [false]
    | cons v tl ih =>
        have hv : CorePolyTimeFn (fun u : Word =>
            [(List.finRange m).all fun i => (u.getD i.val false == v i)]) := by
          have hall : ∀ (is : List (Fin m)),
              CorePolyTimeFn (fun u : Word =>
                [is.all fun i => (u.getD i.val false == v i)]) := by
            intro is
            induction is with
            | nil => exact core_const [true]
            | cons i itl ihi =>
                have hi := core_eq (core_getBitConst core_id i.val) (core_const [v i])
                exact (core_andBool hi ihi).of_eq fun u => by
                  simp [List.all_cons]
          exact hall (List.finRange m)
        exact (core_orBool hv ih).of_eq fun u => by simp [List.any_cons]
  refine (hgen ((allBoolTuples m).filter f)).of_eq fun u => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq]
  constructor
  · rintro ⟨v, ⟨_, hfv⟩, heq⟩
    have hfun : (fun i : Fin m => u.getD i.val false) = v := funext heq
    rwa [hfun]
  · intro hfu
    exact ⟨fun i => u.getD i.val false, ⟨mem_allBoolTuples _, hfu⟩, fun _ => rfl⟩

/-- Inclusion `BH ⊆ P^{NP[log n]}` (`BH ⊆ Θ^p_2`): every language in the Boolean Hierarchy is
decided with `O(1) ≤ O(log n)` queries to a single `InBM_SigmaP 1` oracle. -/
theorem inBM_BH_subset_inBM_PNPLog {L : Word → Bool} (h : InBM_BH L) : InBM_PNPLog L := by
  obtain ⟨m, As, f, hAs, hLf⟩ := (inBM_BH_iff_boolComb_sigmaP1 L).mp h
  -- Tagged oracle `O (pairWord tag x) = As tag.length x` for `tag.length < m`.
  let O : Word → Bool := fun z =>
    (List.finRange m).any fun i => decide ((fstWord z).length = i.val) && As i (sndWord z)
  have hO : InBM_SigmaP 1 O := by
    refine inBM_SigmaP1_list_any (List.finRange m)
      (fun i z => decide ((fstWord z).length = i.val) && As i (sndWord z)) fun i _ => ?_
    have htag : InBM_P (fun z : Word => decide ((fstWord z).length = i.val)) :=
      (inBM_P_iff_corePolyTimeFn _).mpr
        ((core_lenEq core_fst (core_const (List.replicate i.val true))).of_eq fun z => by
          simp [List.length_replicate])
    have hAi : InBM_SigmaP 1 (fun z => As i (sndWord z)) :=
      inBM_Alt_precomp (hAs i) ((corePolyTimeFn_iff_bmPolyTimeFn _).mp core_snd)
    exact inBM_Alt_and (inBM_P_to_alt true 1 htag) hAi
  have hO_tag : ∀ (i : Fin m) (x : Word), O (pairWord (List.replicate i.val true) x) = As i x := by
    intro i x
    apply Bool.eq_iff_iff.mpr
    simp only [O, List.any_eq_true, List.mem_finRange, true_and, fstWord_pairWord,
      sndWord_pairWord, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, hAj⟩
      have hij : i = j := Fin.ext hj
      rwa [hij]
    · intro hAi; exact ⟨i, rfl, hAi⟩
  let budget : Word → Word := fun _ => List.replicate m true
  let nextQuery : Word → Word := fun p => pairWord (List.replicate (sndWord p).length true) (fstWord p)
  let decideOut : Word → Bool := fun p => f (fun i => (sndWord p).getD i.val false)
  have hB : InBM_FP budget := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const _)
  have hQ : InBM_FP nextQuery :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_pair (core_toUnary core_snd) core_fst)
  have hD : InBM_P decideOut :=
    (inBM_P_iff_corePolyTimeFn _).mpr (core_comp (core_boolFunc_eval f) core_snd)
  refine inBM_PNPBounded_const_subset_PNPLog (m := m) ⟨O, hO, budget, nextQuery, decideOut,
    hB, hQ, hD, fun _ => by simp [budget], fun x => ?_⟩
  simp only [budget, List.length_replicate, decideOut, sndWord_pairWord, hLf x]
  congr 1; funext i
  have hEq := (eq_runAdaptiveOracle_iff nextQuery O x (runAdaptiveOracle nextQuery O x m) m).mp rfl
  rw [hEq.2 i.val i.isLt]
  simp only [nextQuery, fstWord_pairWord, sndWord_pairWord, List.length_take,
    runAdaptiveOracle_length, Nat.min_eq_left (Nat.le_of_lt i.isLt), hO_tag i x]

/-- Extract slot `t` from a right-nested `pairWord`-packed list (same semantics as
`ViPHKPTDeltaAdvice.getSlot`). -/
def getPackedSlot : Nat → Word → Word
  | 0, w => fstWord w
  | t + 1, w => getPackedSlot t (sndWord w)

/-- Pack a list of binary words into a right-nested `pairWord` chain. -/
def packWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (packWordList ws)

/-- `getPackedSlot t (packWordList ws)` returns `ws[t]` for every `t < ws.length`. -/
theorem getPackedSlot_packWordList : ∀ (ws : List Word) (t : Nat) (ht : t < ws.length),
    getPackedSlot t (packWordList ws) = ws[t]
  | [], _, ht => absurd ht (Nat.not_lt_zero _)
  | w :: _, 0, _ => by simp [getPackedSlot, packWordList]
  | _ :: ws, t + 1, ht => by
      simp only [getPackedSlot, packWordList, sndWord_pairWord, List.getElem_cons_succ]
      exact getPackedSlot_packWordList ws t (by simp at ht; omega)

/-- Bit-length upper bound on `packWordList ws` when each entry has length `≤ B`. -/
theorem packWordList_length_le (B : Nat) : ∀ ws : List Word,
    (∀ w ∈ ws, w.length ≤ B) → (packWordList ws).length ≤ ws.length * (2 * B + 1)
  | [], _ => Nat.zero_le _
  | w :: ws, hw => by
      have h1 := hw w List.mem_cons_self
      have h2 := packWordList_length_le B ws fun u hu => hw u (List.mem_cons_of_mem _ hu)
      simp only [packWordList, pairWord_length, List.length_cons, Nat.succ_mul]
      nlinarith

private theorem foldl_sndWord_eq : ∀ (ts w : Word),
    fstWord (ts.foldl (fun a _ => sndWord a) w) = getPackedSlot ts.length w
  | [], _ => rfl
  | _ :: ts, w => by
      simp only [List.foldl_cons, List.length_cons, getPackedSlot]
      exact foldl_sndWord_eq ts (sndWord w)

/-- Extracting slot `(tFn u).length` from a `packWordList` word is computable in `CorePolyTimeFn`. -/
theorem core_getPackedSlot {tFn wFn : Word → Word}
    (ht : CorePolyTimeFn tFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => getPackedSlot (tFn u).length (wFn u)) := by
  rcases hw with ⟨ww⟩
  have hw' : CorePolyTimeFn wFn := ⟨ww⟩
  have hstep : CorePolyTimeFn (fun p => sndWord (fstWord (sndWord p))) :=
    core_snd_of (core_fst_of core_snd)
  have hlenW : ∀ u : Word, (wFn u).length ≤ ww.coeff * (u.length + 1) ^ ww.deg := by
    intro u
    obtain ⟨r, hr⟩ := ww.spec u
    exact Nat.le_trans (evalExpr_length_le hr) (Nat.sub_le _ _)
  have hloop := core_loopBits_bounded ht hw' hstep
    (fun u acc => acc.length ≤ (wFn u).length) ww.coeff ww.deg
    (fun _ => Nat.le_refl _)
    (fun u _ acc hacc => ⟨Nat.le_trans hacc (hlenW u), Nat.le_trans (sndWord_length_le acc) hacc⟩)
  exact (core_fst_of hloop).of_eq fun u => foldl_sndWord_eq (tFn u) (wFn u)

/-- Every `CorePolyTimeFn` function admits an explicit polynomial output-length bound. -/
theorem core_poly_length_bound {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ c k : Nat, ∀ u : Word, (f u).length ≤ c * (u.length + 1) ^ k := by
  rcases hf with ⟨wf⟩
  refine ⟨wf.coeff, wf.deg, fun u => ?_⟩
  obtain ⟨r, hr⟩ := wf.spec u
  exact Nat.le_trans (evalExpr_length_le hr) (Nat.sub_le _ _)

/-- Inclusion `P^{NP} ⊆ Σ^p_2` (`Δ^p_2 ⊆ Σ^p_2`): every polynomial-time adaptive `NP`-oracle
language admits an `∃ (hist, posWits) ∀ (j, negWit)` clocked `BinaryMachine` characterization. -/
theorem inBM_PNP_subset_inBM_SigmaP2 {L : Word → Bool} (h : InBM_PNP L) :
    InBM_SigmaP 2 L := by
  rcases h with ⟨cQ, kQ, O, hO, budget, nextQuery, decideOut, hB, hQ, hD, hBlen, hspec⟩
  rcases hO with ⟨degsO, RO, hRO, hOspec⟩
  let dO := degsO 0
  have hBc := (corePolyTimeFn_iff_bmPolyTimeFn budget).mpr hB
  have hQc := (corePolyTimeFn_iff_bmPolyTimeFn nextQuery).mpr hQ
  have hDc := (inBM_P_iff_corePolyTimeFn decideOut).mp hD
  have hROc := (inBM_P_iff_corePolyTimeFn RO).mp hRO
  obtain ⟨cN, kN, hNlen⟩ := core_poly_length_bound hQc
  -- Uniform polynomial upper bound on query length `z_j = nextQuery (pairWord x (hist.take j))`
  -- whenever `|hist| ≤ cQ * (|x| + 1)^kQ`.
  let cPair := 2 + cQ + 2
  let kPair := max kQ 1
  have hpair_le : ∀ (x pre : Word), pre.length ≤ cQ * (x.length + 1) ^ kQ →
      (pairWord x pre).length + 1 ≤ cPair * (x.length + 1) ^ kPair := by
    intro x pre hpre
    have h1 : 1 ≤ (x.length + 1) ^ kPair := Nat.one_le_pow kPair (x.length + 1) (Nat.succ_pos _)
    have hx : x.length + 1 ≤ (x.length + 1) ^ kPair := by
      simpa only [Nat.pow_one] using
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right kQ 1)
    have hq : (x.length + 1) ^ kQ ≤ (x.length + 1) ^ kPair :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left kQ 1)
    have hpre' : pre.length ≤ cQ * (x.length + 1) ^ kPair :=
      Nat.le_trans hpre (Nat.mul_le_mul_left cQ hq)
    simp only [pairWord_length, cPair]
    calc 2 * x.length + pre.length + 1 + 1
        ≤ 2 * (x.length + 1) ^ kPair + cQ * (x.length + 1) ^ kPair + 2 * (x.length + 1) ^ kPair := by
          omega
      _ = (2 + cQ + 2) * (x.length + 1) ^ kPair := by ring
  let cZ := cN * cPair ^ kN
  let kZ := kPair * kN
  have hZlen : ∀ (x pre : Word), pre.length ≤ cQ * (x.length + 1) ^ kQ →
      (nextQuery (pairWord x pre)).length ≤ cZ * (x.length + 1) ^ kZ := by
    intro x pre hpre
    calc (nextQuery (pairWord x pre)).length
        ≤ cN * ((pairWord x pre).length + 1) ^ kN := hNlen (pairWord x pre)
      _ ≤ cN * (cPair * (x.length + 1) ^ kPair) ^ kN :=
          Nat.mul_le_mul_left cN (Nat.pow_le_pow_left (hpair_le x pre hpre) kN)
      _ = cZ * (x.length + 1) ^ kZ := by
          dsimp only [cZ, kZ]; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
  -- Bound on a single positive witness `w_j` (`|w_j| ≤ (|z_j| + 2)^dO`).
  let cW := (cZ + 2) ^ dO
  let kW := kZ * dO
  have hWlen : ∀ (x pre : Word), pre.length ≤ cQ * (x.length + 1) ^ kQ →
      ((nextQuery (pairWord x pre)).length + 2) ^ dO ≤ cW * (x.length + 1) ^ kW := by
    intro x pre hpre
    have h1 : 1 ≤ (x.length + 1) ^ kZ := Nat.one_le_pow kZ (x.length + 1) (Nat.succ_pos _)
    have hle := hZlen x pre hpre
    have hsum : (nextQuery (pairWord x pre)).length + 2 ≤ (cZ + 2) * (x.length + 1) ^ kZ := by
      rw [Nat.add_mul]; omega
    calc ((nextQuery (pairWord x pre)).length + 2) ^ dO
        ≤ ((cZ + 2) * (x.length + 1) ^ kZ) ^ dO := Nat.pow_le_pow_left hsum dO
      _ = cW * (x.length + 1) ^ kW := by dsimp only [cW, kW]; rw [Nat.mul_pow, ← Nat.pow_mul]
  -- Existential witness `u = pairWord hist posWits` has polynomial length `≤ (|x| + 2)^degU`.
  let cU := 2 * cQ + cQ * (2 * cW + 1) + 1
  let kU := kQ + kW
  let degU := cU + kU
  -- Universal challenge `v = pairWord (List.replicate j true) w` has length `≤ (|pairWord x u| + 2)^degV`.
  let cV := 2 * cQ + cW + 1
  let kV := max kQ kW
  let degV := cV + kV
  -- Base `InBM_P` predicate `R` on `pairWord (pairWord x u) v`.
  let checkPosAt (x hist posWits : Word) (j : Nat) : Bool :=
    if hist.getD j false then
      let z := nextQuery (pairWord x (hist.take j))
      let w := getPackedSlot j posWits
      decide (w.length ≤ (z.length + 2) ^ dO) && RO (pairWord z w)
    else true
  let R : Word → Bool := fun pkt =>
    let x := fstWord (fstWord pkt)
    let u := sndWord (fstWord pkt)
    let v := sndWord pkt
    let hist := fstWord u
    let posWits := sndWord u
    let j := (fstWord v).length
    let w := sndWord v
    decide (hist.length = (budget x).length) &&
    decideOut (pairWord x hist) &&
    ((List.range hist.length).all (checkPosAt x hist posWits)) &&
    (if decide (j < hist.length) && !(hist.getD j false) &&
        decide (w.length ≤ ((nextQuery (pairWord x (hist.take j))).length + 2) ^ dO) then
      !RO (pairWord (nextQuery (pairWord x (hist.take j))) w)
    else true)
  have hR : InBM_P R := by
    rw [inBM_P_iff_corePolyTimeFn]
    have hxFn := core_fst_of core_fst
    have huFn := core_snd_of core_fst
    have hvFn := core_snd
    have hhistFn := core_fst_of huFn
    have hposFn := core_snd_of huFn
    have hEqB : CorePolyTimeFn (fun pkt =>
        [decide ((fstWord (sndWord (fstWord pkt))).length =
          (budget (fstWord (fstWord pkt))).length)]) :=
      core_lenEq hhistFn (core_comp hBc hxFn)
    have hDec : CorePolyTimeFn (fun pkt =>
        [decideOut (pairWord (fstWord (fstWord pkt)) (fstWord (sndWord (fstWord pkt))))]) :=
      core_comp hDc (core_pair hxFn hhistFn)
    -- `checkPosAt` in `CorePolyTimeFn` on `pairWord pkt (List.replicate j true)`.
    have hPosBody : CorePolyTimeFn (fun p =>
        [checkPosAt (fstWord (fstWord (fstWord p)))
          (fstWord (sndWord (fstWord (fstWord p))))
          (sndWord (sndWord (fstWord (fstWord p)))) (sndWord p).length]) := by
      have hpkt := core_fst
      have hjU := core_snd
      have hx' := core_fst_of (core_fst_of hpkt)
      have hu' := core_snd_of (core_fst_of hpkt)
      have hhist' := core_fst_of hu'
      have hpos' := core_snd_of hu'
      have hbit : CorePolyTimeFn (fun p =>
          [(fstWord (sndWord (fstWord (fstWord p)))).getD (sndWord p).length false]) :=
        (core_headBool (core_drop hhist' hjU)).of_eq fun p => by
          simp only [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]
      have hz' := core_comp hQc (core_pair hx' (core_take hhist' hjU))
      have hw' := core_getPackedSlot hjU hpos'
      have hwLen' : CorePolyTimeFn (fun p =>
          [decide ((getPackedSlot (sndWord p).length
            (sndWord (sndWord (fstWord (fstWord p))))).length ≤
            ((nextQuery (pairWord (fstWord (fstWord (fstWord p)))
              ((fstWord (sndWord (fstWord (fstWord p)))).take (sndWord p).length))).length + 2) ^ dO)]) :=
        (core_lenLe hw' (core_polyPlusTwoUnary hz' dO)).of_eq fun p => by
          simp [List.length_replicate]
      have hRO' := core_comp hROc (core_pair hz' hw')
      exact (core_iteBool hbit (core_andBool hwLen' hRO') (core_const [true])).of_eq fun p => by
        dsimp only [checkPosAt]
        cases (fstWord (sndWord (fstWord (fstWord p)))).getD (sndWord p).length false <;> rfl
    have hAllPos : CorePolyTimeFn (fun pkt =>
        [(List.range (fstWord (sndWord (fstWord pkt))).length).all
          (checkPosAt (fstWord (fstWord pkt)) (fstWord (sndWord (fstWord pkt)))
            (sndWord (sndWord (fstWord pkt))))]) :=
      core_boundedAll hhistFn hPosBody
    -- Negative check for `(j, w)` unpacked from `v`.
    have hjV := core_fst_of hvFn
    have hwV := core_snd_of hvFn
    have hjLt : CorePolyTimeFn (fun pkt =>
        [decide ((fstWord (sndWord pkt)).length < (fstWord (sndWord (fstWord pkt))).length)]) :=
      core_lenLt hjV hhistFn
    have hbitV : CorePolyTimeFn (fun pkt =>
        [(fstWord (sndWord (fstWord pkt))).getD (fstWord (sndWord pkt)).length false]) :=
      (core_headBool (core_drop hhistFn hjV)).of_eq fun pkt => by
        simp only [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]
    have hzV := core_comp hQc (core_pair hxFn (core_take hhistFn hjV))
    have hwVLen : CorePolyTimeFn (fun pkt =>
        [decide ((sndWord (sndWord pkt)).length ≤
          ((nextQuery (pairWord (fstWord (fstWord pkt))
            ((fstWord (sndWord (fstWord pkt))).take (fstWord (sndWord pkt)).length))).length + 2) ^ dO)]) :=
      (core_lenLe hwV (core_polyPlusTwoUnary hzV dO)).of_eq fun pkt => by
        simp [List.length_replicate]
    have hNegCond := core_andBool (core_andBool hjLt (core_notBool hbitV)) hwVLen
    have hROV : CorePolyTimeFn (fun pkt =>
        [RO (pairWord (nextQuery (pairWord (fstWord (fstWord pkt))
          ((fstWord (sndWord (fstWord pkt))).take (fstWord (sndWord pkt)).length)))
          (sndWord (sndWord pkt)))]) :=
      (core_comp hROc (core_pair hzV hwV)).of_eq fun _ => rfl
    have hNegChk : CorePolyTimeFn (fun pkt =>
        [if decide ((fstWord (sndWord pkt)).length < (fstWord (sndWord (fstWord pkt))).length) &&
            !(fstWord (sndWord (fstWord pkt))).getD (fstWord (sndWord pkt)).length false &&
            decide ((sndWord (sndWord pkt)).length ≤
              ((nextQuery (pairWord (fstWord (fstWord pkt))
                ((fstWord (sndWord (fstWord pkt))).take (fstWord (sndWord pkt)).length))).length + 2) ^ dO)
          then !RO (pairWord (nextQuery (pairWord (fstWord (fstWord pkt))
            ((fstWord (sndWord (fstWord pkt))).take (fstWord (sndWord pkt)).length)))
            (sndWord (sndWord pkt)))
          else true]) :=
      (core_iteBool hNegCond (core_notBool hROV) (core_const [true])).of_eq fun pkt => by
        split_ifs <;> rfl
    exact (core_andBool (core_andBool (core_andBool hEqB hDec) hAllPos) hNegChk).of_eq fun pkt => rfl
  refine ⟨Fin.cases degU (fun _ => degV), R, hR, fun x => ?_⟩
  show L x = true ↔
    ∃ u : Word, u.length ≤ (x.length + 2) ^ degU ∧
      ∀ v : Word, v.length ≤ ((pairWord x u).length + 2) ^ degV →
        R (pairWord (pairWord x u) v) = true
  constructor
  · intro hLx
    let t := (budget x).length
    have ht_le : t ≤ cQ * (x.length + 1) ^ kQ := hBlen x
    let hist := runAdaptiveOracle nextQuery O x t
    have hhist_len : hist.length = t := runAdaptiveOracle_length nextQuery O x t
    have hhist_spec := (eq_runAdaptiveOracle_iff nextQuery O x hist t).mp rfl
    -- Build the witness list `ws` of length `t` with `ws[j]` witnessing `O(z_j)` when `hist[j] = true`.
    have hexWit : ∀ j < t, ∃ w : Word,
        w.length ≤ cW * (x.length + 1) ^ kW ∧
        (hist.getD j false = true →
          w.length ≤ ((nextQuery (pairWord x (hist.take j))).length + 2) ^ dO ∧
          RO (pairWord (nextQuery (pairWord x (hist.take j))) w) = true) := by
      intro j hj
      cases hb : hist.getD j false with
      | false => exact ⟨[], Nat.zero_le _, fun h => by cases h⟩
      | true =>
          have hOz : O (nextQuery (pairWord x (hist.take j))) = true := by
            rw [← hhist_spec.2 j hj]; exact hb
          obtain ⟨w, hwlen, hROw⟩ := (hOspec (nextQuery (pairWord x (hist.take j)))).mp hOz
          have hpre_le : (hist.take j).length ≤ cQ * (x.length + 1) ^ kQ := by
            rw [List.length_take]; omega
          exact ⟨w, Nat.le_trans hwlen (hWlen x (hist.take j) hpre_le), fun _ => ⟨hwlen, hROw⟩⟩
    have hlist : ∃ ws : List Word, ws.length = t ∧
        (∀ w ∈ ws, w.length ≤ cW * (x.length + 1) ^ kW) ∧
        (∀ (j : Nat) (hj : j < ws.length), hist.getD j false = true →
          ws[j].length ≤ ((nextQuery (pairWord x (hist.take j))).length + 2) ^ dO ∧
          RO (pairWord (nextQuery (pairWord x (hist.take j))) ws[j]) = true) := by
      have hfin := ConstructiveKarpLipton.finite_choice_list t fun j hj => hexWit j hj
      rcases hfin with ⟨ws, hlen, hws⟩
      refine ⟨ws, hlen, fun w hw => ?_, fun j hj hb => (hws j hj).2 hb⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
      exact (hws j hj).1
    rcases hlist with ⟨ws, hws_len, hws_bd, hws_ok⟩
    let posWits := packWordList ws
    let u := pairWord hist posWits
    have hpos_len : posWits.length ≤ t * (2 * (cW * (x.length + 1) ^ kW) + 1) := by
      simpa only [hws_len] using packWordList_length_le (cW * (x.length + 1) ^ kW) ws hws_bd
    have hu_len : u.length ≤ (x.length + 2) ^ degU := by
      have h1 : 1 ≤ (x.length + 1) ^ kW := Nat.one_le_pow kW (x.length + 1) (Nat.succ_pos _)
      have h1Q : 1 ≤ (x.length + 1) ^ kQ := Nat.one_le_pow kQ (x.length + 1) (Nat.succ_pos _)
      have h1U : 1 ≤ (x.length + 1) ^ kU := Nat.one_le_pow kU (x.length + 1) (Nat.succ_pos _)
      have hQ_U : (x.length + 1) ^ kQ ≤ (x.length + 1) ^ kU :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right kQ kW)
      have hpow_mul : (x.length + 1) ^ kQ * (x.length + 1) ^ kW = (x.length + 1) ^ kU := by
        dsimp only [kU]; rw [Nat.pow_add]
      have htW : t * (2 * (cW * (x.length + 1) ^ kW) + 1) ≤
          cQ * (2 * cW + 1) * (x.length + 1) ^ kU := by
        have hstep1 : 2 * (cW * (x.length + 1) ^ kW) + 1 ≤ (2 * cW + 1) * (x.length + 1) ^ kW := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
        calc t * (2 * (cW * (x.length + 1) ^ kW) + 1)
            ≤ (cQ * (x.length + 1) ^ kQ) * ((2 * cW + 1) * (x.length + 1) ^ kW) :=
              Nat.mul_le_mul ht_le hstep1
          _ = cQ * (2 * cW + 1) * ((x.length + 1) ^ kQ * (x.length + 1) ^ kW) := by ring
          _ = cQ * (2 * cW + 1) * (x.length + 1) ^ kU := by rw [hpow_mul]
      have hu_poly : u.length ≤ cU * (x.length + 1) ^ kU := by
        simp only [u, pairWord_length, hhist_len]
        have h2t : 2 * t ≤ 2 * cQ * (x.length + 1) ^ kU := by
          calc 2 * t ≤ 2 * (cQ * (x.length + 1) ^ kQ) := Nat.mul_le_mul_left 2 ht_le
            _ = 2 * cQ * (x.length + 1) ^ kQ := by ring
            _ ≤ 2 * cQ * (x.length + 1) ^ kU := Nat.mul_le_mul_left (2 * cQ) hQ_U
        dsimp only [cU]
        calc 2 * t + posWits.length + 1
            ≤ 2 * cQ * (x.length + 1) ^ kU + cQ * (2 * cW + 1) * (x.length + 1) ^ kU +
                1 * (x.length + 1) ^ kU := by omega
          _ = (2 * cQ + cQ * (2 * cW + 1) + 1) * (x.length + 1) ^ kU := by ring
      exact Nat.le_trans hu_poly (coeff_poly_le_pow_plus_two cU kU x.length)
    refine ⟨u, hu_len, fun v _ => ?_⟩
    simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true]
    have hfstU : fstWord u = hist := fstWord_pairWord hist posWits
    have hsndU : sndWord u = posWits := sndWord_pairWord hist posWits
    rw [hfstU, hsndU]
    refine ⟨⟨⟨by rw [hhist_len]; exact decide_eq_true rfl, ?_⟩, ?_⟩, ?_⟩
    · simpa only [hist, t, ← hspec x] using hLx
    · rw [List.all_eq_true]
      intro j hj
      have hjlt : j < t := by rw [hhist_len] at hj; exact List.mem_range.mp hj
      dsimp only [checkPosAt]
      cases hb : hist.getD j false with
      | false => rfl
      | true =>
          simp only [hb, ↓reduceIte, posWits, getPackedSlot_packWordList ws j (by omega),
            Bool.and_eq_true, decide_eq_true_eq]
          exact hws_ok j (by omega) hb
    · split_ifs with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨hjlt, hbf⟩, hwlen⟩
        have hOf : O (nextQuery (pairWord x (hist.take (fstWord v).length))) = false := by
          rw [← hhist_spec.2 _ (by omega)]; exact hbf
        rw [Bool.not_eq_true']
        apply Bool.eq_false_iff.mpr
        intro hROt
        have hOt : O (nextQuery (pairWord x (hist.take (fstWord v).length))) = true :=
          (hOspec _).mpr ⟨sndWord v, hwlen, hROt⟩
        rw [hOf] at hOt; cases hOt
      · rfl
  · rintro ⟨u, _, hall⟩
    let hist := fstWord u
    let posWits := sndWord u
    let t := (budget x).length
    have h0 := hall [] (Nat.zero_le _)
    simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at h0
    have hhist_len : hist.length = t := h0.1.1.1
    have hdecT : decideOut (pairWord x hist) = true := h0.1.1.2
    have hposAll : (List.range hist.length).all (checkPosAt x hist posWits) = true := h0.1.2
    have hhist_eq : hist = runAdaptiveOracle nextQuery O x t := by
      refine (eq_runAdaptiveOracle_iff nextQuery O x hist t).mpr ⟨hhist_len, fun j hj => ?_⟩
      cases hb : hist.getD j false with
      | true =>
          rw [List.all_eq_true] at hposAll
          have hpj : checkPosAt x hist posWits j = true :=
            hposAll j (List.mem_range.mpr (by omega))
          simp only [checkPosAt, hb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpj
          exact ((hOspec _).mpr ⟨getPackedSlot j posWits, hpj.1, hpj.2⟩).symm
      | false =>
          apply Eq.symm
          apply Bool.eq_false_iff.mpr
          intro hOt
          obtain ⟨w, hwlen, hROw⟩ := (hOspec (nextQuery (pairWord x (hist.take j)))).mp hOt
          let v := pairWord (List.replicate j true) w
          have hbx : t ≤ cQ * (x.length + 1) ^ kQ := hBlen x
          have hpre_le : (hist.take j).length ≤ cQ * (x.length + 1) ^ kQ := by
            rw [List.length_take]; omega
          have hw_le : w.length ≤ cW * (x.length + 1) ^ kW :=
            Nat.le_trans hwlen (hWlen x (hist.take j) hpre_le)
          have hv_len : v.length ≤ ((pairWord x u).length + 2) ^ degV := by
            have h1V : 1 ≤ (x.length + 1) ^ kV := Nat.one_le_pow kV (x.length + 1) (Nat.succ_pos _)
            have hQ_V : (x.length + 1) ^ kQ ≤ (x.length + 1) ^ kV :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left kQ kW)
            have hW_V : (x.length + 1) ^ kW ≤ (x.length + 1) ^ kV :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right kQ kW)
            have hj_le : j ≤ cQ * (x.length + 1) ^ kV := by
              calc j ≤ cQ * (x.length + 1) ^ kQ := by omega
                _ ≤ cQ * (x.length + 1) ^ kV := Nat.mul_le_mul_left cQ hQ_V
            have hw_V : w.length ≤ cW * (x.length + 1) ^ kV :=
              Nat.le_trans hw_le (Nat.mul_le_mul_left cW hW_V)
            have hv_poly : v.length ≤ cV * (x.length + 1) ^ kV := by
              simp only [v, pairWord_length, List.length_replicate, cV]
              calc 2 * j + w.length + 1
                  ≤ 2 * (cQ * (x.length + 1) ^ kV) + cW * (x.length + 1) ^ kV +
                      1 * (x.length + 1) ^ kV := by omega
                _ = (2 * cQ + cW + 1) * (x.length + 1) ^ kV := by ring
            have hx_pair : x.length ≤ (pairWord x u).length := by
              simp only [pairWord_length]; omega
            calc v.length ≤ cV * (x.length + 1) ^ kV := hv_poly
              _ ≤ (x.length + 2) ^ degV := coeff_poly_le_pow_plus_two cV kV x.length
              _ ≤ ((pairWord x u).length + 2) ^ degV :=
                  Nat.pow_le_pow_left (by omega) degV
          have hv_ok := hall v hv_len
          simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at hv_ok
          have hneg := hv_ok.2
          have hj_hist : j < hist.length := by omega
          have hcond : (decide ((fstWord v).length < (fstWord u).length) = true ∧
              (!((fstWord u).getD (fstWord v).length false)) = true) ∧
              decide ((sndWord v).length ≤
                ((nextQuery (pairWord x ((fstWord u).take (fstWord v).length))).length + 2) ^ dO) =
                true := by
            simp only [v, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
              decide_eq_true_eq]
            exact ⟨⟨hj_hist, by rw [show (fstWord u).getD j false = false from hb]; rfl⟩, hwlen⟩
          split_ifs at hneg
          simp only [v, fstWord_pairWord, sndWord_pairWord,
            List.length_replicate, Bool.not_eq_true'] at hneg
          change RO (pairWord (nextQuery (pairWord x (hist.take j))) w) = true at hROw
          rw [hROw] at hneg; cases hneg
    rw [hspec x, ← hhist_eq]
    exact hdecT

/-- Inclusion `P^{NP} ⊆ Σ^p_2 ∩ Π^p_2` (`Δ^p_2 ⊆ Σ^p_2 ∩ Π^p_2`). -/
theorem inBM_PNP_subset_inBM_SigmaP2_and_PiP2 {L : Word → Bool} (h : InBM_PNP L) :
    InBM_SigmaP 2 L ∧ InBM_PiP 2 L :=
  ⟨inBM_PNP_subset_inBM_SigmaP2 h,
   (inBM_SigmaP_compl_iff_inBM_PiP 2 L).mp (inBM_PNP_subset_inBM_SigmaP2 (inBM_PNP_compl h))⟩

/-- **Complete Inclusion Chain:** `P ⊆ NP, coNP ⊆ BH ⊆ P^{NP[log n]} ⊆ P^{NP} ⊆ Σ^p_2 ∩ Π^p_2`. -/
theorem complexity_inclusion_chain {L : Word → Bool} :
    (InBM_P L → InBM_BH L) ∧
    (InBM_SigmaP 1 L → InBM_BH L) ∧
    (InBM_PiP 1 L → InBM_BH L) ∧
    (InBM_BH L → InBM_PNPLog L) ∧
    (InBM_PNPLog L → InBM_PNP L) ∧
    (InBM_PNP L → InBM_SigmaP 2 L ∧ InBM_PiP 2 L) :=
  ⟨inBM_P_subset_BH, inBM_SigmaP1_subset_BH, inBM_PiP1_subset_BH,
   inBM_BH_subset_inBM_PNPLog, inBM_PNPLog_subset_inBM_PNP,
   inBM_PNP_subset_inBM_SigmaP2_and_PiP2⟩

end PNP.ProofSystemsWithAdvice


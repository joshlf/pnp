/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lutz92AEHighCircuitMeasureCore

/-!
# Lutz (1992) Flagship Theorems: Measure-1 Almost-Everywhere Hardness, Explicit `ESPACE` Witness, and Critical Threshold

This module proves the three flagship theorems of Jack H. Lutz (1992),
*"Almost everywhere high nonuniform complexity"*, *Journal of Computer and System Sciences*
**44**(2):220–258 (`doi:10.1016/0022-0000(92)90020-j`; preliminary version in *4th IEEE SCT '89*,
pp. 37–53, `doi:10.1109/sct.1989.41813`):

## Contents

1. **Greedy Martingale-Avoidance Adversary and Measure Conservation (`Section 1`):**
   - Constructs the deterministic lexicographically-least martingale-avoidance language
     `greedyAvoidLang d` and its concrete `WordProg` realization `greedyAvoidProg p`.
   - Proves `greedyAvoidLang d ∈ InESPACE` for every `PSPACEMartingale d`,
     `greedyAvoidLang d ∈ InEXP` for every `p2Martingale d`, and `greedyAvoidLang d ∈ InE` for
     every `EMartingale d`, establishing the three Lutz measure-conservation laws:
     `¬ HasPSPACEMeasureZero InESPACE`, `¬ HasP2MeasureZero InEXP`, and `¬ HasEMeasureZero InE`.
2. **Flagship Theorem 1 (`lutz92_espace_ae_high_circuit_measure_one`, `Section 2`):**
   - Proves `HasPSPACEMeasureZero (IOSizeClass (fun n => (p * 2 ^ n) / (q * n)))` for all
     rational ratios `p / q ≤ 1 / 4` (`0 < q`), `HasPSPACEMeasureZero IOPPolyClass`,
     `HasP2MeasureZero (IOSizeClass (fun n => c * (n + 1) ^ k))` for all `c, k`,
     `HasPSPACEMeasureOneIn InESPACE (AEHardClass (fun n => (p * 2 ^ n) / (q * n)))`, and
     `HasP2MeasureOneIn InEXP (AEHardClass (fun n => c * (n + 1) ^ k))`.
3. **Flagship Theorem 2 (`lutz92_explicit_espace_ae_circuit_hard`, `Section 3`):**
   - Exhibits the explicit language `aeHardExpSpaceLang ∈ InESPACE` failing every circuit of size
     `≤ 2 ^ n / (4 * n)` at every input length `n ≥ 5` (and hence failing every polynomial-size
     circuit almost everywhere, `aeHardExpSpaceLang ∉ IOPPolyClass`).
4. **Flagship Theorem 3 (`lutz92_lupanov_critical_threshold`, `Section 4`):**
   - Constructs both the explicit universal Shannon multiplexer circuit `universalMuxCircuit`
     (size `≤ 2 * 2 ^ n ≤ 2 ^ (n + 2)` for every `n`, yielding `SizeClass (fun n => 2 ^ (n + 2)) = Set.univ`
     and `HasPSPACEMeasureOne (SizeClass (fun n => 2 ^ (n + 2)))`) and Lupanov's `(k, s)`
     block-decomposition universal circuit `lupanovCircuit` achieving
     `≤ ((m + 1) * 2 ^ n) / (m * n)` gates for every `m ≥ 1` and all sufficiently large `n`,
     proving the exact `Θ(2 ^ n / n)` measure `0 → 1` phase transition.
-/

set_option autoImplicit false

namespace PNP.Lutz92ExplicitAEWitnessCore

open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff)
open PNP.Lutz92SpaceBoundedMeasureAndCircuitCore
open PNP.Lutz92AEHighCircuitMeasureCore

/-! ## Section 1: Greedy Martingale-Avoidance Adversary and Measure Conservation -/

private theorem nat_size_le_self (n : Nat) : Nat.size n ≤ n :=
  nat_size_le_of_lt_two_pow Nat.lt_two_pow_self

private theorem ebVar (i : Nat) (env : List Val) (v : Val) (h : env.getD i (.nat 0) = v := by rfl) :
    EvalBound (.var i) env v (valSize v + 1) (envSize env + valSize v) := by
  rw [← h]; exact evalBound_var i env

private theorem ebFst {a : WordProg} {env : List Val} {v₁ v₂ : Val} {ta sa S : Nat}
    (ha : EvalBound a env (.pair v₁ v₂) ta sa)
    (h1 : sa ≤ S) (h2 : envSize env + valSize v₁ ≤ S) :
    EvalBound (.unOp .fstOp a) env v₁ (ta + valSize v₁ + 1) S :=
  evalBound_weaken (evalBound_unOp .fstOp ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebSnd {a : WordProg} {env : List Val} {v₁ v₂ : Val} {ta sa S : Nat}
    (ha : EvalBound a env (.pair v₁ v₂) ta sa)
    (h1 : sa ≤ S) (h2 : envSize env + valSize v₂ ≤ S) :
    EvalBound (.unOp .sndOp a) env v₂ (ta + valSize v₂ + 1) S :=
  evalBound_weaken (evalBound_unOp .sndOp ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebWordToNat {a : WordProg} {env : List Val} {w : Word} {ta sa S : Nat}
    (ha : EvalBound a env (.word w) ta sa)
    (h1 : sa ≤ S) (h2 : envSize env + valSize (.nat (wordToNat w)) ≤ S) :
    EvalBound (.unOp .wordToNatOp a) env (.nat (wordToNat w))
      (ta + valSize (.nat (wordToNat w)) + 1) S :=
  evalBound_weaken (evalBound_unOp .wordToNatOp ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebLastBit {a : WordProg} {env : List Val} {w : Word} {ta sa S : Nat}
    (ha : EvalBound a env (.word w) ta sa)
    (h1 : sa ≤ S) (h2 : envSize env + 1 ≤ S) :
    EvalBound (.unOp .lastBit a) env (.bool (w.getLastD false)) (ta + 2) S :=
  evalBound_weaken (evalBound_unOp .lastBit ha) (Nat.le_refl _) (max_le h1 h2)

private theorem ebAdd {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.nat x) + sb ≤ S)
    (h3 : envSize env + valSize (.nat (x + y)) ≤ S) :
    EvalBound (.binOp .addN a b) env (.nat (x + y)) (ta + tb + valSize (.nat (x + y)) + 1) S :=
  evalBound_weaken (evalBound_binOp .addN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebMul {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.nat x) + sb ≤ S)
    (h3 : envSize env + valSize (.nat (x * y)) ≤ S) :
    EvalBound (.binOp .mulN a b) env (.nat (x * y)) (ta + tb + valSize (.nat (x * y)) + 1) S :=
  evalBound_weaken (evalBound_binOp .mulN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebLtN {a b : WordProg} {env : List Val} {x y ta sa tb sb S : Nat}
    (ha : EvalBound a env (.nat x) ta sa) (hb : EvalBound b env (.nat y) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.nat x) + sb ≤ S) (h3 : envSize env + 1 ≤ S) :
    EvalBound (.binOp .ltN a b) env (.bool (decide (x < y))) (ta + tb + 2) S :=
  evalBound_weaken (evalBound_binOp .ltN ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebSnoc {a b : WordProg} {env : List Val} {w : Word} {bit : Bool}
    {ta sa tb sb S : Nat}
    (ha : EvalBound a env (.word w) ta sa) (hb : EvalBound b env (.bool bit) tb sb)
    (h1 : sa ≤ S) (h2 : valSize (.word w) + sb ≤ S)
    (h3 : envSize env + valSize (.word (w ++ [bit])) ≤ S) :
    EvalBound (.binOp .snocBit a b) env (.word (w ++ [bit]))
      (ta + tb + valSize (.word (w ++ [bit])) + 1) S :=
  evalBound_weaken (evalBound_binOp .snocBit ha hb) (Nat.le_refl _) (max_le h1 (max_le h2 h3))

private theorem ebLetS {rhs body : WordProg} {env : List Val} {vr vb : Val} {tr tb S : Nat}
    (hr : EvalBound rhs env vr tr S) (hb : EvalBound body (vr :: env) vb tb S) :
    EvalBound (.letIn rhs body) env vb (tr + tb + 1) S :=
  evalBound_weaken (evalBound_letIn hr hb) (Nat.le_refl _) (max_le (Nat.le_refl S) (Nat.le_refl S))

private theorem ebCallS {sub arg : WordProg} {env : List Val} {va vr : Val}
    {ta sa tr sr S : Nat}
    (ha : EvalBound arg env va ta sa) (hr : EvalBound sub [va] vr tr sr)
    (h1 : sa ≤ S) (h2 : envSize env + sr ≤ S) :
    EvalBound (.call1 sub arg) env vr (ta + tr + 1) S :=
  evalBound_weaken (evalBound_call1 ha hr) (Nat.le_refl _) (max_le h1 h2)

private theorem ebForLoopS {bound init body : WordProg} {env : List Val} {N : Nat} {v0 : Val}
    {tb sb ti si T_step S_step : Nat} (Inv : Nat → Val → Prop)
    (hb : EvalBound bound env (.nat N) tb sb) (hi : EvalBound init env v0 ti si)
    (hInv0 : Inv 0 v0) (hsb : sb ≤ S_step) (hsi : si ≤ S_step)
    (hstep : ∀ k acc, k < N → Inv k acc →
      ∃ v' t', EvalBound body (acc :: .nat k :: env) v' t' S_step ∧
        Inv (k + 1) v' ∧ t' + valSize (.nat k) + 1 ≤ T_step) :
    ∃ vf, Inv N vf ∧
      EvalBound (.forLoop bound init body) env vf (tb + ti + 1 + N * T_step) S_step :=
  evalBound_forLoop Inv hb hi hInv0 (max_le hsb hsi) hstep

/-- Lexicographically-first greedy bit avoiding a martingale `d`: chooses `false` whenever
`d (w ++ [false]) ≤ d (w ++ [true])`, and `true` strictly when `d (w ++ [true]) < d (w ++ [false])`. -/
def greedyAvoidBit (d : Prefix → ℚ) (w : Prefix) : Bool :=
  decide (d (w ++ [true]) < d (w ++ [false]))

/-- Length-`m` prefix generated by iterating `greedyAvoidBit d` from `[]`. -/
def greedyAvoidPrefix (d : Prefix → ℚ) : Nat → Prefix
  | 0 => []
  | m + 1 => greedyAvoidPrefix d m ++ [greedyAvoidBit d (greedyAvoidPrefix d m)]

/-- `greedyAvoidPrefix d m` has exact length `m`. -/
@[simp] theorem greedyAvoidPrefix_length (d : Prefix → ℚ) :
    ∀ m : Nat, (greedyAvoidPrefix d m).length = m
  | 0 => rfl
  | m + 1 => by simp [greedyAvoidPrefix, greedyAvoidPrefix_length d m]

/-- Every greedy bit-extension of a martingale never increases capital. -/
theorem greedyAvoidStep_le {d : Prefix → ℚ} (hd : IsMartingale d) (w : Prefix) :
    d (w ++ [greedyAvoidBit d w]) ≤ d w := by
  have hcons := hd.2 w
  unfold greedyAvoidBit
  by_cases h : d (w ++ [true]) < d (w ++ [false])
  · simp only [h, decide_true]; linarith
  · simp only [h, decide_false]; linarith

/-- Along `greedyAvoidPrefix d m`, martingale capital never exceeds the initial stake `d []`. -/
theorem greedyAvoidPrefix_le_nil {d : Prefix → ℚ} (hd : IsMartingale d) :
    ∀ m : Nat, d (greedyAvoidPrefix d m) ≤ d []
  | 0 => le_refl _
  | m + 1 => le_trans (greedyAvoidStep_le hd (greedyAvoidPrefix d m)) (greedyAvoidPrefix_le_nil hd m)

/-- Deterministic language avoiding a martingale `d`: on word `x`, outputs the greedy bit at
length-lexicographic index `wordToNat x`. -/
def greedyAvoidLang (d : Prefix → ℚ) : Lang :=
  fun x => greedyAvoidBit d (greedyAvoidPrefix d (wordToNat x))

/-- Exact alignment between `charPrefix (greedyAvoidLang d) m` and `greedyAvoidPrefix d m`. -/
theorem charPrefix_greedyAvoidLang (d : Prefix → ℚ) :
    ∀ m : Nat, charPrefix (greedyAvoidLang d) m = greedyAvoidPrefix d m
  | 0 => rfl
  | m + 1 => by
      rw [charPrefix_succ, charPrefix_greedyAvoidLang d m]
      simp [greedyAvoidPrefix, greedyAvoidLang, wordToNat_natToWord]

/-- On every characteristic prefix of `greedyAvoidLang d`, martingale capital stays `≤ d []`. -/
theorem greedyAvoidLang_capital_le {d : Prefix → ℚ} (hd : IsMartingale d) (m : Nat) :
    d (charPrefix (greedyAvoidLang d) m) ≤ d [] := by
  rw [charPrefix_greedyAvoidLang]
  exact greedyAvoidPrefix_le_nil hd m

/-- No martingale `d` can succeed on its own greedy-avoidance language `greedyAvoidLang d`. -/
theorem greedyAvoidLang_not_succeeds {d : Prefix → ℚ} (hd : IsMartingale d) :
    ¬ Succeeds d (greedyAvoidLang d) := by
  intro hsucc
  let B : Nat := (d []).num.toNat + 1
  have hB : d [] < (B : ℚ) := by
    have hdiv : d [] = ((d []).num : ℚ) / ((d []).den : ℚ) := (Rat.num_div_den (d [])).symm
    have hdn : (1 : ℚ) ≤ ((d []).den : ℚ) := by exact_mod_cast (d []).den_pos
    have hdpos : (0 : ℚ) < ((d []).den : ℚ) := by linarith
    have hnonneg : (0 : ℚ) ≤ d [] := hd.1 []
    have hnum_nn : (0 : ℚ) ≤ ((d []).num : ℚ) := by
      rw [hdiv] at hnonneg
      exact (div_nonneg_iff.mp hnonneg).elim (fun h => h.1) (fun h => by linarith)
    have hle : d [] ≤ ((d []).num : ℚ) := by
      conv_lhs => rw [hdiv]
      exact div_le_self hnum_nn hdn
    have hnumZ : (d []).num ≤ ((d []).num.toNat : Int) := by omega
    have hnum : ((d []).num : ℚ) ≤ ((d []).num.toNat : ℚ) := by exact_mod_cast hnumZ
    have hBcast : (B : ℚ) = ((d []).num.toNat : ℚ) + 1 := by simp [B]
    linarith
  obtain ⟨m, hm⟩ := hsucc B
  have hle := greedyAvoidLang_capital_le hd m
  linarith

/-- Closed 1-arg `WordProg` executing one greedy martingale-avoidance extension step on `[.word w]`
using a rational martingale evaluator `p` via integer cross-multiplication `n₁ * d₀ < n₀ * d₁`. -/
def greedyAvoidStepProg (p : WordProg) : WordProg :=
  .letIn (.call1 p (.binOp .snocBit (.var 0) (.cBool false)))
    (.letIn (.call1 p (.binOp .snocBit (.var 1) (.cBool true)))
      (.binOp .snocBit (.var 2)
        (.binOp .ltN
          (.binOp .mulN (.unOp .fstOp (.var 0)) (.unOp .sndOp (.var 1)))
          (.binOp .mulN (.unOp .fstOp (.var 1)) (.unOp .sndOp (.var 0))))))

/-- Closed 1-arg `WordProg` deciding `greedyAvoidLang d` on `[.word x]` from a rational martingale
evaluator `p` computing `d`. -/
def greedyAvoidProg (p : WordProg) : WordProg :=
  .unOp .lastBit
    (.forLoop (.binOp .addN (.unOp .wordToNatOp (.var 0)) (.cNat 1))
      (.cWord [])
      (.call1 (greedyAvoidStepProg p) (.var 0)))

private theorem greedyAvoidBit_eq_crossMul {d : Prefix → ℚ} {w : Prefix}
    {n0 d0 n1 d1 : Nat} (hd0 : 0 < d0) (hd1 : 0 < d1)
    (h0 : d (w ++ [false]) = (n0 : ℚ) / (d0 : ℚ))
    (h1 : d (w ++ [true]) = (n1 : ℚ) / (d1 : ℚ)) :
    greedyAvoidBit d w = decide (n1 * d0 < n0 * d1) := by
  unfold greedyAvoidBit
  rw [h0, h1]
  have hd0q : (0 : ℚ) < (d0 : ℚ) := Nat.cast_pos.mpr hd0
  have hd1q : (0 : ℚ) < (d1 : ℚ) := Nat.cast_pos.mpr hd1
  apply decide_eq_decide.mpr
  rw [div_lt_div_iff₀ hd1q hd0q]
  exact_mod_cast Iff.rfl

private theorem greedyAvoidStepProg_evalBound (p : WordProg) (d : Prefix → ℚ)
    (hcomp : ComputesRat p d) (w : Prefix) (T S : Nat)
    (hT0 : progTime p [.word (w ++ [false])] ≤ T)
    (hT1 : progTime p [.word (w ++ [true])] ≤ T)
    (hS0 : progSpace p [.word (w ++ [false])] ≤ S)
    (hS1 : progSpace p [.word (w ++ [true])] ≤ S)
    (hwT : w.length + 20 ≤ T) (hwS : w.length + 20 ≤ S) :
    EvalBound (greedyAvoidStepProg p) [.word w] (.word (w ++ [greedyAvoidBit d w]))
      (40 * T) (12 * S) := by
  obtain ⟨n0, d0, hd0, hv0, hq0⟩ := hcomp (w ++ [false])
  obtain ⟨n1, d1, hd1, hv1, hq1⟩ := hcomp (w ++ [true])
  have hp0 : EvalBound p [.word (w ++ [false])] (.pair (.nat n0) (.nat d0)) T S :=
    ⟨hv0, hT0, hS0⟩
  have hp1 : EvalBound p [.word (w ++ [true])] (.pair (.nat n1) (.nat d1)) T S :=
    ⟨hv1, hT1, hS1⟩
  have hv0_szS : valSize (.pair (.nat n0) (.nat d0)) ≤ S := by
    have := valSize_le_progSpace p [.word (w ++ [false])]; rw [hv0] at this; exact le_trans this hS0
  have hv1_szS : valSize (.pair (.nat n1) (.nat d1)) ≤ S := by
    have := valSize_le_progSpace p [.word (w ++ [true])]; rw [hv1] at this; exact le_trans this hS1
  have hv0_szT : valSize (.pair (.nat n0) (.nat d0)) ≤ T := by
    have := valSize_le_progTime p [.word (w ++ [false])]; rw [hv0] at this; exact le_trans this hT0
  have hv1_szT : valSize (.pair (.nat n1) (.nat d1)) ≤ T := by
    have := valSize_le_progTime p [.word (w ++ [true])]; rw [hv1] at this; exact le_trans this hT1
  have hn0S : Nat.size n0 ≤ S := by simp only [valSize] at hv0_szS; omega
  have hd0S : Nat.size d0 ≤ S := by simp only [valSize] at hv0_szS; omega
  have hn1S : Nat.size n1 ≤ S := by simp only [valSize] at hv1_szS; omega
  have hd1S : Nat.size d1 ≤ S := by simp only [valSize] at hv1_szS; omega
  have hn0T : Nat.size n0 ≤ T := by simp only [valSize] at hv0_szT; omega
  have hd0T : Nat.size d0 ≤ T := by simp only [valSize] at hv0_szT; omega
  have hn1T : Nat.size n1 ≤ T := by simp only [valSize] at hv1_szT; omega
  have hd1T : Nat.size d1 ≤ T := by simp only [valSize] at hv1_szT; omega
  have hmul1S : Nat.size (n1 * d0) ≤ 2 * S := le_trans (nat_size_mul_le n1 d0) (by omega)
  have hmul2S : Nat.size (n0 * d1) ≤ 2 * S := le_trans (nat_size_mul_le n0 d1) (by omega)
  have hmul1T : Nat.size (n1 * d0) ≤ 2 * T := le_trans (nat_size_mul_le n1 d0) (by omega)
  have hmul2T : Nat.size (n0 * d1) ≤ 2 * T := le_trans (nat_size_mul_le n0 d1) (by omega)
  let e0 : List Val := [.word w]
  have he0S : envSize e0 ≤ S := by simp [e0, envSize, valSize]; omega
  have hsn0 := ebSnoc (ebVar 0 e0 (.word w)) (evalBound_cBool false e0) (S := 4 * S)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
    (by simp only [valSize, List.length_append, List.length_singleton]; linarith)
  have hc0 : EvalBound (.call1 p (.binOp .snocBit (.var 0) (.cBool false))) e0
      (.pair (.nat n0) (.nat d0)) (4 * T) (12 * S) :=
    evalBound_weaken (ebCallS hsn0 hp0 (S := 12 * S) (by linarith) (by linarith))
      (by simp only [valSize, List.length_append, List.length_singleton]; linarith) (Nat.le_refl _)
  let e1 : List Val := .pair (.nat n0) (.nat d0) :: e0
  have he1S : envSize e1 ≤ 2 * S := by simp only [e1, envSize]; linarith
  have hsn1 := ebSnoc (ebVar 1 e1 (.word w)) (evalBound_cBool true e1) (S := 5 * S)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
    (by simp only [valSize, List.length_append, List.length_singleton]; linarith)
  have hc1 : EvalBound (.call1 p (.binOp .snocBit (.var 1) (.cBool true))) e1
      (.pair (.nat n1) (.nat d1)) (4 * T) (12 * S) :=
    evalBound_weaken (ebCallS hsn1 hp1 (S := 12 * S) (by linarith) (by linarith))
      (by simp only [valSize, List.length_append, List.length_singleton]; linarith) (Nat.le_refl _)
  let e2 : List Val := .pair (.nat n1) (.nat d1) :: e1
  have he2S : envSize e2 ≤ 3 * S := by simp only [e2, envSize]; linarith
  have hfn1 := ebFst (ebVar 0 e2 (.pair (.nat n1) (.nat d1))) (S := 5 * S)
    (by linarith) (by dsimp only [valSize]; linarith)
  have hsd0 := ebSnd (ebVar 1 e2 (.pair (.nat n0) (.nat d0))) (S := 5 * S)
    (by linarith) (by dsimp only [valSize]; linarith)
  have hfn0 := ebFst (ebVar 1 e2 (.pair (.nat n0) (.nat d0))) (S := 5 * S)
    (by linarith) (by dsimp only [valSize]; linarith)
  have hsd1 := ebSnd (ebVar 0 e2 (.pair (.nat n1) (.nat d1))) (S := 5 * S)
    (by linarith) (by dsimp only [valSize]; linarith)
  have hlhs := evalBound_weaken
    (ebMul hfn1 hsd0 (S := 7 * S) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 10 * T) (S' := 7 * S) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hrhs := evalBound_weaken
    (ebMul hfn0 hsd1 (S := 7 * S) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 10 * T) (S' := 7 * S) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hlt := evalBound_weaken
    (ebLtN hlhs hrhs (S := 10 * S) (by linarith)
      (by dsimp only [valSize]; linarith) (by linarith))
    (T' := 22 * T) (S' := 10 * S) (by linarith) (Nat.le_refl _)
  have hres := evalBound_weaken
    (ebSnoc (ebVar 2 e2 (.word w)) hlt (S := 12 * S)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
      (by simp only [valSize, List.length_append, List.length_singleton]; linarith))
    (T' := 26 * T) (S' := 12 * S)
    (by simp only [valSize, List.length_append, List.length_singleton]; linarith) (Nat.le_refl _)
  rw [← greedyAvoidBit_eq_crossMul hd0 hd1 hq0 hq1] at hres
  exact evalBound_weaken (ebLetS hc0 (ebLetS hc1 hres)) (by linarith) (Nat.le_refl _)

/-- Master `EvalBound` specification for `greedyAvoidProg p` on any input word `x`. -/
theorem greedyAvoidProg_evalBound (p : WordProg) (d : Prefix → ℚ)
    (hcomp : ComputesRat p d) (x : Word) (T S : Nat)
    (hT : ∀ j ≤ wordToNat x, ∀ b : Bool, progTime p [.word (greedyAvoidPrefix d j ++ [b])] ≤ T)
    (hS : ∀ j ≤ wordToNat x, ∀ b : Bool, progSpace p [.word (greedyAvoidPrefix d j ++ [b])] ≤ S)
    (hmT : wordToNat x + 20 ≤ T) (hmS : wordToNat x + 20 ≤ S) :
    EvalBound (greedyAvoidProg p) [.word x] (.bool (greedyAvoidLang d x))
      ((wordToNat x + 2) * (50 * T)) (20 * S) := by
  set m := wordToNat x
  have h1 : Nat.size 1 = 1 := by decide
  have hm_sz : Nat.size m ≤ m := nat_size_le_self m
  have hm1_sz : Nat.size (m + 1) ≤ m + 1 := nat_size_le_self (m + 1)
  have hx_le_m : x.length ≤ m := by
    have hbd := (wordToNat_bounds x).1
    have hpow : x.length + 1 ≤ 2 ^ x.length := by
      induction x.length with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ, Nat.mul_two]; omega
    unfold sliceStart at hbd
    dsimp only [m]
    omega
  let e0 : List Val := [.word x]
  have he0S : envSize e0 ≤ S := by simp [e0, envSize, valSize]; omega
  have hw2n := ebWordToNat (ebVar 0 e0 (.word x)) (S := 4 * S)
    (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith)
  have hbound := evalBound_weaken
    (ebAdd hw2n (evalBound_cNat 1 e0) (S := 8 * S) (by linarith)
      (by dsimp only [valSize]; linarith) (by dsimp only [valSize]; linarith))
    (T' := 6 * T) (S' := 8 * S) (by dsimp only [valSize]; linarith) (Nat.le_refl _)
  have hinit := evalBound_weaken (evalBound_cWord [] e0) (T' := 2 * T) (S' := 8 * S)
    (by simp only [List.length_nil]; linarith) (by simp only [List.length_nil]; linarith)
  let Inv : Nat → Val → Prop := fun j acc => acc = .word (greedyAvoidPrefix d j)
  have hloop := ebForLoopS (T_step := 45 * T) (S_step := 20 * S) Inv hbound hinit rfl
    (by linarith) (by linarith)
    (fun j acc hlt hacc => by
      dsimp only [Inv] at hacc
      subst hacc
      have hj_le : j ≤ m := by omega
      have hlen : (greedyAvoidPrefix d j).length = j := greedyAvoidPrefix_length d j
      have hj_sz : Nat.size j ≤ j := nat_size_le_self j
      let f0 : List Val := .word (greedyAvoidPrefix d j) :: .nat j :: e0
      have hf0S : envSize f0 ≤ 4 * S := by
        simp only [f0, envSize, valSize, hlen]; linarith
      have hstep := greedyAvoidStepProg_evalBound p d hcomp (greedyAvoidPrefix d j) T S
        (hT j hj_le false) (hT j hj_le true) (hS j hj_le false) (hS j hj_le true)
        (by omega) (by omega)
      have hcall := ebCallS (ebVar 0 f0 (.word (greedyAvoidPrefix d j))) hstep (S := 20 * S)
        (by simp only [valSize, hlen]; linarith) (by linarith)
      refine ⟨_, _, hcall, rfl, ?_⟩
      simp only [valSize, hlen]
      linarith)
  obtain ⟨vf, hvf, hloop_eb⟩ := hloop
  dsimp only [Inv] at hvf
  subst hvf
  have hlast_eq : (greedyAvoidPrefix d (m + 1)).getLastD false = greedyAvoidLang d x := by
    simp [greedyAvoidPrefix, greedyAvoidLang, m]
  have hfin := ebLastBit hloop_eb (S := 20 * S) (Nat.le_refl _) (by linarith)
  rw [hlast_eq] at hfin
  refine evalBound_weaken hfin ?_ (Nat.le_refl _)
  have hmul : (m + 2) * (50 * T) = 50 * T + (m + 1) * (50 * T) := by ring
  have hstep_le : (m + 1) * (45 * T) ≤ (m + 1) * (50 * T) :=
    Nat.mul_le_mul_left _ (by linarith)
  have hT20 : 20 ≤ T := by omega
  linarith

private theorem list_max_spec (f : Nat → Nat) :
    ∀ n : Nat, ∃ M : Nat, ∀ j ≤ n, f j ≤ M
  | 0 => ⟨f 0, fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; exact le_refl _⟩
  | n + 1 => by
      obtain ⟨M, hM⟩ := list_max_spec f n
      refine ⟨max M (f (n + 1)), fun j hj => ?_⟩
      by_cases h : j ≤ n
      · exact le_trans (hM j h) (le_max_left _ _)
      · have hjeq : j = n + 1 := by omega
        subst hjeq; exact le_max_right _ _

/-- Every `PSPACEMartingale` is avoided by its greedy-avoidance language inside `InESPACE`. -/
theorem greedyAvoidLang_inESPACE {d : Prefix → ℚ} (hd : PSPACEMartingale d) :
    greedyAvoidLang d ∈ InESPACE := by
  rcases hd with ⟨_, p, c, k, hcomp, hsp⟩
  let C : Nat := Nat.size (20 * (c + 2)) + 2 * k + 6
  refine ⟨greedyAvoidProg p, C, fun x => ?_⟩
  set m := wordToNat x
  have hm_lt : m < 2 ^ (x.length + 1) := by
    have := (wordToNat_bounds x).2
    unfold sliceEnd at this
    have h1 : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_two_pow
    omega
  obtain ⟨T0, hT0⟩ := list_max_spec
    (fun j => max (progTime p [.word (greedyAvoidPrefix d j ++ [false])])
                  (progTime p [.word (greedyAvoidPrefix d j ++ [true])])) m
  let T : Nat := max T0 (m + 20)
  let S : Nat := c * (2 ^ (x.length + 1) + 1) ^ k + 2 ^ (x.length + 1) + 20
  have hT_all : ∀ j ≤ m, ∀ b : Bool, progTime p [.word (greedyAvoidPrefix d j ++ [b])] ≤ T := by
    intro j hj b
    have h1 := hT0 j hj
    cases b
    · exact le_trans (le_trans (le_max_left _ _) h1) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_right _ _) h1) (le_max_left _ _)
  have hS_all : ∀ j ≤ m, ∀ b : Bool, progSpace p [.word (greedyAvoidPrefix d j ++ [b])] ≤ S := by
    intro j hj b
    have hlen : (greedyAvoidPrefix d j ++ [b]).length + 1 ≤ 2 ^ (x.length + 1) + 1 := by
      simp [greedyAvoidPrefix_length]; omega
    have h1 := hsp (greedyAvoidPrefix d j ++ [b])
    have h2 : c * ((greedyAvoidPrefix d j ++ [b]).length + 1) ^ k ≤
        c * (2 ^ (x.length + 1) + 1) ^ k :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen k)
    dsimp only [S]; omega
  have heb := greedyAvoidProg_evalBound p d hcomp x T S hT_all hS_all (le_max_right _ _)
    (by dsimp only [S]; omega)
  refine ⟨heb.1, le_trans heb.2.2 ?_⟩
  have hpow1 : 2 ^ (x.length + 1) + 1 ≤ 2 ^ (2 * (x.length + 1)) := by
    have h1 : 2 ^ (x.length + 1) + 1 ≤ 2 * 2 ^ (x.length + 1) := by
      have : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_two_pow; omega
    have h2 : 2 * 2 ^ (x.length + 1) = 2 ^ (x.length + 2) := by
      calc 2 * 2 ^ (x.length + 1) = 2 ^ (x.length + 1) * 2 := Nat.mul_comm _ _
        _ = 2 ^ (x.length + 2) := (Nat.pow_succ 2 (x.length + 1)).symm
    rw [h2] at h1
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hpowk : (2 ^ (x.length + 1) + 1) ^ k ≤ 2 ^ (2 * k * (x.length + 1)) := by
    calc (2 ^ (x.length + 1) + 1) ^ k
        ≤ (2 ^ (2 * (x.length + 1))) ^ k := Nat.pow_le_pow_left hpow1 k
      _ = 2 ^ (2 * (x.length + 1) * k) := by rw [← Nat.pow_mul]
      _ = 2 ^ (2 * k * (x.length + 1)) := by congr 1; ring
  have hS_le : 20 * S ≤ 20 * (c + 2) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 20 := by
    have h2k_pos : 1 ≤ 2 ^ (2 * k * (x.length + 1)) := Nat.one_le_two_pow
    have h2n_pos : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_two_pow
    have h1 : c * (2 ^ (x.length + 1) + 1) ^ k ≤
        c * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) := by
      have hc := Nat.mul_le_mul_left c hpowk
      exact le_trans hc (Nat.le_mul_of_pos_right _ h2n_pos)
    have h2 : 2 ^ (x.length + 1) ≤ 1 * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) := by
      rw [Nat.one_mul]; exact Nat.le_mul_of_pos_left _ h2k_pos
    have h3 : 20 ≤ 20 * (1 * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1)) := by
      have : 1 ≤ 1 * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) := by
        rw [Nat.one_mul]; exact Nat.mul_pos h2k_pos h2n_pos
      omega
    have hsum : S ≤ (c + 2) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 20 := by
      have hmid : (c + 2) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 20 =
          20 * (c * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1)) +
          20 * (1 * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1)) +
          20 * (1 * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1)) := by ring
      dsimp only [S]
      omega
    have hm := Nat.mul_le_mul_left 20 hsum
    have hr : 20 * ((c + 2) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 20) =
        20 * (c + 2) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 20 := by ring
    rw [← hr]; exact hm
  have hc_lt : 20 * (c + 2) ≤ 2 ^ Nat.size (20 * (c + 2)) := Nat.le_of_lt (Nat.lt_size_self _)
  have h20_lt : 20 ≤ 2 ^ 5 := by decide
  calc 20 * S
      ≤ 20 * (c + 2) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 20 := hS_le
    _ ≤ 2 ^ Nat.size (20 * (c + 2)) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 2 ^ 5 := by
        have h1 := Nat.mul_le_mul_right (2 ^ (2 * k * (x.length + 1))) hc_lt
        have h2 := Nat.mul_le_mul_right (2 ^ (x.length + 1)) h1
        exact Nat.mul_le_mul h2 h20_lt
    _ = 2 ^ (Nat.size (20 * (c + 2)) + 2 * k * (x.length + 1) + (x.length + 1) + 5) := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    _ ≤ 2 ^ (C * (x.length + 1)) := by
        apply Nat.pow_le_pow_right (by omega)
        have hCdef : C * (x.length + 1) =
            Nat.size (20 * (c + 2)) * (x.length + 1) + 2 * k * (x.length + 1) +
              6 * (x.length + 1) := by dsimp only [C]; ring
        have hs1 : Nat.size (20 * (c + 2)) ≤ Nat.size (20 * (c + 2)) * (x.length + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega

/-- Every `p2Martingale` is avoided by its greedy-avoidance language inside `InEXP`. -/
theorem greedyAvoidLang_inEXP {d : Prefix → ℚ} (hd : p2Martingale d) :
    greedyAvoidLang d ∈ InEXP := by
  rcases hd with ⟨_, p, c, k, hcomp, htime⟩
  let C : Nat := c * 3 ^ k + 20
  refine ⟨greedyAvoidProg p, C, k + 1, fun x => ?_⟩
  set m := wordToNat x
  have hm_lt : m + 1 < 2 ^ (x.length + 1) := by
    have := (wordToNat_bounds x).2
    unfold sliceEnd at this
    have h1 : 2 ≤ 2 ^ (x.length + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (x.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let T : Nat := 2 ^ (c * (3 * (x.length + 1)) ^ k) + 2 ^ (x.length + 1) + 20
  let S : Nat := 2 ^ (x.length + 1) + 1 + T
  have hT_all : ∀ j ≤ m, ∀ b : Bool, progTime p [.word (greedyAvoidPrefix d j ++ [b])] ≤ T := by
    intro j hj b
    have hlen : (greedyAvoidPrefix d j ++ [b]).length + 2 < 2 ^ (x.length + 2) := by
      simp only [List.length_append, List.length_singleton, greedyAvoidPrefix_length]
      have hpow : 2 ^ (x.length + 2) = 2 ^ (x.length + 1) + 2 ^ (x.length + 1) := by
        rw [show x.length + 2 = (x.length + 1) + 1 from rfl, Nat.pow_succ, Nat.mul_two]
      have h2 : 2 ≤ 2 ^ (x.length + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (x.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlog_le : Nat.log 2 ((greedyAvoidPrefix d j ++ [b]).length + 2) + 1 ≤
        3 * (x.length + 1) := by
      have hlt : Nat.log 2 ((greedyAvoidPrefix d j ++ [b]).length + 2) < x.length + 2 :=
        Nat.log_lt_of_lt_pow (by omega) hlen
      omega
    have h1 := htime (greedyAvoidPrefix d j ++ [b])
    have h2 : 2 ^ (c * (Nat.log 2 ((greedyAvoidPrefix d j ++ [b]).length + 2) + 1) ^ k) ≤
        2 ^ (c * (3 * (x.length + 1)) ^ k) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlog_le k))
    dsimp only [T]; omega
  have hS_all : ∀ j ≤ m, ∀ b : Bool, progSpace p [.word (greedyAvoidPrefix d j ++ [b])] ≤ S := by
    intro j hj b
    have hsp := progSpace_le_envSize_add_progTime p [.word (greedyAvoidPrefix d j ++ [b])]
    have henv : envSize [.word (greedyAvoidPrefix d j ++ [b])] ≤ 2 ^ (x.length + 1) + 1 := by
      simp [envSize, valSize, greedyAvoidPrefix_length]; omega
    have ht := hT_all j hj b
    dsimp only [S]; omega
  have hm_le2 : wordToNat x + 20 ≤ 2 ^ (x.length + 1) + 20 := by
    have : wordToNat x = m := rfl
    omega
  have heb := greedyAvoidProg_evalBound p d hcomp x T S hT_all hS_all
    (by
      have h0 : 0 ≤ 2 ^ (c * (3 * (x.length + 1)) ^ k) := Nat.zero_le _
      dsimp only [T]; linarith)
    (by
      have h0 : 0 ≤ 2 ^ (c * (3 * (x.length + 1)) ^ k) := Nat.zero_le _
      dsimp only [S, T]; linarith)
  refine ⟨heb.1, le_trans heb.2.1 ?_⟩
  have hm2 : m + 2 ≤ 2 ^ (x.length + 2) := by
    have hpow : 2 ^ (x.length + 2) = 2 ^ (x.length + 1) + 2 ^ (x.length + 1) := by
      rw [show x.length + 2 = (x.length + 1) + 1 from rfl, Nat.pow_succ, Nat.mul_two]
    have h2 : 2 ≤ 2 ^ (x.length + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (x.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hE1 : c * (3 * (x.length + 1)) ^ k = c * 3 ^ k * (x.length + 1) ^ k := by
    rw [Nat.mul_pow]; ring
  have hpow_le : (x.length + 1) ^ k ≤ (x.length + 1) ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  have hlin_le : x.length + 1 ≤ (x.length + 1) ^ (k + 1) :=
    Nat.le_self_pow (by omega : k + 1 ≠ 0) (x.length + 1)
  have hT_pow : T ≤ 2 ^ (c * 3 ^ k * (x.length + 1) ^ (k + 1) + (x.length + 1) + 7) := by
    have h1 : 2 ^ (c * (3 * (x.length + 1)) ^ k) ≤
        2 ^ (c * 3 ^ k * (x.length + 1) ^ (k + 1) + (x.length + 1) + 5) := by
      rw [hE1]
      apply Nat.pow_le_pow_right (by omega)
      have := Nat.mul_le_mul_left (c * 3 ^ k) hpow_le
      omega
    have h2 : 2 ^ (x.length + 1) ≤
        2 ^ (c * 3 ^ k * (x.length + 1) ^ (k + 1) + (x.length + 1) + 5) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 20 ≤ 2 ^ (c * 3 ^ k * (x.length + 1) ^ (k + 1) + (x.length + 1) + 5) :=
      le_trans (by decide : 20 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
    have hsum : 3 * 2 ^ (c * 3 ^ k * (x.length + 1) ^ (k + 1) + (x.length + 1) + 5) ≤
        2 ^ 2 * 2 ^ (c * 3 ^ k * (x.length + 1) ^ (k + 1) + (x.length + 1) + 5) :=
      Nat.mul_le_mul_right _ (by decide)
    have heq : 2 ^ 2 * 2 ^ (c * 3 ^ k * (x.length + 1) ^ (k + 1) + (x.length + 1) + 5) =
        2 ^ (c * 3 ^ k * (x.length + 1) ^ (k + 1) + (x.length + 1) + 7) := by
      rw [← Nat.pow_add]; congr 1; omega
    dsimp only [T]; omega
  calc (m + 2) * (50 * T)
      ≤ 2 ^ (x.length + 2) * (2 ^ 6 * 2 ^ (c * 3 ^ k * (x.length + 1) ^ (k + 1) + (x.length + 1) + 7)) :=
        Nat.mul_le_mul hm2 (Nat.mul_le_mul (by decide) hT_pow)
    _ = 2 ^ ((x.length + 2) + (6 + (c * 3 ^ k * (x.length + 1) ^ (k + 1) + (x.length + 1) + 7))) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
    _ ≤ 2 ^ (C * (x.length + 1) ^ (k + 1)) := by
        apply Nat.pow_le_pow_right (by omega)
        have hCdef : C * (x.length + 1) ^ (k + 1) =
            c * 3 ^ k * (x.length + 1) ^ (k + 1) + 20 * (x.length + 1) ^ (k + 1) := by
          dsimp only [C]; ring
        have hpos : 1 ≤ (x.length + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        omega

/-- Every `EMartingale` is avoided by its greedy-avoidance language inside `InE`. -/
theorem greedyAvoidLang_inE {d : Prefix → ℚ} (hd : EMartingale d) :
    greedyAvoidLang d ∈ InE := by
  rcases hd with ⟨_, p, c, k, hcomp, htime⟩
  let C : Nat := Nat.size (50 * (c + 2)) + 2 * k + 10
  refine ⟨greedyAvoidProg p, C, fun x => ?_⟩
  set m := wordToNat x
  have hm_lt : m < 2 ^ (x.length + 1) := by
    have := (wordToNat_bounds x).2
    unfold sliceEnd at this
    have h1 : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_two_pow
    omega
  let T : Nat := c * (2 ^ (x.length + 1) + 1) ^ k + 2 ^ (x.length + 1) + 20
  let S : Nat := 2 ^ (x.length + 1) + 1 + T
  have hT_all : ∀ j ≤ m, ∀ b : Bool, progTime p [.word (greedyAvoidPrefix d j ++ [b])] ≤ T := by
    intro j hj b
    have hlen : (greedyAvoidPrefix d j ++ [b]).length + 1 ≤ 2 ^ (x.length + 1) + 1 := by
      simp [greedyAvoidPrefix_length]; omega
    have h1 := htime (greedyAvoidPrefix d j ++ [b])
    have h2 : c * ((greedyAvoidPrefix d j ++ [b]).length + 1) ^ k ≤
        c * (2 ^ (x.length + 1) + 1) ^ k :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen k)
    dsimp only [T]; omega
  have hS_all : ∀ j ≤ m, ∀ b : Bool, progSpace p [.word (greedyAvoidPrefix d j ++ [b])] ≤ S := by
    intro j hj b
    have hsp := progSpace_le_envSize_add_progTime p [.word (greedyAvoidPrefix d j ++ [b])]
    have henv : envSize [.word (greedyAvoidPrefix d j ++ [b])] ≤ 2 ^ (x.length + 1) + 1 := by
      simp [envSize, valSize, greedyAvoidPrefix_length]; omega
    have ht := hT_all j hj b
    dsimp only [S]; omega
  have hm_le2 : wordToNat x + 20 ≤ 2 ^ (x.length + 1) + 20 := by
    have : wordToNat x = m := rfl
    omega
  have heb := greedyAvoidProg_evalBound p d hcomp x T S hT_all hS_all
    (by
      have h0 : 0 ≤ c * (2 ^ (x.length + 1) + 1) ^ k := Nat.zero_le _
      dsimp only [T]; linarith)
    (by
      have h0 : 0 ≤ c * (2 ^ (x.length + 1) + 1) ^ k := Nat.zero_le _
      dsimp only [S, T]; linarith)
  refine ⟨heb.1, le_trans heb.2.1 ?_⟩
  have hm2 : m + 2 ≤ 2 ^ (x.length + 2) := by
    have hpow : 2 ^ (x.length + 2) = 2 ^ (x.length + 1) + 2 ^ (x.length + 1) := by
      rw [show x.length + 2 = (x.length + 1) + 1 from rfl, Nat.pow_succ, Nat.mul_two]
    have : 2 ≤ 2 ^ (x.length + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (x.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpow1 : 2 ^ (x.length + 1) + 1 ≤ 2 ^ (2 * (x.length + 1)) := by
    have h1 : 2 ^ (x.length + 1) + 1 ≤ 2 * 2 ^ (x.length + 1) := by
      have : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_two_pow; omega
    have h2 : 2 * 2 ^ (x.length + 1) = 2 ^ (x.length + 2) := by
      calc 2 * 2 ^ (x.length + 1) = 2 ^ (x.length + 1) * 2 := Nat.mul_comm _ _
        _ = 2 ^ (x.length + 2) := (Nat.pow_succ 2 (x.length + 1)).symm
    rw [h2] at h1
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hpowk : (2 ^ (x.length + 1) + 1) ^ k ≤ 2 ^ (2 * k * (x.length + 1)) := by
    calc (2 ^ (x.length + 1) + 1) ^ k
        ≤ (2 ^ (2 * (x.length + 1))) ^ k := Nat.pow_le_pow_left hpow1 k
      _ = 2 ^ (2 * (x.length + 1) * k) := by rw [← Nat.pow_mul]
      _ = 2 ^ (2 * k * (x.length + 1)) := by congr 1; ring
  have hT_le : 50 * T ≤ 50 * (c + 2) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 20 := by
    have h2k_pos : 1 ≤ 2 ^ (2 * k * (x.length + 1)) := Nat.one_le_two_pow
    have h2n_pos : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_two_pow
    have h1 : c * (2 ^ (x.length + 1) + 1) ^ k ≤
        c * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) :=
      le_trans (Nat.mul_le_mul_left c hpowk) (Nat.le_mul_of_pos_right _ h2n_pos)
    have h2 : 2 ^ (x.length + 1) ≤ 1 * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) := by
      rw [Nat.one_mul]; exact Nat.le_mul_of_pos_left _ h2k_pos
    have h3 : 20 ≤ 20 * (1 * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1)) := by
      have : 1 ≤ 1 * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) := by
        rw [Nat.one_mul]; exact Nat.mul_pos h2k_pos h2n_pos
      omega
    have hsum : T ≤ (c + 2) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 20 := by
      have hmid : (c + 2) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 20 =
          20 * (c * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1)) +
          20 * (1 * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1)) +
          20 * (1 * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1)) := by ring
      dsimp only [T]; omega
    have hm := Nat.mul_le_mul_left 50 hsum
    have hr : 50 * ((c + 2) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 20) =
        50 * (c + 2) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 20 := by ring
    rw [← hr]; exact hm
  have hc_lt : 50 * (c + 2) ≤ 2 ^ Nat.size (50 * (c + 2)) := Nat.le_of_lt (Nat.lt_size_self _)
  have h50T_pow : 50 * T ≤
      2 ^ (Nat.size (50 * (c + 2)) + 2 * k * (x.length + 1) + (x.length + 1) + 5) := by
    calc 50 * T
        ≤ 50 * (c + 2) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 20 := hT_le
      _ ≤ 2 ^ Nat.size (50 * (c + 2)) * 2 ^ (2 * k * (x.length + 1)) * 2 ^ (x.length + 1) * 2 ^ 5 := by
          have h1 := Nat.mul_le_mul_right (2 ^ (2 * k * (x.length + 1))) hc_lt
          have h2 := Nat.mul_le_mul_right (2 ^ (x.length + 1)) h1
          exact Nat.mul_le_mul h2 (by decide)
      _ = 2 ^ (Nat.size (50 * (c + 2)) + 2 * k * (x.length + 1) + (x.length + 1) + 5) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  calc (m + 2) * (50 * T)
      ≤ 2 ^ (x.length + 2) *
          2 ^ (Nat.size (50 * (c + 2)) + 2 * k * (x.length + 1) + (x.length + 1) + 5) :=
        Nat.mul_le_mul hm2 h50T_pow
    _ = 2 ^ ((x.length + 2) +
          (Nat.size (50 * (c + 2)) + 2 * k * (x.length + 1) + (x.length + 1) + 5)) := by
        rw [← Nat.pow_add]
    _ ≤ 2 ^ (C * (x.length + 1)) := by
        apply Nat.pow_le_pow_right (by omega)
        have hCdef : C * (x.length + 1) =
            Nat.size (50 * (c + 2)) * (x.length + 1) + 2 * k * (x.length + 1) +
              10 * (x.length + 1) := by dsimp only [C]; ring
        have hs1 : Nat.size (50 * (c + 2)) ≤ Nat.size (50 * (c + 2)) * (x.length + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega

/-- Lutz (1992) Measure Conservation for `ESPACE`: `μ_{pspace}(ESPACE) ≠ 0`. -/
theorem not_hasPSPACEMeasureZero_inESPACE : ¬ HasPSPACEMeasureZero InESPACE := by
  rintro ⟨d, hd, hsucc⟩
  exact greedyAvoidLang_not_succeeds hd.1 (hsucc (greedyAvoidLang d) (greedyAvoidLang_inESPACE hd))

/-- Lutz (1992) Measure Conservation for `EXP`: `μ_{p_2}(EXP) ≠ 0`. -/
theorem not_hasP2MeasureZero_inEXP : ¬ HasP2MeasureZero InEXP := by
  rintro ⟨d, hd, hsucc⟩
  exact greedyAvoidLang_not_succeeds hd.1 (hsucc (greedyAvoidLang d) (greedyAvoidLang_inEXP hd))

/-- Lutz (1992) Measure Conservation for `E`: `μ_p(E) ≠ 0`. -/
theorem not_hasEMeasureZero_inE : ¬ HasEMeasureZero InE := by
  rintro ⟨d, hd, hsucc⟩
  exact greedyAvoidLang_not_succeeds hd.1 (hsucc (greedyAvoidLang d) (greedyAvoidLang_inE hd))

/-! ## Section 2: Flagship Theorem 1 — Measure-1 Almost-Everywhere Circuit Hardness -/

private theorem quarterRatio_le_quarter {p q n : Nat} (_hq : 0 < q) (hpq : 4 * p ≤ q) :
    (p * 2 ^ n) / (q * n) ≤ 2 ^ n / (4 * n) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))]
    have hmul : (p * 2 ^ n) / (q * n) * (q * n) ≤ p * 2 ^ n := Nat.div_mul_le_self _ _
    have h4 : 4 * p * n ≤ q * n := Nat.mul_le_mul_right n hpq
    by_cases hp0 : p = 0
    · subst hp0; simp
    · have : (p * 2 ^ n) / (q * n) * (4 * p * n) ≤ p * 2 ^ n :=
        le_trans (Nat.mul_le_mul_left _ h4) hmul
      have hfactor : p * ((p * 2 ^ n) / (q * n) * (4 * n)) ≤ p * 2 ^ n := by linarith
      exact Nat.le_of_mul_le_mul_left hfactor (by omega)

/-- For every rational threshold `p / q ≤ 1 / 4` (`0 < q`), the infinitely-often circuit class
`i.o.-SIZE((p / q) · 2^n / n)` has `pspace`-measure zero. -/
theorem hasPSPACEMeasureZero_ioSize_quarterRatio {p q : Nat} (hq : 0 < q) (hpq : 4 * p ≤ q) :
    HasPSPACEMeasureZero (IOSizeClass (fun n => (p * 2 ^ n) / (q * n))) :=
  ⟨bcMartingale (fun n => (p * 2 ^ n) / (q * n)),
   bcMartingale_quarterRatio_pspaceMartingale hq hpq,
   bcMartingale_succeeds_on_ioSize ⟨5, le_refl 5, fun _ _ => quarterRatio_le_quarter hq hpq⟩⟩

/-- `i.o.-P/poly` has `pspace`-measure zero (`μ_{pspace}(i.o.-P/poly) = 0`). -/
theorem hasPSPACEMeasureZero_ioPPoly : HasPSPACEMeasureZero IOPPolyClass := by
  have h14 := hasPSPACEMeasureZero_ioSize_quarterRatio (p := 1) (q := 4) (by decide) (by decide)
  have hsub : IOPPolyClass ⊆ IOSizeClass (fun n => (1 * 2 ^ n) / (4 * n)) := by
    simpa [Nat.one_mul] using ioPPolyClass_subset_quarter_shannon
  exact hasPSPACEMeasureZero_subset hsub h14

/-- For every fixed polynomial `c * (n + 1) ^ k`, `i.o.-SIZE(c * (n + 1) ^ k)` has `p_2`-measure zero. -/
theorem hasP2MeasureZero_ioSize_poly (c k : Nat) :
    HasP2MeasureZero (IOSizeClass (fun n => c * (n + 1) ^ k)) := by
  obtain ⟨N₀, hN₀5, hN₀⟩ := exists_poly_le_quarter_shannon c k
  exact ⟨bcMartingale (fun n => c * (n + 1) ^ k),
    bcMartingale_poly_p2Martingale c k,
    bcMartingale_succeeds_on_ioSize ⟨N₀, hN₀5, hN₀⟩⟩

/-- Almost every language in `ESPACE` (`μ_{pspace}(· | ESPACE) = 1`) is almost-everywhere hard
for circuits of size `(p / q) · 2^n / n` (`p / q ≤ 1 / 4`, `0 < q`). -/
theorem hasPSPACEMeasureOneIn_espace_aeHard {p q : Nat} (hq : 0 < q) (hpq : 4 * p ≤ q) :
    HasPSPACEMeasureOneIn InESPACE (AEHardClass (fun n => (p * 2 ^ n) / (q * n))) := by
  refine ⟨?_, not_hasPSPACEMeasureZero_inESPACE⟩
  have hsub : InESPACE \ AEHardClass (fun n => (p * 2 ^ n) / (q * n)) ⊆
      IOSizeClass (fun n => (p * 2 ^ n) / (q * n)) := by
    intro A ⟨_, hnot⟩
    have hcomp : A ∈ (AEHardClass (fun n => (p * 2 ^ n) / (q * n)))ᶜ := hnot
    rw [aeHardClass_eq_compl_ioSizeClass, compl_compl] at hcomp
    exact hcomp
  exact hasPSPACEMeasureZero_subset hsub (hasPSPACEMeasureZero_ioSize_quarterRatio hq hpq)

/-- Almost every language in `EXP` (`μ_{p_2}(· | EXP) = 1`) is almost-everywhere hard for circuits
of size `c * (n + 1) ^ k`. -/
theorem hasP2MeasureOneIn_exp_aeHard (c k : Nat) :
    HasP2MeasureOneIn InEXP (AEHardClass (fun n => c * (n + 1) ^ k)) := by
  refine ⟨?_, not_hasP2MeasureZero_inEXP⟩
  have hsub : InEXP \ AEHardClass (fun n => c * (n + 1) ^ k) ⊆
      IOSizeClass (fun n => c * (n + 1) ^ k) := by
    intro A ⟨_, hnot⟩
    have hcomp : A ∈ (AEHardClass (fun n => c * (n + 1) ^ k))ᶜ := hnot
    rw [aeHardClass_eq_compl_ioSizeClass, compl_compl] at hcomp
    exact hcomp
  exact hasP2MeasureZero_subset hsub (hasP2MeasureZero_ioSize_poly c k)

/-- **Flagship Theorem 1 (Lutz 1992 — Measure-1 Almost-Everywhere High Nonuniform Complexity):**
Unites `μ_{pspace}(i.o.-SIZE((p/q)·2^n/n)) = 0`, `μ_{pspace}(i.o.-P/poly) = 0`,
`μ_{p_2}(i.o.-SIZE(c·(n+1)^k)) = 0`, `μ_{pspace}(a.e.-hard((p/q)·2^n/n) | ESPACE) = 1`, and
`μ_{p_2}(a.e.-hard(c·(n+1)^k) | EXP) = 1`. -/
theorem lutz92_espace_ae_high_circuit_measure_one :
    (∀ {p q : Nat}, 0 < q → 4 * p ≤ q →
      HasPSPACEMeasureZero (IOSizeClass (fun n => (p * 2 ^ n) / (q * n)))) ∧
    HasPSPACEMeasureZero IOPPolyClass ∧
    (∀ c k : Nat, HasP2MeasureZero (IOSizeClass (fun n => c * (n + 1) ^ k))) ∧
    (∀ {p q : Nat}, 0 < q → 4 * p ≤ q →
      HasPSPACEMeasureOneIn InESPACE (AEHardClass (fun n => (p * 2 ^ n) / (q * n)))) ∧
    (∀ c k : Nat, HasP2MeasureOneIn InEXP (AEHardClass (fun n => c * (n + 1) ^ k))) :=
  ⟨fun hq hpq => hasPSPACEMeasureZero_ioSize_quarterRatio hq hpq,
   hasPSPACEMeasureZero_ioPPoly,
   hasP2MeasureZero_ioSize_poly,
   fun hq hpq => hasPSPACEMeasureOneIn_espace_aeHard hq hpq,
   hasP2MeasureOneIn_exp_aeHard⟩

/-! ## Section 3: Flagship Theorem 2 — Explicit `ESPACE` Almost-Everywhere Hard Witness -/

/-- Explicit `ESPACE` language constructed by greedy avoidance of the `pspace`-computable
Borel–Cantelli circuit martingale at threshold `2 ^ n / (4 * n)`. -/
def aeHardExpSpaceLang : Lang :=
  greedyAvoidLang (bcMartingale (fun n => (1 * 2 ^ n) / (4 * n)))

/-- `aeHardExpSpaceLang` lies in `InESPACE`. -/
theorem aeHardExpSpaceLang_inESPACE : aeHardExpSpaceLang ∈ InESPACE :=
  greedyAvoidLang_inESPACE
    (bcMartingale_quarterRatio_pspaceMartingale (p := 1) (q := 4) (by decide) (by decide))

private theorem two_pow_sub_ge_two : ∀ n : Nat, 5 ≤ n → 2 ≤ 2 ^ (n - 2) - (n + 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
      by_cases h5 : 5 ≤ m
      · have h1 := ih h5
        have heq : m + 1 - 2 = (m - 2) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_two]
        omega
      · have : m + 1 = 5 := by omega
        rw [this]; decide

/-- `aeHardExpSpaceLang` defeats EVERY circuit of size `≤ 2 ^ n / (4 * n)` at EVERY input length
`n ≥ 5`. -/
theorem aeHardExpSpaceLang_hard_all_ge_five (n : Nat) (hn : 5 ≤ n) :
    ¬ IsCircuitSizeAtMost n (2 ^ n / (4 * n)) (sliceTable aeHardExpSpaceLang n) := by
  intro hhit
  have hhit' : IsCircuitSizeAtMost n ((1 * 2 ^ n) / (4 * n)) (sliceTable aeHardExpSpaceLang n) := by
    simpa [Nat.one_mul] using hhit
  have hgain := bcMartingale_hit_ge (s := fun k => (1 * 2 ^ k) / (4 * k)) hn
    (by simp) hhit'
  have hcap := greedyAvoidLang_capital_le
    (bcMartingale_isMartingale (fun k => (1 * 2 ^ k) / (4 * k))) (sliceEnd n)
  rw [bcMartingale_nil] at hcap
  change bcMartingale (fun k => (1 * 2 ^ k) / (4 * k))
    (charPrefix aeHardExpSpaceLang (sliceEnd n)) ≤ 1 at hcap
  have hge4 : (4 : Nat) ≤ 2 ^ (2 ^ (n - 2) - (n + 1)) := by
    calc (4 : Nat) = 2 ^ 2 := by decide
      _ ≤ 2 ^ (2 ^ (n - 2) - (n + 1)) := Nat.pow_le_pow_right (by omega) (two_pow_sub_ge_two n hn)
  have h4q : (4 : ℚ) ≤ ((2 ^ (2 ^ (n - 2) - (n + 1)) : Nat) : ℚ) := by exact_mod_cast hge4
  linarith

/-- `aeHardExpSpaceLang` lies in `AEHardClass (fun n => 2 ^ n / (4 * n))`. -/
theorem aeHardExpSpaceLang_in_aeHard :
    aeHardExpSpaceLang ∈ AEHardClass (fun n => 2 ^ n / (4 * n)) :=
  ⟨5, aeHardExpSpaceLang_hard_all_ge_five⟩

/-- `aeHardExpSpaceLang` defeats every polynomial circuit size bound `c * (n + 1) ^ k` almost
everywhere (`∀ n ≥ N₀`). -/
theorem aeHardExpSpaceLang_ae_poly_hard (c k : Nat) :
    ∃ N₀ : Nat, ∀ n ≥ N₀,
      ¬ IsCircuitSizeAtMost n (c * (n + 1) ^ k) (sliceTable aeHardExpSpaceLang n) := by
  obtain ⟨N₀, hN₀5, hN₀⟩ := exists_poly_le_quarter_shannon c k
  refine ⟨N₀, fun n hn hhit => ?_⟩
  exact aeHardExpSpaceLang_hard_all_ge_five n (le_trans hN₀5 hn)
    (isCircuitSizeAtMost_mono (hN₀ n hn) hhit)

/-- `aeHardExpSpaceLang ∉ IOPPolyClass`. -/
theorem aeHardExpSpaceLang_not_ioPPoly : aeHardExpSpaceLang ∉ IOPPolyClass := by
  rintro ⟨c, k, hio⟩
  obtain ⟨N₀, hN₀⟩ := aeHardExpSpaceLang_ae_poly_hard c k
  obtain ⟨n, hn, hhit⟩ := hio N₀
  exact hN₀ n hn hhit

/-- **Flagship Theorem 2 (Lutz 1992 — Unconditional Explicit `ESPACE` Witness for Almost-Everywhere
Exponential Circuit Hardness):** `aeHardExpSpaceLang ∈ InESPACE` fails every circuit of size
`≤ 2 ^ n / (4 * n)` at every input length `n ≥ 5`, fails every polynomial bound almost everywhere,
and escapes `i.o.-P/poly`. -/
theorem lutz92_explicit_espace_ae_circuit_hard :
    aeHardExpSpaceLang ∈ InESPACE ∧
    (∀ n : Nat, 5 ≤ n →
      ¬ IsCircuitSizeAtMost n (2 ^ n / (4 * n)) (sliceTable aeHardExpSpaceLang n)) ∧
    (∀ c k : Nat, ∃ N₀ : Nat, ∀ n ≥ N₀,
      ¬ IsCircuitSizeAtMost n (c * (n + 1) ^ k) (sliceTable aeHardExpSpaceLang n)) ∧
    aeHardExpSpaceLang ∉ IOPPolyClass :=
  ⟨aeHardExpSpaceLang_inESPACE,
   aeHardExpSpaceLang_hard_all_ge_five,
   aeHardExpSpaceLang_ae_poly_hard,
   aeHardExpSpaceLang_not_ioPPoly⟩

/-! ## Section 4: Flagship Theorem 3 — Universal Circuits and `Θ(2 ^ n / n)` Critical Threshold -/

/-- Recursive multiplexer builder producing `(gates, outWire)` for a `k`-variable (`1 ≤ k`)
sub-table `T` starting at input variable `varIdx = n - k` and wire index `nextWire`. -/
def buildMuxGates (n : Nat) : Nat → Word → Nat → List PureGate × Nat
  | 0, _, nextWire => ([], nextWire)
  | 1, T, nextWire =>
      let b0 := T.getD 0 false
      let b1 := T.getD 1 false
      let op := (if b0 then 3 else 0) + (if b1 then 12 else 0)
      let v := n - 1
      ([⟨op, v, v⟩], nextWire)
  | k + 2, T, nextWire =>
      let half := 2 ^ (k + 1)
      let r0 := buildMuxGates n (k + 1) (T.take half) nextWire
      let r1 := buildMuxGates n (k + 1) (T.drop half) (nextWire + r0.1.length)
      let base := nextWire + r0.1.length + r1.1.length
      let v := n - (k + 2)
      let g0 : PureGate := ⟨2, v, r0.2⟩
      let g1 : PureGate := ⟨8, v, r1.2⟩
      let g2 : PureGate := ⟨14, base, base + 1⟩
      (r0.1 ++ r1.1 ++ [g0, g1, g2], base + 2)

/-- Explicit universal Shannon multiplexer `PureCircuit` realizing any `2 ^ n`-bit truth table `T`
on `n` inputs using at most `2 * 2 ^ n` binary `B_2` gates. -/
def universalMuxCircuit (n : Nat) (T : Word) : PureCircuit :=
  match n with
  | 0 => ⟨0, [], .const (T.getD 0 false)⟩
  | k + 1 =>
      let r := buildMuxGates (k + 1) (k + 1) T (k + 1)
      ⟨k + 1, r.1, .wire r.2 false⟩

/-- Exact size bound of `universalMuxCircuit n T`: at most `2 * 2 ^ n` (and `≤ 2 ^ (n + 2)`) gates. -/
private theorem buildMuxGates_size_exact (n : Nat) :
    ∀ (k : Nat) (T : Word) (nextWire : Nat),
      1 ≤ k → (buildMuxGates n k T nextWire).1.length + 3 = 2 ^ (k + 1)
  | 0, _, _, hk => by omega
  | 1, T, nextWire, _ => by simp [buildMuxGates]
  | k + 2, T, nextWire, _ => by
      simp only [buildMuxGates, List.length_append, List.length_cons, List.length_nil]
      have h0 := buildMuxGates_size_exact n (k + 1) (T.take (2 ^ (k + 1))) nextWire (by omega)
      have h1 := buildMuxGates_size_exact n (k + 1) (T.drop (2 ^ (k + 1)))
        (nextWire + (buildMuxGates n (k + 1) (T.take (2 ^ (k + 1))) nextWire).1.length) (by omega)
      have hpow : 2 ^ (k + 2 + 1) = 2 ^ (k + 1 + 1) + 2 ^ (k + 1 + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Exact size bound of `universalMuxCircuit n T`: at most `2 * 2 ^ n` (and `≤ 2 ^ (n + 2)`) gates. -/
theorem universalMuxCircuit_size_le (n : Nat) (T : Word) :
    (universalMuxCircuit n T).size ≤ 2 * 2 ^ n := by
  cases n with
  | zero => simp [universalMuxCircuit, PureCircuit.size]
  | succ k =>
      have h := buildMuxGates_size_exact (k + 1) (k + 1) T (k + 1) (by omega)
      simp only [universalMuxCircuit, PureCircuit.size]
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
      omega

private theorem buildMuxGates_wf (n : Nat) :
    ∀ (k : Nat) (T : Word) (nextWire : Nat),
      1 ≤ k → k ≤ n → n ≤ nextWire →
      let r := buildMuxGates n k T nextWire
      (∀ (j : Nat) (hj : j < r.1.length),
        let g := r.1[j]'hj
        g.op < 16 ∧ g.lhs < nextWire + j ∧ g.rhs < nextWire + j) ∧
      r.2 < nextWire + r.1.length
  | 0, _, _, hk, _, _ => by omega
  | 1, T, nextWire, _, hkn, hnw => by
      dsimp only [buildMuxGates]
      refine ⟨fun j hj => ?_, by simp⟩
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp only [List.getElem_cons_zero]
      refine ⟨?_, by omega, by omega⟩
      cases T.getD 0 false <;> cases T.getD 1 false <;> decide
  | k + 2, T, nextWire, _, hkn, hnw => by
      dsimp only [buildMuxGates]
      set half := 2 ^ (k + 1)
      set r0 := buildMuxGates n (k + 1) (T.take half) nextWire
      set r1 := buildMuxGates n (k + 1) (T.drop half) (nextWire + r0.1.length)
      have hres0 := buildMuxGates_wf n (k + 1) (T.take half) nextWire (by omega) (by omega) hnw
      have hres1 := buildMuxGates_wf n (k + 1) (T.drop half) (nextWire + r0.1.length)
        (by omega) (by omega) (by omega)
      obtain ⟨hwf0, hout0⟩ :
          (∀ (j : Nat) (hj : j < r0.1.length),
            let g := r0.1[j]'hj; g.op < 16 ∧ g.lhs < nextWire + j ∧ g.rhs < nextWire + j) ∧
          r0.2 < nextWire + r0.1.length := hres0
      obtain ⟨hwf1, hout1⟩ :
          (∀ (j : Nat) (hj : j < r1.1.length),
            let g := r1.1[j]'hj
            g.op < 16 ∧ g.lhs < nextWire + r0.1.length + j ∧ g.rhs < nextWire + r0.1.length + j) ∧
          r1.2 < nextWire + r0.1.length + r1.1.length := hres1
      refine ⟨fun j hj => ?_, by simp; omega⟩
      by_cases hj0 : j < r0.1.length
      · have hj01 : j < (r0.1 ++ r1.1).length := by simp; omega
        rw [List.getElem_append_left hj01, List.getElem_append_left hj0]
        exact hwf0 j hj0
      · by_cases hj1 : j < r0.1.length + r1.1.length
        · have hj01 : j < (r0.1 ++ r1.1).length := by simp; omega
          rw [List.getElem_append_left hj01, List.getElem_append_right (by omega)]
          have hsub : j - r0.1.length < r1.1.length := by omega
          have ⟨hop, hl, hr⟩ := hwf1 (j - r0.1.length) hsub
          exact ⟨hop, by omega, by omega⟩
        · have hj01 : (r0.1 ++ r1.1).length ≤ j := by simp; omega
          rw [List.getElem_append_right hj01]
          have hrem : j - (r0.1 ++ r1.1).length < 3 := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hj ⊢; omega
          have hlen_eq : (r0.1 ++ r1.1).length = r0.1.length + r1.1.length := List.length_append
          have hcases : j - (r0.1 ++ r1.1).length = 0 ∨ j - (r0.1 ++ r1.1).length = 1 ∨
              j - (r0.1 ++ r1.1).length = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · simp only [h0, List.getElem_cons_zero]
            exact ⟨by decide, by omega, by omega⟩
          · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]
            exact ⟨by decide, by omega, by omega⟩
          · simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero]
            exact ⟨by decide, by omega, by omega⟩

/-- `universalMuxCircuit n T` is always well-formed. -/
theorem universalMuxCircuit_wellFormed (n : Nat) (T : Word) :
    (universalMuxCircuit n T).WellFormed := by
  cases n with
  | zero =>
      refine ⟨fun j hj => by simp [universalMuxCircuit] at hj, trivial⟩
  | succ k =>
      obtain ⟨hwf, hout⟩ := buildMuxGates_wf (k + 1) (k + 1) T (k + 1)
        (by omega) (le_refl _) (le_refl _)
      exact ⟨hwf, hout⟩

private theorem evalPureGates_getD_at_len (g : PureGate) (vals : Word) :
    (evalPureGates [g] vals).getD vals.length false =
      evalPureOp g.op (vals.getD g.lhs false) (vals.getD g.rhs false) := by
  simp [evalPureGates, List.getD_eq_getElem?_getD]

/-- Binary index of a suffix `z.drop (n - k)` of length `k` inside `0..2^k - 1` matching `wordsOfLen`. -/
def suffixBitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + suffixBitsToNat bs

private theorem suffixBitsToNat_lt (w : Word) : suffixBitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
      simp only [suffixBitsToNat, List.length_cons, Nat.pow_succ, Nat.mul_two]
      cases b <;> simp <;> omega

private theorem suffixBitsToNat_wordsOfLen_getElem :
    ∀ (m i : Nat) (hi : i < (wordsOfLen m).length),
      suffixBitsToNat (GetElem.getElem (wordsOfLen m) i hi) = i
  | 0, i, hi => by
      have hi0 : i = 0 := by simp [wordsOfLen_length] at hi; omega
      subst hi0; rfl
  | m + 1, i, hi => by
      have hi' : i < 2 ^ (m + 1) := by simpa [wordsOfLen_length] using hi
      simp only [wordsOfLen]
      by_cases hlt : i < 2 ^ m
      · have hl : i < ((wordsOfLen m).map (false :: ·)).length := by
          simp [wordsOfLen_length, hlt]
        rw [List.getElem_append_left hl, List.getElem_map]
        have hi_m : i < (wordsOfLen m).length := by rw [wordsOfLen_length]; exact hlt
        simp [suffixBitsToNat, suffixBitsToNat_wordsOfLen_getElem m i hi_m]
      · have hge : ((wordsOfLen m).map (false :: ·)).length ≤ i := by
          simp [wordsOfLen_length]; omega
        rw [List.getElem_append_right hge, List.getElem_map]
        have hidx : i - ((wordsOfLen m).map (false :: ·)).length = i - 2 ^ m := by
          simp [wordsOfLen_length]
        have hj_m : i - ((wordsOfLen m).map (false :: ·)).length < (wordsOfLen m).length := by
          rw [hidx, wordsOfLen_length]; rw [Nat.pow_succ, Nat.mul_two] at hi'; omega
        have hlen :
            (GetElem.getElem (wordsOfLen m) (i - ((wordsOfLen m).map (false :: ·)).length) hj_m).length = m :=
          (mem_wordsOfLen_iff m _).mp (List.getElem_mem hj_m)
        simp only [suffixBitsToNat, hlen, ↓reduceIte]
        rw [suffixBitsToNat_wordsOfLen_getElem m _ hj_m, hidx]
        omega

private theorem buildMuxGates_eval (n : Nat) :
    ∀ (k : Nat) (T vals : Word),
      1 ≤ k → k ≤ n → n ≤ vals.length →
      let r := buildMuxGates n k T vals.length
      (evalPureGates r.1 vals).getD r.2 false = T.getD (suffixBitsToNat (vals.take n |>.drop (n - k))) false
  | 0, _, _, hk, _, _ => by omega
  | 1, T, vals, _, hkn, hvn => by
      dsimp only [buildMuxGates]
      rw [evalPureGates_getD_at_len]
      have htake_len : (vals.take n).length = n := by simp [List.length_take, hvn]
      have hdrop : (vals.take n).drop (n - 1) = [vals.getD (n - 1) false] := by
        have hlt : n - 1 < (vals.take n).length := by omega
        have hlen1 : ((vals.take n).drop (n - 1)).length = 1 := by simp [List.length_drop, htake_len]; omega
        rcases List.length_eq_one_iff.mp hlen1 with ⟨b, hb⟩
        rw [hb]
        have h0 : GetElem?.getElem? ((vals.take n).drop (n - 1)) 0 = some b := by rw [hb]; rfl
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_take_of_lt (by omega)] at h0
        have hv : vals.getD (n - 1) false = b := by
          rw [List.getD_eq_getElem?_getD, h0]; rfl
        rw [hv]
      rw [hdrop]
      simp only [suffixBitsToNat, List.length_nil, Nat.pow_zero, Nat.add_zero]
      cases vals.getD (n - 1) false
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases T.getD 0 false <;> cases T.getD 1 false <;> decide
      · simp only [↓reduceIte]
        cases T.getD 0 false <;> cases T.getD 1 false <;> decide
  | k + 2, T, vals, _, hkn, hvn => by
      dsimp only [buildMuxGates]
      set half := 2 ^ (k + 1)
      set r0 := buildMuxGates n (k + 1) (T.take half) vals.length
      set r1 := buildMuxGates n (k + 1) (T.drop half) (vals.length + r0.1.length)
      set base := vals.length + r0.1.length + r1.1.length
      set v := n - (k + 2)
      set vals0 := evalPureGates r0.1 vals
      set vals1 := evalPureGates r1.1 vals0
      have hlen0 : vals0.length = vals.length + r0.1.length := evalPureGates_length r0.1 vals
      have hlen1 : vals1.length = base := by
        dsimp only [vals1, base]; rw [evalPureGates_length, hlen0]
      obtain ⟨_, hout0⟩ := buildMuxGates_wf n (k + 1) (T.take half) vals.length
        (by omega) (by omega) hvn
      obtain ⟨_, hout1⟩ := buildMuxGates_wf n (k + 1) (T.drop half) (vals.length + r0.1.length)
        (by omega) (by omega) (by omega)
      have hev0 : vals0.getD r0.2 false =
          (T.take half).getD (suffixBitsToNat ((vals.take n).drop (n - (k + 1)))) false :=
        buildMuxGates_eval n (k + 1) (T.take half) vals (by omega) (by omega) hvn
      have hv0_take : vals0.take n = vals.take n := by
        apply List.ext_getElem
        · simp [List.length_take, hlen0]; omega
        · intro i h1 h2
          have hi : i < n := by simp [List.length_take] at h1; exact h1.1
          have hi_v : i < vals.length := by omega
          have hg := evalPureGates_getD_prefix r0.1 vals hi_v
          rw [List.getElem_take, List.getElem_take]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen0]; omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_v] at hg
          exact hg
      have hev1 : vals1.getD r1.2 false =
          (T.drop half).getD (suffixBitsToNat ((vals.take n).drop (n - (k + 1)))) false := by
        have h := buildMuxGates_eval n (k + 1) (T.drop half) vals0 (by omega) (by omega) (by omega)
        simpa only [hlen0, hv0_take] using h
      have hv1_r0 : vals1.getD r0.2 false = vals0.getD r0.2 false :=
        evalPureGates_getD_prefix r1.1 vals0 (by rw [hlen0]; exact hout0)
      have hv1_v : vals1.getD v false = vals.getD v false := by
        have h1 : vals1.getD v false = vals0.getD v false :=
          evalPureGates_getD_prefix r1.1 vals0 (by rw [hlen0]; omega)
        have h2 : vals0.getD v false = vals.getD v false :=
          evalPureGates_getD_prefix r0.1 vals (by omega)
        rw [h1, h2]
      rw [evalPureGates_append, evalPureGates_append]
      change (evalPureGates [⟨2, v, r0.2⟩, ⟨8, v, r1.2⟩, ⟨14, base, base + 1⟩] vals1).getD
        (base + 2) false = _
      have hg2 : (evalPureGates [⟨2, v, r0.2⟩, ⟨8, v, r1.2⟩, ⟨14, base, base + 1⟩] vals1).getD
          (base + 2) false =
          evalPureOp 14
            (evalPureOp 2 (vals1.getD v false) (vals1.getD r0.2 false))
            (evalPureOp 8 (vals1.getD v false) (vals1.getD r1.2 false)) := by
        simp only [evalPureGates]
        set a0 := evalPureOp 2 (vals1.getD v false) (vals1.getD r0.2 false)
        set w1 := vals1 ++ [a0]
        have hw1_len : w1.length = base + 1 := by simp [w1, hlen1]
        have hw1_v : w1.getD v false = vals1.getD v false := by
          simp [w1, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen1]; omega : v < vals1.length)]
        have hw1_r1 : w1.getD r1.2 false = vals1.getD r1.2 false := by
          simp [w1, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen1]; omega : r1.2 < vals1.length)]
        have hw1_b : w1.getD base false = a0 := by
          simp [w1, hlen1, List.getD_eq_getElem?_getD]
        set a1 := evalPureOp 8 (w1.getD v false) (w1.getD r1.2 false)
        set w2 := w1 ++ [a1]
        have hw2_len : w2.length = base + 2 := by simp [w2, hw1_len]
        have hw2_b : w2.getD base false = a0 := by
          rw [← hw1_b]
          simp [w2, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hw1_len]; omega : base < w1.length)]
        have hw2_b1 : w2.getD (base + 1) false = a1 := by
          simp [w2, hw1_len, List.getD_eq_getElem?_getD]
        have hlast : (w2 ++ [evalPureOp 14 (w2.getD base false) (w2.getD (base + 1) false)]).getD
            (base + 2) false = evalPureOp 14 (w2.getD base false) (w2.getD (base + 1) false) := by
          simp [hw2_len, List.getD_eq_getElem?_getD]
        rw [hlast, hw2_b, hw2_b1]
        simp only [a1, hw1_v, hw1_r1]
      rw [hg2, hv1_v, hv1_r0, hev0, hev1]
      have hdrop_cons : (vals.take n).drop v = vals.getD v false :: (vals.take n).drop (n - (k + 1)) := by
        have hv_lt : v < (vals.take n).length := by simp [List.length_take]; omega
        have hsucc : v + 1 = n - (k + 1) := by omega
        rw [← hsucc, List.drop_eq_getElem_cons hv_lt]
        congr 1
        rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      have hdrop_len : ((vals.take n).drop (n - (k + 1))).length = k + 1 := by
        simp [List.length_drop, List.length_take, hvn]; omega
      have hidx_lt : suffixBitsToNat ((vals.take n).drop (n - (k + 1))) < half := by
        simpa [hdrop_len, half] using suffixBitsToNat_lt ((vals.take n).drop (n - (k + 1)))
      rw [hdrop_cons]
      simp only [suffixBitsToNat, hdrop_len]
      cases hbv : vals.getD v false
      · set idx := suffixBitsToNat ((vals.take n).drop (n - (k + 1)))
        have h0 : evalPureOp 14 (evalPureOp 2 false ((T.take half).getD idx false))
            (evalPureOp 8 false ((T.drop half).getD idx false)) =
            (T.take half).getD idx false := by
          cases (T.take half).getD idx false <;>
            cases (T.drop half).getD idx false <;> decide
        rw [h0]
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx_lt, idx]
      · set idx := suffixBitsToNat ((vals.take n).drop (n - (k + 1)))
        have h1 : evalPureOp 14 (evalPureOp 2 true ((T.take half).getD idx false))
            (evalPureOp 8 true ((T.drop half).getD idx false)) =
            (T.drop half).getD idx false := by
          cases (T.take half).getD idx false <;>
            cases (T.drop half).getD idx false <;> decide
        rw [h1]
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop, half, idx]

/-- `universalMuxCircuit n T` computes the exact truth table `T` whenever `T.length = 2 ^ n`. -/
theorem universalMuxCircuit_truthTable (n : Nat) (T : Word) (hT : T.length = 2 ^ n) :
    (universalMuxCircuit n T).truthTable = T := by
  apply List.ext_getElem
  · rw [PureCircuit.truthTable_length, hT]; cases n <;> rfl
  · intro i h1 h2
    cases n with
    | zero =>
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [universalMuxCircuit, PureCircuit.truthTable, wordsOfLen, List.map_cons,
          List.map_nil, List.getElem_cons_zero, PureCircuit.eval, PureOut.eval]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
        rfl
    | succ k =>
        simp only [universalMuxCircuit, PureCircuit.truthTable, List.getElem_map,
          PureCircuit.eval, PureOut.eval, Bool.xor_false]
        have hi_w : i < (wordsOfLen (k + 1)).length := by rw [wordsOfLen_length]; omega
        set z := GetElem.getElem (wordsOfLen (k + 1)) i hi_w
        have hz_len : z.length = k + 1 := (mem_wordsOfLen_iff (k + 1) z).mp (List.getElem_mem hi_w)
        have htk : z.take (k + 1) = z := by rw [← hz_len, List.take_length]
        have hev := buildMuxGates_eval (k + 1) (k + 1) T z (by omega) (le_refl _) (by omega)
        simp only [hz_len, Nat.sub_self, htk, List.drop_zero] at hev
        rw [hev, suffixBitsToNat_wordsOfLen_getElem (k + 1) i hi_w,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
        rfl

/-- Every `2 ^ n`-bit truth table has circuit size `≤ 2 * 2 ^ n` (and `≤ 2 ^ (n + 2)`). -/
theorem universal_mux_circuit_upper_bound (n : Nat) (T : Word) (hT : T.length = 2 ^ n) :
    IsCircuitSizeAtMost n (2 ^ (n + 2)) T := by
  refine ⟨universalMuxCircuit n T, universalMuxCircuit_wellFormed n T,
    by cases n <;> rfl, ?_, universalMuxCircuit_truthTable n T hT⟩
  have h1 := universalMuxCircuit_size_le n T
  have h2 : 2 * 2 ^ n ≤ 2 ^ (n + 2) := by
    have : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [Nat.pow_add]; norm_num; ring
    omega
  exact le_trans h1 h2

/-- Every language lies in `SizeClass (fun n => 2 ^ (n + 2))`. -/
theorem sizeClass_universal_eq_univ :
    SizeClass (fun n => 2 ^ (n + 2)) = Set.univ := by
  ext A
  simp only [Set.mem_univ, iff_true]
  intro n
  exact universal_mux_circuit_upper_bound n (sliceTable A n) (sliceTable_length A n)

/-- Above the universal threshold `2 ^ (n + 2)`, `SizeClass` has `pspace`-measure ONE. -/
theorem hasPSPACEMeasureOne_sizeClass_universal :
    HasPSPACEMeasureOne (SizeClass (fun n => 2 ^ (n + 2))) := by
  unfold HasPSPACEMeasureOne
  rw [sizeClass_universal_eq_univ, Set.compl_univ]
  exact hasEMeasureZero_imp_hasPSPACEMeasureZero hasEMeasureZero_empty

/-! ### Lupanov (1958) `(k, s)` Block-Decomposition Universal Circuit `≤ ((m + 1) / m) · 2 ^ n / n` -/

/-- Build all `2 ^ d` minterms over consecutive variables `startVar, …, startVar + d - 1`.
Returns `(gates, mintermWires)` where `mintermWires.length = 2 ^ d` and wire `i` evaluates to
`decide (suffixBitsToNat (vals[startVar .. startVar + d)) = i)`. -/
def buildMinterms (startVar : Nat) : Nat → Nat → List PureGate × List Nat
  | 0, nextWire => ([⟨15, 0, 0⟩], [nextWire])
  | 1, nextWire =>
      -- `op 3 = !a` on `(startVar, startVar)`, `op 12 = a` on `(startVar, startVar)`.
      ([⟨3, startVar, startVar⟩, ⟨12, startVar, startVar⟩], [nextWire, nextWire + 1])
  | d + 2, nextWire =>
      let r := buildMinterms (startVar + 1) (d + 1) nextWire
      let base := nextWire + r.1.length
      -- For each sub-minterm wire `w` at index `j`, emit `(!z_startVar) ∧ w` (`op 2`)
      -- and then `z_startVar ∧ w` (`op 8`).
      let gs0 := r.2.map fun w => PureGate.mk 2 startVar w
      let gs1 := r.2.map fun w => PureGate.mk 8 startVar w
      let ws0 := (List.range r.2.length).map (base + ·)
      let ws1 := (List.range r.2.length).map (base + r.2.length + ·)
      (r.1 ++ gs0 ++ gs1, ws0 ++ ws1)

private theorem buildMinterms_wires_length (startVar : Nat) :
    ∀ (d nextWire : Nat), (buildMinterms startVar d nextWire).2.length = 2 ^ d
  | 0, _ => rfl
  | 1, _ => rfl
  | d + 2, nextWire => by
      simp only [buildMinterms, List.length_append, List.length_map, List.length_range,
        buildMinterms_wires_length (startVar + 1) (d + 1) nextWire]
      conv_rhs => rw [show d + 2 = (d + 1) + 1 from rfl, Nat.pow_succ, Nat.mul_two]

private theorem buildMinterms_gates_le (startVar : Nat) :
    ∀ (d nextWire : Nat), (buildMinterms startVar d nextWire).1.length ≤ 2 * 2 ^ d
  | 0, _ => by simp [buildMinterms]
  | 1, _ => by simp [buildMinterms]
  | d + 2, nextWire => by
      simp only [buildMinterms, List.length_append, List.length_map,
        buildMinterms_wires_length (startVar + 1) (d + 1) nextWire]
      have ih := buildMinterms_gates_le (startVar + 1) (d + 1) nextWire
      have hpow : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by
        rw [show d + 2 = (d + 1) + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
      omega

private theorem buildMinterms_wf (n : Nat) :
    ∀ (startVar d nextWire : Nat),
      0 < n → startVar + d ≤ n → n ≤ nextWire →
      let r := buildMinterms startVar d nextWire
      (∀ (j : Nat) (hj : j < r.1.length),
        let g := r.1[j]'hj
        g.op < 16 ∧ g.lhs < nextWire + j ∧ g.rhs < nextWire + j) ∧
      (∀ w ∈ r.2, w < nextWire + r.1.length)
  | startVar, 0, nextWire, hn, _, hnw => by
      dsimp only [buildMinterms]
      refine ⟨fun j hj => ?_, fun w hw => ?_⟩
      · have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        simp only [List.getElem_cons_zero]
        exact ⟨by decide, by omega, by omega⟩
      · simp at hw; subst hw; simp
  | startVar, 1, nextWire, hn, hsd, hnw => by
      dsimp only [buildMinterms]
      refine ⟨fun j hj => ?_, fun w hw => ?_⟩
      · simp only [List.length_cons, List.length_nil] at hj
        interval_cases j
        · simp only [List.getElem_cons_zero]; exact ⟨by decide, by omega, by omega⟩
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact ⟨by decide, by omega, by omega⟩
      · simp at hw; rcases hw with rfl | rfl <;> simp
  | startVar, d + 2, nextWire, hn, hsd, hnw => by
      dsimp only [buildMinterms]
      set r := buildMinterms (startVar + 1) (d + 1) nextWire
      have hres := buildMinterms_wf n (startVar + 1) (d + 1) nextWire hn (by omega) hnw
      obtain ⟨hwf, hmem⟩ :
          (∀ (j : Nat) (hj : j < r.1.length),
            let g := r.1[j]'hj; g.op < 16 ∧ g.lhs < nextWire + j ∧ g.rhs < nextWire + j) ∧
          (∀ w ∈ r.2, w < nextWire + r.1.length) := hres
      set gs0 := r.2.map fun w => PureGate.mk 2 startVar w
      set gs1 := r.2.map fun w => PureGate.mk 8 startVar w
      refine ⟨fun j hj => ?_, fun w hw => ?_⟩
      · by_cases hj0 : j < r.1.length
        · have hj01 : j < (r.1 ++ gs0).length := by simp; omega
          rw [List.getElem_append_left hj01, List.getElem_append_left hj0]
          exact hwf j hj0
        · by_cases hj1 : j < r.1.length + gs0.length
          · have hj01 : j < (r.1 ++ gs0).length := by simp; omega
            rw [List.getElem_append_left hj01, List.getElem_append_right (by omega)]
            have hidx : j - r.1.length < r.2.length := by simp [gs0] at hj1; omega
            simp only [gs0, List.getElem_map]
            have hw_lt := hmem (r.2[j - r.1.length]'hidx) (List.getElem_mem hidx)
            exact ⟨by decide, by omega, by omega⟩
          · have hj01 : (r.1 ++ gs0).length ≤ j := by simp; omega
            rw [List.getElem_append_right hj01]
            have hidx : j - (r.1 ++ gs0).length < r.2.length := by
              simp only [List.length_append, gs0, gs1, List.length_map] at hj ⊢; omega
            simp only [gs1, List.getElem_map]
            have hw_lt := hmem (r.2[j - (r.1 ++ gs0).length]'hidx) (List.getElem_mem hidx)
            exact ⟨by decide, by omega, by omega⟩
      · simp only [List.mem_append, List.mem_map, List.mem_range] at hw
        simp only [List.length_append, gs0, gs1, List.length_map]
        rcases hw with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega

private theorem evalPureGates_map_binop (op aIdx : Nat) (ws : List Nat) (vals : Word)
    (ha : aIdx < vals.length) (hws : ∀ w ∈ ws, w < vals.length) :
    let gs := ws.map fun w => PureGate.mk op aIdx w
    let out := evalPureGates gs vals
    (∀ i < vals.length, out.getD i false = vals.getD i false) ∧
    (∀ (j : Nat) (hj : j < ws.length),
      out.getD (vals.length + j) false =
        evalPureOp op (vals.getD aIdx false) (vals.getD (ws[j]'hj) false)) := by
  induction ws generalizing vals with
  | nil => exact ⟨fun _ _ => rfl, fun j hj => by simp at hj⟩
  | cons w ws ih =>
      simp only [List.map_cons, evalPureGates]
      set vnew := evalPureOp op (vals.getD aIdx false) (vals.getD w false)
      set vals' := vals ++ [vnew]
      have hlen' : vals'.length = vals.length + 1 := by simp [vals']
      have ha' : aIdx < vals'.length := by omega
      have hws' : ∀ u ∈ ws, u < vals'.length := fun u hu => by
        have := hws u (List.mem_cons_of_mem w hu); omega
      obtain ⟨hpref, hrest⟩ := ih vals' ha' hws'
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · rw [hpref i (by omega)]
        simp [vals', List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · cases j with
        | zero =>
            rw [Nat.add_zero, hpref vals.length (by omega)]
            simp [vals', vnew, List.getD_eq_getElem?_getD]
        | succ j' =>
            have hj' : j' < ws.length := by simp at hj; omega
            have heq : vals.length + (j' + 1) = vals'.length + j' := by omega
            rw [heq, hrest j' hj']
            have hua : vals'.getD aIdx false = vals.getD aIdx false := by
              simp [vals', List.getD_eq_getElem?_getD, List.getElem?_append_left ha]
            have huw : vals'.getD (ws[j']'hj') false = vals.getD (ws[j']'hj') false := by
              have hlt := hws (ws[j']'hj') (List.mem_cons_of_mem w (List.getElem_mem hj'))
              simp [vals', List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            rw [hua, huw]; rfl

private theorem buildMinterms_eval (n : Nat) :
    ∀ (startVar d : Nat) (vals : Word),
      0 < n → startVar + d ≤ n → n ≤ vals.length →
      let r := buildMinterms startVar d vals.length
      let out := evalPureGates r.1 vals
      ∀ (i : Nat) (hi : i < r.2.length),
        out.getD (r.2[i]'hi) false =
          decide (suffixBitsToNat ((vals.take (startVar + d)).drop startVar) = i)
  | startVar, 0, vals, hn, hsd, hvn => by
      dsimp only [buildMinterms]
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.getElem_cons_zero]
      rw [evalPureGates_getD_at_len]
      have hdrop : (vals.take startVar).drop startVar = [] := by
        rw [List.drop_eq_nil_iff]; simp [List.length_take]
      rw [Nat.add_zero, hdrop]
      simp only [suffixBitsToNat, decide_true]
      cases vals.getD 0 false <;> decide
  | startVar, 1, vals, hn, hsd, hvn => by
      dsimp only [buildMinterms]
      intro i hi
      have hdrop : (vals.take (startVar + 1)).drop startVar = [vals.getD startVar false] := by
        have hlen : ((vals.take (startVar + 1)).drop startVar).length = 1 := by
          simp [List.length_drop, List.length_take]; omega
        rcases List.length_eq_one_iff.mp hlen with ⟨b, hb⟩
        rw [hb]
        have h0 : GetElem?.getElem? ((vals.take (startVar + 1)).drop startVar) 0 = some b := by
          rw [hb]; rfl
        rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega), Nat.add_zero] at h0
        have hv : vals.getD startVar false = b := by
          rw [List.getD_eq_getElem?_getD, h0]; rfl
        rw [hv]
      rw [hdrop]
      simp only [List.length_cons, List.length_nil] at hi
      simp only [evalPureGates, suffixBitsToNat, List.length_nil, Nat.pow_zero, Nat.add_zero]
      set v0 := evalPureOp 3 (vals.getD startVar false) (vals.getD startVar false)
      set vals1 := vals ++ [v0]
      have hlen1 : vals1.length = vals.length + 1 := by simp [vals1]
      have hsv : vals1.getD startVar false = vals.getD startVar false := by
        simp [vals1, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : startVar < vals.length)]
      set v1 := evalPureOp 12 (vals1.getD startVar false) (vals1.getD startVar false)
      set vals2 := vals1 ++ [v1]
      interval_cases i
      · have hget : vals2.getD vals.length false = v0 := by
          simp [vals2, vals1, List.getD_eq_getElem?_getD]
        rw [List.getElem_cons_zero, hget]
        simp only [v0]
        cases vals.getD startVar false <;> decide
      · have hget : vals2.getD (vals.length + 1) false = v1 := by
          simp [vals2, hlen1, List.getD_eq_getElem?_getD]
        rw [List.getElem_cons_succ, List.getElem_cons_zero, hget]
        simp only [v1, hsv]
        cases vals.getD startVar false <;> decide
  | startVar, d + 2, vals, hn, hsd, hvn => by
      dsimp only [buildMinterms]
      set r := buildMinterms (startVar + 1) (d + 1) vals.length
      set vals0 := evalPureGates r.1 vals
      have hlen0 : vals0.length = vals.length + r.1.length := evalPureGates_length r.1 vals
      have hrlen : r.2.length = 2 ^ (d + 1) := buildMinterms_wires_length (startVar + 1) (d + 1) vals.length
      obtain ⟨_, hmem⟩ := buildMinterms_wf n (startVar + 1) (d + 1) vals.length hn (by omega) hvn
      have hmem0 : ∀ w ∈ r.2, w < vals0.length := fun w hw => by rw [hlen0]; exact hmem w hw
      have hih := buildMinterms_eval n (startVar + 1) (d + 1) vals hn (by omega) hvn
      set gs0 := r.2.map fun w => PureGate.mk 2 startVar w
      set gs1 := r.2.map fun w => PureGate.mk 8 startVar w
      set vals1 := evalPureGates gs0 vals0
      have hlen1 : vals1.length = vals0.length + r.2.length := by
        simp [vals1, evalPureGates_length, gs0]
      obtain ⟨hp0, hev0⟩ := evalPureGates_map_binop 2 startVar r.2 vals0 (by omega) hmem0
      have hmem1 : ∀ w ∈ r.2, w < vals1.length := fun w hw => by
        have := hmem0 w hw; omega
      obtain ⟨hp1, hev1⟩ := evalPureGates_map_binop 8 startVar r.2 vals1 (by omega) hmem1
      have hsv0 : vals0.getD startVar false = vals.getD startVar false :=
        evalPureGates_getD_prefix r.1 vals (by omega)
      have hsv1 : vals1.getD startVar false = vals.getD startVar false := by
        rw [hp0 startVar (by omega), hsv0]
      have hdrop_cons : (vals.take (startVar + (d + 2))).drop startVar =
          vals.getD startVar false :: (vals.take (startVar + 1 + (d + 1))).drop (startVar + 1) := by
        have hlt : startVar < (vals.take (startVar + (d + 2))).length := by
          simp [List.length_take]; omega
        have heq_n : startVar + (d + 2) = startVar + 1 + (d + 1) := by omega
        rw [heq_n] at hlt ⊢
        rw [List.drop_eq_getElem_cons hlt]
        congr 1
        rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      have hdrop_len : ((vals.take (startVar + 1 + (d + 1))).drop (startVar + 1)).length = d + 1 := by
        simp [List.length_drop, List.length_take]; omega
      have hsub_lt : suffixBitsToNat ((vals.take (startVar + 1 + (d + 1))).drop (startVar + 1)) < 2 ^ (d + 1) := by
        simpa [hdrop_len] using suffixBitsToNat_lt ((vals.take (startVar + 1 + (d + 1))).drop (startVar + 1))
      intro i hi
      rw [evalPureGates_append, evalPureGates_append]
      change (evalPureGates gs1 vals1).getD _ false = _
      rw [hdrop_cons]
      simp only [suffixBitsToNat, hdrop_len]
      set subIdx := suffixBitsToNat ((vals.take (startVar + 1 + (d + 1))).drop (startVar + 1))
      by_cases hilt : i < r.2.length
      · have h1 : i < ((List.range r.2.length).map (vals.length + r.1.length + ·)).length := by
          simp [hilt]
        rw [List.getElem_append_left h1, List.getElem_map, List.getElem_range]
        rw [← hlen0, hp1 (vals0.length + i) (by omega), hev0 i hilt, hsv0, hih i hilt]
        cases hbit : vals.getD startVar false
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          cases decide (subIdx = i) <;> decide
        · simp only [↓reduceIte]
          have hne : ¬ (2 ^ (d + 1) + subIdx = i) := by omega
          simp only [hne, decide_false]
          cases decide (subIdx = i) <;> decide
      · have hge : ((List.range r.2.length).map (vals.length + r.1.length + ·)).length ≤ i := by
          simp; omega
        rw [List.getElem_append_right hge, List.getElem_map, List.getElem_range]
        have hidx_eq : i - ((List.range r.2.length).map (vals.length + r.1.length + ·)).length =
            i - r.2.length := by simp
        have hlt' : i - r.2.length < r.2.length := by
          simp only [List.length_append, List.length_map, List.length_range] at hi; omega
        rw [hidx_eq]
        have heq_w : vals.length + r.1.length + r.2.length + (i - r.2.length) =
            vals1.length + (i - r.2.length) := by omega
        rw [heq_w, hev1 (i - r.2.length) hlt', hsv1,
            hp0 (r.2[i - r.2.length]'hlt') (hmem0 _ (List.getElem_mem hlt')),
            hih (i - r.2.length) hlt']
        cases hbit : vals.getD startVar false
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          have hne : ¬ (subIdx = i) := by omega
          simp only [hne, decide_false]
          cases decide (subIdx = i - r.2.length) <;> decide
        · simp only [↓reduceIte]
          have hiff : (2 ^ (d + 1) + subIdx = i) ↔ (subIdx = i - r.2.length) := by omega
          rw [decide_eq_decide.mpr hiff]
          cases decide (subIdx = i - r.2.length) <;> decide

/-- Build all `2 ^ ws.length` OR-subset combinations of a list of `s` wires `ws` using at most
`2 ^ ws.length` binary OR gates (`op = 14`), plus a single constant-`false` wire for subset `0`. -/
def buildSubsetOrs : List Nat → Nat → List PureGate × List Nat
  | [], nextWire => ([⟨0, 0, 0⟩], [nextWire])
  | w :: ws, nextWire =>
      let r := buildSubsetOrs ws nextWire
      let base := nextWire + r.1.length
      -- For each subset `u` of `ws`, emit `w || u` (`op 14`).
      let gs1 := r.2.map fun u => PureGate.mk 14 w u
      let ws1 := (List.range r.2.length).map (base + ·)
      (r.1 ++ gs1, r.2 ++ ws1)

private theorem buildSubsetOrs_wires_length :
    ∀ (ws : List Nat) (nextWire : Nat), (buildSubsetOrs ws nextWire).2.length = 2 ^ ws.length
  | [], _ => rfl
  | w :: ws, nextWire => by
      simp only [buildSubsetOrs, List.length_append, List.length_map, List.length_range,
        List.length_cons, buildSubsetOrs_wires_length ws nextWire]
      rw [Nat.pow_succ, Nat.mul_two]

private theorem buildSubsetOrs_gates_length :
    ∀ (ws : List Nat) (nextWire : Nat), (buildSubsetOrs ws nextWire).1.length = 2 ^ ws.length
  | [], _ => rfl
  | w :: ws, nextWire => by
      simp only [buildSubsetOrs, List.length_append, List.length_map, List.length_cons,
        buildSubsetOrs_gates_length ws nextWire, buildSubsetOrs_wires_length ws nextWire]
      rw [Nat.pow_succ, Nat.mul_two]

private theorem buildSubsetOrs_wf (n : Nat) :
    ∀ (ws : List Nat) (nextWire : Nat),
      0 < n → n ≤ nextWire → (∀ w ∈ ws, w < nextWire) →
      let r := buildSubsetOrs ws nextWire
      (∀ (j : Nat) (hj : j < r.1.length),
        let g := r.1[j]'hj
        g.op < 16 ∧ g.lhs < nextWire + j ∧ g.rhs < nextWire + j) ∧
      (∀ u ∈ r.2, u < nextWire + r.1.length)
  | [], nextWire, hn, hnw, _ => by
      dsimp only [buildSubsetOrs]
      refine ⟨fun j hj => ?_, fun u hu => ?_⟩
      · have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        simp only [List.getElem_cons_zero]
        exact ⟨by decide, by omega, by omega⟩
      · simp at hu; subst hu; simp
  | w :: ws, nextWire, hn, hnw, hws => by
      dsimp only [buildSubsetOrs]
      set r := buildSubsetOrs ws nextWire
      have hres := buildSubsetOrs_wf n ws nextWire hn hnw
        (fun u hu => hws u (List.mem_cons_of_mem w hu))
      obtain ⟨hwf, hmem⟩ :
          (∀ (j : Nat) (hj : j < r.1.length),
            let g := r.1[j]'hj; g.op < 16 ∧ g.lhs < nextWire + j ∧ g.rhs < nextWire + j) ∧
          (∀ u ∈ r.2, u < nextWire + r.1.length) := hres
      have hw_lt : w < nextWire := hws w (List.mem_cons_self ..)
      set gs1 := r.2.map fun u => PureGate.mk 14 w u
      refine ⟨fun j hj => ?_, fun u hu => ?_⟩
      · by_cases hj0 : j < r.1.length
        · rw [List.getElem_append_left hj0]; exact hwf j hj0
        · rw [List.getElem_append_right (by omega)]
          have hidx : j - r.1.length < r.2.length := by simp [gs1] at hj; omega
          simp only [gs1, List.getElem_map]
          have hu_lt := hmem (r.2[j - r.1.length]'hidx) (List.getElem_mem hidx)
          exact ⟨by decide, by omega, by omega⟩
      · simp only [List.mem_append, List.mem_map, List.mem_range] at hu
        simp only [List.length_append, gs1, List.length_map]
        rcases hu with hu0 | ⟨i, hi, rfl⟩
        · have := hmem u hu0; omega
        · omega

/-- Exact OR of wire values `ws` selected by the bitmask `mask : Nat` (bit `j` selects `ws[j]`). -/
def subsetOrVal (vals : Word) : List Nat → Nat → Bool
  | [], _ => false
  | w :: ws, mask =>
      (mask.testBit ws.length && vals.getD w false) || subsetOrVal vals ws (mask % 2 ^ ws.length)

private theorem buildSubsetOrs_eval (n : Nat) :
    ∀ (ws : List Nat) (vals : Word),
      0 < n → n ≤ vals.length → (∀ w ∈ ws, w < vals.length) →
      let r := buildSubsetOrs ws vals.length
      let out := evalPureGates r.1 vals
      ∀ (mask : Nat) (hm : mask < r.2.length),
        out.getD (r.2[mask]'hm) false = subsetOrVal vals ws mask
  | [], vals, hn, hvn, _ => by
      dsimp only [buildSubsetOrs]
      intro mask hm
      have hm0 : mask = 0 := by simp at hm; omega
      subst hm0
      simp only [List.getElem_cons_zero]
      rw [evalPureGates_getD_at_len]
      simp only [subsetOrVal]
      cases vals.getD 0 false <;> decide
  | w :: ws, vals, hn, hvn, hws => by
      dsimp only [buildSubsetOrs]
      set r := buildSubsetOrs ws vals.length
      set vals0 := evalPureGates r.1 vals
      have hlen0 : vals0.length = vals.length + r.1.length := evalPureGates_length r.1 vals
      have hrlen : r.2.length = 2 ^ ws.length := buildSubsetOrs_wires_length ws vals.length
      have hw_lt : w < vals.length := hws w (List.mem_cons_self ..)
      have hws_lt : ∀ u ∈ ws, u < vals.length := fun u hu => hws u (List.mem_cons_of_mem w hu)
      have hres_wf := buildSubsetOrs_wf n ws vals.length hn hvn hws_lt
      have hmem : ∀ u ∈ r.2, u < vals.length + r.1.length := hres_wf.2
      have hmem0 : ∀ u ∈ r.2, u < vals0.length := fun u hu => by rw [hlen0]; exact hmem u hu
      have hih := buildSubsetOrs_eval n ws vals hn hvn hws_lt
      set gs1 := r.2.map fun u => PureGate.mk 14 w u
      obtain ⟨hp, hev⟩ := evalPureGates_map_binop 14 w r.2 vals0 (by omega) hmem0
      have hw_eq : vals0.getD w false = vals.getD w false := evalPureGates_getD_prefix r.1 vals hw_lt
      intro mask hm
      rw [evalPureGates_append]
      change (evalPureGates gs1 vals0).getD _ false = _
      simp only [subsetOrVal]
      by_cases hlt : mask < r.2.length
      · rw [List.getElem_append_left hlt, hp (r.2[mask]'hlt) (hmem0 _ (List.getElem_mem hlt)), hih mask hlt]
        have htb : mask.testBit ws.length = false := Nat.testBit_lt_two_pow (by omega)
        have hmod : mask % 2 ^ ws.length = mask := Nat.mod_eq_of_lt (by omega)
        simp [htb, hmod]
      · rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_range]
        have hlt' : mask - r.2.length < r.2.length := by
          simp only [List.length_append, List.length_map, List.length_range] at hm; omega
        have heq_w : vals.length + r.1.length + (mask - r.2.length) =
            vals0.length + (mask - r.2.length) := by omega
        rw [heq_w, hev (mask - r.2.length) hlt', hw_eq, hih (mask - r.2.length) hlt']
        have hpow_pos : 0 < 2 ^ ws.length := Nat.pos_of_ne_zero (by positivity)
        have htb : mask.testBit ws.length = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv_ge : 1 ≤ mask / 2 ^ ws.length :=
            (Nat.le_div_iff_mul_le hpow_pos).mpr (by omega)
          have hdiv_lt : mask / 2 ^ ws.length < 2 :=
            (Nat.div_lt_iff_lt_mul hpow_pos).mpr (by omega)
          have hdiv : mask / 2 ^ ws.length = 1 := by omega
          rw [hdiv]; decide
        have hmod : mask % 2 ^ ws.length = mask - r.2.length := by
          have h1 : mask = (mask - 2 ^ ws.length) + 1 * 2 ^ ws.length := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), hrlen]
        rw [htb, hmod, Bool.true_and]
        cases vals.getD w false <;> cases subsetOrVal vals ws (mask - r.2.length) <;> decide

/-- Chain binary OR gates (`op 14`) over a non-empty list of wires `ws`. -/
def buildOrChain : List Nat → Nat → List PureGate × Nat
  | [], nextWire => ([⟨0, 0, 0⟩], nextWire)
  | [w], _ => ([], w)
  | w₁ :: w₂ :: ws, nextWire =>
      let g : PureGate := ⟨14, w₁, w₂⟩
      let r := buildOrChain (nextWire :: ws) (nextWire + 1)
      (g :: r.1, r.2)
termination_by ws => ws.length

private theorem buildOrChain_gates_le (ws : List Nat) (nextWire : Nat) :
    (buildOrChain ws nextWire).1.length ≤ ws.length + 1 := by
  match ws with
  | [] => simp [buildOrChain]
  | [_] => simp [buildOrChain]
  | w₁ :: w₂ :: ws' =>
      rw [buildOrChain]
      simp only [List.length_cons]
      have ih := buildOrChain_gates_le (nextWire :: ws') (nextWire + 1)
      simp only [List.length_cons] at ih
      omega
termination_by ws.length

private theorem buildOrChain_wf (n : Nat) (ws : List Nat) (nextWire : Nat)
    (hn : 0 < n) (hnw : n ≤ nextWire) (hws : ∀ w ∈ ws, w < nextWire) :
    let r := buildOrChain ws nextWire
    (∀ (j : Nat) (hj : j < r.1.length),
      let g := r.1[j]'hj
      g.op < 16 ∧ g.lhs < nextWire + j ∧ g.rhs < nextWire + j) ∧
    r.2 < nextWire + r.1.length := by
  match ws with
  | [] =>
      unfold buildOrChain
      refine ⟨fun j hj => ?_, by simp⟩
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp only [List.getElem_cons_zero]
      exact ⟨by decide, by omega, by omega⟩
  | [w] =>
      unfold buildOrChain
      exact ⟨fun j hj => by simp at hj, by simpa using hws w (List.mem_cons_self ..)⟩
  | w₁ :: w₂ :: ws' =>
      unfold buildOrChain
      have hw1 : w₁ < nextWire := hws w₁ (List.mem_cons_self ..)
      have hw2 : w₂ < nextWire := hws w₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hws' : ∀ u ∈ nextWire :: ws', u < nextWire + 1 := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · omega
        · have := hws u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu')); omega
      obtain ⟨hwf, hout⟩ := buildOrChain_wf n (nextWire :: ws') (nextWire + 1) hn (by omega) hws'
      refine ⟨fun j hj => ?_, by simp only [List.length_cons]; omega⟩
      cases j with
      | zero =>
          simp only [List.getElem_cons_zero]
          exact ⟨by decide, by omega, by omega⟩
      | succ j' =>
          have hj' : j' < (buildOrChain (nextWire :: ws') (nextWire + 1)).1.length := by
            simp only [List.length_cons] at hj; omega
          simp only [List.getElem_cons_succ]
          have ⟨hop, hl, hr⟩ := hwf j' hj'
          exact ⟨hop, by omega, by omega⟩
termination_by ws.length

private theorem list_any_congr_mem {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
      simp only [List.any_cons, h x (List.mem_cons_self ..),
        ih (fun u hu => h u (List.mem_cons_of_mem x hu))]

private theorem buildOrChain_eval (n : Nat) (ws : List Nat) (vals : Word)
    (hn : 0 < n) (hvn : n ≤ vals.length) (hws : ∀ w ∈ ws, w < vals.length) :
    let r := buildOrChain ws vals.length
    (evalPureGates r.1 vals).getD r.2 false = ws.any (fun w => vals.getD w false) := by
  match ws with
  | [] =>
      dsimp only
      unfold buildOrChain
      rw [evalPureGates_getD_at_len]
      simp only [List.any_nil]
      cases vals.getD 0 false <;> decide
  | [w] =>
      dsimp only
      unfold buildOrChain
      simp [evalPureGates]
  | w₁ :: w₂ :: ws' =>
      dsimp only
      unfold buildOrChain
      have hw1 : w₁ < vals.length := hws w₁ (List.mem_cons_self ..)
      have hw2 : w₂ < vals.length := hws w₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      set vnew := evalPureOp 14 (vals.getD w₁ false) (vals.getD w₂ false)
      set vals' := vals ++ [vnew]
      have hlen' : vals'.length = vals.length + 1 := by simp [vals']
      have hws' : ∀ u ∈ vals.length :: ws', u < vals'.length := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · omega
        · have := hws u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu')); omega
      simp only [evalPureGates]
      have ih := buildOrChain_eval n (vals.length :: ws') vals' hn (by omega) hws'
      rw [hlen'] at ih
      rw [ih]
      simp only [List.any_cons]
      have hnew : vals'.getD vals.length false = (vals.getD w₁ false || vals.getD w₂ false) := by
        have hget : vals'.getD vals.length false = vnew := by
          simp [vals', List.getD_eq_getElem?_getD]
        rw [hget]
        dsimp only [vnew]
        cases vals.getD w₁ false <;> cases vals.getD w₂ false <;> decide
      have hrest : ws'.any (fun w => vals'.getD w false) = ws'.any (fun w => vals.getD w false) := by
        apply list_any_congr_mem
        intro u hu
        have hu_lt := hws u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
        simp [vals', List.getD_eq_getElem?_getD, List.getElem?_append_left hu_lt]
      rw [hnew, hrest, Bool.or_assoc]
termination_by ws.length

/-- Partition a list into consecutive bands of size `s` (`0 < s`). -/
def splitBands (s : Nat) : List Nat → List (List Nat)
  | [] => []
  | x :: xs =>
      if _hs : s = 0 then [x :: xs]
      else (x :: xs).take s :: splitBands s ((x :: xs).drop s)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

private theorem splitBands_length_le (s : Nat) (hs : 0 < s) :
    ∀ xs : List Nat, (splitBands s xs).length ≤ (xs.length + s - 1) / s := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h m ih =>
      subst hlen
      cases xs with
      | nil => simp [splitBands]
      | cons x xs' =>
          conv_lhs => unfold splitBands
          have hs0 : s ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte, List.length_cons]
          have hdrop_len : ((x :: xs').drop s).length = (x :: xs').length - s := List.length_drop
          by_cases hle : (x :: xs').length ≤ s
          · have hnil : (x :: xs').drop s = [] := List.drop_eq_nil_iff.mpr hle
            rw [hnil]; simp only [splitBands, List.length_nil, Nat.zero_add]
            have h1s : 1 * s ≤ xs'.length + 1 + s - 1 := by omega
            exact (Nat.le_div_iff_mul_le hs).mpr h1s
          · have hlt : ((x :: xs').drop s).length < (x :: xs').length := by omega
            have hrec := ih _ hlt ((x :: xs').drop s) rfl
            rw [hdrop_len] at hrec
            have hdiv : ((x :: xs').length - s + s - 1) / s + 1 =
                (xs'.length + 1 + s - 1) / s := by
              have heq : xs'.length + 1 + s - 1 = ((x :: xs').length - s + s - 1) + s := by
                simp only [List.length_cons] at hle ⊢; omega
              rw [heq, Nat.add_div_right _ hs]
            simp only [List.length_cons] at hrec hdiv ⊢
            omega

private theorem splitBands_band_length_le (s : Nat) (hs : 0 < s) :
    ∀ (xs : List Nat) (b : List Nat), b ∈ splitBands s xs → b.length ≤ s := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h m ih =>
      subst hlen
      intro b hb
      cases xs with
      | nil => simp [splitBands] at hb
      | cons x xs' =>
          unfold splitBands at hb
          have hs0 : s ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte, List.mem_cons] at hb
          rcases hb with rfl | hb'
          · simp [List.length_take]
          · have hlt : ((x :: xs').drop s).length < (x :: xs').length := by
              simp [List.length_drop]; omega
            exact ih _ hlt ((x :: xs').drop s) rfl b hb'

private theorem splitBands_flatten (s : Nat) (hs : 0 < s) :
    ∀ xs : List Nat, (splitBands s xs).flatten = xs := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h m ih =>
      subst hlen
      cases xs with
      | nil => simp [splitBands]
      | cons x xs' =>
          conv_lhs => unfold splitBands
          have hs0 : s ≠ 0 := by omega
          simp only [hs0, ↓reduceDIte, List.flatten_cons]
          have hlt : ((x :: xs').drop s).length < (x :: xs').length := by
            simp [List.length_drop]; omega
          rw [ih _ hlt ((x :: xs').drop s) rfl, List.take_append_drop]

/-- Build subset-OR tables for every band in `bands`, returning `(gates, bandTables)`. -/
def buildAllBandOrs : List (List Nat) → Nat → List PureGate × List (List Nat)
  | [], _ => ([], [])
  | b :: bs, nextWire =>
      let r0 := buildSubsetOrs b nextWire
      let r1 := buildAllBandOrs bs (nextWire + r0.1.length)
      (r0.1 ++ r1.1, r0.2 :: r1.2)

private theorem buildAllBandOrs_gates_le (s : Nat) :
    ∀ (bands : List (List Nat)) (nextWire : Nat),
      (∀ b ∈ bands, b.length ≤ s) →
      (buildAllBandOrs bands nextWire).1.length ≤ bands.length * 2 ^ s
  | [], _, _ => by simp [buildAllBandOrs]
  | b :: bs, nextWire, hlen => by
      have ih := buildAllBandOrs_gates_le s bs
        (nextWire + (buildSubsetOrs b nextWire).1.length)
        (fun x hx => hlen x (List.mem_cons_of_mem b hx))
      simp only [buildAllBandOrs, List.length_append, List.length_cons]
      have hg0 : (buildSubsetOrs b nextWire).1.length = 2 ^ b.length :=
        buildSubsetOrs_gates_length b nextWire
      have hb : 2 ^ b.length ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (hlen b (List.mem_cons_self ..))
      have hmul : (bs.length + 1) * 2 ^ s = bs.length * 2 ^ s + 2 ^ s := by ring
      omega

private theorem buildAllBandOrs_wf (n : Nat) :
    ∀ (bands : List (List Nat)) (nextWire : Nat),
      0 < n → n ≤ nextWire → (∀ b ∈ bands, ∀ w ∈ b, w < nextWire) →
      let r := buildAllBandOrs bands nextWire
      (∀ (j : Nat) (hj : j < r.1.length),
        let g := r.1[j]'hj
        g.op < 16 ∧ g.lhs < nextWire + j ∧ g.rhs < nextWire + j) ∧
      r.2.length = bands.length ∧
      (∀ (i : Nat) (hi : i < r.2.length) (hiB : i < bands.length),
        (r.2[i]'hi).length = 2 ^ (bands[i]'hiB).length ∧
        ∀ u ∈ r.2[i]'hi, u < nextWire + r.1.length)
  | [], nextWire, _, _, _ => by
      dsimp only [buildAllBandOrs]
      exact ⟨fun j hj => by simp at hj, rfl, fun i hi => by simp at hi⟩
  | b :: bs, nextWire, hn, hnw, hws => by
      dsimp only [buildAllBandOrs]
      set r0 := buildSubsetOrs b nextWire
      set r1 := buildAllBandOrs bs (nextWire + r0.1.length)
      have hres0 := buildSubsetOrs_wf n b nextWire hn hnw (hws b (List.mem_cons_self ..))
      obtain ⟨hwf0, hmem0⟩ :
          (∀ (j : Nat) (hj : j < r0.1.length),
            let g := r0.1[j]'hj; g.op < 16 ∧ g.lhs < nextWire + j ∧ g.rhs < nextWire + j) ∧
          (∀ u ∈ r0.2, u < nextWire + r0.1.length) := hres0
      have hres1 := buildAllBandOrs_wf n bs (nextWire + r0.1.length) hn (by omega)
        (fun x hx w hw => by have := hws x (List.mem_cons_of_mem b hx) w hw; omega)
      obtain ⟨hwf1, hlen1, htab1⟩ :
          (∀ (j : Nat) (hj : j < r1.1.length),
            let g := r1.1[j]'hj
            g.op < 16 ∧ g.lhs < nextWire + r0.1.length + j ∧ g.rhs < nextWire + r0.1.length + j) ∧
          r1.2.length = bs.length ∧
          (∀ (i : Nat) (hi : i < r1.2.length) (hiB : i < bs.length),
            (r1.2[i]'hi).length = 2 ^ (bs[i]'hiB).length ∧
            ∀ u ∈ r1.2[i]'hi, u < nextWire + r0.1.length + r1.1.length) := hres1
      refine ⟨fun j hj => ?_, by simp [hlen1], fun i hi hiB => ?_⟩
      · by_cases hj0 : j < r0.1.length
        · rw [List.getElem_append_left hj0]; exact hwf0 j hj0
        · rw [List.getElem_append_right (by omega)]
          have hj1 : j - r0.1.length < r1.1.length := by simp at hj; omega
          have ⟨hop, hl, hr⟩ := hwf1 (j - r0.1.length) hj1
          exact ⟨hop, by omega, by omega⟩
      · cases i with
        | zero =>
            simp only [List.getElem_cons_zero, List.length_append]
            refine ⟨buildSubsetOrs_wires_length b nextWire, fun u hu => ?_⟩
            have := hmem0 u hu; omega
        | succ i' =>
            have hi' : i' < r1.2.length := by simp at hi; omega
            have hiB' : i' < bs.length := by simp at hiB; omega
            obtain ⟨hli, hmi⟩ := htab1 i' hi' hiB'
            refine ⟨hli, fun u hu => ?_⟩
            have := hmi u hu; simp only [List.length_append]; omega

private theorem buildAllBandOrs_eval (n : Nat) :
    ∀ (bands : List (List Nat)) (vals : Word),
      0 < n → n ≤ vals.length → (∀ b ∈ bands, ∀ w ∈ b, w < vals.length) →
      let r := buildAllBandOrs bands vals.length
      let out := evalPureGates r.1 vals
      ∀ (i : Nat) (hi : i < bands.length) (hi' : i < r.2.length)
        (mask : Nat), mask < 2 ^ (bands[i]'hi).length → ∀ (hm' : mask < (r.2[i]'hi').length),
        out.getD (GetElem.getElem (r.2[i]'hi') mask hm') false = subsetOrVal vals (bands[i]'hi) mask
  | [], _, _, _, _ => fun i hi => by simp at hi
  | b :: bs, vals, hn, hvn, hws => by
      dsimp only [buildAllBandOrs]
      set r0 := buildSubsetOrs b vals.length
      set vals0 := evalPureGates r0.1 vals
      have hlen0 : vals0.length = vals.length + r0.1.length := evalPureGates_length r0.1 vals
      obtain ⟨_, hmem0⟩ := buildSubsetOrs_wf n b vals.length hn hvn (hws b (List.mem_cons_self ..))
      have hev0 := buildSubsetOrs_eval n b vals hn hvn (hws b (List.mem_cons_self ..))
      have hws_bs : ∀ x ∈ bs, ∀ w ∈ x, w < vals0.length := fun x hx w hw => by
        have := hws x (List.mem_cons_of_mem b hx) w hw; omega
      have hev1 := buildAllBandOrs_eval n bs vals0 hn (by omega) hws_bs
      intro i hi hi' mask hm hm'
      rw [evalPureGates_append]
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero]
          have hu_lt : r0.2[mask]'hm' < vals0.length := by
            rw [hlen0]; exact hmem0 _ (List.getElem_mem hm')
          change (evalPureGates _ vals0).getD (r0.2[mask]'hm') false = _
          rw [evalPureGates_getD_prefix _ vals0 hu_lt]
          exact hev0 mask hm'
      | succ i' =>
          simp only [List.getElem_cons_succ]
          have hi_bs : i' < bs.length := by simp at hi; omega
          have hi'_bs : i' < (buildAllBandOrs bs (vals.length + r0.1.length)).2.length := by
            simp at hi'; omega
          have hsub := hev1 i' hi_bs (by simpa [hlen0] using hi'_bs) mask hm
            (by simpa [hlen0] using hm')
          simp only [hlen0] at hsub
          change (evalPureGates _ vals0).getD _ false = _
          rw [hsub]
          -- `vals0` agrees with `vals` on all wire indices in `bs[i']`
          have hcongr : ∀ (ws : List Nat) (m : Nat),
              (∀ w ∈ ws, w < vals.length) → subsetOrVal vals0 ws m = subsetOrVal vals ws m := by
            intro ws
            induction ws with
            | nil => intro _ _; rfl
            | cons w ws' ihw =>
                intro m hlt
                simp only [subsetOrVal]
                have hw' := evalPureGates_getD_prefix r0.1 vals (hlt w (List.mem_cons_self ..))
                rw [hw', ihw _ (fun u hu => hlt u (List.mem_cons_of_mem w hu))]
          exact hcongr (bs[i']'hi_bs) mask (hws (bs[i']'hi_bs) (List.mem_cons_of_mem b (List.getElem_mem hi_bs)))

/-- Encode the Boolean slice `[b_0, …, b_{m-1}]` of a column within a band as its bitmask in
`0..2^m - 1`, matching `subsetOrVal`'s MSB-first bit ordering. -/
def bitsToMask : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + bitsToMask bs

private theorem bitsToMask_lt (bs : List Bool) : bitsToMask bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
      simp only [bitsToMask, List.length_cons, Nat.pow_succ, Nat.mul_two]
      cases b <;> simp <;> omega

private theorem subsetOrVal_bitsToMask (vals : Word) :
    ∀ (ws : List Nat) (bs : List Bool), ws.length = bs.length →
      subsetOrVal vals ws (bitsToMask bs) =
        (List.zipWith (fun b w => b && vals.getD w false) bs ws).any id
  | [], [], _ => rfl
  | w :: ws, b :: bs, hlen => by
      simp only [List.length_cons] at hlen
      have hlen' : ws.length = bs.length := by omega
      simp only [subsetOrVal, bitsToMask, List.zipWith_cons_cons, List.any_cons, id_eq]
      have hlt := bitsToMask_lt bs
      rw [← hlen'] at hlt ⊢
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.false_and, Bool.false_or]
        have htb : (bitsToMask bs).testBit ws.length = false := Nat.testBit_lt_two_pow hlt
        have hmod : bitsToMask bs % 2 ^ ws.length = bitsToMask bs := Nat.mod_eq_of_lt hlt
        rw [htb, hmod, Bool.false_and, Bool.false_or]
        exact subsetOrVal_bitsToMask vals ws bs hlen'
      · simp only [↓reduceIte, Bool.true_and]
        have htb : (2 ^ ws.length + bitsToMask bs).testBit ws.length = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hpos : 0 < 2 ^ ws.length := Nat.pos_of_ne_zero (by positivity)
          have hdiv_ge : 1 ≤ (2 ^ ws.length + bitsToMask bs) / 2 ^ ws.length :=
            (Nat.le_div_iff_mul_le hpos).mpr (by omega)
          have hdiv_lt : (2 ^ ws.length + bitsToMask bs) / 2 ^ ws.length < 2 :=
            (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
          have hdiv : (2 ^ ws.length + bitsToMask bs) / 2 ^ ws.length = 1 := by omega
          rw [hdiv]; decide
        have hmod : (2 ^ ws.length + bitsToMask bs) % 2 ^ ws.length = bitsToMask bs := by
          rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [htb, hmod, Bool.true_and, subsetOrVal_bitsToMask vals ws bs hlen']

/-- Build the column-selection outputs for all `2 ^ (n - k)` columns from the precomputed band
OR-tables, returning `(gates, colOutputWires)`. -/
def buildColumnOutputs (k s : Nat) (T : Word) (bandTables : List (List Nat))
    (bands : List (List Nat)) (colWires : List Nat) :
    Nat → Nat → List PureGate × List Nat
  | _, 0 => ([], [])
  | nextWire, rem + 1 =>
      let colIdx := colWires.length - (rem + 1)
      -- Collect the single precomputed wire from each band `i` for column `colIdx`.
      let bandWires := (List.range bands.length).map fun bi =>
        let rowStart := bi * s
        let blen := (bands.getD bi []).length
        let bits := (List.range blen).map fun j =>
          T.getD ((rowStart + j) * colWires.length + colIdx) false
        let mask := bitsToMask bits
        (bandTables.getD bi []).getD mask 0
      let rOr := buildOrChain bandWires nextWire
      let gAnd : PureGate := ⟨8, colWires.getD colIdx 0, rOr.2⟩
      let andWire := nextWire + rOr.1.length
      let rRest := buildColumnOutputs k s T bandTables bands colWires (andWire + 1) rem
      (rOr.1 ++ [gAnd] ++ rRest.1, andWire :: rRest.2)

/-- Lupanov `(k, s)` block-decomposition universal circuit for any `n`-input truth table `T`
(`1 ≤ k < n`, `0 < s`). -/
def lupanovCircuit (n k s : Nat) (T : Word) : PureCircuit :=
  let rRow := buildMinterms 0 k n
  let bands := splitBands s rRow.2
  let rBand := buildAllBandOrs bands (n + rRow.1.length)
  let rCol := buildMinterms k (n - k) (n + rRow.1.length + rBand.1.length)
  let baseCol := n + rRow.1.length + rBand.1.length + rCol.1.length
  let rOuts := buildColumnOutputs k s T rBand.2 bands rCol.2 baseCol rCol.2.length
  let rFinal := buildOrChain rOuts.2 (baseCol + rOuts.1.length)
  ⟨n, rRow.1 ++ rBand.1 ++ rCol.1 ++ rOuts.1 ++ rFinal.1, .wire rFinal.2 false⟩

private theorem buildColumnOutputs_gates_le (k s : Nat) (T : Word)
    (bandTables : List (List Nat)) (bands : List (List Nat)) (colWires : List Nat) :
    ∀ (rem nextWire : Nat),
      (buildColumnOutputs k s T bandTables bands colWires nextWire rem).1.length ≤
        rem * (bands.length + 2) ∧
      (buildColumnOutputs k s T bandTables bands colWires nextWire rem).2.length = rem
  | 0, _ => by simp [buildColumnOutputs]
  | rem + 1, nextWire => by
      dsimp only [buildColumnOutputs]
      set colIdx := colWires.length - (rem + 1)
      set bandWires := (List.range bands.length).map fun bi =>
        let rowStart := bi * s
        let blen := (bands.getD bi []).length
        let bits := (List.range blen).map fun j =>
          T.getD ((rowStart + j) * colWires.length + colIdx) false
        let mask := bitsToMask bits
        (bandTables.getD bi []).getD mask 0
      set rOr := buildOrChain bandWires nextWire
      have hOr : rOr.1.length ≤ bands.length + 1 := by
        have h1 : rOr.1.length ≤ bandWires.length + 1 := buildOrChain_gates_le bandWires nextWire
        have hbl : bandWires.length = bands.length := by simp [bandWires]
        omega
      obtain ⟨hRest, hLen⟩ := buildColumnOutputs_gates_le k s T bandTables bands colWires rem
        (nextWire + rOr.1.length + 1)
      refine ⟨?_, by simp [hLen]⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      have hmul : (rem + 1) * (bands.length + 2) = rem * (bands.length + 2) + (bands.length + 2) := by
        ring
      omega

private theorem buildColumnOutputs_wf (n k s : Nat) (T : Word)
    (bandTables : List (List Nat)) (bands : List (List Nat)) (colWires : List Nat)
    (hn : 0 < n) :
    ∀ (rem nextWire : Nat),
      n ≤ nextWire →
      (∀ t ∈ bandTables, ∀ u ∈ t, u < nextWire) →
      (∀ w ∈ colWires, w < nextWire) →
      let r := buildColumnOutputs k s T bandTables bands colWires nextWire rem
      (∀ (j : Nat) (hj : j < r.1.length),
        let g := r.1[j]'hj
        g.op < 16 ∧ g.lhs < nextWire + j ∧ g.rhs < nextWire + j) ∧
      (∀ w ∈ r.2, w < nextWire + r.1.length)
  | 0, _, _, _, _ => by
      dsimp only [buildColumnOutputs]
      exact ⟨fun j hj => by simp at hj, fun w hw => by simp at hw⟩
  | rem + 1, nextWire, hnw, hbt, hcw => by
      dsimp only [buildColumnOutputs]
      set colIdx := colWires.length - (rem + 1)
      set bandWires := (List.range bands.length).map fun bi =>
        let rowStart := bi * s
        let blen := (bands.getD bi []).length
        let bits := (List.range blen).map fun j =>
          T.getD ((rowStart + j) * colWires.length + colIdx) false
        let mask := bitsToMask bits
        (bandTables.getD bi []).getD mask 0
      have hbw_lt : ∀ w ∈ bandWires, w < nextWire := by
        intro w hw
        simp only [bandWires, List.mem_map, List.mem_range] at hw
        rcases hw with ⟨bi, _, rfl⟩
        by_cases hbi : bi < bandTables.length
        · have hget_t : bandTables.getD bi [] = bandTables[bi]'hbi := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi]
          rw [hget_t]
          set mask := bitsToMask ((List.range (bands.getD bi []).length).map fun j =>
            T.getD ((bi * s + j) * colWires.length + colIdx) false)
          by_cases hm : mask < (bandTables[bi]'hbi).length
          · have hget_u : (bandTables[bi]'hbi).getD mask 0 =
                GetElem.getElem (bandTables[bi]'hbi) mask hm := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
            rw [hget_u]
            exact hbt _ (List.getElem_mem hbi) _ (List.getElem_mem hm)
          · have hget_u : (bandTables[bi]'hbi).getD mask 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hm)]; rfl
            rw [hget_u]; omega
        · have hget_t : bandTables.getD bi [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hbi)]; rfl
          rw [hget_t]; simp; omega
      have hcol_lt : colWires.getD colIdx 0 < nextWire := by
        by_cases hc : colIdx < colWires.length
        · have : colWires.getD colIdx 0 = colWires[colIdx]'hc := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
          rw [this]; exact hcw _ (List.getElem_mem hc)
        · have : colWires.getD colIdx 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc)]; rfl
          rw [this]; omega
      set rOr := buildOrChain bandWires nextWire
      have hresOr := buildOrChain_wf n bandWires nextWire hn hnw hbw_lt
      obtain ⟨hwfOr, houtOr⟩ :
          (∀ (j : Nat) (hj : j < rOr.1.length),
            let g := rOr.1[j]'hj; g.op < 16 ∧ g.lhs < nextWire + j ∧ g.rhs < nextWire + j) ∧
          rOr.2 < nextWire + rOr.1.length := hresOr
      set andWire := nextWire + rOr.1.length
      set rRest := buildColumnOutputs k s T bandTables bands colWires (andWire + 1) rem
      have hresRest := buildColumnOutputs_wf n k s T bandTables bands colWires hn
        rem (andWire + 1) (by omega)
        (fun t ht u hu => by have := hbt t ht u hu; omega)
        (fun w hw => by have := hcw w hw; omega)
      obtain ⟨hwfRest, hmemRest⟩ :
          (∀ (j : Nat) (hj : j < rRest.1.length),
            let g := rRest.1[j]'hj
            g.op < 16 ∧ g.lhs < andWire + 1 + j ∧ g.rhs < andWire + 1 + j) ∧
          (∀ w ∈ rRest.2, w < andWire + 1 + rRest.1.length) := hresRest
      refine ⟨fun j hj => ?_, fun w hw => ?_⟩
      · by_cases hj0 : j < rOr.1.length
        · have hj01 : j < (rOr.1 ++ [PureGate.mk 8 (colWires.getD colIdx 0) rOr.2]).length := by
            simp; omega
          rw [List.getElem_append_left hj01, List.getElem_append_left hj0]
          exact hwfOr j hj0
        · by_cases hj1 : j = rOr.1.length
          · subst hj1
            have hj01 : rOr.1.length < (rOr.1 ++ [PureGate.mk 8 (colWires.getD colIdx 0) rOr.2]).length := by
              simp
            rw [List.getElem_append_left hj01, List.getElem_append_right (le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            exact ⟨by decide, by omega, by omega⟩
          · have hj01 : (rOr.1 ++ [PureGate.mk 8 (colWires.getD colIdx 0) rOr.2]).length ≤ j := by
              simp; omega
            rw [List.getElem_append_right hj01]
            have hsub : j - (rOr.1 ++ [PureGate.mk 8 (colWires.getD colIdx 0) rOr.2]).length < rRest.1.length := by
              simp only [List.length_append, List.length_singleton] at hj ⊢; omega
            have ⟨hop, hl, hr⟩ := hwfRest _ hsub
            have hlen_pre : (rOr.1 ++ [PureGate.mk 8 (colWires.getD colIdx 0) rOr.2]).length =
                rOr.1.length + 1 := by simp
            exact ⟨hop, by omega, by omega⟩
      · simp only [List.mem_cons] at hw
        simp only [List.length_append, List.length_singleton]
        rcases hw with rfl | hw'
        · omega
        · have := hmemRest w hw'; omega

/-- Well-formedness of `lupanovCircuit n k s T` whenever `0 < n`, `k ≤ n`, and `0 < s`. -/
theorem lupanovCircuit_wellFormed (n k s : Nat) (T : Word)
    (hn : 0 < n) (hk : k ≤ n) :
    (lupanovCircuit n k s T).WellFormed := by
  dsimp only [lupanovCircuit, PureCircuit.WellFormed]
  set rRow := buildMinterms 0 k n
  set bands := splitBands s rRow.2
  set rBand := buildAllBandOrs bands (n + rRow.1.length)
  set rCol := buildMinterms k (n - k) (n + rRow.1.length + rBand.1.length)
  set baseCol := n + rRow.1.length + rBand.1.length + rCol.1.length
  set rOuts := buildColumnOutputs k s T rBand.2 bands rCol.2 baseCol rCol.2.length
  set rFinal := buildOrChain rOuts.2 (baseCol + rOuts.1.length)
  obtain ⟨hwfR, hmemR⟩ := buildMinterms_wf n 0 k n hn (by omega) (le_refl n)
  have hbands_lt : ∀ b ∈ bands, ∀ w ∈ b, w < n + rRow.1.length := by
    by_cases hs0 : s = 0
    · intro b hb w hw
      have hflat : w ∈ bands.flatten := List.mem_flatten.mpr ⟨b, hb, hw⟩
      -- when s = 0, splitBands 0 xs is [] or [xs]
      cases hrr : rRow.2 with
      | nil => simp [bands, hrr, splitBands] at hb
      | cons x xs =>
          simp only [bands, hrr, splitBands, hs0, ↓reduceDIte, List.mem_singleton] at hb
          subst hb; exact hmemR w (by rw [hrr]; exact hw)
    · intro b hb w hw
      have hflat : w ∈ bands.flatten := List.mem_flatten.mpr ⟨b, hb, hw⟩
      rw [splitBands_flatten s (by omega) rRow.2] at hflat
      exact hmemR w hflat
  have hresB := buildAllBandOrs_wf n bands (n + rRow.1.length) hn (by omega) hbands_lt
  obtain ⟨hwfB, hBlen, htabB⟩ :
      (∀ (j : Nat) (hj : j < rBand.1.length),
        let g := rBand.1[j]'hj
        g.op < 16 ∧ g.lhs < n + rRow.1.length + j ∧ g.rhs < n + rRow.1.length + j) ∧
      rBand.2.length = bands.length ∧
      (∀ (i : Nat) (hi : i < rBand.2.length) (hiB : i < bands.length),
        (rBand.2[i]'hi).length = 2 ^ (bands[i]'hiB).length ∧
        ∀ u ∈ rBand.2[i]'hi, u < n + rRow.1.length + rBand.1.length) := hresB
  have hresC := buildMinterms_wf n k (n - k) (n + rRow.1.length + rBand.1.length)
    hn (by omega) (by omega)
  obtain ⟨hwfC, hmemC⟩ :
      (∀ (j : Nat) (hj : j < rCol.1.length),
        let g := rCol.1[j]'hj
        g.op < 16 ∧ g.lhs < n + rRow.1.length + rBand.1.length + j ∧
          g.rhs < n + rRow.1.length + rBand.1.length + j) ∧
      (∀ w ∈ rCol.2, w < n + rRow.1.length + rBand.1.length + rCol.1.length) := hresC
  have hbt_lt : ∀ t ∈ rBand.2, ∀ u ∈ t, u < baseCol := by
    intro t ht u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have := (htabB i hi (by omega)).2 u hu
    omega
  have hcw_lt : ∀ w ∈ rCol.2, w < baseCol := fun w hw => hmemC w hw
  have hresO := buildColumnOutputs_wf n k s T rBand.2 bands rCol.2 hn
    rCol.2.length baseCol (by omega) hbt_lt hcw_lt
  obtain ⟨hwfO, hmemO⟩ :
      (∀ (j : Nat) (hj : j < rOuts.1.length),
        let g := rOuts.1[j]'hj; g.op < 16 ∧ g.lhs < baseCol + j ∧ g.rhs < baseCol + j) ∧
      (∀ w ∈ rOuts.2, w < baseCol + rOuts.1.length) := hresO
  have hresF := buildOrChain_wf n rOuts.2 (baseCol + rOuts.1.length) hn (by omega) hmemO
  obtain ⟨hwfF, houtF⟩ :
      (∀ (j : Nat) (hj : j < rFinal.1.length),
        let g := rFinal.1[j]'hj
        g.op < 16 ∧ g.lhs < baseCol + rOuts.1.length + j ∧ g.rhs < baseCol + rOuts.1.length + j) ∧
      rFinal.2 < baseCol + rOuts.1.length + rFinal.1.length := hresF
  -- Combine the 5 concatenated gate blocks cleanly via a small helper.
  have hconcat : ∀ (g1 g2 : List PureGate) (base : Nat),
      (∀ (j : Nat) (hj : j < g1.length),
        let g := g1[j]'hj; g.op < 16 ∧ g.lhs < base + j ∧ g.rhs < base + j) →
      (∀ (j : Nat) (hj : j < g2.length),
        let g := g2[j]'hj; g.op < 16 ∧ g.lhs < base + g1.length + j ∧ g.rhs < base + g1.length + j) →
      (∀ (j : Nat) (hj : j < (g1 ++ g2).length),
        let g := GetElem.getElem (g1 ++ g2) j hj; g.op < 16 ∧ g.lhs < base + j ∧ g.rhs < base + j) := by
    intro g1 g2 base h1 h2 j hj
    by_cases hj1 : j < g1.length
    · rw [List.getElem_append_left hj1]; exact h1 j hj1
    · rw [List.getElem_append_right (by omega)]
      have hj2 : j - g1.length < g2.length := by simp at hj; omega
      have ⟨hop, hl, hr⟩ := h2 (j - g1.length) hj2
      exact ⟨hop, by omega, by omega⟩
  have h12 := hconcat rRow.1 rBand.1 n hwfR hwfB
  have h123 := hconcat (rRow.1 ++ rBand.1) rCol.1 n h12
    (by simpa [List.length_append, Nat.add_assoc] using hwfC)
  have h1234 := hconcat (rRow.1 ++ rBand.1 ++ rCol.1) rOuts.1 n h123
    (by simpa [List.length_append, Nat.add_assoc, baseCol] using hwfO)
  have h12345 := hconcat (rRow.1 ++ rBand.1 ++ rCol.1 ++ rOuts.1) rFinal.1 n h1234
    (by simpa [List.length_append, Nat.add_assoc, baseCol] using hwfF)
  refine ⟨h12345, ?_⟩
  simp only [List.length_append]
  dsimp only [baseCol] at houtF
  omega

/-- Exact gate-count upper bound of `lupanovCircuit n k s T`. -/
theorem lupanovCircuit_size_le (n k s : Nat) (T : Word) (hs : 0 < s) :
    (lupanovCircuit n k s T).size ≤
      2 * 2 ^ k + ((2 ^ k + s - 1) / s) * 2 ^ s +
        (((2 ^ k + s - 1) / s) + 6) * 2 ^ (n - k) := by
  dsimp only [lupanovCircuit, PureCircuit.size]
  simp only [List.length_append]
  set rRow := buildMinterms 0 k n
  set bands := splitBands s rRow.2
  set rBand := buildAllBandOrs bands (n + rRow.1.length)
  set rCol := buildMinterms k (n - k) (n + rRow.1.length + rBand.1.length)
  set baseCol := n + rRow.1.length + rBand.1.length + rCol.1.length
  set rOuts := buildColumnOutputs k s T rBand.2 bands rCol.2 baseCol rCol.2.length
  set rFinal := buildOrChain rOuts.2 (baseCol + rOuts.1.length)
  have hR : rRow.1.length ≤ 2 * 2 ^ k := buildMinterms_gates_le 0 k n
  have hRlen : rRow.2.length = 2 ^ k := buildMinterms_wires_length 0 k n
  have hBlen : bands.length ≤ (2 ^ k + s - 1) / s := by
    have := splitBands_length_le s hs rRow.2; rwa [hRlen] at this
  have hB : rBand.1.length ≤ bands.length * 2 ^ s :=
    buildAllBandOrs_gates_le s bands (n + rRow.1.length) (splitBands_band_length_le s hs rRow.2)
  have hB' : rBand.1.length ≤ ((2 ^ k + s - 1) / s) * 2 ^ s :=
    le_trans hB (Nat.mul_le_mul_right _ hBlen)
  have hC : rCol.1.length ≤ 2 * 2 ^ (n - k) :=
    buildMinterms_gates_le k (n - k) (n + rRow.1.length + rBand.1.length)
  have hClen : rCol.2.length = 2 ^ (n - k) :=
    buildMinterms_wires_length k (n - k) (n + rRow.1.length + rBand.1.length)
  have hresO := buildColumnOutputs_gates_le k s T rBand.2 bands rCol.2 rCol.2.length baseCol
  have hO : rOuts.1.length ≤ 2 ^ (n - k) * (bands.length + 2) := by
    simpa [rOuts, hClen] using hresO.1
  have hOlen : rOuts.2.length = 2 ^ (n - k) := by
    simpa [rOuts, hClen] using hresO.2
  have hO' : rOuts.1.length ≤ 2 ^ (n - k) * ((2 ^ k + s - 1) / s + 2) :=
    le_trans hO (Nat.mul_le_mul_left _ (by omega))
  have hF : rFinal.1.length ≤ 2 ^ (n - k) + 1 := by
    have := buildOrChain_gates_le rOuts.2 (baseCol + rOuts.1.length)
    rwa [hOlen] at this
  have h2pos : 1 ≤ 2 ^ (n - k) := Nat.one_le_two_pow
  have hmul : (((2 ^ k + s - 1) / s) + 6) * 2 ^ (n - k) =
      2 ^ (n - k) * ((2 ^ k + s - 1) / s + 2) + 2 * 2 ^ (n - k) + 2 ^ (n - k) + 2 ^ (n - k) := by
    ring
  omega

private theorem splitBands_getElem_eq (s : Nat) (hs : 0 < s) :
    ∀ (xs : List Nat) (bi : Nat) (hbi : bi < (splitBands s xs).length),
      GetElem.getElem (splitBands s xs) bi hbi = (xs.drop (bi * s)).take s := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h m ih =>
      subst hlen
      intro bi hbi
      cases xs with
      | nil => simp [splitBands] at hbi
      | cons x xs' =>
          have hs0 : s ≠ 0 := by omega
          cases bi with
          | zero =>
              conv_lhs => unfold splitBands
              simp [hs0]
          | succ bi' =>
              have hdrop_lt : ((x :: xs').drop s).length < (x :: xs').length := by
                simp [List.length_drop]; omega
              have hbi' : bi' < (splitBands s ((x :: xs').drop s)).length := by
                unfold splitBands at hbi; simp only [hs0, ↓reduceDIte, List.length_cons] at hbi; omega
              have hstep : GetElem.getElem (splitBands s (x :: xs')) (bi' + 1) hbi =
                  GetElem.getElem (splitBands s ((x :: xs').drop s)) bi' hbi' := by
                conv_lhs => unfold splitBands
                simp [hs0]
              rw [hstep, ih _ hdrop_lt ((x :: xs').drop s) rfl bi' hbi', List.drop_drop]
              have heq : s + bi' * s = (bi' + 1) * s := by ring
              rw [heq]

private theorem buildColumnOutputs_eval (n k s : Nat) (T : Word)
    (bandTables : List (List Nat)) (bands : List (List Nat)) (colWires : List Nat)
    (hn : 0 < n) (hs : 0 < s) :
    ∀ (rem : Nat) (vals : Word),
      rem ≤ colWires.length → n ≤ vals.length →
      (∀ t ∈ bandTables, ∀ u ∈ t, u < vals.length) →
      (∀ w ∈ colWires, w < vals.length) →
      let r := buildColumnOutputs k s T bandTables bands colWires vals.length rem
      let out := evalPureGates r.1 vals
      (∀ i < vals.length, out.getD i false = vals.getD i false) ∧
      (∀ (j : Nat) (hj : j < rem),
        let colIdx := colWires.length - rem + j
        let bandWires := (List.range bands.length).map fun bi =>
          let rowStart := bi * s
          let blen := (bands.getD bi []).length
          let bits := (List.range blen).map fun m =>
            T.getD ((rowStart + m) * colWires.length + colIdx) false
          (bandTables.getD bi []).getD (bitsToMask bits) 0
        have hj' : j < r.2.length := by
          rw [(buildColumnOutputs_gates_le k s T bandTables bands colWires rem vals.length).2]; exact hj
        out.getD (r.2[j]'hj') false =
          (vals.getD (colWires.getD colIdx 0) false &&
            bandWires.any (fun w => vals.getD w false)))
  | 0, vals, _, _, _, _ => ⟨fun _ _ => rfl, fun j hj => by omega⟩
  | rem + 1, vals, hrem, hvn, hbt, hcw => by
      dsimp only [buildColumnOutputs]
      set colIdx := colWires.length - (rem + 1)
      set bandWires := (List.range bands.length).map fun bi =>
        let rowStart := bi * s
        let blen := (bands.getD bi []).length
        let bits := (List.range blen).map fun m =>
          T.getD ((rowStart + m) * colWires.length + colIdx) false
        (bandTables.getD bi []).getD (bitsToMask bits) 0
      have hbw_lt : ∀ w ∈ bandWires, w < vals.length := by
        intro w hw
        simp only [bandWires, List.mem_map, List.mem_range] at hw
        rcases hw with ⟨bi, _, rfl⟩
        by_cases hbi : bi < bandTables.length
        · have hget_t : bandTables.getD bi [] = bandTables[bi]'hbi := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi]
          rw [hget_t]
          set mask := bitsToMask ((List.range (bands.getD bi []).length).map fun m =>
            T.getD ((bi * s + m) * colWires.length + colIdx) false)
          by_cases hm : mask < (bandTables[bi]'hbi).length
          · have : (bandTables[bi]'hbi).getD mask 0 =
                GetElem.getElem (bandTables[bi]'hbi) mask hm := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
            rw [this]; exact hbt _ (List.getElem_mem hbi) _ (List.getElem_mem hm)
          · have : (bandTables[bi]'hbi).getD mask 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hm)]; rfl
            rw [this]; omega
        · have : bandTables.getD bi [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hbi)]; rfl
          rw [this]; simp; omega
      have hcol_lt : colWires.getD colIdx 0 < vals.length := by
        by_cases hc : colIdx < colWires.length
        · have : colWires.getD colIdx 0 = colWires[colIdx]'hc := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
          rw [this]; exact hcw _ (List.getElem_mem hc)
        · have : colWires.getD colIdx 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc)]; rfl
          rw [this]; omega
      set rOr := buildOrChain bandWires vals.length
      set vals1 := evalPureGates rOr.1 vals
      have hlen1 : vals1.length = vals.length + rOr.1.length := evalPureGates_length rOr.1 vals
      have hevOr := buildOrChain_eval n bandWires vals hn hvn hbw_lt
      set gAnd : PureGate := ⟨8, colWires.getD colIdx 0, rOr.2⟩
      set vals2 := evalPureGates [gAnd] vals1
      have hlen2 : vals2.length = vals.length + rOr.1.length + 1 := by
        simp [vals2, evalPureGates_length, hlen1]
      have hand_val : vals2.getD (vals.length + rOr.1.length) false =
          (vals.getD (colWires.getD colIdx 0) false && bandWires.any (fun w => vals.getD w false)) := by
        have hget := evalPureGates_getD_at_len gAnd vals1
        rw [hlen1] at hget
        rw [hget]
        dsimp only [gAnd]
        have hc1 : vals1.getD (colWires.getD colIdx 0) false = vals.getD (colWires.getD colIdx 0) false :=
          evalPureGates_getD_prefix rOr.1 vals hcol_lt
        rw [hc1, hevOr]
        cases vals.getD (colWires.getD colIdx 0) false <;>
          cases bandWires.any (fun w => vals.getD w false) <;> decide
      have hpref2 : ∀ i < vals.length, vals2.getD i false = vals.getD i false := by
        intro i hi
        have h1 : vals2.getD i false = vals1.getD i false :=
          evalPureGates_getD_prefix [gAnd] vals1 (by omega)
        have h2 : vals1.getD i false = vals.getD i false :=
          evalPureGates_getD_prefix rOr.1 vals hi
        rw [h1, h2]
      obtain ⟨hprefR, hevR⟩ := buildColumnOutputs_eval n k s T bandTables bands colWires hn hs
        rem vals2 (by omega) (by omega)
        (fun t ht u hu => by have := hbt t ht u hu; omega)
        (fun w hw => by have := hcw w hw; omega)
      rw [hlen2] at hprefR hevR
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · rw [evalPureGates_append, evalPureGates_append]
        change (evalPureGates _ vals2).getD i false = _
        rw [hprefR i (by omega), hpref2 i hi]
      · rw [evalPureGates_append, evalPureGates_append]
        cases j with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            change (evalPureGates _ vals2).getD (vals.length + rOr.1.length) false = _
            rw [hprefR (vals.length + rOr.1.length) (by omega), hand_val]
        | succ j' =>
            have hj' : j' < rem := by omega
            have hcol_eq : colWires.length - (rem + 1) + (j' + 1) = colWires.length - rem + j' := by
              omega
            simp only [List.getElem_cons_succ, hcol_eq]
            change (evalPureGates _ vals2).getD _ false = _
            rw [hevR j' hj']
            congr 1
            · exact hpref2 _ (by
                by_cases hc : colWires.length - rem + j' < colWires.length
                · have : colWires.getD (colWires.length - rem + j') 0 = colWires[colWires.length - rem + j']'hc := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
                  rw [this]; exact hcw _ (List.getElem_mem hc)
                · have : colWires.getD (colWires.length - rem + j') 0 = 0 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc)]; rfl
                  rw [this]; omega)
            · apply list_any_congr_mem
              intro w hw
              simp only [List.mem_map, List.mem_range] at hw
              rcases hw with ⟨bi, _, rfl⟩
              apply hpref2
              by_cases hbi : bi < bandTables.length
              · have hget_t : bandTables.getD bi [] = bandTables[bi]'hbi := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi]
                rw [hget_t]
                set mask := bitsToMask ((List.range (bands.getD bi []).length).map fun m =>
                  T.getD ((bi * s + m) * colWires.length + (colWires.length - rem + j')) false)
                by_cases hm : mask < (bandTables[bi]'hbi).length
                · have : (bandTables[bi]'hbi).getD mask 0 =
                      GetElem.getElem (bandTables[bi]'hbi) mask hm := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
                  rw [this]; exact hbt _ (List.getElem_mem hbi) _ (List.getElem_mem hm)
                · have : (bandTables[bi]'hbi).getD mask 0 = 0 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hm)]; rfl
                  rw [this]; omega
              · have : bandTables.getD bi [] = [] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hbi)]; rfl
                rw [this]; simp; omega

private theorem suffixBitsToNat_append (a b : Word) :
    suffixBitsToNat (a ++ b) = suffixBitsToNat a * 2 ^ b.length + suffixBitsToNat b := by
  induction a with
  | nil => simp [suffixBitsToNat]
  | cons x xs ih =>
      simp only [List.cons_append, suffixBitsToNat, List.length_append, ih, Nat.pow_add]
      cases x
      · simp
      · simp; ring

/-- Exact semantic correctness of `lupanovCircuit n k s T`: whenever `0 < n`, `k ≤ n`, `0 < s`,
and `T.length = 2 ^ n`, `(lupanovCircuit n k s T).truthTable = T`. -/
theorem lupanovCircuit_truthTable (n k s : Nat) (T : Word)
    (hn : 0 < n) (hk : k ≤ n) (hs : 0 < s) (hT : T.length = 2 ^ n) :
    (lupanovCircuit n k s T).truthTable = T := by
  apply List.ext_getElem
  · rw [PureCircuit.truthTable_length, hT]; rfl
  · intro i h1 h2
    simp only [lupanovCircuit, PureCircuit.truthTable, List.getElem_map,
      PureCircuit.eval, PureOut.eval, Bool.xor_false]
    have hi_w : i < (wordsOfLen n).length := by rw [wordsOfLen_length]; omega
    set z := GetElem.getElem (wordsOfLen n) i hi_w
    have hz_len : z.length = n := (mem_wordsOfLen_iff n z).mp (List.getElem_mem hi_w)
    have hz_idx : suffixBitsToNat z = i := suffixBitsToNat_wordsOfLen_getElem n i hi_w
    set rRow := buildMinterms 0 k n
    set bands := splitBands s rRow.2
    set rBand := buildAllBandOrs bands (n + rRow.1.length)
    set rCol := buildMinterms k (n - k) (n + rRow.1.length + rBand.1.length)
    set baseCol := n + rRow.1.length + rBand.1.length + rCol.1.length
    set rOuts := buildColumnOutputs k s T rBand.2 bands rCol.2 baseCol rCol.2.length
    set rFinal := buildOrChain rOuts.2 (baseCol + rOuts.1.length)
    set vRow := evalPureGates rRow.1 z
    set vBand := evalPureGates rBand.1 vRow
    set vCol := evalPureGates rCol.1 vBand
    set vOuts := evalPureGates rOuts.1 vCol
    have hlenR : vRow.length = n + rRow.1.length := by
      simp [vRow, evalPureGates_length, hz_len]
    have hlenB : vBand.length = n + rRow.1.length + rBand.1.length := by
      simp [vBand, evalPureGates_length, hlenR]
    have hlenC : vCol.length = baseCol := by
      simp [vCol, evalPureGates_length, hlenB, baseCol]
    have hlenO : vOuts.length = baseCol + rOuts.1.length := by
      simp [vOuts, evalPureGates_length, hlenC]
    have hRowLen : rRow.2.length = 2 ^ k := buildMinterms_wires_length 0 k n
    have hColLen : rCol.2.length = 2 ^ (n - k) :=
      buildMinterms_wires_length k (n - k) (n + rRow.1.length + rBand.1.length)
    obtain ⟨_, hmemR⟩ := buildMinterms_wf n 0 k n hn (by omega) (le_refl n)
    have hbands_lt : ∀ b ∈ bands, ∀ w ∈ b, w < vRow.length := fun b hb w hw => by
      have hfl : w ∈ bands.flatten := List.mem_flatten.mpr ⟨b, hb, hw⟩
      rw [splitBands_flatten s hs rRow.2] at hfl
      rw [hlenR]; exact hmemR w hfl
    have hresB := buildAllBandOrs_wf n bands (n + rRow.1.length) hn (by omega)
      (fun b hb w hw => by rw [← hlenR]; exact hbands_lt b hb w hw)
    obtain ⟨_, hBlen_eq, htabB⟩ :
        (∀ (j : Nat) (hj : j < rBand.1.length),
          let g := rBand.1[j]'hj
          g.op < 16 ∧ g.lhs < n + rRow.1.length + j ∧ g.rhs < n + rRow.1.length + j) ∧
        rBand.2.length = bands.length ∧
        (∀ (i : Nat) (hi : i < rBand.2.length) (hiB : i < bands.length),
          (rBand.2[i]'hi).length = 2 ^ (bands[i]'hiB).length ∧
          ∀ u ∈ rBand.2[i]'hi, u < n + rRow.1.length + rBand.1.length) := hresB
    obtain ⟨_, hmemC⟩ := buildMinterms_wf n k (n - k) (n + rRow.1.length + rBand.1.length)
      hn (by omega) (by omega)
    have hbt_lt : ∀ t ∈ rBand.2, ∀ u ∈ t, u < vCol.length := fun t ht u hu => by
      obtain ⟨bi, hbi, rfl⟩ := List.getElem_of_mem ht
      have := (htabB bi hbi (by omega)).2 u hu; omega
    have hcw_lt : ∀ w ∈ rCol.2, w < vCol.length := fun w hw => by rw [hlenC]; exact hmemC w hw
    obtain ⟨_, hmemO⟩ := buildColumnOutputs_wf n k s T rBand.2 bands rCol.2 hn
      rCol.2.length baseCol (by omega)
      (fun t ht u hu => by rw [← hlenC]; exact hbt_lt t ht u hu)
      (fun w hw => by rw [← hlenC]; exact hcw_lt w hw)
    -- Step 1: evaluate final OR chain over `rOuts.2`
    rw [evalPureGates_append, evalPureGates_append, evalPureGates_append, evalPureGates_append]
    change (evalPureGates rFinal.1 vOuts).getD rFinal.2 false = T[i]'h2
    have hfin := buildOrChain_eval n rOuts.2 vOuts hn (by omega)
      (fun w hw => by rw [hlenO]; exact hmemO w hw)
    rw [hlenO] at hfin
    rw [hfin]
    -- Decompose `i = r₀ * 2^(n-k) + c₀` from `z = z.take k ++ z.drop k`
    set r0 := suffixBitsToNat (z.take k)
    set c0 := suffixBitsToNat (z.drop k)
    have hz_split : z = z.take k ++ z.drop k := (List.take_append_drop k z).symm
    have hdrop_len : (z.drop k).length = n - k := by simp [hz_len]
    have htake_len : (z.take k).length = k := by simp [hz_len, hk]
    have hr0_lt : r0 < 2 ^ k := by simpa [htake_len] using suffixBitsToNat_lt (z.take k)
    have hc0_lt : c0 < 2 ^ (n - k) := by simpa [hdrop_len] using suffixBitsToNat_lt (z.drop k)
    have hi_decomp : i = r0 * 2 ^ (n - k) + c0 := by
      have := suffixBitsToNat_append (z.take k) (z.drop k)
      rw [← hz_split, hz_idx, hdrop_len] at this
      exact this
    -- Step 2: evaluate row and column minterms
    have hevRow := buildMinterms_eval n 0 k z hn (by omega) (by omega)
    simp only [hz_len, Nat.zero_add, List.drop_zero] at hevRow
    have hvBand_take : vBand.take n = z := by
      apply List.ext_getElem
      · simp [List.length_take, hz_len]; omega
      · intro idx ha hb
        have hlt : idx < z.length := hb
        have h1 : vBand.getD idx false = vRow.getD idx false :=
          evalPureGates_getD_prefix rBand.1 vRow (by omega)
        have h2' : vRow.getD idx false = z.getD idx false :=
          evalPureGates_getD_prefix rRow.1 z hlt
        rw [List.getElem_take]
        have hget : vBand.getD idx false = z.getD idx false := by rw [h1, h2']
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hget
        exact hget
    have hevCol := buildMinterms_eval n k (n - k) vBand hn (by omega) (by omega)
    simp only [hlenB, show k + (n - k) = n from by omega, hvBand_take] at hevCol
    have hvCol_col : ∀ (c : Nat) (hc : c < rCol.2.length),
        vCol.getD (rCol.2[c]'hc) false = decide (c0 = c) := hevCol
    -- Step 3: evaluate band OR-tables on `vCol`
    have hevBand := buildAllBandOrs_eval n bands vRow hn (by omega) hbands_lt
    simp only [hlenR] at hevBand
    -- Step 4: evaluate `rOuts` on `vCol`
    obtain ⟨_, hevOuts⟩ := buildColumnOutputs_eval n k s T rBand.2 bands rCol.2 hn hs
      rCol.2.length vCol (le_refl _) (by omega) hbt_lt hcw_lt
    simp only [hlenC, Nat.sub_self, Nat.zero_add] at hevOuts
    have hOlen : rOuts.2.length = rCol.2.length :=
      (buildColumnOutputs_gates_le k s T rBand.2 bands rCol.2 rCol.2.length baseCol).2
    -- Only column `c0` fires in `rOuts.2.any`!
    have hany_eq : rOuts.2.any (fun w => vOuts.getD w false) =
        vOuts.getD (rOuts.2[c0]'(by omega)) false := by
      rw [Bool.eq_iff_iff, List.any_eq_true]
      constructor
      · rintro ⟨w, hw, htrue⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        have hj' : j < rCol.2.length := by omega
        have hev := hevOuts j hj'
        rw [hev, Bool.and_eq_true] at htrue
        have hcol_get : rCol.2.getD j 0 = rCol.2[j]'hj' := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
        rw [hcol_get, hvCol_col j hj', decide_eq_true_eq] at htrue
        rcases htrue with ⟨heq_c, hband⟩
        subst heq_c
        rw [hev, Bool.and_eq_true]
        exact ⟨by rw [hcol_get, hvCol_col c0 hj']; simp, hband⟩
      · intro htrue
        exact ⟨rOuts.2[c0]'(by omega), List.getElem_mem (by omega), htrue⟩
    rw [hany_eq, hevOuts c0 (by omega)]
    have hc0_get : rCol.2.getD c0 0 = rCol.2[c0]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c0 < rCol.2.length)]
    rw [hc0_get, hvCol_col c0 (by omega)]
    simp only [decide_true, Bool.true_and]
    -- Now evaluate the band-OR lookup for column `c0`: band `bi0 = r0 / s`, offset `off = r0 % s`!
    set bi0 := r0 / s
    set off := r0 % s
    have hbi0_lt : bi0 < bands.length := by
      by_contra hge
      have hle : bands.length ≤ bi0 := Nat.le_of_not_lt hge
      have hfl_len : bands.flatten.length = 2 ^ k := by
        rw [splitBands_flatten s hs rRow.2, hRowLen]
      have hsum_le : bands.flatten.length ≤ bands.length * s := by
        have haux : ∀ (bs : List (List Nat)), (∀ b ∈ bs, b.length ≤ s) →
            bs.flatten.length ≤ bs.length * s := by
          intro bs hbs
          induction bs with
          | nil => simp
          | cons b bs' ihb =>
              simp only [List.flatten_cons, List.length_append, List.length_cons]
              have h1 := hbs b (List.mem_cons_self ..)
              have h2 := ihb (fun x hx => hbs x (List.mem_cons_of_mem b hx))
              have hmul : (bs'.length + 1) * s = bs'.length * s + s := by ring
              omega
        exact haux bands (splitBands_band_length_le s hs rRow.2)
      have hbi_mul : bands.length * s ≤ bi0 * s := Nat.mul_le_mul_right s hle
      have hdiv_le : bi0 * s ≤ r0 := Nat.div_mul_le_self r0 s
      omega
    -- Helper evaluating any band `bi < bands.length` on `vCol`
    have hband_eval : ∀ (bi : Nat) (hbi : bi < bands.length),
        let blen := (bands.getD bi []).length
        let bits := (List.range blen).map fun m =>
          T.getD ((bi * s + m) * rCol.2.length + c0) false
        vCol.getD ((rBand.2.getD bi []).getD (bitsToMask bits) 0) false =
          (decide (bi = bi0) && T.getD i false) := by
      intro bi hbi blen bits
      have hbi_rB : bi < rBand.2.length := by omega
      have hget_b : bands.getD bi [] = bands[bi]'hbi := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi]
      have hget_t : rBand.2.getD bi [] = rBand.2[bi]'hbi_rB := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi_rB]
      have hbl : bits.length = (bands[bi]'hbi).length := by
        simp only [bits, blen, hget_b, List.length_map, List.length_range]
      have hmask_lt : bitsToMask bits < 2 ^ (bands[bi]'hbi).length := by
        rw [← hbl]; exact bitsToMask_lt bits
      have hmask_lt' : bitsToMask bits < (rBand.2[bi]'hbi_rB).length := by
        have := (htabB bi hbi_rB hbi).1; omega
      have hget_u : (rBand.2[bi]'hbi_rB).getD (bitsToMask bits) 0 =
          GetElem.getElem (rBand.2[bi]'hbi_rB) (bitsToMask bits) hmask_lt' := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmask_lt']
      rw [hget_t, hget_u]
      have hu_lt : GetElem.getElem (rBand.2[bi]'hbi_rB) (bitsToMask bits) hmask_lt' < vBand.length := by
        rw [hlenB]; exact (htabB bi hbi_rB hbi).2 _ (List.getElem_mem hmask_lt')
      rw [evalPureGates_getD_prefix rCol.1 vBand hu_lt]
      have hbe := hevBand bi hbi hbi_rB (bitsToMask bits) hmask_lt hmask_lt'
      rw [hbe, subsetOrVal_bitsToMask vRow (bands[bi]'hbi) bits hbl.symm]
      have hband_eq : bands[bi]'hbi = (rRow.2.drop (bi * s)).take s :=
        splitBands_getElem_eq s hs rRow.2 bi hbi
      have hblen_eq : (bands[bi]'hbi).length = min s (2 ^ k - bi * s) := by
        rw [hband_eq, List.length_take, List.length_drop, hRowLen]
      rw [Bool.eq_iff_iff, List.any_eq_true]
      constructor
      · rintro ⟨x, hx, hxid⟩
        simp only [id_eq] at hxid; subst hxid
        obtain ⟨m, hm, hgetm⟩ := List.getElem_of_mem hx
        rw [List.getElem_zipWith] at hgetm
        have hm_b : m < (bands[bi]'hbi).length := by
          have : (List.zipWith (fun b w => b && vRow.getD w false) bits (bands[bi]'hbi)).length =
              (bands[bi]'hbi).length := by simp [hbl]
          omega
        have hm_r : bi * s + m < rRow.2.length := by rw [hRowLen]; omega
        have hwire_eq : GetElem.getElem (bands[bi]'hbi) m hm_b = rRow.2[bi * s + m]'hm_r := by
          have : GetElem.getElem ((rRow.2.drop (bi * s)).take s) m (by rw [← hband_eq]; exact hm_b) =
              rRow.2[bi * s + m]'hm_r := by
            rw [List.getElem_take, List.getElem_drop]
          simp only [hband_eq, this]
        have hm_bits : m < bits.length := by omega
        have hbit_eq : bits[m]'hm_bits = T.getD ((bi * s + m) * rCol.2.length + c0) false := by
          simp [bits]
        rw [hbit_eq, hwire_eq, hevRow (bi * s + m) hm_r] at hgetm
        have hpair := Bool.and_eq_true_iff.mp hgetm
        have hr0_eq : r0 = bi * s + m := (decide_eq_true_eq.mp hpair.2)
        have hms : m < s := by omega
        have hbi_eq : bi = bi0 := by
          dsimp only [bi0]; rw [hr0_eq, Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hms]
          omega
        rw [Bool.and_eq_true]
        refine ⟨by simp [hbi_eq], ?_⟩
        rw [hColLen, ← hr0_eq, ← hi_decomp] at hpair
        exact hpair.1
      · intro htr
        rw [Bool.and_eq_true, decide_eq_true_eq] at htr
        rcases htr with ⟨rfl, hTi⟩
        have hoff_lt : off < (bands[bi0]'hbi0_lt).length := by
          have h1 : off < s := Nat.mod_lt r0 hs
          have h2 : bi0 * s + off = r0 := by
            have := Nat.div_add_mod r0 s; rw [Nat.mul_comm]; exact this
          omega
        have hzip_len : (List.zipWith (fun b w => b && vRow.getD w false) bits (bands[bi0]'hbi0_lt)).length =
            (bands[bi0]'hbi0_lt).length := by simp [hbl]
        refine ⟨GetElem.getElem
            (List.zipWith (fun b w => b && vRow.getD w false) bits (bands[bi0]'hbi0_lt)) off (by omega),
          List.getElem_mem (by omega), ?_⟩
        rw [id_eq, List.getElem_zipWith]
        have hdivmod : bi0 * s + off = r0 := by
          have := Nat.div_add_mod r0 s; rw [Nat.mul_comm]; exact this
        have hr0_r : r0 < rRow.2.length := by rw [hRowLen]; exact hr0_lt
        have hwire_eq : GetElem.getElem (bands[bi0]'hbi0_lt) off hoff_lt = rRow.2[r0]'hr0_r := by
          have : GetElem.getElem ((rRow.2.drop (bi0 * s)).take s) off (by rw [← hband_eq]; exact hoff_lt) =
              rRow.2[bi0 * s + off]'(by rw [hdivmod]; exact hr0_r) := by
            rw [List.getElem_take, List.getElem_drop]
          simp only [hband_eq, hdivmod, this]
        have hoff_bits : off < bits.length := by omega
        have hbit_eq : bits[off]'hoff_bits = T.getD (r0 * rCol.2.length + c0) false := by
          simp [bits, hdivmod]
        rw [hbit_eq, hwire_eq, hevRow r0 hr0_r, hColLen, ← hi_decomp, hTi]
        simp [r0]
    -- Evaluate `bandWires.any` using `hband_eval`
    rw [Bool.eq_iff_iff, List.any_eq_true]
    have hTget : T.getD i false = T[i]'h2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    rw [← hTget]
    constructor
    · rintro ⟨w, hw, htrue⟩
      simp only [List.mem_map, List.mem_range] at hw
      rcases hw with ⟨bi, hbi, rfl⟩
      rw [hband_eval bi hbi, Bool.and_eq_true] at htrue
      exact htrue.2
    · intro htrue
      refine ⟨_, List.mem_map.mpr ⟨bi0, List.mem_range.mpr hbi0_lt, rfl⟩, ?_⟩
      rw [hband_eval bi0 hbi0_lt]
      simp only [decide_true, Bool.true_and]
      exact htrue

private theorem exists_pow2_dominates_log (A : Nat) :
    ∃ N₀ : Nat, 16 ≤ N₀ ∧ ∀ n ≥ N₀, A * (Nat.log 2 n + 1) ^ 4 ≤ n := by
  obtain ⟨M, hM⟩ := exists_const_poly_le_two_pow (A * 16) 4
  refine ⟨max 16 (2 ^ M), le_max_left _ _, fun n hn => ?_⟩
  have h16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have h2M : 2 ^ M ≤ n := le_trans (le_max_right _ _) hn
  set L := Nat.log 2 n
  have hML : M ≤ L := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h2M
  have hL_pow : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h1 := hM L hML
  have h2 : A * (L + 1) ^ 4 ≤ A * 16 * (L + 1) ^ 4 := by
    have : A ≤ A * 16 := Nat.le_mul_of_pos_right A (by decide)
    exact Nat.mul_le_mul_right _ this
  exact le_trans h2 (le_trans h1 hL_pow)

/-- **Lupanov (1958) Universal Circuit Asymptotic Upper Bound:** for every `m ≥ 1` (encoding
`ε = 1 / m`), there exists an explicit threshold `N₀` such that for every `n ≥ N₀`, EVERY `2^n`-bit
truth table `T` is computed by a well-formed `PureCircuit` of size `≤ ((m + 1) * 2 ^ n) / (m * n)`. -/
theorem lupanov_universal_asymptotic_upper_bound (m : Nat) (hm : 1 ≤ m) :
    ∃ N₀ : Nat, 16 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ T : Word, T.length = 2 ^ n →
      IsCircuitSizeAtMost n (((m + 1) * 2 ^ n) / (m * n)) T := by
  obtain ⟨N₀, hN₀16, hN₀⟩ := exists_pow2_dominates_log (64 * (m + 1))
  refine ⟨max N₀ (128 * (m + 1)), le_trans hN₀16 (le_max_left _ _), fun n hn T hT => ?_⟩
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 16 ≤ n := le_trans hN₀16 hnN
  have hn128 : 128 * (m + 1) ≤ n := le_trans (le_max_right _ _) hn
  set L := Nat.log 2 n + 1
  have hdom : 64 * (m + 1) * L ^ 4 ≤ n := hN₀ n hnN
  have hL_pos : 1 ≤ L := by omega
  have hL_le_L4 : L ≤ L ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) L
  have hL2_le_L4 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right hL_pos (by decide)
  have hn_lt_2L : n < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) n
  have h2L_le_2n : 2 ^ L ≤ 2 * n := by
    have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    dsimp only [L]; rw [Nat.pow_succ, Nat.mul_comm]; omega
  set k := 3 * L
  set s := n - 6 * L
  have h6L_lt : 6 * L < n := by nlinarith
  have hk_lt : k < n := by dsimp only [k]; omega
  have hs_pos : 0 < s := by dsimp only [s]; omega
  refine ⟨lupanovCircuit n k s T, lupanovCircuit_wellFormed n k s T (by omega) (by omega), rfl, ?_,
    lupanovCircuit_truthTable n k s T (by omega) (by omega) hs_pos hT⟩
  have hsz := lupanovCircuit_size_le n k s T hs_pos
  refine le_trans hsz ?_
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos hm (by omega))]
  -- Show `(m * n) * (2 * 2^k + ((2^k + s - 1)/s) * 2^s + (((2^k + s - 1)/s) + 4) * 2^(n - k)) ≤ (m + 1) * 2^n`
  have hq_le : (2 ^ k + s - 1) / s ≤ 2 ^ k / s + 1 := by
    have h1 : 2 ^ k + s - 1 ≤ 2 ^ k + s := by omega
    calc (2 ^ k + s - 1) / s ≤ (2 ^ k + s) / s := Nat.div_le_div_right h1
      _ = 2 ^ k / s + 1 := Nat.add_div_right (2 ^ k) hs_pos
  have h2k_le : 2 ^ k ≤ 8 * n ^ 3 := by
    calc 2 ^ k = (2 ^ L) ^ 3 := by dsimp only [k]; rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left h2L_le_2n 3
      _ = 8 * n ^ 3 := by ring
  have h2k_ge : n ^ 3 ≤ 2 ^ k := by
    calc n ^ 3 ≤ (2 ^ L) ^ 3 := Nat.pow_le_pow_left (Nat.le_of_lt hn_lt_2L) 3
      _ = 2 ^ k := by dsimp only [k]; rw [← Nat.pow_mul, Nat.mul_comm]
  have h2nk_mul : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have h2s_mul : 2 ^ s * 2 ^ (6 * L) = 2 ^ n := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have h2_6L : n ^ 6 ≤ 2 ^ (6 * L) := by
    calc n ^ 6 ≤ (2 ^ L) ^ 6 := Nat.pow_le_pow_left (Nat.le_of_lt hn_lt_2L) 6
      _ = 2 ^ (6 * L) := by rw [← Nat.pow_mul, Nat.mul_comm]
  -- Bound each of the 4 additive terms against `2 ^ n`:
  -- Term A: `(m * n) * ((2^k / s) * 2^(n - k)) ≤ m * 2^n + 2^n / 4` (from `n / s ≤ 1 + 1 / (8m)`)
  have hterm_main : (m * n) * ((2 ^ k / s) * 2 ^ (n - k)) * 4 ≤ (4 * m + 1) * 2 ^ n := by
    have hmul_div : (2 ^ k / s) * s ≤ 2 ^ k := Nat.div_mul_le_self _ _
    have hratio : 4 * m * n ≤ (4 * m + 1) * s := by
      have hs_eq : s = n - 6 * L := rfl
      have h24 : 24 * m * L + 6 * L ≤ n := by
        have h1 : 24 * m + 6 ≤ 64 * (m + 1) := by omega
        have h2 := Nat.mul_le_mul_right L h1
        have h3 := Nat.mul_le_mul_left (64 * (m + 1)) hL_le_L4
        have hr : (24 * m + 6) * L = 24 * m * L + 6 * L := by ring
        omega
      have hmul_s : (4 * m + 1) * s + (4 * m + 1) * (6 * L) = (4 * m + 1) * n := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have heq1 : (4 * m + 1) * (6 * L) = 24 * m * L + 6 * L := by ring
      have heq2 : (4 * m + 1) * n = 4 * m * n + n := by ring
      omega
    have h1 : (m * n) * ((2 ^ k / s) * 2 ^ (n - k)) * 4 * s =
        (4 * m * n) * ((2 ^ k / s) * s) * 2 ^ (n - k) := by ring
    have h2 : (4 * m * n) * ((2 ^ k / s) * s) * 2 ^ (n - k) ≤
        ((4 * m + 1) * s) * 2 ^ k * 2 ^ (n - k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hratio hmul_div)
    have h3 : ((4 * m + 1) * s) * 2 ^ k * 2 ^ (n - k) = ((4 * m + 1) * 2 ^ n) * s := by
      calc ((4 * m + 1) * s) * 2 ^ k * 2 ^ (n - k)
          = (4 * m + 1) * (2 ^ k * 2 ^ (n - k)) * s := by ring
        _ = ((4 * m + 1) * 2 ^ n) * s := by rw [h2nk_mul]
    rw [h3] at h2
    rw [← h1] at h2
    exact Nat.le_of_mul_le_mul_right h2 hs_pos
  -- Term B: `(m * n) * (7 * 2^(n - k)) * 4 ≤ 2^n` (since `28 * m * n ≤ n^3 ≤ 2^k`)
  have hterm_col : (m * n) * (7 * 2 ^ (n - k)) * 4 ≤ 2 ^ n := by
    have h28 : 28 * m * n ≤ 2 ^ k := by
      have h1 : 28 * m ≤ n := by omega
      have h2 : 28 * m * n ≤ n * n := Nat.mul_le_mul_right n h1
      have h3 : n * n ≤ n ^ 3 := by
        have : n ^ 3 = n * n * n := by ring
        rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans h2 (le_trans h3 h2k_ge)
    calc (m * n) * (7 * 2 ^ (n - k)) * 4
        = (28 * m * n) * 2 ^ (n - k) := by ring
      _ ≤ 2 ^ k * 2 ^ (n - k) := Nat.mul_le_mul_right _ h28
      _ = 2 ^ n := h2nk_mul
  -- Term C: `(m * n) * (((2^k / s) + 1) * 2^s) * 4 ≤ 2^n` (since `4 * m * n * (8 * n^3 + 1) ≤ n^6 ≤ 2^(6*L)`)
  have hterm_band : (m * n) * ((2 ^ k / s + 1) * 2 ^ s) * 4 ≤ 2 ^ n := by
    have hq_2k : 2 ^ k / s + 1 ≤ 9 * n ^ 3 := by
      have h1 : 2 ^ k / s ≤ 2 ^ k := Nat.div_le_self _ _
      have h2 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
      omega
    have hcoeff : 4 * m * n * (9 * n ^ 3) ≤ 2 ^ (6 * L) := by
      have h1 : 36 * m ≤ n := by omega
      have h2 : 36 * m * n ^ 4 ≤ n * n ^ 4 := Nat.mul_le_mul_right (n ^ 4) h1
      have h3 : n * n ^ 4 ≤ n ^ 6 := by
        have : n ^ 6 = n * n ^ 4 * n := by ring
        rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
      have heq : 4 * m * n * (9 * n ^ 3) = 36 * m * n ^ 4 := by ring
      rw [heq]
      exact le_trans h2 (le_trans h3 h2_6L)
    calc (m * n) * ((2 ^ k / s + 1) * 2 ^ s) * 4
        = (4 * m * n * (2 ^ k / s + 1)) * 2 ^ s := by ring
      _ ≤ (4 * m * n * (9 * n ^ 3)) * 2 ^ s :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq_2k)
      _ ≤ 2 ^ (6 * L) * 2 ^ s := Nat.mul_le_mul_right _ hcoeff
      _ = 2 ^ n := by rw [Nat.mul_comm, h2s_mul]
  -- Term D: `(m * n) * (2 * 2^k) * 4 ≤ 2^n` (since `64 * m * n^4 ≤ n^6 ≤ 2^(6*L) ≤ 2^n`)
  have hterm_row : (m * n) * (2 * 2 ^ k) * 4 ≤ 2 ^ n := by
    have h1 : 64 * m ≤ n := by omega
    have h2 : 64 * m * n ^ 4 ≤ n * n ^ 4 := Nat.mul_le_mul_right (n ^ 4) h1
    have h3 : n * n ^ 4 ≤ n ^ 6 := by
      have : n ^ 6 = n * n ^ 4 * n := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h4 : 2 ^ (6 * L) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    calc (m * n) * (2 * 2 ^ k) * 4
        = 8 * m * n * 2 ^ k := by ring
      _ ≤ 8 * m * n * (8 * n ^ 3) := Nat.mul_le_mul_left _ h2k_le
      _ = 64 * m * n ^ 4 := by ring
      _ ≤ 2 ^ n := le_trans h2 (le_trans h3 (le_trans h2_6L h4))
  -- Combine Terms A–D (`4 * LHS ≤ (4 * m + 4) * 2^n = 4 * ((m + 1) * 2^n)`)
  have h4lhs : (2 * 2 ^ k + ((2 ^ k + s - 1) / s) * 2 ^ s +
      (((2 ^ k + s - 1) / s) + 6) * 2 ^ (n - k)) * (m * n) * 4 ≤
      ((m + 1) * 2 ^ n) * 4 := by
    have hmono1 : ((2 ^ k + s - 1) / s) * 2 ^ s ≤ (2 ^ k / s + 1) * 2 ^ s :=
      Nat.mul_le_mul_right _ hq_le
    have hmono2 : (((2 ^ k + s - 1) / s) + 6) * 2 ^ (n - k) ≤
        (2 ^ k / s) * 2 ^ (n - k) + 7 * 2 ^ (n - k) := by
      have h1 := Nat.mul_le_mul_right (2 ^ (n - k)) (by omega : (2 ^ k + s - 1) / s + 6 ≤ 2 ^ k / s + 7)
      have h2 : (2 ^ k / s + 7) * 2 ^ (n - k) = (2 ^ k / s) * 2 ^ (n - k) + 7 * 2 ^ (n - k) := by ring
      omega
    have hsum : (2 * 2 ^ k + ((2 ^ k + s - 1) / s) * 2 ^ s +
        (((2 ^ k + s - 1) / s) + 6) * 2 ^ (n - k)) * (m * n) * 4 ≤
        (m * n) * (2 * 2 ^ k) * 4 + (m * n) * ((2 ^ k / s + 1) * 2 ^ s) * 4 +
        (m * n) * ((2 ^ k / s) * 2 ^ (n - k)) * 4 + (m * n) * (7 * 2 ^ (n - k)) * 4 := by
      have hl := Nat.mul_le_mul_right (m * n * 4)
        (show 2 * 2 ^ k + ((2 ^ k + s - 1) / s) * 2 ^ s + (((2 ^ k + s - 1) / s) + 6) * 2 ^ (n - k) ≤
          2 * 2 ^ k + (2 ^ k / s + 1) * 2 ^ s + ((2 ^ k / s) * 2 ^ (n - k) + 7 * 2 ^ (n - k)) by omega)
      have heq1 : (2 * 2 ^ k + ((2 ^ k + s - 1) / s) * 2 ^ s +
          (((2 ^ k + s - 1) / s) + 6) * 2 ^ (n - k)) * (m * n * 4) =
          (2 * 2 ^ k + ((2 ^ k + s - 1) / s) * 2 ^ s +
          (((2 ^ k + s - 1) / s) + 6) * 2 ^ (n - k)) * (m * n) * 4 := by ring
      have heq2 : (2 * 2 ^ k + (2 ^ k / s + 1) * 2 ^ s +
          ((2 ^ k / s) * 2 ^ (n - k) + 7 * 2 ^ (n - k))) * (m * n * 4) =
          (m * n) * (2 * 2 ^ k) * 4 + (m * n) * ((2 ^ k / s + 1) * 2 ^ s) * 4 +
          (m * n) * ((2 ^ k / s) * 2 ^ (n - k)) * 4 + (m * n) * (7 * 2 ^ (n - k)) * 4 := by ring
      rw [← heq1, ← heq2]; exact hl
    have hrhs : ((m + 1) * 2 ^ n) * 4 = 2 ^ n + 2 ^ n + (4 * m + 1) * 2 ^ n + 2 ^ n := by ring
    omega
  exact Nat.le_of_mul_le_mul_right h4lhs (by decide)

/-- **Flagship Theorem 3 (Lutz 1992 — Exact Quantitative Critical Threshold `Θ(2 ^ n / n)`
Dichotomy):** Below `1 / 4 · 2 ^ n / n`, `i.o.-SIZE` has `pspace`-measure ZERO and `a.e.-hard`
has `pspace`-measure ONE in `ESPACE`; above `((m + 1) / m) · 2 ^ n / n` (for every `m ≥ 1`),
Lupanov's universal circuit covers ALL `2 ^ (2 ^ n)` truth tables asymptotically, and at universal
size `2 ^ (n + 2)` every truth table at EVERY `n` is covered (`SizeClass = Set.univ`, measure ONE). -/
theorem lutz92_lupanov_critical_threshold :
    (∀ {p q : Nat}, 0 < q → 4 * p ≤ q →
      HasPSPACEMeasureZero (IOSizeClass (fun n => (p * 2 ^ n) / (q * n))) ∧
      HasPSPACEMeasureOneIn InESPACE (AEHardClass (fun n => (p * 2 ^ n) / (q * n)))) ∧
    (∀ m : Nat, 1 ≤ m → ∃ N₀ : Nat, 16 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ T : Word, T.length = 2 ^ n →
      IsCircuitSizeAtMost n (((m + 1) * 2 ^ n) / (m * n)) T) ∧
    (SizeClass (fun n => 2 ^ (n + 2)) = Set.univ ∧
      HasPSPACEMeasureOne (SizeClass (fun n => 2 ^ (n + 2)))) :=
  ⟨fun hq hpq =>
      ⟨hasPSPACEMeasureZero_ioSize_quarterRatio hq hpq,
       hasPSPACEMeasureOneIn_espace_aeHard hq hpq⟩,
   lupanov_universal_asymptotic_upper_bound,
   ⟨sizeClass_universal_eq_univ, hasPSPACEMeasureOne_sizeClass_universal⟩⟩

end PNP.Lutz92ExplicitAEWitnessCore

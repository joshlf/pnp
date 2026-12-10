/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0DepthHierarchyHRST17Atlas
import PNP.AC0ParityLowerBound
import PNP.AlgebrizationBarrier
import PNP.FMT21FormulaBalanceAndFixingCore
import PNP.FMT21HidingProjectionBase
import PNP.FMT21HidingProjectionShrinkageCore
import PNP.GrandBarrierSynthesis
import PNP.Hastad98FormulaShrinkCore
import PNP.KRWBlockCompositionCore
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability

/-!
# Filmus–Meir–Tal (2021) Near-Cubic Formula Lower Bound for `AC⁰` (`PNP.FMT21AC0CubicFormulaLBTheorem`)

This module formalizes the flagship results of Yuval Filmus, Or Meir, and Avishay Tal,
*Shrinkage Under Random Projections, and Cubic Formula Lower Bounds for AC0*, ITCS 2021
(https://doi.org/10.4230/LIPIcs.ITCS.2021.89 - https://eccc.weizmann.ac.il/report/2020/180/):

1. **Block-Composition Shrinkage (`Section 1`, `§4.1`, `§7.1`):**
   - `fmt21_thm7_1_remark4_9_krw_advS` (`Remark 4.9`, `m⁻²` sharp dependence) and
     `fmt21_thm7_1_krw_advS` (`Theorem 7.1`, `m⁻⁴` form).
   - `fmt21_cor7_2_krw_near_tight`, `fmt21_cor7_3_krw_khrHInf`, and `fmt21_cor7_5_krw_khr`.
2. **Depth-Bounded Alternating Formulas, Pure `AC⁰` Compilation, and `Surj` (`Section 2`, `§7.2`):**
   - `AltFormula` compiled to live pure `AC0Circuit` via `AltFormula.toAC0Circuit` with verified
     well-formedness, `mod3`-freedom, exact gate count, depth preservation, and evaluation.
   - Totalized binary `surjBin s ℓ` agreeing with `surjAlpha s` on encoded tuples, depth-3
     positive/negative formulas (`surjPosAltFormula`, `surjNegAltFormula`), finite `s = 1`
     decidability check (`fmt21_s1_surj_witness`), and `fmt21_lemma7_7_surj_khrHInf`
     (`2 * (s + 1)² ≤ khrHInf (surjAlpha s) ≤ advS (surjBin s ℓ)`).
3. **`Theorem 7.6` Depth-5 `AC⁰` Cubic Formula Lower Bound, `Remark 7.8`, and `Theorem 7.9`
   (`Section 3`, `§7.2–7.3`):**
   - Explicit pure `AC0Circuit` (`andreevSurjAC0Circuit k`) of depth `≤ 5` (`[FMT21-E4]` —
     accounting for the `OR_γ` layer needed on `y_i = false` selector branches) and gate count
     `≤ 5 · 2^(3k)` (`C.gates.length · (log₂ N)³ ≤ 40 · N³`), alongside
     `fmt21_thm7_6_explicit_lb` and `fmt21_thm7_6_ac0_cubic_formula_lb` proving
     `L*(andreevSurjSpec k) ≥ Ω(N^{3 - ε})` for all `ε > 0`.
   - `fmt21_remark7_8_cubic_ceiling` (`Adv_s ≤ n²` cubic ceiling) and
     `fmt21_thm7_9_general_andreev` (general `g`-based Andreev upper and lower bounds).
4. **Complexity Barrier Syntheses (`Section 4`):**
   - Peano-free syntheses (`fmt21_cubic_lb_three_barriers_synthesis`,
     `fmt21_cubic_lb_natural_proofs_and_witnessing_synthesis`) and the isolated
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` capstone
     (`fmt21_cubic_lb_grand_barrier_synthesis`).
-/

namespace PNP.FMT21AC0CubicFormulaLBTheorem

open PNP.FiniteSearch (Assignment)
open PNP.AC0DepthHierarchyHRST17Atlas
open PNP.AC0ParityLowerBound
open PNP.FMT21FormulaBalanceAndFixingCore
open PNP.FMT21HidingProjectionBase
open PNP.FMT21HidingProjectionShrinkageCore
open PNP.Hastad98FormulaShrinkCore
open PNP.KRWBlockCompositionCore

/-! ## Section 1: `KRW` Block-Composition Lower Bounds (`§4.1`, `§7.1`) -/

/-- **`Remark 4.9` (`m²`) Block-Composition Shrinkage Lower Bound (Multiplicative Form):**
For `0 < m, k`, `2 ≤ L*(f)`, and non-constant `g`,
`(L*(f) - 8) · Adv_s(g) ≤ 1448 · m² · L*(f ⋄ g)^{1 + 9 / √(log₂ L*(f ⋄ g))}`. -/
theorem fmt21_thm7_1_remark4_9_krw_advS_mul {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hf2 : 2 ≤ minLeafSize f) (hg : NonConstant g) :
    let s := minLeafSize (blockComp f g)
    let r := Nat.sqrt (Nat.log2 s)
    ((minLeafSize f : ℝ) - 8) * advS g ≤ 1448 * (m : ℝ) ^ 2 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) :=
  fmt21_krw_sup_bound hm hk f g hf2 hg

/-- **`Remark 4.9` (`m⁻²`) Block-Composition Shrinkage Lower Bound (Division Form):**
Sharp `m⁻²` version of `Theorem 7.1` from `TR20-180 Remark 4.9`. -/
theorem fmt21_thm7_1_remark4_9_krw_advS {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hf2 : 2 ≤ minLeafSize f) (hg : NonConstant g) :
    let s := minLeafSize (blockComp f g)
    let r := Nat.sqrt (Nat.log2 s)
    ((minLeafSize f : ℝ) - 8) * advS g / (1448 * (m : ℝ) ^ 2 * (s : ℝ) ^ (9 / (r : ℝ))) ≤
      (s : ℝ) :=
  fmt21_krw_thm7_1_m2 hm hk f g hf2 hg

/-- **`Theorem 7.1` (`m⁴`) Block-Composition Shrinkage Lower Bound (Multiplicative Form):**
`((L*(f) : ℝ) - 8) · Adv_s(g) ≤ 1448 · m⁴ · L*(f ⋄ g)^{1 + 9 / √(log₂ L*(f ⋄ g))}`. -/
theorem fmt21_thm7_1_krw_advS_mul {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hf2 : 2 ≤ minLeafSize f) (hg : NonConstant g) :
    let s := minLeafSize (blockComp f g)
    let r := Nat.sqrt (Nat.log2 s)
    ((minLeafSize f : ℝ) - 8) * advS g ≤ 1448 * (m : ℝ) ^ 4 * (s : ℝ) ^ (1 + 9 / (r : ℝ)) :=
  fmt21_krw_sup_bound_m4 hm hk f g hf2 hg

/-- **`Theorem 7.1` (`TR20-180`, `m⁻⁴` Form):**
For `0 < m, k`, `2 ≤ L*(f)`, and non-constant `g`,
`((L*(f) - 8) · Adv_s(g)) / (1448 · m⁴ · L*(f ⋄ g)^{9 / √(log₂ L*(f ⋄ g))}) ≤ L*(f ⋄ g)`. -/
theorem fmt21_thm7_1_krw_advS {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hf2 : 2 ≤ minLeafSize f) (hg : NonConstant g) :
    let s := minLeafSize (blockComp f g)
    let r := Nat.sqrt (Nat.log2 s)
    ((minLeafSize f : ℝ) - 8) * advS g / (1448 * (m : ℝ) ^ 4 * (s : ℝ) ^ (9 / (r : ℝ))) ≤
      (s : ℝ) :=
  fmt21_krw_thm7_1_m4 hm hk f g hf2 hg

private theorem nat_cast_1448_pos : (0 : ℝ) < (1448 : ℝ) := by
  simp

/-- **`Corollary 7.2` (`TR20-180`):** Whenever `16 ≤ L*(f)`, `2 ≤ L*(g)`, and
`L*(g)^{1 - c_g / √(log₂ L*(g))} ≤ Adv_s(g)`, block composition satisfies the clean
near-multiplicative formula lower bound without `s`-dependent subpolynomial loss on `L*(g)`. -/
theorem fmt21_cor7_2_krw_near_tight {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool) {cg : ℝ}
    (hf16 : 16 ≤ minLeafSize f) (hg2 : 2 ≤ minLeafSize g)
    (hadv : (minLeafSize g : ℝ) ^ (1 - cg / (Nat.sqrt (Nat.log2 (minLeafSize g)) : ℝ)) ≤
      advS g) :
    let Lf := minLeafSize f
    let Lg := minLeafSize g
    let s := minLeafSize (blockComp f g)
    (Lf : ℝ) ^ (1 - 9 / (Nat.sqrt (Nat.log2 Lf) : ℝ)) *
      (Lg : ℝ) ^ (1 - (cg + 9) / (Nat.sqrt (Nat.log2 Lg) : ℝ)) /
        (2 * (1448 * (m : ℝ) ^ 4)) ≤ (s : ℝ) := by
  have hf2 : 2 ≤ minLeafSize f := Nat.le_trans (by decide : 2 ≤ 16) hf16
  have hf_nc : NonConstant f := nonConstant_of_two_le_minLeafSize hf2
  have hg_nc : NonConstant g := nonConstant_of_two_le_minLeafSize hg2
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hC : (0 : ℝ) < 1448 * (m : ℝ) ^ 4 :=
    mul_pos nat_cast_1448_pos (pow_pos hm_pos_r 4)
  exact fmt21_rpow_cor7_2_sharp hC hf16 hg2
    (minLeafSize_le_blockComp hk f g hg_nc)
    (minLeafSize_right_le_blockComp hk f g hf_nc hg_nc)
    (minLeafSize_blockComp_le_mul hk f g)
    hadv
    (fmt21_krw_sup_bound_m4 hm hk f g hf2 hg_nc)

/-- **`Corollary 7.3` (`TR20-180`):** Combining `Theorem 7.1` with `Lemma 6.12` yields a block
composition lower bound in terms of `KhrH∞(g_α)` for any binary totalization `g` of `g_α` under
an injective `ℓ`-bit encoding `enc`. -/
theorem fmt21_cor7_3_krw_khrHInf {m r ℓ : Nat} (hm : 0 < m) (hℓ : 0 < ℓ) {α : Type*}
    [Fintype α] [DecidableEq α] (hr : 0 < r)
    (f : Assignment m → Bool) (g_alpha : (Fin r → α) → Bool)
    (enc : α → Assignment ℓ) (henc : Function.Injective enc)
    (g : Assignment (r * ℓ) → Bool)
    (hagree : ∀ x : Fin r → α, g (encodeSeq hℓ enc x) = g_alpha x)
    (hf8 : 8 ≤ minLeafSize f) (hg : NonConstant g) :
    let s := minLeafSize (blockComp f g)
    let rs := Nat.sqrt (Nat.log2 s)
    ((minLeafSize f : ℝ) - 8) * khrHInf g_alpha /
        (1448 * (m : ℝ) ^ 4 * (s : ℝ) ^ (9 / (rs : ℝ))) ≤
      (s : ℝ) := by
  have hrk : 0 < r * ℓ := Nat.mul_pos hr hℓ
  have hf2 : 2 ≤ minLeafSize f := Nat.le_trans (by decide : 2 ≤ 8) hf8
  have hthm := fmt21_thm7_1_krw_advS hm hrk f g hf2 hg
  have hkhr : khrHInf g_alpha ≤ advS g := fmt21_lemma6_12_khrHInf_le_advS hℓ g_alpha enc henc g hagree
  have hf8_r : (0 : ℝ) ≤ (minLeafSize f : ℝ) - 8 := by
    have hle : ((8 : Nat) : ℝ) ≤ (minLeafSize f : ℝ) := Nat.cast_le.mpr hf8
    exact sub_nonneg.mpr (by simpa using hle)
  have hs_pos : 0 < minLeafSize (blockComp f g) :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_trans hf2 (minLeafSize_le_blockComp hrk f g hg))
  have hs_r : (0 : ℝ) < (minLeafSize (blockComp f g) : ℝ) := Nat.cast_pos.mpr hs_pos
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden_nn :
      0 ≤ 1448 * (m : ℝ) ^ 4 *
        (minLeafSize (blockComp f g) : ℝ) ^
          (9 / (Nat.sqrt (Nat.log2 (minLeafSize (blockComp f g))) : ℝ)) := by
    refine mul_nonneg (mul_nonneg (le_of_lt nat_cast_1448_pos) (pow_nonneg (le_of_lt hm_r) 4)) ?_
    exact Real.rpow_nonneg (le_of_lt hs_r) _
  have hnum : ((minLeafSize f : ℝ) - 8) * khrHInf g_alpha ≤
      ((minLeafSize f : ℝ) - 8) * advS g := mul_le_mul_of_nonneg_left hkhr hf8_r
  exact le_trans (div_le_div_of_nonneg_right hnum hden_nn) hthm

/-- **`Corollary 7.5` (`TR20-180`):** Combining `Theorem 7.1`, `Proposition 6.9`, and
`Lemma 6.11` recovers a `Khr(g)`-driven KRW composition bound (`Khr(g)/4 ≤ Adv_u(g) ≤ Adv_s(g)`). -/
theorem fmt21_cor7_5_krw_khr {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool)
    (hf8 : 8 ≤ minLeafSize f) (hg : NonConstant g) :
    let s := minLeafSize (blockComp f g)
    let rs := Nat.sqrt (Nat.log2 s)
    ((minLeafSize f : ℝ) - 8) * (khrBound g / 4) /
        (1448 * (m : ℝ) ^ 4 * (s : ℝ) ^ (9 / (rs : ℝ))) ≤
      (s : ℝ) := by
  have hf2 : 2 ≤ minLeafSize f := Nat.le_trans (by decide : 2 ≤ 8) hf8
  have hthm := fmt21_thm7_1_krw_advS hm hk f g hf2 hg
  have hkhr : khrBound g / 4 ≤ advS g :=
    le_trans (fmt21_prop6_9_khr_advU g) (fmt21_lemma6_11_advU_le_advS g)
  have hf8_r : (0 : ℝ) ≤ (minLeafSize f : ℝ) - 8 := by
    have hle : ((8 : Nat) : ℝ) ≤ (minLeafSize f : ℝ) := Nat.cast_le.mpr hf8
    exact sub_nonneg.mpr (by simpa using hle)
  have hs_pos : 0 < minLeafSize (blockComp f g) :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_trans hf2 (minLeafSize_le_blockComp hk f g hg))
  have hs_r : (0 : ℝ) < (minLeafSize (blockComp f g) : ℝ) := Nat.cast_pos.mpr hs_pos
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden_nn :
      0 ≤ 1448 * (m : ℝ) ^ 4 *
        (minLeafSize (blockComp f g) : ℝ) ^
          (9 / (Nat.sqrt (Nat.log2 (minLeafSize (blockComp f g))) : ℝ)) := by
    refine mul_nonneg (mul_nonneg (le_of_lt nat_cast_1448_pos) (pow_nonneg (le_of_lt hm_r) 4)) ?_
    exact Real.rpow_nonneg (le_of_lt hs_r) _
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkhr hf8_r) hden_nn) hthm

/-! ## Section 2: `Type 0` Alternating Formulas, Pure `AC⁰` Compiler, and `Surj` (`Lemma 7.7`) -/

/-- Unbounded fan-in alternating Boolean formula over `n` Boolean variables (`Type 0`).
`const` and `lit` have depth `0`; `andList` and `orList` increase depth by `1`. -/
inductive AltFormula (n : Nat) : Type where
  | const : Bool → AltFormula n
  | lit : Fin n → Bool → AltFormula n
  | andList : List (AltFormula n) → AltFormula n
  | orList : List (AltFormula n) → AltFormula n

mutual
  /-- Evaluate an `AltFormula n` on an assignment `x : Fin n → Bool`. -/
  def AltFormula.eval {n : Nat} : AltFormula n → (Fin n → Bool) → Bool
    | .const b, _ => b
    | .lit i pos, x => if pos then x i else !(x i)
    | .andList cs, x => AltFormula.evalAll cs x
    | .orList cs, x => AltFormula.evalAny cs x

  /-- Conjunction over a list of `AltFormula n` subformulas. -/
  def AltFormula.evalAll {n : Nat} : List (AltFormula n) → (Fin n → Bool) → Bool
    | [], _ => true
    | c :: cs, x => c.eval x && AltFormula.evalAll cs x

  /-- Disjunction over a list of `AltFormula n` subformulas. -/
  def AltFormula.evalAny {n : Nat} : List (AltFormula n) → (Fin n → Bool) → Bool
    | [], _ => false
    | c :: cs, x => c.eval x || AltFormula.evalAny cs x
end

/-- Equivalence between recursive `AltFormula.evalAll` and `List.all`. -/
theorem AltFormula.evalAll_eq {n : Nat} (cs : List (AltFormula n)) (x : Fin n → Bool) :
    AltFormula.evalAll cs x = cs.all (fun c => c.eval x) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [AltFormula.evalAll, List.all_cons, ih]

/-- Equivalence between recursive `AltFormula.evalAny` and `List.any`. -/
theorem AltFormula.evalAny_eq {n : Nat} (cs : List (AltFormula n)) (x : Fin n → Bool) :
    AltFormula.evalAny cs x = cs.any (fun c => c.eval x) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [AltFormula.evalAny, List.any_cons, ih]

mutual
  /-- Depth of an `AltFormula n`: `0` on constants/literals, `1 + max_{c ∈ cs} depth c` on
  `andList` / `orList`. -/
  def AltFormula.depth {n : Nat} : AltFormula n → Nat
    | .const _ => 0
    | .lit _ _ => 0
    | .andList cs => AltFormula.maxDepth cs + 1
    | .orList cs => AltFormula.maxDepth cs + 1

  /-- Maximum depth across a list of `AltFormula n` subformulas (`0` for empty). -/
  def AltFormula.maxDepth {n : Nat} : List (AltFormula n) → Nat
    | [] => 0
    | c :: cs => max c.depth (AltFormula.maxDepth cs)
end

/-- Every member of `cs` has depth at most `AltFormula.maxDepth cs`. -/
theorem AltFormula.le_maxDepth_of_mem {n : Nat} {cs : List (AltFormula n)} {c : AltFormula n}
    (hc : c ∈ cs) : c.depth ≤ AltFormula.maxDepth cs := by
  induction cs with
  | nil => cases hc
  | cons c' rest ih =>
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)

/-- Upper bound `AltFormula.maxDepth cs ≤ d` when every element has depth `≤ d`. -/
theorem AltFormula.maxDepth_le {n : Nat} {cs : List (AltFormula n)} {d : Nat}
    (hd : ∀ c ∈ cs, c.depth ≤ d) : AltFormula.maxDepth cs ≤ d := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c' rest ih =>
      exact Nat.max_le.mpr
        ⟨hd c' List.mem_cons_self, ih (fun c hc => hd c (List.mem_cons_of_mem _ hc))⟩

mutual
  /-- Exact number of `AC0GateOp` gates emitted by `emitAltFormula` for an `AltFormula n`. -/
  def AltFormula.nodeCount {n : Nat} : AltFormula n → Nat
    | .const _ => 1
    | .lit _ true => 1
    | .lit _ false => 2
    | .andList cs => AltFormula.nodeCountList cs + 1
    | .orList cs => AltFormula.nodeCountList cs + 1

  /-- Sum of `AltFormula.nodeCount` over a list of subformulas. -/
  def AltFormula.nodeCountList {n : Nat} : List (AltFormula n) → Nat
    | [] => 0
    | c :: cs => c.nodeCount + AltFormula.nodeCountList cs
end

/-- Positivity of `AltFormula.nodeCount` for every `AltFormula n`. -/
theorem AltFormula.nodeCount_pos {n : Nat} (f : AltFormula n) : 0 < f.nodeCount := by
  cases f with
  | const _ => simp [AltFormula.nodeCount]
  | «lit» _ pos => cases pos <;> simp [AltFormula.nodeCount]
  | andList _ => simp [AltFormula.nodeCount]
  | orList _ => simp [AltFormula.nodeCount]

/-- Uniform elementwise bound on `AltFormula.nodeCountList cs`. -/
theorem AltFormula.nodeCountList_le_mul {n : Nat} (cs : List (AltFormula n)) (B : Nat)
    (hB : ∀ c ∈ cs, c.nodeCount ≤ B) : AltFormula.nodeCountList cs ≤ cs.length * B := by
  induction cs with
  | nil => simp [AltFormula.nodeCountList]
  | cons c rest ih =>
      have hc : c.nodeCount ≤ B := hB c List.mem_cons_self
      have hr := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      simp only [AltFormula.nodeCountList, List.length_cons, Nat.succ_mul]
      omega

mutual
  /-- Binary De Morgan formula translation of an `AltFormula n` (folding `andList`/`orList` with
  binary `.and`/`.or`), used for upper-bounding `minLeafSize`. -/
  def AltFormula.toDMFormula {n : Nat} : AltFormula n → DMFormula n
    | .const b => .const b
    | .lit i pos => .lit i pos
    | .andList cs => AltFormula.toDMAnd cs
    | .orList cs => AltFormula.toDMOr cs

  /-- Right-fold binary conjunction of a list of `AltFormula n` terms into `DMFormula n`. -/
  def AltFormula.toDMAnd {n : Nat} : List (AltFormula n) → DMFormula n
    | [] => .const true
    | [c] => c.toDMFormula
    | c :: rest => .and c.toDMFormula (AltFormula.toDMAnd rest)

  /-- Right-fold binary disjunction of a list of `AltFormula n` terms into `DMFormula n`. -/
  def AltFormula.toDMOr {n : Nat} : List (AltFormula n) → DMFormula n
    | [] => .const false
    | [c] => c.toDMFormula
    | c :: rest => .or c.toDMFormula (AltFormula.toDMOr rest)
end

mutual
  /-- Exact semantic preservation of `AltFormula.toDMFormula`. -/
  theorem AltFormula.eval_toDMFormula {n : Nat} :
      ∀ (f : AltFormula n) (x : Assignment n), f.toDMFormula.eval x = f.eval x
    | .const _, _ => rfl
    | .lit _ _, _ => rfl
    | .andList cs, x => AltFormula.eval_toDMAnd cs x
    | .orList cs, x => AltFormula.eval_toDMOr cs x

  /-- Conjunction semantics of `AltFormula.toDMAnd`. -/
  theorem AltFormula.eval_toDMAnd {n : Nat} :
      ∀ (cs : List (AltFormula n)) (x : Assignment n),
        (AltFormula.toDMAnd cs).eval x = AltFormula.evalAll cs x
    | [], _ => rfl
    | [c], x => by
        simp [AltFormula.toDMAnd, AltFormula.evalAll, AltFormula.eval_toDMFormula c x]
    | c :: c' :: rest, x => by
        simp [AltFormula.toDMAnd, AltFormula.evalAll, DMFormula.eval,
          AltFormula.eval_toDMFormula c x, AltFormula.eval_toDMAnd (c' :: rest) x]

  /-- Disjunction semantics of `AltFormula.toDMOr`. -/
  theorem AltFormula.eval_toDMOr {n : Nat} :
      ∀ (cs : List (AltFormula n)) (x : Assignment n),
        (AltFormula.toDMOr cs).eval x = AltFormula.evalAny cs x
    | [], _ => rfl
    | [c], x => by
        simp [AltFormula.toDMOr, AltFormula.evalAny, AltFormula.eval_toDMFormula c x]
    | c :: c' :: rest, x => by
        simp [AltFormula.toDMOr, AltFormula.evalAny, DMFormula.eval,
          AltFormula.eval_toDMFormula c x, AltFormula.eval_toDMOr (c' :: rest) x]
end

mutual
  /-- Exact leaf count upper bound `leafCount` on `AltFormula n` matching `toDMFormula.leafSize`. -/
  def AltFormula.leafCount {n : Nat} : AltFormula n → Nat
    | .const _ => 0
    | .lit _ _ => 1
    | .andList cs => AltFormula.leafCountList cs
    | .orList cs => AltFormula.leafCountList cs

  /-- Sum of `AltFormula.leafCount` over a list of subformulas. -/
  def AltFormula.leafCountList {n : Nat} : List (AltFormula n) → Nat
    | [] => 0
    | c :: cs => c.leafCount + AltFormula.leafCountList cs
end

/-- Uniform elementwise bound on `AltFormula.leafCountList cs`. -/
theorem AltFormula.leafCountList_le_mul {n : Nat} (cs : List (AltFormula n)) (B : Nat)
    (hB : ∀ c ∈ cs, c.leafCount ≤ B) : AltFormula.leafCountList cs ≤ cs.length * B := by
  induction cs with
  | nil => simp [AltFormula.leafCountList]
  | cons c rest ih =>
      have hc : c.leafCount ≤ B := hB c List.mem_cons_self
      have hr := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      simp only [AltFormula.leafCountList, List.length_cons, Nat.succ_mul]
      omega

mutual
  /-- `AltFormula.toDMFormula` has `leafSize ≤ f.leafCount`. -/
  theorem AltFormula.leafSize_toDMFormula_le {n : Nat} :
      ∀ f : AltFormula n, f.toDMFormula.leafSize ≤ f.leafCount
    | .const _ => le_rfl
    | .lit _ _ => le_rfl
    | .andList cs => AltFormula.leafSize_toDMAnd_le cs
    | .orList cs => AltFormula.leafSize_toDMOr_le cs

  /-- Leaf-size bound for `AltFormula.toDMAnd`. -/
  theorem AltFormula.leafSize_toDMAnd_le {n : Nat} :
      ∀ cs : List (AltFormula n), (AltFormula.toDMAnd cs).leafSize ≤ AltFormula.leafCountList cs
    | [] => le_rfl
    | [c] => by
        simp [AltFormula.toDMAnd, AltFormula.leafCountList, AltFormula.leafSize_toDMFormula_le c]
    | c :: c' :: rest => by
        have h1 := AltFormula.leafSize_toDMFormula_le c
        have h2 := AltFormula.leafSize_toDMAnd_le (c' :: rest)
        change c.toDMFormula.leafSize + (AltFormula.toDMAnd (c' :: rest)).leafSize ≤
          c.leafCount + AltFormula.leafCountList (c' :: rest)
        omega

  /-- Leaf-size bound for `AltFormula.toDMOr`. -/
  theorem AltFormula.leafSize_toDMOr_le {n : Nat} :
      ∀ cs : List (AltFormula n), (AltFormula.toDMOr cs).leafSize ≤ AltFormula.leafCountList cs
    | [] => le_rfl
    | [c] => by
        simp [AltFormula.toDMOr, AltFormula.leafCountList, AltFormula.leafSize_toDMFormula_le c]
    | c :: c' :: rest => by
        have h1 := AltFormula.leafSize_toDMFormula_le c
        have h2 := AltFormula.leafSize_toDMOr_le (c' :: rest)
        change c.toDMFormula.leafSize + (AltFormula.toDMOr (c' :: rest)).leafSize ≤
          c.leafCount + AltFormula.leafCountList (c' :: rest)
        omega
end

private theorem ac0EvalGates_len (x : OracleCircuit.Word) (gs : List AC0GateOp) (prev : List Bool) :
    (ac0EvalGates x gs prev).length = prev.length + gs.length := by
  unfold ac0EvalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g rest ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem ac0EvalGates_append (x : OracleCircuit.Word)
    (gs₁ gs₂ : List AC0GateOp) (prev : List Bool) :
    ac0EvalGates x (gs₁ ++ gs₂) prev = ac0EvalGates x gs₂ (ac0EvalGates x gs₁ prev) := by
  unfold ac0EvalGates; exact List.foldl_append

private theorem ac0EvalGates_lookup_lt (x : OracleCircuit.Word) (gs : List AC0GateOp)
    (prev : List Bool) (i : Nat) (hi : i < prev.length) :
    OracleCircuit.lookup (ac0EvalGates x gs prev) i = OracleCircuit.lookup prev i := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g rest ih =>
      unfold ac0EvalGates at ih ⊢
      rw [List.foldl_cons]
      have hlt : i < (prev ++ [g.eval x prev]).length := by rw [List.length_append]; omega
      rw [ih (prev ++ [g.eval x prev]) hlt]
      unfold OracleCircuit.lookup; rw [List.getElem?_append_left hi]

private theorem ac0Depths_foldl_len (gs : List AC0GateOp) (ds : List Nat) :
    (gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g rest ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem ac0Depths_len (gs : List AC0GateOp) : (ac0Depths gs).length = gs.length := by
  unfold ac0Depths; simpa using ac0Depths_foldl_len gs []

private theorem ac0Depths_foldl_getD_lt (gs : List AC0GateOp) (ds : List Nat) (i : Nat)
    (hi : i < ds.length) :
    (gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).getD i 0 = ds.getD i 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g rest ih =>
      rw [List.foldl_cons]
      have hlt : i < (ds ++ [ac0GateDepth ds g]).length := by rw [List.length_append]; omega
      rw [ih (ds ++ [ac0GateDepth ds g]) hlt]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem foldl_max_getD_le (ds : List Nat) (srcs : List Nat) (init M : Nat)
    (hi : init ≤ M) (hl : ∀ s ∈ srcs, ds.getD s 0 ≤ M) :
    srcs.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ M := by
  induction srcs generalizing init with
  | nil => exact hi
  | cons s rest ih =>
      rw [List.foldl_cons]
      exact ih (max init (ds.getD s 0)) (Nat.max_le.mpr ⟨hi, hl s List.mem_cons_self⟩)
        (fun a ha => hl a (List.mem_cons_of_mem _ ha))

private theorem foldl_max_le (l : List Nat) (init M : Nat) (hi : init ≤ M)
    (hl : ∀ a ∈ l, a ≤ M) : l.foldl max init ≤ M := by
  induction l generalizing init with
  | nil => exact hi
  | cons y ys ih =>
      rw [List.foldl_cons]
      exact ih (max init y) (Nat.max_le.mpr ⟨hi, hl y List.mem_cons_self⟩)
        (fun a ha => hl a (List.mem_cons_of_mem _ ha))

private theorem list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : Nat)
    (hi : i < l₁.length) : l₁[i]'hi = l₂[i]'(h ▸ hi) := by
  subst h; rfl

mutual
  /-- Compile an `AltFormula n` into pure `AC⁰` gate instructions appended to `acc`, returning
  `(newGates, outputWire)`. -/
  def emitAltFormula {n : Nat} : AltFormula n → List AC0GateOp → List AC0GateOp × Nat
    | .const b, acc => (acc ++ [.const b], acc.length)
    | .lit i true, acc => (acc ++ [.input i.val], acc.length)
    | .lit i false, acc => (acc ++ [.input i.val, .neg acc.length], acc.length + 1)
    | .andList cs, acc =>
        let (acc', ws) := emitAltList cs acc
        (acc' ++ [.andGate ws], acc'.length)
    | .orList cs, acc =>
        let (acc', ws) := emitAltList cs acc
        (acc' ++ [.orGate ws], acc'.length)

  /-- Emit a list of `AltFormula n` subformulas sequentially, collecting their output wire indices. -/
  def emitAltList {n : Nat} : List (AltFormula n) → List AC0GateOp → List AC0GateOp × List Nat
    | [], acc => (acc, [])
    | c :: cs, acc =>
        let (acc1, w) := emitAltFormula c acc
        let (acc2, ws) := emitAltList cs acc1
        (acc2, w :: ws)
end

/-- Compile an `AltFormula n` directly into a standalone `AC0Circuit` with `varCount = n`. -/
def AltFormula.toAC0Circuit {n : Nat} (f : AltFormula n) : AC0Circuit :=
  let (gs, out) := emitAltFormula f []
  { varCount := n, gates := gs, output := out }

mutual
  private theorem emitAltFormula_spec_aux {n : Nat} : ∀ (f : AltFormula n) (acc : List AC0GateOp),
      let res := emitAltFormula f acc
      (∃ extra, res.1 = acc ++ extra ∧
        extra.length = f.nodeCount ∧
        (∀ g ∈ extra, ∀ srcs, g ≠ .mod3 srcs)) ∧
      res.2 < res.1.length ∧
      (∀ i (hi : i < res.1.length), acc.length ≤ i → (res.1[i]'hi).valid n i = true) ∧
      ((ac0Depths res.1).getD res.2 0 ≤ f.depth ∧
        ∀ i, acc.length ≤ i → i < res.1.length → (ac0Depths res.1).getD i 0 ≤ f.depth) ∧
      (∀ x : Fin n → Bool,
        OracleCircuit.lookup (ac0EvalGates (wordOfFun x) res.1 []) res.2 = f.eval x)
    | .const b, acc => by
        dsimp only [emitAltFormula, AltFormula.nodeCount, AltFormula.depth, AltFormula.eval]
        refine ⟨⟨[.const b], rfl, rfl, fun g hg _ h => by simp at hg; subst hg; cases h⟩,
          by rw [List.length_append, List.length_singleton]; omega, ?_, ⟨?_, ?_⟩, ?_⟩
        · intro i hi hge
          have hieq : i = acc.length := by
            rw [List.length_append, List.length_singleton] at hi; omega
          subst hieq
          simp [List.getElem_append_right, AC0GateOp.valid]
        · unfold ac0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hlen : (ac0Depths acc).length = acc.length := ac0Depths_len acc
          change (ac0Depths acc ++ [0]).getD acc.length 0 ≤ 0
          simp [List.getD_eq_getElem?_getD, hlen]
        · intro i hge hlt
          have hieq : i = acc.length := by
            rw [List.length_append, List.length_singleton] at hlt; omega
          subst hieq
          unfold ac0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hlen : (ac0Depths acc).length = acc.length := ac0Depths_len acc
          change (ac0Depths acc ++ [0]).getD acc.length 0 ≤ 0
          simp [List.getD_eq_getElem?_getD, hlen]
        · intro x
          rw [ac0EvalGates_append]
          have hlen : (ac0EvalGates (wordOfFun x) acc []).length = acc.length := by
            rw [ac0EvalGates_len, List.length_nil, Nat.zero_add]
          change OracleCircuit.lookup (ac0EvalGates (wordOfFun x) acc [] ++ [b]) acc.length = b
          simp [OracleCircuit.lookup, hlen]
    | .lit i pos, acc => by
        cases pos
        · dsimp only [emitAltFormula, AltFormula.nodeCount, AltFormula.depth, AltFormula.eval]
          refine ⟨⟨[.input i.val, .neg acc.length], rfl, rfl, fun g hg _ h => by
              simp at hg
              rcases hg with rfl | rfl <;> cases h⟩,
            by rw [List.length_append]; simp, ?_, ⟨?_, ?_⟩, ?_⟩
          · intro j hj hge
            rw [List.length_append] at hj
            have hcas : j = acc.length ∨ j = acc.length + 1 := by simp at hj; omega
            rcases hcas with rfl | rfl
            · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
                AC0GateOp.valid, decide_eq_true_eq]
              exact i.isLt
            · simp [List.getElem_append_right (by omega : acc.length ≤ acc.length + 1),
                AC0GateOp.valid]
          · unfold ac0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
            have hlen : (ac0Depths acc).length = acc.length := ac0Depths_len acc
            change ((ac0Depths acc ++ [0]) ++
              [ac0GateDepth (ac0Depths acc ++ [0]) (.neg acc.length)]).getD (acc.length + 1) 0 ≤ 0
            have hd0 : ac0GateDepth (ac0Depths acc ++ [0]) (.neg acc.length) = 0 := by
              simp [ac0GateDepth, List.getD_eq_getElem?_getD, hlen]
            rw [hd0]
            have hlen1 : (ac0Depths acc ++ [0]).length = acc.length + 1 := by
              rw [List.length_append, List.length_singleton, hlen]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen1]),
              hlen1, Nat.sub_self]
            rfl
          · intro j hge hlt
            rw [List.length_append] at hlt
            have hcas : j = acc.length ∨ j = acc.length + 1 := by simp at hlt; omega
            unfold ac0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
            have hlen : (ac0Depths acc).length = acc.length := ac0Depths_len acc
            have hd0 : ac0GateDepth (ac0Depths acc ++ [0]) (.neg acc.length) = 0 := by
              simp [ac0GateDepth, List.getD_eq_getElem?_getD, hlen]
            change ((ac0Depths acc ++ [0]) ++
              [ac0GateDepth (ac0Depths acc ++ [0]) (.neg acc.length)]).getD j 0 ≤ 0
            rw [hd0]
            rcases hcas with rfl | rfl
            · have hlen1 : (ac0Depths acc ++ [0]).length = acc.length + 1 := by
                rw [List.length_append, List.length_singleton, hlen]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
              simp [hlen]
            · have hlen1 : (ac0Depths acc ++ [0]).length = acc.length + 1 := by
                rw [List.length_append, List.length_singleton, hlen]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen1]),
                hlen1, Nat.sub_self]
              rfl
          · intro x
            rw [ac0EvalGates_append]
            have hlen : (ac0EvalGates (wordOfFun x) acc []).length = acc.length := by
              rw [ac0EvalGates_len, List.length_nil, Nat.zero_add]
            unfold ac0EvalGates
            rw [List.foldl_cons, List.foldl_cons, List.foldl_nil]
            set prev := acc.foldl (fun a g => a ++ [g.eval (wordOfFun x) a]) []
            have hlen' : prev.length = acc.length := hlen
            have hv0 : (AC0GateOp.input i.val).eval (wordOfFun x) prev = x i := by
              simp [AC0GateOp.eval, lookup_wordOfFun]
            have hv1 : (AC0GateOp.neg acc.length).eval (wordOfFun x) (prev ++ [x i]) = !(x i) := by
              simp [AC0GateOp.eval, OracleCircuit.lookup, hlen']
            have hlen1 : (prev ++ [x i]).length = acc.length + 1 := by
              rw [List.length_append, List.length_singleton, hlen']
            change OracleCircuit.lookup
              ((prev ++ [(AC0GateOp.input i.val).eval (wordOfFun x) prev]) ++
                [(AC0GateOp.neg acc.length).eval (wordOfFun x)
                  (prev ++ [(AC0GateOp.input i.val).eval (wordOfFun x) prev])])
              (acc.length + 1) = !(x i)
            rw [hv0, hv1]
            rw [OracleCircuit.lookup, List.getElem?_append_right (by rw [hlen1]),
              hlen1, Nat.sub_self]
            rfl
        · dsimp only [emitAltFormula, AltFormula.nodeCount, AltFormula.depth, AltFormula.eval]
          refine ⟨⟨[.input i.val], rfl, rfl, fun g hg _ h => by simp at hg; subst hg; cases h⟩,
            by rw [List.length_append, List.length_singleton]; omega, ?_, ⟨?_, ?_⟩, ?_⟩
          · intro j hj hge
            have hjeq : j = acc.length := by
              rw [List.length_append, List.length_singleton] at hj; omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
              AC0GateOp.valid, decide_eq_true_eq]
            exact i.isLt
          · unfold ac0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hlen : (ac0Depths acc).length = acc.length := ac0Depths_len acc
            change (ac0Depths acc ++ [0]).getD acc.length 0 ≤ 0
            simp [List.getD_eq_getElem?_getD, hlen]
          · intro j hge hlt
            have hjeq : j = acc.length := by
              rw [List.length_append, List.length_singleton] at hlt; omega
            subst hjeq
            unfold ac0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hlen : (ac0Depths acc).length = acc.length := ac0Depths_len acc
            change (ac0Depths acc ++ [0]).getD acc.length 0 ≤ 0
            simp [List.getD_eq_getElem?_getD, hlen]
          · intro x
            rw [ac0EvalGates_append]
            have hlen : (ac0EvalGates (wordOfFun x) acc []).length = acc.length := by
              rw [ac0EvalGates_len, List.length_nil, Nat.zero_add]
            change OracleCircuit.lookup (ac0EvalGates (wordOfFun x) acc [] ++
              [(AC0GateOp.input i.val).eval (wordOfFun x) (ac0EvalGates (wordOfFun x) acc [])])
              acc.length = x i
            rw [OracleCircuit.lookup, List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
            exact lookup_wordOfFun x i
    | .andList cs, acc => by
        obtain ⟨⟨ex, heq, hlen_ex, hpure⟩, hlt_w, hval_w, ⟨hdep_w, hdepAll_w⟩, hev_w⟩ :=
          emitAltList_spec_aux cs acc
        set p := emitAltList cs acc
        have hres : emitAltFormula (.andList cs) acc = (p.1 ++ [.andGate p.2], p.1.length) := rfl
        rw [hres]; dsimp only
        have hlen_p : acc.length ≤ p.1.length := by rw [heq, List.length_append]; omega
        have hlen_dp : (ac0Depths p.1).length = p.1.length := ac0Depths_len p.1
        have hgate_val : (AC0GateOp.andGate p.2).valid n p.1.length = true := by
          simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq]
          exact hlt_w
        have hdep_gate : ac0GateDepth (ac0Depths p.1) (.andGate p.2) ≤
            AltFormula.maxDepth cs + 1 := by
          dsimp only [ac0GateDepth]
          have hfl := foldl_max_getD_le (ac0Depths p.1) p.2 0 (AltFormula.maxDepth cs)
            (Nat.zero_le _) hdep_w
          omega
        have hdep_end : (ac0Depths (p.1 ++ [.andGate p.2])).getD p.1.length 0 ≤
            AltFormula.maxDepth cs + 1 := by
          unfold ac0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (ac0Depths p.1 ++ [ac0GateDepth (ac0Depths p.1) (.andGate p.2)]).getD
            p.1.length 0 ≤ AltFormula.maxDepth cs + 1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_dp]),
            hlen_dp, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact hdep_gate
        refine ⟨⟨ex ++ [.andGate p.2], by rw [heq, List.append_assoc],
            by simp [AltFormula.nodeCount, hlen_ex],
            fun g hg => (List.mem_append.mp hg).elim (hpure g) (fun hm => by
              simp at hm; subst hm; intro _ h; cases h)⟩,
          by rw [List.length_append, List.length_singleton]; omega, ?_, ⟨hdep_end, ?_⟩, ?_⟩
        · intro i hi hge
          by_cases hlt : i < p.1.length
          · rw [List.getElem_append_left hlt]; exact hval_w i hlt hge
          · have hieq : i = p.1.length := by
              rw [List.length_append, List.length_singleton] at hi; omega
            subst hieq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
            exact hgate_val
        · intro i hge hlt
          by_cases hi1 : i < p.1.length
          · have hpref : (ac0Depths (p.1 ++ [.andGate p.2])).getD i 0 =
                (ac0Depths p.1).getD i 0 := by
              unfold ac0Depths; rw [List.foldl_append]
              exact ac0Depths_foldl_getD_lt [.andGate p.2] _ i
                (by rw [ac0Depths_foldl_len, List.length_nil, Nat.zero_add]; exact hi1)
            rw [hpref]
            dsimp only [AltFormula.depth]
            exact Nat.le_trans (hdepAll_w i hge hi1) (Nat.le_succ _)
          · have hieq : i = p.1.length := by
              rw [List.length_append, List.length_singleton] at hlt; omega
            subst hieq; exact hdep_end
        · intro x
          rw [ac0EvalGates_append]
          have hlen_ev : (ac0EvalGates (wordOfFun x) p.1 []).length = p.1.length := by
            rw [ac0EvalGates_len, List.length_nil, Nat.zero_add]
          change OracleCircuit.lookup (ac0EvalGates (wordOfFun x) p.1 [] ++
            [(AC0GateOp.andGate p.2).eval (wordOfFun x) (ac0EvalGates (wordOfFun x) p.1 [])])
            p.1.length = AltFormula.evalAll cs x
          simp only [OracleCircuit.lookup, List.getElem?_append_right (by rw [hlen_ev]), hlen_ev,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, AC0GateOp.eval]
          exact (hev_w x).1
    | .orList cs, acc => by
        obtain ⟨⟨ex, heq, hlen_ex, hpure⟩, hlt_w, hval_w, ⟨hdep_w, hdepAll_w⟩, hev_w⟩ :=
          emitAltList_spec_aux cs acc
        set p := emitAltList cs acc
        have hres : emitAltFormula (.orList cs) acc = (p.1 ++ [.orGate p.2], p.1.length) := rfl
        rw [hres]; dsimp only
        have hlen_p : acc.length ≤ p.1.length := by rw [heq, List.length_append]; omega
        have hlen_dp : (ac0Depths p.1).length = p.1.length := ac0Depths_len p.1
        have hgate_val : (AC0GateOp.orGate p.2).valid n p.1.length = true := by
          simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq]
          exact hlt_w
        have hdep_gate : ac0GateDepth (ac0Depths p.1) (.orGate p.2) ≤
            AltFormula.maxDepth cs + 1 := by
          dsimp only [ac0GateDepth]
          have hfl := foldl_max_getD_le (ac0Depths p.1) p.2 0 (AltFormula.maxDepth cs)
            (Nat.zero_le _) hdep_w
          omega
        have hdep_end : (ac0Depths (p.1 ++ [.orGate p.2])).getD p.1.length 0 ≤
            AltFormula.maxDepth cs + 1 := by
          unfold ac0Depths; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (ac0Depths p.1 ++ [ac0GateDepth (ac0Depths p.1) (.orGate p.2)]).getD
            p.1.length 0 ≤ AltFormula.maxDepth cs + 1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_dp]),
            hlen_dp, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact hdep_gate
        refine ⟨⟨ex ++ [.orGate p.2], by rw [heq, List.append_assoc],
            by simp [AltFormula.nodeCount, hlen_ex],
            fun g hg => (List.mem_append.mp hg).elim (hpure g) (fun hm => by
              simp at hm; subst hm; intro _ h; cases h)⟩,
          by rw [List.length_append, List.length_singleton]; omega, ?_, ⟨hdep_end, ?_⟩, ?_⟩
        · intro i hi hge
          by_cases hlt : i < p.1.length
          · rw [List.getElem_append_left hlt]; exact hval_w i hlt hge
          · have hieq : i = p.1.length := by
              rw [List.length_append, List.length_singleton] at hi; omega
            subst hieq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
            exact hgate_val
        · intro i hge hlt
          by_cases hi1 : i < p.1.length
          · have hpref : (ac0Depths (p.1 ++ [.orGate p.2])).getD i 0 =
                (ac0Depths p.1).getD i 0 := by
              unfold ac0Depths; rw [List.foldl_append]
              exact ac0Depths_foldl_getD_lt [.orGate p.2] _ i
                (by rw [ac0Depths_foldl_len, List.length_nil, Nat.zero_add]; exact hi1)
            rw [hpref]
            dsimp only [AltFormula.depth]
            exact Nat.le_trans (hdepAll_w i hge hi1) (Nat.le_succ _)
          · have hieq : i = p.1.length := by
              rw [List.length_append, List.length_singleton] at hlt; omega
            subst hieq; exact hdep_end
        · intro x
          rw [ac0EvalGates_append]
          have hlen_ev : (ac0EvalGates (wordOfFun x) p.1 []).length = p.1.length := by
            rw [ac0EvalGates_len, List.length_nil, Nat.zero_add]
          change OracleCircuit.lookup (ac0EvalGates (wordOfFun x) p.1 [] ++
            [(AC0GateOp.orGate p.2).eval (wordOfFun x) (ac0EvalGates (wordOfFun x) p.1 [])])
            p.1.length = AltFormula.evalAny cs x
          simp only [OracleCircuit.lookup, List.getElem?_append_right (by rw [hlen_ev]), hlen_ev,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, AC0GateOp.eval]
          exact (hev_w x).2

  private theorem emitAltList_spec_aux {n : Nat} : ∀ (cs : List (AltFormula n)) (acc : List AC0GateOp),
      let res := emitAltList cs acc
      (∃ extra, res.1 = acc ++ extra ∧
        extra.length = AltFormula.nodeCountList cs ∧
        (∀ g ∈ extra, ∀ srcs, g ≠ .mod3 srcs)) ∧
      (∀ w ∈ res.2, w < res.1.length) ∧
      (∀ i (hi : i < res.1.length), acc.length ≤ i → (res.1[i]'hi).valid n i = true) ∧
      ((∀ w ∈ res.2, (ac0Depths res.1).getD w 0 ≤ AltFormula.maxDepth cs) ∧
        ∀ i, acc.length ≤ i → i < res.1.length →
          (ac0Depths res.1).getD i 0 ≤ AltFormula.maxDepth cs) ∧
      (∀ x : Fin n → Bool,
        res.2.all (fun w => OracleCircuit.lookup (ac0EvalGates (wordOfFun x) res.1 []) w) =
          AltFormula.evalAll cs x ∧
        res.2.any (fun w => OracleCircuit.lookup (ac0EvalGates (wordOfFun x) res.1 []) w) =
          AltFormula.evalAny cs x)
    | [], acc => by
        dsimp only [emitAltList, AltFormula.nodeCountList, AltFormula.maxDepth,
          AltFormula.evalAll, AltFormula.evalAny]
        refine ⟨⟨[], by simp, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩,
          fun _ h => False.elim (List.not_mem_nil h), ?_, ⟨?_, ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
        · intro i hi hge; omega
        · intro _ h; exact False.elim (List.not_mem_nil h)
        · intro i hge hlt; omega
    | c :: cs, acc => by
        obtain ⟨⟨ex1, heq1, hlen1, hpure1⟩, hw1, hval1, ⟨hdep1, hdepAll1⟩, hev1⟩ :=
          emitAltFormula_spec_aux c acc
        set p1 := emitAltFormula c acc
        obtain ⟨⟨ex2, heq2, hlen2, hpure2⟩, hws2, hval2, ⟨hdep2, hdepAll2⟩, hev2⟩ :=
          emitAltList_spec_aux cs p1.1
        set p2 := emitAltList cs p1.1
        have hres : emitAltList (c :: cs) acc = (p2.1, p1.2 :: p2.2) := rfl
        rw [hres]
        dsimp only [AltFormula.nodeCountList, AltFormula.maxDepth,
          AltFormula.evalAll, AltFormula.evalAny]
        have hlen_p1 : p1.1.length ≤ p2.1.length := by rw [heq2, List.length_append]; omega
        have hlen_acc : acc.length ≤ p1.1.length := by rw [heq1, List.length_append]; omega
        have hpref_dep : ∀ i, i < p1.1.length →
            (ac0Depths p2.1).getD i 0 = (ac0Depths p1.1).getD i 0 := by
          intro i hi; rw [heq2]; unfold ac0Depths; rw [List.foldl_append]
          exact ac0Depths_foldl_getD_lt ex2 _ i
            (by rw [ac0Depths_foldl_len, List.length_nil, Nat.zero_add]; exact hi)
        have hpref_ev : ∀ (x : Fin n → Bool) (i : Nat), i < p1.1.length →
            OracleCircuit.lookup (ac0EvalGates (wordOfFun x) p2.1 []) i =
            OracleCircuit.lookup (ac0EvalGates (wordOfFun x) p1.1 []) i := by
          intro x i hi; rw [heq2, ac0EvalGates_append]
          exact ac0EvalGates_lookup_lt (wordOfFun x) ex2 _ i
            (by rw [ac0EvalGates_len, List.length_nil, Nat.zero_add]; exact hi)
        refine ⟨⟨ex1 ++ ex2, by rw [heq2, heq1, List.append_assoc],
            by simp [hlen1, hlen2],
            fun g hg => (List.mem_append.mp hg).elim (hpure1 g) (hpure2 g)⟩,
          fun w hw => (List.mem_cons.mp hw).elim
            (fun h => h ▸ lt_of_lt_of_le hw1 hlen_p1) (hws2 w), ?_, ⟨?_, ?_⟩, ?_⟩
        · intro i hi hge
          by_cases hlt : i < p1.1.length
          · rw [list_getElem_of_eq heq2 i hi, List.getElem_append_left hlt]
            exact hval1 i hlt hge
          · exact hval2 i hi (by omega)
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · rw [hpref_dep _ hw1]
            exact Nat.le_trans hdep1 (Nat.le_max_left _ _)
          · exact Nat.le_trans (hdep2 w hw') (Nat.le_max_right _ _)
        · intro i hge hlt
          by_cases hi1 : i < p1.1.length
          · rw [hpref_dep i hi1]
            exact Nat.le_trans (hdepAll1 i hge hi1) (Nat.le_max_left _ _)
          · exact Nat.le_trans (hdepAll2 i (by omega) hlt) (Nat.le_max_right _ _)
        · intro x
          have h1 := hev1 x
          have h2 := hev2 x
          rw [List.all_cons, List.any_cons, hpref_ev x _ hw1, h1, h2.1, h2.2]
          exact ⟨rfl, rfl⟩
end

/-- Exact specification of `emitAltFormula`: pure `AC⁰` gate generation, acyclicity, depth bound
`≤ f.depth`, gate count `= f.nodeCount`, and input-for-input semantic equivalence. -/
theorem emitAltFormula_spec {n : Nat} (f : AltFormula n) (acc : List AC0GateOp) :
    let res := emitAltFormula f acc
    (∃ extra, res.1 = acc ++ extra ∧
      extra.length = f.nodeCount ∧
      (∀ g ∈ extra, ∀ srcs, g ≠ .mod3 srcs)) ∧
    res.2 < res.1.length ∧
    (∀ i (hi : i < res.1.length), acc.length ≤ i → (res.1[i]'hi).valid n i = true) ∧
    ((ac0Depths res.1).getD res.2 0 ≤ f.depth ∧
      ∀ i, acc.length ≤ i → i < res.1.length → (ac0Depths res.1).getD i 0 ≤ f.depth) ∧
    (∀ x : Fin n → Bool,
      OracleCircuit.lookup (ac0EvalGates (wordOfFun x) res.1 []) res.2 = f.eval x) :=
  emitAltFormula_spec_aux f acc

/-- Compiling any `f : AltFormula n` yields a well-formed, `mod3`-free `AC0Circuit` with
`varCount = n`, `gates.length = f.nodeCount`, `depth ≤ f.depth`, and exact evaluation `f.eval x`. -/
theorem toAC0Circuit_spec {n : Nat} (f : AltFormula n) :
    let C := f.toAC0Circuit
    C.WellFormed ∧ isPureAC0 C ∧ C.varCount = n ∧ C.gates.length = f.nodeCount ∧
    C.depth ≤ f.depth ∧ ∀ x : Fin n → Bool, C.eval (wordOfFun x) = f.eval x := by
  have ⟨⟨extra, heq, hlen, hpure⟩, hout, hval, ⟨_, hdepAll⟩, hev⟩ := emitAltFormula_spec f []
  rw [List.nil_append] at heq
  dsimp only [AltFormula.toAC0Circuit]
  refine ⟨⟨hout, fun i => hval i.val i.isLt (Nat.zero_le _)⟩,
    fun g hg => hpure g (by rwa [← heq]), rfl, by rwa [heq], ?_, hev⟩
  unfold AC0Circuit.depth
  apply foldl_max_le _ 0 f.depth (Nat.zero_le _)
  intro d hd
  obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd
  set ds := ac0Depths (emitAltFormula f []).1
  have hk0 : k < ds.length := hk
  have hdk0 : ds[k] = d := hdk
  have hlen_d : ds.length = (emitAltFormula f []).1.length := ac0Depths_len _
  have hk' : k < (emitAltFormula f []).1.length := by omega
  have hget : d = ds.getD k 0 := by
    rw [← hdk0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk0]
    rfl
  rw [hget]
  exact hdepAll k (Nat.zero_le _) hk'

/-- Binary encoding of a symbol `γ : Nat` in `ℓ` Boolean bits via LSB-first division/mod. -/
def encodeSym (ℓ : Nat) (γ : Nat) : Assignment ℓ :=
  fun b => (γ / 2 ^ b.val) % 2 == 1

/-- Two naturals `< 2 ^ ℓ` with identical `encodeSym ℓ` vectors are equal. -/
theorem encodeSym_nat_inj :
    ∀ {ℓ a b : Nat}, a < 2 ^ ℓ → b < 2 ^ ℓ → encodeSym ℓ a = encodeSym ℓ b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | ℓ + 1, a, b, ha, hb, heq => by
      have ha' : a / 2 < 2 ^ ℓ := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at ha; exact ha)
      have hb' : b / 2 < 2 ^ ℓ := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at hb; exact hb)
      have hlsb : a % 2 = b % 2 := by
        have h0 := congrFun heq ⟨0, Nat.zero_lt_succ _⟩
        dsimp only [encodeSym] at h0
        simp only [Nat.pow_zero, Nat.div_one] at h0
        have ha2 : a % 2 < 2 := Nat.mod_lt _ (by decide)
        have hb2 : b % 2 < 2 := Nat.mod_lt _ (by decide)
        cases ha_eq : a % 2 <;> cases hb_eq : b % 2 <;> simp_all
      have htail : encodeSym ℓ (a / 2) = encodeSym ℓ (b / 2) := by
        funext j
        have hj := congrFun heq j.succ
        dsimp only [encodeSym] at hj ⊢
        simpa [Nat.pow_succ', Nat.div_div_eq_div_mul, Nat.mul_comm] using hj
      have hdiv := encodeSym_nat_inj ha' hb' htail
      omega

/-- On `Fin (2 * s + 1)` when `2 * s + 1 ≤ 2 ^ ℓ`, `(fun γ => encodeSym ℓ γ.val)` is injective. -/
theorem encodeSym_inj {s ℓ : Nat} (h : 2 * s + 1 ≤ 2 ^ ℓ) :
    Function.Injective (fun γ : Fin (2 * s + 1) => encodeSym ℓ γ.val) := by
  intro γ₁ γ₂ heq
  exact Fin.ext (encodeSym_nat_inj (Nat.lt_of_lt_of_le γ₁.isLt h)
    (Nat.lt_of_lt_of_le γ₂.isLt h) heq)

/-- Totalized binary `Surj_{3s+1}` over `(3 * s + 1) * ℓ` Boolean bits (`TR20-180 §7.2`,
`[FMT21-E4]`): returns `true` iff every symbol `γ < 2 * s + 1` appears as `encodeSym ℓ γ.val`
in at least one of the `3 * s + 1` blocks; unused binary codes `≥ 2 * s + 1` match no `γ`. -/
def surjBin (s ℓ : Nat) (u : Assignment ((3 * s + 1) * ℓ)) : Bool :=
  decide (∀ γ : Fin (2 * s + 1), ∃ j : Fin (3 * s + 1),
    ∀ b : Fin ℓ, u (blockCoord j b) = encodeSym ℓ γ.val b)

/-- `surjBin s ℓ` agrees with `surjAlpha s` on every encoded tuple
`encodeSeq hℓ (fun γ => encodeSym ℓ γ.val) x`. -/
theorem surjBin_encodeSeq {s ℓ : Nat} (hℓ : 0 < ℓ) (h : 2 * s + 1 ≤ 2 ^ ℓ)
    (x : Fin (3 * s + 1) → Fin (2 * s + 1)) :
    surjBin s ℓ (encodeSeq hℓ (fun γ : Fin (2 * s + 1) => encodeSym ℓ γ.val) x) = surjAlpha s x := by
  unfold surjBin surjAlpha
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro hall γ
    obtain ⟨j, hj⟩ := hall γ
    refine ⟨j, encodeSym_inj h ?_⟩
    funext b
    have hjb := hj b
    dsimp only [encodeSeq, blockJoin] at hjb
    rw [blockIdx_blockCoord, blockOff_blockCoord] at hjb
    exact hjb
  · intro hall γ
    obtain ⟨j, hj⟩ := hall γ
    refine ⟨j, fun b => ?_⟩
    simp [encodeSeq, blockJoin, hj]

/-- `surjBin s ℓ` is `NonConstant` whenever `1 ≤ s`, `0 < ℓ`, and `2 * s + 1 ≤ 2 ^ ℓ`. -/
theorem surjBin_nonConstant {s ℓ : Nat} (hs : 1 ≤ s) (hℓ : 0 < ℓ) (h : 2 * s + 1 ≤ 2 ^ ℓ) :
    NonConstant (surjBin s ℓ) := by
  let xTrue : Fin (3 * s + 1) → Fin (2 * s + 1) := fun j =>
    if hj : j.val < 2 * s + 1 then ⟨j.val, hj⟩ else ⟨0, by omega⟩
  let xFalse : Fin (3 * s + 1) → Fin (2 * s + 1) := fun _ => ⟨0, by omega⟩
  refine ⟨encodeSeq hℓ (fun γ => encodeSym ℓ γ.val) xTrue,
    encodeSeq hℓ (fun γ => encodeSym ℓ γ.val) xFalse, ?_, ?_⟩
  · rw [surjBin_encodeSeq hℓ h xTrue, surjAlpha, decide_eq_true_eq]
    intro γ
    refine ⟨⟨γ.val, by omega⟩, ?_⟩
    ext; dsimp only [xTrue]; simp [γ.isLt]
  · rw [surjBin_encodeSeq hℓ h xFalse, surjAlpha, decide_eq_false_iff_not]
    intro hall
    obtain ⟨j, hj⟩ := hall ⟨1, by omega⟩
    have hval := congrArg Fin.val hj
    dsimp only [xFalse] at hval
    omega

/-- Depth-3 alternating `AND - OR - AND` formula computing `surjBin s ℓ`. -/
def surjPosAltFormula (s ℓ : Nat) : AltFormula ((3 * s + 1) * ℓ) :=
  .andList ((List.finRange (2 * s + 1)).map fun γ =>
    .orList ((List.finRange (3 * s + 1)).map fun j =>
      .andList ((List.finRange ℓ).map fun b =>
        .lit (blockCoord j b) (encodeSym ℓ γ.val b))))

/-- Depth-3 alternating `OR - AND - OR` De Morgan negation computing `!surjBin s ℓ`. -/
def surjNegAltFormula (s ℓ : Nat) : AltFormula ((3 * s + 1) * ℓ) :=
  .orList ((List.finRange (2 * s + 1)).map fun γ =>
    .andList ((List.finRange (3 * s + 1)).map fun j =>
      .orList ((List.finRange ℓ).map fun b =>
        .lit (blockCoord j b) (!(encodeSym ℓ γ.val b)))))

/-- Exact evaluation of `surjPosAltFormula s ℓ`: agrees with `surjBin s ℓ` on all assignments. -/
theorem surjPosAltFormula_eval (s ℓ : Nat) (u : Assignment ((3 * s + 1) * ℓ)) :
    (surjPosAltFormula s ℓ).eval u = surjBin s ℓ u := by
  dsimp only [surjPosAltFormula, AltFormula.eval, surjBin]
  apply Bool.eq_iff_iff.mpr
  rw [AltFormula.evalAll_eq, List.all_map, List.all_eq_true]
  simp only [Function.comp_apply, List.mem_finRange, true_implies, decide_eq_true_eq]
  constructor
  · intro h γ
    have hγ := h γ
    dsimp only [AltFormula.eval] at hγ
    rw [AltFormula.evalAny_eq, List.any_map, List.any_eq_true] at hγ
    obtain ⟨j, _, hj⟩ := hγ
    refine ⟨j, fun b => ?_⟩
    dsimp only [Function.comp_apply, AltFormula.eval] at hj
    rw [AltFormula.evalAll_eq, List.all_map, List.all_eq_true] at hj
    have hb := hj b (List.mem_finRange b)
    dsimp only [Function.comp_apply, AltFormula.eval] at hb
    cases hbit : encodeSym ℓ γ.val b <;> simp_all
  · intro hall γ
    dsimp only [AltFormula.eval]
    rw [AltFormula.evalAny_eq, List.any_map, List.any_eq_true]
    obtain ⟨j, hj⟩ := hall γ
    refine ⟨j, List.mem_finRange j, ?_⟩
    dsimp only [Function.comp_apply, AltFormula.eval]
    rw [AltFormula.evalAll_eq, List.all_map, List.all_eq_true]
    intro b _
    dsimp only [Function.comp_apply, AltFormula.eval]
    have hjb := hj b
    cases hbit : encodeSym ℓ γ.val b <;> simp_all

/-- Exact evaluation of `surjNegAltFormula s ℓ`: agrees with `!surjBin s ℓ` on all assignments. -/
theorem surjNegAltFormula_eval (s ℓ : Nat) (u : Assignment ((3 * s + 1) * ℓ)) :
    (surjNegAltFormula s ℓ).eval u = !(surjBin s ℓ u) := by
  cases hsurj : surjBin s ℓ u
  · simp only [Bool.not_false]
    dsimp only [surjNegAltFormula, AltFormula.eval]
    rw [AltFormula.evalAny_eq, List.any_map, List.any_eq_true]
    have hnot : ∃ γ : Fin (2 * s + 1), ∀ j : Fin (3 * s + 1),
        ∃ b : Fin ℓ, u (blockCoord j b) ≠ encodeSym ℓ γ.val b := by
      unfold surjBin at hsurj
      rw [decide_eq_false_iff_not, not_forall] at hsurj
      obtain ⟨γ, hγ⟩ := hsurj
      refine ⟨γ, fun j => ?_⟩
      have hj : ¬ ∀ b : Fin ℓ, u (blockCoord j b) = encodeSym ℓ γ.val b := fun hb => hγ ⟨j, hb⟩
      cases hdec : decide (∀ b : Fin ℓ, u (blockCoord j b) = encodeSym ℓ γ.val b)
      · rw [decide_eq_false_iff_not, not_forall] at hdec; exact hdec
      · rw [decide_eq_true_eq] at hdec; exact False.elim (hj hdec)
    obtain ⟨γ, hγ⟩ := hnot
    refine ⟨γ, List.mem_finRange γ, ?_⟩
    dsimp only [Function.comp_apply, AltFormula.eval]
    rw [AltFormula.evalAll_eq, List.all_map, List.all_eq_true]
    intro j _
    dsimp only [Function.comp_apply, AltFormula.eval]
    rw [AltFormula.evalAny_eq, List.any_map, List.any_eq_true]
    obtain ⟨b, hb⟩ := hγ j
    refine ⟨b, List.mem_finRange b, ?_⟩
    dsimp only [Function.comp_apply, AltFormula.eval]
    cases hbit : encodeSym ℓ γ.val b <;> simp_all
  · simp only [Bool.not_true, Bool.eq_false_iff]
    intro htrue
    dsimp only [surjNegAltFormula, AltFormula.eval] at htrue
    rw [AltFormula.evalAny_eq, List.any_map, List.any_eq_true] at htrue
    obtain ⟨γ, _, hγ⟩ := htrue
    unfold surjBin at hsurj
    rw [decide_eq_true_eq] at hsurj
    obtain ⟨j, hj⟩ := hsurj γ
    dsimp only [Function.comp_apply, AltFormula.eval] at hγ
    rw [AltFormula.evalAll_eq, List.all_map, List.all_eq_true] at hγ
    have hj_eval := hγ j (List.mem_finRange j)
    dsimp only [Function.comp_apply, AltFormula.eval] at hj_eval
    rw [AltFormula.evalAny_eq, List.any_map, List.any_eq_true] at hj_eval
    obtain ⟨b, _, hb⟩ := hj_eval
    dsimp only [Function.comp_apply, AltFormula.eval] at hb
    have hjb := hj b
    cases hbit : encodeSym ℓ γ.val b <;> simp_all

/-- Both `surjPosAltFormula s ℓ` and `surjNegAltFormula s ℓ` have alternating depth `≤ 3`. -/
theorem surjAltFormula_depth (s ℓ : Nat) :
    (surjPosAltFormula s ℓ).depth ≤ 3 ∧ (surjNegAltFormula s ℓ).depth ≤ 3 := by
  constructor
  · dsimp only [surjPosAltFormula, AltFormula.depth]
    refine Nat.succ_le_succ (AltFormula.maxDepth_le fun c hc => ?_)
    obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hc
    dsimp only [AltFormula.depth]
    refine Nat.succ_le_succ (AltFormula.maxDepth_le fun c' hc' => ?_)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc'
    dsimp only [AltFormula.depth]
    refine Nat.succ_le_succ (AltFormula.maxDepth_le fun l hl => ?_)
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hl
    exact Nat.zero_le _
  · dsimp only [surjNegAltFormula, AltFormula.depth]
    refine Nat.succ_le_succ (AltFormula.maxDepth_le fun c hc => ?_)
    obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hc
    dsimp only [AltFormula.depth]
    refine Nat.succ_le_succ (AltFormula.maxDepth_le fun c' hc' => ?_)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc'
    dsimp only [AltFormula.depth]
    refine Nat.succ_le_succ (AltFormula.maxDepth_le fun l hl => ?_)
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hl
    exact Nat.zero_le _

/-- Leaf and gate count bounds for `surjPosAltFormula s ℓ` and `surjNegAltFormula s ℓ`. -/
theorem surjAltFormula_size_bounds (s ℓ : Nat) :
    (surjPosAltFormula s ℓ).leafCount ≤ (2 * s + 1) * ((3 * s + 1) * ℓ) ∧
    (surjNegAltFormula s ℓ).leafCount ≤ (2 * s + 1) * ((3 * s + 1) * ℓ) ∧
    (surjPosAltFormula s ℓ).nodeCount ≤ 1 + (2 * s + 1) * (1 + (3 * s + 1) * (1 + 2 * ℓ)) ∧
    (surjNegAltFormula s ℓ).nodeCount ≤ 1 + (2 * s + 1) * (1 + (3 * s + 1) * (1 + 2 * ℓ)) := by
  have hleaf_in : ∀ (posFn : Fin (2 * s + 1) → Fin ℓ → Bool) (γ : Fin (2 * s + 1))
      (j : Fin (3 * s + 1)),
      AltFormula.leafCountList ((List.finRange ℓ).map fun b =>
        AltFormula.lit (blockCoord j b) (posFn γ b)) ≤ ℓ := by
    intro posFn γ j
    have h1 := AltFormula.leafCountList_le_mul ((List.finRange ℓ).map fun b =>
      AltFormula.lit (blockCoord j b) (posFn γ b)) 1 (fun c hc => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc; exact le_rfl)
    simpa [List.length_map, List.length_finRange] using h1
  have hnode_in : ∀ (posFn : Fin (2 * s + 1) → Fin ℓ → Bool) (γ : Fin (2 * s + 1))
      (j : Fin (3 * s + 1)),
      AltFormula.nodeCountList ((List.finRange ℓ).map fun b =>
        AltFormula.lit (blockCoord j b) (posFn γ b)) ≤ 2 * ℓ := by
    intro posFn γ j
    have h1 := AltFormula.nodeCountList_le_mul ((List.finRange ℓ).map fun b =>
      AltFormula.lit (blockCoord j b) (posFn γ b)) 2 (fun c hc => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
        cases posFn γ b <;> simp [AltFormula.nodeCount])
    simpa [List.length_map, List.length_finRange, Nat.mul_comm] using h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [surjPosAltFormula, AltFormula.leafCount]
    have h := AltFormula.leafCountList_le_mul ((List.finRange (2 * s + 1)).map fun γ =>
      .orList ((List.finRange (3 * s + 1)).map fun j =>
        .andList ((List.finRange ℓ).map fun b =>
          .lit (blockCoord j b) (encodeSym ℓ γ.val b)))) ((3 * s + 1) * ℓ) (fun c hc => by
      obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [AltFormula.leafCount]
      have h' := AltFormula.leafCountList_le_mul ((List.finRange (3 * s + 1)).map fun j =>
        .andList ((List.finRange ℓ).map fun b =>
          .lit (blockCoord j b) (encodeSym ℓ γ.val b))) ℓ (fun c' hc' => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc'
        exact hleaf_in (fun γ b => encodeSym ℓ γ.val b) γ j)
      simpa [List.length_map, List.length_finRange] using h')
    simpa [List.length_map, List.length_finRange] using h
  · dsimp only [surjNegAltFormula, AltFormula.leafCount]
    have h := AltFormula.leafCountList_le_mul ((List.finRange (2 * s + 1)).map fun γ =>
      .andList ((List.finRange (3 * s + 1)).map fun j =>
        .orList ((List.finRange ℓ).map fun b =>
          .lit (blockCoord j b) (!(encodeSym ℓ γ.val b))))) ((3 * s + 1) * ℓ) (fun c hc => by
      obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [AltFormula.leafCount]
      have h' := AltFormula.leafCountList_le_mul ((List.finRange (3 * s + 1)).map fun j =>
        .orList ((List.finRange ℓ).map fun b =>
          .lit (blockCoord j b) (!(encodeSym ℓ γ.val b)))) ℓ (fun c' hc' => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc'
        exact hleaf_in (fun γ b => !(encodeSym ℓ γ.val b)) γ j)
      simpa [List.length_map, List.length_finRange] using h')
    simpa [List.length_map, List.length_finRange] using h
  · dsimp only [surjPosAltFormula, AltFormula.nodeCount]
    have h := AltFormula.nodeCountList_le_mul ((List.finRange (2 * s + 1)).map fun γ =>
      .orList ((List.finRange (3 * s + 1)).map fun j =>
        .andList ((List.finRange ℓ).map fun b =>
          .lit (blockCoord j b) (encodeSym ℓ γ.val b))))
      (1 + (3 * s + 1) * (1 + 2 * ℓ)) (fun c hc => by
      obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [AltFormula.nodeCount]
      have h' := AltFormula.nodeCountList_le_mul ((List.finRange (3 * s + 1)).map fun j =>
        .andList ((List.finRange ℓ).map fun b =>
          .lit (blockCoord j b) (encodeSym ℓ γ.val b))) (1 + 2 * ℓ) (fun c' hc' => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc'
        have hi := hnode_in (fun γ b => encodeSym ℓ γ.val b) γ j
        dsimp only [AltFormula.nodeCount]; omega)
      simp only [List.length_map, List.length_finRange] at h'; omega)
    simp only [List.length_map, List.length_finRange] at h; omega
  · dsimp only [surjNegAltFormula, AltFormula.nodeCount]
    have h := AltFormula.nodeCountList_le_mul ((List.finRange (2 * s + 1)).map fun γ =>
      .andList ((List.finRange (3 * s + 1)).map fun j =>
        .orList ((List.finRange ℓ).map fun b =>
          .lit (blockCoord j b) (!(encodeSym ℓ γ.val b)))))
      (1 + (3 * s + 1) * (1 + 2 * ℓ)) (fun c hc => by
      obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [AltFormula.nodeCount]
      have h' := AltFormula.nodeCountList_le_mul ((List.finRange (3 * s + 1)).map fun j =>
        .orList ((List.finRange ℓ).map fun b =>
          .lit (blockCoord j b) (!(encodeSym ℓ γ.val b)))) (1 + 2 * ℓ) (fun c' hc' => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc'
        have hi := hnode_in (fun γ b => !(encodeSym ℓ γ.val b)) γ j
        dsimp only [AltFormula.nodeCount]; omega)
      simp only [List.length_map, List.length_finRange] at h'; omega)
    simp only [List.length_map, List.length_finRange] at h; omega

/-- Finite `s = 1`, `ℓ = 2` (`8`-bit, `256`-assignment) decidability sanity check confirming
exact agreement between `surjBin 1 2`, `surjPosAltFormula 1 2`, and `surjNegAltFormula 1 2`
together with their compiled pure `AC⁰` circuits. -/
theorem fmt21_s1_surj_witness :
    (∀ u : Assignment 8,
      (surjPosAltFormula 1 2).toAC0Circuit.eval (wordOfFun u) = surjBin 1 2 u ∧
      (surjNegAltFormula 1 2).toAC0Circuit.eval (wordOfFun u) = !(surjBin 1 2 u)) ∧
    (surjPosAltFormula 1 2).toAC0Circuit.depth ≤ 3 ∧
    (surjNegAltFormula 1 2).toAC0Circuit.depth ≤ 3 :=
  ⟨fun u => ⟨by rw [(toAC0Circuit_spec (surjPosAltFormula 1 2)).2.2.2.2.2 u,
        surjPosAltFormula_eval],
      by rw [(toAC0Circuit_spec (surjNegAltFormula 1 2)).2.2.2.2.2 u,
        surjNegAltFormula_eval]⟩,
   (toAC0Circuit_spec (surjPosAltFormula 1 2)).2.2.2.2.1.trans
      (surjAltFormula_depth 1 2).1,
   (toAC0Circuit_spec (surjNegAltFormula 1 2)).2.2.2.2.1.trans
      (surjAltFormula_depth 1 2).2⟩

/-- **`Lemma 7.7` (`TR20-180` `§7.2`, Full `Adv_s(SurjBin)` Lower Bound):**
For every `s ≥ 1` and `ℓ` with `2 * s + 1 ≤ 2 ^ ℓ` (with `0 < ℓ`),
`2 · (s + 1)² ≤ KhrH∞(surjAlpha s) ≤ Adv_s(surjBin s ℓ)`. -/
theorem fmt21_lemma7_7_surj_khrHInf {s ℓ : Nat} (hs : 1 ≤ s) (hℓ : 0 < ℓ)
    (h : 2 * s + 1 ≤ 2 ^ ℓ) :
    ((2 * (s + 1) ^ 2 : Nat) : ℝ) ≤ khrHInf (surjAlpha s) ∧
    khrHInf (surjAlpha s) ≤ advS (surjBin s ℓ) := by
  have hid : 2 * (s + 1) ^ 2 = (s + 1) * (2 * s + 2) := by
    rw [Nat.pow_two, Nat.mul_left_comm 2 (s + 1) (s + 1),
      show 2 * (s + 1) = 2 * s + 2 by omega]
  rw [hid]
  refine ⟨fmt21_surjAlpha_khrHInf_ge hs,
    fmt21_lemma6_12_khrHInf_le_advS hℓ (surjAlpha s)
      (fun γ : Fin (2 * s + 1) => encodeSym ℓ γ.val) (encodeSym_inj h) (surjBin s ℓ)
      (surjBin_encodeSeq hℓ h)⟩

/-! ## Section 3: `Theorem 7.6` Depth-5 `AC⁰` Cubic Formula LB, `Remark 7.8`, and `Theorem 7.9` -/

/-- Inverse of `encodeSym k`: converts a `k`-bit Boolean vector into a natural number `< 2 ^ k`. -/
def vecToNat : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | _ + 1, v => (if v 0 then 1 else 0) + 2 * vecToNat (fun i => v i.succ)

/-- `vecToNat v` always lies strictly below `2 ^ k`. -/
theorem vecToNat_lt : ∀ {k : Nat} (v : Fin k → Bool), vecToNat v < 2 ^ k
  | 0, _ => by simp [vecToNat]
  | k + 1, v => by
      have ih := vecToNat_lt (fun i => v i.succ)
      dsimp only [vecToNat]
      rw [Nat.pow_succ']
      cases v 0 <;> simp <;> omega

/-- Right-inverse property: `encodeSym k (vecToNat v) = v`. -/
theorem encodeSym_vecToNat :
    ∀ {k : Nat} (v : Fin k → Bool), encodeSym k (vecToNat v) = v
  | 0, v => funext (fun i => i.elim0)
  | k + 1, v => by
      funext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · dsimp only [encodeSym, vecToNat]
        simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one]
        cases v 0 <;> simp
      · have ih := congrFun (encodeSym_vecToNat (fun i => v i.succ)) j'
        dsimp only [encodeSym, vecToNat] at ih ⊢
        simp only [Fin.val_succ, Nat.pow_succ, Nat.mul_comm (2 ^ j'.val) 2,
          ← Nat.div_div_eq_div_mul]
        cases hv0 : v 0
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          rw [Nat.mul_div_right _ (by decide : 0 < 2)]
          exact ih
        · simp only [↓reduceIte, Nat.add_comm 1 (2 * vecToNat _)]
          rw [Nat.mul_add_div (by decide : 0 < 2), show 1 / 2 = 0 from rfl, Nat.add_zero]
          exact ih

private theorem vecToNat_encodeSym {k y : Nat} (hy : y < 2 ^ k) :
    vecToNat (encodeSym k y) = y :=
  encodeSym_nat_inj (vecToNat_lt _) hy (encodeSym_vecToNat _)

private theorem four_mul_le_pow2 {k : Nat} (hk : 4 ≤ k) : 4 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
      rw [Nat.pow_succ]
      omega

private theorem four_mul_sq_le_pow2 {k : Nat} (hk : 8 ≤ k) : 4 * k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
      have hj1 : 8 * j ≤ j * j := Nat.mul_le_mul_right j hj
      have hmul : (j + 1) * (j + 1) = j * j + (2 * j + 1) := by
        rw [Nat.mul_add, Nat.add_mul]; omega
      have hsq : (j + 1) ^ 2 ≤ 2 * j ^ 2 := by
        simp only [Nat.pow_two, hmul]; omega
      have hmul4 : 4 * (j + 1) ^ 2 ≤ 4 * j ^ 2 * 2 := by omega
      rw [Nat.pow_succ]
      exact Nat.le_trans hmul4 (Nat.mul_le_mul_right 2 ih)

private theorem two_mul_add_eight_le_pow2_sub_half_aux {t : Nat} (ht : 5 ≤ t) :
    4 * t + 8 ≤ 2 ^ t ∧ 4 * t + 10 ≤ 2 ^ (t + 1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ j _ ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

private theorem two_mul_add_eight_le_pow2_sub_half {k : Nat} (hk : 10 ≤ k) :
    2 * k + 8 ≤ 2 ^ (k - k / 2) := by
  obtain ⟨t, hk_eq | hk_eq, ht⟩ : ∃ t : Nat, (k = 2 * t ∨ k = 2 * t + 1) ∧ 5 ≤ t :=
    ⟨k / 2, by omega, by omega⟩
  · subst hk_eq
    have hsub : 2 * t - 2 * t / 2 = t := by omega
    rw [hsub]
    have hpow := (two_mul_add_eight_le_pow2_sub_half_aux ht).1
    omega
  · subst hk_eq
    have hsub : 2 * t + 1 - (2 * t + 1) / 2 = t + 1 := by omega
    rw [hsub]
    have := (two_mul_add_eight_le_pow2_sub_half_aux ht).2
    omega

/-- Alphabet size parameter `s = ⌊2^k / (4 * k)⌋` for `Theorem 7.6`. -/
def fmt21S (k : Nat) : Nat := 2 ^ k / (4 * k)

/-- Bit-width `ℓ = ⌊log₂(2 * s)⌋ + 1` satisfying `2 * s + 1 ≤ 2 ^ ℓ` for `1 ≤ s`. -/
def fmt21Ell (k : Nat) : Nat := Nat.log2 (2 * fmt21S k) + 1

/-- Total input length `N = (k + 1) * 2 ^ k` of the `Theorem 7.6` depth-5 `AC⁰` function. -/
def fmt21N (k : Nat) : Nat := (k + 1) * 2 ^ k

/-- Positivity of `fmt21S k` for `k ≥ 10`. -/
theorem fmt21S_pos {k : Nat} (hk : 10 ≤ k) : 1 ≤ fmt21S k := by
  dsimp only [fmt21S]
  exact Nat.div_pos (four_mul_le_pow2 (by omega)) (by omega)

/-- Positivity of `fmt21Ell k`. -/
theorem fmt21Ell_pos (k : Nat) : 1 ≤ fmt21Ell k := by
  dsimp only [fmt21Ell]; omega

/-- Bit-width sufficiency `2 * fmt21S k + 1 ≤ 2 ^ fmt21Ell k` for `k ≥ 10`. -/
theorem fmt21S_pow2_ell {k : Nat} (hk : 10 ≤ k) : 2 * fmt21S k + 1 ≤ 2 ^ fmt21Ell k := by
  have hs := fmt21S_pos hk
  by_contra hlt
  have hle : 2 ^ fmt21Ell k ≤ 2 * fmt21S k := by omega
  have hlog := (Nat.le_log2 (by omega : 2 * fmt21S k ≠ 0)).mpr hle
  dsimp only [fmt21Ell] at hlog
  omega

/-- Upper bound `fmt21Ell k ≤ k` for `k ≥ 10`. -/
theorem fmt21Ell_le_k {k : Nat} (hk : 10 ≤ k) : fmt21Ell k ≤ k := by
  have hs := fmt21S_pos hk
  have hmul : 4 * k * fmt21S k ≤ 2 ^ k := Nat.mul_div_le (2 ^ k) (4 * k)
  have h40 : 8 ≤ 4 * k := by omega
  have h8 : 4 * (2 * fmt21S k) ≤ 2 ^ k := by
    have hmul8 := Nat.mul_le_mul_right (fmt21S k) h40
    omega
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.pow_succ, Nat.mul_comm]
  rw [h2k] at h8
  have hlt : 2 * fmt21S k < 2 ^ (k - 1) := by omega
  have hnot : ¬ (k - 1 ≤ Nat.log2 (2 * fmt21S k)) := by
    intro hle
    have hpow := (Nat.le_log2 (by omega : 2 * fmt21S k ≠ 0)).mp hle
    omega
  dsimp only [fmt21Ell]
  omega

/-- Block-width sufficiency `(3 * fmt21S k + 1) * fmt21Ell k ≤ 2 ^ k` for `k ≥ 10`. -/
theorem fmt21_prefix_le_pow2 {k : Nat} (hk : 10 ≤ k) :
    (3 * fmt21S k + 1) * fmt21Ell k ≤ 2 ^ k := by
  have hs := fmt21S_pos hk
  have hell := fmt21Ell_le_k hk
  have hmul1 : (3 * fmt21S k + 1) * fmt21Ell k ≤ (4 * fmt21S k) * k :=
    Nat.mul_le_mul (by omega) hell
  have hmul2 : (4 * fmt21S k) * k = 4 * k * fmt21S k := by
    rw [Nat.mul_right_comm]
  have hmul3 : 4 * k * fmt21S k ≤ 2 ^ k := Nat.mul_div_le (2 ^ k) (4 * k)
  omega

private theorem fmt21_hard_half_le {k : Nat} (hk : 10 ≤ k) :
    2 ^ (k / 2) ≤ 2 ^ k / (2 * k + 8) := by
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  have hsub := two_mul_add_eight_le_pow2_sub_half hk
  have hmul := Nat.mul_le_mul_left (2 ^ (k / 2)) hsub
  have hexp : 2 ^ (k / 2) * 2 ^ (k - k / 2) = 2 ^ k := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.div_le_self k 2)]
  omega

private theorem fmt21_nat_log2_N_le {k : Nat} (hk : 10 ≤ k) :
    Nat.log2 (fmt21N k) ≤ 2 * k := by
  have hk4 := four_mul_le_pow2 (by omega : 4 ≤ k)
  have hN_le : fmt21N k ≤ 2 ^ (2 * k) := by
    dsimp only [fmt21N]
    have hk1 : k + 1 ≤ 2 ^ k := by omega
    have hmul := Nat.mul_le_mul_right (2 ^ k) hk1
    rw [← Nat.pow_add, show k + k = 2 * k by omega] at hmul
    exact hmul
  have hN_pos : 0 < fmt21N k := by
    dsimp only [fmt21N]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide : 0 < 2))
  have hnot : ¬ (2 * k + 1 ≤ Nat.log2 (fmt21N k)) := by
    intro hle
    have hpow := (Nat.le_log2 (by omega)).mp hle
    rw [Nat.pow_succ] at hpow
    have hpow_pos : 0 < 2 ^ (2 * k) := Nat.pow_pos (by decide : 0 < 2)
    omega
  omega

private theorem fmt21_advS_surj_nat_bound {k : Nat} (hk : 10 ≤ k) :
    2 ^ (2 * k) ≤ 8 * k ^ 2 * ((fmt21S k + 1) * (2 * fmt21S k + 2)) := by
  have hlt : 2 ^ k < 4 * k * (fmt21S k + 1) := by
    dsimp only [fmt21S]
    have h1 := Nat.lt_mul_div_succ (2 ^ k) (by omega : 0 < 4 * k)
    omega
  have hsq : 2 ^ (2 * k) ≤ (4 * k * (fmt21S k + 1)) * (4 * k * (fmt21S k + 1)) := by
    have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
      rw [← Nat.pow_add, show k + k = 2 * k by omega]
    rw [hpow]
    exact Nat.mul_le_mul (Nat.le_of_lt hlt) (Nat.le_of_lt hlt)
  have hid : 8 * k ^ 2 * ((fmt21S k + 1) * (2 * fmt21S k + 2)) =
      (4 * k * (fmt21S k + 1)) * (4 * k * (fmt21S k + 1)) := by
    have h2 : 2 * fmt21S k + 2 = 2 * (fmt21S k + 1) := by omega
    rw [h2, Nat.pow_two]
    calc 8 * (k * k) * ((fmt21S k + 1) * (2 * (fmt21S k + 1)))
        = (8 * 2) * ((k * k) * ((fmt21S k + 1) * (fmt21S k + 1))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = (4 * 4) * ((k * (fmt21S k + 1)) * (k * (fmt21S k + 1))) := by
            rw [show 8 * 2 = 4 * 4 from rfl]
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = (4 * k * (fmt21S k + 1)) * (4 * k * (fmt21S k + 1)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  omega

/-- Coordinate of truth-table bit `y : Fin (2 ^ k)` inside `Fin (fmt21N k)`. -/
def ttCoord (k : Nat) (y : Fin (2 ^ k)) : Fin (fmt21N k) :=
  ⟨y.val, by
    dsimp only [fmt21N]
    have hle : 2 ^ k ≤ (k + 1) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
    exact Nat.lt_of_lt_of_le y.isLt hle⟩

/-- Coordinate `(i + 1) * 2 ^ k + e` of block `i : Fin k` offset `e : Fin (2 ^ k)` inside
`Fin (fmt21N k)`. -/
def blkCoord (k : Nat) (i : Fin k) (e : Fin (2 ^ k)) : Fin (fmt21N k) :=
  ⟨(i.val + 1) * 2 ^ k + e.val, by
    dsimp only [fmt21N]
    have hi : i.val + 2 ≤ k + 1 := by omega
    have h1 : (i.val + 1) * 2 ^ k + e.val < (i.val + 2) * 2 ^ k := by
      rw [show i.val + 2 = (i.val + 1) + 1 by omega, Nat.add_mul (i.val + 1) 1 (2 ^ k),
        Nat.one_mul]
      exact Nat.add_lt_add_left e.isLt _
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hi)⟩

/-- Maps a `surjBin` input coordinate inside block `i : Fin k` into `Fin (fmt21N k)`. -/
def surjPrefixCoord (k : Nat) (hk : 10 ≤ k) (i : Fin k)
    (u : Fin ((3 * fmt21S k + 1) * fmt21Ell k)) : Fin (fmt21N k) :=
  blkCoord k i ⟨u.val, Nat.lt_of_lt_of_le u.isLt (fmt21_prefix_le_pow2 hk)⟩

/-- Rename input literals of an `AltFormula m` via a variable map `Fin m → Fin n`. -/
def liftAltFormula {m n : Nat} (map : Fin m → Fin n) : AltFormula m → AltFormula n
  | .const b => .const b
  | .lit j pos => .lit (map j) pos
  | .andList cs => .andList (cs.map (liftAltFormula map))
  | .orList cs => .orList (cs.map (liftAltFormula map))

mutual
  /-- Evaluation of a lifted `AltFormula` pulls back along `map`. -/
  theorem liftAltFormula_eval {m n : Nat} (map : Fin m → Fin n) :
      ∀ (f : AltFormula m) (x : Fin n → Bool),
        (liftAltFormula map f).eval x = f.eval (fun j => x (map j))
    | .const _, _ => by simp [liftAltFormula, AltFormula.eval]
    | .lit _ _, _ => by simp [liftAltFormula, AltFormula.eval]
    | .andList cs, x => by
        simp only [liftAltFormula, AltFormula.eval]
        exact liftAltFormula_evalAll map cs x
    | .orList cs, x => by
        simp only [liftAltFormula, AltFormula.eval]
        exact liftAltFormula_evalAny map cs x

  /-- Conjunction-list evaluation of `liftAltFormula`. -/
  theorem liftAltFormula_evalAll {m n : Nat} (map : Fin m → Fin n) :
      ∀ (cs : List (AltFormula m)) (x : Fin n → Bool),
        AltFormula.evalAll (cs.map (liftAltFormula map)) x =
          AltFormula.evalAll cs (fun j => x (map j))
    | [], _ => by simp [AltFormula.evalAll]
    | c :: cs, x => by
        simp only [List.map_cons, AltFormula.evalAll,
          liftAltFormula_eval map c x, liftAltFormula_evalAll map cs x]

  /-- Disjunction-list evaluation of `liftAltFormula`. -/
  theorem liftAltFormula_evalAny {m n : Nat} (map : Fin m → Fin n) :
      ∀ (cs : List (AltFormula m)) (x : Fin n → Bool),
        AltFormula.evalAny (cs.map (liftAltFormula map)) x =
          AltFormula.evalAny cs (fun j => x (map j))
    | [], _ => by simp [AltFormula.evalAny]
    | c :: cs, x => by
        simp only [List.map_cons, AltFormula.evalAny,
          liftAltFormula_eval map c x, liftAltFormula_evalAny map cs x]
end

mutual
  /-- Variable renaming preserves `AltFormula.depth`. -/
  theorem liftAltFormula_depth {m n : Nat} (map : Fin m → Fin n) :
      ∀ f : AltFormula m, (liftAltFormula map f).depth = f.depth
    | .const _ => by simp [liftAltFormula, AltFormula.depth]
    | .lit _ _ => by simp [liftAltFormula, AltFormula.depth]
    | .andList cs => by
        simp only [liftAltFormula, AltFormula.depth, liftAltFormula_maxDepth map cs]
    | .orList cs => by
        simp only [liftAltFormula, AltFormula.depth, liftAltFormula_maxDepth map cs]

  /-- Variable renaming preserves `AltFormula.maxDepth`. -/
  theorem liftAltFormula_maxDepth {m n : Nat} (map : Fin m → Fin n) :
      ∀ cs : List (AltFormula m),
        AltFormula.maxDepth (cs.map (liftAltFormula map)) = AltFormula.maxDepth cs
    | [] => by simp [AltFormula.maxDepth]
    | c :: cs => by
        simp only [List.map_cons, AltFormula.maxDepth,
          liftAltFormula_depth map c, liftAltFormula_maxDepth map cs]
end

mutual
  /-- Variable renaming preserves `AltFormula.nodeCount`. -/
  theorem liftAltFormula_nodeCount {m n : Nat} (map : Fin m → Fin n) :
      ∀ f : AltFormula m, (liftAltFormula map f).nodeCount = f.nodeCount
    | .const _ => by simp [liftAltFormula, AltFormula.nodeCount]
    | .lit _ pos => by cases pos <;> simp [liftAltFormula, AltFormula.nodeCount]
    | .andList cs => by
        simp only [liftAltFormula, AltFormula.nodeCount, liftAltFormula_nodeCountList map cs]
    | .orList cs => by
        simp only [liftAltFormula, AltFormula.nodeCount, liftAltFormula_nodeCountList map cs]

  /-- Variable renaming preserves `AltFormula.nodeCountList`. -/
  theorem liftAltFormula_nodeCountList {m n : Nat} (map : Fin m → Fin n) :
      ∀ cs : List (AltFormula m),
        AltFormula.nodeCountList (cs.map (liftAltFormula map)) = AltFormula.nodeCountList cs
    | [] => by simp [AltFormula.nodeCountList]
    | c :: cs => by
        simp only [List.map_cons, AltFormula.nodeCountList,
          liftAltFormula_nodeCount map c, liftAltFormula_nodeCountList map cs]
end

mutual
  /-- Variable renaming preserves `AltFormula.leafCount`. -/
  theorem liftAltFormula_leafCount {m n : Nat} (map : Fin m → Fin n) :
      ∀ f : AltFormula m, (liftAltFormula map f).leafCount = f.leafCount
    | .const _ => by simp [liftAltFormula, AltFormula.leafCount]
    | .lit _ _ => by simp [liftAltFormula, AltFormula.leafCount]
    | .andList cs => by
        simp only [liftAltFormula, AltFormula.leafCount, liftAltFormula_leafCountList map cs]
    | .orList cs => by
        simp only [liftAltFormula, AltFormula.leafCount, liftAltFormula_leafCountList map cs]

  /-- Variable renaming preserves `AltFormula.leafCountList`. -/
  theorem liftAltFormula_leafCountList {m n : Nat} (map : Fin m → Fin n) :
      ∀ cs : List (AltFormula m),
        AltFormula.leafCountList (cs.map (liftAltFormula map)) = AltFormula.leafCountList cs
    | [] => by simp [AltFormula.leafCountList]
    | c :: cs => by
        simp only [List.map_cons, AltFormula.leafCountList,
          liftAltFormula_leafCount map c, liftAltFormula_leafCountList map cs]
end

/-- Target Boolean function `Andreev_{k} ⋄ Surj` on `fmt21N k = (k + 1) * 2 ^ k` inputs
(`TR20-180 §7.2`, `Theorem 7.6`). -/
def andreevSurjSpec (k : Nat) (hk : 10 ≤ k) (z : Assignment (fmt21N k)) : Bool :=
  let y : Fin (2 ^ k) :=
    ⟨vecToNat (fun i : Fin k => surjBin (fmt21S k) (fmt21Ell k)
      (fun u => z (surjPrefixCoord k hk i u))), vecToNat_lt _⟩
  z (ttCoord k y)

/-- Explicit depth-5 (`OR_y - AND_i - (AND_γ / OR_γ) - (OR_j / AND_j) - (AND_b / OR_b)`)
alternating formula computing `andreevSurjSpec k hk` (`[FMT21-E4]`). -/
def andreevSurjAltFormula (k : Nat) (hk : 10 ≤ k) : AltFormula (fmt21N k) :=
  .orList ((List.finRange (2 ^ k)).map fun y =>
    .andList (.lit (ttCoord k y) true ::
      (List.finRange k).map fun i =>
        if encodeSym k y.val i then
          liftAltFormula (surjPrefixCoord k hk i) (surjPosAltFormula (fmt21S k) (fmt21Ell k))
        else
          liftAltFormula (surjPrefixCoord k hk i) (surjNegAltFormula (fmt21S k) (fmt21Ell k))))

/-- Live pure `AC0Circuit` obtained by compiling `andreevSurjAltFormula k hk`. -/
def andreevSurjAC0Circuit (k : Nat) (hk : 10 ≤ k) : AC0Circuit :=
  (andreevSurjAltFormula k hk).toAC0Circuit

/-- Exact evaluation of `andreevSurjAltFormula k hk` on every assignment `z`. -/
theorem andreevSurjAltFormula_eval (k : Nat) (hk : 10 ≤ k) (z : Assignment (fmt21N k)) :
    (andreevSurjAltFormula k hk).eval z = andreevSurjSpec k hk z := by
  let sel : Fin k → Bool := fun i =>
    surjBin (fmt21S k) (fmt21Ell k) (fun u => z (surjPrefixCoord k hk i u))
  let y₀ : Fin (2 ^ k) := ⟨vecToNat sel, vecToNat_lt sel⟩
  have hbranch : ∀ y : Fin (2 ^ k),
      (AltFormula.andList (.lit (ttCoord k y) true ::
        (List.finRange k).map fun i =>
          if encodeSym k y.val i then
            liftAltFormula (surjPrefixCoord k hk i) (surjPosAltFormula (fmt21S k) (fmt21Ell k))
          else
            liftAltFormula (surjPrefixCoord k hk i) (surjNegAltFormula (fmt21S k) (fmt21Ell k)))).eval z =
        (z (ttCoord k y) && decide (y = y₀)) := by
    intro y
    dsimp only [AltFormula.eval, AltFormula.evalAll]
    rw [AltFormula.evalAll_eq, List.all_map, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, List.all_eq_true, Function.comp_apply, List.mem_finRange,
      true_implies, decide_eq_true_eq]
    constructor
    · rintro ⟨htt, hsel⟩
      refine ⟨htt, Fin.ext ?_⟩
      have heq_vec : sel = encodeSym k y.val := by
        funext i
        have hi := hsel i
        split_ifs at hi with hbit
        · rw [liftAltFormula_eval, surjPosAltFormula_eval] at hi
          exact hi.trans hbit.symm
        · rw [liftAltFormula_eval, surjNegAltFormula_eval] at hi
          have hbf : encodeSym k y.val i = false := Bool.eq_false_iff.mpr hbit
          have hsbf : sel i = false := by
            cases hs' : sel i <;> simp_all [sel]
          exact hsbf.trans hbf.symm
      have hinj := encodeSym_nat_inj (vecToNat_lt sel) y.isLt
        ((encodeSym_vecToNat sel).trans heq_vec)
      exact hinj.symm
    · rintro ⟨htt, rfl⟩
      refine ⟨htt, fun i => ?_⟩
      dsimp only [y₀]
      have hbit_eq : encodeSym k (vecToNat sel) i = sel i := congrFun (encodeSym_vecToNat sel) i
      split_ifs with hbit
      · rw [liftAltFormula_eval, surjPosAltFormula_eval]
        exact hbit_eq.symm.trans hbit
      · rw [liftAltFormula_eval, surjNegAltFormula_eval]
        have hbf : sel i = false := by rw [← hbit_eq]; exact Bool.eq_false_iff.mpr hbit
        exact (by rw [hbf]; rfl : (!sel i) = true)
  cases hspec : andreevSurjSpec k hk z
  · rw [Bool.eq_false_iff]
    dsimp only [andreevSurjAltFormula, AltFormula.eval]
    intro hne
    rw [AltFormula.evalAny_eq, List.any_map, List.any_eq_true] at hne
    obtain ⟨y, _, hy⟩ := hne
    dsimp only [Function.comp_apply] at hy
    rw [hbranch y] at hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨htt, rfl⟩ := hy
    dsimp only [andreevSurjSpec] at hspec
    change z (ttCoord k y₀) = false at hspec
    rw [htt] at hspec
    cases hspec
  · dsimp only [andreevSurjAltFormula, AltFormula.eval]
    rw [AltFormula.evalAny_eq, List.any_map, List.any_eq_true]
    refine ⟨y₀, List.mem_finRange y₀, ?_⟩
    dsimp only [Function.comp_apply]
    rw [hbranch y₀]
    dsimp only [andreevSurjSpec] at hspec
    change z (ttCoord k y₀) = true at hspec
    simp [hspec]

/-- Alternating depth bound: `(andreevSurjAltFormula k hk).depth ≤ 5` (`[FMT21-E4]`). -/
theorem andreevSurjAltFormula_depth (k : Nat) (hk : 10 ≤ k) :
    (andreevSurjAltFormula k hk).depth ≤ 5 := by
  dsimp only [andreevSurjAltFormula, AltFormula.depth]
  refine Nat.succ_le_succ (AltFormula.maxDepth_le fun branch hb => ?_)
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
  dsimp only [AltFormula.depth]
  refine Nat.succ_le_succ (AltFormula.maxDepth_le fun child hc => ?_)
  rcases List.mem_cons.mp hc with rfl | hrest
  · exact Nat.zero_le _
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrest
    split_ifs
    · rw [liftAltFormula_depth]; exact (surjAltFormula_depth _ _).1
    · rw [liftAltFormula_depth]; exact (surjAltFormula_depth _ _).2

/-- Exact gate-count and leaf-count upper bounds for `andreevSurjAltFormula k hk`. -/
theorem andreevSurjAltFormula_size_bounds (k : Nat) (hk : 10 ≤ k) :
    (andreevSurjAltFormula k hk).nodeCount ≤ 5 * 2 ^ (3 * k) ∧
    (andreevSurjAltFormula k hk).leafCount ≤ 2 ^ (3 * k) := by
  set s := fmt21S k
  set ℓ := fmt21Ell k
  have hs1 : 1 ≤ s := fmt21S_pos hk
  have hell1 : 1 ≤ ℓ := fmt21Ell_pos k
  have hellk : ℓ ≤ k := fmt21Ell_le_k hk
  have h4ks : 4 * k * s ≤ 2 ^ k := Nat.mul_div_le (2 ^ k) (4 * k)
  have hpow1 : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  have h2k_pow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
    rw [← Nat.pow_add, show k + k = 2 * k by omega]
  have h3k_pow : 2 ^ (3 * k) = 2 ^ k * 2 ^ (2 * k) := by
    rw [← Nat.pow_add, show k + 2 * k = 3 * k by omega]
  have hsz := surjAltFormula_size_bounds s ℓ
  have hsurj_nc : 1 + (2 * s + 1) * (1 + (3 * s + 1) * (1 + 2 * ℓ)) ≤ 12 * s * 2 ^ k + 1 := by
    have ha : (3 * s + 1) * (1 + 2 * ℓ) ≤ 3 * 2 ^ k := by
      have h1 : (3 * s + 1) * (1 + 2 * ℓ) ≤ (4 * s) * (3 * k) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : (4 * s) * (3 * k) = 3 * (4 * k * s) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      omega
    have hb : (2 * s + 1) * (1 + (3 * s + 1) * (1 + 2 * ℓ)) ≤ (3 * s) * (4 * 2 ^ k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hc : (3 * s) * (4 * 2 ^ k) = 12 * s * 2 ^ k := by
      calc (3 * s) * (4 * 2 ^ k)
          = 3 * (s * (4 * 2 ^ k)) := Nat.mul_assoc 3 s (4 * 2 ^ k)
        _ = 3 * (4 * (s * 2 ^ k)) := by rw [Nat.mul_left_comm s 4 (2 ^ k)]
        _ = (3 * 4) * (s * 2 ^ k) := (Nat.mul_assoc 3 4 (s * 2 ^ k)).symm
        _ = 12 * s * 2 ^ k := by rw [show 3 * 4 = 12 from rfl, Nat.mul_assoc]
    omega
  have hk_add2 : k + 2 ≤ 2 ^ (2 * k) := by
    have hk4 := four_mul_le_pow2 (by omega : 4 ≤ k)
    have h1 : k + 2 ≤ 2 ^ k := by omega
    have h2 : 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.le_mul_of_pos_left _ hpow1
    omega
  have hnode_branch : ∀ c ∈ (List.finRange (2 ^ k)).map (fun y =>
      AltFormula.andList (.lit (ttCoord k y) true ::
        (List.finRange k).map fun i =>
          if encodeSym k y.val i then
            liftAltFormula (surjPrefixCoord k hk i) (surjPosAltFormula s ℓ)
          else
            liftAltFormula (surjPrefixCoord k hk i) (surjNegAltFormula s ℓ))),
      c.nodeCount ≤ 4 * 2 ^ (2 * k) := by
    intro c hc
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hc
    dsimp only [AltFormula.nodeCount, AltFormula.nodeCountList]
    have htail : AltFormula.nodeCountList ((List.finRange k).map fun i =>
        if encodeSym k y.val i then
          liftAltFormula (surjPrefixCoord k hk i) (surjPosAltFormula s ℓ)
        else
          liftAltFormula (surjPrefixCoord k hk i) (surjNegAltFormula s ℓ)) ≤
        k * (12 * s * 2 ^ k + 1) := by
      have h1 := AltFormula.nodeCountList_le_mul ((List.finRange k).map fun i =>
        if encodeSym k y.val i then
          liftAltFormula (surjPrefixCoord k hk i) (surjPosAltFormula s ℓ)
        else
          liftAltFormula (surjPrefixCoord k hk i) (surjNegAltFormula s ℓ)) (12 * s * 2 ^ k + 1)
        (fun ch hch => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hch
          split_ifs
          · rw [liftAltFormula_nodeCount]; exact Nat.le_trans hsz.2.2.1 hsurj_nc
          · rw [liftAltFormula_nodeCount]; exact Nat.le_trans hsz.2.2.2 hsurj_nc)
      simpa [List.length_map, List.length_finRange] using h1
    have hmul_k : k * (12 * s * 2 ^ k + 1) = 3 * (4 * k * s) * 2 ^ k + k := by
      rw [Nat.mul_add, Nat.mul_one]
      have hid : k * (12 * s * 2 ^ k) = 3 * (4 * k * s) * 2 ^ k := by
        calc k * (12 * s * 2 ^ k)
            = k * ((3 * (4 * s)) * 2 ^ k) := by
                rw [show 12 = 3 * 4 from rfl, Nat.mul_assoc 3 4 s]
          _ = (k * (3 * (4 * s))) * 2 ^ k := (Nat.mul_assoc _ _ _).symm
          _ = (3 * (k * (4 * s))) * 2 ^ k := by rw [Nat.mul_left_comm k 3 (4 * s)]
          _ = (3 * (4 * (k * s))) * 2 ^ k := by rw [Nat.mul_left_comm k 4 s]
          _ = 3 * (4 * k * s) * 2 ^ k := by rw [Nat.mul_assoc 4 k s]
      rw [hid]
    have hmul_3 : 3 * (4 * k * s) * 2 ^ k ≤ 3 * 2 ^ (2 * k) := by
      have h1 : 3 * (4 * k * s) ≤ 3 * 2 ^ k := Nat.mul_le_mul_left 3 h4ks
      calc 3 * (4 * k * s) * 2 ^ k
          ≤ (3 * 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) h1
        _ = 3 * (2 ^ k * 2 ^ k) := Nat.mul_assoc 3 (2 ^ k) (2 ^ k)
        _ = 3 * 2 ^ (2 * k) := by rw [← h2k_pow]
    have hlit : (AltFormula.lit (ttCoord k y) true).nodeCount = 1 := rfl
    omega
  have hleaf_branch : ∀ c ∈ (List.finRange (2 ^ k)).map (fun y =>
      AltFormula.andList (.lit (ttCoord k y) true ::
        (List.finRange k).map fun i =>
          if encodeSym k y.val i then
            liftAltFormula (surjPrefixCoord k hk i) (surjPosAltFormula s ℓ)
          else
            liftAltFormula (surjPrefixCoord k hk i) (surjNegAltFormula s ℓ))),
      c.leafCount ≤ 2 ^ (2 * k) := by
    intro c hc
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hc
    dsimp only [AltFormula.leafCount, AltFormula.leafCountList]
    have hpre := fmt21_prefix_le_pow2 hk
    have hsurj_lc : (2 * s + 1) * ((3 * s + 1) * ℓ) ≤ 3 * s * 2 ^ k := by
      have h1 := Nat.mul_le_mul (by omega : 2 * s + 1 ≤ 3 * s) hpre
      simpa [Nat.mul_assoc] using h1
    have htail : AltFormula.leafCountList ((List.finRange k).map fun i =>
        if encodeSym k y.val i then
          liftAltFormula (surjPrefixCoord k hk i) (surjPosAltFormula s ℓ)
        else
          liftAltFormula (surjPrefixCoord k hk i) (surjNegAltFormula s ℓ)) ≤
        k * (3 * s * 2 ^ k) := by
      have h1 := AltFormula.leafCountList_le_mul ((List.finRange k).map fun i =>
        if encodeSym k y.val i then
          liftAltFormula (surjPrefixCoord k hk i) (surjPosAltFormula s ℓ)
        else
          liftAltFormula (surjPrefixCoord k hk i) (surjNegAltFormula s ℓ)) (3 * s * 2 ^ k)
        (fun ch hch => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hch
          split_ifs
          · rw [liftAltFormula_leafCount]; exact Nat.le_trans hsz.1 hsurj_lc
          · rw [liftAltFormula_leafCount]; exact Nat.le_trans hsz.2.1 hsurj_lc)
      simpa [List.length_map, List.length_finRange] using h1
    have h4mul : 4 * (1 + k * (3 * s * 2 ^ k)) ≤ 4 * 2 ^ (2 * k) := by
      have h1 : 4 * (k * (3 * s * 2 ^ k)) = 3 * (4 * k * s) * 2 ^ k := by
        calc 4 * (k * (3 * s * 2 ^ k))
            = (4 * k) * ((3 * s) * 2 ^ k) := (Nat.mul_assoc 4 k (3 * s * 2 ^ k)).symm
          _ = ((4 * k) * (3 * s)) * 2 ^ k := (Nat.mul_assoc (4 * k) (3 * s) (2 ^ k)).symm
          _ = 3 * (4 * k * s) * 2 ^ k := by rw [Nat.mul_left_comm (4 * k) 3 s]
      have ha : 3 * (4 * k * s) ≤ 3 * 2 ^ k := Nat.mul_le_mul_left 3 h4ks
      have hb : 3 * (4 * k * s) * 2 ^ k ≤ 3 * 2 ^ (2 * k) := calc
        3 * (4 * k * s) * 2 ^ k
            ≤ (3 * 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) ha
        _ = 3 * (2 ^ k * 2 ^ k) := Nat.mul_assoc 3 (2 ^ k) (2 ^ k)
        _ = 3 * 2 ^ (2 * k) := by rw [← h2k_pow]
      have hk4 : 4 ≤ 2 ^ (2 * k) := by omega
      omega
    have hlit : (AltFormula.lit (ttCoord k y) true).leafCount = 1 := rfl
    omega
  constructor
  · dsimp only [s, ℓ] at hnode_branch
    dsimp only [andreevSurjAltFormula, AltFormula.nodeCount]
    have h1 := AltFormula.nodeCountList_le_mul _ (4 * 2 ^ (2 * k)) hnode_branch
    simp only [List.length_map, List.length_finRange] at h1
    have h2 : 2 ^ k * (4 * 2 ^ (2 * k)) = 4 * 2 ^ (3 * k) := by
      rw [Nat.mul_left_comm, ← h3k_pow]
    have hpow3 : 1 ≤ 2 ^ (3 * k) := Nat.pow_pos (by decide : 0 < 2)
    omega
  · dsimp only [s, ℓ] at hleaf_branch
    dsimp only [andreevSurjAltFormula, AltFormula.leafCount]
    have h1 := AltFormula.leafCountList_le_mul _ (2 ^ (2 * k)) hleaf_branch
    simp only [List.length_map, List.length_finRange] at h1
    rw [← h3k_pow] at h1
    exact h1

/-- **`Theorem 7.6` (`AC⁰` Upper Bound, Depth 5 `[FMT21-E4]`):**
For every `k ≥ 10`, `andreevSurjAC0Circuit k hk` is a well-formed, `mod3`-free `AC0Circuit`
on `N = (k + 1) * 2 ^ k` inputs with depth `≤ 5`, gate count `≤ 5 · 2^(3k)`,
`C.gates.length · (log₂ N)³ ≤ 40 · N³` (i.e. `O(N³ / log³ N)`), computing `andreevSurjSpec k hk`. -/
theorem fmt21_thm7_6_ac0_upper_bound {k : Nat} (hk : 10 ≤ k) :
    let C := andreevSurjAC0Circuit k hk
    let N := fmt21N k
    C.WellFormed ∧ isPureAC0 C ∧ C.varCount = N ∧
    C.depth ≤ 5 ∧ C.gates.length ≤ 5 * 2 ^ (3 * k) ∧
    C.gates.length * (Nat.log2 N) ^ 3 ≤ 40 * N ^ 3 ∧
    ∀ z : Assignment N, C.eval (wordOfFun z) = andreevSurjSpec k hk z := by
  have ⟨hwf, hpure, hvc, hlen, hdep, hev⟩ := toAC0Circuit_spec (andreevSurjAltFormula k hk)
  have hsz := andreevSurjAltFormula_size_bounds k hk
  have hdepth := andreevSurjAltFormula_depth k hk
  have hgates : (andreevSurjAC0Circuit k hk).gates.length ≤ 5 * 2 ^ (3 * k) := by
    dsimp only [andreevSurjAC0Circuit]; omega
  have hlog : Nat.log2 (fmt21N k) ≤ 2 * k := fmt21_nat_log2_N_le hk
  have hlog3 : (Nat.log2 (fmt21N k)) ^ 3 ≤ 8 * k ^ 3 := by
    have h1 := Nat.pow_le_pow_left hlog 3
    have h2 : (2 * k) ^ 3 = 8 * k ^ 3 := by
      rw [Nat.mul_pow]
    omega
  have hmul_ub : (andreevSurjAC0Circuit k hk).gates.length * (Nat.log2 (fmt21N k)) ^ 3 ≤
      40 * (fmt21N k) ^ 3 := by
    have h1 := Nat.mul_le_mul hgates hlog3
    have hk_le : k ≤ k + 1 := Nat.le_succ k
    have hk3_le : k ^ 3 ≤ (k + 1) ^ 3 := Nat.pow_le_pow_left hk_le 3
    have h3k : (2 ^ k) ^ 3 = 2 ^ (3 * k) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    have hN3 : (fmt21N k) ^ 3 = (k + 1) ^ 3 * 2 ^ (3 * k) := by
      dsimp only [fmt21N]; rw [Nat.mul_pow, h3k]
    have h2 : 5 * 2 ^ (3 * k) * (8 * k ^ 3) = 40 * (k ^ 3 * 2 ^ (3 * k)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have h3 : 40 * (k ^ 3 * 2 ^ (3 * k)) ≤ 40 * ((k + 1) ^ 3 * 2 ^ (3 * k)) :=
      Nat.mul_le_mul_left 40 (Nat.mul_le_mul_right _ hk3_le)
    calc (andreevSurjAC0Circuit k hk).gates.length * (Nat.log2 (fmt21N k)) ^ 3
        ≤ 5 * 2 ^ (3 * k) * (8 * k ^ 3) := h1
      _ = 40 * (k ^ 3 * 2 ^ (3 * k)) := h2
      _ ≤ 40 * ((k + 1) ^ 3 * 2 ^ (3 * k)) := h3
      _ = 40 * (fmt21N k) ^ 3 := by rw [← hN3]
  refine ⟨hwf, hpure, hvc, Nat.le_trans hdep hdepth, hgates, hmul_ub, fun z => ?_⟩
  dsimp only [andreevSurjAC0Circuit]
  rw [hev z, andreevSurjAltFormula_eval k hk z]

/-- **`Theorem 7.6` Explicit Near-Cubic De Morgan Formula Lower Bound:**
For every `k ≥ 10`, with `N = (k + 1) * 2 ^ k`,
`N^{3 - 27 / √(k / 2)} ≤ 1482752 · k^8 · minLeafSize (andreevSurjSpec k hk)`. -/
theorem fmt21_thm7_6_explicit_lb {k : Nat} (hk : 10 ≤ k) :
    ((fmt21N k : ℝ) ^ (3 - 27 / (Nat.sqrt (k / 2) : ℝ))) ≤
      1482752 * (k : ℝ) ^ 8 * (minLeafSize (andreevSurjSpec k hk) : ℝ) := by
  set s := fmt21S k
  set ℓ := fmt21Ell k
  set N := fmt21N k
  obtain ⟨f, hf_hard⟩ := exists_hard_truthTable (by omega : 4 ≤ k)
  have hlog2k : 2 * Nat.log 2 k + 8 ≤ 2 * k + 8 := by
    have h := Nat.log_le_self 2 k; omega
  have hLf_ge : 2 ^ k / (2 * k + 8) ≤ minLeafSize f :=
    Nat.le_trans (Nat.div_le_div_left hlog2k (by omega : 0 < 2 * Nat.log 2 k + 8)) hf_hard
  have hhalf : 2 ^ (k / 2) ≤ minLeafSize f :=
    Nat.le_trans (fmt21_hard_half_le hk) hLf_ge
  have h2pow_half : 2 ≤ 2 ^ (k / 2) := by
    have h5 : 5 ≤ k / 2 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h5
    omega
  have hf2 : 2 ≤ minLeafSize f := Nat.le_trans h2pow_half hhalf
  have hs1 : 1 ≤ s := fmt21S_pos hk
  have hell1 : 1 ≤ ℓ := fmt21Ell_pos k
  have h2s_ell : 2 * s + 1 ≤ 2 ^ ℓ := fmt21S_pow2_ell hk
  have hg_nc : NonConstant (surjBin s ℓ) := surjBin_nonConstant hs1 hell1 h2s_ell
  have hrk : 0 < (3 * s + 1) * ℓ := Nat.mul_pos (by omega) hell1
  let g := surjBin s ℓ
  set s_bc := minLeafSize (blockComp f g)
  set s_comp := minLeafSize (andreevSurjSpec k hk)
  -- Project `andreevSurjSpec k hk` onto `blockComp f g` to obtain `s_bc ≤ s_comp`.
  let p : Projection N (k * ((3 * s + 1) * ℓ)) := fun e =>
    if he0 : e.val < 2 ^ k then
      .const (f (encodeSym k e.val))
    else
      let rem := e.val - 2 ^ k
      let idx := rem / 2 ^ k
      let off := rem % 2 ^ k
      if hidx : idx < k ∧ off < (3 * s + 1) * ℓ then
        .pvar (PNP.KRWBlockCompositionCore.blockCoord ⟨idx, hidx.1⟩ ⟨off, hidx.2⟩) true
      else
        .const false
  have hp_eval : p.applyFn (andreevSurjSpec k hk) = blockComp f g := by
    funext w
    dsimp only [Projection.applyFn, andreevSurjSpec, blockComp]
    have hpre_eq : ∀ (i : Fin k) (u : Fin ((3 * s + 1) * ℓ)),
        (p (surjPrefixCoord k hk i u)).eval w = blockSlice w i u := by
      intro i u
      dsimp only [p, surjPrefixCoord, blkCoord]
      have hge : ¬ ((i.val + 1) * 2 ^ k + u.val < 2 ^ k) := by
        have : 2 ^ k ≤ (i.val + 1) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hrem : (i.val + 1) * 2 ^ k + u.val - 2 ^ k = i.val * 2 ^ k + u.val := by
        rw [Nat.succ_mul]; omega
      have hdiv : (i.val * 2 ^ k + u.val) / 2 ^ k = i.val := by
        have hlt : u.val < 2 ^ k := Nat.lt_of_lt_of_le u.isLt (fmt21_prefix_le_pow2 hk)
        rw [Nat.add_comm, Nat.mul_comm i.val (2 ^ k),
          Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
          Nat.div_eq_of_lt hlt, Nat.zero_add]
      have hmod : (i.val * 2 ^ k + u.val) % 2 ^ k = u.val := by
        have hlt : u.val < 2 ^ k := Nat.lt_of_lt_of_le u.isLt (fmt21_prefix_le_pow2 hk)
        rw [Nat.add_comm, Nat.mul_comm i.val (2 ^ k), Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hlt]
      simp only [hge, ↓reduceDIte]
      have hcond : ((i.val + 1) * 2 ^ k + u.val - 2 ^ k) / 2 ^ k < k ∧
          ((i.val + 1) * 2 ^ k + u.val - 2 ^ k) % 2 ^ k < (3 * s + 1) * ℓ := by
        rw [hrem, hdiv, hmod]
        exact ⟨i.isLt, u.isLt⟩
      simp only [hcond, ProjAtom.eval, blockSlice]
      exact congrArg w (Fin.ext (by
        dsimp only [PNP.KRWBlockCompositionCore.blockCoord]
        rw [hrem, hdiv, hmod]))
    have hsl : ∀ i : Fin k,
        g (fun u => (p (surjPrefixCoord k hk i u)).eval w) = g (blockSlice w i) := by
      intro i
      congr 1
      funext u
      exact hpre_eq i u
    set sel : Fin k → Bool := fun i => g (fun u => (p (surjPrefixCoord k hk i u)).eval w)
    set y : Fin (2 ^ k) := ⟨vecToNat sel, vecToNat_lt sel⟩
    have htt : (p (ttCoord k y)).eval w = f (encodeSym k y.val) := by
      dsimp only [p, ttCoord]
      simp only [y.isLt, ↓reduceDIte, ProjAtom.eval]
    rw [htt]
    have hvec : encodeSym k y.val = fun i => g (blockSlice w i) := by
      have h1 : encodeSym k y.val = sel := encodeSym_vecToNat sel
      rw [h1]
      funext i
      exact hsl i
    rw [hvec]
  have hs_le : s_bc ≤ s_comp := by
    change minLeafSize (blockComp f g) ≤ minLeafSize (andreevSurjSpec k hk)
    rw [← hp_eval]
    exact minLeafSize_applyFn_le p (andreevSurjSpec k hk)
  have hF_spec := andreevSurjAltFormula_size_bounds k hk
  have hcomp_ub : s_comp ≤ N ^ 3 := by
    have hmem : ∀ z, (andreevSurjAltFormula k hk).toDMFormula.eval z = andreevSurjSpec k hk z :=
      fun z => (AltFormula.eval_toDMFormula _ z).trans (andreevSurjAltFormula_eval k hk z)
    have h1 := minLeafSize_le_leafSize hmem
    have h2 := AltFormula.leafSize_toDMFormula_le (andreevSurjAltFormula k hk)
    have h3 : 2 ^ (3 * k) ≤ N ^ 3 := by
      have h2k_le : 2 ^ k ≤ N := Nat.le_mul_of_pos_left _ (by omega)
      have hpow := Nat.pow_le_pow_left h2k_le 3
      rw [← Nat.pow_mul, Nat.mul_comm] at hpow
      exact hpow
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans hF_spec.2 h3))
  have hs_mul : s_bc ≤ ((k + 1) * 2 ^ k) ^ 3 := Nat.le_trans hs_le hcomp_ub
  have hbc_ge : minLeafSize f ≤ s_bc := minLeafSize_le_blockComp hrk f g hg_nc
  have hs2 : 2 ≤ s_bc := Nat.le_trans hf2 hbc_ge
  have hlog : k / 2 ≤ Nat.log2 s_bc := by
    have h2_le : 2 ^ (k / 2) ≤ s_bc := Nat.le_trans hhalf hbc_ge
    exact (Nat.le_log2 (by omega : s_bc ≠ 0)).mpr h2_le
  have hadv : ((2 ^ (2 * k) : Nat) : ℝ) / (8 * (k : ℝ) ^ 2) ≤ advS g := by
    have hnat := fmt21_advS_surj_nat_bound hk
    have hnat_r : ((2 ^ (2 * k) : Nat) : ℝ) ≤
        (8 * (k : ℝ) ^ 2) * (((s + 1) * (2 * s + 2) : Nat) : ℝ) := by
      have hc := (Nat.cast_le (α := ℝ)).mpr hnat
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have hden_pos : (0 : ℝ) < 8 * (k : ℝ) ^ 2 := by
      have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h8 : (0 : ℝ) < 8 := by
        simp
      exact mul_pos h8 (pow_pos hk_r 2)
    have hdiv : ((2 ^ (2 * k) : Nat) : ℝ) / (8 * (k : ℝ) ^ 2) ≤
        (((s + 1) * (2 * s + 2) : Nat) : ℝ) :=
      (div_le_iff₀ hden_pos).mpr (by rw [mul_comm _ (8 * (k : ℝ) ^ 2)]; exact hnat_r)
    have hlem77 := fmt21_lemma7_7_surj_khrHInf hs1 hell1 h2s_ell
    have hhid : 2 * (s + 1) ^ 2 = (s + 1) * (2 * s + 2) := by
      rw [Nat.pow_two, Nat.mul_left_comm 2 (s + 1) (s + 1), show 2 * (s + 1) = 2 * s + 2 by omega]
    rw [hhid] at hlem77
    exact le_trans hdiv (le_trans hlem77.1 hlem77.2)
  have hraw := fmt21_krw_sup_bound (by omega : 0 < k) hrk f g hf2 hg_nc
  have hexp := fmt21_thm7_6_explicit_rpow_lb hk hLf_ge hs2 hs_mul hlog hadv hraw
  have hcoef_nn : (0 : ℝ) ≤ 1482752 * (k : ℝ) ^ 8 := by
    have hc : (0 : ℝ) ≤ 1482752 := by simp
    exact mul_nonneg hc (pow_nonneg (Nat.cast_nonneg k) 8)
  have hrhs_le : 1482752 * (k : ℝ) ^ 8 * (s_bc : ℝ) ≤
      1482752 * (k : ℝ) ^ 8 * (s_comp : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs_le) hcoef_nn
  exact le_trans hexp hrhs_le

/-- **`Theorem 7.6` Asymptotic Near-Cubic `AC⁰` Formula Lower Bound (`TR20-180`):**
For every `ε > 0` and constant `C_lb : ℝ`, there exist `k ≥ 10` (`N = fmt21N k`) and an explicit
well-formed, `mod3`-free `AC0Circuit` `C` of depth `≤ 5` (`[FMT21-E4]`) and size
`C.gates.length · (log₂ N)³ ≤ 40 · N³` computing `andreevSurjSpec k hk`, while every De Morgan
formula computing `andreevSurjSpec k hk` requires leaf size at least `C_lb · N^{3 - ε}`. -/
theorem fmt21_thm7_6_ac0_cubic_formula_lb {ε C_lb : ℝ} (hε : 0 < ε) :
    ∃ (k : Nat) (hk : 10 ≤ k),
      let N := fmt21N k
      let C := andreevSurjAC0Circuit k hk
      C.WellFormed ∧ isPureAC0 C ∧ C.varCount = N ∧
      C.depth ≤ 5 ∧ C.gates.length ≤ 5 * 2 ^ (3 * k) ∧
      C.gates.length * (Nat.log2 N) ^ 3 ≤ 40 * N ^ 3 ∧
      (∀ z : Assignment N, C.eval (wordOfFun z) = andreevSurjSpec k hk z) ∧
      C_lb * (N : ℝ) ^ (3 - ε) ≤ (minLeafSize (andreevSurjSpec k hk) : ℝ) := by
  obtain ⟨k, hk, hbeats⟩ := fmt21_thm7_6_beats_subcubic (C_lb := C_lb) hε
  have hub := fmt21_thm7_6_ac0_upper_bound hk
  have hlb := hbeats (minLeafSize (andreevSurjSpec k hk)) (fmt21_thm7_6_explicit_lb hk)
  exact ⟨k, hk, hub.1, hub.2.1, hub.2.2.1, hub.2.2.2.1, hub.2.2.2.2.1,
    hub.2.2.2.2.2.1, hub.2.2.2.2.2.2, hlb⟩

/-- **`Remark 7.8` (`TR20-180` Cubic Barrier for `Adv_s` / `KhrH∞`):**
Both `Adv_s(g)` and `KhrH∞(g_α)` (for any injective binary encoding) are bounded above by `n²`.
Consequently, whenever `1 ≤ m`, `minLeafSize f ≤ N`, and `m · n ≤ N`, the Andreev product
`minLeafSize f · Adv_s(g)` cannot exceed `N³`. -/
theorem fmt21_remark7_8_cubic_ceiling :
    (∀ {n : Nat} (g : Assignment n → Bool), advS g ≤ (n : ℝ) ^ 2) ∧
    (∀ {r ℓ : Nat} (hℓ : 0 < ℓ) {α : Type*} [Fintype α] [DecidableEq α]
        (g_alpha : (Fin r → α) → Bool) (enc : α → Assignment ℓ)
        (_henc : Function.Injective enc) (g_bin : Assignment (r * ℓ) → Bool),
        (∀ x : Fin r → α, g_bin (encodeSeq hℓ enc x) = g_alpha x) →
        khrHInf g_alpha ≤ advS g_bin ∧ advS g_bin ≤ ((r * ℓ : Nat) : ℝ) ^ 2) ∧
    (∀ {m n N : Nat} (f : Assignment m → Bool) (g : Assignment n → Bool),
        minLeafSize f ≤ N → n ≤ N →
        (minLeafSize f : ℝ) * advS g ≤ (N : ℝ) ^ 3) := by
  refine ⟨fun g => (advS_le_sq g).2, ?_, ?_⟩
  · intro r ℓ hℓ α _ _ g_alpha enc henc g_bin hagree
    exact ⟨fmt21_lemma6_12_khrHInf_le_advS hℓ g_alpha enc henc g_bin hagree, (advS_le_sq g_bin).2⟩
  · intro m n N f g hfN hnN
    have hf_r : (minLeafSize f : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hfN
    have hn_r : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnN
    have hsq : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_le_mul hn_le hn_le hn_r (Nat.cast_nonneg N)
    have hadv_nn : 0 ≤ advS g := (advS_le_sq g).1
    have hadv_le : advS g ≤ (N : ℝ) ^ 2 := le_trans (advS_le_sq g).2 hsq
    have h1 : (minLeafSize f : ℝ) * advS g ≤ (N : ℝ) * (N : ℝ) ^ 2 :=
      mul_le_mul hf_r hadv_le hadv_nn (Nat.cast_nonneg N)
    have hN3 : (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 :=
      (mul_comm (N : ℝ) ((N : ℝ) ^ 2)).trans (pow_succ (N : ℝ) 2).symm
    exact h1.trans_eq hN3

private def andreevGenTT (k m : Nat) (y : Fin (2 ^ k)) : Fin (2 ^ k + k * m) :=
  ⟨y.val, Nat.lt_of_lt_of_le y.isLt (Nat.le_add_right _ _)⟩

private def andreevGenCoord (k m : Nat) (i : Fin k) (j : Fin m) : Fin (2 ^ k + k * m) :=
  ⟨2 ^ k + i.val * m + j.val, by
    have h1 : i.val * m + j.val < (i.val + 1) * m := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left j.isLt _
    have h2 : (i.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega : i.val + 1 ≤ k)
    omega⟩

/-- General `g`-based Andreev function on `2 ^ k + k * m` variables (`TR20-180 §7.3`, `Theorem 7.9`):
evaluates the `2^k`-bit truth table at selector vector `(g(x₀), ..., g(x_{k-1}))`. -/
def andreevGen (k m : Nat) (g : Assignment m → Bool)
    (z : Assignment (2 ^ k + k * m)) : Bool :=
  let y : Fin (2 ^ k) :=
    ⟨vecToNat (fun i : Fin k => g (fun j : Fin m => z (andreevGenCoord k m i j))), vecToNat_lt _⟩
  z (andreevGenTT k m y)

private def shiftAndreevDM {k m : Nat} (i : Fin k) : DMFormula m → DMFormula (2 ^ k + k * m)
  | .const b => .const b
  | .lit j pos => .lit (andreevGenCoord k m i j) pos
  | .and a b => .and (shiftAndreevDM i a) (shiftAndreevDM i b)
  | .or a b => .or (shiftAndreevDM i a) (shiftAndreevDM i b)

private theorem eval_shiftAndreevDM {k m : Nat} (i : Fin k) (ψ : DMFormula m)
    (z : Assignment (2 ^ k + k * m)) :
    (shiftAndreevDM i ψ).eval z = ψ.eval (fun j => z (andreevGenCoord k m i j)) := by
  induction ψ with
  | const _ => rfl
  | «lit» _ _ => rfl
  | and _ _ iha ihb => simp [shiftAndreevDM, DMFormula.eval, iha, ihb]
  | or _ _ iha ihb => simp [shiftAndreevDM, DMFormula.eval, iha, ihb]

private theorem leafSize_shiftAndreevDM {k m : Nat} (i : Fin k) (ψ : DMFormula m) :
    (shiftAndreevDM (k := k) i ψ).leafSize = ψ.leafSize := by
  induction ψ with
  | const _ => rfl
  | «lit» _ _ => rfl
  | and _ _ iha ihb => simp [shiftAndreevDM, DMFormula.leafSize, iha, ihb]
  | or _ _ iha ihb => simp [shiftAndreevDM, DMFormula.leafSize, iha, ihb]

private def dmAndAll {n : Nat} : List (DMFormula n) → DMFormula n
  | [] => .const true
  | c :: cs => .and c (dmAndAll cs)

private def dmOrAny {n : Nat} : List (DMFormula n) → DMFormula n
  | [] => .const false
  | c :: cs => .or c (dmOrAny cs)

private theorem eval_dmAndAll {n : Nat} (cs : List (DMFormula n)) (x : Assignment n) :
    (dmAndAll cs).eval x = cs.all (fun c => c.eval x) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [dmAndAll, DMFormula.eval, List.all_cons, ih]

private theorem eval_dmOrAny {n : Nat} (cs : List (DMFormula n)) (x : Assignment n) :
    (dmOrAny cs).eval x = cs.any (fun c => c.eval x) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [dmOrAny, DMFormula.eval, List.any_cons, ih]

private theorem leafSize_dmAndAll {n : Nat} (cs : List (DMFormula n)) (B : Nat)
    (hB : ∀ c ∈ cs, c.leafSize ≤ B) : (dmAndAll cs).leafSize ≤ cs.length * B := by
  induction cs with
  | nil => simp [dmAndAll, DMFormula.leafSize]
  | cons c rest ih =>
      have hc := hB c List.mem_cons_self
      have hr := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      simp only [dmAndAll, DMFormula.leafSize, List.length_cons, Nat.succ_mul]
      omega

private theorem leafSize_dmOrAny {n : Nat} (cs : List (DMFormula n)) (B : Nat)
    (hB : ∀ c ∈ cs, c.leafSize ≤ B) : (dmOrAny cs).leafSize ≤ cs.length * B := by
  induction cs with
  | nil => simp [dmOrAny, DMFormula.leafSize]
  | cons c rest ih =>
      have hc := hB c List.mem_cons_self
      have hr := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      simp only [dmOrAny, DMFormula.leafSize, List.length_cons, Nat.succ_mul]
      omega

/-- Explicit upper bound for `andreevGen` (`Theorem 7.9(2)`):
`minLeafSize (andreevGen k m g) ≤ 2 ^ k * (1 + k * minLeafSize g)`. -/
theorem andreevGen_minLeafSize_le (k m : Nat) (g : Assignment m → Bool) :
    minLeafSize (andreevGen k m g) ≤ 2 ^ k * (1 + k * minLeafSize g) := by
  obtain ⟨ψ, hψ_ev, hψ_sz, _⟩ := exists_minimal_dmFormula g
  let branch : Fin (2 ^ k) → DMFormula (2 ^ k + k * m) := fun y =>
    .and (.lit (andreevGenTT k m y) true) (dmAndAll ((List.finRange k).map fun i =>
      if encodeSym k y.val i then shiftAndreevDM i ψ else shiftAndreevDM i ψ.negForm))
  let full : DMFormula (2 ^ k + k * m) := dmOrAny ((List.finRange (2 ^ k)).map branch)
  have hbranch_eval : ∀ (y : Fin (2 ^ k)) (z : Assignment (2 ^ k + k * m)),
      (branch y).eval z = (z (andreevGenTT k m y) &&
        decide (y = ⟨vecToNat (fun i : Fin k => g (fun j => z (andreevGenCoord k m i j))),
          vecToNat_lt _⟩)) := by
    intro y z
    let sel : Fin k → Bool := fun i => g (fun j => z (andreevGenCoord k m i j))
    let y₀ : Fin (2 ^ k) := ⟨vecToNat sel, vecToNat_lt sel⟩
    dsimp only [branch, DMFormula.eval]
    rw [eval_dmAndAll, List.all_map, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, List.all_eq_true, Function.comp_apply, List.mem_finRange,
      true_implies, decide_eq_true_eq]
    constructor
    · rintro ⟨htt, hsel⟩
      refine ⟨htt, Fin.ext ?_⟩
      have heq_vec : sel = encodeSym k y.val := by
        funext i
        have hi := hsel i
        dsimp only [sel]
        split_ifs at hi with hbit
        · rw [eval_shiftAndreevDM, hψ_ev] at hi
          exact hi.trans hbit.symm
        · rw [eval_shiftAndreevDM, DMFormula.eval_negForm, hψ_ev] at hi
          have hbf : encodeSym k y.val i = false := Bool.eq_false_iff.mpr hbit
          have hsbf : g (fun j => z (andreevGenCoord k m i j)) = false := by
            cases hg' : g (fun j => z (andreevGenCoord k m i j)) <;> simp_all
          exact hsbf.trans hbf.symm
      exact (encodeSym_nat_inj (vecToNat_lt sel) y.isLt
        ((encodeSym_vecToNat sel).trans heq_vec)).symm
    · rintro ⟨htt, rfl⟩
      refine ⟨htt, fun i => ?_⟩
      dsimp only [y₀]
      have hbit_eq : encodeSym k (vecToNat sel) i = sel i := congrFun (encodeSym_vecToNat sel) i
      split_ifs with hbit
      · rw [eval_shiftAndreevDM, hψ_ev]
        exact hbit_eq.symm.trans hbit
      · rw [eval_shiftAndreevDM, DMFormula.eval_negForm, hψ_ev]
        have hbf : sel i = false := by rw [← hbit_eq]; exact Bool.eq_false_iff.mpr hbit
        exact (by rw [hbf]; rfl : (!sel i) = true)
  have hfull_eval : ∀ z : Assignment (2 ^ k + k * m), full.eval z = andreevGen k m g z := by
    intro z
    let sel : Fin k → Bool := fun i => g (fun j => z (andreevGenCoord k m i j))
    let y₀ : Fin (2 ^ k) := ⟨vecToNat sel, vecToNat_lt sel⟩
    cases hspec : andreevGen k m g z
    · rw [Bool.eq_false_iff]
      dsimp only [full]
      intro hne
      rw [eval_dmOrAny, List.any_map, List.any_eq_true] at hne
      obtain ⟨y, _, hy⟩ := hne
      dsimp only [Function.comp_apply] at hy
      rw [hbranch_eval y z] at hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
      obtain ⟨htt, rfl⟩ := hy
      dsimp only [andreevGen] at hspec
      change z (andreevGenTT k m y₀) = false at hspec
      rw [htt] at hspec
      cases hspec
    · dsimp only [full]
      rw [eval_dmOrAny, List.any_map, List.any_eq_true]
      refine ⟨y₀, List.mem_finRange y₀, ?_⟩
      dsimp only [Function.comp_apply]
      rw [hbranch_eval y₀ z]
      dsimp only [andreevGen] at hspec
      change z (andreevGenTT k m y₀) = true at hspec
      simp [y₀, sel, hspec]
  have hleaf_le : full.leafSize ≤ 2 ^ k * (1 + k * minLeafSize g) := by
    dsimp only [full]
    have hbr_le : ∀ c ∈ (List.finRange (2 ^ k)).map branch,
        c.leafSize ≤ 1 + k * minLeafSize g := by
      intro c hc
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [branch, DMFormula.leafSize]
      have h1 := leafSize_dmAndAll ((List.finRange k).map fun i =>
        if encodeSym k y.val i then shiftAndreevDM i ψ else shiftAndreevDM i ψ.negForm)
        (minLeafSize g) (fun ch hch => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hch
          split_ifs
          · rw [leafSize_shiftAndreevDM, hψ_sz]
          · rw [leafSize_shiftAndreevDM, DMFormula.leafSize_negForm, hψ_sz])
      simp only [List.length_map, List.length_finRange] at h1
      omega
    have h2 := leafSize_dmOrAny _ (1 + k * minLeafSize g) hbr_le
    simpa [List.length_map, List.length_finRange] using h2
  exact Nat.le_trans (minLeafSize_le_leafSize hfull_eval) hleaf_le

/-- Projection monotonicity from `blockComp f g` to `andreevGen k m g`:
for every `f : Assignment k → Bool`, `minLeafSize (blockComp f g) ≤ minLeafSize (andreevGen k m g)`. -/
theorem blockComp_minLeafSize_le_andreevGen {k m : Nat} (_hk : 0 < k) (hm : 0 < m)
    (f : Assignment k → Bool) (g : Assignment m → Bool) :
    minLeafSize (blockComp f g) ≤ minLeafSize (andreevGen k m g) := by
  let p : Projection (2 ^ k + k * m) (k * m) := fun e =>
    if he0 : e.val < 2 ^ k then
      .const (f (encodeSym k e.val))
    else
      let rem := e.val - 2 ^ k
      let i := rem / m
      let j := rem % m
      if hij : i < k ∧ j < m then
        .pvar (PNP.KRWBlockCompositionCore.blockCoord ⟨i, hij.1⟩ ⟨j, hij.2⟩) true
      else
        .const false
  have happ : p.applyFn (andreevGen k m g) = blockComp f g := by
    funext w
    dsimp only [Projection.applyFn, andreevGen, blockComp]
    have hcoord : ∀ (i : Fin k) (j : Fin m),
        (p (andreevGenCoord k m i j)).eval w = blockSlice w i j := by
      intro i j
      dsimp only [p, andreevGenCoord]
      have hge : ¬ (2 ^ k + i.val * m + j.val < 2 ^ k) := by omega
      have hrem : 2 ^ k + i.val * m + j.val - 2 ^ k = i.val * m + j.val := by omega
      have hdiv : (i.val * m + j.val) / m = i.val := by
        rw [Nat.add_comm, Nat.mul_comm i.val m, Nat.add_mul_div_left _ _ hm,
          Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (i.val * m + j.val) % m = j.val := by
        rw [Nat.add_comm, Nat.mul_comm i.val m, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt j.isLt]
      simp only [hge, ↓reduceDIte]
      have hcond : (2 ^ k + i.val * m + j.val - 2 ^ k) / m < k ∧
          (2 ^ k + i.val * m + j.val - 2 ^ k) % m < m := by
        rw [hrem, hdiv, hmod]
        exact ⟨i.isLt, j.isLt⟩
      simp only [hcond, ProjAtom.eval, blockSlice]
      exact congrArg w (Fin.ext (by
        dsimp only [PNP.KRWBlockCompositionCore.blockCoord]
        rw [hrem, hdiv, hmod]))
    have hsl : ∀ i : Fin k,
        g (fun j => (p (andreevGenCoord k m i j)).eval w) = g (blockSlice w i) := by
      intro i
      congr 1
      funext j
      exact hcoord i j
    set sel : Fin k → Bool := fun i => g (fun j => (p (andreevGenCoord k m i j)).eval w)
    set y : Fin (2 ^ k) := ⟨vecToNat sel, vecToNat_lt sel⟩
    have htt : (p (andreevGenTT k m y)).eval w = f (encodeSym k y.val) := by
      dsimp only [p, andreevGenTT]
      simp only [y.isLt, ↓reduceDIte, ProjAtom.eval]
    rw [htt]
    have hvec : encodeSym k y.val = fun i => g (blockSlice w i) := by
      have h1 := encodeSym_vecToNat sel
      rw [h1]
      funext i
      exact hsl i
    rw [hvec]
  rw [← happ]
  exact minLeafSize_applyFn_le p (andreevGen k m g)

/-- **`Theorem 7.9` (`TR20-180` `§7.3`, General `g`-Based Andreev Lower & Upper Bounds):**
For any `k ≥ 8`, `m ≥ 1`, and `g : Assignment m → Bool` with `2 ≤ minLeafSize g` and adversary
bound `(minLeafSize g)^{1 - c_g / √(log₂ (minLeafSize g))} ≤ Adv_s(g)`:
1. `andreevGen k m g` inherits the near-cubic `Corollary 7.2` lower bound instantiated against
   a hard `k`-bit truth table `f` with `minLeafSize f ≥ 2^k / (2 ⌊log₂ k⌋ + 8) ≥ 16`;
2. `andreevGen k m g` admits an explicit formula of leaf size `≤ 2 ^ k * (1 + k * minLeafSize g)`. -/
theorem fmt21_thm7_9_general_andreev {k m : Nat} (hk : 8 ≤ k) (hm : 1 ≤ m)
    (g : Assignment m → Bool) {cg : ℝ}
    (hg2 : 2 ≤ minLeafSize g)
    (hadv : (minLeafSize g : ℝ) ^ (1 - cg / (Nat.sqrt (Nat.log2 (minLeafSize g)) : ℝ)) ≤
      advS g) :
    (∃ f : Assignment k → Bool,
      2 ^ k / (2 * Nat.log 2 k + 8) ≤ minLeafSize f ∧
      16 ≤ minLeafSize f ∧
      (minLeafSize f : ℝ) ^ (1 - 9 / (Nat.sqrt (Nat.log2 (minLeafSize f)) : ℝ)) *
        (minLeafSize g : ℝ) ^ (1 - (cg + 9) / (Nat.sqrt (Nat.log2 (minLeafSize g)) : ℝ)) /
          (2 * (1448 * (k : ℝ) ^ 4)) ≤
        (minLeafSize (andreevGen k m g) : ℝ)) ∧
    minLeafSize (andreevGen k m g) ≤ 2 ^ k * (1 + k * minLeafSize g) := by
  refine ⟨?_, andreevGen_minLeafSize_le k m g⟩
  obtain ⟨f, hf_hard⟩ := exists_hard_truthTable (by omega : 4 ≤ k)
  have h16 : 16 ≤ minLeafSize f := by
    by_cases hk8 : k = 8
    · subst hk8
      have hdiv8 : 16 ≤ 2 ^ 8 / (2 * Nat.log 2 8 + 8) := by decide
      exact Nat.le_trans hdiv8 hf_hard
    · have hk9 : 9 ≤ k := by omega
      have hlog2 : 2 * Nat.log 2 k + 8 ≤ 2 * k + 8 := by
        have h := Nat.log_le_self 2 k; omega
      have hle16_all : ∀ n : Nat, 9 ≤ n → 16 * (2 * n + 8) ≤ 2 ^ n := fun n hn => by
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ j _ ih =>
            rw [Nat.pow_succ]
            omega
      have hle16 : 16 * (2 * k + 8) ≤ 2 ^ k := hle16_all k hk9
      have hdiv : 16 ≤ 2 ^ k / (2 * k + 8) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k + 8)).mpr hle16
      exact Nat.le_trans hdiv (Nat.le_trans
        (Nat.div_le_div_left hlog2 (by omega : 0 < 2 * Nat.log 2 k + 8)) hf_hard)
  have hcor := fmt21_cor7_2_krw_near_tight (by omega : 0 < k) hm f g h16 hg2 hadv
  have hproj : (minLeafSize (blockComp f g) : ℝ) ≤ (minLeafSize (andreevGen k m g) : ℝ) :=
    Nat.cast_le.mpr (blockComp_minLeafSize_le_andreevGen (by omega : 0 < k) hm f g)
  exact ⟨f, hf_hard, h16, le_trans hcor hproj⟩

/-! ## Section 4: `NP` Complexity Barrier Syntheses (`BGS`, `RR`, `AW`, `V⁰`/`VTC⁰`/`VNC¹`) -/

/-- **Barrier Context Synthesis I (`Three Classical Barriers`, Peano-Free):**
Combines the depth-5 `AC⁰` cubic formula lower bound (`fmt21_thm7_6_ac0_cubic_formula_lb`) with the
Repository's unconditional Baker–Gill–Solovay relativization, Razborov–Rudich natural proofs, and
Aaronson–Wigderson algebrization barrier theorems. -/
theorem fmt21_cubic_lb_three_barriers_synthesis :
    (∀ {ε C_lb : ℝ}, 0 < ε →
      ∃ (k : Nat) (hk : 10 ≤ k),
        let N := fmt21N k
        let C := andreevSurjAC0Circuit k hk
        C.WellFormed ∧ isPureAC0 C ∧ C.varCount = N ∧
        C.depth ≤ 5 ∧ C.gates.length ≤ 5 * 2 ^ (3 * k) ∧
        C.gates.length * (Nat.log2 N) ^ 3 ≤ 40 * N ^ 3 ∧
        (∀ z : Assignment N, C.eval (wordOfFun z) = andreevSurjSpec k hk z) ∧
        C_lb * (N : ℝ) ^ (3 - ε) ≤ (minLeafSize (andreevSurjSpec k hk) : ℝ)) ∧
    (((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
          PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        (∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ OracleCircuit.Sat A x))) ∧
     ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : List Bool) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T)))) ∧
    ((∀ {p n : Nat}, 2 ≤ p → ∀ (P : PNP.AlgebrizationBarrier.PolyTower p n),
      ((∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
          PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.andBool b)) ∨
       (∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
          PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.orBool b))) →
      n ≤ P.totalDeg)) :=
  ⟨fun hε => fmt21_thm7_6_ac0_cubic_formula_lb hε,
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1,
     PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.1⟩,
    PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.2.2⟩

/-- **Barrier Context Synthesis II (`Natural Proofs`, Bounded Arithmetic `V⁰`/`VTC⁰`/`VNC¹`,
and Seven-Way `¬InP satWord` Neutrality, Peano-Free):**
Situates the unconditional depth-5 `AC⁰` cubic formula lower bound alongside the natural-proofs
barrier, the unconditional `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing contrast, and the neutral
seven-way equivalence of `¬ SATCertificate.InP satWord`. -/
theorem fmt21_cubic_lb_natural_proofs_and_witnessing_synthesis :
    (∀ {ε C_lb : ℝ}, 0 < ε →
      ∃ (k : Nat) (hk : 10 ≤ k),
        let N := fmt21N k
        let C := andreevSurjAC0Circuit k hk
        C.WellFormed ∧ isPureAC0 C ∧ C.varCount = N ∧
        C.depth ≤ 5 ∧ C.gates.length ≤ 5 * 2 ^ (3 * k) ∧
        C.gates.length * (Nat.log2 N) ^ 3 ≤ 40 * N ^ 3 ∧
        (∀ z : Assignment N, C.eval (wordOfFun z) = andreevSurjSpec k hk z) ∧
        C_lb * (N : ℝ) ^ (3 - ε) ≤ (minLeafSize (andreevSurjSpec k hk) : ℝ)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (((∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.V1Proof L Γ Δ)) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.s0 (.neg PNP.SecondOrderBoundedArith.phpSigmaB0Form)]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     (∀ lenTerm fBit,
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
          (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨fun hε => fmt21_thm7_6_ac0_cubic_formula_lb hε,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.2.1⟩,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

/-- **Grand Isolated Capstone (`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`):**
Packages the complete Filmus–Meir–Tal (2021) chain—depth-5 `AC⁰` `O(N^{3-o(1)})` formula lower bound,
`KRW` block-composition shrinkage (`Theorem 7.1` & `Corollary 7.5`), and the `Adv_s ≤ n²` cubic
ceiling (`Remark 7.8`)—alongside `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
isolating the `Peano`-consistency assumption strictly to this final theorem. -/
theorem fmt21_cubic_lb_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {ε C_lb : ℝ}, 0 < ε →
      ∃ (k : Nat) (hk : 10 ≤ k),
        let N := fmt21N k
        let C := andreevSurjAC0Circuit k hk
        C.WellFormed ∧ isPureAC0 C ∧ C.varCount = N ∧
        C.depth ≤ 5 ∧ C.gates.length ≤ 5 * 2 ^ (3 * k) ∧
        C.gates.length * (Nat.log2 N) ^ 3 ≤ 40 * N ^ 3 ∧
        (∀ z : Assignment N, C.eval (wordOfFun z) = andreevSurjSpec k hk z) ∧
        C_lb * (N : ℝ) ^ (3 - ε) ≤ (minLeafSize (andreevSurjSpec k hk) : ℝ)) ∧
    (∀ {m k : Nat} (_hm : 0 < m) (_hk : 0 < k)
        (f : Assignment m → Bool) (g : Assignment k → Bool),
        2 ≤ minLeafSize f → NonConstant g →
        let s := minLeafSize (blockComp f g)
        let r := Nat.sqrt (Nat.log2 s)
        ((minLeafSize f : ℝ) - 8) * advS g / (1448 * (m : ℝ) ^ 4 * (s : ℝ) ^ (9 / (r : ℝ))) ≤
          (s : ℝ)) ∧
    (∀ {m k : Nat} (_hm : 0 < m) (_hk : 0 < k)
        (f : Assignment m → Bool) (g : Assignment k → Bool),
        8 ≤ minLeafSize f → NonConstant g →
        let s := minLeafSize (blockComp f g)
        let rs := Nat.sqrt (Nat.log2 s)
        ((minLeafSize f : ℝ) - 8) * (khrBound g / 4) /
            (1448 * (m : ℝ) ^ 4 * (s : ℝ) ^ (9 / (rs : ℝ))) ≤
          (s : ℝ)) ∧
    (∀ {n : Nat} (g : Assignment n → Bool), advS g ≤ (n : ℝ) ^ 2) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) :=
  ⟨fun hε => fmt21_thm7_6_ac0_cubic_formula_lb hε,
    fun hm hk f g hf2 hg => fmt21_thm7_1_krw_advS hm hk f g hf2 hg,
    fun hm hk f g hf8 hg => fmt21_cor7_5_krw_khr hm hk f g hf8 hg,
    fun g => (advS_le_sq g).2,
    ⟨⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩,
     PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1⟩⟩

end PNP.FMT21AC0CubicFormulaLBTheorem
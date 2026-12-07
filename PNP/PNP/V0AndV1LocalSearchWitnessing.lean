/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0ReducibleTFNPCore
import PNP.SecondOrderBoundedArithHierarchy

/-!
# `V⁰` `Σ^B_1` Witnessing and Bounded-Domain `ITER`

This module establishes the `V⁰` witnessing and bounded-domain `ITER` results of
Cook–Morioka (*Arch. Math. Logic* 44(6):711–747, 2005, `doi:10.1007/s00153-005-0282-2`) and
Kołodziejczyk–Nguyen–Thapen (*APAL* 162(6):419–445, 2011) atop `PNP.AC0ReducibleTFNPCore` and
`PNP.SecondOrderBoundedArithHierarchy`:

1. **`∀Σ^B_1(V⁰)` Witnessing in `AC⁰`, Decision Trees, & `ITER` (`Section 1`):**
   Compiles every choice-free `SOWit .v0` witness extracted from a `V0CalcProof` into an explicit
   `AC0StrFn` over input `X₀` alone (`v0Calc_ac0StrFn_witnessing`), yielding a depth-`0` `AC⁰`
   oracle decision tree (`v0Calc_depth0_dt_witnessing`), an `AC⁰` many-one reduction to `ITER`
   (`v0Calc_reduces_to_iter`), and `AC⁰` circuit witnessing (`v0Calc_witnessing_summary`).
2. **Bounded-Domain `ITER` Provable in `V⁰` (`Section 2`):**
   Constructs an explicit syntactic `V0ExtProof` (`Σ^B_0`-induction via `v0IndPred`) and full
   second-order `V0CalcProof` (`v0Calc_proves_boundedIter`) for every `BoundedIterInstance`.

The search-principle extensions (`V⁰ + LOCAL-SEARCH`, `SoD`, `EoL`) and `V¹` `LOCAL-SEARCH`
witnessing theorems live downstream in `PNP.V0V1SearchPrincipleExtensions`.
-/

namespace PNP.KNTSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: `∀Σ^B_1(V⁰)` Witnessing in `AC⁰`, Decision Trees, and `ITER` -/

/-- `pairStrEnv x []` agrees pointwise with `singleStr x`. -/
theorem pairStrEnv_nil_eq_singleStr (x : Word) : pairStrEnv x [] = singleStr x := by
  funext i
  cases i with
  | zero => rfl
  | succ j =>
      cases j with
      | zero => rfl
      | succ _ => rfl

/-- Updating `singleStr x` at string variable `1` with `y` yields `pairStrEnv x y`. -/
theorem updateEnv_singleStr_one (x y : Word) : updateEnv (singleStr x) 1 y = pairStrEnv x y := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- Replaces every length term `.len (Z + 1)` above string variable `0` by `.zero`. -/
def clampTermStr0 : NumTerm → NumTerm
  | .var x => .var x
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add (clampTermStr0 t₁) (clampTermStr0 t₂)
  | .mul t₁ t₂ => .mul (clampTermStr0 t₁) (clampTermStr0 t₂)
  | .len 0 => .len 0
  | .len (_ + 1) => .zero

/-- `clampTermStr0 t` mentions at most string variable `0`. -/
@[simp]
theorem numTermMaxStrVar_clampTermStr0 : ∀ t : NumTerm, numTermMaxStrVar (clampTermStr0 t) = 0
  | .var _ | .zero | .one | .len 0 | .len (_ + 1) => rfl
  | .add t₁ t₂ | .mul t₁ t₂ => by
      simp [clampTermStr0, numTermMaxStrVar, numTermMaxStrVar_clampTermStr0 t₁,
        numTermMaxStrVar_clampTermStr0 t₂]

/-- Evaluating `clampTermStr0 t` over `pairStrEnv x []` matches `t`. -/
theorem clampTermStr0_eval (ρ : Nat → Nat) (x : Word) :
    ∀ t : NumTerm, (clampTermStr0 t).eval ρ (pairStrEnv x []) = t.eval ρ (pairStrEnv x [])
  | .var _ | .zero | .one | .len 0 => rfl
  | .len (n + 1) => by
      have hn : pairStrEnv x [] (n + 1) = [] := by cases n <;> rfl
      dsimp only [clampTermStr0, NumTerm.eval, NumTerm.evalLen]; rw [hn]; rfl
  | .add t₁ t₂ | .mul t₁ t₂ => by
      have h1 : (clampTermStr0 t₁).evalLen ρ (fun X => (pairStrEnv x [] X).length) =
          t₁.evalLen ρ (fun X => (pairStrEnv x [] X).length) := clampTermStr0_eval ρ x t₁
      have h2 : (clampTermStr0 t₂).evalLen ρ (fun X => (pairStrEnv x [] X).length) =
          t₂.evalLen ρ (fun X => (pairStrEnv x [] X).length) := clampTermStr0_eval ρ x t₂
      dsimp only [clampTermStr0, NumTerm.eval, NumTerm.evalLen]
      rw [h1, h2]

/-- Replaces every bit membership `.mem t (Z + 1)` above string variable `0` by `.const false`,
and recursively clamps all numeric subterms via `clampTermStr0`. -/
def clampFormStr0 : SigmaB0Form → SigmaB0Form
  | .eq t₁ t₂ => .eq (clampTermStr0 t₁) (clampTermStr0 t₂)
  | .le t₁ t₂ => .le (clampTermStr0 t₁) (clampTermStr0 t₂)
  | .lt t₁ t₂ => .lt (clampTermStr0 t₁) (clampTermStr0 t₂)
  | .mem t 0 => .mem (clampTermStr0 t) 0
  | .mem _ (_ + 1) => .const false
  | .const b => .const b
  | .neg φ => .neg (clampFormStr0 φ)
  | .and φ ψ => .and (clampFormStr0 φ) (clampFormStr0 ψ)
  | .or φ ψ => .or (clampFormStr0 φ) (clampFormStr0 ψ)
  | .bAll x b φ => .bAll x (clampTermStr0 b) (clampFormStr0 φ)
  | .bEx x b φ => .bEx x (clampTermStr0 b) (clampFormStr0 φ)

/-- `clampFormStr0 φ` mentions at most string variable `0`. -/
@[simp]
theorem sigmaB0MaxStrVar_clampFormStr0 : ∀ φ : SigmaB0Form, sigmaB0MaxStrVar (clampFormStr0 φ) = 0
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => by
      simp [clampFormStr0, sigmaB0MaxStrVar]
  | .mem t 0 => by simp [clampFormStr0, sigmaB0MaxStrVar]
  | .mem _ (_ + 1) => rfl
  | .const _ => rfl
  | .neg φ => sigmaB0MaxStrVar_clampFormStr0 φ
  | .and φ ψ | .or φ ψ => by
      simp [clampFormStr0, sigmaB0MaxStrVar, sigmaB0MaxStrVar_clampFormStr0 φ,
        sigmaB0MaxStrVar_clampFormStr0 ψ]
  | .bAll _ b φ | .bEx _ b φ => by
      simp [clampFormStr0, sigmaB0MaxStrVar, sigmaB0MaxStrVar_clampFormStr0 φ]

/-- Semantic satisfaction of `clampFormStr0 φ` over `pairStrEnv x []` agrees with `φ`. -/
theorem satSigmaB0_clampFormStr0 (x : Word) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat),
      satSigmaB0 ρ (pairStrEnv x []) (clampFormStr0 φ) = satSigmaB0 ρ (pairStrEnv x []) φ
  | .eq t₁ t₂, ρ | .le t₁ t₂, ρ | .lt t₁ t₂, ρ => by
      dsimp only [clampFormStr0, satSigmaB0]
      rw [clampTermStr0_eval ρ x t₁, clampTermStr0_eval ρ x t₂]
  | .mem t 0, ρ => by
      dsimp only [clampFormStr0, satSigmaB0]
      rw [clampTermStr0_eval ρ x t]
  | .mem _ (n + 1), _ => by
      dsimp only [clampFormStr0, satSigmaB0]
      have hn : pairStrEnv x [] (n + 1) = [] := by cases n <;> rfl
      rw [hn]; rfl
  | .const _, _ => rfl
  | .neg φ, ρ => by
      simp only [clampFormStr0, satSigmaB0, satSigmaB0_clampFormStr0 x φ ρ]
  | .and φ ψ, ρ | .or φ ψ, ρ => by
      simp only [clampFormStr0, satSigmaB0, satSigmaB0_clampFormStr0 x φ ρ,
        satSigmaB0_clampFormStr0 x ψ ρ]
  | .bAll y b φ, ρ | .bEx y b φ, ρ => by
      dsimp only [clampFormStr0, satSigmaB0]
      rw [clampTermStr0_eval ρ x b]
      congr 1; funext k
      exact satSigmaB0_clampFormStr0 x φ (updateEnv ρ y k)

/-- Clamps an `AC0StrFn` to refer only to string variable `0`, preserving semantics over
`pairStrEnv x []`. -/
def AC0StrFn.restrictStr0 (F : AC0StrFn) : AC0StrFn where
  maxLen := clampTermStr0 F.maxLen
  lenVar := F.lenVar
  lenForm := clampFormStr0 F.lenForm
  bitVar := F.bitVar
  bitForm := clampFormStr0 F.bitForm

/-- `(F.restrictStr0).maxStrVar = 0`. -/
@[simp]
theorem AC0StrFn.maxStrVar_restrictStr0 (F : AC0StrFn) : F.restrictStr0.maxStrVar = 0 := by
  simp [AC0StrFn.restrictStr0, AC0StrFn.maxStrVar]

/-- Evaluation of `F.restrictStr0` over `pairStrEnv x []` equals `F.eval ρ (pairStrEnv x [])`. -/
theorem AC0StrFn.eval_restrictStr0 (F : AC0StrFn) (ρ : Nat → Nat) (x : Word) :
    F.restrictStr0.eval ρ (pairStrEnv x []) = F.eval ρ (pairStrEnv x []) := by
  have hlen : F.restrictStr0.evalLen ρ (pairStrEnv x []) = F.evalLen ρ (pairStrEnv x []) := by
    simp only [AC0StrFn.evalLen, AC0StrFn.restrictStr0]
    rw [clampTermStr0_eval ρ x F.maxLen]
    congr 1; funext ℓ
    exact satSigmaB0_clampFormStr0 x F.lenForm (updateEnv ρ F.lenVar ℓ)
  simp only [AC0StrFn.eval, hlen]
  refine List.map_congr_left fun i _ => ?_
  exact satSigmaB0_clampFormStr0 x F.bitForm (updateEnv ρ F.bitVar i)

/-- Bit-lookup `Σ^B_0` formula asserting `OracleCircuit.lookup (F.eval ρ σ) (.var bv) = true`. -/
def AC0StrFn.bitAtForm (F : AC0StrFn) (bv : Nat) : SigmaB0Form :=
  let kv := max F.maxVar bv + 1
  let kv2 := kv + 1
  .bEx kv (.add F.maxLen .one)
    (.and (F.chosenLenForm kv kv2)
      (.and (.lt (.var bv) (.var kv)) (F.bitForm.substNum F.bitVar (.var bv))))

/-- Semantic correctness of `F.bitAtForm bv` whenever `F.maxVar < bv`. -/
theorem AC0StrFn.sat_bitAtForm (F : AC0StrFn) (bv : Nat) (hF : F.maxVar < bv)
    (ρ : Nat → Nat) (σ : Nat → Word) (i : Nat) :
    satSigmaB0 (updateEnv ρ bv i) σ (F.bitAtForm bv) = OracleCircuit.lookup (F.eval ρ σ) i := by
  dsimp only [AC0StrFn.bitAtForm]
  set kv := max F.maxVar bv + 1; set kv2 := kv + 1
  have hFk : F.maxVar < kv := by dsimp [kv]; omega
  have hFk2 : F.maxVar < kv2 := by dsimp [kv2, kv]; omega
  have hmaxL : F.maxLen.maxVar < bv := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hF
  have hlen_bv : ∀ ℓ, F.evalLen (updateEnv (updateEnv ρ bv i) kv ℓ) σ = F.evalLen ρ σ := fun ℓ => by
    have hm : F.maxLen.eval (updateEnv (updateEnv ρ bv i) kv ℓ) σ = F.maxLen.eval ρ σ := by
      dsimp only [NumTerm.eval]
      exact numTerm_evalLen_congr_num _ _ _ F.maxLen fun y hy => by
        simp [updateEnv, show y ≠ kv by omega, show y ≠ bv by omega]
    dsimp only [AC0StrFn.evalLen] at hm ⊢
    rw [hm]; congr 1; funext k
    refine satSigmaB0_congr_env σ F.lenForm _ _ fun y hy => ?_
    have hlf : F.lenForm.maxVar < bv := by dsimp only [AC0StrFn.maxVar] at hF; omega
    by_cases hyl : y = F.lenVar
    · subst hyl; simp [updateEnv]
    · simp [updateEnv, hyl, show y ≠ kv by omega, show y ≠ bv by omega]
  have hbit_eq : ∀ ℓ, satSigmaB0 (updateEnv (updateEnv ρ bv i) kv ℓ) σ
      (F.bitForm.substNum F.bitVar (.var bv)) =
      satSigmaB0 (updateEnv ρ F.bitVar i) σ F.bitForm := fun ℓ => by
    rw [satSigmaB0_substNum]
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (by dsimp [kv]; omega : bv ≠ kv),
      updateEnv_same]
    refine satSigmaB0_congr_env σ F.bitForm _ _ fun y hy => ?_
    have hbf : F.bitForm.maxVar < bv := by dsimp only [AC0StrFn.maxVar] at hF; omega
    by_cases hyb : y = F.bitVar
    · subst hyb; simp [updateEnv]
    · simp [updateEnv, hyb, show y ≠ kv by omega, show y ≠ bv by omega]
  have hm_eq : (NumTerm.add F.maxLen .one).eval (updateEnv ρ bv i) σ = F.maxLen.eval ρ σ + 1 := by
    simp only [NumTerm.eval, NumTerm.evalLen]
    congr 1
    exact numTerm_evalLen_congr_num _ _ _ F.maxLen fun y hy => by simp [updateEnv, show y ≠ bv by omega]
  apply Bool.eq_iff_iff.mpr
  simp only [satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true, hm_eq]
  constructor
  · rintro ⟨ℓ, _, hc, hlt, hbt⟩
    rw [F.sat_chosenLenForm kv kv2 hFk hFk2 (by dsimp [kv2]; omega), hlen_bv ℓ, updateEnv_same] at hc
    subst hc
    have hi : i < F.evalLen ρ σ := by
      simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, show bv ≠ kv by dsimp [kv]; omega] using hlt
    rw [hbit_eq] at hbt
    dsimp only [AC0StrFn.eval, OracleCircuit.lookup]
    rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    exact hbt
  · intro hlu
    have hi : i < F.evalLen ρ σ := by
      by_contra hge
      dsimp only [AC0StrFn.eval, OracleCircuit.lookup] at hlu
      rw [List.getElem?_eq_none (by simp; omega), Option.getD_none] at hlu
      cases hlu
    refine ⟨F.evalLen ρ σ, Nat.lt_succ_of_le (F.evalLen_le ρ σ), ?_, ?_, ?_⟩
    · rw [F.sat_chosenLenForm kv kv2 hFk hFk2 (by dsimp [kv2]; omega), hlen_bv]; simp [updateEnv]
    · simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, show bv ≠ kv by dsimp [kv]; omega] using hi
    · rw [hbit_eq]
      dsimp only [AC0StrFn.eval, OracleCircuit.lookup] at hlu
      rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some] at hlu
      exact hlu

/-- Clamps or zero-pads an `AC0StrFn` to exact length term `t`, matching `padToLen`. -/
def AC0StrFn.clampLen (F : AC0StrFn) (t : NumTerm) : AC0StrFn :=
  let lv := max F.maxVar t.maxVar + 1
  let bv := lv + 1
  { maxLen := t
    lenVar := lv
    lenForm := .eq (.var lv) t
    bitVar := bv
    bitForm := F.bitAtForm bv }

/-- Extensionality for `Word` via length equality and `OracleCircuit.lookup` agreement. -/
theorem word_eq_of_lookup_eq {w₁ w₂ : Word} (hlen : w₁.length = w₂.length)
    (hget : ∀ i, i < w₁.length → OracleCircuit.lookup w₁ i = OracleCircuit.lookup w₂ i) :
    w₁ = w₂ := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have hL : w₁[i]'h1 = OracleCircuit.lookup w₁ i := by
    dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h1, Option.getD_some]
  have hR : w₂[i]'h2 = OracleCircuit.lookup w₂ i := by
    dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
  rw [hL, hR]; exact hget i h1

/-- Lookup characterization for `AC0StrFn.eval` at indices below `F.evalLen ρ σ`. -/
theorem AC0StrFn.lookup_eval (F : AC0StrFn) (ρ : Nat → Nat) (σ : Nat → Word)
    {i : Nat} (hi : i < F.evalLen ρ σ) :
    OracleCircuit.lookup (F.eval ρ σ) i = satSigmaB0 (updateEnv ρ F.bitVar i) σ F.bitForm := by
  dsimp only [OracleCircuit.lookup, AC0StrFn.eval]
  rw [List.getElem?_map, List.getElem?_range hi]; rfl

/-- Semantic evaluation of `F.clampLen t` agrees with `padToLen (F.eval ρ σ) (t.eval ρ σ)`. -/
theorem AC0StrFn.eval_clampLen (F : AC0StrFn) (t : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    (F.clampLen t).eval ρ σ = padToLen (F.eval ρ σ) (t.eval ρ σ) := by
  have hlen : (F.clampLen t).evalLen ρ σ = t.eval ρ σ := by
    dsimp only [AC0StrFn.evalLen, AC0StrFn.clampLen]
    symm; rw [eq_firstSatFrom_iff]
    refine ⟨Nat.zero_le _, by dsimp only [AC0StrFn.clampLen, NumTerm.eval]; exact Nat.le_add_left _ 0,
      Or.inl ⟨?_, fun k _ hk => ?_⟩⟩
    · have ht := evalLen_update_above t ρ (fun X => (σ X).length) (max F.maxVar t.maxVar + 1)
        (t.eval ρ σ) (by omega)
      change decide ((updateEnv ρ (max F.maxVar t.maxVar + 1) (t.eval ρ σ)) (max F.maxVar t.maxVar + 1) =
        t.eval (updateEnv ρ (max F.maxVar t.maxVar + 1) (t.eval ρ σ)) σ) = true
      exact decide_eq_true (by dsimp only [NumTerm.eval] at ht ⊢; rw [updateEnv_same, ht])
    · have ht := evalLen_update_above t ρ (fun X => (σ X).length) (max F.maxVar t.maxVar + 1)
        k (by omega)
      change decide ((updateEnv ρ (max F.maxVar t.maxVar + 1) k) (max F.maxVar t.maxVar + 1) =
        t.eval (updateEnv ρ (max F.maxVar t.maxVar + 1) k) σ) = false
      exact decide_eq_false (by dsimp only [NumTerm.eval] at hk ht ⊢; rw [updateEnv_same, ht]; omega)
  apply word_eq_of_lookup_eq (by rw [AC0StrFn.eval_length, hlen, padToLen_length])
  intro i hi
  have hit : i < t.eval ρ σ := by rw [AC0StrFn.eval_length, hlen] at hi; exact hi
  have hL := (F.clampLen t).lookup_eval ρ σ (by rw [AC0StrFn.eval_length] at hi; exact hi)
  rw [hL, padToLen_lookup _ hit]
  dsimp only [AC0StrFn.clampLen]
  exact F.sat_bitAtForm (max F.maxVar t.maxVar + 1 + 1) (by omega) ρ σ i

/-- Helper: a variable `lv > t.maxVar` makes `firstSatFrom (· == t) 0 t = t`. -/
private theorem firstSatFrom_eq_term (t : NumTerm) (lv : Nat) (hlv : t.maxVar < lv)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    firstSatFrom (fun ℓ => satSigmaB0 (updateEnv ρ lv ℓ) σ (.eq (.var lv) t)) 0 (t.eval ρ σ) =
      t.eval ρ σ := by
  symm; rw [eq_firstSatFrom_iff]; refine ⟨Nat.zero_le _, Nat.le_add_left _ 0, Or.inl ⟨?_, fun k _ hk => ?_⟩⟩
  · have ht := evalLen_update_above t ρ (fun X => (σ X).length) lv (t.eval ρ σ) hlv
    change decide ((updateEnv ρ lv (t.eval ρ σ)) lv = t.eval (updateEnv ρ lv (t.eval ρ σ)) σ) = true
    exact decide_eq_true (by dsimp only [NumTerm.eval] at ht ⊢; rw [updateEnv_same, ht])
  · have ht := evalLen_update_above t ρ (fun X => (σ X).length) lv k hlv
    change decide ((updateEnv ρ lv k) lv = t.eval (updateEnv ρ lv k) σ) = false
    exact decide_eq_false (by dsimp only [NumTerm.eval] at hk ht ⊢; rw [updateEnv_same, ht]; omega)

/-- Pointwise conditional of two `AC0StrFn`s, clamped to length `t`. -/
private def iteAC0 (cond : SigmaB0Form) (t : NumTerm) (F₁ F₂ : AC0StrFn) : AC0StrFn :=
  let lv := max (max cond.maxVar t.maxVar) (max F₁.maxVar F₂.maxVar) + 1
  let bv := lv + 1
  { maxLen := t, lenVar := lv, lenForm := .eq (.var lv) t, bitVar := bv
    bitForm := .or (.and cond (F₁.bitAtForm bv)) (.and (.neg cond) (F₂.bitAtForm bv)) }

private theorem iteAC0_eval (cond : SigmaB0Form) (t : NumTerm) (F₁ F₂ : AC0StrFn)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    (iteAC0 cond t F₁ F₂).eval ρ σ =
      padToLen (if satSigmaB0 ρ σ cond then F₁.eval ρ σ else F₂.eval ρ σ) (t.eval ρ σ) := by
  have hlen : (iteAC0 cond t F₁ F₂).evalLen ρ σ = t.eval ρ σ := by
    dsimp only [AC0StrFn.evalLen, iteAC0]
    exact firstSatFrom_eq_term t _ (by omega) ρ σ
  apply word_eq_of_lookup_eq (by rw [AC0StrFn.eval_length, hlen, padToLen_length])
  intro i hi
  have hit : i < t.eval ρ σ := by rw [AC0StrFn.eval_length, hlen] at hi; exact hi
  rw [AC0StrFn.lookup_eval _ _ _ (by rw [AC0StrFn.eval_length] at hi; exact hi), padToLen_lookup _ hit]
  dsimp only [iteAC0, satSigmaB0]
  have hcond : satSigmaB0 (updateEnv ρ (max (max cond.maxVar t.maxVar)
      (max F₁.maxVar F₂.maxVar) + 1 + 1) i) σ cond = satSigmaB0 ρ σ cond := by
    refine satSigmaB0_congr_env σ cond _ _ fun y hy => by
      have hne : y ≠ max (max cond.maxVar t.maxVar) (max F₁.maxVar F₂.maxVar) + 1 + 1 := by omega
      simp only [updateEnv, hne, ite_false]
  have hb1 := F₁.sat_bitAtForm (max (max cond.maxVar t.maxVar)
      (max F₁.maxVar F₂.maxVar) + 1 + 1) (by omega) ρ σ i
  have hb2 := F₂.sat_bitAtForm (max (max cond.maxVar t.maxVar)
      (max F₁.maxVar F₂.maxVar) + 1 + 1) (by omega) ρ σ i
  rw [hcond, hb1, hb2]
  cases satSigmaB0 ρ σ cond <;> simp

/-- Compiles a choice-free `SOWit .v0` witness DAG into an `AC0StrFn` computing the exact
same word under every two-sorted assignment `(ρ, σ)`. -/
def soWitV0ToAC0StrFn : SOWit .v0 → AC0StrFn
  | .constFalse t =>
      { maxLen := t, lenVar := t.maxVar + 1, lenForm := .eq (.var (t.maxVar + 1)) t,
        bitVar := 0, bitForm := .const false }
  | .strVarClamp Z t =>
      let lv := t.maxVar + 1
      let bv := lv + 1
      { maxLen := t, lenVar := lv, lenForm := .eq (.var lv) t,
        bitVar := bv, bitForm := .and (.lt (.var bv) (.len Z)) (.mem (.var bv) Z) }
  | .strDef F => strDefToAC0StrFn F
  | .ite cond t w₁ w₂ => iteAC0 cond t (soWitV0ToAC0StrFn w₁) (soWitV0ToAC0StrFn w₂)
  | .iteSat Y cand φ t w₁ w₂ =>
      iteAC0 (substStrFnForm Y (soWitV0ToAC0StrFn cand) φ) t
        (soWitV0ToAC0StrFn w₁) (soWitV0ToAC0StrFn w₂)
  | .letStr Z t _ g body =>
      let Fg := soWitV0ToAC0StrFn g
      let Fb := soWitV0ToAC0StrFn body
      (Fb.substStr Z Fg).clampLen t
  | .numOnes hT .. | .bfv hT .. | .iterHead hT .. | .iterTail hT .. => by cases hT

/-- Semantic correctness of `soWitV0ToAC0StrFn`: for every `w : SOWit .v0`, `(soWitV0ToAC0StrFn w).eval`
equals `w.eval` everywhere. -/
theorem soWitV0ToAC0StrFn_eval :
    ∀ (w : SOWit .v0) (ρ : Nat → Nat) (σ : Nat → Word),
      (soWitV0ToAC0StrFn w).eval ρ σ = w.eval ρ σ
  | .constFalse t, ρ, σ => by
      have hlen : (soWitV0ToAC0StrFn (.constFalse t)).evalLen ρ σ = t.eval ρ σ := by
        dsimp only [AC0StrFn.evalLen, soWitV0ToAC0StrFn]
        exact firstSatFrom_eq_term t (t.maxVar + 1) (by omega) ρ σ
      apply word_eq_of_lookup_eq (by rw [AC0StrFn.eval_length, hlen]; simp [SOWit.eval])
      intro i hi
      rw [AC0StrFn.lookup_eval _ _ _ (by rw [AC0StrFn.eval_length] at hi; exact hi)]
      dsimp only [soWitV0ToAC0StrFn, satSigmaB0, SOWit.eval, OracleCircuit.lookup]
      rw [List.getElem?_replicate]; split <;> rfl
  | .strVarClamp Z t, ρ, σ => by
      have hlen : (soWitV0ToAC0StrFn (.strVarClamp Z t)).evalLen ρ σ = t.eval ρ σ := by
        dsimp only [AC0StrFn.evalLen, soWitV0ToAC0StrFn]
        exact firstSatFrom_eq_term t (t.maxVar + 1) (by omega) ρ σ
      apply word_eq_of_lookup_eq (by rw [AC0StrFn.eval_length, hlen]; simp [SOWit.eval, padToLen_length])
      intro i hi
      have hit : i < t.eval ρ σ := by rw [AC0StrFn.eval_length, hlen] at hi; exact hi
      rw [AC0StrFn.lookup_eval _ _ _ (by rw [AC0StrFn.eval_length] at hi; exact hi)]
      dsimp only [SOWit.eval]
      rw [padToLen_lookup _ hit]
      have hv : (NumTerm.var (t.maxVar + 1 + 1)).eval (updateEnv ρ (t.maxVar + 1 + 1) i) σ = i := by
        dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
      dsimp only [soWitV0ToAC0StrFn, satSigmaB0]
      by_cases hil : i < (σ Z).length
      · have h1 : decide ((NumTerm.var (t.maxVar + 1 + 1)).eval (updateEnv ρ (t.maxVar + 1 + 1) i) σ <
            (NumTerm.len Z).eval (updateEnv ρ (t.maxVar + 1 + 1) i) σ) = true :=
          decide_eq_true (by rw [hv]; exact hil)
        rw [h1, hv, Bool.true_and]
      · have h1 : decide ((NumTerm.var (t.maxVar + 1 + 1)).eval (updateEnv ρ (t.maxVar + 1 + 1) i) σ <
            (NumTerm.len Z).eval (updateEnv ρ (t.maxVar + 1 + 1) i) σ) = false :=
          decide_eq_false (by rw [hv]; exact hil)
        rw [h1, Bool.false_and]
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_eq_none (by omega), Option.getD_none]
  | .strDef F, ρ, σ => by
      simp [soWitV0ToAC0StrFn, strDefToAC0StrFn_eval, SOWit.eval]
  | .ite cond t w₁ w₂, ρ, σ => by
      dsimp only [soWitV0ToAC0StrFn, SOWit.eval]
      rw [iteAC0_eval, soWitV0ToAC0StrFn_eval w₁, soWitV0ToAC0StrFn_eval w₂]
  | .iteSat Y cand φ t w₁ w₂, ρ, σ => by
      dsimp only [soWitV0ToAC0StrFn, SOWit.eval]
      rw [iteAC0_eval, satSigmaB0_substStrFnForm, soWitV0ToAC0StrFn_eval cand,
        soWitV0ToAC0StrFn_eval w₁, soWitV0ToAC0StrFn_eval w₂]
  | .letStr Z t _ g body, ρ, σ => by
      have ihg := soWitV0ToAC0StrFn_eval g ρ σ
      have ihb := soWitV0ToAC0StrFn_eval body ρ (updateEnv σ Z (g.eval ρ σ))
      dsimp only [soWitV0ToAC0StrFn, SOWit.eval]
      rw [AC0StrFn.eval_clampLen, AC0StrFn.eval_substStr, ihg, ihb]
  | .numOnes hT .., _, _ | .bfv hT .., _, _ | .iterHead hT .., _, _ | .iterTail hT .., _, _ => by
      cases hT

/-- **`∀Σ^B_1(V⁰)` Witnessing by `AC0StrFn` (`v0Calc_ac0StrFn_witnessing`):**
Every `AC0SearchProblem P` provably total in `V0CalcProof` (`[] ⊢ [∃Y ≤ P.witLen, P.ver]`)
is witnessed by an explicit `AC0StrFn` over `X₀` (`F.maxStrVar = 0`). -/
def v0Calc_ac0StrFn_witnessing (P : AC0SearchProblem)
    (π : V0CalcProof [] [] [.bExStr 1 P.witLen P.ver]) :
    { F : AC0StrFn // F.maxStrVar = 0 ∧
        ∀ x : Word, P.Sol x (F.eval zeroNumEnv (pairStrEnv x [])) = true } := by
  let r := extractSOWitness π
  let w := r.1.1
  let F := (soWitV0ToAC0StrFn w.1).restrictStr0
  refine ⟨F, (soWitV0ToAC0StrFn w.1).maxStrVar_restrictStr0, fun x => ?_⟩
  have heq : F.eval zeroNumEnv (pairStrEnv x []) = w.1.eval zeroNumEnv (singleStr x) := by
    dsimp only [F]
    rw [AC0StrFn.eval_restrictStr0, soWitV0ToAC0StrFn_eval, pairStrEnv_nil_eq_singleStr]
  have hlen : (F.eval zeroNumEnv (pairStrEnv x [])).length ≤
      P.witLen.eval zeroNumEnv (pairStrEnv x (F.eval zeroNumEnv (pairStrEnv x []))) := by
    rw [heq, SOWit.eval_length, w.2]
    have hc : P.witLen.eval zeroNumEnv (pairStrEnv x (w.1.eval zeroNumEnv (singleStr x))) =
        P.witLen.eval zeroNumEnv (singleStr x) := by
      refine numTerm_eval_congr_str zeroNumEnv _ _ P.witLen fun v hv => ?_
      have hv0 : v = 0 := by rw [P.witLen_str0] at hv; omega
      subst hv0; exact (pairStrEnv_nil_eq_singleStr x).symm ▸ rfl
    rw [hc]
  have hsat : satSigmaB0 zeroNumEnv (pairStrEnv x (F.eval zeroNumEnv (pairStrEnv x []))) P.ver = true := by
    rw [heq, ← updateEnv_singleStr_one x]
    rcases r.2 zeroNumEnv (singleStr x) (fun _ h => by cases h) (fun _ h => by cases h) with h1 | h2
    · exact h1
    · exact False.elim h2
  simp only [AC0SearchProblem.Sol, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hlen, hsat⟩

/-- **`∀Σ^B_1(V⁰)` Witnessing by Depth-`0` `AC⁰` Decision Trees:**
Every `V0CalcProof`-provable search problem `P` is solved by a depth-`0` `AC⁰` oracle tree
to ANY search target `Q` (0 oracle queries). -/
def v0Calc_depth0_dt_witnessing (P Q : AC0SearchProblem)
    (π : V0CalcProof [] [] [.bExStr 1 P.witLen P.ver]) :
    AC0DecisionTreeReduces P Q 0 :=
  let ⟨F, hF0, hFsol⟩ := v0Calc_ac0StrFn_witnessing P π
  { tree := .leaf F (by omega), sound := fun x => by dsimp only [AC0OracleTree.Valid]; exact hFsol x }

/-- **`∀Σ^B_1(V⁰)` Witnessing via `ITER` (`AC0ManyOneReduces P iterAC0Problem`):**
Every `V0CalcProof`-provable `AC0SearchProblem P` `AC⁰`-many-one reduces to `iterAC0Problem`. -/
def v0Calc_reduces_to_iter (P : AC0SearchProblem)
    (π : V0CalcProof [] [] [.bExStr 1 P.witLen P.ver]) :
    AC0ManyOneReduces P iterAC0Problem :=
  let ⟨F, hF0, hFsol⟩ := v0Calc_ac0StrFn_witnessing P π
  { instMap := idStrFn 0
    instMap_str0 := by simp
    witMap := F
    witMap_str01 := by omega
    correct := fun x y' _ => by
      have hcongr : F.eval zeroNumEnv (pairStrEnv x y') = F.eval zeroNumEnv (pairStrEnv x []) :=
        F.eval_congr_str zeroNumEnv _ _ fun v hv => by
          have : v = 0 := by rw [hF0] at hv; omega
          subst this; rfl
      rw [hcongr]; exact hFsol x }

/-- Unified `∀Σ^B_1(V⁰)` witnessing package combining `AC0Witnessable` circuits, syntactic
`AC0StrFn`, depth-`0` `AC⁰` decision trees, and `ITER` many-one reductions. -/
theorem v0Calc_witnessing_summary (P : AC0SearchProblem)
    (π : V0CalcProof [] [] [.bExStr 1 P.witLen P.ver]) :
    (∃ G : Word → Word, AC0Witnessable G (fun n => P.witLen.evalLen (fun _ => 0) (singleLen n)) ∧
      ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) P.ver = true) ∧
    Nonempty { F : AC0StrFn // F.maxStrVar = 0 ∧
      ∀ x : Word, P.Sol x (F.eval zeroNumEnv (pairStrEnv x [])) = true } ∧
    Nonempty (AC0DecisionTreeReduces P iterAC0Problem 0) ∧
    Nonempty (AC0ManyOneReduces P iterAC0Problem) :=
  ⟨v0Calc_sigmaB1_witnessing_in_ac0 P.witLen P.ver π,
   ⟨v0Calc_ac0StrFn_witnessing P π⟩,
   ⟨v0Calc_depth0_dt_witnessing P iterAC0Problem π⟩,
   ⟨v0Calc_reduces_to_iter P π⟩⟩

/-! ## Section 2: Bounded-Domain `ITER` Provable in `V⁰` -/

/-- Substitutes every numeric variable via `sub : Nat → NumTerm` inside a `NumTerm`. -/
def substTermMap (sub : Nat → NumTerm) : NumTerm → NumTerm
  | .var y => sub y
  | .zero => .zero
  | .one => .one
  | .len Z => .len Z
  | .add a b => .add (substTermMap sub a) (substTermMap sub b)
  | .mul a b => .mul (substTermMap sub a) (substTermMap sub b)

/-- Congruence for `evalLen` across numeric environments agreeing up to `t.maxVar`. -/
theorem evalLen_congr_upto (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ x ≤ t.maxVar, ρ₁ x = ρ₂ x) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .var x, h => h x (Nat.le_refl x)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h => by
      dsimp only [NumTerm.evalLen]
      rw [evalLen_congr_upto ρ₁ ρ₂ L a (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
        evalLen_congr_upto ρ₁ ρ₂ L b (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))]
  | .mul a b, h => by
      dsimp only [NumTerm.evalLen]
      rw [evalLen_congr_upto ρ₁ ρ₂ L a (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
        evalLen_congr_upto ρ₁ ρ₂ L b (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))]

private theorem evalSub_add' (s : Nat → NumTerm) (ρ L : Nat → Nat) (a b : NumTerm) :
    evalSub s ρ L (.add a b) = evalSub s ρ L a + evalSub s ρ L b := rfl

private theorem evalSub_mul' (s : Nat → NumTerm) (ρ L : Nat → Nat) (a b : NumTerm) :
    evalSub s ρ L (.mul a b) = evalSub s ρ L a * evalSub s ρ L b := rfl

/-- Evaluation of `substTermMap sub t` agrees with `evalSub sub ρ L t`. -/
theorem substTermMap_evalLen (sub : Nat → NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (substTermMap sub t).evalLen ρ L = evalSub sub ρ L t
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b => by
      dsimp only [substTermMap, NumTerm.evalLen]
      rw [substTermMap_evalLen sub ρ L a, substTermMap_evalLen sub ρ L b, evalSub_add']
  | .mul a b => by
      dsimp only [substTermMap, NumTerm.evalLen]
      rw [substTermMap_evalLen sub ρ L a, substTermMap_evalLen sub ρ L b, evalSub_mul']

/-- Congruence of `substTermMap` evaluation across maps agreeing up to `t.maxVar`. -/
private theorem evalLen_substTermMap_congr (s₁ s₂ : Nat → NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ y ≤ t.maxVar, (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
      (substTermMap s₁ t).evalLen ρ L = (substTermMap s₂ t).evalLen ρ L := by
  intro t h
  rw [substTermMap_evalLen, substTermMap_evalLen]
  exact evalLen_congr_upto _ _ L t h

private theorem evalSub_substNum_gen (s : Nat → NumTerm) (x : Nat) (t : NumTerm) (ρ L : Nat → Nat) :
    ∀ a : NumTerm, evalSub s ρ L (a.substNum x t) = evalSub (updateEnv s x (substTermMap s t)) ρ L a
  | .var y => by
      dsimp only [NumTerm.substNum, evalSub, NumTerm.evalLen]
      by_cases hy : y = x
      · subst hy; simp only [updateEnv_same, substTermMap_evalLen]; rfl
      · simp [updateEnv, hy]
  | .zero | .one | .len _ => rfl
  | .add a b => by
      dsimp only [NumTerm.substNum]
      rw [evalSub_add', evalSub_add', evalSub_substNum_gen s x t ρ L a, evalSub_substNum_gen s x t ρ L b]
  | .mul a b => by
      dsimp only [NumTerm.substNum]
      rw [evalSub_mul', evalSub_mul', evalSub_substNum_gen s x t ρ L a, evalSub_substNum_gen s x t ρ L b]

private theorem evalSub_mapVar_gen (ren : Nat → Nat) (s : Nat → NumTerm) (ρ L : Nat → Nat) :
    ∀ a : NumTerm, evalSub s ρ L (a.mapVar ren) = evalSub (fun y => s (ren y)) ρ L a
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b => by
      dsimp only [NumTerm.mapVar]
      rw [evalSub_add', evalSub_add', evalSub_mapVar_gen ren s ρ L a, evalSub_mapVar_gen ren s ρ L b]
  | .mul a b => by
      dsimp only [NumTerm.mapVar]
      rw [evalSub_mul', evalSub_mul', evalSub_mapVar_gen ren s ρ L a, evalSub_mapVar_gen ren s ρ L b]

private theorem evalSub_var' (s : Nat → NumTerm) (ρ L : Nat → Nat) (x : Nat) :
    evalSub s ρ L (.var x) = (s x).evalLen ρ L := rfl

/-- Equivalence of substituted equality atoms across congruent arithmetic environments. -/
theorem evalSub_eq_iff {A : List SigmaB0Form} (a₁ a₂ b₁ b₂ : NumTerm) (s₁ s₂ : Nat → NumTerm)
    (ha : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hb : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L b₁ = evalSub s₂ ρ L b₂) :
    ∀ ρ L, satArithList A ρ L →
      ((evalSub s₁ ρ L a₁ = evalSub s₁ ρ L b₁) ↔ (evalSub s₂ ρ L a₂ = evalSub s₂ ρ L b₂)) :=
  fun ρ L hA => by rw [ha ρ L hA, hb ρ L hA]

/-- Equivalence of substituted strict-inequality atoms across congruent arithmetic environments. -/
theorem evalSub_lt_iff {A : List SigmaB0Form} (a₁ a₂ b₁ b₂ : NumTerm) (s₁ s₂ : Nat → NumTerm)
    (ha : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hb : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L b₁ = evalSub s₂ ρ L b₂) :
    ∀ ρ L, satArithList A ρ L →
      ((evalSub s₁ ρ L a₁ < evalSub s₁ ρ L b₁) ↔ (evalSub s₂ ρ L a₂ < evalSub s₂ ρ L b₂)) :=
  fun ρ L hA => by rw [ha ρ L hA, hb ρ L hA]

/-- Equivalence of substituted weak-inequality atoms across congruent arithmetic environments. -/
theorem evalSub_le_iff {A : List SigmaB0Form} (a₁ a₂ b₁ b₂ : NumTerm) (s₁ s₂ : Nat → NumTerm)
    (ha : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hb : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L b₁ = evalSub s₂ ρ L b₂) :
    ∀ ρ L, satArithList A ρ L →
      ((evalSub s₁ ρ L a₁ ≤ evalSub s₁ ρ L b₁) ↔ (evalSub s₂ ρ L a₂ ≤ evalSub s₂ ρ L b₂)) :=
  fun ρ L hA => by rw [ha ρ L hA, hb ρ L hA]

/-- Symmetry of `SameArithShapeEnv`. -/
theorem sameArithShapeEnv_symm_pub {A : List SigmaB0Form}
    {φ₁ φ₂ : SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (h : SameArithShapeEnv A s₁ s₂ φ₁ φ₂) : SameArithShapeEnv A s₂ s₁ φ₂ φ₁ :=
  _root_.PNP.SecondOrderBoundedArith.sameArithShapeEnv_symm' φ₁ φ₂ s₁ s₂ h

/-- Transitivity of `SameArithShapeEnv`. -/
abbrev sameArithShapeEnv_trans {A : List SigmaB0Form} {φ₁ φ₂ φ₃ : SigmaB0Form}
    {s₁ s₂ s₃ : Nat → NumTerm} :
    SameArithShapeEnv A s₁ s₂ φ₁ φ₂ → SameArithShapeEnv A s₂ s₃ φ₂ φ₃ →
    SameArithShapeEnv A s₁ s₃ φ₁ φ₃ :=
  _root_.PNP.SecondOrderBoundedArith.sameArithShapeEnv_trans

private def sigmaB0BoundVarsGe (N : Nat) : SigmaB0Form → Prop
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => True
  | .neg φ => sigmaB0BoundVarsGe N φ
  | .and φ ψ | .or φ ψ => sigmaB0BoundVarsGe N φ ∧ sigmaB0BoundVarsGe N ψ
  | .bAll x _ φ | .bEx x _ φ => N ≤ x ∧ sigmaB0BoundVarsGe N φ

private theorem sigmaB0BoundVarsGe_mono {M N : Nat} (hMN : M ≤ N) :
    ∀ φ : SigmaB0Form, sigmaB0BoundVarsGe N φ → sigmaB0BoundVarsGe M φ
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, h => sigmaB0BoundVarsGe_mono hMN φ h
  | .and φ ψ, h | .or φ ψ, h =>
      ⟨sigmaB0BoundVarsGe_mono hMN φ h.1, sigmaB0BoundVarsGe_mono hMN ψ h.2⟩
  | .bAll _ _ φ, h | .bEx _ _ φ, h =>
      ⟨Nat.le_trans hMN h.1, sigmaB0BoundVarsGe_mono hMN φ h.2⟩

private theorem freshen_snd_ge (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (next : Nat), next ≤ (φ.freshen ren next).2
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => Nat.le_refl _
  | .neg φ, next => freshen_snd_ge ren φ next
  | .and φ ψ, next | .or φ ψ, next =>
      Nat.le_trans (freshen_snd_ge ren φ next) (freshen_snd_ge ren ψ _)
  | .bAll x _ φ, next | .bEx x _ φ, next =>
      Nat.le_trans (Nat.le_succ next) (freshen_snd_ge (updateEnv ren x next) φ (next + 1))

private theorem freshen_boundVarsGe (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (next : Nat), sigmaB0BoundVarsGe next (φ.freshen ren next).1
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, next => freshen_boundVarsGe ren φ next
  | .and φ ψ, next | .or φ ψ, next =>
      ⟨freshen_boundVarsGe ren φ next,
       sigmaB0BoundVarsGe_mono (freshen_snd_ge ren φ next) _ (freshen_boundVarsGe ren ψ _)⟩
  | .bAll x _ φ, next | .bEx x _ φ, next =>
      ⟨Nat.le_refl next,
       sigmaB0BoundVarsGe_mono (Nat.le_succ next) _
         (freshen_boundVarsGe (updateEnv ren x next) φ (next + 1))⟩

private theorem sameArithShapeEnv_freshen_left_gen {A : List SigmaB0Form} :
    ∀ (φ₁ φ₂ : SigmaB0Form) (ren : Nat → Nat) (next : Nat) (s₁ s₂ : Nat → NumTerm),
      (∀ y ≤ φ₁.maxVar, ren y < next) →
      SameArithShapeEnv A (fun y => s₁ (ren y)) s₂ φ₁ φ₂ →
      SameArithShapeEnv A s₁ s₂ (φ₁.freshen ren next).1 φ₂ := by
  intro φ₁; induction φ₁ with
  | eq _ _ | le _ _ | lt _ _ =>
      intro φ₂ ren _ s₁ s₂ _ h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h; try exact False.elim h)
      dsimp only [SigmaB0Form.freshen, SameArithShapeEnv]
      intro ρ L hA; rw [evalSub_mapVar_gen, evalSub_mapVar_gen]; exact h ρ L hA
  | mem _ _ =>
      intro φ₂ ren _ s₁ s₂ _ h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h; try exact False.elim h)
      dsimp only [SigmaB0Form.freshen, SameArithShapeEnv]
      refine ⟨h.1, fun ρ L hA => ?_⟩
      rw [evalSub_mapVar_gen]; exact h.2 ρ L hA
  | const _ =>
      intro φ₂ ren next s₁ s₂ _ h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h; try exact False.elim h)
      exact h
  | neg _ ih =>
      intro φ₂ ren next s₁ s₂ hren h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h; try exact False.elim h)
      exact ih _ ren next s₁ s₂ hren h
  | and _ _ iha ihb | or _ _ iha ihb =>
      intro φ₂ ren next s₁ s₂ hren h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h; try exact False.elim h)
      dsimp only [SigmaB0Form.freshen, SameArithShapeEnv]
      exact ⟨iha _ ren next s₁ s₂ (fun y hy => hren y (Nat.le_trans hy (Nat.le_max_left _ _))) h.1,
        ihb _ ren _ s₁ s₂ (fun y hy => Nat.lt_of_lt_of_le
          (hren y (Nat.le_trans hy (Nat.le_max_right _ _))) (freshen_snd_ge ren _ next)) h.2⟩
  | bAll x₁ b₁ body₁ ih | bEx x₁ b₁ body₁ ih =>
      intro φ₂ ren next s₁ s₂ hren h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h; try exact False.elim h)
      dsimp only [SigmaB0Form.freshen, SameArithShapeEnv]
      refine ⟨fun ρ L hA => ?_, fun t => ?_⟩
      · rw [evalSub_mapVar_gen]; exact h.1 ρ L hA
      · refine ih _ (updateEnv ren x₁ next) (next + 1) (updateEnv s₁ next t) _ ?_ ?_
        · intro y hy; by_cases hyx : y = x₁
          · subst hyx; simp [updateEnv]
          · simp only [updateEnv, hyx, ite_false]
            exact Nat.lt_succ_of_lt (hren y (Nat.le_trans hy
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
        · have h1 := sameArithShapeEnv_self A body₁
            (fun y => updateEnv s₁ next t (updateEnv ren x₁ next y))
            (updateEnv (fun y => s₁ (ren y)) x₁ t) fun y hy ρ L _ => by
              by_cases hyx : y = x₁
              · subst hyx; simp [updateEnv]
              · have hy_max : ren y < next := hren y (Nat.le_trans hy
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
                have hne : ren y ≠ next := Nat.ne_of_lt hy_max
                simp [updateEnv, hyx, hne]
          exact sameArithShapeEnv_trans h1 (h.2 t)

private theorem sameArithShapeEnv_substNumRaw_any {A : List SigmaB0Form} (x : Nat) (t : NumTerm) :
    ∀ (φ₁ φ₂ : SigmaB0Form) (s₁ s₂ : Nat → NumTerm),
      sigmaB0BoundVarsGe (t.maxVar + 1) φ₁ →
      SameArithShapeEnv A (updateEnv s₁ x (substTermMap s₁ t)) s₂ φ₁ φ₂ →
      SameArithShapeEnv A s₁ s₂ (φ₁.substNumRaw x t) φ₂ := by
  intro φ₁; induction φ₁ with
  | eq _ _ | le _ _ | lt _ _ =>
      intro φ₂ s₁ s₂ _ h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h; try exact False.elim h)
      dsimp only [SigmaB0Form.substNumRaw, SameArithShapeEnv]
      intro ρ L hA; rw [evalSub_substNum_gen, evalSub_substNum_gen]; exact h ρ L hA
  | mem _ _ =>
      intro φ₂ s₁ s₂ _ h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h; try exact False.elim h)
      dsimp only [SigmaB0Form.substNumRaw, SameArithShapeEnv]
      refine ⟨h.1, fun ρ L hA => ?_⟩
      rw [evalSub_substNum_gen]; exact h.2 ρ L hA
  | const _ =>
      intro φ₂ s₁ s₂ _ h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h; try exact False.elim h)
      exact h
  | neg _ ih =>
      intro φ₂ s₁ s₂ hbv h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h; try exact False.elim h)
      exact ih _ s₁ s₂ hbv h
  | and _ _ iha ihb | or _ _ iha ihb =>
      intro φ₂ s₁ s₂ hbv h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h; try exact False.elim h)
      exact ⟨iha _ s₁ s₂ hbv.1 h.1, ihb _ s₁ s₂ hbv.2 h.2⟩
  | bAll y₁ b₁ ψ₁ ih | bEx y₁ b₁ ψ₁ ih =>
      intro φ₂ s₁ s₂ hbv h
      cases φ₂ <;> (dsimp only [SameArithShapeEnv] at h; try exact False.elim h)
      dsimp only [SigmaB0Form.substNumRaw, SameArithShapeEnv]
      refine ⟨fun ρ L hA => ?_, fun r => ?_⟩
      · rw [evalSub_substNum_gen]; exact h.1 ρ L hA
      · by_cases hyx : y₁ = x
        · subst hyx; simp only [↓reduceIte]
          have hcongr : updateEnv (updateEnv s₁ y₁ (substTermMap s₁ t)) y₁ r = updateEnv s₁ y₁ r := by
            funext z; by_cases hz : z = y₁ <;> simp [updateEnv, hz]
          have h1 := sameArithShapeEnv_self A ψ₁ (updateEnv s₁ y₁ r)
            (updateEnv (updateEnv s₁ y₁ (substTermMap s₁ t)) y₁ r) fun z _ _ _ _ => by
              rw [hcongr]
          exact sameArithShapeEnv_trans h1 (h.2 r)
        · simp only [hyx, ↓reduceIte]
          have hy_gt : t.maxVar < y₁ := hbv.1
          have htm : ∀ ρ L, (substTermMap (updateEnv s₁ y₁ r) t).evalLen ρ L =
              (substTermMap s₁ t).evalLen ρ L := fun ρ L =>
            evalLen_substTermMap_congr (updateEnv s₁ y₁ r) s₁ ρ L t fun z hz => by
              have hne : z ≠ y₁ := Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hy_gt)
              simp [updateEnv, hne]
          refine ih _ (updateEnv s₁ y₁ r) _ hbv.2 ?_
          have h1 := sameArithShapeEnv_self A ψ₁
            (updateEnv (updateEnv s₁ y₁ r) x (substTermMap (updateEnv s₁ y₁ r) t))
            (updateEnv (updateEnv s₁ x (substTermMap s₁ t)) y₁ r) fun z _ ρ L _ => by
              by_cases hzx : z = x
              · subst hzx; rw [updateEnv_same, updateEnv_ne _ _ (Ne.symm hyx), updateEnv_same, htm ρ L]
              · by_cases hzy : z = y₁
                · subst hzy; rw [updateEnv_ne _ _ hzx, updateEnv_same, updateEnv_same]
                · rw [updateEnv_ne _ _ hzx, updateEnv_ne _ _ hzy, updateEnv_ne _ _ hzy, updateEnv_ne _ _ hzx]
          exact sameArithShapeEnv_trans h1 (h.2 r)

/-- Generalized `substNum` preservation under ANY symbolic environment pair `(s₁, s₂)`. -/
theorem sameArithShapeEnv_substNum_any {A : List SigmaB0Form} (x : Nat) (t : NumTerm)
    (φ₁ φ₂ : SigmaB0Form) (s₁ s₂ : Nat → NumTerm)
    (h : SameArithShapeEnv A (updateEnv s₁ x (substTermMap s₁ t)) s₂ φ₁ φ₂) :
    SameArithShapeEnv A s₁ s₂ (φ₁.substNum x t) φ₂ := by
  dsimp only [SigmaB0Form.substNum]
  let next := max φ₁.maxVar t.maxVar + 1
  have hbv : sigmaB0BoundVarsGe (t.maxVar + 1) (φ₁.freshen id next).1 :=
    sigmaB0BoundVarsGe_mono (by dsimp only [next]; omega) _ (freshen_boundVarsGe id φ₁ next)
  exact sameArithShapeEnv_substNumRaw_any x t (φ₁.freshen id next).1 φ₂ s₁ s₂ hbv
    (sameArithShapeEnv_freshen_left_gen φ₁ φ₂ id next _ s₂
      (fun y hy => by dsimp only [id, next]; omega) h)

/-- Fresh edge-only base numeric index strictly above `edgeForm`, `uVar`, and `vVar`. -/
def BoundedIterInstance.edgeBaseVar (I : BoundedIterInstance) : Nat :=
  max I.edgeForm.maxVar (max I.uVar I.vVar) + 1

/-- Fresh base numeric index strictly above `mTerm`, `mTerm.maxVar + 2`, `edgeForm`, `uVar`, and `vVar`. -/
def BoundedIterInstance.baseVar (I : BoundedIterInstance) : Nat :=
  max (I.mTerm.maxVar + 2) (max I.edgeForm.maxVar (max I.uVar I.vVar)) + 1

/-- Simultaneous edge formula `I.edgeForm(uT, vT)` avoiding variable capture between `uT` and `vT`. -/
def BoundedIterInstance.edgeAt (I : BoundedIterInstance) (uT vT : NumTerm) : SigmaB0Form :=
  let uB := max I.baseVar (max uT.maxVar vT.maxVar) + 1
  let vB := uB + 1
  (((I.edgeForm.substNum I.uVar (.var uB)).substNum I.vVar (.var vB)).substNum uB uT).substNum vB vT

/-- String-variable bound on `I.edgeAt uT vT`. -/
theorem BoundedIterInstance.edgeAt_str0 (I : BoundedIterInstance) (uT vT : NumTerm) :
    sigmaB0MaxStrVar (I.edgeAt uT vT) ≤ max (numTermMaxStrVar uT) (numTermMaxStrVar vT) := by
  dsimp only [BoundedIterInstance.edgeAt]
  set uB := max I.baseVar (max uT.maxVar vT.maxVar) + 1
  have h1 := sigmaB0MaxStrVar_substNum I.edgeForm I.uVar (.var uB)
  have h2 := sigmaB0MaxStrVar_substNum (I.edgeForm.substNum I.uVar (.var uB)) I.vVar (.var (uB + 1))
  have h3 := sigmaB0MaxStrVar_substNum
    ((I.edgeForm.substNum I.uVar (.var uB)).substNum I.vVar (.var (uB + 1))) uB uT
  have h4 := sigmaB0MaxStrVar_substNum
    (((I.edgeForm.substNum I.uVar (.var uB)).substNum I.vVar (.var (uB + 1))).substNum uB uT) (uB + 1) vT
  simp only [I.edgeForm_str0, numTermMaxStrVar] at h1 h2 h3 h4; omega

/-- Connects `I.edgeAt uT vT` back to `I.edgeForm` under arbitrary `(s₁, s₂)`. -/
theorem sameArithShapeEnv_edgeAt_to_orig (I : BoundedIterInstance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm) (uT vT : NumTerm)
    (hother : ∀ y < I.edgeBaseVar, y ≠ I.uVar → y ≠ I.vVar →
      ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hu : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L uT = (s₂ I.uVar).evalLen ρ L)
    (hv : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L vT = (s₂ I.vVar).evalLen ρ L) :
    SameArithShapeEnv A s₁ s₂ (I.edgeAt uT vT) I.edgeForm := by
  dsimp only [BoundedIterInstance.edgeAt]
  set uB := max I.baseVar (max uT.maxVar vT.maxVar) + 1
  set vB := uB + 1
  have hbase_ge : I.edgeBaseVar ≤ I.baseVar := by
    dsimp only [BoundedIterInstance.edgeBaseVar, BoundedIterInstance.baseVar]; omega
  refine sameArithShapeEnv_substNum_any vB vT _ _ s₁ s₂ ?_
  refine sameArithShapeEnv_substNum_any uB uT _ _ _ s₂ ?_
  refine sameArithShapeEnv_substNum_any I.vVar (.var vB) _ _ _ s₂ ?_
  refine sameArithShapeEnv_substNum_any I.uVar (.var uB) _ _ _ s₂ ?_
  refine sameArithShapeEnv_self A I.edgeForm _ s₂ fun y hy ρ L hA => ?_
  have hyb : y < I.edgeBaseVar := by
    have : I.edgeForm.maxVar < I.edgeBaseVar := by dsimp only [BoundedIterInstance.edgeBaseVar]; omega
    omega
  have huB_ne : uB ≠ vB := by dsimp [uB, vB]; omega
  have hiv_ne_uB : I.vVar ≠ uB := by
    have : I.vVar < I.edgeBaseVar := by dsimp only [BoundedIterInstance.edgeBaseVar]; omega
    omega
  have hiv_ne_vB : I.vVar ≠ vB := by
    have : I.vVar < I.edgeBaseVar := by dsimp only [BoundedIterInstance.edgeBaseVar]; omega
    omega
  have hiu_ne_uB : I.uVar ≠ uB := by
    have : I.uVar < I.edgeBaseVar := by dsimp only [BoundedIterInstance.edgeBaseVar]; omega
    omega
  have hiu_ne_iv : I.uVar ≠ I.vVar := I.uv_ne
  have hs_u : (substTermMap (updateEnv s₁ vB (substTermMap s₁ vT)) uT).evalLen ρ L =
      (s₂ I.uVar).evalLen ρ L := by
    rw [substTermMap_evalLen]
    have hcongr : evalSub (updateEnv s₁ vB (substTermMap s₁ vT)) ρ L uT = evalSub s₁ ρ L uT :=
      evalLen_congr_upto _ _ L uT fun z hz => by
        have hzv : z ≠ vB := by dsimp [vB, uB]; omega
        simp [updateEnv, hzv]
    rw [hcongr]; exact hu ρ L hA
  by_cases hyu : y = I.uVar
  · rw [hyu, updateEnv_same, substTermMap, updateEnv_ne _ _ hiv_ne_uB.symm, updateEnv_same, hs_u]
  · by_cases hyv : y = I.vVar
    · rw [hyv, updateEnv_ne _ _ hiu_ne_iv.symm, updateEnv_same, substTermMap,
        updateEnv_ne _ _ huB_ne.symm, updateEnv_same, substTermMap_evalLen]
      exact hv ρ L hA
    · have hy_uB : y ≠ uB := by omega
      have hy_vB : y ≠ vB := by omega
      simp only [substTermMap, updateEnv, hyu, hyv, hy_uB, hy_vB, ite_false]
      exact hother y hyb hyu hyv ρ L hA

/-- General two-sided shape equivalence for `I.edgeAt u₁ v₁` vs `I.edgeAt u₂ v₂`. -/
theorem sameArithShapeEnv_edgeAt (I : BoundedIterInstance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm) (u₁ v₁ u₂ v₂ : NumTerm)
    (hbase : ∀ y < I.edgeBaseVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hu : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv A s₁ s₂ (I.edgeAt u₁ v₁) (I.edgeAt u₂ v₂) := by
  let sMid := updateEnv (updateEnv s₁ I.uVar (substTermMap s₁ u₁)) I.vVar (substTermMap s₁ v₁)
  have h1 : SameArithShapeEnv A s₁ sMid (I.edgeAt u₁ v₁) I.edgeForm := by
    refine sameArithShapeEnv_edgeAt_to_orig I A s₁ sMid u₁ v₁
      (fun y _ hyu hyv ρ L _ => by simp [sMid, updateEnv, hyu, hyv])
      (fun ρ L _ => by
        dsimp only [sMid]
        rw [updateEnv_ne _ _ I.uv_ne, updateEnv_same, substTermMap_evalLen])
      (fun ρ L _ => by
        dsimp only [sMid]
        rw [updateEnv_same, substTermMap_evalLen])
  have h2 : SameArithShapeEnv A s₂ sMid (I.edgeAt u₂ v₂) I.edgeForm := by
    refine sameArithShapeEnv_edgeAt_to_orig I A s₂ sMid u₂ v₂
      (fun y hy hyu hyv ρ L hA => by
        simp [sMid, updateEnv, hyu, hyv]; exact (hbase y hy ρ L hA).symm)
      (fun ρ L hA => by
        simp only [sMid, updateEnv_ne _ _ I.uv_ne, updateEnv_same, substTermMap_evalLen]
        exact (hu ρ L hA).symm)
      (fun ρ L hA => by
        simp only [sMid, updateEnv_same, substTermMap_evalLen]
        exact (hv ρ L hA).symm)
  exact sameArithShapeEnv_trans h1 (sameArithShapeEnv_symm_pub h2)

/-- Fixed-binder successor predicate `v = succ_I(u)` (`fixedSuccForm`) using `I.edgeAt` and
fresh bound variable `> max I.baseVar (max uT.maxVar vT.maxVar)`. -/
def BoundedIterInstance.fixedSuccForm (I : BoundedIterInstance) (uT vT : NumTerm) : SigmaB0Form :=
  let m := I.mTerm
  let wB := max I.baseVar (max uT.maxVar vT.maxVar) + 1
  .or
    (.and (.lt vT m) (.and (I.edgeAt uT vT) (.bAll wB vT (.neg (I.edgeAt uT (.var wB))))))
    (.and (.eq vT m) (.bAll wB m (.neg (I.edgeAt uT (.var wB)))))

/-- General two-sided shape equivalence for `I.fixedSuccForm u₁ v₁` vs `I.fixedSuccForm u₂ v₂`
from split agreement on `I.mTerm` variables and `I.edgeBaseVar`. -/
theorem sameArithShapeEnv_fixedSuccForm_split (I : BoundedIterInstance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm) (u₁ v₁ u₂ v₂ : NumTerm)
    (hm_base : ∀ y ≤ I.mTerm.maxVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hedge : ∀ y < I.edgeBaseVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hu : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv A s₁ s₂ (I.fixedSuccForm u₁ v₁) (I.fixedSuccForm u₂ v₂) := by
  dsimp only [BoundedIterInstance.fixedSuccForm]
  set w1 := max I.baseVar (max u₁.maxVar v₁.maxVar) + 1
  set w2 := max I.baseVar (max u₂.maxVar v₂.maxVar) + 1
  have hm : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L I.mTerm = evalSub s₂ ρ L I.mTerm :=
    fun ρ L hA => evalLen_congr_upto _ _ L I.mTerm fun y hy => hm_base y hy ρ L hA
  refine ⟨⟨evalSub_lt_iff v₁ v₂ I.mTerm I.mTerm s₁ s₂ hv hm,
      ⟨sameArithShapeEnv_edgeAt I A s₁ s₂ u₁ v₁ u₂ v₂ hedge hu hv,
       hv, fun t => ?_⟩⟩,
    ⟨evalSub_eq_iff v₁ v₂ I.mTerm I.mTerm s₁ s₂ hv hm,
     hm, fun t => ?_⟩⟩
  · refine sameArithShapeEnv_edgeAt I A (updateEnv s₁ w1 t) (updateEnv s₂ w2 t)
      u₁ (.var w1) u₂ (.var w2)
      (fun y hy ρ L hA => by
        have hyb : y < I.baseVar := Nat.lt_of_lt_of_le hy
          (by dsimp only [BoundedIterInstance.edgeBaseVar, BoundedIterInstance.baseVar]; omega)
        simp only [updateEnv, show y ≠ w1 by dsimp [w1]; omega,
          show y ≠ w2 by dsimp [w2]; omega, ite_false]
        exact hedge y hy ρ L hA)
      (fun ρ L hA => by
        have h1 : evalSub (updateEnv s₁ w1 t) ρ L u₁ = evalSub s₁ ρ L u₁ :=
          evalLen_congr_upto _ _ L u₁ fun y hy => by simp [updateEnv, show y ≠ w1 by dsimp [w1]; omega]
        have h2 : evalSub (updateEnv s₂ w2 t) ρ L u₂ = evalSub s₂ ρ L u₂ :=
          evalLen_congr_upto _ _ L u₂ fun y hy => by simp [updateEnv, show y ≠ w2 by dsimp [w2]; omega]
        rw [h1, h2]; exact hu ρ L hA)
      (fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
  · refine sameArithShapeEnv_edgeAt I A (updateEnv s₁ w1 t) (updateEnv s₂ w2 t)
      u₁ (.var w1) u₂ (.var w2)
      (fun y hy ρ L hA => by
        have hyb : y < I.baseVar := Nat.lt_of_lt_of_le hy
          (by dsimp only [BoundedIterInstance.edgeBaseVar, BoundedIterInstance.baseVar]; omega)
        simp only [updateEnv, show y ≠ w1 by dsimp [w1]; omega,
          show y ≠ w2 by dsimp [w2]; omega, ite_false]
        exact hedge y hy ρ L hA)
      (fun ρ L hA => by
        have h1 : evalSub (updateEnv s₁ w1 t) ρ L u₁ = evalSub s₁ ρ L u₁ :=
          evalLen_congr_upto _ _ L u₁ fun y hy => by simp [updateEnv, show y ≠ w1 by dsimp [w1]; omega]
        have h2 : evalSub (updateEnv s₂ w2 t) ρ L u₂ = evalSub s₂ ρ L u₂ :=
          evalLen_congr_upto _ _ L u₂ fun y hy => by simp [updateEnv, show y ≠ w2 by dsimp [w2]; omega]
        rw [h1, h2]; exact hu ρ L hA)
      (fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv])

/-- General two-sided shape equivalence for `I.fixedSuccForm u₁ v₁` vs `I.fixedSuccForm u₂ v₂`. -/
theorem sameArithShapeEnv_fixedSuccForm (I : BoundedIterInstance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm) (u₁ v₁ u₂ v₂ : NumTerm)
    (hbase : ∀ y < I.baseVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hu : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv A s₁ s₂ (I.fixedSuccForm u₁ v₁) (I.fixedSuccForm u₂ v₂) :=
  sameArithShapeEnv_fixedSuccForm_split I A s₁ s₂ u₁ v₁ u₂ v₂
    (fun y hy => hbase y (by dsimp only [BoundedIterInstance.baseVar] at *; omega))
    (fun y hy => hbase y (by
      dsimp only [BoundedIterInstance.edgeBaseVar, BoundedIterInstance.baseVar] at *; omega))
    hu hv

/-- Sequential edge substitution helper linking `(I.edgeForm.substNum I.uVar (.var uF)).substNum I.vVar (.var vF)`
back to `I.edgeForm`. -/
private theorem sameArithShapeEnv_seqEdge_to_orig (I : BoundedIterInstance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm) (uF vF : Nat) (huF : I.edgeBaseVar ≤ uF) (_hvF : I.edgeBaseVar ≤ vF) (_hne : uF ≠ vF)
    (hother : ∀ y < I.edgeBaseVar, y ≠ I.uVar → y ≠ I.vVar →
      ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hu : ∀ ρ L, satArithList A ρ L → (s₁ uF).evalLen ρ L = (s₂ I.uVar).evalLen ρ L)
    (hv : ∀ ρ L, satArithList A ρ L → (s₁ vF).evalLen ρ L = (s₂ I.vVar).evalLen ρ L) :
    SameArithShapeEnv A s₁ s₂
      ((I.edgeForm.substNum I.uVar (.var uF)).substNum I.vVar (.var vF)) I.edgeForm := by
  refine sameArithShapeEnv_substNum_any I.vVar (.var vF) _ _ s₁ s₂ ?_
  refine sameArithShapeEnv_substNum_any I.uVar (.var uF) _ _ _ s₂ ?_
  refine sameArithShapeEnv_self A I.edgeForm _ s₂ fun y hy ρ L hA => ?_
  have hyb : y < I.edgeBaseVar := by
    have : I.edgeForm.maxVar < I.edgeBaseVar := by dsimp only [BoundedIterInstance.edgeBaseVar]; omega
    omega
  have hiv_ne_uF : I.vVar ≠ uF := by
    have : I.vVar < I.edgeBaseVar := by dsimp only [BoundedIterInstance.edgeBaseVar]; omega
    omega
  by_cases hyu : y = I.uVar
  · rw [hyu, updateEnv_same, substTermMap, updateEnv_ne _ _ hiv_ne_uF.symm]
    exact hu ρ L hA
  · by_cases hyv : y = I.vVar
    · rw [hyv, updateEnv_ne _ _ I.uv_ne.symm, updateEnv_same, substTermMap]
      exact hv ρ L hA
    · simp only [updateEnv, hyu, hyv, ite_false]
      exact hother y hyb hyu hyv ρ L hA

/-- Equivalence between sequential edge substitution `(uF, vF)` and `I.edgeAt uT vT`. -/
private theorem sameArithShapeEnv_seqEdge_vs_edgeAt (I : BoundedIterInstance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm) (uF vF : Nat) (uT vT : NumTerm)
    (huF : I.edgeBaseVar ≤ uF) (hvF : I.edgeBaseVar ≤ vF) (hne : uF ≠ vF)
    (hbase : ∀ y < I.edgeBaseVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hu : ∀ ρ L, satArithList A ρ L → (s₁ uF).evalLen ρ L = evalSub s₂ ρ L uT)
    (hv : ∀ ρ L, satArithList A ρ L → (s₁ vF).evalLen ρ L = evalSub s₂ ρ L vT) :
    SameArithShapeEnv A s₁ s₂
      ((I.edgeForm.substNum I.uVar (.var uF)).substNum I.vVar (.var vF)) (I.edgeAt uT vT) := by
  let sMid := updateEnv (updateEnv s₁ I.uVar (s₁ uF)) I.vVar (s₁ vF)
  have h1 : SameArithShapeEnv A s₁ sMid
      ((I.edgeForm.substNum I.uVar (.var uF)).substNum I.vVar (.var vF)) I.edgeForm := by
    refine sameArithShapeEnv_seqEdge_to_orig I A s₁ sMid uF vF huF hvF hne
      (fun y _ hyu hyv ρ L _ => by simp [sMid, updateEnv, hyu, hyv])
      (fun ρ L _ => by dsimp only [sMid]; rw [updateEnv_ne _ _ I.uv_ne, updateEnv_same])
      (fun ρ L _ => by dsimp only [sMid]; rw [updateEnv_same])
  have h2 : SameArithShapeEnv A s₂ sMid (I.edgeAt uT vT) I.edgeForm := by
    refine sameArithShapeEnv_edgeAt_to_orig I A s₂ sMid uT vT
      (fun y hy hyu hyv ρ L hA => by
        simp [sMid, updateEnv, hyu, hyv]; exact (hbase y hy ρ L hA).symm)
      (fun ρ L hA => by
        simp only [sMid, updateEnv_ne _ _ I.uv_ne, updateEnv_same]
        exact (hu ρ L hA).symm)
      (fun ρ L hA => by
        simp only [sMid, updateEnv_same]
        exact (hv ρ L hA).symm)
  exact sameArithShapeEnv_trans h1 (sameArithShapeEnv_symm_pub h2)

/-- Helper connecting the inner body of `I.isSuccForm uT vT` with `.and (.eq uT' uT) (.eq vT' vT)` and
`I.fixedSuccForm uT' vT'`. -/
private theorem sameArithShapeEnv_isSuccBody (I : BoundedIterInstance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm) (uF vF wF : Nat) (uT vT uT' vT' : NumTerm)
    (huF_e : I.edgeBaseVar ≤ uF) (_huF_m : I.mTerm.maxVar < uF) (hvF : uF < vF) (hwF : vF < wF)
    (hedge : ∀ y < I.edgeBaseVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hm_base : ∀ y ≤ I.mTerm.maxVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (huf_val : ∀ ρ L, satArithList A ρ L → (s₁ uF).evalLen ρ L = evalSub s₂ ρ L uT')
    (hvf_val : ∀ ρ L, satArithList A ρ L → (s₁ vF).evalLen ρ L = evalSub s₂ ρ L vT')
    (huT : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L uT = evalSub s₂ ρ L uT)
    (hvT : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L vT = evalSub s₂ ρ L vT) :
    SameArithShapeEnv A s₁ s₂
      (.and (.and (.eq (.var uF) uT) (.eq (.var vF) vT))
        (.or (.and (.lt (.var vF) I.mTerm)
            (.and ((I.edgeForm.substNum I.uVar (.var uF)).substNum I.vVar (.var vF))
              (.bAll wF (.var vF)
                (.neg ((I.edgeForm.substNum I.uVar (.var uF)).substNum I.vVar (.var wF))))))
          (.and (.eq (.var vF) I.mTerm)
            (.bAll wF I.mTerm
              (.neg ((I.edgeForm.substNum I.uVar (.var uF)).substNum I.vVar (.var wF)))))))
      (.and (.and (.eq uT' uT) (.eq vT' vT)) (I.fixedSuccForm uT' vT')) := by
  dsimp only [BoundedIterInstance.fixedSuccForm, SameArithShapeEnv]
  set wB := max I.baseVar (max uT'.maxVar vT'.maxVar) + 1
  have hwB_e : I.edgeBaseVar ≤ wB := by
    dsimp only [wB, BoundedIterInstance.edgeBaseVar, BoundedIterInstance.baseVar]; omega
  have hm : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L I.mTerm = evalSub s₂ ρ L I.mTerm :=
    fun ρ L hA => evalLen_congr_upto _ _ L I.mTerm fun y hy => hm_base y hy ρ L hA
  have huf_sub : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L (.var uF) = evalSub s₂ ρ L uT' := huf_val
  have hvf_sub : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L (.var vF) = evalSub s₂ ρ L vT' := hvf_val
  refine ⟨⟨evalSub_eq_iff (.var uF) uT' uT uT s₁ s₂ huf_sub huT,
      evalSub_eq_iff (.var vF) vT' vT vT s₁ s₂ hvf_sub hvT⟩,
    ⟨⟨evalSub_lt_iff (.var vF) vT' I.mTerm I.mTerm s₁ s₂ hvf_sub hm,
      ⟨sameArithShapeEnv_seqEdge_vs_edgeAt I A s₁ s₂ uF vF uT' vT'
          huF_e (by omega) (by omega) hedge huf_val hvf_val,
       hvf_sub, fun t => ?_⟩⟩,
     ⟨evalSub_eq_iff (.var vF) vT' I.mTerm I.mTerm s₁ s₂ hvf_sub hm,
      hm, fun t => ?_⟩⟩⟩
  · refine sameArithShapeEnv_seqEdge_vs_edgeAt I A (updateEnv s₁ wF t) (updateEnv s₂ wB t)
      uF wF uT' (.var wB) huF_e (by omega) (by omega)
      (fun y hy ρ L hA => by
        simp only [updateEnv, show y ≠ wF by omega, show y ≠ wB by omega, ite_false]
        exact hedge y hy ρ L hA)
      (fun ρ L hA => by
        simp only [updateEnv, show uF ≠ wF by omega, ite_false]
        rw [huf_val ρ L hA]
        exact evalLen_congr_upto _ _ L uT' fun y hy => by
          simp [updateEnv, show y ≠ wB by dsimp [wB]; omega])
      (fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
  · refine sameArithShapeEnv_seqEdge_vs_edgeAt I A (updateEnv s₁ wF t) (updateEnv s₂ wB t)
      uF wF uT' (.var wB) huF_e (by omega) (by omega)
      (fun y hy ρ L hA => by
        simp only [updateEnv, show y ≠ wF by omega, show y ≠ wB by omega, ite_false]
        exact hedge y hy ρ L hA)
      (fun ρ L hA => by
        simp only [updateEnv, show uF ≠ wF by omega, ite_false]
        rw [huf_val ρ L hA]
        exact evalLen_congr_upto _ _ L uT' fun y hy => by
          simp [updateEnv, show y ≠ wB by dsimp [wB]; omega])
      (fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv])

/-- Arithmetic atom implication helper in `V0ExtProof`. -/
private def v0ArithImp' (a b : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L a = true → satArithAtom ρ L b = true) :
    V0ExtProof [a] [b] :=
  .basicArith (fun ψ hψ => by
    rcases List.mem_append.mp hψ with h | h <;>
      rcases List.mem_singleton.mp h with rfl <;> assumption)
    fun ρ L h => ⟨b, List.mem_cons_self, hv ρ L (h a List.mem_cons_self)⟩

/-- Reflexive list membership inclusion helper. -/
theorem mem_refl_ {α : Type*} (l : List α) : ∀ x ∈ l, x ∈ l := fun _ h => h

/-- Weakening wrapper for `V0ExtProof` on both sides. -/
def v0w_ {Γ' Δ' Γ Δ : List SigmaB0Form} (p : V0ExtProof Γ' Δ')
    (hΓ : ∀ φ ∈ Γ', φ ∈ Γ := by v0mem) (hΔ : ∀ φ ∈ Δ', φ ∈ Δ := by v0mem) : V0ExtProof Γ Δ :=
  v0W p hΓ hΔ

/-- Left-weakening wrapper for `V0ExtProof`. -/
def v0wL_ {Γ' Γ Δ : List SigmaB0Form} (p : V0ExtProof Γ' Δ)
    (hΓ : ∀ φ ∈ Γ', φ ∈ Γ := by v0mem) : V0ExtProof Γ Δ :=
  v0W p hΓ (mem_refl_ Δ)

private def arithBot2 (a b : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hunsat : ∀ ρ L : Nat → Nat, satArithAtom ρ L a = true → satArithAtom ρ L b = true → False) :
    V0ExtProof [a, b] [] :=
  .basicArith (fun ψ hψ => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl <;> assumption)
    fun ρ L h => False.elim (hunsat ρ L (h a List.mem_cons_self)
      (h b (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Unsatisfiable 3-atom arithmetic sequent rule in `V0ExtProof`. -/
def arithBot3 (a b c : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hc : c.isArithAtom = true)
    (hunsat : ∀ ρ L : Nat → Nat,
      satArithAtom ρ L a = true → satArithAtom ρ L b = true → satArithAtom ρ L c = true → False) :
    V0ExtProof [a, b, c] [] :=
  .basicArith (fun ψ hψ => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl <;> assumption)
    fun ρ L h => False.elim (hunsat ρ L (h a List.mem_cons_self)
      (h b (List.mem_cons_of_mem _ List.mem_cons_self))
      (h c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- 2-premise arithmetic implication rule in `V0ExtProof`. -/
def arithImp2 (a b c : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hc : c.isArithAtom = true)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L a = true → satArithAtom ρ L b = true →
      satArithAtom ρ L c = true) :
    V0ExtProof [a, b] [c] :=
  .basicArith (fun ψ hψ => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with (rfl | rfl) | rfl <;> assumption)
    fun ρ L h => ⟨c, List.mem_cons_self,
      hv ρ L (h a List.mem_cons_self) (h b (List.mem_cons_of_mem _ List.mem_cons_self))⟩

private def arithOrSplit (a b : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hcov : ∀ ρ L : Nat → Nat, satArithAtom ρ L a = true ∨ satArithAtom ρ L b = true) :
    V0ExtProof [] [a, b] :=
  .basicArith (fun ψ hψ => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hψ
    rcases hψ with rfl | rfl <;> assumption)
    fun ρ L _ => by
      rcases hcov ρ L with ha1 | hb1
      · exact ⟨a, List.mem_cons_self, ha1⟩
      · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hb1⟩

private def arithLtAddOneToLe (a b : NumTerm) :
    V0ExtProof [.lt a (.add b .one)] [.le a b] :=
  v0ArithImp' (.lt a (.add b .one)) (.le a b) rfl rfl fun ρ L h => by
    dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
    exact decide_eq_true (Nat.le_of_lt_succ (of_decide_eq_true h))

private def arithLtWeakenOne (a b : NumTerm) :
    V0ExtProof [.lt a (.add b .one)] [.lt a (.add (.add b .one) .one)] :=
  v0ArithImp' (.lt a (.add b .one)) (.lt a (.add (.add b .one) .one)) rfl rfl fun ρ L h => by
    dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
    exact decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true h))

/-- Syntactic conversion `[.le uT I.mTerm, .le vT I.mTerm, I.fixedSuccForm uT vT] ⇒ [I.isSuccForm uT vT]`. -/
def v0_fixedSucc_to_isSucc (I : BoundedIterInstance) (uT vT : NumTerm) :
    V0ExtProof [.le uT I.mTerm, .le vT I.mTerm, I.fixedSuccForm uT vT] [I.isSuccForm uT vT] := by
  let uFresh := max I.mTerm.maxVar (max I.edgeForm.maxVar (max (max I.uVar I.vVar) (max uT.maxVar vT.maxVar))) + 1
  let vFresh := uFresh + 1; let wFresh := vFresh + 1
  let e_uv := (I.edgeForm.substNum I.uVar (.var uFresh)).substNum I.vVar (.var vFresh)
  let e_uw := (I.edgeForm.substNum I.uVar (.var uFresh)).substNum I.vVar (.var wFresh)
  let inner : SigmaB0Form := SigmaB0Form.and (.and (.eq (.var uFresh) uT) (.eq (.var vFresh) vT))
    (.or (.and (.lt (.var vFresh) I.mTerm) (.and e_uv (.bAll wFresh (.var vFresh) (.neg e_uw))))
      (.and (.eq (.var vFresh) I.mTerm) (.bAll wFresh I.mTerm (.neg e_uw))))
  let midBody : SigmaB0Form :=
    SigmaB0Form.and (.and (.eq uT uT) (.eq (.var vFresh) vT)) (I.fixedSuccForm uT (.var vFresh))
  let mid : SigmaB0Form := .bEx vFresh (.add I.mTerm .one) midBody
  let leaf : SigmaB0Form := SigmaB0Form.and (.and (.eq uT uT) (.eq vT vT)) (I.fixedSuccForm uT vT)
  have huFresh_e : I.edgeBaseVar ≤ uFresh := by
    dsimp [BoundedIterInstance.edgeBaseVar, uFresh]; omega
  have huFresh_m : I.mTerm.maxVar < uFresh := by dsimp [uFresh]; omega
  have huFresh_u : uT.maxVar < uFresh := by dsimp [uFresh]; omega
  have huFresh_v : vT.maxVar < uFresh := by dsimp [uFresh]; omega
  have h1 : SameArithShapeEnv [] (updateEnv NumTerm.var uFresh uT) NumTerm.var
      (.bEx vFresh (.add I.mTerm .one) inner) mid := by
    refine ⟨fun ρ L _ => by
        dsimp only [evalSub]
        exact evalLen_congr_upto _ _ L (.add I.mTerm .one) fun y hy => by
          dsimp [NumTerm.maxVar] at hy; simp [updateEnv, show y ≠ uFresh by omega],
      fun t => ?_⟩
    refine sameArithShapeEnv_isSuccBody I []
      (updateEnv (updateEnv NumTerm.var uFresh uT) vFresh t) (updateEnv NumTerm.var vFresh t)
      uFresh vFresh wFresh uT vT uT (.var vFresh) huFresh_e huFresh_m (by omega) (by omega)
      (fun y hy ρ L _ => by
        have hy_e : y < uFresh := Nat.lt_of_lt_of_le hy huFresh_e
        simp [updateEnv, show y ≠ uFresh by omega, show y ≠ vFresh by omega])
      (fun y hy ρ L _ => by
        simp [updateEnv, show y ≠ uFresh by omega, show y ≠ vFresh by omega])
      (fun ρ L _ => by
        simp only [updateEnv, show uFresh ≠ vFresh by omega, ite_false, ite_true]
        exact (evalLen_congr_upto _ _ L uT fun y hy => by
          simp [updateEnv, show y ≠ vFresh by omega]).symm)
      (fun ρ L _ => by simp [updateEnv])
      (fun ρ L _ => by
        dsimp only [evalSub]
        exact evalLen_congr_upto _ _ L uT fun y hy => by
          simp [updateEnv, show y ≠ uFresh by omega, show y ≠ vFresh by omega])
      (fun ρ L _ => by
        dsimp only [evalSub]
        exact evalLen_congr_upto _ _ L vT fun y hy => by
          simp [updateEnv, show y ≠ uFresh by omega, show y ≠ vFresh by omega])
  have h2 : SameArithShapeEnv [] (updateEnv NumTerm.var vFresh vT) NumTerm.var midBody leaf := by
    refine ⟨⟨evalSub_eq_iff uT uT uT uT (updateEnv NumTerm.var vFresh vT) NumTerm.var
          (fun ρ L _ => evalLen_congr_upto _ _ L uT fun y hy => by simp [updateEnv, show y ≠ vFresh by omega])
          (fun ρ L _ => evalLen_congr_upto _ _ L uT fun y hy => by simp [updateEnv, show y ≠ vFresh by omega]),
        evalSub_eq_iff (.var vFresh) vT vT vT (updateEnv NumTerm.var vFresh vT) NumTerm.var
          (fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
          (fun ρ L _ => evalLen_congr_upto _ _ L vT fun y hy => by simp [updateEnv, show y ≠ vFresh by omega])⟩,
      sameArithShapeEnv_fixedSuccForm_split I [] (updateEnv NumTerm.var vFresh vT) NumTerm.var
        uT (.var vFresh) uT vT
        (fun y hy ρ L _ => by simp [updateEnv, show y ≠ vFresh by omega])
        (fun y hy ρ L _ => by
          have hy_e : y < I.edgeBaseVar := hy
          have hy_vF : y ≠ vFresh := by
            have := huFresh_e; omega
          simp [updateEnv, hy_vF])
        (fun ρ L _ => by
          dsimp only [evalSub]
          exact evalLen_congr_upto _ _ L uT fun y hy => by simp [updateEnv, show y ≠ vFresh by omega])
        (fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩
  have hleaf : V0ExtProof [.le uT I.mTerm, .le vT I.mTerm, I.fixedSuccForm uT vT] [leaf] :=
    .andR _ _ (.andR _ _ (v0wL_ (v0ArithTrue (.eq uT uT) rfl (fun _ _ => by simp [satArithAtom])))
        (v0wL_ (v0ArithTrue (.eq vT vT) rfl (fun _ _ => by simp [satArithAtom]))))
      (v0wL_ (.ax (I.fixedSuccForm uT vT)))
  have mkLt (t : NumTerm) : V0ExtProof [.le t I.mTerm] [.lt t (.add I.mTerm .one)] :=
    v0ArithImp' (.le t I.mTerm) (.lt t (.add I.mTerm .one)) rfl rfl fun ρ L h => by
      dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢; exact decide_eq_true (Nat.lt_succ_of_le (of_decide_eq_true h))
  exact v0BExWit uFresh (.add I.mTerm .one) uT (.bEx vFresh (.add I.mTerm .one) inner) mid h1
    (v0wL_ (mkLt uT)) (v0BExWit vFresh (.add I.mTerm .one) vT midBody leaf h2 (v0wL_ (mkLt vT)) hleaf)

/-- Syntactic conversion `[I.isSuccForm uT vT] ⇒ [I.fixedSuccForm uT vT]`. -/
def v0_isSucc_to_fixedSucc (I : BoundedIterInstance) (uT vT : NumTerm) :
    V0ExtProof [I.isSuccForm uT vT] [I.fixedSuccForm uT vT] := by
  let uFresh := max I.mTerm.maxVar (max I.edgeForm.maxVar (max (max I.uVar I.vVar) (max uT.maxVar vT.maxVar))) + 1
  let vFresh := uFresh + 1; let wFresh := vFresh + 1
  let e_uv := (I.edgeForm.substNum I.uVar (.var uFresh)).substNum I.vVar (.var vFresh)
  let e_uw := (I.edgeForm.substNum I.uVar (.var uFresh)).substNum I.vVar (.var wFresh)
  let inner : SigmaB0Form := SigmaB0Form.and (.and (.eq (.var uFresh) uT) (.eq (.var vFresh) vT))
    (.or (.and (.lt (.var vFresh) I.mTerm) (.and e_uv (.bAll wFresh (.var vFresh) (.neg e_uw))))
      (.and (.eq (.var vFresh) I.mTerm) (.bAll wFresh I.mTerm (.neg e_uw))))
  have huFresh_e : I.edgeBaseVar ≤ uFresh := by
    dsimp [BoundedIterInstance.edgeBaseVar, uFresh]; omega
  have huFresh_m : I.mTerm.maxVar < uFresh := by dsimp [uFresh]; omega
  have huFresh_u : uT.maxVar < uFresh := by dsimp [uFresh]; omega
  have huFresh_v : vT.maxVar < uFresh := by dsimp [uFresh]; omega
  let mkMid : Nat → SigmaB0Form := fun u' =>
    .bEx vFresh (.add I.mTerm .one)
      (.and (.and (.eq (.var u') uT) (.eq (.var vFresh) vT)) (I.fixedSuccForm (.var u') (.var vFresh)))
  have h1 : ∀ u', max (NumTerm.add I.mTerm .one).maxVar
      (max (SigmaB0Form.bEx vFresh (.add I.mTerm .one) inner).maxVar
        (max (listMaxVar []) (listMaxVar [I.fixedSuccForm uT vT]))) < u' →
      SameArithShapeEnv [] (updateEnv NumTerm.var uFresh (.var u')) NumTerm.var
        (.bEx vFresh (.add I.mTerm .one) inner) (mkMid u') := by
    intro u' hu'
    refine ⟨fun ρ L _ => by
        dsimp only [evalSub]
        exact evalLen_congr_upto _ _ L (.add I.mTerm .one) fun y hy => by
          dsimp [NumTerm.maxVar] at hy; simp [updateEnv, show y ≠ uFresh by omega],
      fun t => ?_⟩
    have hv_lt_u' : vFresh < u' := by
      have : vFresh ≤ (SigmaB0Form.bEx vFresh (.add I.mTerm .one) inner).maxVar := by
        dsimp only [SigmaB0Form.maxVar]; omega
      omega
    refine sameArithShapeEnv_isSuccBody I []
      (updateEnv (updateEnv NumTerm.var uFresh (.var u')) vFresh t) (updateEnv NumTerm.var vFresh t)
      uFresh vFresh wFresh uT vT (.var u') (.var vFresh) huFresh_e huFresh_m (by omega) (by omega)
      (fun y hy ρ L _ => by
        have hy_uF : y < uFresh := Nat.lt_of_lt_of_le hy huFresh_e
        simp [updateEnv, show y ≠ uFresh by omega, show y ≠ vFresh by omega])
      (fun y hy ρ L _ => by
        simp [updateEnv, show y ≠ uFresh by omega, show y ≠ vFresh by omega])
      (fun ρ L _ => by
        have hne1 : uFresh ≠ vFresh := by omega
        have hne2 : u' ≠ vFresh := by omega
        simp [updateEnv, hne1, hne2])
      (fun ρ L _ => by simp [updateEnv])
      (fun ρ L _ => by
        dsimp only [evalSub]
        exact evalLen_congr_upto _ _ L uT fun y hy => by
          simp [updateEnv, show y ≠ uFresh by omega, show y ≠ vFresh by omega])
      (fun ρ L _ => by
        dsimp only [evalSub]
        exact evalLen_congr_upto _ _ L vT fun y hy => by
          simp [updateEnv, show y ≠ uFresh by omega, show y ≠ vFresh by omega])
  refine v0BExElim uFresh (.add I.mTerm .one) (.bEx vFresh (.add I.mTerm .one) inner) mkMid h1 fun u' hu' => ?_
  have hv_lt_u' : vFresh < u' := by
    have : vFresh ≤ (SigmaB0Form.bEx vFresh (.add I.mTerm .one) inner).maxVar := by
      dsimp only [SigmaB0Form.maxVar]; omega
    omega
  let body_u : SigmaB0Form :=
    SigmaB0Form.and (.and (.eq (.var u') uT) (.eq (.var vFresh) vT)) (I.fixedSuccForm (.var u') (.var vFresh))
  let mkLeaf : Nat → SigmaB0Form := fun v' =>
    SigmaB0Form.and (.and (.eq (.var u') uT) (.eq (.var v') vT)) (I.fixedSuccForm (.var u') (.var v'))
  have h2 : ∀ v', max (NumTerm.add I.mTerm .one).maxVar
      (max body_u.maxVar (max (listMaxVar [.lt (.var u') (.add I.mTerm .one)])
        (listMaxVar [I.fixedSuccForm uT vT]))) < v' →
      SameArithShapeEnv [] (updateEnv NumTerm.var vFresh (.var v')) NumTerm.var body_u (mkLeaf v') := by
    intro v' hv'
    dsimp only [body_u, mkLeaf, SameArithShapeEnv]
    have hvu : vFresh ≠ u' := by omega
    refine ⟨⟨evalSub_eq_iff (.var u') (.var u') uT uT (updateEnv NumTerm.var vFresh (.var v')) NumTerm.var
          (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hvu.symm]; rfl)
          (fun ρ L _ => evalLen_congr_upto _ _ L uT fun y hy => by simp [updateEnv, show y ≠ vFresh by omega]),
        evalSub_eq_iff (.var vFresh) (.var v') vT vT (updateEnv NumTerm.var vFresh (.var v')) NumTerm.var
          (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
          (fun ρ L _ => evalLen_congr_upto _ _ L vT fun y hy => by simp [updateEnv, show y ≠ vFresh by omega])⟩,
      ?_⟩
    refine sameArithShapeEnv_fixedSuccForm_split I [] (updateEnv NumTerm.var vFresh (.var v')) NumTerm.var
      (.var u') (.var vFresh) (.var u') (.var v')
      (fun y hy ρ L _ => by simp [updateEnv, show y ≠ vFresh by omega])
      (fun y hy ρ L _ => by
        have hy_vF : y ≠ vFresh := by have := huFresh_e; omega
        simp [updateEnv, hy_vF])
      (fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hvu.symm])
      (fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
  refine v0SwapL _ _ (v0BExElim vFresh (.add I.mTerm .one) body_u mkLeaf h2 fun v' _ => ?_)
  refine v0SwapL _ _ (v0AndL _ _ (v0AndL _ _ ?_))
  let eqU : SigmaB0Form := .eq (.var u') uT
  let eqV : SigmaB0Form := .eq (.var v') vT
  let F : SigmaB0Form := I.fixedSuccForm (.var u') (.var v')
  have hshape : SameArithShapeEnv [eqU, eqV] NumTerm.var NumTerm.var F (I.fixedSuccForm uT vT) :=
    sameArithShapeEnv_fixedSuccForm I [eqU, eqV] NumTerm.var NumTerm.var (.var u') (.var v') uT vT
      (fun _ _ _ _ _ => rfl)
      (fun ρ L hA => of_decide_eq_true (hA _ List.mem_cons_self))
      (fun ρ L hA => of_decide_eq_true (hA _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hconv : V0ExtProof [eqU, eqV, F] [I.fixedSuccForm uT vT] :=
    (v0ShapeEqCond [eqU, eqV]
      (fun _ h => by rcases List.mem_cons.mp h with rfl | h1; rfl; rcases List.mem_singleton.mp h1 with rfl; rfl)
      F (I.fixedSuccForm uT vT) hshape).1
  exact v0wL_ hconv

/-- General two-sided shape equivalence for `I.isSuccForm u₁ v₁` vs `I.isSuccForm u₂ v₂`. -/
theorem sameArithShapeEnv_isSuccForm (I : BoundedIterInstance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm) (u₁ v₁ u₂ v₂ : NumTerm)
    (hbase : ∀ y < I.baseVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hu : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv A s₁ s₂ (I.isSuccForm u₁ v₁) (I.isSuccForm u₂ v₂) := by
  dsimp only [BoundedIterInstance.isSuccForm]
  set uF₁ := max I.mTerm.maxVar (max I.edgeForm.maxVar (max (max I.uVar I.vVar) (max u₁.maxVar v₁.maxVar))) + 1
  set vF₁ := uF₁ + 1; set wF₁ := vF₁ + 1
  set uF₂ := max I.mTerm.maxVar (max I.edgeForm.maxVar (max (max I.uVar I.vVar) (max u₂.maxVar v₂.maxVar))) + 1
  set vF₂ := uF₂ + 1; set wF₂ := vF₂ + 1
  have hedge_ge : I.edgeBaseVar ≤ I.baseVar := by
    dsimp only [BoundedIterInstance.edgeBaseVar, BoundedIterInstance.baseVar]; omega
  have hm : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L (.add I.mTerm .one) =
      evalSub s₂ ρ L (.add I.mTerm .one) :=
    fun ρ L hA => congrArg (· + 1) (evalLen_congr_upto _ _ L I.mTerm fun y hy =>
      hbase y (Nat.lt_of_le_of_lt hy (by dsimp [BoundedIterInstance.baseVar]; omega)) ρ L hA)
  refine ⟨hm, fun tu => ⟨?_, fun tv => ?_⟩⟩
  · exact fun ρ L hA => congrArg (· + 1) (evalLen_congr_upto _ _ L I.mTerm fun y hy => by
      have hyb : y < I.baseVar := by dsimp [BoundedIterInstance.baseVar]; omega
      simp only [updateEnv, show y ≠ uF₁ by dsimp [uF₁]; omega, show y ≠ uF₂ by dsimp [uF₂]; omega, ite_false]
      exact hbase y hyb ρ L hA)
  · set s₁' := updateEnv (updateEnv s₁ uF₁ tu) vF₁ tv
    set s₂' := updateEnv (updateEnv s₂ uF₂ tu) vF₂ tv
    have hu₁_e : I.edgeBaseVar ≤ uF₁ := by dsimp [BoundedIterInstance.edgeBaseVar, uF₁]; omega
    have hu₂_e : I.edgeBaseVar ≤ uF₂ := by dsimp [BoundedIterInstance.edgeBaseVar, uF₂]; omega
    have hu₁_m : I.mTerm.maxVar < uF₁ := by dsimp [uF₁]; omega
    have hu₂_m : I.mTerm.maxVar < uF₂ := by dsimp [uF₂]; omega
    have hm_base' : ∀ y ≤ I.mTerm.maxVar, ∀ ρ L, satArithList A ρ L →
        (s₁' y).evalLen ρ L = (s₂' y).evalLen ρ L := fun y hy ρ L hA => by
      have hyb : y < I.baseVar := by dsimp [BoundedIterInstance.baseVar]; omega
      simp only [s₁', s₂', updateEnv, show y ≠ uF₁ by omega, show y ≠ vF₁ by omega,
        show y ≠ uF₂ by omega, show y ≠ vF₂ by omega, ite_false]
      exact hbase y hyb ρ L hA
    have hu' : ∀ ρ L, satArithList A ρ L → evalSub s₁' ρ L u₁ = evalSub s₂' ρ L u₂ := fun ρ L hA => by
      have h1 : evalSub s₁' ρ L u₁ = evalSub s₁ ρ L u₁ :=
        evalLen_congr_upto _ _ L u₁ fun y hy => by
          simp [s₁', updateEnv, show y ≠ uF₁ by dsimp [uF₁]; omega, show y ≠ vF₁ by dsimp [vF₁, uF₁]; omega]
      have h2 : evalSub s₂' ρ L u₂ = evalSub s₂ ρ L u₂ :=
        evalLen_congr_upto _ _ L u₂ fun y hy => by
          simp [s₂', updateEnv, show y ≠ uF₂ by dsimp [uF₂]; omega, show y ≠ vF₂ by dsimp [vF₂, uF₂]; omega]
      rw [h1, h2]; exact hu ρ L hA
    have hv' : ∀ ρ L, satArithList A ρ L → evalSub s₁' ρ L v₁ = evalSub s₂' ρ L v₂ := fun ρ L hA => by
      have h1 : evalSub s₁' ρ L v₁ = evalSub s₁ ρ L v₁ :=
        evalLen_congr_upto _ _ L v₁ fun y hy => by
          simp [s₁', updateEnv, show y ≠ uF₁ by dsimp [uF₁]; omega, show y ≠ vF₁ by dsimp [vF₁, uF₁]; omega]
      have h2 : evalSub s₂' ρ L v₂ = evalSub s₂ ρ L v₂ :=
        evalLen_congr_upto _ _ L v₂ fun y hy => by
          simp [s₂', updateEnv, show y ≠ uF₂ by dsimp [uF₂]; omega, show y ≠ vF₂ by dsimp [vF₂, uF₂]; omega]
      rw [h1, h2]; exact hv ρ L hA
    have huf_eq : ∀ ρ L, (s₁' uF₁).evalLen ρ L = (s₂' uF₂).evalLen ρ L := fun _ _ => by
      simp [s₁', s₂', updateEnv, show uF₁ ≠ vF₁ by omega, show uF₂ ≠ vF₂ by omega]
    have hvf_eq : ∀ ρ L, (s₁' vF₁).evalLen ρ L = (s₂' vF₂).evalLen ρ L := fun _ _ => by
      simp [s₁', s₂']
    have hm' : ∀ ρ L, satArithList A ρ L → evalSub s₁' ρ L I.mTerm = evalSub s₂' ρ L I.mTerm :=
      fun ρ L hA => evalLen_congr_upto _ _ L I.mTerm fun y hy => hm_base' y hy ρ L hA
    have hedge' : ∀ y < I.edgeBaseVar, ∀ ρ L, satArithList A ρ L →
        (s₁' y).evalLen ρ L = (s₂' y).evalLen ρ L := fun y hy ρ L hA => by
      have hyb : y < I.baseVar := Nat.lt_of_lt_of_le hy hedge_ge
      simp only [s₁', s₂', updateEnv, show y ≠ uF₁ by omega, show y ≠ vF₁ by omega,
        show y ≠ uF₂ by omega, show y ≠ vF₂ by omega, ite_false]
      exact hbase y hyb ρ L hA
    have hEdge : ∀ s₁'' s₂'' b₁ b₂ (_hb₁ : I.edgeBaseVar ≤ b₁) (_hb₂ : I.edgeBaseVar ≤ b₂) (_hne₁ : uF₁ ≠ b₁)
        (_hne₂ : uF₂ ≠ b₂) (hbase'' : ∀ y < I.edgeBaseVar, ∀ ρ L, satArithList A ρ L →
          (s₁'' y).evalLen ρ L = (s₂'' y).evalLen ρ L)
        (hu'' : ∀ ρ L, satArithList A ρ L → (s₁'' uF₁).evalLen ρ L = (s₂'' uF₂).evalLen ρ L)
        (hb'' : ∀ ρ L, satArithList A ρ L → (s₁'' b₁).evalLen ρ L = (s₂'' b₂).evalLen ρ L),
        SameArithShapeEnv A s₁'' s₂''
          ((I.edgeForm.substNum I.uVar (.var uF₁)).substNum I.vVar (.var b₁))
          ((I.edgeForm.substNum I.uVar (.var uF₂)).substNum I.vVar (.var b₂)) := by
      intro s₁'' s₂'' b₁ b₂ hb₁ hb₂ hne₁ hne₂ hbase'' hu'' hb''
      let sM := updateEnv (updateEnv s₁'' I.uVar (s₁'' uF₁)) I.vVar (s₁'' b₁)
      have hL := sameArithShapeEnv_seqEdge_to_orig I A s₁'' sM uF₁ b₁ hu₁_e hb₁ hne₁
        (fun y _ hyu hyv ρ L _ => by simp [sM, updateEnv, hyu, hyv])
        (fun ρ L _ => by dsimp only [sM]; rw [updateEnv_ne _ _ I.uv_ne, updateEnv_same])
        (fun ρ L _ => by dsimp only [sM]; rw [updateEnv_same])
      have hR := sameArithShapeEnv_seqEdge_to_orig I A s₂'' sM uF₂ b₂ hu₂_e hb₂ hne₂
        (fun y hy hyu hyv ρ L hA => by simp [sM, updateEnv, hyu, hyv]; exact (hbase'' y hy ρ L hA).symm)
        (fun ρ L hA => by
          dsimp only [sM]; rw [updateEnv_ne _ _ I.uv_ne, updateEnv_same]; exact (hu'' ρ L hA).symm)
        (fun ρ L hA => by dsimp only [sM]; rw [updateEnv_same]; exact (hb'' ρ L hA).symm)
      exact sameArithShapeEnv_trans hL (sameArithShapeEnv_symm_pub hR)
    have huf_sub : ∀ ρ L, satArithList A ρ L → evalSub s₁' ρ L (.var uF₁) = evalSub s₂' ρ L (.var uF₂) :=
      fun ρ L _ => huf_eq ρ L
    have hvf_sub : ∀ ρ L, satArithList A ρ L → evalSub s₁' ρ L (.var vF₁) = evalSub s₂' ρ L (.var vF₂) :=
      fun ρ L _ => hvf_eq ρ L
    refine ⟨⟨evalSub_eq_iff (.var uF₁) (.var uF₂) u₁ u₂ s₁' s₂' huf_sub hu',
        evalSub_eq_iff (.var vF₁) (.var vF₂) v₁ v₂ s₁' s₂' hvf_sub hv'⟩,
      ⟨⟨evalSub_lt_iff (.var vF₁) (.var vF₂) I.mTerm I.mTerm s₁' s₂' hvf_sub hm',
        ⟨hEdge s₁' s₂' vF₁ vF₂ (by omega) (by omega) (by omega) (by omega) hedge' (fun ρ L _ => huf_eq ρ L)
            (fun ρ L _ => hvf_eq ρ L),
         hvf_sub, fun tw =>
           hEdge (updateEnv s₁' wF₁ tw) (updateEnv s₂' wF₂ tw) wF₁ wF₂
             (by omega) (by omega) (by omega) (by omega)
             (fun y hy ρ L hA => by
               have hy_w1 : y ≠ wF₁ := by omega
               have hy_w2 : y ≠ wF₂ := by omega
               simp only [updateEnv, hy_w1, hy_w2, ite_false]
               exact hedge' y hy ρ L hA)
             (fun ρ L _ => by
               simp only [updateEnv, show uF₁ ≠ wF₁ by omega, show uF₂ ≠ wF₂ by omega, ite_false]
               exact huf_eq ρ L)
             (fun ρ L _ => by simp [updateEnv])⟩⟩,
       ⟨evalSub_eq_iff (.var vF₁) (.var vF₂) I.mTerm I.mTerm s₁' s₂' hvf_sub hm',
        hm', fun tw =>
          hEdge (updateEnv s₁' wF₁ tw) (updateEnv s₂' wF₂ tw) wF₁ wF₂
            (by omega) (by omega) (by omega) (by omega)
            (fun y hy ρ L hA => by
              have hy_w1 : y ≠ wF₁ := by omega
              have hy_w2 : y ≠ wF₂ := by omega
              simp only [updateEnv, hy_w1, hy_w2, ite_false]
              exact hedge' y hy ρ L hA)
            (fun ρ L _ => by
              simp only [updateEnv, show uF₁ ≠ wF₁ by omega, show uF₂ ≠ wF₂ by omega, ite_false]
              exact huf_eq ρ L)
            (fun ρ L _ => by simp [updateEnv])⟩⟩⟩

/-- Numeric `ITER` condition at `uT`: `(uT = 0 ∧ succ(0) = 0) ∨ (uT < succ(uT) ∧ succ(succ(uT)) ≤ succ(uT))`. -/
def BoundedIterInstance.iterNumForm (I : BoundedIterInstance) (uT : NumTerm) : SigmaB0Form :=
  let vVar := max I.baseVar uT.maxVar + 1
  let wVar := vVar + 1
  .or
    (.and (.eq uT .zero) (I.isSuccForm .zero .zero))
    (.bEx vVar (.add I.mTerm .one)
      (.bEx wVar (.add I.mTerm .one)
        (.and (.lt uT (.var vVar))
          (.and (.le (.var wVar) (.var vVar))
            (.and (I.isSuccForm uT (.var vVar))
              (I.isSuccForm (.var vVar) (.var wVar)))))))

/-- String variable bound on `I.iterNumForm uT`. -/
theorem BoundedIterInstance.iterNumForm_str0 (I : BoundedIterInstance) (uT : NumTerm) :
    sigmaB0MaxStrVar (I.iterNumForm uT) ≤ numTermMaxStrVar uT := by
  dsimp only [BoundedIterInstance.iterNumForm]
  set vVar := max I.baseVar uT.maxVar + 1
  have h00 := I.isSuccForm_str0 .zero .zero
  have huv := I.isSuccForm_str0 uT (.var vVar)
  have hvw := I.isSuccForm_str0 (.var vVar) (.var (vVar + 1))
  simp only [numTermMaxStrVar] at h00 huv hvw
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar, I.mTerm_str0]
  omega

/-- Variable avoidance predicate for `NumTerm` (`t` does not mention numeric variable `x`). -/
def numTermAvoidsVar (x : Nat) : NumTerm → Prop
  | .var y => y ≠ x
  | .zero | .one | .len _ => True
  | .add a b | .mul a b => numTermAvoidsVar x a ∧ numTermAvoidsVar x b

/-- Updating `s` at an unused numeric variable preserves `evalSub`. -/
theorem evalSub_update_avoids (s : Nat → NumTerm) (x : Nat) (r : NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, numTermAvoidsVar x t → evalSub (updateEnv s x r) ρ L t = evalSub s ρ L t
  | .var y, hy => by
      dsimp only [numTermAvoidsVar] at hy
      rw [evalSub_var', evalSub_var', updateEnv_ne _ _ hy]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h => by
      rw [evalSub_add', evalSub_add', evalSub_update_avoids s x r ρ L a h.1, evalSub_update_avoids s x r ρ L b h.2]
  | .mul a b, h => by
      rw [evalSub_mul', evalSub_mul', evalSub_update_avoids s x r ρ L a h.1, evalSub_update_avoids s x r ρ L b h.2]

/-- Every numeric term avoids variables strictly above `t.maxVar`. -/
theorem numTermAvoidsVar_of_maxVar_lt {x : Nat} :
    ∀ t : NumTerm, t.maxVar < x → numTermAvoidsVar x t
  | .var y, h => by simp only [NumTerm.maxVar] at h; exact h.ne
  | .zero, _ | .one, _ | .len _, _ => trivial
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.maxVar] at h
      exact ⟨numTermAvoidsVar_of_maxVar_lt a (by omega), numTermAvoidsVar_of_maxVar_lt b (by omega)⟩

/-- General two-sided shape equivalence for `I.iterNumForm u₁` vs `I.iterNumForm u₂`. -/
theorem sameArithShapeEnv_iterNumForm (I : BoundedIterInstance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm) (u₁ u₂ : NumTerm)
    (hbase : ∀ y < I.baseVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hu : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂) :
    SameArithShapeEnv A s₁ s₂ (I.iterNumForm u₁) (I.iterNumForm u₂) := by
  dsimp only [BoundedIterInstance.iterNumForm]
  set vV₁ := max I.baseVar u₁.maxVar + 1; set wV₁ := vV₁ + 1
  set vV₂ := max I.baseVar u₂.maxVar + 1; set wV₂ := vV₂ + 1
  have hm_lt : I.mTerm.maxVar < I.baseVar := by dsimp [BoundedIterInstance.baseVar]; omega
  have hm : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L (.add I.mTerm .one) =
      evalSub s₂ ρ L (.add I.mTerm .one) := fun ρ L hA => congrArg (· + 1)
    (evalLen_congr_upto _ _ L I.mTerm fun y hy => hbase y (Nat.lt_of_le_of_lt hy hm_lt) ρ L hA)
  refine ⟨⟨evalSub_eq_iff u₁ u₂ .zero .zero s₁ s₂ hu (fun _ _ _ => rfl),
      sameArithShapeEnv_isSuccForm I A s₁ s₂ .zero .zero .zero .zero hbase
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)⟩,
    ⟨hm, fun tv => ⟨fun ρ L hA => congrArg (· + 1) (evalLen_congr_upto _ _ L I.mTerm fun y hy => by
        have hy_lt : y < I.baseVar := Nat.lt_of_le_of_lt hy hm_lt
        rw [updateEnv_ne _ _ (by omega : y ≠ vV₁), updateEnv_ne _ _ (by omega : y ≠ vV₂)]
        exact hbase y hy_lt ρ L hA), fun tw => ?_⟩⟩⟩
  set s₁' := updateEnv (updateEnv s₁ vV₁ tv) wV₁ tw
  set s₂' := updateEnv (updateEnv s₂ vV₂ tv) wV₂ tw
  have hbase' : ∀ y < I.baseVar, ∀ ρ L, satArithList A ρ L →
      (s₁' y).evalLen ρ L = (s₂' y).evalLen ρ L := fun y hy ρ L hA => by
    simp only [s₁', s₂', updateEnv, show y ≠ wV₁ by omega, show y ≠ vV₁ by omega,
      show y ≠ wV₂ by omega, show y ≠ vV₂ by omega, ite_false]
    exact hbase y hy ρ L hA
  have hu' : ∀ ρ L, satArithList A ρ L → evalSub s₁' ρ L u₁ = evalSub s₂' ρ L u₂ := fun ρ L hA => by
    have h1 : evalSub s₁' ρ L u₁ = evalSub s₁ ρ L u₁ := evalLen_congr_upto _ _ L u₁ fun y hy => by
      simp [s₁', updateEnv, show y ≠ vV₁ by omega, show y ≠ wV₁ by omega]
    have h2 : evalSub s₂' ρ L u₂ = evalSub s₂ ρ L u₂ := evalLen_congr_upto _ _ L u₂ fun y hy => by
      simp [s₂', updateEnv, show y ≠ vV₂ by omega, show y ≠ wV₂ by omega]
    rw [h1, h2]; exact hu ρ L hA
  have hvw₁ : vV₁ ≠ wV₁ := by omega
  have hvw₂ : vV₂ ≠ wV₂ := by omega
  have hv_eq : ∀ ρ L, (s₁' vV₁).evalLen ρ L = (s₂' vV₂).evalLen ρ L := fun _ _ => by
    simp [s₁', s₂', hvw₁, hvw₂]
  have hw_eq : ∀ ρ L, (s₁' wV₁).evalLen ρ L = (s₂' wV₂).evalLen ρ L := fun _ _ => by
    simp [s₁', s₂']
  have hv_sub : ∀ ρ L, satArithList A ρ L → evalSub s₁' ρ L (.var vV₁) = evalSub s₂' ρ L (.var vV₂) :=
    fun ρ L _ => hv_eq ρ L
  have hw_sub : ∀ ρ L, satArithList A ρ L → evalSub s₁' ρ L (.var wV₁) = evalSub s₂' ρ L (.var wV₂) :=
    fun ρ L _ => hw_eq ρ L
  refine ⟨evalSub_lt_iff u₁ u₂ (.var vV₁) (.var vV₂) s₁' s₂' hu' hv_sub,
    ⟨evalSub_le_iff (.var wV₁) (.var wV₂) (.var vV₁) (.var vV₂) s₁' s₂' hw_sub hv_sub,
     ⟨sameArithShapeEnv_isSuccForm I A s₁' s₂' u₁ (.var vV₁) u₂ (.var vV₂) hbase' hu'
        (fun ρ L _ => hv_eq ρ L),
      sameArithShapeEnv_isSuccForm I A s₁' s₂' (.var vV₁) (.var wV₁) (.var vV₂) (.var wV₂) hbase'
        (fun ρ L _ => hv_eq ρ L) (fun ρ L _ => hw_eq ρ L)⟩⟩⟩

private def v0LeftPred (I : BoundedIterInstance) (uT : NumTerm) (wV : Nat) (vT : NumTerm) : SigmaB0Form :=
  .and (.lt vT I.mTerm) (.and (I.edgeAt uT vT) (.bAll wV vT (.neg (I.edgeAt uT (.var wV)))))

private def v0RightAll (I : BoundedIterInstance) (uT : NumTerm) (wV : Nat) (rT : NumTerm) : SigmaB0Form :=
  .bAll wV rT (.neg (I.edgeAt uT (.var wV)))

private theorem v0LeftPred_maxVar_ge (I : BoundedIterInstance) (uT : NumTerm) (wV v : Nat) :
    max I.mTerm.maxVar (max v wV) ≤ (v0LeftPred I uT wV (.var v)).maxVar := by
  dsimp only [v0LeftPred, SigmaB0Form.maxVar, NumTerm.maxVar]; omega

private theorem sameArithShapeEnv_v0LeftPred (I : BoundedIterInstance) (uT : NumTerm) (wV v₁ v₂ : Nat)
    (hv₁ : max I.baseVar uT.maxVar < v₁) (_hv₂ : max I.baseVar uT.maxVar < v₂)
    (hw : max I.baseVar uT.maxVar < wV) :
    SameArithShapeEnv [] (updateEnv NumTerm.var v₁ (.var v₂)) NumTerm.var
      (v0LeftPred I uT wV (.var v₁)) (v0LeftPred I uT wV (.var v₂)) := by
  dsimp only [v0LeftPred, SameArithShapeEnv]
  have hedge_ge : I.edgeBaseVar ≤ I.baseVar := by
    dsimp only [BoundedIterInstance.edgeBaseVar, BoundedIterInstance.baseVar]; omega
  have hm : ∀ ρ L, satArithList [] ρ L →
      evalSub (updateEnv NumTerm.var v₁ (.var v₂)) ρ L I.mTerm = evalSub NumTerm.var ρ L I.mTerm :=
    fun ρ L _ => evalLen_congr_upto _ _ L I.mTerm fun y hy => by
      have : I.mTerm.maxVar < I.baseVar := by dsimp [BoundedIterInstance.baseVar]; omega
      simp [updateEnv, show y ≠ v₁ by omega]
  have hv_eq : ∀ ρ L, satArithList [] ρ L →
      evalSub (updateEnv NumTerm.var v₁ (.var v₂)) ρ L (.var v₁) = evalSub NumTerm.var ρ L (.var v₂) :=
    fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
  refine ⟨evalSub_lt_iff (.var v₁) (.var v₂) I.mTerm I.mTerm _ _ hv_eq hm,
    ⟨sameArithShapeEnv_edgeAt I [] (updateEnv NumTerm.var v₁ (.var v₂)) NumTerm.var
        uT (.var v₁) uT (.var v₂)
        (fun y hy ρ L _ => by
          have hyb : y < I.baseVar := Nat.lt_of_lt_of_le hy hedge_ge
          simp [updateEnv, show y ≠ v₁ by omega])
        (fun ρ L _ => by
          dsimp only [evalSub]
          exact evalLen_congr_upto _ _ L uT fun y hy => by simp [updateEnv, show y ≠ v₁ by omega])
        (fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv]),
     hv_eq,
     fun tw => sameArithShapeEnv_edgeAt I []
        (updateEnv (updateEnv NumTerm.var v₁ (.var v₂)) wV tw) (updateEnv NumTerm.var wV tw)
        uT (.var wV) uT (.var wV)
        (fun y hy ρ L _ => by
          have hyb : y < I.baseVar := Nat.lt_of_lt_of_le hy hedge_ge
          simp [updateEnv, show y ≠ v₁ by omega, show y ≠ wV by omega])
        (fun ρ L _ => by
          dsimp only [evalSub]
          exact evalLen_congr_upto _ _ L uT fun y hy => by
            simp [updateEnv, show y ≠ v₁ by omega, show y ≠ wV by omega])
        (fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩⟩

private theorem v0_fixedSucc_invBody_maxVar_ge (I : BoundedIterInstance) (uT : NumTerm) (v wV rVar : Nat) :
    rVar ≤ (SigmaB0Form.or (.bEx v (.var rVar) (v0LeftPred I uT wV (.var v)))
      (v0RightAll I uT wV (.var rVar))).maxVar := by
  dsimp only [v0RightAll, SigmaB0Form.maxVar, NumTerm.maxVar]; omega

/-- **Totality of `fixedSuccForm` in `V0ExtProof`:** for any numeric term `uT` and fresh
variable `v > max I.baseVar uT.maxVar`, `V⁰` proves `∃ v ≤ I.mTerm, I.fixedSuccForm uT (.var v)`. -/
def v0_fixedSucc_total (I : BoundedIterInstance) (uT : NumTerm) (v : Nat)
    (hv : max I.baseVar uT.maxVar < v) :
    V0ExtProof [] [.bEx v (.add I.mTerm .one) (I.fixedSuccForm uT (.var v))] := by
  let wV := max I.baseVar (max uT.maxVar v) + 1
  let leftEx (rT : NumTerm) : SigmaB0Form := .bEx v rT (v0LeftPred I uT wV (.var v))
  let invBody (rT : NumTerm) : SigmaB0Form := .or (leftEx rT) (v0RightAll I uT wV rT)
  let rVar := wV + 1; let inv := invBody (.var rVar); let z := inv.maxVar + 1
  have hw_gt : max I.baseVar uT.maxVar < wV := by dsimp [wV]; omega
  have hr_gt_m : I.mTerm.maxVar < rVar := by
    have : I.mTerm.maxVar < I.baseVar := by dsimp [BoundedIterInstance.baseVar]; omega
    dsimp [rVar, wV]; omega
  have hr_gt_b : I.baseVar < rVar := by dsimp [rVar, wV]; omega
  have hr_gt_uT : uT.maxVar < rVar := by dsimp [rVar, wV]; omega
  have hr_gt_v : v < rVar := by dsimp [rVar, wV]; omega
  have hr_gt_w : wV < rVar := by dsimp [rVar]; omega
  have hz_gt_r : rVar < z := by
    have h1 : rVar ≤ inv.maxVar := v0_fixedSucc_invBody_maxVar_ge I uT v wV rVar
    omega
  have hedge_ge : I.edgeBaseVar ≤ I.baseVar := by
    dsimp [BoundedIterInstance.edgeBaseVar, BoundedIterInstance.baseVar]; omega
  have hedge_w_sub : ∀ (A : List SigmaB0Form) (tT : NumTerm) (ht : ∀ ρ L, satArithList A ρ L →
      evalSub (updateEnv NumTerm.var wV tT) ρ L (.var wV) = evalSub NumTerm.var ρ L tT),
      SameArithShapeEnv A (updateEnv NumTerm.var wV tT) NumTerm.var
        (I.edgeAt uT (.var wV)) (I.edgeAt uT tT) := fun A tT ht =>
    sameArithShapeEnv_edgeAt I A (updateEnv NumTerm.var wV tT) NumTerm.var uT (.var wV) uT tT
      (fun y hy ρ L _ => by
        have hyb : y < I.baseVar := Nat.lt_of_lt_of_le hy hedge_ge
        simp [updateEnv, show y ≠ wV by omega])
      (fun ρ L _ => evalLen_congr_upto _ _ L uT fun y hy => by simp [updateEnv, show y ≠ wV by omega]) ht
  have hwB_shape : ∀ (wB : Nat) (_hwb : max I.baseVar uT.maxVar < wB) (bT : NumTerm),
      SameArithShapeEnv [] NumTerm.var NumTerm.var
        (.bAll wV bT (.neg (I.edgeAt uT (.var wV)))) (.bAll wB bT (.neg (I.edgeAt uT (.var wB)))) :=
    fun wB hwb bT => ⟨fun _ _ _ => rfl, fun tw => sameArithShapeEnv_edgeAt I [] (updateEnv NumTerm.var wV tw)
      (updateEnv NumTerm.var wB tw) uT (.var wV) uT (.var wB)
      (fun y hy ρ L _ => by
        have hyb : y < I.baseVar := Nat.lt_of_lt_of_le hy hedge_ge
        simp [updateEnv, show y ≠ wV by omega, show y ≠ wB by omega])
      (fun ρ L _ => by
        dsimp only [evalSub]
        exact (evalLen_congr_upto _ ρ L uT fun y hy => by simp [updateEnv, show y ≠ wV by omega]).trans
          (evalLen_congr_upto _ ρ L uT fun y hy => by simp [updateEnv, show y ≠ wB by omega]).symm)
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩
  have hinv_shape : ∀ s : NumTerm,
      SameArithShapeEnv [] (updateEnv NumTerm.var rVar s) NumTerm.var inv (invBody s) := fun s =>
    let hcongr_uT : ∀ (sA sB : Nat → NumTerm), (∀ y ≤ uT.maxVar, sA y = sB y) →
        ∀ ρ L, evalSub sA ρ L uT = evalSub sB ρ L uT := fun sA sB h ρ L =>
      evalLen_congr_upto _ _ L uT fun y hy => congrArg (fun t => t.evalLen ρ L) (h y hy)
    ⟨⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
      fun t₁ => ⟨evalSub_lt_iff (.var v) (.var v) I.mTerm I.mTerm _ _
          (fun _ _ _ => by dsimp [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
          (fun ρ L _ => evalLen_congr_upto _ _ L I.mTerm fun y hy => by
            have : I.mTerm.maxVar < I.baseVar := by dsimp [BoundedIterInstance.baseVar]; omega
            by_cases hyv : y = v <;> simp [updateEnv, hyv, show y ≠ rVar by omega]),
        ⟨sameArithShapeEnv_edgeAt I [] _ _ uT (.var v) uT (.var v)
           (fun y hy ρ L _ => by
             have hyb : y < I.baseVar := Nat.lt_of_lt_of_le hy hedge_ge
             simp [updateEnv, show y ≠ rVar by omega, show y ≠ v by omega])
           (fun ρ L _ => hcongr_uT _ _
             (fun y _ => by simp [updateEnv, show y ≠ rVar by omega, show y ≠ v by omega]) ρ L)
           (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]),
         fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
         fun t₂ => sameArithShapeEnv_edgeAt I [] _ _ uT (.var wV) uT (.var wV)
           (fun y hy ρ L _ => by
             have hyb : y < I.baseVar := Nat.lt_of_lt_of_le hy hedge_ge
             simp [updateEnv, show y ≠ rVar by omega, show y ≠ v by omega, show y ≠ wV by omega])
           (fun ρ L _ => hcongr_uT _ _ (fun y hy => by
             simp [updateEnv, show y ≠ rVar by omega, show y ≠ v by omega, show y ≠ wV by omega]) ρ L)
           (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩⟩⟩,
     ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
      fun t => sameArithShapeEnv_edgeAt I [] _ _ uT (.var wV) uT (.var wV)
        (fun y hy ρ L _ => by
          have hyb : y < I.baseVar := Nat.lt_of_lt_of_le hy hedge_ge
          simp [updateEnv, show y ≠ rVar by omega, show y ≠ wV by omega])
        (fun ρ L _ => hcongr_uT _ _ (fun y hy => by simp [updateEnv, show y ≠ rVar by omega, show y ≠ wV by omega]) ρ L)
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩⟩
  have hbase_pf : V0ExtProof [] [inv.substNum rVar .zero] :=
    have hvac : V0ExtProof [] [v0RightAll I uT wV .zero] :=
      v0BAllIntro wV .zero (.neg (I.edgeAt uT (.var wV))) (fun k => .neg (I.edgeAt uT (.var k)))
        (fun k _ => hedge_w_sub [] (.var k) fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
        fun k _ => v0w_ (v0ArithFalse (.lt (.var k) .zero) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
    v0Cut1 (invBody .zero) (.orR₂ _ _ hvac) (v0SubstShape rVar .zero inv (invBody .zero) (hinv_shape .zero)).2
  have hstep_pf : V0ExtProof [.lt (.var z) I.mTerm, inv.substNum rVar (.var z)]
      [inv.substNum rVar (.add (.var z) .one)] := by
    refine v0Cut1 (invBody (.var z))
      (v0wL_ (v0SubstShape rVar (.var z) inv (invBody (.var z)) (hinv_shape (.var z))).1) ?_
    refine v0Cut1 (invBody (.add (.var z) .one)) ?_
      (v0wL_ (v0SubstShape rVar (.add (.var z) .one) inv (invBody (.add (.var z) .one))
        (hinv_shape (.add (.var z) .one))).2)
    refine .orL (leftEx (.var z)) (v0RightAll I uT wV (.var z)) ?_ ?_
    · refine .orR₁ _ _ (v0BExElim v (.var z) (v0LeftPred I uT wV (.var v)) (fun v' => v0LeftPred I uT wV (.var v'))
        (fun v' hv' => by
          have hzv' : z < v' := (Nat.max_lt.mp hv').1
          exact sameArithShapeEnv_v0LeftPred I uT wV v v' hv (by omega) hw_gt)
        fun v' hv' => by
          have hzv' : z < v' := (Nat.max_lt.mp hv').1
          exact v0BExWit v (.add (.var z) .one) (.var v') _ _
            (sameArithShapeEnv_v0LeftPred I uT wV v v' hv (by omega) hw_gt)
            (v0wL_ (v0ArithImp' (.lt (.var v') (.var z)) (.lt (.var v') (.add (.var z) .one)) rfl rfl fun ρ L h => by
              dsimp [satArithAtom, NumTerm.evalLen] at h ⊢
              exact decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true h))))
            (v0wL_ (.ax (v0LeftPred I uT wV (.var v')))))
    · refine v0CaseSplit (I.edgeAt uT (.var z)) ?_ ?_
      · refine .orR₁ _ _ (v0BExWit v (.add (.var z) .one) (.var z) _ _
          (sameArithShapeEnv_v0LeftPred I uT wV v z hv (by omega) hw_gt)
          (v0w_ (v0ArithTrue (.lt (.var z) (.add (.var z) .one)) rfl fun _ _ => by
            dsimp [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (Nat.lt_succ_self _)))
          (.andR _ _ (v0wL_ (.ax (.lt (.var z) I.mTerm)))
            (.andR _ _ (v0wL_ (.ax (I.edgeAt uT (.var z)))) (v0wL_ (.ax (v0RightAll I uT wV (.var z)))))))
      · refine .orR₂ _ _ (v0BAllIntro wV (.add (.var z) .one) (.neg (I.edgeAt uT (.var wV)))
          (fun k => .neg (I.edgeAt uT (.var k)))
          (fun k _ => hedge_w_sub [] (.var k) fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
          fun k _ => ?_)
        have hsplit : V0ExtProof [.lt (.var k) (.add (.var z) .one)] [.lt (.var k) (.var z), .eq (.var k) (.var z)] :=
          .basicArith (fun ψ h => by simp at h; rcases h with rfl | rfl | rfl <;> rfl) fun ρ L ha => by
            have hlt := of_decide_eq_true (ha _ List.mem_cons_self)
            dsimp [satArithAtom, NumTerm.evalLen] at hlt
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
            · exact ⟨_, List.mem_cons_self, decide_eq_true h1⟩
            · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true h2⟩
        have hcase_lt : V0ExtProof [v0RightAll I uT wV (.var z), .lt (.var k) (.var z)] [.neg (I.edgeAt uT (.var k))] :=
          v0BAllUse wV (.var z) (.var k) (.neg (I.edgeAt uT (.var wV))) (.neg (I.edgeAt uT (.var k)))
            (hedge_w_sub [] (.var k) fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
            (v0w_ (.ax (.lt (.var k) (.var z)))) (v0wL_ (.ax (.neg (I.edgeAt uT (.var k)))))
        have hcase_eq : V0ExtProof [.eq (.var k) (.var z), .neg (I.edgeAt uT (.var z))] [.neg (I.edgeAt uT (.var k))] :=
          (v0ShapeEqCond [.eq (.var k) (.var z)] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
            (.neg (I.edgeAt uT (.var z))) (.neg (I.edgeAt uT (.var k)))
            (sameArithShapeEnv_edgeAt I [.eq (.var k) (.var z)] NumTerm.var NumTerm.var
              uT (.var z) uT (.var k) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
              fun ρ L hA => (of_decide_eq_true (hA _ List.mem_cons_self)).symm)).1
        exact .cut (.lt (.var k) (.var z))
          (.cut (.eq (.var k) (.var z)) (v0w_ hsplit) (v0w_ hcase_eq)) (v0wL_ hcase_lt)
  have hind : V0ExtProof [] [inv.substNum rVar I.mTerm] :=
    v0Cut1 (.le I.mTerm I.mTerm) (v0ArithTrue (.le I.mTerm I.mTerm) rfl fun _ _ => decide_eq_true (Nat.le_refl _))
      (v0IndBounded rVar z I.mTerm I.mTerm inv
        (fun ρ L _ => evalLen_update_above I.mTerm ρ L rVar _ hr_gt_m)
        hz_gt_r (Nat.lt_trans hr_gt_m hz_gt_r) (Nat.lt_succ_self _) (fun _ h => by cases h) hbase_pf hstep_pf)
  refine v0Cut1 (inv.substNum rVar I.mTerm) hind
    (v0Cut1 (invBody I.mTerm) (v0wL_ (v0SubstShape rVar I.mTerm inv (invBody I.mTerm) (hinv_shape I.mTerm)).1) ?_)
  refine .orL (leftEx I.mTerm) (v0RightAll I uT wV I.mTerm) ?_ ?_
  · refine v0BExElim v I.mTerm (v0LeftPred I uT wV (.var v)) (fun v' => v0LeftPred I uT wV (.var v'))
      (fun v' hv' => sameArithShapeEnv_v0LeftPred I uT wV v v' hv (by
        have := (Nat.max_lt.mp (Nat.max_lt.mp hv').2).1; have := v0LeftPred_maxVar_ge I uT wV v; omega) hw_gt)
      fun v' _ => ?_
    have hsucc_v' : V0ExtProof [v0LeftPred I uT wV (.var v')] [I.fixedSuccForm uT (.var v')] :=
      .orR₁ _ _ (.andR _ _ (.andL₁ _ _ (.ax (.lt (.var v') I.mTerm)))
        (.andR _ _ (.andL₂ _ _ (.andL₁ _ _ (.ax (I.edgeAt uT (.var v')))))
          (.andL₂ _ _ (.andL₂ _ _ (v0ShapeEq _ _ (hwB_shape _ (by omega) (.var v'))).1))))
    exact v0BExWit v (.add I.mTerm .one) (.var v') _ _
      (sameArithShapeEnv_fixedSuccForm I [] (updateEnv NumTerm.var v (.var v')) NumTerm.var uT (.var v) uT (.var v')
        (fun y hy ρ L _ => by simp [updateEnv, show y ≠ v by omega])
        (fun ρ L _ => evalLen_congr_upto _ _ L uT fun y hy => by simp [updateEnv, show y ≠ v by omega])
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]))
      (v0wL_ (v0ArithImp' (.lt (.var v') I.mTerm) (.lt (.var v') (.add I.mTerm .one)) rfl rfl fun ρ L h => by
        dsimp [satArithAtom, NumTerm.evalLen] at h ⊢; exact decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true h))))
      (v0wL_ hsucc_v')
  · have hsucc_m : V0ExtProof [v0RightAll I uT wV I.mTerm] [I.fixedSuccForm uT I.mTerm] :=
      .orR₂ _ _ (.andR _ _ (v0w_ (v0ArithTrue (.eq I.mTerm I.mTerm) rfl fun _ _ => decide_eq_true rfl))
        (v0ShapeEq _ _ (hwB_shape _ (by omega) I.mTerm)).1)
    exact v0BExWit v (.add I.mTerm .one) I.mTerm _ _
      (sameArithShapeEnv_fixedSuccForm I [] (updateEnv NumTerm.var v I.mTerm) NumTerm.var uT (.var v) uT I.mTerm
        (fun y hy ρ L _ => by simp [updateEnv, show y ≠ v by omega])
        (fun ρ L _ => evalLen_congr_upto _ _ L uT fun y hy => by simp [updateEnv, show y ≠ v by omega])
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]))
      (v0w_ (v0ArithTrue (.lt I.mTerm (.add I.mTerm .one)) rfl fun _ _ => by
        dsimp [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (Nat.lt_succ_self _)))
      (v0wL_ hsucc_m)

private def v0IterWit (I : BoundedIterInstance) : SigmaB0Form :=
  .bEx I.baseVar (.add I.mTerm .one) (I.iterNumForm (.var I.baseVar))

private def v0IterStrictBody (I : BoundedIterInstance) (rT : NumTerm) : SigmaB0Form :=
  let u := I.baseVar
  let v := u + 1
  .and (.le rT (.var u))
    (.and (.le (.var u) I.mTerm)
      (.bEx v (.add I.mTerm .one) (.and (.lt (.var u) (.var v)) (I.fixedSuccForm (.var u) (.var v)))))

private def v0IterStrict (I : BoundedIterInstance) (rT : NumTerm) : SigmaB0Form :=
  .bEx I.baseVar (.add I.mTerm .one) (v0IterStrictBody I rT)

private theorem v0IterStrict_maxVar_ge (I : BoundedIterInstance) (rVar : Nat) :
    rVar ≤ (v0IterStrict I (.var rVar)).maxVar := by
  dsimp only [v0IterStrict, v0IterStrictBody, SigmaB0Form.maxVar, NumTerm.maxVar]; omega

private theorem sameArithShapeEnv_v0IterWit (I : BoundedIterInstance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm)
    (hbase : ∀ y < I.baseVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) :
    SameArithShapeEnv A s₁ s₂ (v0IterWit I) (v0IterWit I) := by
  dsimp only [v0IterWit]
  set u := I.baseVar
  have hm_lt : I.mTerm.maxVar < u := by dsimp [u, BoundedIterInstance.baseVar]; omega
  refine ⟨fun ρ L hA => congrArg (· + 1) (evalLen_congr_upto _ _ L I.mTerm fun y hy =>
      hbase y (Nat.lt_of_le_of_lt hy hm_lt) ρ L hA), fun tu => ?_⟩
  refine sameArithShapeEnv_iterNumForm I A (updateEnv s₁ u tu) (updateEnv s₂ u tu) (.var u) (.var u)
    (fun y hy ρ L hA => by simp only [updateEnv, show y ≠ u by omega, ite_false]; exact hbase y hy ρ L hA)
    (fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv])

private def v0IterStrictBodyAt (I : BoundedIterInstance) (rT uT : NumTerm) : SigmaB0Form :=
  let v := I.baseVar + 1
  .and (.le rT uT)
    (.and (.le uT I.mTerm)
      (.bEx v (.add I.mTerm .one) (.and (.lt uT (.var v)) (I.fixedSuccForm uT (.var v)))))

private theorem sameArithShapeEnv_v0IterStrictBodyAt (I : BoundedIterInstance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm) (r₁ r₂ u₁ u₂ : NumTerm)
    (hbase : ∀ y < I.baseVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hu₁_av : numTermAvoidsVar (I.baseVar + 1) u₁) (hu₂_av : numTermAvoidsVar (I.baseVar + 1) u₂)
    (hr : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L r₁ = evalSub s₂ ρ L r₂)
    (hu : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂) :
    SameArithShapeEnv A s₁ s₂ (v0IterStrictBodyAt I r₁ u₁) (v0IterStrictBodyAt I r₂ u₂) := by
  dsimp only [v0IterStrictBodyAt]
  set v := I.baseVar + 1
  have hm_lt : I.mTerm.maxVar < I.baseVar := by dsimp [BoundedIterInstance.baseVar]; omega
  have hm : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L I.mTerm = evalSub s₂ ρ L I.mTerm :=
    fun ρ L hA => evalLen_congr_upto _ _ L I.mTerm fun y hy =>
      hbase y (Nat.lt_of_le_of_lt hy hm_lt) ρ L hA
  refine ⟨evalSub_le_iff r₁ r₂ u₁ u₂ s₁ s₂ hr hu,
    ⟨evalSub_le_iff u₁ u₂ I.mTerm I.mTerm s₁ s₂ hu hm,
     ⟨fun ρ L hA => congrArg (· + 1) (hm ρ L hA), fun tv => ?_⟩⟩⟩
  set s₁' := updateEnv s₁ v tv; set s₂' := updateEnv s₂ v tv
  have hbase' : ∀ y < I.baseVar, ∀ ρ L, satArithList A ρ L → (s₁' y).evalLen ρ L = (s₂' y).evalLen ρ L :=
    fun y hy ρ L hA => by simp only [s₁', s₂', updateEnv, show y ≠ v by omega, ite_false]; exact hbase y hy ρ L hA
  have hu' : ∀ ρ L, satArithList A ρ L → evalSub s₁' ρ L u₁ = evalSub s₂' ρ L u₂ := fun ρ L hA => by
    dsimp only [s₁', s₂']
    rw [evalSub_update_avoids s₁ v tv ρ L u₁ hu₁_av, evalSub_update_avoids s₂ v tv ρ L u₂ hu₂_av]
    exact hu ρ L hA
  have hv_eq : ∀ ρ L, satArithList A ρ L → evalSub s₁' ρ L (.var v) = evalSub s₂' ρ L (.var v) :=
    fun _ _ _ => by simp [s₁', s₂', evalSub, NumTerm.evalLen]
  exact ⟨evalSub_lt_iff u₁ u₂ (.var v) (.var v) s₁' s₂' hu' hv_eq,
    sameArithShapeEnv_fixedSuccForm I A s₁' s₂' u₁ (.var v) u₂ (.var v) hbase' hu' hv_eq⟩

private theorem sameArithShapeEnv_v0IterStrict (I : BoundedIterInstance) (A : List SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm) (r₁ r₂ : NumTerm)
    (hbase : ∀ y < I.baseVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hr₁_av : numTermAvoidsVar I.baseVar r₁) (hr₂_av : numTermAvoidsVar I.baseVar r₂)
    (hr : ∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L r₁ = evalSub s₂ ρ L r₂) :
    SameArithShapeEnv A s₁ s₂ (v0IterStrict I r₁) (v0IterStrict I r₂) := by
  dsimp only [v0IterStrict, v0IterStrictBody]
  set u := I.baseVar
  have hm_lt : I.mTerm.maxVar < u := by dsimp [u, BoundedIterInstance.baseVar]; omega
  refine ⟨fun ρ L hA => congrArg (· + 1) (evalLen_congr_upto _ _ L I.mTerm fun y hy =>
      hbase y (Nat.lt_of_le_of_lt hy hm_lt) ρ L hA), fun tu => ?_⟩
  refine sameArithShapeEnv_v0IterStrictBodyAt I A (updateEnv s₁ u tu) (updateEnv s₂ u tu) r₁ r₂ (.var u) (.var u)
    (fun y hy ρ L hA => by simp only [updateEnv, show y ≠ u by omega, ite_false]; exact hbase y hy ρ L hA)
    (by dsimp [numTermAvoidsVar]; omega) (by dsimp [numTermAvoidsVar]; omega)
    (fun ρ L hA => by
      rw [evalSub_update_avoids s₁ u tu ρ L r₁ hr₁_av, evalSub_update_avoids s₂ u tu ρ L r₂ hr₂_av]
      exact hr ρ L hA)
    (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])

private def v0_iterWit_intro (I : BoundedIterInstance) (uT : NumTerm) :
    V0ExtProof [.lt uT (.add I.mTerm .one), I.iterNumForm uT] [v0IterWit I] :=
  let u := I.baseVar
  have hshape : SameArithShapeEnv [] (updateEnv NumTerm.var u uT) NumTerm.var
      (I.iterNumForm (.var u)) (I.iterNumForm uT) :=
    sameArithShapeEnv_iterNumForm I [] (updateEnv NumTerm.var u uT) NumTerm.var (.var u) uT
      (fun y hy ρ L _ => by simp [updateEnv, show y ≠ u by omega])
      (fun ρ L _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
  v0BExWit u (.add I.mTerm .one) uT (I.iterNumForm (.var u)) (I.iterNumForm uT) hshape
    (v0wL_ (.ax (.lt uT (.add I.mTerm .one)))) (v0wL_ (.ax (I.iterNumForm uT)))

private def v0_iterStrict_intro (I : BoundedIterInstance) (rT uT vT : NumTerm)
    (hr_av : numTermAvoidsVar I.baseVar rT)
    (hu_av : numTermAvoidsVar I.baseVar uT ∧ numTermAvoidsVar (I.baseVar + 1) uT) :
    V0ExtProof [.le rT uT, .le uT I.mTerm, .lt uT (.add I.mTerm .one),
      .lt vT (.add I.mTerm .one), .lt uT vT, I.fixedSuccForm uT vT] [v0IterStrict I rT] := by
  let u := I.baseVar; let v := u + 1
  let midBody : SigmaB0Form := v0IterStrictBodyAt I rT uT
  have hshape_v : SameArithShapeEnv [] (updateEnv NumTerm.var v vT) NumTerm.var
      (.and (.lt uT (.var v)) (I.fixedSuccForm uT (.var v)))
      (.and (.lt uT vT) (I.fixedSuccForm uT vT)) :=
    ⟨evalSub_lt_iff uT uT (.var v) vT _ _
        (fun ρ L _ => evalSub_update_avoids NumTerm.var v vT ρ L uT hu_av.2)
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]),
     sameArithShapeEnv_fixedSuccForm I [] (updateEnv NumTerm.var v vT) NumTerm.var uT (.var v) uT vT
       (fun y hy ρ L _ => by simp [updateEnv, show y ≠ v by omega])
       (fun ρ L _ => evalSub_update_avoids NumTerm.var v vT ρ L uT hu_av.2)
       (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩
  have hbot : V0ExtProof [.le rT uT, .le uT I.mTerm, .lt uT (.add I.mTerm .one),
      .lt vT (.add I.mTerm .one), .lt uT vT, I.fixedSuccForm uT vT]
      [.bEx v (.add I.mTerm .one) (.and (.lt uT (.var v)) (I.fixedSuccForm uT (.var v)))] :=
    v0BExWit v (.add I.mTerm .one) vT _ _ hshape_v
      (v0wL_ (.ax (.lt vT (.add I.mTerm .one))))
      (.andR _ _ (v0wL_ (.ax (.lt uT vT))) (v0wL_ (.ax (I.fixedSuccForm uT vT))))
  have hmid : V0ExtProof [.le rT uT, .le uT I.mTerm, .lt uT (.add I.mTerm .one),
      .lt vT (.add I.mTerm .one), .lt uT vT, I.fixedSuccForm uT vT] [midBody] :=
    .andR _ _ (v0wL_ (.ax (.le rT uT))) (.andR _ _ (v0wL_ (.ax (.le uT I.mTerm))) hbot)
  have hshape_u : SameArithShapeEnv [] (updateEnv NumTerm.var u uT) NumTerm.var
      (v0IterStrictBody I rT) midBody :=
    sameArithShapeEnv_v0IterStrictBodyAt I [] (updateEnv NumTerm.var u uT) NumTerm.var rT rT (.var u) uT
      (fun y hy ρ L _ => by simp [updateEnv, show y ≠ u by omega])
      (by dsimp [numTermAvoidsVar]; omega) hu_av.2
      (fun ρ L _ => evalSub_update_avoids NumTerm.var u uT ρ L rT hr_av)
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
  exact v0BExWit u (.add I.mTerm .one) uT (v0IterStrictBody I rT) midBody hshape_u
    (v0wL_ (.ax (.lt uT (.add I.mTerm .one)))) hmid

private def v0_iterWit_from_branch (I : BoundedIterInstance) (u' v' w' : Nat)
    (hu' : I.baseVar + 2 < u') (hv' : I.baseVar + 2 < v') (_hw' : I.baseVar + 2 < w') :
    V0ExtProof
      [.le (.var u') I.mTerm, .lt (.var u') (.add I.mTerm .one),
        .lt (.var v') (.add I.mTerm .one), .lt (.var w') (.add I.mTerm .one),
        .lt (.var u') (.var v'), .le (.var w') (.var v'),
        I.fixedSuccForm (.var u') (.var v'), I.fixedSuccForm (.var v') (.var w')]
      [v0IterWit I] := by
  let u := I.baseVar; let vVar := u + 1; let wVar := vVar + 1
  have huv : u ≠ vVar := by dsimp [vVar]; omega
  have huw : u ≠ wVar := by dsimp [wVar, vVar]; omega
  have hvw : vVar ≠ wVar := by dsimp [wVar]; omega
  have hu'_ne_v : u' ≠ vVar := by dsimp [vVar, u]; omega
  have hu'_ne_w : u' ≠ wVar := by dsimp [wVar, vVar, u]; omega
  have hv'_ne_w : v' ≠ wVar := by dsimp [wVar, vVar, u]; omega
  have hm_lt : I.mTerm.maxVar < u := by dsimp [u, BoundedIterInstance.baseVar]; omega
  let bodyVw (uT vT wT : NumTerm) : SigmaB0Form :=
    .and (.lt uT vT) (.and (.le wT vT) (.and (I.isSuccForm uT vT) (I.isSuccForm vT wT)))
  let exVw (uT : NumTerm) : SigmaB0Form :=
    .bEx vVar (.add I.mTerm .one) (.bEx wVar (.add I.mTerm .one) (bodyVw uT (.var vVar) (.var wVar)))
  let orTarget (uT : NumTerm) : SigmaB0Form :=
    .or (.and (.eq uT .zero) (I.isSuccForm .zero .zero)) (exVw uT)
  have his_uv : V0ExtProof
      [.le (.var u') I.mTerm, .lt (.var v') (.add I.mTerm .one), I.fixedSuccForm (.var u') (.var v')]
      [I.isSuccForm (.var u') (.var v')] :=
    v0Cut1 (.le (.var v') I.mTerm) (v0wL_ (arithLtAddOneToLe (.var v') I.mTerm))
      (v0wL_ (v0_fixedSucc_to_isSucc I (.var u') (.var v')))
  have his_vw : V0ExtProof
      [.lt (.var v') (.add I.mTerm .one), .lt (.var w') (.add I.mTerm .one), I.fixedSuccForm (.var v') (.var w')]
      [I.isSuccForm (.var v') (.var w')] :=
    v0Cut1 (.le (.var v') I.mTerm) (v0wL_ (arithLtAddOneToLe (.var v') I.mTerm))
      (v0Cut1 (.le (.var w') I.mTerm) (v0wL_ (arithLtAddOneToLe (.var w') I.mTerm))
        (v0wL_ (v0_fixedSucc_to_isSucc I (.var v') (.var w'))))
  have hshape_w : SameArithShapeEnv [] (updateEnv NumTerm.var wVar (.var w')) NumTerm.var
      (bodyVw (.var u') (.var v') (.var wVar)) (bodyVw (.var u') (.var v') (.var w')) :=
    ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hu'_ne_w, hv'_ne_w],
     ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hv'_ne_w],
      ⟨sameArithShapeEnv_isSuccForm I [] (updateEnv NumTerm.var wVar (.var w')) NumTerm.var
         (.var u') (.var v') (.var u') (.var v')
         (fun y hy ρ L _ => by simp [updateEnv, show y ≠ wVar by omega])
         (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hu'_ne_w])
         (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hv'_ne_w]),
       sameArithShapeEnv_isSuccForm I [] (updateEnv NumTerm.var wVar (.var w')) NumTerm.var
         (.var v') (.var wVar) (.var v') (.var w')
         (fun y hy ρ L _ => by simp [updateEnv, show y ≠ wVar by omega])
         (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hv'_ne_w])
         (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩⟩⟩
  have hex_w : V0ExtProof
      [.le (.var u') I.mTerm, .lt (.var u') (.add I.mTerm .one),
        .lt (.var v') (.add I.mTerm .one), .lt (.var w') (.add I.mTerm .one),
        .lt (.var u') (.var v'), .le (.var w') (.var v'),
        I.fixedSuccForm (.var u') (.var v'), I.fixedSuccForm (.var v') (.var w')]
      [.bEx wVar (.add I.mTerm .one) (bodyVw (.var u') (.var v') (.var wVar))] :=
    v0BExWit wVar (.add I.mTerm .one) (.var w') _ _ hshape_w
      (v0wL_ (.ax (.lt (.var w') (.add I.mTerm .one))))
      (.andR _ _ (v0wL_ (.ax (.lt (.var u') (.var v'))))
        (.andR _ _ (v0wL_ (.ax (.le (.var w') (.var v'))))
          (.andR _ _ (v0wL_ his_uv) (v0wL_ his_vw))))
  have hshape_v : SameArithShapeEnv [] (updateEnv NumTerm.var vVar (.var v')) NumTerm.var
      (.bEx wVar (.add I.mTerm .one) (bodyVw (.var u') (.var vVar) (.var wVar)))
      (.bEx wVar (.add I.mTerm .one) (bodyVw (.var u') (.var v') (.var wVar))) :=
    ⟨fun ρ L _ => congrArg (· + 1) (evalLen_congr_upto _ _ L I.mTerm fun y hy => by
        simp [updateEnv, show y ≠ vVar by omega]),
     fun tw =>
       ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hu'_ne_v, hu'_ne_w, hvw, hv'_ne_w],
        ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hvw, hv'_ne_w],
         ⟨sameArithShapeEnv_isSuccForm I [] (updateEnv (updateEnv NumTerm.var vVar (.var v')) wVar tw)
            (updateEnv NumTerm.var wVar tw) (.var u') (.var vVar) (.var u') (.var v')
            (fun y hy ρ L _ => by simp [updateEnv, show y ≠ vVar by omega, show y ≠ wVar by omega])
            (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hu'_ne_v, hu'_ne_w])
            (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hvw, hv'_ne_w]),
          sameArithShapeEnv_isSuccForm I [] (updateEnv (updateEnv NumTerm.var vVar (.var v')) wVar tw)
            (updateEnv NumTerm.var wVar tw) (.var vVar) (.var wVar) (.var v') (.var wVar)
            (fun y hy ρ L _ => by simp [updateEnv, show y ≠ vVar by omega, show y ≠ wVar by omega])
            (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hvw, hv'_ne_w])
            (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩⟩⟩⟩
  have hex_v : V0ExtProof
      [.le (.var u') I.mTerm, .lt (.var u') (.add I.mTerm .one),
        .lt (.var v') (.add I.mTerm .one), .lt (.var w') (.add I.mTerm .one),
        .lt (.var u') (.var v'), .le (.var w') (.var v'),
        I.fixedSuccForm (.var u') (.var v'), I.fixedSuccForm (.var v') (.var w')]
      [exVw (.var u')] :=
    v0BExWit vVar (.add I.mTerm .one) (.var v') _ _ hshape_v
      (v0wL_ (.ax (.lt (.var v') (.add I.mTerm .one)))) hex_w
  have hshape_u : SameArithShapeEnv [] (updateEnv NumTerm.var u (.var u')) NumTerm.var
      (I.iterNumForm (.var u)) (orTarget (.var u')) := by
    dsimp only [BoundedIterInstance.iterNumForm, NumTerm.maxVar]
    rw [Nat.max_self]
    change SameArithShapeEnv [] (updateEnv NumTerm.var u (.var u')) NumTerm.var (orTarget (.var u)) (orTarget (.var u'))
    refine ⟨⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
        sameArithShapeEnv_isSuccForm I [] _ _ .zero .zero .zero .zero
          (fun y hy ρ L _ => by simp [updateEnv, show y ≠ u by omega]) (fun _ _ _ => rfl) (fun _ _ _ => rfl)⟩,
      ⟨fun ρ L _ => congrArg (· + 1) (evalLen_congr_upto _ _ L I.mTerm fun y hy => by
          simp [updateEnv, show y ≠ u by omega]), fun tv =>
       ⟨fun ρ L _ => congrArg (· + 1) (evalLen_congr_upto _ _ L I.mTerm fun y hy => by
          simp [updateEnv, show y ≠ u by omega, show y ≠ vVar by omega]), fun tw =>
          ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, huw, huv, hvw, hu'_ne_w, hu'_ne_v],
           ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hvw],
            ⟨sameArithShapeEnv_isSuccForm I [] _ _ (.var u) (.var vVar) (.var u') (.var vVar)
               (fun y _ ρ L _ => by
                 simp [updateEnv, show y ≠ u by omega, show y ≠ vVar by omega, show y ≠ wVar by omega])
               (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, huw, huv, hu'_ne_w, hu'_ne_v])
               (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hvw]),
             sameArithShapeEnv_isSuccForm I [] _ _ (.var vVar) (.var wVar) (.var vVar) (.var wVar)
               (fun y _ ρ L _ => by
                 simp [updateEnv, show y ≠ u by omega, show y ≠ vVar by omega, show y ≠ wVar by omega])
               (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hvw])
               (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩⟩⟩⟩⟩⟩
  exact v0BExWit u (.add I.mTerm .one) (.var u') (I.iterNumForm (.var u)) (orTarget (.var u')) hshape_u
    (v0wL_ (.ax (.lt (.var u') (.add I.mTerm .one)))) (.orR₂ _ _ hex_v)

/-- **Theorem (`V⁰ ⊢ Bounded-Domain ITER`):** for any `AC⁰`-definable successor instance
`I : BoundedIterInstance`, `V0ExtProof` (`V⁰`) proves the numeric `ITER` search formula
`∃ u ≤ I.mTerm, I.iterNumForm (.var u)`. -/
def v0Ext_proves_boundedIter (I : BoundedIterInstance) :
    V0ExtProof [] [.bEx I.baseVar (.add I.mTerm .one) (I.iterNumForm (.var I.baseVar))] := by
  let u := I.baseVar; let v := u + 1; let rVar := v + 1
  let invBody (rT : NumTerm) : SigmaB0Form := .or (v0IterWit I) (v0IterStrict I rT)
  let inv := invBody (.var rVar); let z := inv.maxVar + 1
  have hr_gt_b : I.baseVar < rVar := by dsimp [rVar, v, u]; omega
  have hr_gt_m : I.mTerm.maxVar < rVar := by
    have : I.mTerm.maxVar < I.baseVar := by dsimp [BoundedIterInstance.baseVar]; omega
    omega
  have hz_gt_r : rVar < z := by
    have h1 : rVar ≤ inv.maxVar := by
      have := v0IterStrict_maxVar_ge I rVar; dsimp [inv, invBody, SigmaB0Form.maxVar]; omega
    omega
  have hinv_shape : ∀ s : NumTerm, numTermAvoidsVar u s →
      SameArithShapeEnv [] (updateEnv NumTerm.var rVar s) NumTerm.var inv (invBody s) := fun s hs =>
    ⟨sameArithShapeEnv_v0IterWit I [] _ _ (fun y hy _ _ _ => by simp [updateEnv, show y ≠ rVar by omega]),
     sameArithShapeEnv_v0IterStrict I [] _ _ (.var rVar) s
       (fun y hy _ _ _ => by simp [updateEnv, show y ≠ rVar by omega])
       (by dsimp [numTermAvoidsVar]; omega) hs (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩
  have hfixed_var : ∀ (vVar v' : Nat) (uT : NumTerm) (hu_ne : uT.maxVar < vVar) (_hb : I.baseVar ≤ vVar),
      SameArithShapeEnv [] (updateEnv NumTerm.var vVar (.var v')) NumTerm.var
        (I.fixedSuccForm uT (.var vVar)) (I.fixedSuccForm uT (.var v')) := fun vVar v' uT hu_ne hb =>
    sameArithShapeEnv_fixedSuccForm I [] (updateEnv NumTerm.var vVar (.var v')) NumTerm.var uT (.var vVar) uT (.var v')
      (fun y hy _ _ _ => by simp [updateEnv, show y ≠ vVar by omega])
      (fun ρ L _ => evalLen_congr_upto _ _ L uT fun y hy => by simp [updateEnv, show y ≠ vVar by omega])
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
  have hbase : V0ExtProof [] [inv.substNum rVar .zero] := by
    have hsucc0 := v0_fixedSucc_total I .zero rVar (by dsimp [NumTerm.maxVar]; omega)
    have hex0 : V0ExtProof [] [invBody .zero] := by
      refine v0Cut1 (.bEx rVar (.add I.mTerm .one) (I.fixedSuccForm .zero (.var rVar))) hsucc0 ?_
      refine v0BExElim rVar (.add I.mTerm .one) (I.fixedSuccForm .zero (.var rVar))
        (fun v' => I.fixedSuccForm .zero (.var v'))
        (fun v' _ => hfixed_var rVar v' .zero (by dsimp [NumTerm.maxVar]; omega) (by omega)) fun v' _ => ?_
      have hle0m := v0ArithTrue (.le .zero I.mTerm) rfl fun _ _ => by
        dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (Nat.zero_le _)
      have hlt0m := v0ArithTrue (.lt .zero (.add I.mTerm .one)) rfl fun _ _ => by
        dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (Nat.zero_lt_succ _)
      refine .cut (.eq (.var v') .zero)
        (.cut (.lt .zero (.var v'))
          (v0w_ (arithOrSplit (.eq (.var v') .zero) (.lt .zero (.var v')) rfl rfl fun ρ L => by
            dsimp [satArithAtom, NumTerm.evalLen]
            by_cases h0 : ρ v' = 0
            · exact Or.inl (decide_eq_true h0)
            · exact Or.inr (decide_eq_true (Nat.pos_of_ne_zero h0))))
          (by
            have hstrict : V0ExtProof [.lt .zero (.var v'), .lt (.var v') (.add I.mTerm .one),
                I.fixedSuccForm .zero (.var v')] [v0IterStrict I .zero] :=
              v0Cut1 (.le .zero .zero)
                (v0w_ (v0ArithTrue (.le .zero .zero) rfl fun _ _ => by
                  dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (Nat.le_refl 0)))
                (v0Cut1 (.le .zero I.mTerm) (v0w_ hle0m) (v0Cut1 (.lt .zero (.add I.mTerm .one)) (v0w_ hlt0m)
                  (v0wL_ (v0_iterStrict_intro I .zero .zero (.var v') trivial ⟨trivial, trivial⟩))))
            exact v0w_ (.orR₂ (v0IterWit I) (v0IterStrict I .zero) hstrict)))
        (by
          have his0v : V0ExtProof [.lt (.var v') (.add I.mTerm .one), I.fixedSuccForm .zero (.var v')]
              [I.isSuccForm .zero (.var v')] :=
            v0Cut1 (.le .zero I.mTerm) (v0w_ hle0m)
              (v0Cut1 (.le (.var v') I.mTerm) (v0wL_ (arithLtAddOneToLe (.var v') I.mTerm))
                (v0wL_ (v0_fixedSucc_to_isSucc I .zero (.var v'))))
          have his00 : V0ExtProof [.eq (.var v') .zero, I.isSuccForm .zero (.var v')] [I.isSuccForm .zero .zero] :=
            (v0ShapeEqCond [.eq (.var v') .zero] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl) _ _
              (sameArithShapeEnv_isSuccForm I [.eq (.var v') .zero] NumTerm.var NumTerm.var .zero (.var v') .zero .zero
                (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) fun ρ L hA => of_decide_eq_true (hA _ List.mem_cons_self))).1
          have hit0 : V0ExtProof [.eq (.var v') .zero, I.isSuccForm .zero (.var v')] [I.iterNumForm .zero] :=
            .orR₁ _ _ (.andR _ _ (v0w_ (v0ArithTrue (.eq .zero .zero) rfl fun _ _ => by
              dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true rfl)) his00)
          exact .orR₁ _ _ (v0Cut1 (I.isSuccForm .zero (.var v')) (v0wL_ his0v)
            (v0Cut1 (I.iterNumForm .zero) (v0wL_ hit0)
              (v0Cut1 (.lt .zero (.add I.mTerm .one)) (v0w_ hlt0m) (v0wL_ (v0_iterWit_intro I .zero))))))
    exact v0Cut1 (invBody .zero) hex0 (v0SubstShape rVar .zero inv (invBody .zero) (hinv_shape .zero trivial)).2
  have hstep : V0ExtProof [.lt (.var z) I.mTerm, inv.substNum rVar (.var z)]
      [inv.substNum rVar (.add (.var z) .one)] := by
    refine v0Cut1 (invBody (.var z)) (v0wL_ (v0SubstShape rVar (.var z) inv (invBody (.var z))
      (hinv_shape (.var z) (by dsimp [numTermAvoidsVar]; omega))).1) ?_
    refine v0Cut1 (invBody (.add (.var z) .one)) ?_
      (v0wL_ (v0SubstShape rVar (.add (.var z) .one) inv (invBody (.add (.var z) .one))
        (hinv_shape (.add (.var z) .one) (by dsimp [numTermAvoidsVar]; constructor <;> [omega; trivial]))).2)
    refine .orL (v0IterWit I) (v0IterStrict I (.var z)) (.orR₁ _ _ (v0wL_ (.ax (v0IterWit I)))) ?_
    refine v0BExElim u (.add I.mTerm .one) (v0IterStrictBody I (.var z))
      (fun u' => v0IterStrictBodyAt I (.var z) (.var u'))
      (fun u' hu' => by
        have hlt : v < u' := by
          have := (Nat.max_lt.mp hu').2
          have : v ≤ (v0IterStrictBody I (.var z)).maxVar := by dsimp [v0IterStrictBody, SigmaB0Form.maxVar]; omega
          omega
        exact sameArithShapeEnv_v0IterStrictBodyAt I [] (updateEnv NumTerm.var u (.var u'))
          NumTerm.var (.var z) (.var z) (.var u) (.var u')
          (fun y hy _ _ _ => by simp [updateEnv, show y ≠ u by omega]) (by dsimp [numTermAvoidsVar]; omega)
          (by dsimp [numTermAvoidsVar]; omega)
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, show z ≠ u by omega])
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]))
      fun u' hu' => ?_
    have hu'_gt : v < u' := by
      have := (Nat.max_lt.mp hu').2
      have : v ≤ (v0IterStrictBody I (.var z)).maxVar := by dsimp [v0IterStrictBody, SigmaB0Form.maxVar]; omega
      omega
    have hz_lt_u' : z < u' := by
      have := (Nat.max_lt.mp hu').2
      have : z ≤ (v0IterStrictBody I (.var z)).maxVar := by
        dsimp [v0IterStrictBody, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
      omega
    have hu'_gt_b2 : I.baseVar + 2 < u' := by dsimp [rVar, v, u] at hr_gt_b hz_gt_r; omega
    refine v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_))))
    refine v0BExElim v (.add I.mTerm .one) (.and (.lt (.var u') (.var v)) (I.fixedSuccForm (.var u') (.var v)))
      (fun v' => .and (.lt (.var u') (.var v')) (I.fixedSuccForm (.var u') (.var v')))
      (fun v' hv' => by
        have hne : u' ≠ v' := by
          have := (Nat.max_lt.mp hv').2
          have : u' ≤ (SigmaB0Form.and (.lt (.var u') (.var v)) (I.fixedSuccForm (.var u') (.var v))).maxVar := by
            dsimp [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
          omega
        exact ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, show u' ≠ v by omega],
          sameArithShapeEnv_fixedSuccForm I [] (updateEnv NumTerm.var v (.var v'))
            NumTerm.var (.var u') (.var v) (.var u') (.var v')
            (fun y hy _ _ _ => by simp [updateEnv, show y ≠ v by omega])
            (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, show u' ≠ v by omega])
            (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩)
      fun v' hv' => ?_
    have hv'_gt_u' : u' < v' := by
      have := (Nat.max_lt.mp hv').2
      have : u' ≤ (SigmaB0Form.and (.lt (.var u') (.var v)) (I.fixedSuccForm (.var u') (.var v))).maxVar := by
        dsimp [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
      omega
    refine v0SwapL _ _ (v0AndL _ _ ?_)
    refine v0Cut1 (.bEx (v' + 1) (.add I.mTerm .one) (I.fixedSuccForm (.var v') (.var (v' + 1))))
      (v0w_ (v0_fixedSucc_total I (.var v') (v' + 1) (by dsimp [NumTerm.maxVar]; omega))) ?_
    refine v0BExElim (v' + 1) (.add I.mTerm .one) (I.fixedSuccForm (.var v') (.var (v' + 1)))
      (fun w' => I.fixedSuccForm (.var v') (.var w'))
      (fun w' _ => hfixed_var (v' + 1) w' (.var v') (by dsimp [NumTerm.maxVar]; omega) (by omega))
      fun w' hw' => ?_
    have hw'_gt_v' : v' < w' := by
      have := (Nat.max_lt.mp hw').2
      have : v' ≤ (I.fixedSuccForm (.var v') (.var (v' + 1))).maxVar := by
        dsimp [BoundedIterInstance.fixedSuccForm, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
      omega
    refine .cut (.le (.var w') (.var v'))
      (.cut (.lt (.var v') (.var w'))
        (v0w_ (arithOrSplit (.le (.var w') (.var v')) (.lt (.var v') (.var w')) rfl rfl fun ρ L => by
          dsimp [satArithAtom, NumTerm.evalLen]
          by_cases hle : ρ w' ≤ ρ v'
          · exact Or.inl (decide_eq_true hle)
          · exact Or.inr (decide_eq_true (by omega))))
        (by
          have hstrict : V0ExtProof [.le (.var z) (.var u'), .lt (.var u') (.var v'),
              .lt (.var v') (.add I.mTerm .one), .lt (.var v') (.var w'),
              .lt (.var w') (.add I.mTerm .one), I.fixedSuccForm (.var v') (.var w')]
              [v0IterStrict I (.add (.var z) .one)] :=
            v0Cut1 (.le (.add (.var z) .one) (.var v'))
              (v0wL_ (arithImp2 (.le (.var z) (.var u')) (.lt (.var u') (.var v'))
                (.le (.add (.var z) .one) (.var v')) rfl rfl rfl fun ρ L ha hb => by
                  dsimp [satArithAtom, NumTerm.evalLen] at ha hb ⊢
                  exact decide_eq_true (Nat.lt_of_le_of_lt (of_decide_eq_true ha) (of_decide_eq_true hb))))
              (v0Cut1 (.le (.var v') I.mTerm) (v0wL_ (arithLtAddOneToLe (.var v') I.mTerm))
                (v0wL_ (v0_iterStrict_intro I (.add (.var z) .one) (.var v') (.var w')
                  ⟨by dsimp [numTermAvoidsVar, rVar, v, u] at hr_gt_b hz_gt_r ⊢; omega, trivial⟩
                  ⟨by dsimp [numTermAvoidsVar]; omega, by dsimp [numTermAvoidsVar]; omega⟩)))
          exact v0w_ (.orR₂ (v0IterWit I) (v0IterStrict I (.add (.var z) .one)) hstrict)))
      (.orR₁ _ _ (v0wL_ (v0_iterWit_from_branch I u' v' w' (by omega) (by omega) (by omega))))
  have hind : V0ExtProof [] [inv.substNum rVar I.mTerm] :=
    v0Cut1 (.le I.mTerm I.mTerm) (v0ArithTrue (.le I.mTerm I.mTerm) rfl fun _ _ => decide_eq_true (Nat.le_refl _))
      (v0IndBounded rVar z I.mTerm I.mTerm inv (fun ρ L _ => evalLen_update_above I.mTerm ρ L rVar _ hr_gt_m)
        hz_gt_r (Nat.lt_trans hr_gt_m hz_gt_r) (Nat.lt_succ_self _) (fun _ h => by cases h) hbase hstep)
  have hm_lt_u : I.mTerm.maxVar < u := by dsimp [u, BoundedIterInstance.baseVar]; omega
  refine v0Cut1 (inv.substNum rVar I.mTerm) hind
    (v0Cut1 (invBody I.mTerm) (v0wL_ (v0SubstShape rVar I.mTerm inv (invBody I.mTerm)
      (hinv_shape I.mTerm (numTermAvoidsVar_of_maxVar_lt I.mTerm hm_lt_u))).1) ?_)
  refine .orL (v0IterWit I) (v0IterStrict I I.mTerm) (v0wL_ (.ax (v0IterWit I))) ?_
  refine v0BExElim u (.add I.mTerm .one) (v0IterStrictBody I I.mTerm) (fun u' => v0IterStrictBodyAt I I.mTerm (.var u'))
    (fun u' hu' => by
      have : v < u' := by
        have := (Nat.max_lt.mp hu').2
        have : v ≤ (v0IterStrictBody I I.mTerm).maxVar := by dsimp [v0IterStrictBody, SigmaB0Form.maxVar]; omega
        omega
      exact sameArithShapeEnv_v0IterStrictBodyAt I [] (updateEnv NumTerm.var u (.var u'))
        NumTerm.var I.mTerm I.mTerm (.var u) (.var u')
        (fun y hy _ _ _ => by simp [updateEnv, show y ≠ u by omega]) (by dsimp [numTermAvoidsVar]; omega)
        (by dsimp [numTermAvoidsVar]; omega)
        (fun ρ L _ => evalLen_congr_upto _ _ L I.mTerm fun y _ => by
          dsimp [NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl)
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]))
    fun u' hu' => ?_
  have hu'_lt_v : v < u' := by
    have := (Nat.max_lt.mp hu').2
    have : v ≤ (v0IterStrictBody I I.mTerm).maxVar := by dsimp [v0IterStrictBody, SigmaB0Form.maxVar]; omega
    omega
  refine v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_))))
  refine v0BExElim v (.add I.mTerm .one) (.and (.lt (.var u') (.var v)) (I.fixedSuccForm (.var u') (.var v)))
    (fun v' => .and (.lt (.var u') (.var v')) (I.fixedSuccForm (.var u') (.var v')))
    (fun v' _ => ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, show u' ≠ v by omega],
      sameArithShapeEnv_fixedSuccForm I [] (updateEnv NumTerm.var v (.var v'))
        NumTerm.var (.var u') (.var v) (.var u') (.var v')
        (fun y hy _ _ _ => by simp [updateEnv, show y ≠ v by omega])
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, show u' ≠ v by omega])
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩)
    fun v' _ => v0SwapL _ _ (v0AndL _ _ (v0w_ (arithBot3 (.le I.mTerm (.var u')) (.lt (.var u') (.var v'))
      (.lt (.var v') (.add I.mTerm .one)) rfl rfl rfl fun ρ L ha hb hc => by
        dsimp [satArithAtom, NumTerm.evalLen] at ha hb hc
        have h1 := of_decide_eq_true ha; have h2 := of_decide_eq_true hb; have h3 := of_decide_eq_true hc
        omega)))

/-- Bounded least-number principle in `V0ExtProof`: given `P : NumTerm → SigmaB0Form`
respecting substitution congruence on `Safe`, `V⁰` derives a minimal witness `u* ≤ bound`. -/
def v0_least_bounded_sat (P : NumTerm → SigmaB0Form) (bound : NumTerm) (base uVar jVar : Nat)
    (hm_lt : bound.maxVar < base) (hu_ge : base ≤ uVar) (hj_gt : uVar < jVar)
    (Safe : NumTerm → Prop)
    (hsafe_0 : Safe .zero)
    (hsafe_var : ∀ x, base ≤ x → Safe (.var x))
    (hsafe_succ : ∀ x, base ≤ x → Safe (.add (.var x) .one))
    (hP_shape : ∀ (A : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm) (t₁ t₂ : NumTerm),
      Safe t₁ → Safe t₂ →
      (∀ y < base, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
      (∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) →
      SameArithShapeEnv A s₁ s₂ (P t₁) (P t₂))
    (hP_ge : ∀ x : Nat, base ≤ x → x ≤ (P (.var x)).maxVar) :
    V0ExtProof [.bEx uVar (.add bound .one) (P (.var uVar))]
      [.bEx uVar (.add bound .one) (.and (P (.var uVar)) (.bAll jVar (.var uVar) (.neg (P (.var jVar)))))] := by
  let kVar := jVar + 1
  let witBody (uT : NumTerm) : SigmaB0Form := .and (P uT) (.bAll kVar uT (.neg (P (.var kVar))))
  let leastEx (rT : NumTerm) : SigmaB0Form := .bEx uVar (.add rT .one) (witBody (.var uVar))
  let noAll (rT : NumTerm) : SigmaB0Form := .bAll jVar (.add rT .one) (.neg (P (.var jVar)))
  let invBody (rT : NumTerm) : SigmaB0Form := .or (leastEx rT) (noAll rT)
  let rVar := kVar + 1; let inv := invBody (.var rVar); let z := inv.maxVar + 1
  have hz_gt_r : rVar < z := by
    have : rVar ≤ inv.maxVar := by dsimp [inv, invBody, noAll, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
    omega
  have hP_var : ∀ (X : Nat) (_hX : base ≤ X) (t : NumTerm) (_ht : Safe t),
      SameArithShapeEnv [] (updateEnv NumTerm.var X t) NumTerm.var (P (.var X)) (P t) :=
    fun X hX t ht => hP_shape [] (updateEnv NumTerm.var X t) NumTerm.var (.var X) t
      (hsafe_var X hX) ht (fun y hy _ _ _ => by simp [updateEnv, show y ≠ X by omega])
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
  have hP_var_k : ∀ (X : Nat) (_hX : base ≤ X) (k : Nat) (_hk : (P (.var X)).maxVar < k),
      SameArithShapeEnv [] (updateEnv NumTerm.var X (.var k)) NumTerm.var (P (.var X)) (P (.var k)) :=
    fun X hX k hk => hP_var X hX (.var k) (hsafe_var k (by have := hP_ge X hX; omega))
  have hwit_shape : ∀ (A : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm) (t₁ t₂ : NumTerm),
      Safe t₁ → Safe t₂ →
      (∀ y < base, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
      (∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) →
      SameArithShapeEnv A s₁ s₂ (witBody t₁) (witBody t₂) := fun A s₁ s₂ t₁ t₂ hs₁ hs₂ hb ht =>
    ⟨hP_shape A s₁ s₂ t₁ t₂ hs₁ hs₂ hb ht,
     ht, fun tk => hP_shape A (updateEnv s₁ kVar tk) (updateEnv s₂ kVar tk) (.var kVar) (.var kVar)
       (hsafe_var kVar (by omega)) (hsafe_var kVar (by omega))
       (fun y hy ρ L hA => by simp only [updateEnv, show y ≠ kVar by omega, ite_false]; exact hb y hy ρ L hA)
       (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩
  have hinv_shape : ∀ s : NumTerm,
      SameArithShapeEnv [] (updateEnv NumTerm.var rVar s) NumTerm.var inv (invBody s) := fun s =>
    ⟨⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
      fun tu => hwit_shape [] (updateEnv (updateEnv NumTerm.var rVar s) uVar tu) (updateEnv NumTerm.var uVar tu)
        (.var uVar) (.var uVar) (hsafe_var uVar hu_ge) (hsafe_var uVar hu_ge)
        (fun y hy _ _ _ => by simp [updateEnv, show y ≠ rVar by omega, show y ≠ uVar by omega])
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩,
     ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
      fun tj => hP_shape [] (updateEnv (updateEnv NumTerm.var rVar s) jVar tj) (updateEnv NumTerm.var jVar tj)
        (.var jVar) (.var jVar) (hsafe_var jVar (by omega)) (hsafe_var jVar (by omega))
        (fun y hy _ _ _ => by simp [updateEnv, show y ≠ rVar by omega, show y ≠ jVar by omega])
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩⟩
  have hbase : V0ExtProof [] [inv.substNum rVar .zero] := by
    refine v0Cut1 (invBody .zero) ?_ (v0SubstShape rVar .zero inv (invBody .zero) (hinv_shape .zero)).2
    refine v0CaseSplit (P .zero) ?_ ?_
    · exact .orR₁ _ _ (v0BExWit uVar (.add .zero .one) .zero (witBody (.var uVar)) (witBody .zero)
        (hwit_shape [] (updateEnv NumTerm.var uVar .zero) NumTerm.var (.var uVar) .zero
          (hsafe_var uVar hu_ge) hsafe_0
          (fun y hy _ _ _ => by simp [updateEnv, show y ≠ uVar by omega])
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]))
        (v0w_ (v0ArithTrue (.lt .zero (.add .zero .one)) rfl fun _ _ => decide_eq_true (Nat.zero_lt_one)))
        (.andR _ _ (.ax (P .zero)) (v0BAllIntro kVar .zero (.neg (P (.var kVar))) (fun k => .neg (P (.var k)))
          (fun k hk => hP_var_k kVar (by omega) k (by
            have := (Nat.max_lt.mp hk).2; dsimp [SigmaB0Form.maxVar] at this; omega))
          fun k _ => v0w_ (v0ArithFalse (.lt (.var k) .zero) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]))))
    · refine .orR₂ _ _ (v0BAllIntro jVar (.add .zero .one) (.neg (P (.var jVar))) (fun k => .neg (P (.var k)))
        (fun k hk => hP_var_k jVar (by omega) k (by
          have := (Nat.max_lt.mp hk).2; dsimp [SigmaB0Form.maxVar] at this; omega))
        fun k hk => ?_)
      have hk_gt : base ≤ k := by
        have := (Nat.max_lt.mp hk).2; have := hP_ge jVar (by omega); dsimp [SigmaB0Form.maxVar] at *; omega
      have heq0 := v0ArithImp' (.lt (.var k) (.add .zero .one)) (.eq (.var k) .zero) rfl rfl fun ρ L h => by
        dsimp [satArithAtom, NumTerm.evalLen] at h ⊢; exact decide_eq_true (Nat.lt_one_iff.mp (of_decide_eq_true h))
      have hconv := (v0ShapeEqCond [.eq (.var k) .zero] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
        (.neg (P .zero)) (.neg (P (.var k)))
        (hP_shape [.eq (.var k) .zero] NumTerm.var NumTerm.var .zero (.var k) hsafe_0 (hsafe_var k hk_gt)
          (fun _ _ _ _ _ => rfl) fun ρ L hA => (of_decide_eq_true (hA _ List.mem_cons_self)).symm)).1
      exact v0Cut1 (.eq (.var k) .zero) (v0wL_ heq0) (v0wL_ hconv)
  have hstep : V0ExtProof [.lt (.var z) bound, inv.substNum rVar (.var z)]
      [inv.substNum rVar (.add (.var z) .one)] := by
    refine v0Cut1 (invBody (.var z))
      (v0wL_ (v0SubstShape rVar (.var z) inv (invBody (.var z)) (hinv_shape (.var z))).1) ?_
    refine v0Cut1 (invBody (.add (.var z) .one)) ?_
      (v0wL_ (v0SubstShape rVar (.add (.var z) .one) inv (invBody (.add (.var z) .one))
        (hinv_shape (.add (.var z) .one))).2)
    refine .orL (leastEx (.var z)) (noAll (.var z)) ?_ ?_
    · have hu_safe : ∀ u', (witBody (.var uVar)).maxVar < u' → base ≤ u' := fun u' hu' => by
        have := hP_ge uVar hu_ge; dsimp [witBody, SigmaB0Form.maxVar] at hu'; omega
      refine .orR₁ _ _ (v0BExElim uVar (.add (.var z) .one) (witBody (.var uVar)) (fun u' => witBody (.var u'))
        (fun u' hu' => hwit_shape [] (updateEnv NumTerm.var uVar (.var u')) NumTerm.var (.var uVar) (.var u')
          (hsafe_var uVar hu_ge) (hsafe_var u' (hu_safe u' (Nat.max_lt.mp (Nat.max_lt.mp hu').2).1))
          (fun y hy _ _ _ => by simp [updateEnv, show y ≠ uVar by omega])
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]))
        fun u' hu' => v0BExWit uVar (.add (.add (.var z) .one) .one) (.var u') (witBody (.var uVar)) (witBody (.var u'))
          (hwit_shape [] (updateEnv NumTerm.var uVar (.var u')) NumTerm.var (.var uVar) (.var u')
            (hsafe_var uVar hu_ge) (hsafe_var u' (hu_safe u' (Nat.max_lt.mp (Nat.max_lt.mp hu').2).1))
            (fun y hy _ _ _ => by simp [updateEnv, show y ≠ uVar by omega])
            (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]))
          (v0wL_ (arithLtWeakenOne (.var u') (.var z))) (v0wL_ (.ax (witBody (.var u')))))
    · refine v0CaseSplit (P (.add (.var z) .one)) ?_ ?_
      · refine .orR₁ _ _ (v0BExWit uVar (.add (.add (.var z) .one) .one) (.add (.var z) .one)
          (witBody (.var uVar)) (witBody (.add (.var z) .one))
          (hwit_shape [] (updateEnv NumTerm.var uVar (.add (.var z) .one)) NumTerm.var
            (.var uVar) (.add (.var z) .one) (hsafe_var uVar hu_ge) (hsafe_succ z (by omega))
            (fun y hy _ _ _ => by simp [updateEnv, show y ≠ uVar by omega])
            (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]))
          (v0w_ (v0ArithTrue (.lt (.add (.var z) .one) (.add (.add (.var z) .one) .one)) rfl fun _ _ => by
            dsimp [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (Nat.lt_succ_self _)))
          (.andR _ _ (v0wL_ (.ax (P (.add (.var z) .one))))
            (v0BAllIntro kVar (.add (.var z) .one) (.neg (P (.var kVar))) (fun k => .neg (P (.var k)))
              (fun k hk => hP_var_k kVar (by omega) k (by
                have hlim := (Nat.max_lt.mp (Nat.max_lt.mp hk).2).1
                dsimp only [SigmaB0Form.maxVar] at hlim; exact hlim))
              fun k hk => by
                have hk_gt : base ≤ k := by
                  have hlim : (P (.var kVar)).maxVar < k := (Nat.max_lt.mp (Nat.max_lt.mp hk).2).1
                  exact Nat.le_trans (by omega) (Nat.le_of_lt (Nat.lt_of_le_of_lt (hP_ge kVar (by omega)) hlim))
                have hu : V0ExtProof [noAll (.var z), .lt (.var k) (.add (.var z) .one)] [.neg (P (.var k))] :=
                  v0BAllUse jVar (.add (.var z) .one) (.var k) (.neg (P (.var jVar))) (.neg (P (.var k)))
                    (hP_var jVar (by omega) (.var k) (hsafe_var k hk_gt))
                    (v0w_ (.ax (.lt (.var k) (.add (.var z) .one)))) (v0wL_ (.ax (.neg (P (.var k)))))
                exact v0wL_ hu)))
      · refine .orR₂ _ _ (v0BAllIntro jVar (.add (.add (.var z) .one) .one)
          (.neg (P (.var jVar))) (fun k => .neg (P (.var k)))
          (fun k hk => hP_var_k jVar (by omega) k (by
            have hlim := (Nat.max_lt.mp (Nat.max_lt.mp hk).2).1
            dsimp only [SigmaB0Form.maxVar] at hlim; exact hlim))
          fun k hk => ?_)
        have hpk : (P (.var jVar)).maxVar < k := by
          have hlim := (Nat.max_lt.mp (Nat.max_lt.mp hk).2).1
          dsimp only [SigmaB0Form.maxVar] at hlim; exact hlim
        have hk_gt : base ≤ k := by have := hP_ge jVar (by omega); omega
        have hsplit : V0ExtProof [.lt (.var k) (.add (.add (.var z) .one) .one)]
            [.lt (.var k) (.add (.var z) .one), .eq (.var k) (.add (.var z) .one)] :=
          .basicArith (fun ψ hψ => by simp at hψ; rcases hψ with rfl | rfl | rfl <;> rfl) fun ρ L ha => by
            have hlt := of_decide_eq_true (ha _ List.mem_cons_self); dsimp [satArithAtom, NumTerm.evalLen] at hlt
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h2
            · exact ⟨_, List.mem_cons_self, decide_eq_true h1⟩
            · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true h2⟩
        have hlt_br : V0ExtProof [noAll (.var z), .lt (.var k) (.add (.var z) .one)] [.neg (P (.var k))] :=
          v0BAllUse jVar (.add (.var z) .one) (.var k) (.neg (P (.var jVar))) (.neg (P (.var k)))
            (hP_var_k jVar (by omega) k hpk)
            (v0w_ (.ax (.lt (.var k) (.add (.var z) .one)))) (v0wL_ (.ax (.neg (P (.var k)))))
        have heq_br : V0ExtProof [.eq (.var k) (.add (.var z) .one), .neg (P (.add (.var z) .one))]
            [.neg (P (.var k))] :=
          (v0ShapeEqCond [.eq (.var k) (.add (.var z) .one)]
            (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
            (.neg (P (.add (.var z) .one))) (.neg (P (.var k)))
            (hP_shape [.eq (.var k) (.add (.var z) .one)] NumTerm.var NumTerm.var (.add (.var z) .one) (.var k)
              (hsafe_succ z (by omega)) (hsafe_var k hk_gt) (fun _ _ _ _ _ => rfl)
              fun ρ L hA => (of_decide_eq_true (hA _ List.mem_cons_self)).symm)).1
        exact .cut (.lt (.var k) (.add (.var z) .one))
          (.cut (.eq (.var k) (.add (.var z) .one)) (v0w_ hsplit) (v0w_ heq_br)) (v0wL_ hlt_br)
  have hind : V0ExtProof [] [inv.substNum rVar bound] :=
    v0Cut1 (.le bound bound) (v0ArithTrue (.le bound bound) rfl fun _ _ => decide_eq_true (Nat.le_refl _))
      (v0IndBounded rVar z bound bound inv (fun ρ L _ => evalLen_update_above bound ρ L rVar _ (by omega))
        hz_gt_r (by omega) (Nat.lt_succ_self _) (fun _ h => by cases h) hbase hstep)
  refine v0Cut1 (inv.substNum rVar bound) (v0w_ hind)
    (v0Cut1 (invBody bound) (v0wL_ (v0SubstShape rVar bound inv (invBody bound) (hinv_shape bound)).1) ?_)
  refine .orL (leastEx bound) (noAll bound)
    (v0BExElim uVar (.add bound .one) (witBody (.var uVar))
      (fun u' => .and (P (.var u')) (.bAll jVar (.var u') (.neg (P (.var jVar)))))
      (fun u' hu' =>
        have hpu' : (P (.var uVar)).maxVar < u' := by
          have := (Nat.max_lt.mp hu').2; dsimp [witBody, SigmaB0Form.maxVar] at this; omega
        ⟨hP_var_k uVar hu_ge u' hpu', fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
         fun tj => hP_shape [] (updateEnv (updateEnv NumTerm.var uVar (.var u')) kVar tj)
           (updateEnv NumTerm.var jVar tj) (.var kVar) (.var jVar)
           (hsafe_var kVar (by omega)) (hsafe_var jVar (by omega))
           (fun y hy _ _ _ => by
             simp [updateEnv, show y ≠ uVar by omega, show y ≠ kVar by omega, show y ≠ jVar by omega])
           (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩)
      fun u' hu' =>
        have hpu' : (P (.var uVar)).maxVar < u' := by
          have := (Nat.max_lt.mp hu').2; dsimp [witBody, SigmaB0Form.maxVar] at this; omega
        v0BExWit uVar (.add bound .one) (.var u')
          (.and (P (.var uVar)) (.bAll jVar (.var uVar) (.neg (P (.var jVar)))))
          (.and (P (.var u')) (.bAll jVar (.var u') (.neg (P (.var jVar)))))
          ⟨hP_var_k uVar hu_ge u' hpu', fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
           fun tj => hP_shape [] (updateEnv (updateEnv NumTerm.var uVar (.var u')) jVar tj)
             (updateEnv NumTerm.var jVar tj) (.var jVar) (.var jVar)
             (hsafe_var jVar (by omega)) (hsafe_var jVar (by omega))
             (fun y hy _ _ _ => by simp [updateEnv, show y ≠ uVar by omega, show y ≠ jVar by omega])
             (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩
          (v0wL_ (.ax (.lt (.var u') (.add bound .one))))
          (v0wL_ (.ax (.and (P (.var u')) (.bAll jVar (.var u') (.neg (P (.var jVar)))))))) ?_
  have hno : V0ExtProof [noAll bound, .bEx uVar (.add bound .one) (P (.var uVar))] [] :=
    v0SwapL _ _ (v0BExElim uVar (.add bound .one) (P (.var uVar)) (fun u' => P (.var u'))
      (fun u' hu' => hP_var_k uVar hu_ge u' (Nat.max_lt.mp (Nat.max_lt.mp hu').2).1)
      fun u' hu' => by
        have hu'_gt : base ≤ u' := by
          have hlim : (P (.var uVar)).maxVar < u' := (Nat.max_lt.mp (Nat.max_lt.mp hu').2).1
          have := hP_ge uVar hu_ge; omega
        have hneg : V0ExtProof [noAll bound, .lt (.var u') (.add bound .one), P (.var u')] [] :=
          v0BAllUse jVar (.add bound .one) (.var u') (.neg (P (.var jVar))) (.neg (P (.var u')))
            (hP_var jVar (by omega) (.var u') (hsafe_var u' hu'_gt))
            (v0wL_ (.ax (.lt (.var u') (.add bound .one)))) (v0wL_ (.negL (P (.var u')) (.ax (P (.var u')))))
        exact v0wL_ hneg)
  exact v0w_ hno

/-- Fixed-length unary-padded verifier `I.paddedVer`: asserts that string `1` encodes
`unaryWord u` padded to length `|1|` for some `u ≤ I.mTerm` satisfying `I.iterNumForm (.var u)`. -/
def BoundedIterInstance.paddedVer (I : BoundedIterInstance) : SigmaB0Form :=
  let u := I.baseVar
  let i := u + 1
  .bEx u (.add I.mTerm .one)
    (.and (.bAll i I.mTerm (.iff (.mem (.var i) 1) (.lt (.var i) (.var u))))
      (I.iterNumForm (.var u)))

/-- String variable bound on `I.paddedVer`. -/
theorem BoundedIterInstance.paddedVer_str01 (I : BoundedIterInstance) :
    sigmaB0MaxStrVar I.paddedVer ≤ 1 := by
  dsimp only [BoundedIterInstance.paddedVer, SigmaB0Form.iff, SigmaB0Form.imp]
  have hit := I.iterNumForm_str0 (.var I.baseVar)
  dsimp only [numTermMaxStrVar] at hit
  dsimp only [sigmaB0MaxStrVar, numTermMaxStrVar]
  rw [I.mTerm_str0]
  omega

/-- Fixed-length-friendly `AC0SearchProblem` for `BoundedIterInstance` (`I.paddedSearchProblem`). -/
def BoundedIterInstance.paddedSearchProblem (I : BoundedIterInstance) : AC0SearchProblem where
  witLen := I.mTerm
  witLen_str0 := I.mTerm_str0
  ver := I.paddedVer
  ver_str01 := I.paddedVer_str01

/-- Semantic characterization of `I.iterNumForm (.var u)` under `pairStrEnv x y`. -/
theorem BoundedIterInstance.sat_iterNumForm_var (I : BoundedIterInstance) (uVar : Nat) (hu : I.baseVar ≤ uVar)
    (ρ : Nat → Nat) (x y : Word)
    (hule : ρ uVar ≤ I.mTerm.eval zeroNumEnv (pairStrEnv x [])) :
    satSigmaB0 ρ (pairStrEnv x y) (I.iterNumForm (.var uVar)) = true ↔
      (ρ uVar = 0 ∧ I.succ x 0 = 0) ∨
        (ρ uVar < I.succ x (ρ uVar) ∧ I.succ x (I.succ x (ρ uVar)) ≤ I.succ x (ρ uVar)) := by
  let mVal := I.mTerm.eval zeroNumEnv (pairStrEnv x [])
  have hm_eq : ∀ ρ' w', I.mTerm.eval ρ' (pairStrEnv x w') = mVal := fun ρ' w' =>
    numTerm_closed_eval_pair I.mTerm I.mTerm_str0 I.mTerm_closed ρ' x w'
  have hm1 : ∀ ρ' w', (NumTerm.add I.mTerm .one).eval ρ' (pairStrEnv x w') = mVal + 1 :=
    fun ρ' w' => congrArg (· + 1) (hm_eq ρ' w')
  dsimp only [BoundedIterInstance.iterNumForm, NumTerm.maxVar]
  set vVar := max I.baseVar uVar + 1
  set wVar := vVar + 1
  have huv : uVar ≠ vVar := by dsimp [vVar]; omega
  have huw : uVar ≠ wVar := by dsimp [wVar, vVar]; omega
  have hvw : vVar ≠ wVar := by dsimp [wVar]; omega
  simp only [satSigmaB0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, hm1]
  constructor
  · rintro (⟨hu0, hs0⟩ | ⟨v, hv, w, hw, hlt, hlew, hs1, hs2⟩)
    · have hs0' := (I.sat_isSuccForm .zero .zero ρ x y
        (by simp [NumTerm.eval, NumTerm.evalLen]) (by simp [NumTerm.eval, NumTerm.evalLen])).mp hs0
      simp only [NumTerm.eval, NumTerm.evalLen] at hu0 hs0'
      exact Or.inl ⟨hu0, hs0'.symm⟩
    · set ρvw := updateEnv (updateEnv ρ vVar v) wVar w
      have hu_ev : (NumTerm.var uVar).eval ρvw (pairStrEnv x y) = ρ uVar := by
        simp [ρvw, NumTerm.eval, NumTerm.evalLen, updateEnv, huw, huv]
      have hv_ev : (NumTerm.var vVar).eval ρvw (pairStrEnv x y) = v := by
        simp [ρvw, NumTerm.eval, NumTerm.evalLen, updateEnv, hvw]
      have hw_ev : (NumTerm.var wVar).eval ρvw (pairStrEnv x y) = w := by
        simp [ρvw, NumTerm.eval, NumTerm.evalLen]
      have hv' : v ≤ mVal := Nat.lt_succ_iff.mp hv
      have hw' : w ≤ mVal := Nat.lt_succ_iff.mp hw
      have hs1' := (I.sat_isSuccForm (.var uVar) (.var vVar) ρvw x y (hu_ev ▸ hule) (hv_ev ▸ hv')).mp hs1
      have hs2' := (I.sat_isSuccForm (.var vVar) (.var wVar) ρvw x y (hv_ev ▸ hv') (hw_ev ▸ hw')).mp hs2
      rw [hu_ev, hv_ev] at hs1'
      rw [hv_ev, hw_ev] at hs2'
      rw [hu_ev, hv_ev] at hlt
      rw [hw_ev, hv_ev] at hlew
      rw [hs1'] at hlt hlew hs2'
      rw [hs2'] at hlew
      exact Or.inr ⟨hlt, hlew⟩
  · rintro (⟨h0, hs0⟩ | ⟨hlt, hle⟩)
    · refine Or.inl ⟨by simpa [NumTerm.eval, NumTerm.evalLen] using h0, ?_⟩
      exact (I.sat_isSuccForm .zero .zero ρ x y
        (by simp [NumTerm.eval, NumTerm.evalLen]) (by simp [NumTerm.eval, NumTerm.evalLen])).mpr
        (by simpa [NumTerm.eval, NumTerm.evalLen] using hs0.symm)
    · set s₁ := I.succ x (ρ uVar)
      set s₂ := I.succ x s₁
      set ρvw := updateEnv (updateEnv ρ vVar s₁) wVar s₂
      have hu_ev : (NumTerm.var uVar).eval ρvw (pairStrEnv x y) = ρ uVar := by
        simp [ρvw, NumTerm.eval, NumTerm.evalLen, updateEnv, huw, huv]
      have hv_ev : (NumTerm.var vVar).eval ρvw (pairStrEnv x y) = s₁ := by
        simp [ρvw, NumTerm.eval, NumTerm.evalLen, updateEnv, hvw]
      have hw_ev : (NumTerm.var wVar).eval ρvw (pairStrEnv x y) = s₂ := by
        simp [ρvw, NumTerm.eval, NumTerm.evalLen]
      refine Or.inr ⟨s₁, Nat.lt_succ_of_le (I.succ_le x _), s₂, Nat.lt_succ_of_le (I.succ_le x _),
        by change (NumTerm.var uVar).eval ρvw (pairStrEnv x y) < (NumTerm.var vVar).eval ρvw (pairStrEnv x y)
           rw [hu_ev, hv_ev]; exact hlt,
        by change (NumTerm.var wVar).eval ρvw (pairStrEnv x y) ≤ (NumTerm.var vVar).eval ρvw (pairStrEnv x y)
           rw [hw_ev, hv_ev]; exact hle, ?_, ?_⟩
      · exact (I.sat_isSuccForm (.var uVar) (.var vVar) ρvw x y (hu_ev ▸ hule) (hv_ev ▸ I.succ_le x _)).mpr
          (by rw [hv_ev, hu_ev])
      · exact (I.sat_isSuccForm (.var vVar) (.var wVar) ρvw x y (hv_ev ▸ I.succ_le x _)
          (hw_ev ▸ I.succ_le x _)).mpr (by rw [hw_ev, hv_ev])

/-- Semantic characterization of `I.paddedSearchProblem.Sol x y`. -/
theorem BoundedIterInstance.paddedSol_iff (I : BoundedIterInstance) (x y : Word) :
    I.paddedSearchProblem.Sol x y = true ↔
      y.length ≤ I.mTerm.eval zeroNumEnv (pairStrEnv x []) ∧
        ∃ u ≤ I.mTerm.eval zeroNumEnv (pairStrEnv x []),
          (∀ i < I.mTerm.eval zeroNumEnv (pairStrEnv x []),
            OracleCircuit.lookup y i = decide (i < u)) ∧
            ((u = 0 ∧ I.succ x 0 = 0) ∨
              (u < I.succ x u ∧ I.succ x (I.succ x u) ≤ I.succ x u)) := by
  dsimp only [AC0SearchProblem.Sol, BoundedIterInstance.paddedSearchProblem, BoundedIterInstance.paddedVer]
  let mVal := I.mTerm.eval zeroNumEnv (pairStrEnv x [])
  have hm_eq : ∀ ρ' w', I.mTerm.eval ρ' (pairStrEnv x w') = mVal := fun ρ' w' =>
    numTerm_closed_eval_pair I.mTerm I.mTerm_str0 I.mTerm_closed ρ' x w'
  have hm1 : ∀ ρ' w', (NumTerm.add I.mTerm .one).eval ρ' (pairStrEnv x w') = mVal + 1 :=
    fun ρ' w' => congrArg (· + 1) (hm_eq ρ' w')
  set u := I.baseVar; set i := u + 1
  have hbi : I.baseVar ≠ i := by dsimp [i, u]; omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, satSigmaB0, List.any_eq_true, List.mem_range, hm_eq, hm1]
  constructor
  · rintro ⟨hlen, uVal, hu, hpref, hit⟩
    have hu' : uVal ≤ mVal := Nat.lt_succ_iff.mp hu
    have hit' := (I.sat_iterNumForm_var u (Nat.le_refl u) (updateEnv zeroNumEnv u uVal) x y
      (by simpa only [updateEnv_same] using hu')).mp hit
    simp only [updateEnv_same] at hit'
    refine ⟨hlen, uVal, hu', fun k hk => ?_, hit'⟩
    simp only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hpref
    have hk' := hpref k (by simpa [hm_eq] using hk)
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv, hbi, ite_true, ite_false, pairStrEnv] at hk'
    by_cases hku : k < uVal
    · rw [decide_eq_true hku]
      rcases hk'.2 with hkF | hmem
      · rw [decide_eq_true hku] at hkF; cases hkF
      · exact hmem
    · rw [decide_eq_false hku]
      rcases hk'.1 with hmemF | hltT
      · exact hmemF
      · exact False.elim (hku hltT)
  · rintro ⟨hlen, uVal, hu, hpref, hit⟩
    refine ⟨hlen, uVal, Nat.lt_succ_of_le hu, ?_, ?_⟩
    · simp only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
        decide_eq_true_eq]
      intro k hk
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv, hbi, ite_true, ite_false, pairStrEnv]
      have hbk := hpref k hk
      by_cases hku : k < uVal
      · rw [decide_eq_true hku] at hbk; exact ⟨Or.inr hku, Or.inr hbk⟩
      · rw [decide_eq_false hku] at hbk; exact ⟨Or.inl hbk, Or.inl (decide_eq_false hku)⟩
    · exact (I.sat_iterNumForm_var u (Nat.le_refl u) (updateEnv zeroNumEnv u uVal) x y
        (by simpa only [updateEnv_same] using hu)).mpr
        (by simpa [updateEnv_same] using hit)

/-- `AC⁰` many-one reduction `I.toSearchProblem ≤_m I.paddedSearchProblem`. -/
def boundedIter_to_padded_reduces (I : BoundedIterInstance) :
    AC0ManyOneReduces I.toSearchProblem I.paddedSearchProblem :=
  let lv := I.mTerm.maxVar + 1
  { instMap := idStrFn 0
    instMap_str0 := rfl
    witMap :=
      { maxLen := I.mTerm
        lenVar := lv
        lenForm := .neg (.mem (.var lv) 1)
        bitVar := lv
        bitForm := .const true }
    witMap_str01 := by
      dsimp only [AC0StrFn.maxStrVar, sigmaB0MaxStrVar, numTermMaxStrVar]
      rw [I.mTerm_str0]; decide
    correct := fun x y' hy' => by
      have hy'' : I.paddedSearchProblem.Sol x y' = true := by simpa [idStrFn_eval] using hy'
      rcases (I.paddedSol_iff x y').mp hy'' with ⟨_, u, hu, hpref, hit⟩
      set mVal := I.mTerm.eval zeroNumEnv (pairStrEnv x [])
      have hm_eval : ∀ ρ, I.mTerm.eval ρ (pairStrEnv x y') = mVal := fun ρ =>
        numTerm_closed_eval_pair I.mTerm I.mTerm_str0 I.mTerm_closed ρ x y'
      let F : AC0StrFn :=
        { maxLen := I.mTerm, lenVar := lv, lenForm := .neg (.mem (.var lv) 1),
          bitVar := lv, bitForm := .const true }
      have hlen_eq : F.evalLen zeroNumEnv (pairStrEnv x y') = u := by
        dsimp only [AC0StrFn.evalLen]
        rw [hm_eval zeroNumEnv]; symm; rw [eq_firstSatFrom_iff]; simp only [Nat.zero_add]
        refine ⟨Nat.zero_le _, hu, ?_⟩
        by_cases hum : u < mVal
        · refine Or.inl ⟨by simp [F, satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hpref u hum], ?_⟩
          intro k _ hku
          have hkm : k < mVal := Nat.lt_trans hku hum
          simp [F, satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hpref k hkm, hku]
        · have heq : u = mVal := by omega
          subst heq
          refine Or.inr ⟨rfl, fun k _ hk => ?_⟩
          simp [F, satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hpref k hk, hk]
      have hF_eval : F.eval zeroNumEnv (pairStrEnv x y') = unaryWord u := by
        dsimp only [AC0StrFn.eval]
        rw [hlen_eq]
        apply List.ext_getElem (by simp [unaryWord_length]) fun i hi1 hi2 => by
          simp [F, satSigmaB0, unaryWord]
      change I.toSearchProblem.Sol x (F.eval zeroNumEnv (pairStrEnv x y')) = true
      rw [hF_eval, I.Sol_iff]
      exact ⟨u, hu, rfl, hit⟩ }

/-- `AC⁰` many-one reduction `I.paddedSearchProblem ≤_m I.toSearchProblem`. -/
def boundedIter_padded_to_orig_reduces (I : BoundedIterInstance) :
    AC0ManyOneReduces I.paddedSearchProblem I.toSearchProblem where
  instMap := idStrFn 0
  instMap_str0 := rfl
  witMap := idStrFn 1
  witMap_str01 := by decide
  correct := fun x y' hy' => by
    have hy'' : I.toSearchProblem.Sol x y' = true := by simpa [idStrFn_eval] using hy'
    rcases (I.Sol_iff x y').mp hy'' with ⟨u, hu, rfl, hit⟩
    have hid1 : (idStrFn 1).eval zeroNumEnv (pairStrEnv x (unaryWord u)) = unaryWord u := by
      simp [idStrFn_eval]
    rw [hid1, I.paddedSol_iff]
    refine ⟨by simpa [unaryWord_length] using hu, u, hu, fun i _ => ?_, hit⟩
    by_cases hiu : i < u
    · simp [OracleCircuit.lookup, unaryWord, hiu]
    · simp [OracleCircuit.lookup, unaryWord, hiu]

/-- Shared `V0CalcProof` helper lifting a `V0ExtProof` witness `∃ u ≤ m, P(u)` into a unary-padded
string witness `∃ Y ≤ m, ∃ u ≤ m, (∀ i < m, i ∈ Y ↔ i < u) ∧ P(u)` by taking the least `u`. -/
def v0Calc_least_to_padded_unary (P : NumTerm → SigmaB0Form) (m : NumTerm) (base u i : Nat)
    (hm0 : numTermMaxStrVar m = 0) (hm_lt : m.maxVar < base) (hbu : base ≤ u) (hui : u < i)
    (hP_str0 : ∀ t, sigmaB0MaxStrVar (P t) ≤ numTermMaxStrVar t)
    (hP_shape : ∀ (A : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm) (t₁ t₂ : NumTerm),
      (∀ y < base, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
      (∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) →
      SameArithShapeEnv A s₁ s₂ (P t₁) (P t₂))
    (hP_ge : ∀ x : Nat, base ≤ x → x ≤ (P (.var x)).maxVar)
    (hWit : V0ExtProof [] [.bEx u (.add m .one) (P (.var u))]) :
    V0CalcProof [] []
      [.bExStr 1 m (.bEx u (.add m .one)
        (.and (.bAll i m (.iff (.mem (.var i) 1) (.lt (.var i) (.var u)))) (P (.var u))))] := by
  let uComp := i + 1; let jComp := uComp + 1
  let paddedVer : SigmaB0Form :=
    .bEx u (.add m .one) (.and (.bAll i m (.iff (.mem (.var i) 1) (.lt (.var i) (.var u)))) (P (.var u)))
  let bitPred : SigmaB0Form :=
    .bEx uComp (.add m .one)
      (.and (.lt (.var i) (.var uComp)) (.and (P (.var uComp)) (.bAll jComp (.var uComp) (.neg (P (.var jComp))))))
  have h1_m : m.hasStrVar 1 = false := numTerm_hasStrVar_of_gt m (by rw [hm0]; omega)
  have h2_m : m.hasStrVar 2 = false := numTerm_hasStrVar_of_gt m (by rw [hm0]; omega)
  have hbit_str0 : sigmaB0MaxStrVar bitPred = 0 := by
    have h1 := hP_str0 (.var uComp); have h2 := hP_str0 (.var jComp)
    simp only [numTermMaxStrVar] at h1 h2
    simp only [bitPred, sigmaB0MaxStrVar, numTermMaxStrVar, hm0]; omega
  have h1_bit : bitPred.hasStrVar 1 = false := sigmaB0_hasStrVar_of_gt bitPred (by omega)
  have h2_bit : bitPred.hasStrVar 2 = false := sigmaB0_hasStrVar_of_gt bitPred (by omega)
  have hpad_str01 : sigmaB0MaxStrVar paddedVer ≤ 1 := by
    have hp := hP_str0 (.var u); simp only [numTermMaxStrVar] at hp
    simp only [paddedVer, sigmaB0MaxStrVar, SigmaB0Form.iff, SigmaB0Form.imp, numTermMaxStrVar, hm0]; omega
  have h1_pad : paddedVer.hasStrVar 2 = false := sigmaB0_hasStrVar_of_gt paddedVer (by omega)
  let defBody : SigmaB0Form := .bAll i m (.iff (.mem (.var i) 1) bitPred)
  let def2 : SigmaB0Form := .bAll i m (.iff (.mem (.var i) 2) bitPred)
  refine .cutSigmaB1 1 2 m defBody (fun _ h => by cases h) h2_m (fun _ h => by cases h)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      have hp2 : paddedVer.hasStrVar 2 = false := h1_pad
      dsimp only [paddedVer] at hp2
      simp only [SigmaB1Form.hasStrVar, h2_m, hp2]; rfl)
    (Or.inr (by
      dsimp [defBody]
      simp [SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, h2_m, h2_bit]))
    (soLiftSingleton [] [] [.bExStr 1 m paddedVer] (.comp 1 m bitPred i (by omega) h1_m h1_bit)) ?_
  have hren_def : sigmaB0RenameStr 1 2 defBody = def2 := by
    dsimp [defBody, def2]
    simp [SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr,
      numTermRenameStr_unused 1 2 m h1_m, sigmaB0RenameStr_unused 1 2 bitPred h1_bit]
  rw [hren_def]
  refine .exStrRename 1 2 m paddedVer List.mem_cons_self ?_
  have hpad_ren : sigmaB0RenameStr 1 2 paddedVer =
      .bEx u (.add m .one) (.and (.bAll i m (.iff (.mem (.var i) 2) (.lt (.var i) (.var u)))) (P (.var u))) := by
    have hi_ren : sigmaB0RenameStr 1 2 (P (.var u)) = P (.var u) :=
      sigmaB0RenameStr_unused 1 2 _
        (sigmaB0_hasStrVar_of_gt _ (Nat.lt_of_le_of_lt (hP_str0 (.var u)) (by simp [numTermMaxStrVar])))
    dsimp [paddedVer]
    simp [SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr,
      numTermRenameStr_unused 1 2 m h1_m, hi_ren]
  rw [hpad_ren]
  refine .ofV0Ext (Δ := [_]) ?_
  have hP_var : ∀ (X : Nat) (_hX : base ≤ X) (Y : Nat) (_hY : base ≤ Y),
      SameArithShapeEnv [] (updateEnv NumTerm.var X (.var Y)) NumTerm.var (P (.var X)) (P (.var Y)) :=
    fun X _ Y _ => hP_shape [] (updateEnv NumTerm.var X (.var Y)) NumTerm.var (.var X) (.var Y)
      (fun y _ _ _ _ => by simp [updateEnv, show y ≠ X by omega])
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
  have hP_j : ∀ (X : Nat) (_hX : base ≤ X) (Y : Nat) (_hY : base ≤ Y) (tj : NumTerm),
      SameArithShapeEnv [] (updateEnv (updateEnv NumTerm.var X (.var Y)) jComp tj) (updateEnv NumTerm.var jComp tj)
        (P (.var jComp)) (P (.var jComp)) := fun X _ Y _ tj =>
    hP_shape [] _ _ (.var jComp) (.var jComp)
      (fun y hy _ _ _ => by simp [updateEnv, show y ≠ X by omega, show y ≠ jComp by omega])
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])
  have hleast : V0ExtProof []
      [.bEx u (.add m .one) (.and (P (.var u)) (.bAll jComp (.var u) (.neg (P (.var jComp)))))] :=
    v0Cut1 (.bEx u (.add m .one) (P (.var u))) hWit
      (v0w_ (v0_least_bounded_sat P m base u jComp hm_lt hbu (by omega)
        (fun _ => True) trivial (fun _ _ => trivial) (fun _ _ => trivial)
        (fun A s₁ s₂ t₁ t₂ _ _ hb ht => hP_shape A s₁ s₂ t₁ t₂ hb ht) hP_ge))
  refine v0Cut1 _ (v0wL_ hleast) ?_
  refine v0BExElim u (.add m .one)
    (.and (P (.var u)) (.bAll jComp (.var u) (.neg (P (.var jComp)))))
    (fun u' => .and (P (.var u')) (.bAll jComp (.var u') (.neg (P (.var jComp)))))
    (fun u' hu' =>
      ⟨hP_var u hbu u' (by have := (Nat.max_lt.mp hu').2; dsimp [SigmaB0Form.maxVar] at this; omega),
       fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
       fun tj => hP_j u hbu u' (by have := (Nat.max_lt.mp hu').2; dsimp [SigmaB0Form.maxVar] at this; omega) tj⟩)
    fun u' hu' => ?_
  have hu'_gt : jComp < u' := by
    have := (Nat.max_lt.mp hu').2
    have : jComp ≤ (SigmaB0Form.and (P (.var u)) (.bAll jComp (.var u) (.neg (P (.var jComp))))).maxVar := by
      dsimp [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
    omega
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  have hshape_out : SameArithShapeEnv [] (updateEnv NumTerm.var u (.var u')) NumTerm.var
      (.and (.bAll i m (.iff (.mem (.var i) 2) (.lt (.var i) (.var u)))) (P (.var u)))
      (.and (.bAll i m (.iff (.mem (.var i) 2) (.lt (.var i) (.var u')))) (P (.var u'))) :=
    ⟨⟨fun ρ L _ => evalLen_congr_upto _ _ L m fun y hy => by simp [updateEnv, show y ≠ u by omega],
      fun _ => ⟨⟨⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]⟩,
        fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, show u ≠ i by omega, show u' ≠ i by omega]⟩,
       ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, show u ≠ i by omega, show u' ≠ i by omega],
        ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]⟩⟩⟩⟩,
     hP_var u hbu u' (by omega)⟩
  refine v0BExWit u (.add m .one) (.var u') _ _ hshape_out
    (v0wL_ (.ax (.lt (.var u') (.add m .one)))) (.andR _ _ ?_ (v0wL_ (.ax (P (.var u')))))
  refine v0BAllIntro i m (.iff (.mem (.var i) 2) (.lt (.var i) (.var u')))
    (fun k => .iff (.mem (.var k) 2) (.lt (.var k) (.var u')))
    (fun _ _ => ⟨⟨⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]⟩,
        fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, show u' ≠ i by omega]⟩,
       ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, show u' ≠ i by omega],
        ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]⟩⟩⟩)
    fun k hk => ?_
  have hk_gt : u' < k := by
    have := (Nat.max_lt.mp hk).2
    dsimp [SigmaB0Form.maxVar, SigmaB0Form.iff, SigmaB0Form.imp, NumTerm.maxVar] at this; omega
  have hk_ne_uComp : k ≠ uComp := by omega
  have hi_ne_uComp : i ≠ uComp := by omega
  let bitK : SigmaB0Form :=
    .bEx uComp (.add m .one) (.and (.lt (.var k) (.var uComp))
      (.and (P (.var uComp)) (.bAll jComp (.var uComp) (.neg (P (.var jComp))))))
  have hshape_bitK : SameArithShapeEnv [] (updateEnv NumTerm.var i (.var k)) NumTerm.var bitPred bitK :=
    ⟨fun ρ L _ => congrArg (· + 1) (evalLen_congr_upto _ _ L m fun y hy => by simp [updateEnv, show y ≠ i by omega]),
     fun tu => ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hi_ne_uComp, hk_ne_uComp],
       hP_shape [] (updateEnv (updateEnv NumTerm.var i (.var k)) uComp tu) (updateEnv NumTerm.var uComp tu)
         (.var uComp) (.var uComp) (fun y hy _ _ _ => by simp [updateEnv, show y ≠ i by omega, show y ≠ uComp by omega])
         (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]),
       fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
       fun tj => hP_shape [] (updateEnv (updateEnv (updateEnv NumTerm.var i (.var k)) uComp tu) jComp tj)
         (updateEnv (updateEnv NumTerm.var uComp tu) jComp tj) (.var jComp) (.var jComp)
         (fun y hy _ _ _ => by simp [updateEnv, show y ≠ i by omega, show y ≠ uComp by omega, show y ≠ jComp by omega])
         (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv])⟩⟩
  have huse_def : V0ExtProof [def2, .lt (.var k) m] [.iff (.mem (.var k) 2) bitK] :=
    v0BAllUse i m (.var k) (.iff (.mem (.var i) 2) bitPred) (.iff (.mem (.var k) 2) bitK)
      ⟨⟨⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]⟩, hshape_bitK⟩,
       ⟨hshape_bitK, ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]⟩⟩⟩
      (v0w_ (.ax (.lt (.var k) m))) (v0wL_ (.ax (.iff (.mem (.var k) 2) bitK)))
  refine v0Cut1 (.iff (.mem (.var k) 2) bitK) (v0wL_ huse_def) ?_
  have hfwd : V0ExtProof [bitK, .bAll jComp (.var u') (.neg (P (.var jComp))), P (.var u')]
      [.lt (.var k) (.var u')] :=
    v0BExElim uComp (.add m .one) _ (fun u'' => .and (.lt (.var k) (.var u''))
      (.and (P (.var u'')) (.bAll jComp (.var u'') (.neg (P (.var jComp))))))
      (fun u'' hu'' => by
        have hku'' : k < u'' := by
          have := (Nat.max_lt.mp (Nat.max_lt.mp hu'').2).1
          dsimp [SigmaB0Form.maxVar, NumTerm.maxVar] at this; omega
        exact ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hk_ne_uComp],
          hP_var uComp (by omega) u'' (by omega), fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
          fun tj => hP_j uComp (by omega) u'' (by omega) tj⟩)
      fun u'' _ => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
        (.cut (.lt (.var k) (.var u'))
          (.cut (.le (.var u') (.var k))
            (v0w_ (arithOrSplit (.lt (.var k) (.var u')) (.le (.var u') (.var k)) rfl rfl fun ρ L => by
              dsimp [satArithAtom, NumTerm.evalLen]; by_cases h : ρ k < ρ u'
              · exact Or.inl (decide_eq_true h)
              · exact Or.inr (decide_eq_true (by omega))))
            (v0Cut1 (.lt (.var u') (.var u''))
              (v0wL_ (arithImp2 (.le (.var u') (.var k)) (.lt (.var k) (.var u''))
                (.lt (.var u') (.var u'')) rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp [satArithAtom, NumTerm.evalLen] at h1 h2 ⊢
                  exact decide_eq_true (Nat.lt_of_le_of_lt (of_decide_eq_true h1) (of_decide_eq_true h2))))
              (by
                have hcon : V0ExtProof [.bAll jComp (.var u'') (.neg (P (.var jComp))),
                    .lt (.var u') (.var u''), P (.var u')] [] :=
                  v0BAllUse jComp (.var u'') (.var u') (.neg (P (.var jComp))) (.neg (P (.var u')))
                    (hP_var jComp (by omega) u' (by omega))
                    (v0w_ (.ax (.lt (.var u') (.var u'')))) (v0wL_ (.negL (P (.var u')) (.ax (P (.var u')))))
                exact v0w_ hcon)))
          (v0wL_ (.ax (.lt (.var k) (.var u'))))))))
  let bodyU (t : NumTerm) : SigmaB0Form :=
    .and (.lt (.var k) t) (.and (P t) (.bAll jComp t (.neg (P (.var jComp)))))
  have hbwd : V0ExtProof [.lt (.var k) (.var u'), .lt (.var u') (.add m .one), P (.var u'),
      .bAll jComp (.var u') (.neg (P (.var jComp)))] [bitK] :=
    v0BExWit uComp (.add m .one) (.var u') (bodyU (.var uComp)) (bodyU (.var u'))
      ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv, hk_ne_uComp],
       hP_var uComp (by omega) u' (by omega), fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv],
       fun tj => hP_j uComp (by omega) u' (by omega) tj⟩
      (v0wL_ (.ax (.lt (.var u') (.add m .one))))
      (.andR _ _ (v0wL_ (.ax (.lt (.var k) (.var u'))))
        (.andR _ _ (v0wL_ (.ax (P (.var u')))) (v0wL_ (.ax (.bAll jComp (.var u') (.neg (P (.var jComp))))))))
  refine v0AndL _ _ (.andR _ _ (v0ImpR _ _ ?_) (v0ImpR _ _ ?_))
  · have hmem2bit : V0ExtProof [.imp (.mem (.var k) 2) bitK, .mem (.var k) 2] [bitK] :=
      .orL (.neg (.mem (.var k) 2)) bitK (v0w_ (.negL (.mem (.var k) 2) (.ax (.mem (.var k) 2)))) (v0wL_ (.ax bitK))
    exact v0Cut1 bitK (v0wL_ hmem2bit) (v0wL_ hfwd)
  · have hbit2mem : V0ExtProof [.imp bitK (.mem (.var k) 2), bitK] [.mem (.var k) 2] :=
      .orL (.neg bitK) (.mem (.var k) 2) (v0w_ (.negL bitK (.ax bitK))) (v0wL_ (.ax (.mem (.var k) 2)))
    exact v0Cut1 bitK (v0wL_ hbwd) (v0wL_ hbit2mem)

/-- **Theorem (`V⁰ ⊢ Bounded-Domain ITER`, `V0CalcProof` form):** `V⁰` proves the existence
of a padded unary string solution `Y` of length `|Y| ≤ I.mTerm` satisfying `I.paddedVer`. -/
def v0Calc_proves_boundedIter (I : BoundedIterInstance) :
    V0CalcProof [] [] [.bExStr 1 I.mTerm I.paddedVer] :=
  v0Calc_least_to_padded_unary (fun t => I.iterNumForm t) I.mTerm I.baseVar I.baseVar (I.baseVar + 1)
    I.mTerm_str0 (by dsimp [BoundedIterInstance.baseVar]; omega) (le_refl _) (Nat.lt_succ_self _)
    (fun t => I.iterNumForm_str0 t) (fun A s₁ s₂ t₁ t₂ => sameArithShapeEnv_iterNumForm I A s₁ s₂ t₁ t₂)
    (fun x _ => by dsimp [BoundedIterInstance.iterNumForm, SigmaB0Form.maxVar, NumTerm.maxVar]; omega)
    (v0Ext_proves_boundedIter I)

end PNP.KNTSecondOrder

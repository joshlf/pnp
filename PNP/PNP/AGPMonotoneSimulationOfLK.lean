/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneSequentMLKCore
import PNP.BatcherMonotoneThresholdProofs
import PNP.MEFMonotoneThresholdCircuits

/-!
# Atserias–Galesi–Pudlák Monotone Simulations of Classical `LK` and `EF`

This module formalizes the two headline simulation theorems of Albert Atserias, Nicola Galesi,
and Pavel Pudlák (*J. Comput. System Sci.* 65(4):626–638, 2002,
`doi:10.1016/S0022-0000(02)00020-X`; preliminary *CCC 2001* / *ECCC* TR00-087):

1. **Berkowitz–AGP Slice Translation (`dualTrans` & `sliceTrans`):** for any Boolean input
   slice `k ∈ {0, ..., 2 ^ h}`, translates every `ClassicalForm` into a 100% monotone
   `MonoForm` by pushing negations to leaves via De Morgan polarity and replacing each negative
   literal `¬x_i` by the punctured threshold `TH_k(x_{-i})`. Proves exact semantic agreement
   (`eval_sliceTrans_on_slice`) on the `k`-th Hamming slice and exact identity on monotone
   formulas (`sliceTrans_toClassical`).
2. **Unified Slice Compilation (`mlk_dualTrans_both`, `lkDeriv_to_mlk_on_slice`):** given
   variable-level slice-complement derivations (`TH_k, pos(v), neg(v) ⊢ TH_{k+1}` and
   `TH_k ⊢ pos(v), neg(v), TH_{k+1}`), compiles any classical `LKDeriv` line-by-line into
   pure monotone `MLK` on slice `k` (`TH_k, T(Γ) ⊢ T(Δ), TH_{k+1}`).
3. **Quasi-Polynomial `MLK` Simulation of Classical `LK` (`lk_quasipoly_simulated_by_mlk`):**
   every classical `LKProof S.toClassical` of a monotone sequent `S` compiles into a pure
   negation-free `MLKProof S` with polynomial line count (`≤ 2 ^ 15 * (Sz + n + 2) ^ 5`) and
   quasi-polynomial symbol size (`≤ (Sz + n + 2) ^ (4 * Nat.log2 n + 34)`).
4. **Exact Polynomial `MEF` Simulation of Classical `EF` (`ef_poly_simulated_by_mef`):**
   combining the polynomial-size shared threshold circuits of `MEFMonotoneThresholdCircuits`
   with dual-rail monotone extension variables `(p_{k,j}, q_{k,j})` for every classical extension
   definition, compiles any classical `EFSeqProof S.toClassical` of a monotone sequent `S` into a
   pure negation-free `MEFProof S` of strictly polynomial symbol size
   (`≤ 2 ^ 20 * (Sz + n + 2) ^ 6`).
-/

namespace PNP.AGPMonotoneSimulation

open PNP.MonotoneSequentMLK
open PNP.BatcherMonotoneThreshold
open PNP.MEFMonotoneThreshold

/-! ## Section 1: Berkowitz–AGP Dual-Rail Polarity Translation (`dualTrans` & `sliceTrans`) -/

/-- Parameterized dual-rail monotone translation of a `ClassicalForm` under polarity `pol`:
`pol = true` translates `φ` positively (mapping `var v` to `posVar v`), while `pol = false`
translates `¬φ` positively via De Morgan laws (mapping `var v` to `negVar v`). -/
def dualTrans (posVar negVar : Nat → MonoForm) : Bool → ClassicalForm → MonoForm
  | true, .var v => posVar v
  | false, .var v => negVar v
  | true, .bot => .bot
  | false, .bot => .top
  | true, .top => .top
  | false, .top => .bot
  | pol, .neg φ => dualTrans posVar negVar (!pol) φ
  | true, .and φ ψ => .and (dualTrans posVar negVar true φ) (dualTrans posVar negVar true ψ)
  | false, .and φ ψ => .or (dualTrans posVar negVar false φ) (dualTrans posVar negVar false ψ)
  | true, .or φ ψ => .or (dualTrans posVar negVar true φ) (dualTrans posVar negVar true ψ)
  | false, .or φ ψ => .and (dualTrans posVar negVar false φ) (dualTrans posVar negVar false ψ)

/-- Positive dual-rail translation of a list of classical formulas. -/
def dualTransList (posVar negVar : Nat → MonoForm) (fs : List ClassicalForm) : List MonoForm :=
  fs.map (dualTrans posVar negVar true)

/-- Slice-guarded translation of a classical sequent `Γ ⊢ Δ` into the monotone sequent
`thK, T(Γ) ⊢ T(Δ), thK1`. -/
def sliceGuardSeq (posVar negVar : Nat → MonoForm) (thK thK1 : MonoForm)
    (S : ClassicalSequent) : MonoSequent :=
  ⟨thK :: dualTransList posVar negVar S.lhs,
   dualTransList posVar negVar S.rhs ++ [thK1]⟩

/-- Concrete Berkowitz–AGP `k`-slice translation for formula-only `MLK`: maps positive `x_v` to
`inputLeaf n v` and negative `¬x_v` to the punctured divide-and-conquer threshold
`divConqTHDel n h 0 v k`. -/
def sliceTrans (n h k : Nat) (pol : Bool) (φ : ClassicalForm) : MonoForm :=
  dualTrans (inputLeaf n) (fun v => divConqTHDel n h 0 v k) pol φ

/-- `dualTrans` agrees when `posVar` and `negVar` agree on all variables `< φ.maxVarSucc`. -/
theorem dualTrans_congr {p₁ n₁ p₂ n₂ : Nat → MonoForm} :
    ∀ (pol : Bool) (φ : ClassicalForm),
      (∀ v < φ.maxVarSucc, p₁ v = p₂ v ∧ n₁ v = n₂ v) →
      dualTrans p₁ n₁ pol φ = dualTrans p₂ n₂ pol φ
  | true, .var v, h => (h v (by simp [ClassicalForm.maxVarSucc])).1
  | false, .var v, h => (h v (by simp [ClassicalForm.maxVarSucc])).2
  | true, .bot, _ | false, .bot, _ | true, .top, _ | false, .top, _ => rfl
  | pol, .neg φ, h => by cases pol <;> exact dualTrans_congr _ φ h
  | true, .and φ ψ, h => by
      simp only [dualTrans]
      rw [dualTrans_congr true φ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
          dualTrans_congr true ψ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))]
  | false, .and φ ψ, h => by
      simp only [dualTrans]
      rw [dualTrans_congr false φ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
          dualTrans_congr false ψ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))]
  | true, .or φ ψ, h => by
      simp only [dualTrans]
      rw [dualTrans_congr true φ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
          dualTrans_congr true ψ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))]
  | false, .or φ ψ, h => by
      simp only [dualTrans]
      rw [dualTrans_congr false φ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
          dualTrans_congr false ψ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))]

/-- On any monotone formula `φ` whose variables satisfy `posVar v = .var v`, positive `dualTrans`
is the exact identity (`dualTrans posVar negVar true φ.toClassical = φ`). -/
theorem dualTrans_toClassical {posVar negVar : Nat → MonoForm} :
    ∀ (φ : MonoForm), (∀ v < φ.maxVarSucc, posVar v = .var v) →
      dualTrans posVar negVar true φ.toClassical = φ
  | .var v, h => h v (by simp [MonoForm.maxVarSucc])
  | .bot, _ | .top, _ => rfl
  | .and φ ψ, h => by
      simp only [MonoForm.toClassical, dualTrans]
      rw [dualTrans_toClassical φ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
          dualTrans_toClassical ψ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))]
  | .or φ ψ, h => by
      simp only [MonoForm.toClassical, dualTrans]
      rw [dualTrans_toClassical φ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
          dualTrans_toClassical ψ (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))]

/-- On any list of monotone formulas whose variables satisfy `posVar v = .var v`, `dualTransList`
is the exact identity. -/
theorem dualTransList_toClassical {posVar negVar : Nat → MonoForm} :
    ∀ (fs : List MonoForm), (∀ v < MonoForm.listMaxVarSucc fs, posVar v = .var v) →
      dualTransList posVar negVar (fs.map MonoForm.toClassical) = fs
  | [], _ => rfl
  | f :: rest, h => by
      dsimp only [dualTransList]
      rw [List.map_cons, List.map_cons]
      congr 1
      · exact dualTrans_toClassical f
          (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _)))
      · exact dualTransList_toClassical rest
          (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))

/-- Concrete specialization: `sliceTrans n h k true φ.toClassical = φ` whenever
`φ.maxVarSucc ≤ n`. -/
theorem sliceTrans_toClassical {n h k : Nat} {φ : MonoForm} (hφ : φ.maxVarSucc ≤ n) :
    sliceTrans n h k true φ.toClassical = φ :=
  dualTrans_toClassical φ fun v hv => by
    have hlt : v < n := Nat.lt_of_lt_of_le hv hφ
    simp [inputLeaf, hlt]

/-- Formula-size upper bound for `dualTrans`: if every leaf translation has size `≤ B` (`1 ≤ B`),
then `(dualTrans posVar negVar pol φ).size ≤ φ.size * B`. -/
theorem size_dualTrans_le {posVar negVar : Nat → MonoForm} {B : Nat} (hB : 1 ≤ B) :
    ∀ (pol : Bool) (φ : ClassicalForm),
      (∀ v < φ.maxVarSucc, (posVar v).size ≤ B ∧ (negVar v).size ≤ B) →
      (dualTrans posVar negVar pol φ).size ≤ φ.size * B
  | true, .var v, h => by
      simpa [dualTrans, ClassicalForm.size] using (h v (by simp [ClassicalForm.maxVarSucc])).1
  | false, .var v, h => by
      simpa [dualTrans, ClassicalForm.size] using (h v (by simp [ClassicalForm.maxVarSucc])).2
  | true, .bot, _ | false, .bot, _ | true, .top, _ | false, .top, _ => by
      simp [dualTrans, MonoForm.size, ClassicalForm.size, hB]
  | pol, .neg φ, h => by
      have ih := size_dualTrans_le hB (!pol) φ h
      simp only [dualTrans, ClassicalForm.size]
      have hmul : (φ.size + 1) * B = φ.size * B + B := by ring
      omega
  | true, .and φ ψ, h => by
      have ih1 := size_dualTrans_le hB true φ
        (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _)))
      have ih2 := size_dualTrans_le hB true ψ
        (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))
      simp only [dualTrans, MonoForm.size, ClassicalForm.size]
      have hmul : (φ.size + ψ.size + 1) * B = φ.size * B + ψ.size * B + B := by ring
      omega
  | false, .and φ ψ, h => by
      have ih1 := size_dualTrans_le hB false φ
        (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _)))
      have ih2 := size_dualTrans_le hB false ψ
        (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))
      simp only [dualTrans, MonoForm.size, ClassicalForm.size]
      have hmul : (φ.size + ψ.size + 1) * B = φ.size * B + ψ.size * B + B := by ring
      omega
  | true, .or φ ψ, h => by
      have ih1 := size_dualTrans_le hB true φ
        (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _)))
      have ih2 := size_dualTrans_le hB true ψ
        (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))
      simp only [dualTrans, MonoForm.size, ClassicalForm.size]
      have hmul : (φ.size + ψ.size + 1) * B = φ.size * B + ψ.size * B + B := by ring
      omega
  | false, .or φ ψ, h => by
      have ih1 := size_dualTrans_le hB false φ
        (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _)))
      have ih2 := size_dualTrans_le hB false ψ
        (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))
      simp only [dualTrans, MonoForm.size, ClassicalForm.size]
      have hmul : (φ.size + ψ.size + 1) * B = φ.size * B + ψ.size * B + B := by ring
      omega

/-- List-size upper bound for `dualTransList`. -/
theorem listSize_dualTransList_le {posVar negVar : Nat → MonoForm} {B : Nat} (hB : 1 ≤ B) :
    ∀ (fs : List ClassicalForm),
      (∀ v < ClassicalForm.listMaxVarSucc fs, (posVar v).size ≤ B ∧ (negVar v).size ≤ B) →
      MonoForm.listSize (dualTransList posVar negVar fs) ≤ ClassicalForm.listSize fs * B
  | [], _ => by simp [dualTransList, MonoForm.listSize, ClassicalForm.listSize]
  | f :: rest, h => by
      have hf := size_dualTrans_le hB true f
        (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _)))
      have hr := listSize_dualTransList_le hB rest
        (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))
      simp only [dualTransList, List.map_cons, MonoForm.listSize, ClassicalForm.listSize] at hr ⊢
      have hmul : (f.size + ClassicalForm.listSize rest) * B =
          f.size * B + ClassicalForm.listSize rest * B := by ring
      omega

/-- Variable upper bound for `dualTrans`. -/
theorem maxVarSucc_dualTrans_le {posVar negVar : Nat → MonoForm} {M : Nat} :
    ∀ (pol : Bool) (φ : ClassicalForm),
      (∀ v < φ.maxVarSucc, (posVar v).maxVarSucc ≤ M ∧ (negVar v).maxVarSucc ≤ M) →
      (dualTrans posVar negVar pol φ).maxVarSucc ≤ M
  | true, .var v, h => (h v (by simp [ClassicalForm.maxVarSucc])).1
  | false, .var v, h => (h v (by simp [ClassicalForm.maxVarSucc])).2
  | true, .bot, _ | false, .bot, _ | true, .top, _ | false, .top, _ => by
      simp [dualTrans, MonoForm.maxVarSucc]
  | pol, .neg φ, h => by cases pol <;> exact maxVarSucc_dualTrans_le _ φ h
  | true, .and φ ψ, h => Nat.max_le.mpr
      ⟨maxVarSucc_dualTrans_le true φ
          (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
       maxVarSucc_dualTrans_le true ψ
          (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))⟩
  | false, .and φ ψ, h => Nat.max_le.mpr
      ⟨maxVarSucc_dualTrans_le false φ
          (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
       maxVarSucc_dualTrans_le false ψ
          (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))⟩
  | true, .or φ ψ, h => Nat.max_le.mpr
      ⟨maxVarSucc_dualTrans_le true φ
          (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
       maxVarSucc_dualTrans_le true ψ
          (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))⟩
  | false, .or φ ψ, h => Nat.max_le.mpr
      ⟨maxVarSucc_dualTrans_le false φ
          (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _))),
       maxVarSucc_dualTrans_le false ψ
          (fun v hv => h v (Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)))⟩

/-- Helper: leaf weight agrees when two leaf functions agree on `[off, off + len)`. -/
private theorem leafWeight_congr {l₁ l₂ : Nat → MonoForm} {α : Nat → Bool} :
    ∀ (len off : Nat), (∀ i, off ≤ i → i < off + len → l₁ i = l₂ i) →
      leafWeight l₁ α off len = leafWeight l₂ α off len
  | 0, _, _ => rfl
  | len + 1, off, heq => by
      simp only [leafWeight]
      rw [leafWeight_congr len off (fun i hi1 hi2 => heq i hi1 (by omega)),
          heq (off + len) (by omega) (by omega)]

/-- Helper: puncturing index `idx ∈ [off, off + len)` subtracts
`(if (inputLeaf n idx).eval α then 1 else 0)` from `leafWeight (inputLeaf n) α off len`. -/
theorem leafWeight_puncturedLeaf (n idx : Nat) (α : Nat → Bool) :
    ∀ (len off : Nat), off ≤ idx → idx < off + len →
      leafWeight (puncturedLeaf n idx) α off len + (if (inputLeaf n idx).eval α then 1 else 0) =
        leafWeight (inputLeaf n) α off len
  | 0, _, _, h2 => by omega
  | len + 1, off, h1, h2 => by
      simp only [leafWeight]
      by_cases heq : off + len = idx
      · subst heq
        have hpref := leafWeight_congr (l₁ := puncturedLeaf n (off + len)) (l₂ := inputLeaf n)
          (α := α) len off (fun i _ hi2 => by
            have hne : i ≠ off + len := by omega
            simp [puncturedLeaf, hne])
        simp only [puncturedLeaf, ↓reduceIte, MonoForm.eval, Bool.false_eq_true, hpref]
        omega
      · have hne : off + len ≠ idx := heq
        have hpref := leafWeight_puncturedLeaf n idx α len off h1 (by omega)
        simp only [puncturedLeaf, hne, ↓reduceIte]
        omega

/-- **Exact `k`-Slice Semantic Agreement (`eval_sliceTrans_on_slice`):**
whenever `n ≤ 2 ^ h` and `α` lies on the exact `k`-th Hamming slice
(`leafWeight (inputLeaf n) α 0 (2 ^ h) = k`), `sliceTrans n h k pol φ` agrees identically with
`if pol then φ.eval α else !(φ.eval α)` for every `ClassicalForm φ` with `φ.maxVarSucc ≤ n`! -/
theorem eval_sliceTrans_on_slice {n h k : Nat} {α : Nat → Bool}
    (hnh : n ≤ 2 ^ h) (hslice : leafWeight (inputLeaf n) α 0 (2 ^ h) = k) :
    ∀ (pol : Bool) (φ : ClassicalForm), φ.maxVarSucc ≤ n →
      (sliceTrans n h k pol φ).eval α = if pol then φ.eval α else !(φ.eval α)
  | true, .var v, hv => by
      have hlt : v < n := by simpa [ClassicalForm.maxVarSucc] using hv
      simp [sliceTrans, dualTrans, inputLeaf, hlt, MonoForm.eval, ClassicalForm.eval]
  | false, .var v, hv => by
      have hlt : v < n := by simpa [ClassicalForm.maxVarSucc] using hv
      have hv_pow : v < 2 ^ h := Nat.lt_of_lt_of_le hlt hnh
      have hdel := leafWeight_puncturedLeaf n v α (2 ^ h) 0 (Nat.zero_le _) (by simpa using hv_pow)
      have hin : (inputLeaf n v).eval α = α v := by simp [inputLeaf, hlt, MonoForm.eval]
      rw [hin, hslice] at hdel
      simp only [sliceTrans, dualTrans, ClassicalForm.eval]
      cases hα : α v with
      | true =>
          rw [hα] at hdel
          simp only [↓reduceIte] at hdel
          have hlt_k : leafWeight (puncturedLeaf n v) α 0 (2 ^ h) < k := by omega
          have hev := eval_divConqTHOf_iff (puncturedLeaf n v) α h 0 k
          cases htv : (divConqTHDel n h 0 v k).eval α with
          | false => rfl
          | true =>
              have := hev.mp htv
              omega
      | false =>
          rw [hα] at hdel
          simp only [Bool.false_eq_true, ↓reduceIte] at hdel
          have hge_k : k ≤ leafWeight (puncturedLeaf n v) α 0 (2 ^ h) := by omega
          exact (eval_divConqTHOf_iff (puncturedLeaf n v) α h 0 k).mpr hge_k
  | true, .bot, _ | false, .bot, _ | true, .top, _ | false, .top, _ => rfl
  | pol, .neg φ, hφ => by
      have ih := eval_sliceTrans_on_slice hnh hslice (!pol) φ hφ
      cases pol <;> simp [sliceTrans, dualTrans, ClassicalForm.eval] at ih ⊢ <;> exact ih
  | true, .and φ ψ, hφ => by
      have h1 := eval_sliceTrans_on_slice hnh hslice true φ (Nat.le_trans (Nat.le_max_left _ _) hφ)
      have h2 := eval_sliceTrans_on_slice hnh hslice true ψ (Nat.le_trans (Nat.le_max_right _ _) hφ)
      simp [sliceTrans, dualTrans, MonoForm.eval, ClassicalForm.eval] at h1 h2 ⊢
      rw [h1, h2]
  | false, .and φ ψ, hφ => by
      have h1 := eval_sliceTrans_on_slice hnh hslice false φ (Nat.le_trans (Nat.le_max_left _ _) hφ)
      have h2 := eval_sliceTrans_on_slice hnh hslice false ψ (Nat.le_trans (Nat.le_max_right _ _) hφ)
      simp [sliceTrans, dualTrans, MonoForm.eval, ClassicalForm.eval] at h1 h2 ⊢
      rw [h1, h2]
  | true, .or φ ψ, hφ => by
      have h1 := eval_sliceTrans_on_slice hnh hslice true φ (Nat.le_trans (Nat.le_max_left _ _) hφ)
      have h2 := eval_sliceTrans_on_slice hnh hslice true ψ (Nat.le_trans (Nat.le_max_right _ _) hφ)
      simp [sliceTrans, dualTrans, MonoForm.eval, ClassicalForm.eval] at h1 h2 ⊢
      rw [h1, h2]
  | false, .or φ ψ, hφ => by
      have h1 := eval_sliceTrans_on_slice hnh hslice false φ (Nat.le_trans (Nat.le_max_left _ _) hφ)
      have h2 := eval_sliceTrans_on_slice hnh hslice false ψ (Nat.le_trans (Nat.le_max_right _ _) hφ)
      simp [sliceTrans, dualTrans, MonoForm.eval, ClassicalForm.eval] at h1 h2 ⊢
      rw [h1, h2]

/-! ## Section 2: Unified `MLK` Slice-Complement & Line-by-Line `LKDeriv` Compilation -/

/-- **Structural Slice-Complement Lemma (`mlk_dualTrans_both`):**
given variable-level slice-complement derivations (`thK, pos(v), neg(v) ⊢ thK1` and
`thK ⊢ pos(v), neg(v), thK1`) in `sVar` steps for all `v < m`, pure `MLK` derives BOTH
- `thK, dualTrans true φ, dualTrans false φ ⊢ thK1` (slice non-contradiction), and
- `thK ⊢ dualTrans true φ, dualTrans false φ, thK1` (slice excluded middle)
for every `ClassicalForm φ` with `φ.maxVarSucc ≤ m` in `≤ φ.size * (sVar + 10)` lines! -/
theorem mlk_dualTrans_both {hyps avail : List MonoSequent}
    {posVar negVar : Nat → MonoForm} {thK thK1 : MonoForm} {m B Wth w sVar : Nat}
    (hB : 1 ≤ B) (htK : thK.size ≤ Wth) (htK1 : thK1.size ≤ Wth)
    (hszVar : ∀ v < m, (posVar v).size ≤ B ∧ (negVar v).size ≤ B)
    (hExclVar : ∀ v < m, MLKDerives hyps avail w ⟨[thK, posVar v, negVar v], [thK1]⟩ sVar)
    (hLemVar : ∀ v < m, MLKDerives hyps avail w ⟨[thK], [posVar v, negVar v, thK1]⟩ sVar) :
    ∀ (φ : ClassicalForm), φ.maxVarSucc ≤ m → 2 * Wth + 2 * (φ.size * B) + 8 ≤ w →
      MLKDerives hyps avail w
        ⟨[thK, dualTrans posVar negVar true φ, dualTrans posVar negVar false φ], [thK1]⟩
        (φ.size * (sVar + 10)) ∧
      MLKDerives hyps avail w
        ⟨[thK], [dualTrans posVar negVar true φ, dualTrans posVar negVar false φ, thK1]⟩
        (φ.size * (sVar + 10))
  | .var v, hv, _ => by
      have hv_lt : v < m := by simpa [ClassicalForm.maxVarSucc] using hv
      exact ⟨(hExclVar v hv_lt).mono (Nat.le_refl _) (by simp [ClassicalForm.size]),
             (hLemVar v hv_lt).mono (Nat.le_refl _) (by simp [ClassicalForm.size])⟩
  | .bot, _, hw => by
      have hbot := MLKDerives.botL (hyps := hyps) (avail := avail) (w := w)
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have htop := MLKDerives.topR (hyps := hyps) (avail := avail) (w := w)
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have h1 := MLKDerives.struct (Γ' := [thK, .bot, .top]) (Δ' := [thK1]) hbot
        (fun x hx => by
          rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ h => nomatch h)
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, ClassicalForm.size] at hw ⊢
            omega)
      have h2 := MLKDerives.struct (Γ' := [thK]) (Δ' := [.bot, .top, thK1]) htop
        (fun _ h => nomatch h)
        (fun x hx => by
          rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, ClassicalForm.size] at hw ⊢
            omega)
      exact ⟨h1.mono (Nat.le_refl _) (by simp [ClassicalForm.size]),
             h2.mono (Nat.le_refl _) (by simp [ClassicalForm.size])⟩
  | .top, _, hw => by
      have hbot := MLKDerives.botL (hyps := hyps) (avail := avail) (w := w)
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have htop := MLKDerives.topR (hyps := hyps) (avail := avail) (w := w)
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have h1 := MLKDerives.struct (Γ' := [thK, .top, .bot]) (Δ' := [thK1]) hbot
        (fun x hx => by
          rw [List.mem_singleton.mp hx]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ h => nomatch h)
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, ClassicalForm.size] at hw ⊢
            omega)
      have h2 := MLKDerives.struct (Γ' := [thK]) (Δ' := [.top, .bot, thK1]) htop
        (fun _ h => nomatch h)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, ClassicalForm.size] at hw ⊢
            omega)
      exact ⟨h1.mono (Nat.le_refl _) (by simp [ClassicalForm.size]),
             h2.mono (Nat.le_refl _) (by simp [ClassicalForm.size])⟩
  | .neg ψ, hψ, hw => by
      have hszT : (dualTrans posVar negVar true ψ).size ≤ ψ.size * B :=
        size_dualTrans_le hB true ψ (fun v hv => hszVar v (Nat.lt_of_lt_of_le hv hψ))
      have hszF : (dualTrans posVar negVar false ψ).size ≤ ψ.size * B :=
        size_dualTrans_le hB false ψ (fun v hv => hszVar v (Nat.lt_of_lt_of_le hv hψ))
      have hw_sub : 2 * Wth + 2 * (ψ.size * B) + 8 ≤ w := by
        simp only [ClassicalForm.size] at hw
        have hmul : 2 * ((ψ.size + 1) * B) = 2 * (ψ.size * B) + 2 * B := by ring
        omega
      have ⟨ihE, ihL⟩ := mlk_dualTrans_both hB htK htK1 hszVar hExclVar hLemVar ψ hψ hw_sub
      have hE := MLKDerives.struct
        (Γ' := [thK, dualTrans posVar negVar false ψ, dualTrans posVar negVar true ψ])
        (Δ' := [thK1]) ihE
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx => hx)
        (by simp only [MonoSequent.size, MonoForm.listSize]; omega)
      have hL := MLKDerives.struct (Γ' := [thK])
        (Δ' := [dualTrans posVar negVar false ψ, dualTrans posVar negVar true ψ, thK1]) ihL
        (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by simp only [MonoSequent.size, MonoForm.listSize]; omega)
      refine ⟨hE.mono (Nat.le_refl _) ?_, hL.mono (Nat.le_refl _) ?_⟩
      · simp only [ClassicalForm.size]
        have : (ψ.size + 1) * (sVar + 10) = ψ.size * (sVar + 10) + (sVar + 10) := by ring
        omega
      · simp only [ClassicalForm.size]
        have : (ψ.size + 1) * (sVar + 10) = ψ.size * (sVar + 10) + (sVar + 10) := by ring
        omega
  | .and ψ₁ ψ₂, hφ, hw => by
      have h1 : ψ₁.maxVarSucc ≤ m := Nat.le_trans (Nat.le_max_left _ _) hφ
      have h2 : ψ₂.maxVarSucc ≤ m := Nat.le_trans (Nat.le_max_right _ _) hφ
      have hT1 := size_dualTrans_le hB true ψ₁ (fun v hv => hszVar v (Nat.lt_of_lt_of_le hv h1))
      have hF1 := size_dualTrans_le hB false ψ₁ (fun v hv => hszVar v (Nat.lt_of_lt_of_le hv h1))
      have hT2 := size_dualTrans_le hB true ψ₂ (fun v hv => hszVar v (Nat.lt_of_lt_of_le hv h2))
      have hF2 := size_dualTrans_le hB false ψ₂ (fun v hv => hszVar v (Nat.lt_of_lt_of_le hv h2))
      have hmul_tot : 2 * ((ψ₁.size + ψ₂.size + 1) * B) =
          2 * (ψ₁.size * B) + 2 * (ψ₂.size * B) + 2 * B := by ring
      simp only [ClassicalForm.size] at hw
      have ⟨ihE1, ihL1⟩ := mlk_dualTrans_both hB htK htK1 hszVar hExclVar hLemVar ψ₁ h1 (by omega)
      have ⟨ihE2, ihL2⟩ := mlk_dualTrans_both hB htK htK1 hszVar hExclVar hLemVar ψ₂ h2 (by omega)
      set T1 := dualTrans posVar negVar true ψ₁
      set F1 := dualTrans posVar negVar false ψ₁
      set T2 := dualTrans posVar negVar true ψ₂
      set F2 := dualTrans posVar negVar false ψ₂
      -- Excl: `thK, T1 ∧ T2, F1 ∨ F2 ⊢ thK1`
      have hE1_p := MLKDerives.struct (Γ' := [T1, thK, F1]) (Δ' := [thK1]) ihE1
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun x hx => hx) (by simp only [MonoSequent.size, MonoForm.listSize]; omega)
      have hE1_a := MLKDerives.andL1 (ψ := T2) hE1_p
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hE1_s := MLKDerives.struct (Γ' := [F1, thK, T1.and T2]) (Δ' := [thK1]) hE1_a
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_self)
        (fun x hx => hx) (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hE2_p := MLKDerives.struct (Γ' := [T2, thK, F2]) (Δ' := [thK1]) ihE2
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun x hx => hx) (by simp only [MonoSequent.size, MonoForm.listSize]; omega)
      have hE2_a := MLKDerives.andL2 (φ := T1) hE2_p
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hE2_s := MLKDerives.struct (Γ' := [F2, thK, T1.and T2]) (Δ' := [thK1]) hE2_a
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_self)
        (fun x hx => hx) (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hE_or := MLKDerives.orL hE1_s hE2_s
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hE := MLKDerives.struct (Γ' := [thK, T1.and T2, F1.or F2]) (Δ' := [thK1]) hE_or
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx => hx) (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      -- Lem: `thK ⊢ T1 ∧ T2, F1 ∨ F2, thK1`
      have hL1_p := MLKDerives.struct (Γ' := [thK]) (Δ' := [F1, T1, thK1]) ihL1 (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by simp only [MonoSequent.size, MonoForm.listSize]; omega)
      have hL1_o := MLKDerives.orR1 (ψ := F2) hL1_p
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hL1_s := MLKDerives.struct (Γ' := [thK]) (Δ' := [T1, F1.or F2, thK1]) hL1_o
        (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hL2_p := MLKDerives.struct (Γ' := [thK]) (Δ' := [F2, T2, thK1]) ihL2 (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by simp only [MonoSequent.size, MonoForm.listSize]; omega)
      have hL2_o := MLKDerives.orR2 (φ := F1) hL2_p
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hL2_s := MLKDerives.struct (Γ' := [thK]) (Δ' := [T2, F1.or F2, thK1]) hL2_o
        (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hL := MLKDerives.andR hL1_s hL2_s
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hstep : (ψ₁.size + ψ₂.size + 1) * (sVar + 10) =
          ψ₁.size * (sVar + 10) + ψ₂.size * (sVar + 10) + (sVar + 10) := by ring
      refine ⟨hE.mono (Nat.le_refl _) (by simp only [ClassicalForm.size]; omega),
              hL.mono (Nat.le_refl _) (by simp only [ClassicalForm.size]; omega)⟩
  | .or ψ₁ ψ₂, hφ, hw => by
      have h1 : ψ₁.maxVarSucc ≤ m := Nat.le_trans (Nat.le_max_left _ _) hφ
      have h2 : ψ₂.maxVarSucc ≤ m := Nat.le_trans (Nat.le_max_right _ _) hφ
      have hT1 := size_dualTrans_le hB true ψ₁ (fun v hv => hszVar v (Nat.lt_of_lt_of_le hv h1))
      have hF1 := size_dualTrans_le hB false ψ₁ (fun v hv => hszVar v (Nat.lt_of_lt_of_le hv h1))
      have hT2 := size_dualTrans_le hB true ψ₂ (fun v hv => hszVar v (Nat.lt_of_lt_of_le hv h2))
      have hF2 := size_dualTrans_le hB false ψ₂ (fun v hv => hszVar v (Nat.lt_of_lt_of_le hv h2))
      have hmul_tot : 2 * ((ψ₁.size + ψ₂.size + 1) * B) =
          2 * (ψ₁.size * B) + 2 * (ψ₂.size * B) + 2 * B := by ring
      simp only [ClassicalForm.size] at hw
      have ⟨ihE1, ihL1⟩ := mlk_dualTrans_both hB htK htK1 hszVar hExclVar hLemVar ψ₁ h1 (by omega)
      have ⟨ihE2, ihL2⟩ := mlk_dualTrans_both hB htK htK1 hszVar hExclVar hLemVar ψ₂ h2 (by omega)
      set T1 := dualTrans posVar negVar true ψ₁
      set F1 := dualTrans posVar negVar false ψ₁
      set T2 := dualTrans posVar negVar true ψ₂
      set F2 := dualTrans posVar negVar false ψ₂
      -- Excl: `thK, T1 ∨ T2, F1 ∧ F2 ⊢ thK1`
      have hE1_p := MLKDerives.struct (Γ' := [F1, thK, T1]) (Δ' := [thK1]) ihE1
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_self)
        (fun x hx => hx) (by simp only [MonoSequent.size, MonoForm.listSize]; omega)
      have hE1_a := MLKDerives.andL1 (ψ := F2) hE1_p
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hE1_s := MLKDerives.struct (Γ' := [T1, thK, F1.and F2]) (Δ' := [thK1]) hE1_a
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_self)
        (fun x hx => hx) (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hE2_p := MLKDerives.struct (Γ' := [F2, thK, T2]) (Δ' := [thK1]) ihE2
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_self)
        (fun x hx => hx) (by simp only [MonoSequent.size, MonoForm.listSize]; omega)
      have hE2_a := MLKDerives.andL2 (φ := F1) hE2_p
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hE2_s := MLKDerives.struct (Γ' := [T2, thK, F1.and F2]) (Δ' := [thK1]) hE2_a
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_self)
        (fun x hx => hx) (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hE_or := MLKDerives.orL hE1_s hE2_s
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hE := MLKDerives.struct (Γ' := [thK, T1.or T2, F1.and F2]) (Δ' := [thK1]) hE_or
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun x hx => hx) (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      -- Lem: `thK ⊢ T1 ∨ T2, F1 ∧ F2, thK1`
      have hL1_o := MLKDerives.orR1 (ψ := T2) ihL1
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hL1_s := MLKDerives.struct (Γ' := [thK]) (Δ' := [F1, T1.or T2, thK1]) hL1_o
        (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hL2_o := MLKDerives.orR2 (φ := T1) ihL2
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hL2_s := MLKDerives.struct (Γ' := [thK]) (Δ' := [F2, T1.or T2, thK1]) hL2_o
        (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hL_a := MLKDerives.andR hL1_s hL2_s
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hL := MLKDerives.struct (Γ' := [thK]) (Δ' := [T1.or T2, F1.and F2, thK1]) hL_a
        (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      have hstep : (ψ₁.size + ψ₂.size + 1) * (sVar + 10) =
          ψ₁.size * (sVar + 10) + ψ₂.size * (sVar + 10) + (sVar + 10) := by ring
      refine ⟨hE.mono (Nat.le_refl _) (by simp only [ClassicalForm.size]; omega),
              hL.mono (Nat.le_refl _) (by simp only [ClassicalForm.size]; omega)⟩

/-- Helper: every sequent in `lkRun [] π.steps` has size `≤ π.symbolSize`. -/
theorem lkDeriv_mem_size_le {lhyps : List ClassicalSequent} {target : ClassicalSequent}
    (π : LKDeriv lhyps target) :
    ∀ S ∈ lkRun [] π.steps, S.size ≤ π.symbolSize := by
  have hfold : ∀ (ls : List ClassicalSequent) (init : Nat),
      ∀ S ∈ ls, S.size ≤ ls.foldl (fun acc Q => acc + Q.size) init := by
    intro ls
    induction ls with
    | nil => intro _ _ h; cases h
    | cons Q rest ih =>
        intro init S hS
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hS with rfl | hmem
        · have hmono : ∀ (xs : List ClassicalSequent) (a : Nat),
              a ≤ xs.foldl (fun acc R => acc + R.size) a := by
            intro xs
            induction xs with
            | nil => intro a; exact Nat.le_refl a
            | cons R rs ihr =>
                intro a; simp only [List.foldl_cons]
                exact Nat.le_trans (Nat.le_add_right a R.size) (ihr _)
          exact Nat.le_trans (Nat.le_add_left S.size init) (hmono rest (init + S.size))
        · exact ih (init + Q.size) S hmem
  exact fun S hS => Nat.le_trans (hfold (lkRun [] π.steps) 0 S hS) (Nat.le_succ _)

/-- Helper: every sequent in `lkRun [] π.steps` has `maxVarSucc ≤ π.maxVarSucc`. -/
theorem lkDeriv_mem_maxVarSucc_le {lhyps : List ClassicalSequent} {target : ClassicalSequent}
    (π : LKDeriv lhyps target) :
    ∀ S ∈ lkRun [] π.steps, S.maxVarSucc ≤ π.maxVarSucc := by
  have hfold : ∀ (ls : List ClassicalSequent) (init : Nat),
      ∀ S ∈ ls, S.maxVarSucc ≤ ls.foldl (fun acc Q => max acc Q.maxVarSucc) init := by
    intro ls
    induction ls with
    | nil => intro _ _ h; cases h
    | cons Q rest ih =>
        intro init S hS
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hS with rfl | hmem
        · have hmono : ∀ (xs : List ClassicalSequent) (a : Nat),
              a ≤ xs.foldl (fun acc R => max acc R.maxVarSucc) a := by
            intro xs
            induction xs with
            | nil => intro a; exact Nat.le_refl a
            | cons R rs ihr =>
                intro a; simp only [List.foldl_cons]
                exact Nat.le_trans (Nat.le_max_left a R.maxVarSucc) (ihr _)
          exact Nat.le_trans (Nat.le_max_right init S.maxVarSucc) (hmono rest _)
        · exact ih (max init Q.maxVarSucc) S hmem
  exact hfold (lkRun [] π.steps) 0

/-- Helper: `π.lineCount ≤ π.symbolSize` since every `ClassicalSequent` has size `≥ 1`. -/
theorem lkDeriv_lineCount_le_symbolSize {lhyps : List ClassicalSequent} {target : ClassicalSequent}
    (π : LKDeriv lhyps target) : π.lineCount ≤ π.symbolSize := by
  have hfold : ∀ (ls : List ClassicalSequent) (init : Nat),
      init + ls.length ≤ ls.foldl (fun acc Q => acc + Q.size) init := by
    intro ls
    induction ls with
    | nil => intro init; simp
    | cons Q rest ih =>
        intro init
        simp only [List.foldl_cons, List.length_cons]
        have hQ : 1 ≤ Q.size := by simp [ClassicalSequent.size]
        have hrec := ih (init + Q.size)
        omega
  have h := hfold (lkRun [] π.steps) 0
  simp only [Nat.zero_add, lkRun_length, List.length_nil] at h
  exact Nat.le_trans h (Nat.le_succ _)

/-- Helper: translate one valid `LKStep` into `MLKDerives` on slice `(thK, thK1)`, assuming all
translated previous sequents are already in `avail`. -/
private theorem lkStep_to_mlk_on_slice {lhyps prev : List ClassicalSequent}
    {hyps avail : List MonoSequent}
    {posVar negVar : Nat → MonoForm} {thK thK1 : MonoForm} {m B Wth Smax w sHyp sVar : Nat}
    (hB : 1 ≤ B) (htK : thK.size ≤ Wth) (htK1 : thK1.size ≤ Wth)
    (hszVar : ∀ v < m, (posVar v).size ≤ B ∧ (negVar v).size ≤ B)
    (hExclVar : ∀ v < m, MLKDerives hyps avail w ⟨[thK, posVar v, negVar v], [thK1]⟩ sVar)
    (hLemVar : ∀ v < m, MLKDerives hyps avail w ⟨[thK], [posVar v, negVar v, thK1]⟩ sVar)
    (hHyps : ∀ H ∈ lhyps,
      MLKDerives hyps avail w (sliceGuardSeq posVar negVar thK thK1 H) sHyp)
    (hprev_avail : ∀ Q ∈ prev, sliceGuardSeq posVar negVar thK thK1 Q ∈ avail)
    (hprev_bnd : ∀ Q ∈ prev, Q.maxVarSucc ≤ m ∧ Q.size ≤ Smax)
    (s : LKStep) (hvalid : s.isValid lhyps prev = true)
    (hs_m : s.sequent.maxVarSucc ≤ m) (hs_sz : s.sequent.size ≤ Smax)
    (hw : 2 * Wth + 4 * (Smax * B) + 16 ≤ w) :
    MLKDerives hyps avail w (sliceGuardSeq posVar negVar thK thK1 s.sequent)
      (sHyp + Smax * (sVar + 10) + 10) := by
  have hlistSz : ∀ (fs : List ClassicalForm),
      ClassicalForm.listMaxVarSucc fs ≤ m →
      MonoForm.listSize (dualTransList posVar negVar fs) ≤ ClassicalForm.listSize fs * B :=
    fun fs hfs => listSize_dualTransList_le hB fs (fun v hv => hszVar v (Nat.lt_of_lt_of_le hv hfs))
  have hformSz : ∀ (pol : Bool) (φ : ClassicalForm),
      φ.maxVarSucc ≤ m → (dualTrans posVar negVar pol φ).size ≤ φ.size * B :=
    fun pol φ hφ => size_dualTrans_le hB pol φ (fun v hv => hszVar v (Nat.lt_of_lt_of_le hv hφ))
  have hseqSz : ∀ (Q : ClassicalSequent),
      Q.maxVarSucc ≤ m → Q.size ≤ Smax →
      (sliceGuardSeq posVar negVar thK thK1 Q).size ≤ 2 * Wth + Smax * B + 4 := by
    intro Q hQm hQsz
    have hL := hlistSz Q.lhs (Nat.le_trans (Nat.le_max_left _ _) hQm)
    have hR := hlistSz Q.rhs (Nat.le_trans (Nat.le_max_right _ _) hQm)
    simp only [sliceGuardSeq, MonoSequent.size, MonoForm.listSize, MonoForm.listSize_append]
    simp only [ClassicalSequent.size] at hQsz
    have hmul : (ClassicalForm.listSize Q.lhs + ClassicalForm.listSize Q.rhs) * B =
        ClassicalForm.listSize Q.lhs * B + ClassicalForm.listSize Q.rhs * B := by ring
    have hle : (ClassicalForm.listSize Q.lhs + ClassicalForm.listSize Q.rhs) * B ≤ Smax * B :=
      Nat.mul_le_mul_right B (by omega)
    omega
  cases s with
  | hyp H =>
      have hm : H ∈ lhyps := of_decide_eq_true hvalid
      exact (hHyps H hm).mono (Nat.le_refl _) (by omega)
  | ax φ =>
      have hφm : φ.maxVarSucc ≤ m := by
        simpa [LKStep.sequent, ClassicalSequent.maxVarSucc, ClassicalForm.listMaxVarSucc] using hs_m
      have hφsz : φ.size ≤ Smax := by
        simp only [LKStep.sequent, ClassicalSequent.size, ClassicalForm.listSize] at hs_sz; omega
      have hT := hformSz true φ hφm
      have hax := MLKDerives.ax (hyps := hyps) (avail := avail) (w := w)
        (dualTrans posVar negVar true φ) (by
          simp only [MonoSequent.size, MonoForm.listSize]
          have : φ.size * B ≤ Smax * B := Nat.mul_le_mul_right B hφsz
          omega)
      have hst := MLKDerives.struct (Γ' := [thK, dualTrans posVar negVar true φ])
        (Δ' := [dualTrans posVar negVar true φ, thK1]) hax
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simp only [MonoSequent.size, MonoForm.listSize]
            have : φ.size * B ≤ Smax * B := Nat.mul_le_mul_right B hφsz
            omega)
      exact hst.mono (Nat.le_refl _) (by omega)
  | botL =>
      have hbot := MLKDerives.botL (hyps := hyps) (avail := avail) (w := w)
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      exact (MLKDerives.struct (Γ' := [thK, .bot]) (Δ' := [thK1]) hbot
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ h => nomatch h)
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)).mono
        (Nat.le_refl _) (by omega)
  | topR =>
      have htop := MLKDerives.topR (hyps := hyps) (avail := avail) (w := w)
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
      exact (MLKDerives.struct (Γ' := [thK]) (Δ' := [.top, thK1]) htop
        (fun _ h => nomatch h)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)).mono
        (Nat.le_refl _) (by omega)
  | struct i Γ' Δ' =>
      dsimp only [LKStep.isValid] at hvalid
      cases hi : prev[i]? with
      | none => rw [hi] at hvalid; cases hvalid
      | some Q =>
          rw [hi, Bool.and_eq_true] at hvalid
          have hQmem : Q ∈ prev := List.mem_of_getElem? hi
          have hQav : sliceGuardSeq posVar negVar thK thK1 Q ∈ avail := hprev_avail Q hQmem
          have hsubL := (listSubset_eq_true_iff Q.lhs Γ').mp hvalid.1
          have hsubR := (listSubset_eq_true_iff Q.rhs Δ').mp hvalid.2
          have hst := MLKDerives.struct
            (Γ' := thK :: dualTransList posVar negVar Γ')
            (Δ' := dualTransList posVar negVar Δ' ++ [thK1])
            (MLKDerives.of_mem (hyps := hyps) (w := w) hQav)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self
              · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx'
                exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hsubL f hf)))
            (fun x hx => by
              rcases List.mem_append.mp hx with hxL | hxR
              · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hxL
                exact List.mem_append_left _ (List.mem_map_of_mem (hsubR f hf))
              · exact List.mem_append_right _ hxR)
            (by have := hseqSz ⟨Γ', Δ'⟩ hs_m hs_sz; exact Nat.le_trans this (by omega))
          exact hst.mono (Nat.le_refl _) (by omega)
  | andL1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hvalid
      have hQav := hprev_avail _ (List.mem_of_getElem? hi)
      have hQb := hprev_bnd _ (List.mem_of_getElem? hi)
      have hQsz := hseqSz ⟨φ :: Γ, Δ⟩ hQb.1 hQb.2
      have hSsz := hseqSz ⟨φ.and ψ :: Γ, Δ⟩ hs_m hs_sz
      have h1 := MLKDerives.struct
        (Γ' := dualTrans posVar negVar true φ :: thK :: dualTransList posVar negVar Γ)
        (Δ' := dualTransList posVar negVar Δ ++ [thK1])
        (MLKDerives.of_mem (hyps := hyps) (w := w) hQav)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2))
        (fun x hx => hx)
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, MonoSequent.size,
              MonoForm.listSize] at hQsz ⊢; omega)
      have h2 := MLKDerives.andL1 (ψ := dualTrans posVar negVar true ψ) h1
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, dualTrans, MonoSequent.size,
              MonoForm.listSize, MonoForm.size] at hSsz ⊢; omega)
      have h3 := MLKDerives.struct
        (Γ' := thK :: (dualTrans posVar negVar true φ).and (dualTrans posVar negVar true ψ) ::
          dualTransList posVar negVar Γ)
        (Δ' := dualTransList posVar negVar Δ ++ [thK1]) h2
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2))
        (fun x hx => hx)
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, dualTrans, MonoSequent.size,
              MonoForm.listSize, MonoForm.size] at hSsz ⊢; omega)
      exact h3.mono (Nat.le_refl _) (by omega)
  | andL2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨ψ :: Γ, Δ⟩ := of_decide_eq_true hvalid
      have hQav := hprev_avail _ (List.mem_of_getElem? hi)
      have hQb := hprev_bnd _ (List.mem_of_getElem? hi)
      have hQsz := hseqSz ⟨ψ :: Γ, Δ⟩ hQb.1 hQb.2
      have hSsz := hseqSz ⟨φ.and ψ :: Γ, Δ⟩ hs_m hs_sz
      have h1 := MLKDerives.struct
        (Γ' := dualTrans posVar negVar true ψ :: thK :: dualTransList posVar negVar Γ)
        (Δ' := dualTransList posVar negVar Δ ++ [thK1])
        (MLKDerives.of_mem (hyps := hyps) (w := w) hQav)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2))
        (fun x hx => hx)
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, MonoSequent.size,
              MonoForm.listSize] at hQsz ⊢; omega)
      have h2 := MLKDerives.andL2 (φ := dualTrans posVar negVar true φ) h1
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, dualTrans, MonoSequent.size,
              MonoForm.listSize, MonoForm.size] at hSsz ⊢; omega)
      have h3 := MLKDerives.struct
        (Γ' := thK :: (dualTrans posVar negVar true φ).and (dualTrans posVar negVar true ψ) ::
          dualTransList posVar negVar Γ)
        (Δ' := dualTransList posVar negVar Δ ++ [thK1]) h2
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2))
        (fun x hx => hx)
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, dualTrans, MonoSequent.size,
              MonoForm.listSize, MonoForm.size] at hSsz ⊢; omega)
      exact h3.mono (Nat.le_refl _) (by omega)
  | andR i j φ ψ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      have h1av := hprev_avail _ (List.mem_of_getElem? hvalid.1)
      have h2av := hprev_avail _ (List.mem_of_getElem? hvalid.2)
      have hSsz := hseqSz ⟨Γ, φ.and ψ :: Δ⟩ hs_m hs_sz
      have hand := MLKDerives.andR
        (MLKDerives.of_mem (hyps := hyps) (w := w) h1av)
        (MLKDerives.of_mem (hyps := hyps) (w := w) h2av)
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, dualTrans, List.cons_append,
              List.append_eq, MonoSequent.size, MonoForm.listSize, MonoForm.listSize_append,
              MonoForm.size] at hSsz ⊢
            omega)
      exact hand.mono (Nat.le_refl _) (by omega)
  | orL i j φ ψ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      have h1av := hprev_avail _ (List.mem_of_getElem? hvalid.1)
      have h2av := hprev_avail _ (List.mem_of_getElem? hvalid.2)
      have h1b := hprev_bnd _ (List.mem_of_getElem? hvalid.1)
      have h2b := hprev_bnd _ (List.mem_of_getElem? hvalid.2)
      have h1sz := hseqSz ⟨φ :: Γ, Δ⟩ h1b.1 h1b.2
      have h2sz := hseqSz ⟨ψ :: Γ, Δ⟩ h2b.1 h2b.2
      have hSsz := hseqSz ⟨φ.or ψ :: Γ, Δ⟩ hs_m hs_sz
      have h1 := MLKDerives.struct
        (Γ' := dualTrans posVar negVar true φ :: thK :: dualTransList posVar negVar Γ)
        (Δ' := dualTransList posVar negVar Δ ++ [thK1])
        (MLKDerives.of_mem (hyps := hyps) (w := w) h1av)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2))
        (fun x hx => hx)
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, MonoSequent.size,
              MonoForm.listSize] at h1sz ⊢; omega)
      have h2 := MLKDerives.struct
        (Γ' := dualTrans posVar negVar true ψ :: thK :: dualTransList posVar negVar Γ)
        (Δ' := dualTransList posVar negVar Δ ++ [thK1])
        (MLKDerives.of_mem (hyps := hyps) (w := w) h2av)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2))
        (fun x hx => hx)
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, MonoSequent.size,
              MonoForm.listSize] at h2sz ⊢; omega)
      have hor := MLKDerives.orL h1 h2
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, dualTrans, MonoSequent.size,
              MonoForm.listSize, MonoForm.size] at hSsz ⊢; omega)
      have h3 := MLKDerives.struct
        (Γ' := thK :: (dualTrans posVar negVar true φ).or (dualTrans posVar negVar true ψ) ::
          dualTransList posVar negVar Γ)
        (Δ' := dualTransList posVar negVar Δ ++ [thK1]) hor
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2))
        (fun x hx => hx)
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, dualTrans, MonoSequent.size,
              MonoForm.listSize, MonoForm.size] at hSsz ⊢; omega)
      exact h3.mono (Nat.le_refl _) (by omega)
  | orR1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hvalid
      have hQav := hprev_avail _ (List.mem_of_getElem? hi)
      have hSsz := hseqSz ⟨Γ, φ.or ψ :: Δ⟩ hs_m hs_sz
      exact (MLKDerives.orR1 (ψ := dualTrans posVar negVar true ψ)
        (MLKDerives.of_mem (hyps := hyps) (w := w) hQav)
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, dualTrans, List.cons_append,
              List.append_eq, MonoSequent.size, MonoForm.listSize, MonoForm.listSize_append,
              MonoForm.size] at hSsz ⊢
            omega)).mono
        (Nat.le_refl _) (by omega)
  | orR2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, ψ :: Δ⟩ := of_decide_eq_true hvalid
      have hQav := hprev_avail _ (List.mem_of_getElem? hi)
      have hSsz := hseqSz ⟨Γ, φ.or ψ :: Δ⟩ hs_m hs_sz
      exact (MLKDerives.orR2 (φ := dualTrans posVar negVar true φ)
        (MLKDerives.of_mem (hyps := hyps) (w := w) hQav)
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, dualTrans, List.cons_append,
              List.append_eq, MonoSequent.size, MonoForm.listSize, MonoForm.listSize_append,
              MonoForm.size] at hSsz ⊢
            omega)).mono
        (Nat.le_refl _) (by omega)
  | negL i φ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hvalid
      have hQav := hprev_avail _ (List.mem_of_getElem? hi)
      have hQb := hprev_bnd _ (List.mem_of_getElem? hi)
      have hQsz := hseqSz ⟨Γ, φ :: Δ⟩ hQb.1 hQb.2
      have hSsz := hseqSz ⟨.neg φ :: Γ, Δ⟩ hs_m hs_sz
      have hφm : φ.maxVarSucc ≤ m := by
        have := Nat.le_trans (Nat.le_max_left _ _) hs_m
        exact Nat.le_trans (Nat.le_max_left _ _) this
      have hφsz : φ.size ≤ Smax := by
        simp only [LKStep.sequent, ClassicalSequent.size, ClassicalForm.listSize,
          ClassicalForm.size] at hs_sz; omega
      have hφB : 2 * (φ.size * B) ≤ 2 * (Smax * B) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right B hφsz)
      have hExcl := (mlk_dualTrans_both hB htK htK1 hszVar hExclVar hLemVar φ hφm
        (by omega)).1
      -- Premise `hQav`: `thK, T(Γ) ⊢ T(φ), T(Δ), thK1`; weaken LHS with `F(φ)`!
      have hP1 := MLKDerives.struct
        (Γ' := thK :: dualTrans posVar negVar false φ :: dualTransList posVar negVar Γ)
        (Δ' := dualTrans posVar negVar true φ :: (dualTransList posVar negVar Δ ++ [thK1]))
        (MLKDerives.of_mem (hyps := hyps) (w := w) hQav)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
        (fun x hx => hx)
        (by
          have hFsz := hformSz false φ hφm
          have hF_le : φ.size * B ≤ Smax * B := Nat.mul_le_mul_right B hφsz
          simp only [sliceGuardSeq, dualTransList, List.map_cons, List.cons_append,
            MonoSequent.size, MonoForm.listSize] at hQsz ⊢; omega)
      -- Excl: `thK, T(φ), F(φ) ⊢ thK1`; weaken to `T(φ), thK, F(φ), T(Γ) ⊢ T(Δ), thK1`!
      have hP2 := MLKDerives.struct
        (Γ' := dualTrans posVar negVar true φ :: thK :: dualTrans posVar negVar false φ ::
          dualTransList posVar negVar Γ)
        (Δ' := dualTransList posVar negVar Δ ++ [thK1]) hExcl
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun x hx => by
          rw [List.mem_singleton.mp hx]
          exact List.mem_append_right _ List.mem_cons_self)
        (by
          have hTsz := hformSz true φ hφm
          have hT_le : φ.size * B ≤ Smax * B := Nat.mul_le_mul_right B hφsz
          simp only [sliceGuardSeq, dualTransList, List.map_cons, dualTrans, Bool.not_true,
            MonoSequent.size, MonoForm.listSize] at hSsz ⊢; omega)
      have hcut := MLKDerives.cut (dualTrans posVar negVar true φ) hP1 hP2
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, dualTrans, Bool.not_true,
              MonoSequent.size, MonoForm.listSize] at hSsz ⊢; omega)
      have hstep : φ.size * (sVar + 10) ≤ Smax * (sVar + 10) := Nat.mul_le_mul_right _ hφsz
      exact hcut.mono (Nat.le_refl _) (by omega)
  | negR i φ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hvalid
      have hQav := hprev_avail _ (List.mem_of_getElem? hi)
      have hQb := hprev_bnd _ (List.mem_of_getElem? hi)
      have hQsz := hseqSz ⟨φ :: Γ, Δ⟩ hQb.1 hQb.2
      have hSsz := hseqSz ⟨Γ, .neg φ :: Δ⟩ hs_m hs_sz
      have hφm : φ.maxVarSucc ≤ m := by
        have := Nat.le_trans (Nat.le_max_right _ _) hs_m
        exact Nat.le_trans (Nat.le_max_left _ _) this
      have hφsz : φ.size ≤ Smax := by
        simp only [LKStep.sequent, ClassicalSequent.size, ClassicalForm.listSize,
          ClassicalForm.size] at hs_sz; omega
      have hφB : 2 * (φ.size * B) ≤ 2 * (Smax * B) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right B hφsz)
      have hLem := (mlk_dualTrans_both hB htK htK1 hszVar hExclVar hLemVar φ hφm
        (by omega)).2
      -- Lem: `thK ⊢ T(φ), F(φ), thK1`; weaken to `thK, T(Γ) ⊢ T(φ), F(φ), T(Δ), thK1`!
      have hP1 := MLKDerives.struct
        (Γ' := thK :: dualTransList posVar negVar Γ)
        (Δ' := dualTrans posVar negVar true φ ::
          (dualTrans posVar negVar false φ :: dualTransList posVar negVar Δ ++ [thK1])) hLem
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_right _ List.mem_cons_self)))
        (by
          have hTsz := hformSz true φ hφm
          have hT_le : φ.size * B ≤ Smax * B := Nat.mul_le_mul_right B hφsz
          simp only [sliceGuardSeq, dualTransList, List.map_cons, dualTrans, Bool.not_true,
            List.cons_append, MonoSequent.size, MonoForm.listSize] at hSsz ⊢; omega)
      -- Premise `hQav`: `thK, T(φ), T(Γ) ⊢ T(Δ), thK1`; move `T(φ)` to head & weaken RHS with `F(φ)`!
      have hP2 := MLKDerives.struct
        (Γ' := dualTrans posVar negVar true φ :: thK :: dualTransList posVar negVar Γ)
        (Δ' := dualTrans posVar negVar false φ :: dualTransList posVar negVar Δ ++ [thK1])
        (MLKDerives.of_mem (hyps := hyps) (w := w) hQav)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2))
        (fun x hx => List.mem_cons_of_mem _ hx)
        (by
          have hFsz := hformSz false φ hφm
          have hF_le : φ.size * B ≤ Smax * B := Nat.mul_le_mul_right B hφsz
          simp only [sliceGuardSeq, dualTransList, List.map_cons, List.cons_append,
            MonoSequent.size, MonoForm.listSize] at hQsz ⊢; omega)
      have hcut := MLKDerives.cut (dualTrans posVar negVar true φ) hP1 hP2
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, dualTrans, Bool.not_true,
              List.cons_append, MonoSequent.size, MonoForm.listSize] at hSsz ⊢; omega)
      have hstep : φ.size * (sVar + 10) ≤ Smax * (sVar + 10) := Nat.mul_le_mul_right _ hφsz
      exact hcut.mono (Nat.le_refl _) (by omega)
  | cut i j φ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      have h1av := hprev_avail _ (List.mem_of_getElem? hvalid.1)
      have h2av := hprev_avail _ (List.mem_of_getElem? hvalid.2)
      have h2b := hprev_bnd _ (List.mem_of_getElem? hvalid.2)
      have h2sz := hseqSz ⟨φ :: Γ, Δ⟩ h2b.1 h2b.2
      have hSsz := hseqSz ⟨Γ, Δ⟩ hs_m hs_sz
      have hP2 := MLKDerives.struct
        (Γ' := dualTrans posVar negVar true φ :: thK :: dualTransList posVar negVar Γ)
        (Δ' := dualTransList posVar negVar Δ ++ [thK1])
        (MLKDerives.of_mem (hyps := hyps) (w := w) h2av)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2))
        (fun x hx => hx)
        (by simp only [sliceGuardSeq, dualTransList, List.map_cons, MonoSequent.size,
              MonoForm.listSize] at h2sz ⊢; omega)
      have hcut := MLKDerives.cut (dualTrans posVar negVar true φ)
        (MLKDerives.of_mem (hyps := hyps) (w := w) h1av) hP2
        (by simp only [sliceGuardSeq, dualTransList, List.append_eq, MonoSequent.size,
              MonoForm.listSize, MonoForm.listSize_append] at hSsz ⊢; omega)
      exact hcut.mono (Nat.le_refl _) (by omega)

/-- Helper: prepend one `MLKDerives` step `h₁` to `MLKDerivesAll` `h₂`. -/
private theorem mlkDerivesAll_cons {hyps avail rest : List MonoSequent} {w k₁ k₂ : Nat}
    {S : MonoSequent}
    (h₁ : MLKDerives hyps avail w S k₁)
    (h₂ : MLKDerivesAll hyps (S :: avail) w rest k₂) :
    MLKDerivesAll hyps avail w (S :: rest) (k₁ + k₂) := by
  intro b hb
  obtain ⟨b₁, hm₁, hl₁, hp₁, hs₁⟩ := h₁ b hb
  obtain ⟨b₂, hm₂, hl₂, hp₂, hs₂⟩ := h₂ b₁ (fun T hT => by
    rcases List.mem_cons.mp hT with rfl | hT'
    · exact hm₁
    · rcases hp₁ with ⟨e₁, he₁⟩
      have hm_old := hb T hT'
      rw [MLKBuilder.trace, he₁, mlkRun_eq_append_map, List.nil_append, List.map_append]
      rw [MLKBuilder.trace, mlkRun_eq_append_map, List.nil_append] at hm_old
      exact List.mem_append_left _ hm_old)
  refine ⟨b₂, fun T hT => ?_, by omega, ?_, fun k hk1 hk2 => ?_⟩
  · rcases List.mem_cons.mp hT with rfl | hT'
    · rcases hp₂ with ⟨e₂, he₂⟩
      rw [MLKBuilder.trace, he₂, mlkRun_eq_append_map, List.nil_append, List.map_append]
      rw [MLKBuilder.trace, mlkRun_eq_append_map, List.nil_append] at hm₁
      exact List.mem_append_left _ hm₁
    · exact hm₂ T hT'
  · rcases hp₁ with ⟨e₁, he₁⟩
    rcases hp₂ with ⟨e₂, he₂⟩
    exact ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩
  · by_cases hlt : k < b₁.steps.length
    · rcases hp₂ with ⟨e₂, he₂⟩
      have hget : b₂.trace.getD k ⟨[], []⟩ = b₁.trace.getD k ⟨[], []⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        have htr : b₂.trace = b₁.trace ++ e₂.map MLKStep.sequent := by
          simp only [MLKBuilder.trace, he₂, mlkRun_eq_append_map, List.nil_append, List.map_append]
        rw [htr, List.getElem?_append_left (by simp [hlt])]
      rw [hget]
      exact hs₁ k hk1 hlt
    · exact hs₂ k (by omega) hk2

/-- Helper: compile a list of valid `LKStep`s `ss` into `MLKDerivesAll` of all translated lines. -/
private theorem lkSteps_to_mlk_on_slice {lhyps : List ClassicalSequent}
    {hyps : List MonoSequent}
    {posVar negVar : Nat → MonoForm} {thK thK1 : MonoForm} {m B Wth Smax w sHyp sVar : Nat}
    (hB : 1 ≤ B) (htK : thK.size ≤ Wth) (htK1 : thK1.size ≤ Wth)
    (hszVar : ∀ v < m, (posVar v).size ≤ B ∧ (negVar v).size ≤ B)
    (hw : 2 * Wth + 4 * (Smax * B) + 16 ≤ w) :
    ∀ (prev : List ClassicalSequent) (ss : List LKStep) (avail : List MonoSequent),
      (∀ v < m, MLKDerives hyps avail w ⟨[thK, posVar v, negVar v], [thK1]⟩ sVar) →
      (∀ v < m, MLKDerives hyps avail w ⟨[thK], [posVar v, negVar v, thK1]⟩ sVar) →
      (∀ H ∈ lhyps, MLKDerives hyps avail w (sliceGuardSeq posVar negVar thK thK1 H) sHyp) →
      (∀ Q ∈ prev, sliceGuardSeq posVar negVar thK thK1 Q ∈ avail) →
      (∀ Q ∈ prev, Q.maxVarSucc ≤ m ∧ Q.size ≤ Smax) →
      lkStepsValid lhyps prev ss = true →
      (∀ Q ∈ lkRun prev ss, Q.maxVarSucc ≤ m ∧ Q.size ≤ Smax) →
      MLKDerivesAll hyps avail w
        ((ss.map LKStep.sequent).map (sliceGuardSeq posVar negVar thK thK1))
        (ss.length * (sHyp + Smax * (sVar + 10) + 10))
  | _, [], _, _, _, _, _, _, _, _ => by
      simpa using MLKDerivesAll.nil (hyps := hyps) (avail := _) (w := w)
  | prev, s :: ss, avail, hExcl, hLem, hHyps, hprev_av, hprev_bnd, hval, hall_bnd => by
      simp only [lkStepsValid, Bool.and_eq_true] at hval
      have hs_mem : s.sequent ∈ lkRun prev (s :: ss) := by
        rw [lkRun_eq_append_map]
        exact List.mem_append_right _ List.mem_cons_self
      have hs_bnd := hall_bnd s.sequent hs_mem
      have h1 := lkStep_to_mlk_on_slice hB htK htK1 hszVar hExcl hLem hHyps hprev_av hprev_bnd
        s hval.1 hs_bnd.1 hs_bnd.2 hw
      set T0 := sliceGuardSeq posVar negVar thK thK1 s.sequent
      have hrest := lkSteps_to_mlk_on_slice hB htK htK1 hszVar hw (prev ++ [s.sequent]) ss
        (T0 :: avail)
        (fun v hv => (hExcl v hv).mono_avail (fun x hx => List.mem_cons_of_mem _ hx))
        (fun v hv => (hLem v hv).mono_avail (fun x hx => List.mem_cons_of_mem _ hx))
        (fun H hH => (hHyps H hH).mono_avail (fun x hx => List.mem_cons_of_mem _ hx))
        (fun Q hQ => by
          rcases List.mem_append.mp hQ with hQ1 | hQ2
          · exact List.mem_cons_of_mem _ (hprev_av Q hQ1)
          · rw [List.mem_singleton.mp hQ2]; exact List.mem_cons_self)
        (fun Q hQ => by
          rcases List.mem_append.mp hQ with hQ1 | hQ2
          · exact hprev_bnd Q hQ1
          · rw [List.mem_singleton.mp hQ2]; exact hs_bnd)
        hval.2 (by simpa [lkRun] using hall_bnd)
      have hcomb := mlkDerivesAll_cons h1 hrest
      refine hcomb.mono (Nat.le_refl _) ?_
      simp only [List.length_cons]
      have hmul : (ss.length + 1) * (sHyp + Smax * (sVar + 10) + 10) =
          (sHyp + Smax * (sVar + 10) + 10) + ss.length * (sHyp + Smax * (sVar + 10) + 10) := by
        ring
      omega

/-- **Unified Slice Compilation (`lkDeriv_to_mlk_on_slice`):**
given any `LKDeriv lhyps target` with `π.maxVarSucc ≤ m`, compiles `π` line-by-line into an
`MLKDerives` derivation of `thK, T(target.lhs) ⊢ T(target.rhs), thK1` in
`≤ π.lineCount * (sHyp + π.symbolSize * (sVar + 10) + 10)` lines and width
`≤ 2 * Wth + 4 * (π.symbolSize * B) + 16`! -/
theorem lkDeriv_to_mlk_on_slice {lhyps : List ClassicalSequent} {target : ClassicalSequent}
    (π : LKDeriv lhyps target)
    {hyps avail : List MonoSequent}
    {posVar negVar : Nat → MonoForm} {thK thK1 : MonoForm} {m B Wth w sHyp sVar : Nat}
    (hB : 1 ≤ B) (htK : thK.size ≤ Wth) (htK1 : thK1.size ≤ Wth)
    (hszVar : ∀ v < m, (posVar v).size ≤ B ∧ (negVar v).size ≤ B)
    (hExcl : ∀ v < m, MLKDerives hyps avail w ⟨[thK, posVar v, negVar v], [thK1]⟩ sVar)
    (hLem : ∀ v < m, MLKDerives hyps avail w ⟨[thK], [posVar v, negVar v, thK1]⟩ sVar)
    (hHyps : ∀ H ∈ lhyps, MLKDerives hyps avail w (sliceGuardSeq posVar negVar thK thK1 H) sHyp)
    (hmax : π.maxVarSucc ≤ m)
    (hw : 2 * Wth + 4 * (π.symbolSize * B) + 16 ≤ w) :
    MLKDerives hyps avail w (sliceGuardSeq posVar negVar thK thK1 target)
      (π.lineCount * (sHyp + π.symbolSize * (sVar + 10) + 10)) := by
  have hall := lkSteps_to_mlk_on_slice (lhyps := lhyps) (hyps := hyps)
    (posVar := posVar) (negVar := negVar) (thK := thK) (thK1 := thK1)
    (m := m) (B := B) (Wth := Wth) (Smax := π.symbolSize) (w := w) (sHyp := sHyp) (sVar := sVar)
    hB htK htK1 hszVar hw [] π.steps avail hExcl hLem hHyps
    (fun _ h => nomatch h) (fun _ h => nomatch h) π.valid
    (fun Q hQ => ⟨Nat.le_trans (lkDeriv_mem_maxVarSucc_le π Q hQ) hmax,
                  lkDeriv_mem_size_le π Q hQ⟩)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (lkRun [] π.steps).length := by
    rw [lkRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hmem_run : target ∈ lkRun [] π.steps := by
    have hmem : (lkRun [] π.steps).getD (π.steps.length - 1) ⟨[], []⟩ ∈ lkRun [] π.steps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    rwa [π.last_eq] at hmem
  rw [lkRun_eq_append_map, List.nil_append] at hmem_run
  have hmem_t : sliceGuardSeq posVar negVar thK thK1 target ∈
      (π.steps.map LKStep.sequent).map (sliceGuardSeq posVar negVar thK thK1) :=
    List.mem_map_of_mem hmem_run
  exact MLKDerivesAll.extract hall hmem_t

/-! ## Section 3: Main Theorem 1 — Quasi-Polynomial `MLK` Simulation of Full Classical `LK` -/

/-- Helper: `h := Nat.log2 n + 1` satisfies `n < 2 ^ h` and `2 ^ h ≤ 2 * n + 2` for every `n`. -/
theorem pow2_log2_succ_bounds (n : Nat) :
    n < 2 ^ (Nat.log2 n + 1) ∧ 2 ^ (Nat.log2 n + 1) ≤ 2 * n + 2 := by
  constructor
  · by_cases hn : n = 0
    · subst hn; decide
    · exact Nat.lt_of_not_le fun hle =>
        Nat.not_lt.mpr ((Nat.le_log2 hn).mpr hle) (Nat.lt_succ_self _)
  · cases n with
    | zero => decide
    | succ n' =>
        have hle : 2 ^ Nat.log2 (n' + 1) ≤ n' + 1 :=
          (Nat.le_log2 (Nat.succ_ne_zero n')).mp (Nat.le_refl _)
        have hpow : 2 ^ (Nat.log2 (n' + 1) + 1) = 2 * 2 ^ Nat.log2 (n' + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega

/-- Cached variable-level slice-complement targets for formula-only `MLK` on slice `k`:
for every `v < n`, includes both `TH_k, x_v, TH_k(x_{-v}) ⊢ TH_{k+1}` and
`TH_k ⊢ x_v, TH_k(x_{-v}), TH_{k+1}`. -/
def mlkSliceVarCache (n h k : Nat) : List MonoSequent :=
  (List.range n).flatMap fun v =>
    [⟨[divConqTH n h 0 k, inputLeaf n v, divConqTHDel n h 0 v k], [divConqTH n h 0 (k + 1)]⟩,
     ⟨[divConqTH n h 0 k], [inputLeaf n v, divConqTHDel n h 0 v k, divConqTH n h 0 (k + 1)]⟩]

/-- Derive all `2 * n` variable-level slice-complement targets in `mlkSliceVarCache n h k`
simultaneously in `≤ 2 * n * (slicePathSteps h + 1)` lines! -/
theorem mlk_sliceVarCache_derives {n h k w : Nat} (hnh : n ≤ 2 ^ h) (hw : thWidth h ≤ w) :
    MLKDerivesAll [] [] w (mlkSliceVarCache n h k) (2 * n * (slicePathSteps h + 1)) := by
  have hleaf_in : ∀ i, (inputLeaf n i).size = 1 := fun i => (inputLeaf_size_maxVar n i).1
  have hsz_th : ∀ j, (divConqTH n h 0 j).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
    fun j => size_divConqTHOf_le (inputLeaf n) hleaf_in h 0 j
  have hsz_del : ∀ v j, (divConqTHDel n h 0 v j).size ≤ (2 ^ (h + 2)) ^ (h + 1) :=
    fun v j => size_divConqTHOf_le (puncturedLeaf n v)
      (fun i => (puncturedLeaf_size_maxVar n v i).1) h 0 j
  have hlen : (mlkSliceVarCache n h k).length = 2 * n := by
    unfold mlkSliceVarCache
    have hfm : ∀ (xs : List Nat), (xs.flatMap fun v =>
        [(⟨[divConqTH n h 0 k, inputLeaf n v, divConqTHDel n h 0 v k],
           [divConqTH n h 0 (k + 1)]⟩ : MonoSequent),
         (⟨[divConqTH n h 0 k],
           [inputLeaf n v, divConqTHDel n h 0 v k, divConqTH n h 0 (k + 1)]⟩ : MonoSequent)]).length =
        2 * xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons _ rest ih => simp [ih]; omega
    rw [hfm, List.length_range]
  have hall := MLKDerivesAll.of_forall (hyps := []) (avail := []) (w := w)
    (s := slicePathSteps h + 1) (mlkSliceVarCache n h k) fun T hT => by
      obtain ⟨v, hv_rng, hTv⟩ := List.mem_flatMap.mp hT
      have hv_lt : v < n := List.mem_range.mp hv_rng
      have hv_pow : v < 2 ^ h := Nat.lt_of_lt_of_le hv_lt hnh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hTv
      rcases hTv with rfl | rfl
      · have hpos := (mlk_slice_duality_pos n h v k hv_pow (hyps := []) (avail := [])).mono
          hw (Nat.le_refl _)
        exact MLKDerives.struct
          (Γ' := [divConqTH n h 0 k, inputLeaf n v, divConqTHDel n h 0 v k])
          (Δ' := [divConqTH n h 0 (k + 1)]) hpos
          (fun x hx => List.mem_cons_of_mem _ hx) (fun x hx => hx)
          (by
            have h1 := hsz_th k; have h2 := hsz_th (k + 1); have h3 := hsz_del v k
            simp only [MonoSequent.size, MonoForm.listSize, hleaf_in v, thWidth] at hw ⊢; omega)
      · have hneg := (mlk_slice_duality_neg_any n h v k hv_pow (hyps := []) (avail := [])).mono
          hw (Nat.le_refl _)
        exact MLKDerives.struct (Γ' := [divConqTH n h 0 k])
          (Δ' := [inputLeaf n v, divConqTHDel n h 0 v k, divConqTH n h 0 (k + 1)]) hneg
          (fun x hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx']; exact List.mem_cons_of_mem _ List.mem_cons_self)
          (by
            have h1 := hsz_th k; have h2 := hsz_th (k + 1); have h3 := hsz_del v k
            simp only [MonoSequent.size, MonoForm.listSize, hleaf_in v, thWidth] at hw ⊢; omega)
  rwa [hlen] at hall

/-- Pure arithmetic helper for `lk_quasipoly_simulated_by_mlk` (keeps `whnf` instant). -/
private theorem lk_quasipoly_arith {n Sz L Ssz h B : Nat}
    (hpow_le : 2 ^ h ≤ 2 * n + 2) (hL_le : L ≤ Sz) (hS_le : Ssz ≤ Sz) (hB : 1 ≤ B) :
    let W := 2 * B + 4 * (Sz * B) + (4 * B + 16) + Ssz + 32
    let sSlice := 2 * n * (64 * (2 ^ h) ^ 3 + 1) + L * (Sz * 10 + 10)
    let tot := (2 ^ h + 1) * (sSlice + 4) + 2 * 2 ^ h + 4
    tot + 1 ≤ 2 ^ 15 * (Sz + n + 2) ^ 5 ∧
    (tot + 1) * W + 1 ≤ 2 ^ 20 * (Sz + n + 2) ^ 6 * B := by
  dsimp only
  set M := Sz + n + 2
  have hM2 : 2 ≤ M := by omega
  have h2h : 2 ^ h ≤ 2 * M := by omega
  have hM_sq : M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left M (by omega)
  have hM_3 : M ^ 2 ≤ M ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hM_4 : M ^ 3 ≤ M ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hM_5 : M ^ 4 ≤ M ^ 5 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hM_6 : M ^ 5 ≤ M ^ 6 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hpow3 : (2 ^ h) ^ 3 ≤ 8 * M ^ 3 := by
    have h1 : (2 ^ h) ^ 3 ≤ (2 * M) ^ 3 := Nat.pow_le_pow_left h2h 3
    have h2 : (2 * M) ^ 3 = 8 * M ^ 3 := by ring
    omega
  have hslice_le : 2 * n * (64 * (2 ^ h) ^ 3 + 1) + L * (Sz * 10 + 10) ≤ 1050 * M ^ 4 := by
    have h1 : 2 * n * (64 * (2 ^ h) ^ 3 + 1) ≤ 2 * M * (64 * (8 * M ^ 3) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : L * (Sz * 10 + 10) ≤ M * (M * 10 + 10) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : 2 * M * (64 * (8 * M ^ 3) + 1) + M * (M * 10 + 10) =
        1024 * M ^ 4 + 10 * M ^ 2 + 12 * M := by ring
    have hM_le4 : M ≤ M ^ 4 := Nat.le_trans hM_sq (Nat.le_trans hM_3 hM_4)
    have hM2_le4 : M ^ 2 ≤ M ^ 4 := Nat.le_trans hM_3 hM_4
    omega
  have htot : (2 ^ h + 1) * ((2 * n * (64 * (2 ^ h) ^ 3 + 1) + L * (Sz * 10 + 10)) + 4) +
      2 * 2 ^ h + 4 + 1 ≤ 3200 * M ^ 5 := by
    have h1 : (2 ^ h + 1) * ((2 * n * (64 * (2 ^ h) ^ 3 + 1) + L * (Sz * 10 + 10)) + 4) ≤
        (3 * M) * (1054 * M ^ 4) := by
      have ha : 2 ^ h + 1 ≤ 3 * M := by omega
      have hb : (2 * n * (64 * (2 ^ h) ^ 3 + 1) + L * (Sz * 10 + 10)) + 4 ≤ 1054 * M ^ 4 := by
        have : 1 ≤ M ^ 4 := Nat.pow_pos (by omega); omega
      exact Nat.mul_le_mul ha hb
    have h2 : (3 * M) * (1054 * M ^ 4) = 3162 * M ^ 5 := by ring
    have hM_le5 : M ≤ M ^ 5 :=
      Nat.le_trans hM_sq (Nat.le_trans hM_3 (Nat.le_trans hM_4 hM_5))
    have h1_le5 : 1 ≤ M ^ 5 := Nat.pow_pos (by omega)
    omega
  have hW_le : 2 * B + 4 * (Sz * B) + (4 * B + 16) + Ssz + 32 ≤ 40 * (M * B) := by
    have h1 : 4 * (Sz * B) ≤ 4 * (M * B) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right B (by omega))
    have h2 : 6 * B ≤ 6 * (M * B) := by
      have := Nat.mul_le_mul_right B (by omega : 6 ≤ 6 * M); simpa [Nat.mul_assoc] using this
    have h3 : Ssz + 48 ≤ 30 * (M * B) := by
      have hmb : M ≤ M * B := Nat.le_mul_of_pos_right M hB
      omega
    omega
  refine ⟨?_, ?_⟩
  · exact Nat.le_trans htot (Nat.mul_le_mul_right (M ^ 5) (by norm_num : 3200 ≤ 2 ^ 15))
  · have hmul := Nat.mul_le_mul htot hW_le
    have hprod : 3200 * M ^ 5 * (40 * (M * B)) = 128000 * (M ^ 6 * B) := by ring
    have h1_le : 1 ≤ M ^ 6 * B := Nat.mul_pos (Nat.pow_pos (by omega)) hB
    have hstep : 128000 * (M ^ 6 * B) + 1 ≤ 128001 * (M ^ 6 * B) := by omega
    have hfin : 128001 * (M ^ 6 * B) ≤ 2 ^ 20 * (M ^ 6 * B) :=
      Nat.mul_le_mul_right (M ^ 6 * B) (by norm_num : 128001 ≤ 2 ^ 20)
    have hassoc : 2 ^ 20 * (M ^ 6 * B) = 2 ^ 20 * M ^ 6 * B := by ring
    rw [hprod] at hmul
    rw [hassoc] at hfin
    exact Nat.le_trans (Nat.add_le_add_right hmul 1) (Nat.le_trans hstep hfin)

/-- **Atserias–Galesi–Pudlák Main Theorem 1 (`lk_quasipoly_simulated_by_mlk`):**
every classical `LKProof S.toClassical` of a monotone sequent `S` (`n = S.maxVarSucc`) compiles
constructively into a pure negation-free **`MLKProof S`** with:
- **strictly polynomial line count** `≤ 2 ^ 15 * (π.symbolSize + n + 2) ^ 5`, and
- **quasi-polynomial symbol size**
  `≤ 2 ^ 20 * (π.symbolSize + n + 2) ^ 6 * (2 ^ (Nat.log2 n + 3)) ^ (Nat.log2 n + 2)`. -/
theorem lk_quasipoly_simulated_by_mlk {S : MonoSequent} (π : LKProof S.toClassical) :
    ∃ π' : MLKProof S,
      π'.lineCount ≤ 2 ^ 15 * (π.symbolSize + S.maxVarSucc + 2) ^ 5 ∧
      π'.symbolSize ≤ 2 ^ 20 * (π.symbolSize + S.maxVarSucc + 2) ^ 6 *
        (2 ^ (Nat.log2 S.maxVarSucc + 3)) ^ (Nat.log2 S.maxVarSucc + 2) := by
  set n := S.maxVarSucc
  set h := Nat.log2 n + 1
  have ⟨hnh_lt, hpow_le⟩ := pow2_log2_succ_bounds n
  have hnh : n ≤ 2 ^ h := Nat.le_of_lt hnh_lt
  -- Step 1: clamp variables of `π` to `< n` (preserving `lineCount` and `symbolSize`).
  have hSt_max : S.toClassical.maxVarSucc ≤ n := by
    rw [ClassicalSequent.maxVarSucc_toClassical]
  set πc : LKProof S.toClassical := π.clampVars n hSt_max
  have hπc_lines : πc.lineCount = π.lineCount := π.clampVars_lineCount n hSt_max
  have hπc_sz : πc.symbolSize = π.symbolSize := π.clampVars_symbolSize n hSt_max
  have hπc_max : πc.maxVarSucc ≤ n := π.clampVars_maxVarSucc n hSt_max
  have hS_sz_le : S.size ≤ π.symbolSize := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (lkRun [] π.steps).length := by
      rw [lkRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
    have hmem : S.toClassical ∈ lkRun [] π.steps := by
      have hm : (lkRun [] π.steps).getD (π.steps.length - 1) ⟨[], []⟩ ∈ lkRun [] π.steps := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      rwa [π.last_eq] at hm
    have hle := lkDeriv_mem_size_le π S.toClassical hmem
    rwa [ClassicalSequent.size_toClassical] at hle
  -- Step 2: set width budget `W` and slice step budget `sSlice`.
  set B := (2 ^ (h + 2)) ^ (h + 1)
  have hB : 1 ≤ B := Nat.pow_pos (Nat.pow_pos (by decide))
  set W := 2 * B + 4 * (π.symbolSize * B) + thWidth h + S.size + 32
  set sSlice := 2 * n * (slicePathSteps h + 1) + π.lineCount * (π.symbolSize * 10 + 10)
  have hleaf_in : ∀ i, (inputLeaf n i).size = 1 := fun i => (inputLeaf_size_maxVar n i).1
  -- Step 3: for every `k ≤ 2 ^ h`, compile `πc` on slice `k` in `≤ sSlice` lines and width `≤ W`!
  have hslices : ∀ k ≤ 2 ^ h,
      MLKDerives [] [] W ⟨divConqTH n h 0 k :: S.lhs, S.rhs ++ [divConqTH n h 0 (k + 1)]⟩
        sSlice := by
    intro k _
    have hcache := mlk_sliceVarCache_derives (n := n) (h := h) (k := k) (w := W) hnh (by omega)
    have hszVar : ∀ v < n, (inputLeaf n v).size ≤ B ∧ (divConqTHDel n h 0 v k).size ≤ B := by
      intro v _
      refine ⟨by rw [hleaf_in v]; exact hB,
              size_divConqTHOf_le (puncturedLeaf n v)
                (fun i => (puncturedLeaf_size_maxVar n v i).1) h 0 k⟩
    have hcomp := lkDeriv_to_mlk_on_slice πc (hyps := []) (avail := mlkSliceVarCache n h k)
      (posVar := inputLeaf n) (negVar := fun v => divConqTHDel n h 0 v k)
      (thK := divConqTH n h 0 k) (thK1 := divConqTH n h 0 (k + 1))
      (m := n) (B := B) (Wth := B) (w := W) (sHyp := 0) (sVar := 0)
      hB (size_divConqTHOf_le (inputLeaf n) hleaf_in h 0 k)
      (size_divConqTHOf_le (inputLeaf n) hleaf_in h 0 (k + 1)) hszVar
      (fun v hv => MLKDerives.of_mem (by
        unfold mlkSliceVarCache
        exact List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_cons_self⟩))
      (fun v hv => MLKDerives.of_mem (by
        unfold mlkSliceVarCache
        exact List.mem_flatMap.mpr
          ⟨v, List.mem_range.mpr hv, List.mem_cons_of_mem _ List.mem_cons_self⟩))
      (fun _ h => nomatch h) hπc_max (by rw [hπc_sz]; omega)
    have hguard_eq : sliceGuardSeq (inputLeaf n) (fun v => divConqTHDel n h 0 v k)
        (divConqTH n h 0 k) (divConqTH n h 0 (k + 1)) S.toClassical =
        ⟨divConqTH n h 0 k :: S.lhs, S.rhs ++ [divConqTH n h 0 (k + 1)]⟩ := by
      dsimp only [sliceGuardSeq, MonoSequent.toClassical]
      have hL : dualTransList (inputLeaf n) (fun v => divConqTHDel n h 0 v k)
          (S.lhs.map MonoForm.toClassical) = S.lhs :=
        dualTransList_toClassical S.lhs fun v hv => by
          have hlt : v < n := Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _)
          simp [inputLeaf, hlt]
      have hR : dualTransList (inputLeaf n) (fun v => divConqTHDel n h 0 v k)
          (S.rhs.map MonoForm.toClassical) = S.rhs :=
        dualTransList_toClassical S.rhs fun v hv => by
          have hlt : v < n := Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)
          simp [inputLeaf, hlt]
      rw [hL, hR]
    rw [hguard_eq, hπc_lines, hπc_sz] at hcomp
    -- Chain `hcache` (populates `avail`) with `hcomp`!
    have hcomp_b1 : MLKDerives [] (mlkSliceVarCache n h k ++ []) W
        ⟨divConqTH n h 0 k :: S.lhs, S.rhs ++ [divConqTH n h 0 (k + 1)]⟩
        (π.lineCount * (π.symbolSize * 10 + 10)) := by
      simpa using hcomp
    exact (MLKDerivesAll.chainOne hcache hcomp_b1).mono (Nat.le_refl _) (by dsimp only [sSlice]; omega)
  -- Step 4: chain all `2 ^ h + 1` slices via `mlk_slice_partition_complete`!
  have hfinal := mlk_slice_partition_complete n h sSlice W S (hyps := []) (avail := [])
    (by omega) hslices
  obtain ⟨π', hlines, hsym⟩ := hfinal.toMLKDeriv (by omega)
  have ⟨hA1, hA2⟩ := lk_quasipoly_arith (n := n) (Sz := π.symbolSize) (L := π.lineCount)
    (Ssz := S.size) (h := h) (B := B) hpow_le (lkDeriv_lineCount_le_symbolSize π) hS_sz_le hB
  exact ⟨π', Nat.le_trans hlines hA1, Nat.le_trans hsym hA2⟩

/-- **Clean `log2`-Exponent Corollary of `lk_quasipoly_simulated_by_mlk`:**
every classical `LKProof S.toClassical` compiles into a pure `MLKProof S` of symbol size
`≤ (π.symbolSize + S.maxVarSucc + 2) ^ (4 * Nat.log2 S.maxVarSucc + 34)`. -/
theorem lk_quasipoly_simulated_by_mlk_log2 {S : MonoSequent} (π : LKProof S.toClassical) :
    ∃ π' : MLKProof S,
      π'.lineCount ≤ 2 ^ 15 * (π.symbolSize + S.maxVarSucc + 2) ^ 5 ∧
      π'.symbolSize ≤
        (π.symbolSize + S.maxVarSucc + 2) ^ (4 * Nat.log2 S.maxVarSucc + 34) := by
  obtain ⟨π', hL, hSz⟩ := lk_quasipoly_simulated_by_mlk π
  refine ⟨π', hL, ?_⟩
  set n := S.maxVarSucc
  set M := π.symbolSize + n + 2
  have hM2 : 2 ≤ M := by omega
  have h2_20 : 2 ^ 20 ≤ M ^ 20 := Nat.pow_le_pow_left hM2 20
  have hlog_gen : ∀ k : Nat, 2 ^ Nat.log2 k ≤ k + 1 := by
    intro k
    cases k with
    | zero => decide
    | succ k' =>
        have h1 : 2 ^ Nat.log2 (k' + 1) ≤ k' + 1 :=
          (Nat.le_log2 (Nat.succ_ne_zero k')).mp (Nat.le_refl _)
        omega
  have hlog : 2 ^ Nat.log2 n ≤ n + 1 := hlog_gen n
  have hbase : 2 ^ (Nat.log2 n + 3) ≤ M ^ 4 := by
    have hsplit : 2 ^ (Nat.log2 n + 3) = 2 ^ 3 * 2 ^ Nat.log2 n := by
      rw [Nat.pow_add, Nat.mul_comm]
    rw [hsplit]
    have h1 : 2 ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hM2 3
    have h2 : 2 ^ Nat.log2 n ≤ M := by omega
    have h3 : M ^ 3 * M = M ^ 4 := by ring
    rw [← h3]
    exact Nat.mul_le_mul h1 h2
  have hpow : (2 ^ (Nat.log2 n + 3)) ^ (Nat.log2 n + 2) ≤ M ^ (4 * (Nat.log2 n + 2)) := by
    calc (2 ^ (Nat.log2 n + 3)) ^ (Nat.log2 n + 2)
        ≤ (M ^ 4) ^ (Nat.log2 n + 2) := Nat.pow_le_pow_left hbase _
      _ = M ^ (4 * (Nat.log2 n + 2)) := by rw [← Nat.pow_mul]
  have hcomb : 2 ^ 20 * M ^ 6 * (2 ^ (Nat.log2 n + 3)) ^ (Nat.log2 n + 2) ≤
      M ^ 20 * M ^ 6 * M ^ (4 * (Nat.log2 n + 2)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right (M ^ 6) h2_20) hpow
  have hexp : M ^ 20 * M ^ 6 * M ^ (4 * (Nat.log2 n + 2)) = M ^ (4 * Nat.log2 n + 34) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  exact Nat.le_trans hSz (by rw [← hexp]; exact hcomb)

/-! ## Section 4: Main Theorem 2 — Exact Polynomial `MEF` Simulation of Full Classical `EF` -/

/-- Variable normalization map for `EFSeqProof`: preserves base variables `< n`, shifts extension
variables `[base, base + m)` down to `[n, n + m)`, and clamps all unused variables to `.bot`. -/
def remapEFVar (n base m : Nat) : ClassicalForm → ClassicalForm
  | .var v =>
      if v < n then .var v
      else if base ≤ v ∧ v < base + m then .var (n + (v - base))
      else .bot
  | .bot => .bot
  | .top => .top
  | .neg φ => .neg (remapEFVar n base m φ)
  | .and φ ψ => .and (remapEFVar n base m φ) (remapEFVar n base m ψ)
  | .or φ ψ => .or (remapEFVar n base m φ) (remapEFVar n base m ψ)

/-- `remapEFVar` preserves formula size identically. -/
@[simp] theorem size_remapEFVar (n base m : Nat) :
    ∀ φ : ClassicalForm, (remapEFVar n base m φ).size = φ.size
  | .var v => by simp only [remapEFVar]; split <;> [rfl; (split <;> rfl)]
  | .bot | .top => rfl
  | .neg φ => by simp [remapEFVar, ClassicalForm.size, size_remapEFVar n base m φ]
  | .and φ ψ => by
      simp [remapEFVar, ClassicalForm.size, size_remapEFVar n base m φ, size_remapEFVar n base m ψ]
  | .or φ ψ => by
      simp [remapEFVar, ClassicalForm.size, size_remapEFVar n base m φ, size_remapEFVar n base m ψ]

/-- `remapEFVar` is the identity on formulas with `maxVarSucc ≤ n`. -/
theorem remapEFVar_of_le (n base m : Nat) :
    ∀ φ : ClassicalForm, φ.maxVarSucc ≤ n → remapEFVar n base m φ = φ
  | .var v, hv => by
      have hlt : v < n := by simpa [ClassicalForm.maxVarSucc] using hv
      simp [remapEFVar, hlt]
  | .bot, _ | .top, _ => rfl
  | .neg φ, h => by simp [remapEFVar, remapEFVar_of_le n base m φ h]
  | .and φ ψ, h => by
      simp [remapEFVar,
        remapEFVar_of_le n base m φ (Nat.le_trans (Nat.le_max_left _ _) h),
        remapEFVar_of_le n base m ψ (Nat.le_trans (Nat.le_max_right _ _) h)]
  | .or φ ψ, h => by
      simp [remapEFVar,
        remapEFVar_of_le n base m φ (Nat.le_trans (Nat.le_max_left _ _) h),
        remapEFVar_of_le n base m ψ (Nat.le_trans (Nat.le_max_right _ _) h)]

/-- `remapEFVar` maps formulas with `maxVarSucc ≤ base + j` (`j ≤ m`) into `maxVarSucc ≤ n + j`. -/
theorem maxVarSucc_remapEFVar_le (n base m j : Nat) (hnb : n ≤ base) (hjm : j ≤ m) :
    ∀ φ : ClassicalForm, φ.maxVarSucc ≤ base + j → (remapEFVar n base m φ).maxVarSucc ≤ n + j
  | .var v, hv => by
      have hlt : v < base + j := by simpa [ClassicalForm.maxVarSucc] using hv
      simp only [remapEFVar]
      split
      · simp only [ClassicalForm.maxVarSucc]; omega
      · split
        · simp only [ClassicalForm.maxVarSucc]; omega
        · simp [ClassicalForm.maxVarSucc]
  | .bot, _ | .top, _ => by simp [remapEFVar, ClassicalForm.maxVarSucc]
  | .neg φ, h => maxVarSucc_remapEFVar_le n base m j hnb hjm φ h
  | .and φ ψ, h => Nat.max_le.mpr
      ⟨maxVarSucc_remapEFVar_le n base m j hnb hjm φ (Nat.le_trans (Nat.le_max_left _ _) h),
       maxVarSucc_remapEFVar_le n base m j hnb hjm ψ (Nat.le_trans (Nat.le_max_right _ _) h)⟩
  | .or φ ψ, h => Nat.max_le.mpr
      ⟨maxVarSucc_remapEFVar_le n base m j hnb hjm φ (Nat.le_trans (Nat.le_max_left _ _) h),
       maxVarSucc_remapEFVar_le n base m j hnb hjm ψ (Nat.le_trans (Nat.le_max_right _ _) h)⟩

/-- `remapEFVar` always enforces `maxVarSucc ≤ n + m`. -/
theorem maxVarSucc_remapEFVar_all (n base m : Nat) :
    ∀ φ : ClassicalForm, (remapEFVar n base m φ).maxVarSucc ≤ n + m
  | .var v => by
      simp only [remapEFVar]
      split
      · simp only [ClassicalForm.maxVarSucc]; omega
      · split
        · simp only [ClassicalForm.maxVarSucc]; omega
        · simp [ClassicalForm.maxVarSucc]
  | .bot | .top => by simp [remapEFVar, ClassicalForm.maxVarSucc]
  | .neg φ => maxVarSucc_remapEFVar_all n base m φ
  | .and φ ψ => Nat.max_le.mpr
      ⟨maxVarSucc_remapEFVar_all n base m φ, maxVarSucc_remapEFVar_all n base m ψ⟩
  | .or φ ψ => Nat.max_le.mpr
      ⟨maxVarSucc_remapEFVar_all n base m φ, maxVarSucc_remapEFVar_all n base m ψ⟩

/-- Lift `remapEFVar` to `ClassicalSequent`. -/
def remapEFSeq (n base m : Nat) (S : ClassicalSequent) : ClassicalSequent :=
  ⟨S.lhs.map (remapEFVar n base m), S.rhs.map (remapEFVar n base m)⟩

/-- Lift `remapEFVar` to `LKStep`. -/
def remapEFStep (n base m : Nat) : LKStep → LKStep
  | .hyp S => .hyp (remapEFSeq n base m S)
  | .ax φ => .ax (remapEFVar n base m φ)
  | .botL => .botL
  | .topR => .topR
  | .struct i Γ' Δ' => .struct i (Γ'.map (remapEFVar n base m)) (Δ'.map (remapEFVar n base m))
  | .andL1 i φ ψ Γ Δ =>
      .andL1 i (remapEFVar n base m φ) (remapEFVar n base m ψ)
        (Γ.map (remapEFVar n base m)) (Δ.map (remapEFVar n base m))
  | .andL2 i φ ψ Γ Δ =>
      .andL2 i (remapEFVar n base m φ) (remapEFVar n base m ψ)
        (Γ.map (remapEFVar n base m)) (Δ.map (remapEFVar n base m))
  | .andR i j φ ψ Γ Δ =>
      .andR i j (remapEFVar n base m φ) (remapEFVar n base m ψ)
        (Γ.map (remapEFVar n base m)) (Δ.map (remapEFVar n base m))
  | .orL i j φ ψ Γ Δ =>
      .orL i j (remapEFVar n base m φ) (remapEFVar n base m ψ)
        (Γ.map (remapEFVar n base m)) (Δ.map (remapEFVar n base m))
  | .orR1 i φ ψ Γ Δ =>
      .orR1 i (remapEFVar n base m φ) (remapEFVar n base m ψ)
        (Γ.map (remapEFVar n base m)) (Δ.map (remapEFVar n base m))
  | .orR2 i φ ψ Γ Δ =>
      .orR2 i (remapEFVar n base m φ) (remapEFVar n base m ψ)
        (Γ.map (remapEFVar n base m)) (Δ.map (remapEFVar n base m))
  | .negL i φ Γ Δ =>
      .negL i (remapEFVar n base m φ) (Γ.map (remapEFVar n base m)) (Δ.map (remapEFVar n base m))
  | .negR i φ Γ Δ =>
      .negR i (remapEFVar n base m φ) (Γ.map (remapEFVar n base m)) (Δ.map (remapEFVar n base m))
  | .cut i j φ Γ Δ =>
      .cut i j (remapEFVar n base m φ) (Γ.map (remapEFVar n base m)) (Δ.map (remapEFVar n base m))

private theorem remapEFStep_sequent (n base m : Nat) (s : LKStep) :
    (remapEFStep n base m s).sequent = remapEFSeq n base m s.sequent := by
  cases s <;> rfl

private theorem listSubset_map_remapEF (n base m : Nat) (xs ys : List ClassicalForm)
    (h : listSubset xs ys = true) :
    listSubset (xs.map (remapEFVar n base m)) (ys.map (remapEFVar n base m)) = true := by
  rw [listSubset_eq_true_iff] at h ⊢
  intro c hc
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
  exact List.mem_map_of_mem (h f hf)

private theorem remapEFStep_valid (n base m : Nat) (hyps prev : List ClassicalSequent) (s : LKStep)
    (hv : s.isValid hyps prev = true) :
    (remapEFStep n base m s).isValid (hyps.map (remapEFSeq n base m))
      (prev.map (remapEFSeq n base m)) = true := by
  cases s with
  | hyp S =>
      exact decide_eq_true (List.mem_map_of_mem (of_decide_eq_true hv))
  | ax _ | botL | topR => rfl
  | struct i Γ' Δ' =>
      dsimp only [LKStep.isValid] at hv
      dsimp only [remapEFStep, LKStep.isValid]
      rw [List.getElem?_map]
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi, Bool.and_eq_true] at hv
          simp only [Option.map_some, Bool.and_eq_true]
          exact ⟨listSubset_map_remapEF n base m _ _ hv.1,
                 listSubset_map_remapEF n base m _ _ hv.2⟩
  | andL1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hv
      simp [remapEFStep, LKStep.isValid, List.getElem?_map, hi, remapEFSeq]
  | andL2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨ψ :: Γ, Δ⟩ := of_decide_eq_true hv
      simp [remapEFStep, LKStep.isValid, List.getElem?_map, hi, remapEFSeq]
  | andR i j φ ψ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp [remapEFStep, LKStep.isValid, List.getElem?_map, hv.1, hv.2, remapEFSeq]
  | orL i j φ ψ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp [remapEFStep, LKStep.isValid, List.getElem?_map, hv.1, hv.2, remapEFSeq]
  | orR1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hv
      simp [remapEFStep, LKStep.isValid, List.getElem?_map, hi, remapEFSeq]
  | orR2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, ψ :: Δ⟩ := of_decide_eq_true hv
      simp [remapEFStep, LKStep.isValid, List.getElem?_map, hi, remapEFSeq]
  | negL i φ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hv
      simp [remapEFStep, LKStep.isValid, List.getElem?_map, hi, remapEFSeq]
  | negR i φ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hv
      simp [remapEFStep, LKStep.isValid, List.getElem?_map, hi, remapEFSeq]
  | cut i j φ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp [remapEFStep, LKStep.isValid, List.getElem?_map, hv.1, hv.2, remapEFSeq]

private theorem lkRun_map_remapEF (n base m : Nat) (prev : List ClassicalSequent)
    (ss : List LKStep) :
    lkRun (prev.map (remapEFSeq n base m)) (ss.map (remapEFStep n base m)) =
      (lkRun prev ss).map (remapEFSeq n base m) := by
  rw [lkRun_eq_append_map, lkRun_eq_append_map, List.map_append, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  exact remapEFStep_sequent n base m s

private theorem lkStepsValid_map_remapEF (n base m : Nat) (hyps prev : List ClassicalSequent)
    (ss : List LKStep) (hv : lkStepsValid hyps prev ss = true) :
    lkStepsValid (hyps.map (remapEFSeq n base m)) (prev.map (remapEFSeq n base m))
      (ss.map (remapEFStep n base m)) = true := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [lkStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, lkStepsValid, Bool.and_eq_true]
      refine ⟨remapEFStep_valid n base m hyps prev s hv.1, ?_⟩
      have hmap : prev.map (remapEFSeq n base m) ++ [(remapEFStep n base m s).sequent] =
          (prev ++ [s.sequent]).map (remapEFSeq n base m) := by
        simp [remapEFStep_sequent]
      rw [hmap]
      exact ih (prev ++ [s.sequent]) hv.2

private theorem classicalExtHyps_map_remapEF (n base m : Nat) (hnb : n ≤ base) :
    ∀ (off : Nat) (ds : List ClassicalForm), off + ds.length ≤ m →
      (classicalExtHyps (base + off) ds).map (remapEFSeq n base m) =
        classicalExtHyps (n + off) (ds.map (remapEFVar n base m))
  | _, [], _ => rfl
  | off, D :: rest, hle => by
      simp only [classicalExtHyps, List.map_cons, List.map_nil, remapEFSeq]
      have hv : remapEFVar n base m (.var (base + off)) = .var (n + off) := by
        simp only [remapEFVar]
        have h1 : ¬ (base + off < n) := by omega
        have h2 : base ≤ base + off ∧ base + off < base + m := by
          simp only [List.length_cons] at hle; omega
        have hsub : base + off - base = off := by omega
        simp [h1, h2, hsub]
      rw [hv]
      have ih := classicalExtHyps_map_remapEF n base m hnb (off + 1) rest
        (by simp only [List.length_cons] at hle; omega)
      have h1 : base + off + 1 = base + (off + 1) := by omega
      have h2 : n + off + 1 = n + (off + 1) := by omega
      rw [h1, h2, ih]

private theorem classicalExtValid_map_remapEF (n base m : Nat) (hnb : n ≤ base) :
    ∀ (off : Nat) (ds : List ClassicalForm), off + ds.length ≤ m →
      classicalExtValid (base + off) ds →
      classicalExtValid (n + off) (ds.map (remapEFVar n base m))
  | _, [], _, _ => trivial
  | off, D :: rest, hle, ⟨hD, hrest⟩ => by
      simp only [List.map_cons, classicalExtValid]
      simp only [List.length_cons] at hle
      refine ⟨maxVarSucc_remapEFVar_le n base m off hnb (by omega) D hD, ?_⟩
      have h1 : base + off + 1 = base + (off + 1) := by omega
      have h2 : n + off + 1 = n + (off + 1) := by omega
      rw [h1] at hrest
      rw [h2]
      exact classicalExtValid_map_remapEF n base m hnb (off + 1) rest (by omega) hrest

private theorem classicalExtSize_map_remapEF (n base m : Nat) :
    ∀ (b₁ b₂ : Nat) (ds : List ClassicalForm),
      classicalExtSize b₁ (ds.map (remapEFVar n base m)) = classicalExtSize b₂ ds
  | _, _, [] => rfl
  | b₁, b₂, D :: rest => by
      simp [classicalExtSize, size_remapEFVar, classicalExtSize_map_remapEF n base m (b₁ + 1) (b₂ + 1) rest]

/-- Normalize any `EFSeqProof target` so that its base variable equals `target.maxVarSucc`,
its extension count and total symbol size are unchanged, and every formula occurring anywhere
in the derivation has `maxVarSucc ≤ target.maxVarSucc + defs.length`. -/
def normalizeEF {target : ClassicalSequent} (π : EFSeqProof target) :
    EFSeqProof target where
  base := target.maxVarSucc
  defs := π.defs.map (remapEFVar target.maxVarSucc π.base π.defs.length)
  target_lt := Nat.le_refl _
  extValid := by
    have h := classicalExtValid_map_remapEF target.maxVarSucc π.base π.defs.length π.target_lt
      0 π.defs (by simp) (by simpa using π.extValid)
    simpa using h
  proof :=
    { steps := π.proof.steps.map (remapEFStep target.maxVarSucc π.base π.defs.length)
      valid := by
        have hhy := classicalExtHyps_map_remapEF target.maxVarSucc π.base π.defs.length π.target_lt
          0 π.defs (by simp)
        simp only [Nat.add_zero] at hhy
        have hv := lkStepsValid_map_remapEF target.maxVarSucc π.base π.defs.length
          (classicalExtHyps π.base π.defs) [] π.proof.steps π.proof.valid
        rw [hhy] at hv
        exact hv
      nonempty := fun h => π.proof.nonempty (List.map_eq_nil_iff.mp h)
      last_eq := by
        have hrun := lkRun_map_remapEF target.maxVarSucc π.base π.defs.length [] π.proof.steps
        simp only [List.map_nil] at hrun
        rw [hrun, List.length_map]
        have hpos : 0 < π.proof.steps.length := List.length_pos_of_ne_nil π.proof.nonempty
        have hlt : π.proof.steps.length - 1 < (lkRun [] π.proof.steps).length := by
          rw [lkRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
        have hlast := π.proof.last_eq
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hlast
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
        simp only [Option.map_some, Option.getD_some, hlast]
        have hlist : ∀ (fs : List ClassicalForm), ClassicalForm.listMaxVarSucc fs ≤ target.maxVarSucc →
            fs.map (remapEFVar target.maxVarSucc π.base π.defs.length) = fs := by
          intro fs
          induction fs with
          | nil => intro _; rfl
          | cons f rs ih =>
              intro hf
              simp only [List.map_cons]
              rw [remapEFVar_of_le _ _ _ f (Nat.le_trans (Nat.le_max_left _ _) hf),
                  ih (Nat.le_trans (Nat.le_max_right _ _) hf)]
        cases target with
        | mk lhs rhs =>
            simp only [remapEFSeq]
            rw [hlist lhs (Nat.le_max_left _ _), hlist rhs (Nat.le_max_right _ _)] }

/-- `normalizeEF` preserves `symbolSize` identically. -/
theorem normalizeEF_symbolSize {target : ClassicalSequent} (π : EFSeqProof target) :
    (normalizeEF π).symbolSize = π.symbolSize := by
  dsimp only [normalizeEF, EFSeqProof.symbolSize, LKDeriv.symbolSize]
  rw [classicalExtSize_map_remapEF target.maxVarSucc π.base π.defs.length _ π.base π.defs]
  have hrun := lkRun_map_remapEF target.maxVarSucc π.base π.defs.length [] π.proof.steps
  simp only [List.map_nil] at hrun
  rw [hrun]
  congr 1
  have hsz : ∀ S : ClassicalSequent,
      (remapEFSeq target.maxVarSucc π.base π.defs.length S).size = S.size := by
    intro ⟨lhs, rhs⟩
    have hlist : ∀ fs : List ClassicalForm,
        ClassicalForm.listSize (fs.map (remapEFVar target.maxVarSucc π.base π.defs.length)) =
          ClassicalForm.listSize fs := by
      intro fs; induction fs with
      | nil => rfl
      | cons f rs ih => simp [ClassicalForm.listSize, size_remapEFVar, ih]
    simp [remapEFSeq, ClassicalSequent.size, hlist]
  have hfold : ∀ (ls : List ClassicalSequent) (init : Nat),
      (ls.map (remapEFSeq target.maxVarSucc π.base π.defs.length)).foldl
        (fun acc S => acc + S.size) init =
        ls.foldl (fun acc S => acc + S.size) init := by
    intro ls; induction ls with
    | nil => intro init; rfl
    | cons S rs ih => intro init; simp only [List.map_cons, List.foldl_cons, hsz]; exact ih _
  congr 1
  exact hfold (lkRun [] π.proof.steps) 0

/-- `normalizeEF` enforces `proof.maxVarSucc ≤ target.maxVarSucc + defs.length`. -/
theorem normalizeEF_maxVarSucc {target : ClassicalSequent} (π : EFSeqProof target) :
    (normalizeEF π).proof.maxVarSucc ≤ target.maxVarSucc + (normalizeEF π).defs.length := by
  dsimp only [normalizeEF, LKDeriv.maxVarSucc]
  rw [List.length_map]
  have hrun := lkRun_map_remapEF target.maxVarSucc π.base π.defs.length [] π.proof.steps
  simp only [List.map_nil] at hrun
  rw [hrun]
  have hseq : ∀ S : ClassicalSequent,
      (remapEFSeq target.maxVarSucc π.base π.defs.length S).maxVarSucc ≤
        target.maxVarSucc + π.defs.length := by
    intro ⟨lhs, rhs⟩
    have hlist : ∀ fs : List ClassicalForm,
        ClassicalForm.listMaxVarSucc (fs.map (remapEFVar target.maxVarSucc π.base π.defs.length)) ≤
          target.maxVarSucc + π.defs.length := by
      intro fs; induction fs with
      | nil => simp [ClassicalForm.listMaxVarSucc]
      | cons f rs ih => exact Nat.max_le.mpr ⟨maxVarSucc_remapEFVar_all _ _ _ f, ih⟩
    exact Nat.max_le.mpr ⟨hlist lhs, hlist rhs⟩
  have hfold : ∀ (ls : List ClassicalSequent) (init : Nat),
      init ≤ target.maxVarSucc + π.defs.length →
      (ls.map (remapEFSeq target.maxVarSucc π.base π.defs.length)).foldl
        (fun acc S => max acc S.maxVarSucc) init ≤ target.maxVarSucc + π.defs.length := by
    intro ls; induction ls with
    | nil => intro _ hi; exact hi
    | cons S rs ih =>
        intro init hi
        simp only [List.map_cons, List.foldl_cons]
        exact ih _ (Nat.max_le.mpr ⟨hi, hseq S⟩)
  exact hfold (lkRun [] π.proof.steps) 0 (Nat.zero_le _)

/-! ### Dual-Rail Monotone Extension Variables for `EF → MEF` -/

/-- Starting variable index for the dual-rail extension table (placed right after `mefTHDefs`). -/
def drBase (n h : Nat) : Nat :=
  n + (mefTHDefs n n h).length

/-- Variable index of the positive rail `p_{k, j}` representing classical extension `e_{n+j}` on
slice `k`. -/
def drPosIdx (n h m k j : Nat) : Nat :=
  drBase n h + k * (2 * m) + 2 * j

/-- Variable index of the negative rail `q_{k, j}` representing `¬e_{n+j}` on slice `k`. -/
def drNegIdx (n h m k j : Nat) : Nat :=
  drBase n h + k * (2 * m) + 2 * j + 1

/-- Positive-rail leaf map for slice `k`: base variables `< n` stay `inputLeaf n v`, while
classical extension variable `n + j` maps to `.var (drPosIdx n h m k j)`. -/
def drPosVar (n h m k v : Nat) : MonoForm :=
  if v < n then inputLeaf n v else .var (drPosIdx n h m k (v - n))

/-- Negative-rail leaf map for slice `k`: base variables `< n` map to `mefTHDel n h v k`, while
classical extension variable `n + j` maps to `.var (drNegIdx n h m k j)`. -/
def drNegVar (n h m k v : Nat) : MonoForm :=
  if v < n then mefTHDel n h v k else .var (drNegIdx n h m k (v - n))

/-- Every `drPosVar` has size `1`. -/
@[simp] theorem drPosVar_size (n h m k v : Nat) : (drPosVar n h m k v).size = 1 := by
  unfold drPosVar; split
  · exact (inputLeaf_size_maxVar n v).1
  · rfl

/-- Every `drNegVar` has size `1`. -/
@[simp] theorem drNegVar_size (n h m k v : Nat) : (drNegVar n h m k v).size = 1 := by
  unfold drNegVar; split
  · exact punctWire_size _ _ _ _ _
  · rfl

/-- Dual-rail monotone extension definitions for a single slice `k` from classical extension list
`ds` (`m = ds.length`): emits `[T_k(D_j), F_k(D_j)]` for each `D_j ∈ ds`. -/
def drSliceDefs (n h m k : Nat) (ds : List ClassicalForm) : List MonoForm :=
  ds.flatMap fun D =>
    [dualTrans (drPosVar n h m k) (drNegVar n h m k) true D,
     dualTrans (drPosVar n h m k) (drNegVar n h m k) false D]

/-- Length of `drSliceDefs` is `2 * ds.length`. -/
@[simp] theorem drSliceDefs_length (n h m k : Nat) (ds : List ClassicalForm) :
    (drSliceDefs n h m k ds).length = 2 * ds.length := by
  unfold drSliceDefs
  induction ds with
  | nil => simp
  | cons _ rest ih => simp [ih]; omega

/-- Combined dual-rail monotone extension definitions across all `2 ^ h + 1` slices
`k = 0 .. 2 ^ h`. -/
def drAllDefs (n h : Nat) (ds : List ClassicalForm) : List MonoForm :=
  (List.range (2 ^ h + 1)).flatMap fun k => drSliceDefs n h ds.length k ds

/-- Complete `MEF` extension table for `ef_poly_simulated_by_mef`: the shared threshold circuits
`mefTHDefs n n h` followed by the dual-rail definitions `drAllDefs n h ds`. -/
def mefEFDefs (n h : Nat) (ds : List ClassicalForm) : List MonoForm :=
  mefTHDefs n n h ++ drAllDefs n h ds

/-- Helper: variable bound for `drPosVar` and `drNegVar` on `v < n + j` (for `n ≤ 2 ^ h`). -/
private theorem drVars_maxVarSucc_le {n h m k j v : Nat} (hnh : n ≤ 2 ^ h) (hv : v < n + j) :
    (drPosVar n h m k v).maxVarSucc ≤ drPosIdx n h m k j ∧
    (drNegVar n h m k v).maxVarSucc ≤ drPosIdx n h m k j := by
  have hbase_le : drBase n h ≤ drPosIdx n h m k j := by
    dsimp only [drPosIdx]; omega
  by_cases hlt : v < n
  · have h1 : (inputLeaf n v).maxVarSucc ≤ n := (inputLeaf_size_maxVar n v).2
    have h2 : (mefTHDel n h v k).maxVarSucc ≤ drBase n h := by
      have hv_pow : v < 2 ^ h := Nat.lt_of_lt_of_le hlt hnh
      have hpw := punctWire_maxVarSucc_le (base := n) (h := h) (idx := v) (d := h) (k := k)
        (Nat.le_refl _)
      dsimp only [mefTHDel, drBase, punctBase, pathVarCount] at hpw ⊢
      rw [mefTHDefs_length]
      have hmul : (v + 1) * ((h + 1) * pathLevelStride h) ≤
          2 ^ h * ((h + 1) * pathLevelStride h) := Nat.mul_le_mul_right _ (by omega)
      have hadd : (v + 1) * ((h + 1) * pathLevelStride h) =
          v * ((h + 1) * pathLevelStride h) + (h + 1) * pathLevelStride h := by ring
      dsimp only [pathVarCount]
      omega
    have hn_dr : n ≤ drBase n h := by dsimp only [drBase]; omega
    simp only [drPosVar, drNegVar, hlt, ↓reduceIte]
    exact ⟨by omega, by omega⟩
  · simp only [drPosVar, drNegVar, hlt, ↓reduceIte, MonoForm.maxVarSucc, drPosIdx, drNegIdx]
    omega

/-- Helper: `monoExtValid` for a single slice `drSliceDefs`. -/
private theorem monoExtValid_drSliceDefs {n h m k : Nat} (hnh : n ≤ 2 ^ h) :
    ∀ (off : Nat) (ds : List ClassicalForm),
      classicalExtValid (n + off) ds →
      monoExtValid (drBase n h + k * (2 * m) + 2 * off) (drSliceDefs n h m k ds)
  | _, [], _ => trivial
  | off, D :: rest, ⟨hD, hrest⟩ => by
      simp only [drSliceDefs, List.flatMap_cons, List.cons_append, List.nil_append, monoExtValid]
      have hT : (dualTrans (drPosVar n h m k) (drNegVar n h m k) true D).maxVarSucc ≤
          drPosIdx n h m k off :=
        maxVarSucc_dualTrans_le true D fun v hv =>
          drVars_maxVarSucc_le hnh (Nat.lt_of_lt_of_le hv hD)
      have hF : (dualTrans (drPosVar n h m k) (drNegVar n h m k) false D).maxVarSucc ≤
          drPosIdx n h m k off :=
        maxVarSucc_dualTrans_le false D fun v hv =>
          drVars_maxVarSucc_le hnh (Nat.lt_of_lt_of_le hv hD)
      dsimp only [drPosIdx] at hT hF
      have hnext := monoExtValid_drSliceDefs (m := m) (k := k) hnh (off + 1) rest (by
        have heq : n + off + 1 = n + (off + 1) := by omega
        rwa [← heq])
      have hidx : drBase n h + k * (2 * m) + 2 * off + 1 + 1 =
          drBase n h + k * (2 * m) + 2 * (off + 1) := by omega
      rw [hidx]
      exact ⟨hT, by omega, hnext⟩

/-- Acyclicity (`monoExtValid`) of the complete `MEF` extension table `mefEFDefs n h ds`. -/
theorem monoExtValid_mefEFDefs {n h : Nat} {ds : List ClassicalForm}
    (hnh : n ≤ 2 ^ h) (hval : classicalExtValid n ds) :
    monoExtValid n (mefEFDefs n h ds) := by
  unfold mefEFDefs
  rw [monoExtValid_append]
  refine ⟨monoExtValid_mefTHDefs (Nat.le_refl n), ?_⟩
  change monoExtValid (drBase n h) (drAllDefs n h ds)
  unfold drAllDefs
  have hrec : ∀ (K : Nat),
      monoExtValid (drBase n h)
        ((List.range K).flatMap fun k => drSliceDefs n h ds.length k ds) := by
    intro K
    induction K with
    | zero => simp [monoExtValid]
    | succ K' ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, monoExtValid_append]
        refine ⟨ih, ?_⟩
        have hlen : ((List.range K').flatMap fun k => drSliceDefs n h ds.length k ds).length =
            K' * (2 * ds.length) := by
          have hfm : ∀ (xs : List Nat),
              (xs.flatMap fun k => drSliceDefs n h ds.length k ds).length =
                xs.length * (2 * ds.length) := by
            intro xs; induction xs with
            | nil => simp
            | cons _ rs ihr =>
                simp only [List.flatMap_cons, List.length_append, drSliceDefs_length, ihr,
                  List.length_cons]; ring
          rw [hfm, List.length_range]
        rw [hlen]
        have h1 := monoExtValid_drSliceDefs (m := ds.length) (k := K') hnh 0 ds (by simpa using hval)
        simpa using h1
  exact hrec (2 ^ h + 1)

/-- Helper: `monoExtSize` of a single slice `drSliceDefs` is `≤ 2 * classicalExtSize`. -/
private theorem monoExtSize_drSliceDefs_le (n h m k : Nat) :
    ∀ (b₁ b₂ : Nat) (ds : List ClassicalForm),
      monoExtSize b₁ (drSliceDefs n h m k ds) ≤ 2 * classicalExtSize b₂ ds
  | _, _, [] => by simp [drSliceDefs, monoExtSize, classicalExtSize]
  | b₁, b₂, D :: rest => by
      simp only [drSliceDefs, List.flatMap_cons, List.cons_append, List.nil_append,
        monoExtSize, classicalExtSize]
      have hT : (dualTrans (drPosVar n h m k) (drNegVar n h m k) true D).size ≤ D.size := by
        simpa using size_dualTrans_le (B := 1) (Nat.le_refl 1) true D
          (fun v _ => ⟨by simp, by simp⟩)
      have hF : (dualTrans (drPosVar n h m k) (drNegVar n h m k) false D).size ≤ D.size := by
        simpa using size_dualTrans_le (B := 1) (Nat.le_refl 1) false D
          (fun v _ => ⟨by simp, by simp⟩)
      have hr := monoExtSize_drSliceDefs_le n h m k (b₁ + 1 + 1) (b₂ + 1) rest
      dsimp only [drSliceDefs] at hr
      omega

/-- Helper: `monoExtSize` across append. -/
private theorem monoExtSize_append (base : Nat) (d₁ d₂ : List MonoForm) :
    monoExtSize base (d₁ ++ d₂) = monoExtSize base d₁ + monoExtSize (base + d₁.length) d₂ := by
  induction d₁ generalizing base with
  | nil => simp [monoExtSize]
  | cons D rest ih =>
      simp only [List.cons_append, monoExtSize, ih, List.length_cons]
      have h : base + 1 + rest.length = base + (rest.length + 1) := by omega
      rw [h]; omega

/-- Strictly polynomial symbol-size bound for `mefEFDefs n h ds`. -/
theorem monoExtSize_mefEFDefs_le (n h : Nat) (ds : List ClassicalForm) :
    monoExtSize n (mefEFDefs n h ds) ≤
      128 * (2 ^ h) ^ 4 + (2 ^ h + 1) * (2 * classicalExtSize n ds) := by
  unfold mefEFDefs
  rw [monoExtSize_append]
  have h1 := monoExtSize_mefTHDefs_le n n h
  have h2 : ∀ (K b : Nat),
      monoExtSize b ((List.range K).flatMap fun k => drSliceDefs n h ds.length k ds) ≤
        K * (2 * classicalExtSize n ds) := by
    intro K
    induction K with
    | zero => intro b; simp [monoExtSize]
    | succ K' ih =>
        intro b
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, monoExtSize_append]
        have ha := ih b
        have hb := monoExtSize_drSliceDefs_le n h ds.length K'
          (b + ((List.range K').flatMap fun k => drSliceDefs n h ds.length k ds).length) n ds
        have hmul : (K' + 1) * (2 * classicalExtSize n ds) =
            K' * (2 * classicalExtSize n ds) + 2 * classicalExtSize n ds := by ring
        omega
  have h3 := h2 (2 ^ h + 1) (n + (mefTHDefs n n h).length)
  dsimp only [drAllDefs]
  omega

/-- Membership of the dual-rail defining sequents `p_{k,j} ↔ T_k(ds[j])` and
`q_{k,j} ↔ F_k(ds[j])` in `monoExtHyps n (mefEFDefs n h ds)`. -/
theorem mem_mefEFHyps_dualRail {n h k j : Nat} {ds : List ClassicalForm}
    (hk : k ≤ 2 ^ h) (hj : j < ds.length) :
    let m := ds.length
    let p := MonoForm.var (drPosIdx n h m k j)
    let q := MonoForm.var (drNegIdx n h m k j)
    let T := dualTrans (drPosVar n h m k) (drNegVar n h m k) true (ds[j]'hj)
    let F := dualTrans (drPosVar n h m k) (drNegVar n h m k) false (ds[j]'hj)
    ⟨[p], [T]⟩ ∈ monoExtHyps n (mefEFDefs n h ds) ∧
    ⟨[T], [p]⟩ ∈ monoExtHyps n (mefEFDefs n h ds) ∧
    ⟨[q], [F]⟩ ∈ monoExtHyps n (mefEFDefs n h ds) ∧
    ⟨[F], [q]⟩ ∈ monoExtHyps n (mefEFDefs n h ds) := by
  dsimp only
  unfold mefEFDefs
  rw [monoExtHyps_append]
  set m := ds.length
  set allDR := drAllDefs n h ds
  have hlen_slice : ∀ k', (drSliceDefs n h m k' ds).length = 2 * m :=
    fun k' => drSliceDefs_length n h m k' ds
  -- Helper: lookup inside `drAllDefs`
  have hlen_dr : ∀ (K : Nat),
      ((List.range K).flatMap fun k' => drSliceDefs n h m k' ds).length = K * (2 * m) := by
    intro K; induction K with
    | zero => simp
    | succ K' ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append, ih, hlen_slice]
        ring
  have hlookup_slice : ∀ (K k' slot : Nat) (hk' : k' < K) (hslot : slot < 2 * m),
      let xs := (List.range K).flatMap fun r => drSliceDefs n h m r ds
      let sl := drSliceDefs n h m k' ds
      xs[k' * (2 * m) + slot]'(by
        dsimp only [xs]; rw [hlen_dr]
        have h1 : (k' + 1) * (2 * m) ≤ K * (2 * m) := Nat.mul_le_mul_right _ (by omega)
        have h2 : (k' + 1) * (2 * m) = k' * (2 * m) + 2 * m := by ring
        omega) = sl[slot]'(by dsimp only [sl]; rw [hlen_slice]; exact hslot) := by
    intro K
    induction K with
    | zero => intro _ _ hk'; omega
    | succ K' ih =>
        intro k' slot hk' hslot
        dsimp only
        have hsplit : (List.range (K' + 1)).flatMap (fun r => drSliceDefs n h m r ds) =
            (List.range K').flatMap (fun r => drSliceDefs n h m r ds) ++ drSliceDefs n h m K' ds := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
        by_cases hlt : k' < K'
        · have hpos : k' * (2 * m) + slot <
              ((List.range K').flatMap fun r => drSliceDefs n h m r ds).length := by
            rw [hlen_dr]
            have h1 : (k' + 1) * (2 * m) ≤ K' * (2 * m) := Nat.mul_le_mul_right _ (by omega)
            have h2 : (k' + 1) * (2 * m) = k' * (2 * m) + 2 * m := by ring
            omega
          simp only [hsplit]
          rw [List.getElem_append_left hpos]
          exact ih k' slot hlt hslot
        · have heq : k' = K' := by omega
          subst heq
          have hge : ((List.range k').flatMap fun r => drSliceDefs n h m r ds).length ≤
              k' * (2 * m) + slot := by rw [hlen_dr]; omega
          simp only [hsplit]
          rw [List.getElem_append_right hge]
          congr 1; rw [hlen_dr]; omega
  -- Helper: lookup `2 * j` and `2 * j + 1` inside `drSliceDefs`
  have hlookup_pair : ∀ (ls : List ClassicalForm) (i : Nat) (hi : i < ls.length),
      let sl := drSliceDefs n h m k ls
      sl[2 * i]'(by dsimp only [sl]; rw [drSliceDefs_length]; omega) =
        dualTrans (drPosVar n h m k) (drNegVar n h m k) true (ls[i]'hi) ∧
      sl[2 * i + 1]'(by dsimp only [sl]; rw [drSliceDefs_length]; omega) =
        dualTrans (drPosVar n h m k) (drNegVar n h m k) false (ls[i]'hi) := by
    intro ls
    induction ls with
    | nil => intro _ hi; cases hi
    | cons D rest ih =>
        intro i hi
        cases i with
        | zero => simp [drSliceDefs]
        | succ i' =>
            have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
            have hsub := ih i' hi'
            dsimp only [drSliceDefs, List.flatMap_cons, List.cons_append, List.nil_append] at hsub ⊢
            have h1 : 2 * (i' + 1) = (2 * i' + 1) + 1 := by omega
            have h2 : 2 * (i' + 1) + 1 = (2 * i' + 1 + 1) + 1 := by omega
            constructor
            · simpa [h1] using hsub.1
            · simpa [h2] using hsub.2
  have hidx_p : k * (2 * m) + 2 * j < allDR.length := by
    dsimp only [allDR, drAllDefs]; rw [hlen_dr]
    have h1 : (k + 1) * (2 * m) ≤ (2 ^ h + 1) * (2 * m) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (k + 1) * (2 * m) = k * (2 * m) + 2 * m := by ring
    omega
  have hidx_q : k * (2 * m) + (2 * j + 1) < allDR.length := by
    dsimp only [allDR, drAllDefs]; rw [hlen_dr]
    have h1 : (k + 1) * (2 * m) ≤ (2 ^ h + 1) * (2 * m) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (k + 1) * (2 * m) = k * (2 * m) + 2 * m := by ring
    omega
  have hget_p : allDR[k * (2 * m) + 2 * j]'hidx_p =
      dualTrans (drPosVar n h m k) (drNegVar n h m k) true (ds[j]'hj) := by
    have h1 := hlookup_slice (2 ^ h + 1) k (2 * j) (by omega) (by omega)
    have h2 := (hlookup_pair ds j hj).1
    exact Eq.trans h1 h2
  have hget_q : allDR[k * (2 * m) + (2 * j + 1)]'hidx_q =
      dualTrans (drPosVar n h m k) (drNegVar n h m k) false (ds[j]'hj) := by
    have h1 := hlookup_slice (2 ^ h + 1) k (2 * j + 1) (by omega) (by omega)
    have h2 := (hlookup_pair ds j hj).2
    exact Eq.trans h1 h2
  have hmp := mem_monoExtHyps_of_getElem (base := drBase n h) hidx_p
  have hmq := mem_monoExtHyps_of_getElem (base := drBase n h) hidx_q
  rw [hget_p] at hmp
  rw [hget_q] at hmq
  have hp_eq : drBase n h + (k * (2 * m) + 2 * j) = drPosIdx n h m k j := by
    dsimp only [drPosIdx]; omega
  have hq_eq : drBase n h + (k * (2 * m) + (2 * j + 1)) = drNegIdx n h m k j := by
    dsimp only [drNegIdx]; omega
  rw [hp_eq] at hmp
  rw [hq_eq] at hmq
  exact ⟨List.mem_append_right _ hmp.1, List.mem_append_right _ hmp.2,
         List.mem_append_right _ hmq.1, List.mem_append_right _ hmq.2⟩

/-- Cached variable-level slice-complement targets for `MEF` on slice `k` for variables
`0 .. vMax - 1`. -/
def mefSliceVarCache (n h m k vMax : Nat) : List MonoSequent :=
  (List.range vMax).flatMap fun v =>
    [⟨[mefTH n h k, drPosVar n h m k v, drNegVar n h m k v], [mefTH n h (k + 1)]⟩,
     ⟨[mefTH n h k], [drPosVar n h m k v, drNegVar n h m k v, mefTH n h (k + 1)]⟩]

/-- Helper: derive all `2 * n` base-variable slice-complement targets (`v < n`) in
`mefSliceVarCache n h m k n` in `≤ 2 * n * (mefSlicePathSteps h + 1)` lines! -/
private theorem mef_sliceVarCache_base {n h m k w : Nat} {ds : List ClassicalForm}
    (hnh : n ≤ 2 ^ h) (hw : mefTHWidth h ≤ w) :
    MLKDerivesAll (monoExtHyps n (mefEFDefs n h ds)) [] w
      (mefSliceVarCache n h m k n) (2 * n * (mefSlicePathSteps h + 1)) := by
  have hhyps : ∀ S ∈ monoExtHyps n (mefTHDefs n n h), S ∈ monoExtHyps n (mefEFDefs n h ds) := by
    intro S hS
    unfold mefEFDefs; rw [monoExtHyps_append]; exact List.mem_append_left _ hS
  have hlen : (mefSliceVarCache n h m k n).length = 2 * n := by
    unfold mefSliceVarCache
    have hfm : ∀ (xs : List Nat), (xs.flatMap fun v =>
        [(⟨[mefTH n h k, drPosVar n h m k v, drNegVar n h m k v], [mefTH n h (k + 1)]⟩ : MonoSequent),
         (⟨[mefTH n h k], [drPosVar n h m k v, drNegVar n h m k v, mefTH n h (k + 1)]⟩ : MonoSequent)]).length =
        2 * xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons _ rest ih => simp [ih]; omega
    rw [hfm, List.length_range]
  have hall := MLKDerivesAll.of_forall (hyps := monoExtHyps n (mefEFDefs n h ds))
    (avail := []) (w := w) (s := mefSlicePathSteps h + 1) (mefSliceVarCache n h m k n)
    fun T hT => by
      obtain ⟨v, hv_rng, hTv⟩ := List.mem_flatMap.mp hT
      have hv_lt : v < n := List.mem_range.mp hv_rng
      have hv_pow : v < 2 ^ h := Nat.lt_of_lt_of_le hv_lt hnh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hTv
      rcases hTv with rfl | rfl
      · have hpos := (mef_slice_duality_pos hhyps hv_pow (k := k) (avail := [])).mono
          hw (Nat.le_refl _)
        simp only [drPosVar, drNegVar, hv_lt, ↓reduceIte]
        exact MLKDerives.struct
          (Γ' := [mefTH n h k, inputLeaf n v, mefTHDel n h v k])
          (Δ' := [mefTH n h (k + 1)]) hpos
          (fun x hx => List.mem_cons_of_mem _ hx) (fun x hx => hx)
          (by have hl := (inputLeaf_size_maxVar n v).1
              simp only [MonoSequent.size, MonoForm.listSize, hl, treeWire_size, punctWire_size,
                mefTHWidth] at hw ⊢; omega)
      · have hneg := (mef_slice_duality_neg_any hhyps hv_pow (k := k) (avail := [])).mono
          hw (Nat.le_refl _)
        simp only [drPosVar, drNegVar, hv_lt, ↓reduceIte]
        exact MLKDerives.struct (Γ' := [mefTH n h k])
          (Δ' := [inputLeaf n v, mefTHDel n h v k, mefTH n h (k + 1)]) hneg
          (fun x hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx']; exact List.mem_cons_of_mem _ List.mem_cons_self)
          (by have hl := (inputLeaf_size_maxVar n v).1
              simp only [MonoSequent.size, MonoForm.listSize, hl, treeWire_size, punctWire_size,
                mefTHWidth] at hw ⊢; omega)
  rwa [hlen] at hall

/-- Helper: inductively extend `mefSliceVarCache` across extension variables `n + 0 .. n + j - 1`
in `≤ 2 * n * (mefSlicePathSteps h + 1) + j * (20 * Dmax + 24)` lines! -/
private theorem mef_sliceVarCache_ext {n h k Dmax w : Nat} {ds : List ClassicalForm}
    (hnh : n ≤ 2 ^ h) (hk : k ≤ 2 ^ h) (hval : classicalExtValid n ds)
    (hDmax : ∀ D ∈ ds, D.size ≤ Dmax) (hw : mefTHWidth h + 4 * Dmax + 32 ≤ w) :
    ∀ (j : Nat), j ≤ ds.length →
      MLKDerivesAll (monoExtHyps n (mefEFDefs n h ds)) [] w
        (mefSliceVarCache n h ds.length k (n + j))
        (2 * n * (mefSlicePathSteps h + 1) + j * (20 * Dmax + 24))
  | 0, _ => by
      simpa using mef_sliceVarCache_base (m := ds.length) (k := k) (ds := ds) hnh (by omega)
  | j + 1, hj => by
      set m := ds.length
      set hyps := monoExtHyps n (mefEFDefs n h ds)
      have ih := mef_sliceVarCache_ext (k := k) (Dmax := Dmax) (w := w) hnh hk hval hDmax hw j
        (by omega)
      have hj_lt : j < m := by omega
      set D := ds[j]'hj_lt
      -- Extract `D.maxVarSucc ≤ n + j` from `classicalExtValid n ds`!
      have hD_max : D.maxVarSucc ≤ n + j := by
        have hget : ∀ (base : Nat) (ls : List ClassicalForm) (i : Nat) (hi : i < ls.length),
            classicalExtValid base ls → (ls[i]'hi).maxVarSucc ≤ base + i := by
          intro base ls
          induction ls generalizing base with
          | nil => intro _ hi _; cases hi
          | cons X rs ihr =>
              intro i hi ⟨hX, hrs⟩
              cases i with
              | zero => simpa using hX
              | succ i' =>
                  have hsub := ihr (base + 1) i' (Nat.lt_of_succ_lt_succ hi) hrs
                  have : base + 1 + i' = base + (i' + 1) := by omega
                  rwa [this] at hsub
        exact hget n ds j hj_lt hval
      have hD_sz : D.size ≤ Dmax := hDmax D (List.getElem_mem hj_lt)
      set avail' := mefSliceVarCache n h m k (n + j)
      have ⟨hE_D, hL_D⟩ := mlk_dualTrans_both (hyps := hyps) (avail := avail')
        (posVar := drPosVar n h m k) (negVar := drNegVar n h m k)
        (thK := mefTH n h k) (thK1 := mefTH n h (k + 1))
        (m := n + j) (B := 1) (Wth := 1) (w := w) (sVar := 0)
        (Nat.le_refl 1) (by simp) (by simp) (fun v _ => ⟨by simp, by simp⟩)
        (fun v hv => MLKDerives.of_mem (by
          unfold avail' mefSliceVarCache
          exact List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_cons_self⟩))
        (fun v hv => MLKDerives.of_mem (by
          unfold avail' mefSliceVarCache
          exact List.mem_flatMap.mpr
            ⟨v, List.mem_range.mpr hv, List.mem_cons_of_mem _ List.mem_cons_self⟩))
        D hD_max (by omega)
      have ⟨hp_fwd, hp_bwd, hq_fwd, hq_bwd⟩ := mem_mefEFHyps_dualRail (n := n) (h := h)
        (ds := ds) hk hj_lt
      set p := MonoForm.var (drPosIdx n h m k j)
      set q := MonoForm.var (drNegIdx n h m k j)
      set TD := dualTrans (drPosVar n h m k) (drNegVar n h m k) true D
      set FD := dualTrans (drPosVar n h m k) (drNegVar n h m k) false D
      have hp_sz : p.size = 1 := rfl
      have hq_sz : q.size = 1 := rfl
      have hTD_sz : TD.size ≤ Dmax := by
        have := size_dualTrans_le (posVar := drPosVar n h m k) (negVar := drNegVar n h m k)
          (B := 1) (Nat.le_refl 1) true D (fun v _ => ⟨by simp, by simp⟩)
        dsimp only [TD]; omega
      have hFD_sz : FD.size ≤ Dmax := by
        have := size_dualTrans_le (posVar := drPosVar n h m k) (negVar := drNegVar n h m k)
          (B := 1) (Nat.le_refl 1) false D (fun v _ => ⟨by simp, by simp⟩)
        dsimp only [FD]; omega
      -- Step A: `mefTH k, p, q ⊢ mefTH (k+1)` by cutting `p ⊢ TD` and `q ⊢ FD` with `hE_D`!
      have hp1 := MLKDerives.hyp (avail := avail') (w := w) hp_fwd
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz]; omega)
      have hq1 := MLKDerives.hyp (avail := avail') (w := w) hq_fwd
        (by simp only [MonoSequent.size, MonoForm.listSize, hq_sz]; omega)
      have hp1w := MLKDerives.struct (Γ' := [mefTH n h k, p, FD]) (Δ' := [TD, mefTH n h (k + 1)])
        hp1 (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz, treeWire_size]; omega)
      have hEw1 := MLKDerives.struct (Γ' := [TD, mefTH n h k, p, FD]) (Δ' := [mefTH n h (k + 1)])
        hE_D (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (fun x hx => hx)
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz, treeWire_size]; omega)
      have hcutE1 := MLKDerives.cut TD hp1w hEw1
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz, treeWire_size]; omega)
      have hq1w := MLKDerives.struct (Γ' := [mefTH n h k, p, q]) (Δ' := [FD, mefTH n h (k + 1)])
        hq1 (fun x hx => by
          rw [List.mem_singleton.mp hx]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz, hq_sz, treeWire_size]; omega)
      have hcutE1w := MLKDerives.struct (Γ' := [FD, mefTH n h k, p, q]) (Δ' := [mefTH n h (k + 1)])
        hcutE1 (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rw [List.mem_singleton.mp hx2]; exact List.mem_cons_self)
        (fun x hx => hx)
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz, hq_sz, treeWire_size]; omega)
      have hE_new := MLKDerives.cut FD hq1w hcutE1w
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz, hq_sz, treeWire_size]; omega)
      -- Step B: `mefTH k ⊢ p, q, mefTH (k+1)` by cutting `hL_D` with `TD ⊢ p` and `FD ⊢ q`!
      have hp2 := MLKDerives.hyp (avail := avail') (w := w) hp_bwd
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz]; omega)
      have hq2 := MLKDerives.hyp (avail := avail') (w := w) hq_bwd
        (by simp only [MonoSequent.size, MonoForm.listSize, hq_sz]; omega)
      have hLw1 := MLKDerives.struct (Γ' := [mefTH n h k]) (Δ' := [TD, p, FD, mefTH n h (k + 1)])
        hL_D (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz, treeWire_size]; omega)
      have hp2w := MLKDerives.struct (Γ' := [TD, mefTH n h k]) (Δ' := [p, FD, mefTH n h (k + 1)])
        hp2 (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz, treeWire_size]; omega)
      have hcutL1 := MLKDerives.cut TD hLw1 hp2w
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz, treeWire_size]; omega)
      have hcutL1w := MLKDerives.struct (Γ' := [mefTH n h k]) (Δ' := [FD, p, q, mefTH n h (k + 1)])
        hcutL1 (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx2]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz, hq_sz, treeWire_size]; omega)
      have hq2w := MLKDerives.struct (Γ' := [FD, mefTH n h k]) (Δ' := [p, q, mefTH n h (k + 1)])
        hq2 (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz, hq_sz, treeWire_size]; omega)
      have hL_new := MLKDerives.cut FD hcutL1w hq2w
        (by simp only [MonoSequent.size, MonoForm.listSize, hp_sz, hq_sz, treeWire_size]; omega)
      -- Combine `[hE_new, hL_new]` with `ih`!
      have hv_eq : drPosVar n h m k (n + j) = p ∧ drNegVar n h m k (n + j) = q := by
        have hnot : ¬ (n + j < n) := by omega
        have hsub : n + j - n = j := by omega
        simp [drPosVar, drNegVar, hnot, hsub, p, q]
      have hpair : MLKDerivesAll hyps avail' w
          [⟨[mefTH n h k, drPosVar n h m k (n + j), drNegVar n h m k (n + j)], [mefTH n h (k + 1)]⟩,
           ⟨[mefTH n h k], [drPosVar n h m k (n + j), drNegVar n h m k (n + j), mefTH n h (k + 1)]⟩]
          (20 * Dmax + 24) := by
        rw [hv_eq.1, hv_eq.2]
        have h1 : MLKDerives hyps avail' w ⟨[mefTH n h k, p, q], [mefTH n h (k + 1)]⟩
            (10 * Dmax + 12) := hE_new.mono (Nat.le_refl _) (by
          have : D.size * (0 + 10) ≤ 10 * Dmax := by omega
          omega)
        have h2 : MLKDerives hyps (⟨[mefTH n h k, p, q], [mefTH n h (k + 1)]⟩ :: avail') w
            ⟨[mefTH n h k], [p, q, mefTH n h (k + 1)]⟩ (10 * Dmax + 12) :=
          (hL_new.mono_avail (fun x hx => List.mem_cons_of_mem _ hx)).mono
            (Nat.le_refl _) (by
              have : D.size * (0 + 10) ≤ 10 * Dmax := by omega
              omega)
        exact (mlkDerivesAll_cons h1 (mlkDerivesAll_cons h2 (MLKDerivesAll.nil))).mono
          (Nat.le_refl _) (by omega)
      have hsplit : mefSliceVarCache n h m k (n + (j + 1)) =
          avail' ++
          [⟨[mefTH n h k, drPosVar n h m k (n + j), drNegVar n h m k (n + j)], [mefTH n h (k + 1)]⟩,
           ⟨[mefTH n h k], [drPosVar n h m k (n + j), drNegVar n h m k (n + j), mefTH n h (k + 1)]⟩] := by
        dsimp only [mefSliceVarCache, avail']
        have hadd : n + (j + 1) = (n + j) + 1 := by omega
        rw [hadd, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      rw [hsplit]
      have hcomb := MLKDerivesAll.append ih (by simpa [avail'] using hpair)
      refine hcomb.mono (Nat.le_refl _) ?_
      have hmul : (j + 1) * (20 * Dmax + 24) = j * (20 * Dmax + 24) + (20 * Dmax + 24) := by ring
      omega

/-- Helper: every classical extension definition `D ∈ ds` has `D.size ≤ classicalExtSize b ds`,
and `ds.length ≤ classicalExtSize b ds`. -/
private theorem classicalExtSize_bounds :
    ∀ (b : Nat) (ds : List ClassicalForm),
      ds.length ≤ classicalExtSize b ds ∧ ∀ D ∈ ds, D.size ≤ classicalExtSize b ds
  | _, [] => ⟨Nat.le_refl 0, fun _ h => nomatch h⟩
  | b, D :: rest => by
      have ⟨hl, hmem⟩ := classicalExtSize_bounds (b + 1) rest
      simp only [classicalExtSize, List.length_cons]
      refine ⟨by omega, fun X hX => ?_⟩
      rcases List.mem_cons.mp hX with rfl | hXr
      · omega
      · have := hmem X hXr; omega

/-- Helper: translate any classical hypothesis `H ∈ classicalExtHyps n ds` into a 2-line `MEF`
derivation from `monoExtHyps n (mefEFDefs n h ds)`. -/
private theorem mef_translate_extHyp {n h k Dmax w : Nat} {ds : List ClassicalForm}
    {avail : List MonoSequent} (hk : k ≤ 2 ^ h) (hDmax : ∀ D ∈ ds, D.size ≤ Dmax)
    (hw : 2 * Dmax + 8 ≤ w) :
    ∀ H ∈ classicalExtHyps n ds,
      MLKDerives (monoExtHyps n (mefEFDefs n h ds)) avail w
        (sliceGuardSeq (drPosVar n h ds.length k) (drNegVar n h ds.length k)
          (mefTH n h k) (mefTH n h (k + 1)) H) 2 := by
  have hmem_idx : ∀ (base : Nat) (ls : List ClassicalForm) (H : ClassicalSequent),
      H ∈ classicalExtHyps base ls →
      ∃ j, ∃ hj : j < ls.length,
        H = ⟨[.var (base + j)], [ls[j]'hj]⟩ ∨ H = ⟨[ls[j]'hj], [.var (base + j)]⟩ := by
    intro base ls
    induction ls generalizing base with
    | nil => intro _ h; cases h
    | cons D rest ih =>
        intro H hH
        simp only [classicalExtHyps, List.mem_cons] at hH
        rcases hH with rfl | rfl | hr
        · exact ⟨0, Nat.succ_pos _, Or.inl (by simp)⟩
        · exact ⟨0, Nat.succ_pos _, Or.inr (by simp)⟩
        · obtain ⟨j, hj, hcase⟩ := ih (base + 1) H hr
          have hadd : base + 1 + j = base + (j + 1) := by omega
          rw [hadd] at hcase
          exact ⟨j + 1, Nat.succ_lt_succ hj, hcase⟩
  intro H hH
  obtain ⟨j, hj, hcase⟩ := hmem_idx n ds H hH
  have ⟨hp_fwd, hp_bwd, _, _⟩ := mem_mefEFHyps_dualRail (n := n) (h := h) (ds := ds) hk hj
  have hD_sz : (ds[j]'hj).size ≤ Dmax := hDmax _ (List.getElem_mem hj)
  have hTD_sz : (dualTrans (drPosVar n h ds.length k) (drNegVar n h ds.length k) true (ds[j]'hj)).size
      ≤ Dmax := by
    have := size_dualTrans_le (posVar := drPosVar n h ds.length k)
      (negVar := drNegVar n h ds.length k) (B := 1) (Nat.le_refl 1) true (ds[j]'hj)
      (fun v _ => ⟨by simp, by simp⟩)
    omega
  have hvar_eq : dualTrans (drPosVar n h ds.length k) (drNegVar n h ds.length k) true (.var (n + j)) =
      .var (drPosIdx n h ds.length k j) := by
    have hnot : ¬ (n + j < n) := by omega
    have hsub : n + j - n = j := by omega
    simp [dualTrans, drPosVar, hnot, hsub]
  rcases hcase with rfl | rfl
  · simp only [sliceGuardSeq, dualTransList, List.map_cons, List.map_nil, hvar_eq, List.cons_append,
      List.nil_append]
    have h1 := MLKDerives.hyp (avail := avail) (w := w) hp_fwd
      (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
    exact MLKDerives.struct
      (Γ' := [mefTH n h k, .var (drPosIdx n h ds.length k j)])
      (Δ' := [dualTrans (drPosVar n h ds.length k) (drNegVar n h ds.length k) true (ds[j]'hj),
              mefTH n h (k + 1)]) h1
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, treeWire_size]; omega)
  · simp only [sliceGuardSeq, dualTransList, List.map_cons, List.map_nil, hvar_eq, List.cons_append,
      List.nil_append]
    have h1 := MLKDerives.hyp (avail := avail) (w := w) hp_bwd
      (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
    exact MLKDerives.struct
      (Γ' := [mefTH n h k,
              dualTrans (drPosVar n h ds.length k) (drNegVar n h ds.length k) true (ds[j]'hj)])
      (Δ' := [.var (drPosIdx n h ds.length k j), mefTH n h (k + 1)]) h1
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, treeWire_size]; omega)

/-- Pure arithmetic helper for `ef_poly_simulated_by_mef` (keeps `whnf` instant). -/
private theorem ef_poly_arith {n Sz m L Psz ExtSz Ssz h extTot bodySym : Nat}
    (hpow_le : 2 ^ h ≤ 2 * n + 2) (hm_le : m ≤ Sz) (hL_le : L ≤ Sz)
    (hPsz_le : Psz ≤ Sz) (hExt_le : ExtSz ≤ Sz) (hS_le : Ssz ≤ Sz)
    (hExtTot : extTot ≤ 128 * (2 ^ h) ^ 4 + (2 ^ h + 1) * (2 * ExtSz))
    (hBody : bodySym ≤
      (((2 ^ h + 1) *
        (2 * n * (128 * (2 ^ h) ^ 3 + 1) + m * (20 * Sz + 24) + L * (2 + Psz * 10 + 10) + 4) +
        8 * 2 ^ h + 6) + 1) * (16 * 2 ^ h + 32 + 6 * Sz + Ssz + 64) + 1) :
    extTot + bodySym ≤ 2 ^ 20 * (Sz + n + 2) ^ 6 := by
  set M := Sz + n + 2
  have hM2 : 2 ≤ M := by omega
  have h2h : 2 ^ h ≤ 2 * M := by omega
  have hM_sq : M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left M (by omega)
  have hM_3 : M ^ 2 ≤ M ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hM_4 : M ^ 3 ≤ M ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hM_5 : M ^ 4 ≤ M ^ 5 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hM_6 : M ^ 5 ≤ M ^ 6 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hpow3 : (2 ^ h) ^ 3 ≤ 8 * M ^ 3 := by
    have h1 : (2 ^ h) ^ 3 ≤ (2 * M) ^ 3 := Nat.pow_le_pow_left h2h 3
    have h2 : (2 * M) ^ 3 = 8 * M ^ 3 := by ring
    omega
  have hpow4 : (2 ^ h) ^ 4 ≤ 16 * M ^ 4 := by
    have h1 : (2 ^ h) ^ 4 ≤ (2 * M) ^ 4 := Nat.pow_le_pow_left h2h 4
    have h2 : (2 * M) ^ 4 = 16 * M ^ 4 := by ring
    omega
  have hExtBnd : extTot ≤ 2100 * M ^ 4 := by
    have h1 : (2 ^ h + 1) * (2 * ExtSz) ≤ (3 * M) * (2 * M) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (3 * M) * (2 * M) = 6 * M ^ 2 := by ring
    have hM2_le4 : M ^ 2 ≤ M ^ 4 := Nat.le_trans hM_3 hM_4
    omega
  have hSliceBnd :
      2 * n * (128 * (2 ^ h) ^ 3 + 1) + m * (20 * Sz + 24) + L * (2 + Psz * 10 + 10) ≤
        2200 * M ^ 4 := by
    have h1 : 2 * n * (128 * (2 ^ h) ^ 3 + 1) ≤ 2 * M * (128 * (8 * M ^ 3) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : m * (20 * Sz + 24) ≤ M * (20 * M + 24) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : L * (2 + Psz * 10 + 10) ≤ M * (10 * M + 12) := Nat.mul_le_mul (by omega) (by omega)
    have hexp : 2 * M * (128 * (8 * M ^ 3) + 1) + M * (20 * M + 24) + M * (10 * M + 12) =
        2048 * M ^ 4 + 30 * M ^ 2 + 38 * M := by ring
    have hM_le4 : M ≤ M ^ 4 := Nat.le_trans hM_sq (Nat.le_trans hM_3 hM_4)
    have hM2_le4 : M ^ 2 ≤ M ^ 4 := Nat.le_trans hM_3 hM_4
    omega
  have hLinesBnd :
      ((2 ^ h + 1) *
        (2 * n * (128 * (2 ^ h) ^ 3 + 1) + m * (20 * Sz + 24) + L * (2 + Psz * 10 + 10) + 4) +
        8 * 2 ^ h + 6) + 1 ≤ 7000 * M ^ 5 := by
    have h1 : (2 ^ h + 1) *
        (2 * n * (128 * (2 ^ h) ^ 3 + 1) + m * (20 * Sz + 24) + L * (2 + Psz * 10 + 10) + 4) ≤
        (3 * M) * (2204 * M ^ 4) := by
      have ha : 2 ^ h + 1 ≤ 3 * M := by omega
      have hb : 2 * n * (128 * (2 ^ h) ^ 3 + 1) + m * (20 * Sz + 24) +
          L * (2 + Psz * 10 + 10) + 4 ≤ 2204 * M ^ 4 := by
        have : 1 ≤ M ^ 4 := Nat.pow_pos (by omega); omega
      exact Nat.mul_le_mul ha hb
    have h2 : (3 * M) * (2204 * M ^ 4) = 6612 * M ^ 5 := by ring
    have hM_le5 : M ≤ M ^ 5 :=
      Nat.le_trans hM_sq (Nat.le_trans hM_3 (Nat.le_trans hM_4 hM_5))
    have h1_le5 : 1 ≤ M ^ 5 := Nat.pow_pos (by omega)
    omega
  have hWBnd : 16 * 2 ^ h + 32 + 6 * Sz + Ssz + 64 ≤ 100 * M := by omega
  have hBodyBnd : bodySym ≤ 700001 * M ^ 6 := by
    have hmul := Nat.mul_le_mul hLinesBnd hWBnd
    have hprod : 7000 * M ^ 5 * (100 * M) = 700000 * M ^ 6 := by ring
    have h1_le6 : 1 ≤ M ^ 6 := Nat.pow_pos (by omega)
    omega
  have hM4_le6 : M ^ 4 ≤ M ^ 6 := Nat.le_trans hM_5 hM_6
  have h2_20 : 2 ^ 20 * M ^ 6 = 1048576 * M ^ 6 := by ring
  omega

/-- **Atserias–Galesi–Pudlák Main Theorem 2 (`ef_poly_simulated_by_mef`):**
every classical `EFSeqProof S.toClassical` of a monotone sequent `S` (`n = S.maxVarSucc`)
compiles constructively into a pure negation-free **`MEFProof S`** of **strictly polynomial
symbol size** `≤ 2 ^ 20 * (π.symbolSize + S.maxVarSucc + 2) ^ 6`! -/
theorem ef_poly_simulated_by_mef {S : MonoSequent} (π : EFSeqProof S.toClassical) :
    ∃ π' : MEFProof S,
      π'.symbolSize ≤ 2 ^ 20 * (π.symbolSize + S.maxVarSucc + 2) ^ 6 := by
  set n := S.maxVarSucc
  set h := Nat.log2 n + 1
  have ⟨hnh_lt, hpow_le⟩ := pow2_log2_succ_bounds n
  have hnh : n ≤ 2 ^ h := Nat.le_of_lt hnh_lt
  -- Step 1: normalize `π` so `base = n` and all variables in `proof` are `< n + ds.length`.
  set πn := normalizeEF π
  have hπn_base : πn.base = n := by
    dsimp only [πn, normalizeEF]; exact ClassicalSequent.maxVarSucc_toClassical S
  have hπn_sz : πn.symbolSize = π.symbolSize := normalizeEF_symbolSize π
  set ds := πn.defs
  set m := ds.length
  have hval_ds : classicalExtValid n ds := hπn_base ▸ πn.extValid
  have hmax_proof : πn.proof.maxVarSucc ≤ n + m := by
    have h1 := normalizeEF_maxVarSucc π
    rwa [ClassicalSequent.maxVarSucc_toClassical] at h1
  have ⟨hm_le_ext, hD_le_ext⟩ := classicalExtSize_bounds n ds
  have hext_le_sz : classicalExtSize n ds ≤ π.symbolSize := by
    have h1 : πn.symbolSize = classicalExtSize πn.base ds + πn.proof.symbolSize := rfl
    have h2 : classicalExtSize πn.base ds = classicalExtSize n ds := congrArg (fun b => classicalExtSize b ds) hπn_base
    omega
  have hproof_le_sz : πn.proof.symbolSize ≤ π.symbolSize := by
    have : πn.symbolSize = classicalExtSize πn.base ds + πn.proof.symbolSize := rfl
    omega
  have hlines_le_sz : πn.proof.lineCount ≤ π.symbolSize :=
    Nat.le_trans (lkDeriv_lineCount_le_symbolSize πn.proof) hproof_le_sz
  have hS_sz_le : S.size ≤ π.symbolSize := by
    have hpos : 0 < πn.proof.steps.length := List.length_pos_of_ne_nil πn.proof.nonempty
    have hlt : πn.proof.steps.length - 1 < (lkRun [] πn.proof.steps).length := by
      rw [lkRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
    have hmem : S.toClassical ∈ lkRun [] πn.proof.steps := by
      have hm : (lkRun [] πn.proof.steps).getD (πn.proof.steps.length - 1) ⟨[], []⟩ ∈
          lkRun [] πn.proof.steps := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      rwa [πn.proof.last_eq] at hm
    have hle := lkDeriv_mem_size_le πn.proof S.toClassical hmem
    rw [ClassicalSequent.size_toClassical] at hle
    omega
  -- Step 2: set linear width budget `W` and polynomial slice step budget `sSlice`.
  set hyps := monoExtHyps n (mefEFDefs n h ds)
  set W := mefTHWidth h + 6 * π.symbolSize + S.size + 64
  set sSlice := 2 * n * (mefSlicePathSteps h + 1) + m * (20 * π.symbolSize + 24) +
      πn.proof.lineCount * (2 + πn.proof.symbolSize * 10 + 10)
  have hDmax : ∀ D ∈ ds, D.size ≤ π.symbolSize :=
    fun D hD => Nat.le_trans (hD_le_ext D hD) hext_le_sz
  -- Step 3: for every `k ≤ 2 ^ h`, compile `πn.proof` on slice `k`!
  have hslices : ∀ k ≤ 2 ^ h,
      MLKDerives hyps [] W ⟨mefTH n h k :: S.lhs, S.rhs ++ [mefTH n h (k + 1)]⟩ sSlice := by
    intro k hk
    have hcache := mef_sliceVarCache_ext (n := n) (h := h) (k := k) (Dmax := π.symbolSize)
      (w := W) (ds := ds) hnh hk hval_ds hDmax (by omega) m (Nat.le_refl m)
    set avail_k := mefSliceVarCache n h m k (n + m)
    have hcomp := lkDeriv_to_mlk_on_slice πn.proof (hyps := hyps) (avail := avail_k)
      (posVar := drPosVar n h m k) (negVar := drNegVar n h m k)
      (thK := mefTH n h k) (thK1 := mefTH n h (k + 1))
      (m := n + m) (B := 1) (Wth := 1) (w := W) (sHyp := 2) (sVar := 0)
      (Nat.le_refl 1) (by simp) (by simp) (fun v _ => ⟨by simp, by simp⟩)
      (fun v hv => MLKDerives.of_mem (by
        unfold avail_k mefSliceVarCache
        exact List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_cons_self⟩))
      (fun v hv => MLKDerives.of_mem (by
        unfold avail_k mefSliceVarCache
        exact List.mem_flatMap.mpr
          ⟨v, List.mem_range.mpr hv, List.mem_cons_of_mem _ List.mem_cons_self⟩))
      (fun H hH => by
        rw [hπn_base] at hH
        exact mef_translate_extHyp hk hDmax (by omega) H hH)
      hmax_proof (by omega)
    have hguard_eq : sliceGuardSeq (drPosVar n h m k) (drNegVar n h m k)
        (mefTH n h k) (mefTH n h (k + 1)) S.toClassical =
        ⟨mefTH n h k :: S.lhs, S.rhs ++ [mefTH n h (k + 1)]⟩ := by
      dsimp only [sliceGuardSeq, MonoSequent.toClassical]
      have hL : dualTransList (drPosVar n h m k) (drNegVar n h m k)
          (S.lhs.map MonoForm.toClassical) = S.lhs :=
        dualTransList_toClassical S.lhs fun v hv => by
          have hlt : v < n := Nat.lt_of_lt_of_le hv (Nat.le_max_left _ _)
          simp [drPosVar, inputLeaf, hlt]
      have hR : dualTransList (drPosVar n h m k) (drNegVar n h m k)
          (S.rhs.map MonoForm.toClassical) = S.rhs :=
        dualTransList_toClassical S.rhs fun v hv => by
          have hlt : v < n := Nat.lt_of_lt_of_le hv (Nat.le_max_right _ _)
          simp [drPosVar, inputLeaf, hlt]
      rw [hL, hR]
    rw [hguard_eq] at hcomp
    -- Chain `hcache` with `hcomp`!
    have hcomp' : MLKDerives hyps (avail_k ++ []) W
        ⟨mefTH n h k :: S.lhs, S.rhs ++ [mefTH n h (k + 1)]⟩
        (πn.proof.lineCount * (2 + πn.proof.symbolSize * 10 + 10)) := by
      simpa using hcomp
    exact (MLKDerivesAll.chainOne hcache hcomp').mono (Nat.le_refl _) (by dsimp only [sSlice]; omega)
  -- Step 4: chain all `2 ^ h + 1` slices via `mef_slice_partition_complete`!
  have hhyps_sub : ∀ T ∈ monoExtHyps n (mefTHDefs n n h), T ∈ hyps := by
    intro T hT; unfold hyps mefEFDefs; rw [monoExtHyps_append]; exact List.mem_append_left _ hT
  have hfinal := mef_slice_partition_complete S hhyps_sub (avail := []) (by omega) hslices
  obtain ⟨πBody, _, hBodySym⟩ := hfinal.toMLKDeriv (by omega)
  let π' : MEFProof S :=
    { base := n
      defs := mefEFDefs n h ds
      target_lt := Nat.le_refl n
      extValid := monoExtValid_mefEFDefs hnh hval_ds
      proof := πBody }
  refine ⟨π', ?_⟩
  -- Step 5: strictly polynomial symbol-size bound `≤ 2 ^ 20 * (π.symbolSize + n + 2) ^ 6`!
  dsimp only [π', MEFProof.symbolSize]
  exact ef_poly_arith (n := n) (Sz := π.symbolSize) (m := m) (L := πn.proof.lineCount)
    (Psz := πn.proof.symbolSize) (ExtSz := classicalExtSize n ds) (Ssz := S.size) (h := h)
    hpow_le (Nat.le_trans hm_le_ext hext_le_sz) hlines_le_sz hproof_le_sz hext_le_sz hS_sz_le
    (monoExtSize_mefEFDefs_le n h ds) hBodySym

end PNP.AGPMonotoneSimulation

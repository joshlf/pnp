/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CLSIMM2MultilinearFormulaLB
import PNP.GKKSFischerDepth3Chasm
import Mathlib.Data.ZMod.Basic

/-!
# Tight Multilinear Lower Bounds for `IMM_{2,d}` & Characteristic-Zero Separation (`CLS '19`)

This module completes the formalization of Suryajith Chillara, Nutan Limaye, and Srikanth
Srinivasan (*Small-Depth Multilinear Formula Lower Bounds for Iterated Matrix Multiplication with
Applications*, *SIAM J. Comput.* **48**(4):1284–1302, 2019, `doi:10.1137/18m1191567`; conf.
*STACS '18*, `arXiv:1710.05481`) together with the characteristic-zero general-vs-multilinear
formula separation via Gupta–Kamath–Kayal–Saptharishi (*FOCS '13*, `doi:10.1109/focs.2013.68`;
*SIAM J. Comput.* **45**(3):1064–1079, 2016, `doi:10.1137/140957123`):

1. **Section 1 (Algorithm 1 Random Restriction & `CLS '19` Lemma 18 Part 1):**
   - Defines `CLSSample d`, uniform product probability space `clsProbSpace d`, path-fixing
     conjugation `clsVarRestr d ω`, and exact matrix-product telescoping (`cls_imm_restr_eval`).
   - Proves over every field `F` that `(partMatrix Y Z (ρ.apply (immPoly F 2 d))).rank = 2 ^ (|A| / 2)`
     and `1 / Real.sqrt 2 ≤ relrk Y Z (ρ.apply (immPoly F 2 d))` deterministically for every sample
     `ω` (`cls_lemma18_part1`).
2. **Section 2 (Random-Restriction Rank Collapse — `CLS '19` Lemma 18 Parts 2–3, Claims 19 & 21):**
   - Proves `cls_claim19` and `cls_lemma18_part2` (exponential relative-rank tail for `IsTProd t`
     via interior same-parity disjoint 2-coordinate blocks and active-layer XOR parity imbalance).
   - Proves `cls_claim21` and `cls_lemma18_part3` (exponential relative-rank tail for `IsRSimple r`
     via interior same-parity disjoint blocks and linear-form rank collapse).
3. **Section 3 (Lower Bounds & Characteristic-Zero General-vs-Multilinear Separation):**
   - Proves `cls_thm10` and `cls_cor12` (`2^{Ω(Δ · d^{1/Δ})}` syntactic multilinear `(ΣΠ)^Δ Σ`
     formula lower bound for `immPoly F 2 d`), `cls_cor11` (`2^{Ω(d^{1/Δ})}` multilinear circuit
     lower bound), and `cls_cor13` (tightness of Brent's `O(log s)` depth reduction).
   - Bridges directly onto live `PNP.GKKSFischerDepth3Chasm.gkks_depth4_to_depth3_collapse` to prove
     `cls_claim9_gkks`, `cls_lemma8_gen_formula_ub`, and `cls_cor14_gen_vs_multilin_sep` over every
     `[Field F] [CharZero F]`, accompanied by the explicit `ZMod 2` polarization counterexample
     `cls_char2_polarization_counterexample`.
-/

set_option autoImplicit false

namespace PNP.CLSIMM2LowerBoundsAndSeparation

open scoped BigOperators
open Matrix
open PNP.PartialDerivMatrixRankBounds
open PNP.MultilinearFormulaAndLogProdCore
open PNP.ConstDepthMultilinearCircuitCore
open PNP.CELS18SeriesParallelMultilinearCore
open PNP.CELS18BaseCase
open PNP.IteratedMatrixMultCore
open PNP.CLSIMM2MultilinearFormulaLB
open PNP.AlgebraicNaturalProofsCore
open PNP.AgrawalVinayDepth4Chasm
open PNP.GKKSFischerDepth3Chasm

/-!
## Section 1. Algorithm 1 Random Restriction & Exact Rank of Restricted `IMM_{2,d}` (`CLS '19` Lemma 18 Part 1)
-/

/-- Sample space of `CLS '19` Algorithm 1 on `d` layers: interior path bits `π : Fin (d - 1) → Fin 2`
and active-layer indicators `a : Fin d → Bool`. -/
abbrev CLSSample (d : Nat) := (Fin (d - 1) → Fin 2) × (Fin d → Bool)

/-- Uniform probability space on `Fin 2`. -/
noncomputable def uniformFin2Prob : FinProbSpace (Fin 2) where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by simp

/-- Uniform probability space on `Bool`. -/
noncomputable def uniformBoolProb : FinProbSpace Bool where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by simp

/-- Independent uniform product space on interior path bits `Fin (d - 1) → Fin 2`. -/
noncomputable def clsPiProbSpace (d : Nat) : FinProbSpace (Fin (d - 1) → Fin 2) :=
  FinProbSpace.pi fun _ : Fin (d - 1) => uniformFin2Prob

/-- Independent uniform product space on active-layer indicators `Fin d → Bool`. -/
noncomputable def clsActProbSpace (d : Nat) : FinProbSpace (Fin d → Bool) :=
  FinProbSpace.pi fun _ : Fin d => uniformBoolProb

/-- Product probability space on `CLSSample d` (`FinProbSpace.prod`). -/
noncomputable def clsProbSpace (d : Nat) : FinProbSpace (CLSSample d) where
  prob ω := (clsPiProbSpace d).prob ω.1 * (clsActProbSpace d).prob ω.2
  nonneg ω := mul_nonneg ((clsPiProbSpace d).nonneg ω.1) ((clsActProbSpace d).nonneg ω.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, (clsActProbSpace d).sum_one, mul_one, (clsPiProbSpace d).sum_one]

/-- Full `(d + 1)`-vertex path `clsPath π : Fin (d + 1) → Fin 2` with endpoints fixed to `0`
(`clsPath π 0 = 0` and `clsPath π (Fin.last d) = 0`). -/
def clsPath {d : Nat} (π : Fin (d - 1) → Fin 2) (k : Fin (d + 1)) : Fin 2 :=
  if h1 : 0 < k.val then
    if h2 : k.val < d then π ⟨k.val - 1, by omega⟩ else 0
  else 0

/-- The path `clsPath π` starts at vertex `0`. -/
@[simp] theorem clsPath_zero {d : Nat} (π : Fin (d - 1) → Fin 2) : clsPath π 0 = 0 := by
  simp [clsPath]

/-- The path `clsPath π` terminates at vertex `0`. -/
@[simp] theorem clsPath_last {d : Nat} (π : Fin (d - 1) → Fin 2) :
    clsPath π (Fin.last d) = 0 := by
  simp [clsPath]

/-- Active-layer set `A = {ℓ : Fin d | a ℓ = true}`. -/
def clsActiveSet {d : Nat} (a : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter fun ℓ => a ℓ = true

/-- Sorted list of active layers in strictly increasing order. -/
def clsActiveList {d : Nat} (a : Fin d → Bool) : List (Fin d) :=
  (List.finRange d).filter fun ℓ => a ℓ

/-- 0-based rank of layer `ℓ` among active layers strictly preceding `ℓ`. -/
def clsActiveRank {d : Nat} (a : Fin d → Bool) (ℓ : Fin d) : Nat :=
  ((Finset.univ : Finset (Fin d)).filter fun j => j.val < ℓ.val ∧ a j = true).card

/-- Path variable `x^{(ℓ)}_{π(ℓ), π(ℓ+1)}` at layer `ℓ`. -/
def clsPathVar {d : Nat} (π : Fin (d - 1) → Fin 2) (ℓ : Fin d) : Fin (d * (2 * 2)) :=
  immVar ℓ (clsPath π ℓ.castSucc) (clsPath π ℓ.succ)

/-- `CLS '19` Algorithm 1 variable restriction `clsVarRestr d ω : VarRestr (d * (2 * 2))`:
each layer `ℓ` realizes the conjugated block matrix `P(π(ℓ)) · M_std(ℓ) · P(π(ℓ+1))`, where
inactive layers use `I`, even-rank active layers use `[[y, 1], [0, 0]]`, and odd-rank active
layers use `[[z, 0], [1, 0]]`. -/
def clsVarRestr (d : Nat) (ω : CLSSample d) : VarRestr (d * (2 * 2)) := fun v =>
  let p := finProdFinEquiv.symm v
  let ℓ : Fin d := p.1
  let uv := finProdFinEquiv.symm p.2
  let u' : Fin 2 := uv.1 + clsPath ω.1 ℓ.castSucc
  let w' : Fin 2 := uv.2 + clsPath ω.1 ℓ.succ
  if ω.2 ℓ = false then
    if u' = w' then .one else .zero
  else if clsActiveRank ω.2 ℓ % 2 = 0 then
    if u' = 0 ∧ w' = 0 then .keepY
    else if u' = 0 ∧ w' = 1 then .one
    else .zero
  else
    if u' = 0 ∧ w' = 0 then .keepZ
    else if u' = 1 ∧ w' = 0 then .one
    else .zero

/-- Explicit evaluation of `clsVarRestr d ω` at `immVar ℓ u w`. -/
theorem clsVarRestr_immVar {d : Nat} (ω : CLSSample d) (ℓ : Fin d) (u w : Fin 2) :
    clsVarRestr d ω (immVar ℓ u w) =
      let u' := u + clsPath ω.1 ℓ.castSucc
      let w' := w + clsPath ω.1 ℓ.succ
      if ω.2 ℓ = false then
        if u' = w' then .one else .zero
      else if clsActiveRank ω.2 ℓ % 2 = 0 then
        if u' = 0 ∧ w' = 0 then .keepY
        else if u' = 0 ∧ w' = 1 then .one
        else .zero
      else
        if u' = 0 ∧ w' = 0 then .keepZ
        else if u' = 1 ∧ w' = 0 then .one
        else .zero := by
  simp [clsVarRestr, immVar]

/-- Involution permutation matrix `P(b)` swapping `0 ↔ b` in `Fin 2`. -/
def clsSwapMat (R : Type) [CommSemiring R] (b : Fin 2) : Matrix (Fin 2) (Fin 2) R :=
  fun i j => if i + b = j then 1 else 0

private theorem fin2_add_self (a : Fin 2) : a + a = 0 := by fin_cases a <;> rfl
private theorem fin2_add_cancel (a b : Fin 2) : (a + b) + b = a := by fin_cases a <;> fin_cases b <;> rfl

private theorem clsSwapMat_zero (R : Type) [CommSemiring R] :
    clsSwapMat R 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [clsSwapMat]

private theorem clsSwapMat_mul_self (R : Type) [CommSemiring R] (b : Fin 2) :
    clsSwapMat R b * clsSwapMat R b = 1 := by
  ext i j; fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [clsSwapMat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem clsSwapMat_conj_apply {R : Type} [CommSemiring R] (b₁ b₂ : Fin 2)
    (M : Matrix (Fin 2) (Fin 2) R) (u w : Fin 2) :
    (clsSwapMat R b₁ * M * clsSwapMat R b₂) u w = M (u + b₁) (w + b₂) := by
  fin_cases b₁ <;> fin_cases b₂ <;> fin_cases u <;> fin_cases w <;>
    simp [clsSwapMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Standard (unconjugated) restricted matrix `M_std(ℓ)` at layer `ℓ`. -/
noncomputable def clsStdMat (F : Type) [CommSemiring F] (d : Nat) (ω : CLSSample d) (ℓ : Fin d) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (d * (2 * 2))) F) :=
  if ω.2 ℓ = false then (1 : Matrix (Fin 2) (Fin 2) _)
  else if clsActiveRank ω.2 ℓ % 2 = 0 then
    fun i j =>
      if i = 0 ∧ j = 0 then MvPolynomial.X (clsPathVar ω.1 ℓ)
      else if i = 0 ∧ j = 1 then 1
      else 0
  else
    fun i j =>
      if i = 0 ∧ j = 0 then MvPolynomial.X (clsPathVar ω.1 ℓ)
      else if i = 1 ∧ j = 0 then 1
      else 0

/-- Restricted generic matrix at layer `ℓ` equals `P(π(ℓ)) * clsStdMat ℓ * P(π(ℓ+1))`. -/
private theorem cls_restr_genMat_eq (F : Type) [CommSemiring F] {d : Nat}
    (ω : CLSSample d) (ℓ : Fin d) :
    (genMat F 2 d ℓ).map (clsVarRestr d ω).apply =
      clsSwapMat _ (clsPath ω.1 ℓ.castSucc) * clsStdMat F d ω ℓ * clsSwapMat _ (clsPath ω.1 ℓ.succ) := by
  ext u w
  rw [Matrix.map_apply, genMat, clsSwapMat_conj_apply]
  unfold VarRestr.apply; rw [MvPolynomial.aeval_X, clsVarRestr_immVar]
  set pL := clsPath ω.1 ℓ.castSucc
  set pR := clsPath ω.1 ℓ.succ
  have hzero_eq : ∀ a b : Fin 2, a + b = 0 ↔ a = b := fun a b => by
    fin_cases a <;> fin_cases b <;> decide
  unfold clsStdMat
  by_cases ha : ω.2 ℓ = false
  · simp only [ha, ↓reduceIte]
    by_cases hEq : u + pL = w + pR
    · simp [Matrix.one_apply, pL, pR, hEq]
    · simp [pL, pR, hEq]
  · simp only [ha]
    by_cases hpar : clsActiveRank ω.2 ℓ % 2 = 0
    · simp only [hpar, ↓reduceIte]
      by_cases h00 : u + pL = 0 ∧ w + pR = 0
      · have hu : u = pL := (hzero_eq u pL).mp h00.1
        have hw : w = pR := (hzero_eq w pR).mp h00.2
        simp [hu, hw, clsPathVar, pL, pR, fin2_add_self]
      · by_cases h01 : u + pL = 0 ∧ w + pR = 1
        · simp [h01]
        · simp [h00, h01]
    · simp only [hpar, ↓reduceIte]
      by_cases h00 : u + pL = 0 ∧ w + pR = 0
      · have hu : u = pL := (hzero_eq u pL).mp h00.1
        have hw : w = pR := (hzero_eq w pR).mp h00.2
        simp [hu, hw, clsPathVar, pL, pR, fin2_add_self]
      · by_cases h10 : u + pL = 1 ∧ w + pR = 0
        · simp [h10]
        · simp [h00, h10]

/-- Matrix-product telescoping: applying `clsVarRestr d ω` to the full matrix product `∏ genMat`
eliminates all conjugation matrices `P(π(ℓ))` because `P(π(0)) = P(π(d)) = 1`. -/
private theorem cls_restr_matProd_eq (F : Type) [CommSemiring F] {d : Nat} (ω : CLSSample d) :
    ((List.ofFn (genMat F 2 d)).prod).map (clsVarRestr d ω).apply =
      (List.ofFn (clsStdMat F d ω)).prod := by
  have hmap_prod : ∀ (ms : List (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (d * (2 * 2))) F))),
      ms.prod.map (clsVarRestr d ω).apply = (ms.map (Matrix.map · (clsVarRestr d ω).apply)).prod := by
    intro ms; induction ms with
    | nil =>
        ext i j; fin_cases i <;> fin_cases j <;> simp
    | cons M tl ih =>
        simp only [List.prod_cons, List.map_cons, ← ih]
        ext i j; simp [Matrix.mul_apply]
  rw [hmap_prod, List.map_ofFn]
  have hfn : ((Matrix.map · (clsVarRestr d ω).apply) ∘ genMat F 2 d) =
      fun ℓ : Fin d =>
        clsSwapMat _ (clsPath ω.1 ℓ.castSucc) * clsStdMat F d ω ℓ * clsSwapMat _ (clsPath ω.1 ℓ.succ) := by
    funext ℓ; exact cls_restr_genMat_eq F ω ℓ
  rw [hfn]
  -- Telescoping lemma on prefix `k ≤ d`
  have htele : ∀ (k : Nat) (hk : k ≤ d),
      (List.ofFn fun i : Fin k =>
        clsSwapMat (MvPolynomial (Fin (d * (2 * 2))) F) (clsPath ω.1 ⟨i.val, by omega⟩) *
        clsStdMat F d ω ⟨i.val, by omega⟩ *
        clsSwapMat _ (clsPath ω.1 ⟨i.val + 1, by omega⟩)).prod =
      clsSwapMat _ (clsPath ω.1 0) *
      (List.ofFn fun i : Fin k => clsStdMat F d ω ⟨i.val, by omega⟩).prod *
      clsSwapMat _ (clsPath ω.1 ⟨k, by omega⟩) := by
    intro k; induction k with
    | zero =>
        intro _; simp [clsSwapMat_zero]
    | succ k ih =>
        intro hk
        have hsplit1 : List.ofFn (fun i : Fin (k + 1) =>
            clsSwapMat (MvPolynomial (Fin (d * (2 * 2))) F) (clsPath ω.1 ⟨i.val, by omega⟩) *
            clsStdMat F d ω ⟨i.val, by omega⟩ *
            clsSwapMat _ (clsPath ω.1 ⟨i.val + 1, by omega⟩)) =
          List.ofFn (fun i : Fin k =>
            clsSwapMat (MvPolynomial (Fin (d * (2 * 2))) F) (clsPath ω.1 ⟨i.val, by omega⟩) *
            clsStdMat F d ω ⟨i.val, by omega⟩ *
            clsSwapMat _ (clsPath ω.1 ⟨i.val + 1, by omega⟩)) ++
          [clsSwapMat _ (clsPath ω.1 ⟨k, by omega⟩) * clsStdMat F d ω ⟨k, by omega⟩ *
            clsSwapMat _ (clsPath ω.1 ⟨k + 1, by omega⟩)] := by
          rw [List.ofFn_succ', List.concat_eq_append]; rfl
        have hsplit2 : List.ofFn (fun i : Fin (k + 1) => clsStdMat F d ω ⟨i.val, by omega⟩) =
            List.ofFn (fun i : Fin k => clsStdMat F d ω ⟨i.val, by omega⟩) ++
            [clsStdMat F d ω ⟨k, by omega⟩] := by
          rw [List.ofFn_succ', List.concat_eq_append]; rfl
        rw [hsplit1, List.prod_append, List.prod_singleton, ih (by omega), hsplit2,
          List.prod_append, List.prod_singleton]
        calc clsSwapMat _ (clsPath ω.1 0) *
              (List.ofFn fun i : Fin k => clsStdMat F d ω ⟨i.val, by omega⟩).prod *
              clsSwapMat _ (clsPath ω.1 ⟨k, by omega⟩) *
              (clsSwapMat _ (clsPath ω.1 ⟨k, by omega⟩) * clsStdMat F d ω ⟨k, by omega⟩ *
                clsSwapMat _ (clsPath ω.1 ⟨k + 1, by omega⟩))
            = clsSwapMat _ (clsPath ω.1 0) *
              (List.ofFn fun i : Fin k => clsStdMat F d ω ⟨i.val, by omega⟩).prod *
              (clsSwapMat _ (clsPath ω.1 ⟨k, by omega⟩) * clsSwapMat _ (clsPath ω.1 ⟨k, by omega⟩)) *
              clsStdMat F d ω ⟨k, by omega⟩ * clsSwapMat _ (clsPath ω.1 ⟨k + 1, by omega⟩) := by
                simp only [Matrix.mul_assoc]
          _ = clsSwapMat _ (clsPath ω.1 0) *
              ((List.ofFn fun i : Fin k => clsStdMat F d ω ⟨i.val, by omega⟩).prod *
                clsStdMat F d ω ⟨k, by omega⟩) *
              clsSwapMat _ (clsPath ω.1 ⟨k + 1, by omega⟩) := by
                rw [clsSwapMat_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hfull := htele d le_rfl
  rw [clsPath_zero, show (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d from rfl,
    clsPath_last, clsSwapMat_zero, Matrix.one_mul, Matrix.mul_one] at hfull
  exact hfull

-- Pairing active layers into `(1 + X y * X z)` blocks and computing exact rank of a restricted
-- active-layer list `ls : List (Fin d)` of distinct layers.
private noncomputable def clsPairedPoly (F : Type) [CommSemiring F] {d : Nat}
    (π : Fin (d - 1) → Fin 2) : List (Fin d) → MvPolynomial (Fin (d * (2 * 2))) F
  | [] => 1
  | [ℓ] => MvPolynomial.X (clsPathVar π ℓ)
  | ℓ₁ :: ℓ₂ :: rest =>
      (1 + MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂)) *
        clsPairedPoly F π rest

private def clsPairedY {d : Nat} (π : Fin (d - 1) → Fin 2) : List (Fin d) → Finset (Fin (d * (2 * 2)))
  | [] => ∅
  | [ℓ] => {clsPathVar π ℓ}
  | ℓ₁ :: _ :: rest => insert (clsPathVar π ℓ₁) (clsPairedY π rest)

private def clsPairedZ {d : Nat} (π : Fin (d - 1) → Fin 2) : List (Fin d) → Finset (Fin (d * (2 * 2)))
  | [] => ∅
  | [_] => ∅
  | _ :: ℓ₂ :: rest => insert (clsPathVar π ℓ₂) (clsPairedZ π rest)

private theorem clsPairedPoly_dependsOnlyOn (F : Type) [CommSemiring F] {d : Nat}
    (π : Fin (d - 1) → Fin 2) :
    ∀ (ls : List (Fin d)), DependsOnlyOn (clsPairedPoly F π ls) (clsPairedY π ls ∪ clsPairedZ π ls)
  | [] => by simpa [clsPairedPoly, clsPairedY, clsPairedZ] using dependsOnlyOn_C (1 : F) (∅ : Finset _)
  | [ℓ] => by
      simpa [clsPairedPoly, clsPairedY, clsPairedZ] using
        dependsOnlyOn_X (R := F) (Finset.mem_singleton_self (clsPathVar π ℓ))
  | ℓ₁ :: ℓ₂ :: rest => by
      simp only [clsPairedPoly, clsPairedY, clsPairedZ]
      have h1 : DependsOnlyOn (1 + MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂) :
          MvPolynomial (Fin (d * (2 * 2))) F) ({clsPathVar π ℓ₁, clsPathVar π ℓ₂} : Finset _) := by
        refine dependsOnlyOn_add (by simpa using dependsOnlyOn_C (1 : F) _) ?_
        have hx1 := dependsOnlyOn_X (R := F) (Finset.mem_insert_self (clsPathVar π ℓ₁) {clsPathVar π ℓ₂})
        have hx2 := dependsOnlyOn_X (R := F)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self (clsPathVar π ℓ₂)) :
            clsPathVar π ℓ₂ ∈ ({clsPathVar π ℓ₁, clsPathVar π ℓ₂} : Finset _))
        simpa [Finset.union_idempotent] using dependsOnlyOn_mul hx1 hx2
      have hmul := dependsOnlyOn_mul h1 (clsPairedPoly_dependsOnlyOn F π rest)
      refine dependsOnlyOn_mono ?_ hmul
      intro v hv
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      tauto

private theorem clsPairedY_sub {d : Nat} (π : Fin (d - 1) → Fin 2) :
    ∀ (ls : List (Fin d)) {v}, v ∈ clsPairedY π ls → ∃ ℓ ∈ ls, v = clsPathVar π ℓ
  | [], _, h => by simp [clsPairedY] at h
  | [ℓ], _, h => ⟨ℓ, List.mem_singleton_self _, by simpa [clsPairedY] using h⟩
  | ℓ₁ :: ℓ₂ :: rest, v, h => by
      simp only [clsPairedY, Finset.mem_insert] at h
      rcases h with rfl | hr
      · exact ⟨ℓ₁, List.mem_cons_self, rfl⟩
      · obtain ⟨ℓ, hℓ, rfl⟩ := clsPairedY_sub π rest hr
        exact ⟨ℓ, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hℓ), rfl⟩

private theorem clsPairedZ_sub {d : Nat} (π : Fin (d - 1) → Fin 2) :
    ∀ (ls : List (Fin d)) {v}, v ∈ clsPairedZ π ls → ∃ ℓ ∈ ls, v = clsPathVar π ℓ
  | [], _, h => by simp [clsPairedZ] at h
  | [_], _, h => by simp [clsPairedZ] at h
  | ℓ₁ :: ℓ₂ :: rest, v, h => by
      simp only [clsPairedZ, Finset.mem_insert] at h
      rcases h with rfl | hr
      · exact ⟨ℓ₂, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      · obtain ⟨ℓ, hℓ, rfl⟩ := clsPairedZ_sub π rest hr
        exact ⟨ℓ, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hℓ), rfl⟩

private theorem clsPathVar_inj {d : Nat} (π : Fin (d - 1) → Fin 2) {ℓ₁ ℓ₂ : Fin d}
    (h : clsPathVar π ℓ₁ = clsPathVar π ℓ₂) : ℓ₁ = ℓ₂ :=
  (immVar_inj.mp h).1

/-- Exact rank `2 ^ (ls.length / 2)` for `clsPairedPoly F π ls` over EVERY field `F` whenever
`ls.Nodup`. -/
private theorem clsPairedPoly_rank_eq (F : Type) [Field F] {d : Nat} (π : Fin (d - 1) → Fin 2) :
    ∀ (ls : List (Fin d)), ls.Nodup →
      (partMatrix (clsPairedY π ls) (clsPairedZ π ls) (clsPairedPoly F π ls)).rank = 2 ^ (ls.length / 2)
  | [], _ => by
      simp only [clsPairedPoly, clsPairedY, clsPairedZ, List.length_nil, Nat.zero_div, pow_zero]
      let M := partMatrix (∅ : Finset (Fin (d * (2 * 2)))) ∅ (1 : MvPolynomial _ F)
      let r0 : Finset.powerset (∅ : Finset (Fin (d * (2 * 2)))) := ⟨∅, by simp⟩
      let c0 : Finset.powerset (∅ : Finset (Fin (d * (2 * 2)))) := ⟨∅, by simp⟩
      have h00 : M r0 c0 = 1 := by
        change (1 : MvPolynomial (Fin (d * (2 * 2))) F).coeff (subsetMono (∅ ∪ ∅)) = 1
        simp [subsetMono]
      let v0 : LinearMap.range M.mulVecLin := ⟨M.mulVec (Pi.single c0 1), ⟨Pi.single c0 1, rfl⟩⟩
      have hli : LinearIndependent F ![v0] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hcr := congrArg (fun w : LinearMap.range M.mulVecLin => (w : _ → F) r0) hg
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, v0, Matrix.mulVec_single,
          Matrix.col_apply, op_smul_eq_smul, one_smul, h00, mul_one] at hcr
        intro i; fin_cases i; exact hcr
      have hpos : 1 ≤ M.rank := by
        have := LinearIndependent.fintype_card_le_finrank hli
        simpa [Matrix.rank, Fintype.card_fin] using this
      have hle := partMatrix_rank_le_two_pow_min (∅ : Finset (Fin (d * (2 * 2)))) ∅ (1 : MvPolynomial _ F)
      simp at hle; exact le_antisymm hle hpos
  | [ℓ], _ => by
      simp only [clsPairedPoly, clsPairedY, clsPairedZ, List.length_singleton, Nat.reduceDiv, pow_zero]
      let M := partMatrix ({clsPathVar π ℓ} : Finset _) ∅ (MvPolynomial.X (clsPathVar π ℓ) : MvPolynomial _ F)
      let r1 : Finset.powerset ({clsPathVar π ℓ} : Finset (Fin (d * (2 * 2)))) := ⟨{clsPathVar π ℓ}, by simp⟩
      let c0 : Finset.powerset (∅ : Finset (Fin (d * (2 * 2)))) := ⟨∅, by simp⟩
      have h10 : M r1 c0 = 1 := by
        change (MvPolynomial.X (clsPathVar π ℓ) : MvPolynomial (Fin (d * (2 * 2))) F).coeff
          (subsetMono ({clsPathVar π ℓ} ∪ ∅)) = 1
        simp [subsetMono, MvPolynomial.coeff_X]
      let v0 : LinearMap.range M.mulVecLin := ⟨M.mulVec (Pi.single c0 1), ⟨Pi.single c0 1, rfl⟩⟩
      have hli : LinearIndependent F ![v0] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hcr := congrArg (fun w : LinearMap.range M.mulVecLin => (w : _ → F) r1) hg
        simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, v0, Matrix.mulVec_single,
          Matrix.col_apply, op_smul_eq_smul, one_smul, h10, mul_one] at hcr
        intro i; fin_cases i; exact hcr
      have hpos : 1 ≤ M.rank := by
        have := LinearIndependent.fintype_card_le_finrank hli
        simpa [Matrix.rank, Fintype.card_fin] using this
      have hle := partMatrix_rank_le_two_pow_min ({clsPathVar π ℓ} : Finset _) ∅
        (MvPolynomial.X (clsPathVar π ℓ) : MvPolynomial _ F)
      simp at hle; exact le_antisymm hle hpos
  | ℓ₁ :: ℓ₂ :: rest, hnd => by
      have hnd1 := List.nodup_cons.mp hnd
      have hnd2 := List.nodup_cons.mp hnd1.2
      have h12 : ℓ₁ ≠ ℓ₂ := fun h => hnd1.1 (h ▸ List.mem_cons_self)
      have hv12 : clsPathVar π ℓ₁ ≠ clsPathVar π ℓ₂ := fun h => h12 (clsPathVar_inj π h)
      let Vpair : Finset (Fin (d * (2 * 2))) := {clsPathVar π ℓ₁, clsPathVar π ℓ₂}
      let Vrest : Finset (Fin (d * (2 * 2))) := clsPairedY π rest ∪ clsPairedZ π rest
      have hdisj : Disjoint Vpair Vrest := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        have hmem_rest : ∃ ℓ ∈ rest, v = clsPathVar π ℓ := by
          rcases Finset.mem_union.mp hv2 with hy | hz
          · exact clsPairedY_sub π rest hy
          · exact clsPairedZ_sub π rest hz
        obtain ⟨ℓ, hℓ, rfl⟩ := hmem_rest
        simp only [Vpair, Finset.mem_insert, Finset.mem_singleton] at hv1
        rcases hv1 with heq | heq
        · exact hnd1.1 (List.mem_cons_of_mem _ (clsPathVar_inj π heq ▸ hℓ))
        · exact hnd2.1 (clsPathVar_inj π heq ▸ hℓ)
      have hdep_pair : DependsOnlyOn (1 + MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂) :
          MvPolynomial (Fin (d * (2 * 2))) F) Vpair := by
        refine dependsOnlyOn_add (by simpa using dependsOnlyOn_C (1 : F) _) ?_
        have hx1 := dependsOnlyOn_X (R := F) (Finset.mem_insert_self (clsPathVar π ℓ₁) {clsPathVar π ℓ₂})
        have hx2 := dependsOnlyOn_X (R := F)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self (clsPathVar π ℓ₂)) :
            clsPathVar π ℓ₂ ∈ Vpair)
        simpa [Finset.union_idempotent] using dependsOnlyOn_mul hx1 hx2
      have hdep_rest := clsPairedPoly_dependsOnlyOn F π rest
      have hYpair : clsPairedY π (ℓ₁ :: ℓ₂ :: rest) ∩ Vpair = {clsPathVar π ℓ₁} := by
        ext v; simp only [clsPairedY, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hvr, hvp⟩
          · rfl
          · exfalso; exact Finset.disjoint_left.mp hdisj hvp (Finset.mem_union_left _ hvr)
        · rintro rfl; exact ⟨Or.inl rfl, Finset.mem_insert_self _ _⟩
      have hZpair : clsPairedZ π (ℓ₁ :: ℓ₂ :: rest) ∩ Vpair = {clsPathVar π ℓ₂} := by
        ext v; simp only [clsPairedZ, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hvr, hvp⟩
          · rfl
          · exfalso; exact Finset.disjoint_left.mp hdisj hvp (Finset.mem_union_right _ hvr)
        · rintro rfl; exact ⟨Or.inl rfl, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hYrest : clsPairedY π (ℓ₁ :: ℓ₂ :: rest) ∩ Vrest = clsPairedY π rest := by
        ext v; simp only [clsPairedY, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hvr, hrest⟩
          · exfalso; exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _) hrest
          · exact hvr
        · intro hvr; exact ⟨Or.inr hvr, Finset.mem_union_left _ hvr⟩
      have hZrest : clsPairedZ π (ℓ₁ :: ℓ₂ :: rest) ∩ Vrest = clsPairedZ π rest := by
        ext v; simp only [clsPairedZ, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hvr, hrest⟩
          · exfalso
            exact Finset.disjoint_left.mp hdisj
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hrest
          · exact hvr
        · intro hvr; exact ⟨Or.inr hvr, Finset.mem_union_right _ hvr⟩
      have hmul_rk := partMatrix_mul_rank_eq
        (clsPairedY π (ℓ₁ :: ℓ₂ :: rest)) (clsPairedZ π (ℓ₁ :: ℓ₂ :: rest)) Vpair Vrest
        (1 + MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂))
        (clsPairedPoly F π rest) hdep_pair hdep_rest hdisj
      have hpair_rk := partMatrix_rank_eq_inter
        (clsPairedY π (ℓ₁ :: ℓ₂ :: rest)) (clsPairedZ π (ℓ₁ :: ℓ₂ :: rest)) Vpair
        (1 + MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂)) hdep_pair
      have hrest_rk := partMatrix_rank_eq_inter
        (clsPairedY π (ℓ₁ :: ℓ₂ :: rest)) (clsPairedZ π (ℓ₁ :: ℓ₂ :: rest)) Vrest
        (clsPairedPoly F π rest) hdep_rest
      rw [hYpair, hZpair] at hpair_rk
      rw [hYrest, hZrest, clsPairedPoly_rank_eq F π rest hnd2.2] at hrest_rk
      rw [show clsPairedPoly F π (ℓ₁ :: ℓ₂ :: rest) =
            (1 + MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂)) *
              clsPairedPoly F π rest from rfl,
          hmul_rk, hpair_rk, hrest_rk]
      -- Rank of `1 + X y * X z` on `({y}, {z})` is `2` (`2 × 2` identity matrix!)
      have hrk2 : (partMatrix ({clsPathVar π ℓ₁} : Finset _) ({clsPathVar π ℓ₂} : Finset _)
          (1 + MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂) :
            MvPolynomial _ F)).rank = 2 := by
        have hle := partMatrix_rank_le_two_pow_min ({clsPathVar π ℓ₁} : Finset _) ({clsPathVar π ℓ₂} : Finset _)
          (1 + MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂) : MvPolynomial _ F)
        simp only [Finset.card_singleton, min_self, pow_one] at hle
        refine le_antisymm hle ?_
        let r0 : Finset.powerset ({clsPathVar π ℓ₁} : Finset _) := ⟨∅, by simp⟩
        let r1 : Finset.powerset ({clsPathVar π ℓ₁} : Finset _) := ⟨{clsPathVar π ℓ₁}, by simp⟩
        let c0 : Finset.powerset ({clsPathVar π ℓ₂} : Finset _) := ⟨∅, by simp⟩
        let c1 : Finset.powerset ({clsPathVar π ℓ₂} : Finset _) := ⟨{clsPathVar π ℓ₂}, by simp⟩
        let M := partMatrix ({clsPathVar π ℓ₁} : Finset _) ({clsPathVar π ℓ₂} : Finset _)
          (1 + MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂) : MvPolynomial _ F)
        have hXX : (MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂) :
            MvPolynomial (Fin (d * (2 * 2))) F) =
            MvPolynomial.monomial
              (Finsupp.single (clsPathVar π ℓ₁) 1 + Finsupp.single (clsPathVar π ℓ₂) 1) 1 := by
          simp [MvPolynomial.X]
        have h00 : M r0 c0 = 1 := by
          change (1 + MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂) :
            MvPolynomial (Fin (d * (2 * 2))) F).coeff (subsetMono (∅ ∪ ∅)) = 1
          have hsub : subsetMono (∅ ∪ (∅ : Finset (Fin (d * (2 * 2))))) = 0 := by simp [subsetMono]
          rw [hsub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_one]
          have hmul0 : (MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂) :
              MvPolynomial _ F).coeff 0 = 0 := by
            rw [hXX, MvPolynomial.coeff_monomial]
            have hne : Finsupp.single (clsPathVar π ℓ₁) 1 + Finsupp.single (clsPathVar π ℓ₂) 1 ≠ 0 := by
              intro h; have := congrArg (fun f : Fin _ →₀ Nat => f (clsPathVar π ℓ₁)) h
              simp [hv12] at this
            simp [hne]
          simp [hmul0]
        have h01 : M r0 c1 = 0 := by
          change (1 + MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂) :
            MvPolynomial (Fin (d * (2 * 2))) F).coeff (subsetMono (∅ ∪ {clsPathVar π ℓ₂})) = 0
          have hmon : subsetMono ((∅ : Finset (Fin (d * (2 * 2)))) ∪ {clsPathVar π ℓ₂}) =
              Finsupp.single (clsPathVar π ℓ₂) 1 := by simp [subsetMono]
          rw [hmon, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          have hc1 : (1 : MvPolynomial (Fin (d * (2 * 2))) F).coeff (Finsupp.single (clsPathVar π ℓ₂) 1) = 0 := by
            rw [MvPolynomial.coeff_one]
            have hne : (Finsupp.single (clsPathVar π ℓ₂) 1 : Fin _ →₀ Nat) ≠ 0 := by
              intro h; have := congrArg (fun f : Fin _ →₀ Nat => f (clsPathVar π ℓ₂)) h
              simp at this
            simp [hne.symm]
          have hc2 : (MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂) :
              MvPolynomial _ F).coeff (Finsupp.single (clsPathVar π ℓ₂) 1) = 0 := by
            rw [hXX, MvPolynomial.coeff_monomial]
            have hne : Finsupp.single (clsPathVar π ℓ₁) 1 + Finsupp.single (clsPathVar π ℓ₂) 1 ≠
                Finsupp.single (clsPathVar π ℓ₂) 1 := by
              intro h; have := congrArg (fun f : Fin _ →₀ Nat => f (clsPathVar π ℓ₁)) h
              simp [hv12] at this
            simp [hne]
          rw [hc1, hc2, add_zero]
        have h10 : M r1 c0 = 0 := by
          change (1 + MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂) :
            MvPolynomial (Fin (d * (2 * 2))) F).coeff (subsetMono ({clsPathVar π ℓ₁} ∪ ∅)) = 0
          have hmon : subsetMono ({clsPathVar π ℓ₁} ∪ (∅ : Finset (Fin (d * (2 * 2))))) =
              Finsupp.single (clsPathVar π ℓ₁) 1 := by simp [subsetMono]
          rw [hmon, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          have hc1 : (1 : MvPolynomial (Fin (d * (2 * 2))) F).coeff (Finsupp.single (clsPathVar π ℓ₁) 1) = 0 := by
            rw [MvPolynomial.coeff_one]
            have hne : (Finsupp.single (clsPathVar π ℓ₁) 1 : Fin _ →₀ Nat) ≠ 0 := by
              intro h; have := congrArg (fun f : Fin _ →₀ Nat => f (clsPathVar π ℓ₁)) h
              simp at this
            simp [hne.symm]
          have hc2 : (MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂) :
              MvPolynomial _ F).coeff (Finsupp.single (clsPathVar π ℓ₁) 1) = 0 := by
            rw [hXX, MvPolynomial.coeff_monomial]
            have hne : Finsupp.single (clsPathVar π ℓ₁) 1 + Finsupp.single (clsPathVar π ℓ₂) 1 ≠
                Finsupp.single (clsPathVar π ℓ₁) 1 := by
              intro h; have := congrArg (fun f : Fin _ →₀ Nat => f (clsPathVar π ℓ₂)) h
              simp [hv12.symm] at this
            simp [hne]
          rw [hc1, hc2, add_zero]
        have h11 : M r1 c1 = 1 := by
          change (1 + MvPolynomial.X (clsPathVar π ℓ₁) * MvPolynomial.X (clsPathVar π ℓ₂) :
            MvPolynomial (Fin (d * (2 * 2))) F).coeff
            (subsetMono ({clsPathVar π ℓ₁} ∪ {clsPathVar π ℓ₂})) = 1
          have hmon : subsetMono (({clsPathVar π ℓ₁} : Finset (Fin (d * (2 * 2)))) ∪ {clsPathVar π ℓ₂}) =
              Finsupp.single (clsPathVar π ℓ₁) 1 + Finsupp.single (clsPathVar π ℓ₂) 1 := by
            rw [subsetMono_union (by simp [hv12])]
            simp [subsetMono]
          rw [hmon, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          have hc1 : (1 : MvPolynomial (Fin (d * (2 * 2))) F).coeff
              (Finsupp.single (clsPathVar π ℓ₁) 1 + Finsupp.single (clsPathVar π ℓ₂) 1) = 0 := by
            rw [MvPolynomial.coeff_one]
            have hne : Finsupp.single (clsPathVar π ℓ₁) 1 + Finsupp.single (clsPathVar π ℓ₂) 1 ≠ 0 := by
              intro h; have := congrArg (fun f : Fin _ →₀ Nat => f (clsPathVar π ℓ₁)) h
              simp [hv12] at this
            simp [hne.symm]
          rw [hc1, zero_add, hXX, MvPolynomial.coeff_monomial]; simp
        let v0 : LinearMap.range M.mulVecLin := ⟨M.mulVec (Pi.single c0 1), ⟨Pi.single c0 1, rfl⟩⟩
        let v1 : LinearMap.range M.mulVecLin := ⟨M.mulVec (Pi.single c1 1), ⟨Pi.single c1 1, rfl⟩⟩
        have hli : LinearIndependent F ![v0, v1] := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          have hcr0 := congrArg (fun w : LinearMap.range M.mulVecLin => (w : _ → F) r0) hg
          have hcr1 := congrArg (fun w : LinearMap.range M.mulVecLin => (w : _ → F) r1) hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add,
            Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero,
            Pi.zero_apply, v0, v1, Matrix.mulVec_single, Matrix.col_apply, op_smul_eq_smul, one_smul,
            h00, h01, h10, h11, mul_one, mul_zero, add_zero, zero_add] at hcr0 hcr1
          intro i; fin_cases i <;> assumption
        have hcard := LinearIndependent.fintype_card_le_finrank hli
        simpa [Matrix.rank, Fintype.card_fin] using hcard
      rw [hrk2]
      have hlen : (ℓ₁ :: ℓ₂ :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
      rw [hlen, pow_succ']

/-- Helper: every active layer `ℓ` in `clsActiveList a` has index equal to `clsActiveRank a ℓ`. -/
private theorem clsActiveList_getElem_rank {d : Nat} (a : Fin d → Bool) :
    (clsActiveList a).Nodup ∧
    (clsActiveList a).length = (clsActiveSet a).card ∧
    ∀ (i : Nat) (hi : i < (clsActiveList a).length),
      clsActiveRank a ((clsActiveList a).get ⟨i, hi⟩) = i := by
  have hsorted : (clsActiveList a).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange d).filter _
  have hnd : (clsActiveList a).Nodup := hsorted.imp fun {_ _} h => ne_of_lt h
  have hmem_iff : ∀ ℓ : Fin d, ℓ ∈ clsActiveList a ↔ ℓ ∈ clsActiveSet a := fun ℓ => by
    simp [clsActiveList, clsActiveSet]
  have hlen : (clsActiveList a).length = (clsActiveSet a).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext ℓ; simp [hmem_iff]
  refine ⟨hnd, hlen, fun i hi => ?_⟩
  let L := clsActiveList a
  let ℓ := L.get ⟨i, hi⟩
  have hsub_eq : (Finset.univ.filter fun j : Fin d => j.val < ℓ.val ∧ a j = true) =
      (L.take i).toFinset := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨hjl, haj⟩
      have hj_mem : j ∈ L := (hmem_iff j).mpr (by simp [clsActiveSet, haj])
      obtain ⟨k, hk, hkj⟩ := List.getElem_of_mem hj_mem
      have hki : k < i := by
        by_contra hge; simp only [Nat.not_lt] at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · have : L[i] = ℓ := rfl
          rw [this] at hkj; rw [hkj] at hjl; exact Nat.lt_irrefl _ hjl
        · have hlt' := List.pairwise_iff_getElem.mp hsorted i k hi hk hlt
          rw [hkj] at hlt'; exact Nat.lt_asymm hjl hlt'
      exact List.mem_take_iff_getElem.mpr ⟨k, by omega, by simpa using hkj⟩
    · intro hj
      obtain ⟨k, hk, hkj⟩ := List.mem_take_iff_getElem.mp hj
      have hk' : k < L.length := by omega
      have hlt' := List.pairwise_iff_getElem.mp hsorted k i hk' hi (by omega)
      have hj_mem : j ∈ L := hkj ▸ List.getElem_mem hk'
      exact ⟨hkj ▸ hlt', (Finset.mem_filter.mp ((hmem_iff j).mp hj_mem)).2⟩
  unfold clsActiveRank
  rw [hsub_eq, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist i _)),
    List.length_take, Nat.min_eq_left (le_of_lt hi)]

/-- Connecting `(clsVarRestr d ω).ySet` / `zSet` to `clsPairedY` / `clsPairedZ`. -/
private theorem clsVarRestr_yz_eq {d : Nat} (ω : CLSSample d) :
    (clsVarRestr d ω).ySet = clsPairedY ω.1 (clsActiveList ω.2) ∧
    (clsVarRestr d ω).zSet = clsPairedZ ω.1 (clsActiveList ω.2) := by
  have hspec := clsActiveList_getElem_rank ω.2
  have hmemY : ∀ (ls : List (Fin d)) (v : Fin (d * (2 * 2))),
      v ∈ clsPairedY ω.1 ls ↔ ∃ (i : Nat) (hi : i < ls.length), i % 2 = 0 ∧ v = clsPathVar ω.1 ls[i] := by
    intro ls; induction ls using List.twoStepInduction with
    | nil => intro v; simp [clsPairedY]
    | singleton ℓ =>
        intro v; simp only [clsPairedY, Finset.mem_singleton, List.length_singleton]
        constructor
        · rintro rfl; exact ⟨0, by omega, by norm_num, rfl⟩
        · rintro ⟨i, hi, _, rfl⟩
          have hi0 : i = 0 := by omega
          subst hi0; rfl
    | cons_cons ℓ₁ ℓ₂ rest ih =>
        intro v; simp only [clsPairedY, Finset.mem_insert, ih]
        constructor
        · rintro (rfl | ⟨i, hi, hpar, rfl⟩)
          · exact ⟨0, by simp, by norm_num, rfl⟩
          · exact ⟨i + 2, by simp; omega, by omega, by simp⟩
        · rintro ⟨i, hi, hpar, rfl⟩
          match i with
          | 0 => exact Or.inl rfl
          | 1 => omega
          | j + 2 => exact Or.inr ⟨j, by simp at hi; omega, by omega, by simp⟩
  have hmemZ : ∀ (ls : List (Fin d)) (v : Fin (d * (2 * 2))),
      v ∈ clsPairedZ ω.1 ls ↔ ∃ (i : Nat) (hi : i < ls.length), i % 2 = 1 ∧ v = clsPathVar ω.1 ls[i] := by
    intro ls; induction ls using List.twoStepInduction with
    | nil => intro v; simp [clsPairedZ]
    | singleton ℓ =>
        intro v; simp only [clsPairedZ, Finset.notMem_empty, false_iff, List.length_singleton]
        rintro ⟨i, hi, hpar, _⟩; omega
    | cons_cons ℓ₁ ℓ₂ rest ih =>
        intro v; simp only [clsPairedZ, Finset.mem_insert, ih]
        constructor
        · rintro (rfl | ⟨i, hi, hpar, rfl⟩)
          · exact ⟨1, by simp, by norm_num, rfl⟩
          · exact ⟨i + 2, by simp; omega, by omega, by simp⟩
        · rintro ⟨i, hi, hpar, rfl⟩
          match i with
          | 0 => omega
          | 1 => exact Or.inl rfl
          | j + 2 => exact Or.inr ⟨j, by simp at hi; omega, by omega, by simp⟩
  have hzero_eq : ∀ a b : Fin 2, a + b = 0 ↔ a = b := fun a b => by fin_cases a <;> fin_cases b <;> decide
  constructor
  · ext v
    obtain ⟨ℓ, u, w, rfl⟩ := exists_immVar v
    rw [VarRestr.ySet, Finset.mem_filter, hmemY]
    simp only [Finset.mem_univ, true_and, clsVarRestr_immVar]
    constructor
    · intro h
      by_cases ha : ω.2 ℓ = false
      · simp only [ha, ↓reduceIte] at h; split_ifs at h
      · have hat : ω.2 ℓ = true := Bool.eq_true_of_not_eq_false ha
        simp only [ha] at h
        by_cases hpar : clsActiveRank ω.2 ℓ % 2 = 0
        · simp only [hpar, ↓reduceIte] at h
          by_cases h00 : u + clsPath ω.1 ℓ.castSucc = 0 ∧ w + clsPath ω.1 ℓ.succ = 0
          · have hu : u = clsPath ω.1 ℓ.castSucc := (hzero_eq _ _).mp h00.1
            have hw : w = clsPath ω.1 ℓ.succ := (hzero_eq _ _).mp h00.2
            have hmem : ℓ ∈ clsActiveList ω.2 := by simp [clsActiveList, hat]
            obtain ⟨i, hi, hli⟩ := List.getElem_of_mem hmem
            have hrk : i = clsActiveRank ω.2 ℓ := by rw [← hli]; exact (hspec.2.2 i hi).symm
            exact ⟨i, hi, hrk ▸ hpar, by rw [hu, hw, ← hli]; rfl⟩
          · simp only [h00, ↓reduceIte] at h; split_ifs at h
        · simp only [hpar, ↓reduceIte] at h; split_ifs at h
    · rintro ⟨i, hi, hpar, heq⟩
      have hli := (immVar_inj.mp heq).1
      have hu := (immVar_inj.mp heq).2.1
      have hw := (immVar_inj.mp heq).2.2
      rw [← hli] at hu hw
      have hℓ_mem : (clsActiveList ω.2).get ⟨i, hi⟩ ∈ clsActiveList ω.2 := List.get_mem _ _
      have hat : ω.2 ℓ = true := by rw [hli]; exact (List.mem_filter.mp hℓ_mem).2
      have hrk : clsActiveRank ω.2 ℓ = i := by rw [hli]; exact hspec.2.2 i hi
      simp [hat, hrk, hpar, hu, hw, fin2_add_self]
  · ext v
    obtain ⟨ℓ, u, w, rfl⟩ := exists_immVar v
    rw [VarRestr.zSet, Finset.mem_filter, hmemZ]
    simp only [Finset.mem_univ, true_and, clsVarRestr_immVar]
    constructor
    · intro h
      by_cases ha : ω.2 ℓ = false
      · simp only [ha, ↓reduceIte] at h; split_ifs at h
      · have hat : ω.2 ℓ = true := Bool.eq_true_of_not_eq_false ha
        simp only [ha] at h
        by_cases hpar : clsActiveRank ω.2 ℓ % 2 = 0
        · simp only [hpar, ↓reduceIte] at h; split_ifs at h
        · simp only [hpar, ↓reduceIte] at h
          by_cases h00 : u + clsPath ω.1 ℓ.castSucc = 0 ∧ w + clsPath ω.1 ℓ.succ = 0
          · have hu : u = clsPath ω.1 ℓ.castSucc := (hzero_eq _ _).mp h00.1
            have hw : w = clsPath ω.1 ℓ.succ := (hzero_eq _ _).mp h00.2
            have hmem : ℓ ∈ clsActiveList ω.2 := by simp [clsActiveList, hat]
            obtain ⟨i, hi, hli⟩ := List.getElem_of_mem hmem
            have hrk : i = clsActiveRank ω.2 ℓ := by rw [← hli]; exact (hspec.2.2 i hi).symm
            exact ⟨i, hi, by omega, by rw [hu, hw, ← hli]; rfl⟩
          · simp only [h00, ↓reduceIte] at h; split_ifs at h
    · rintro ⟨i, hi, hpar, heq⟩
      have hli := (immVar_inj.mp heq).1
      have hu := (immVar_inj.mp heq).2.1
      have hw := (immVar_inj.mp heq).2.2
      rw [← hli] at hu hw
      have hℓ_mem : (clsActiveList ω.2).get ⟨i, hi⟩ ∈ clsActiveList ω.2 := List.get_mem _ _
      have hat : ω.2 ℓ = true := by rw [hli]; exact (List.mem_filter.mp hℓ_mem).2
      have hrk : clsActiveRank ω.2 ℓ = i := by rw [hli]; exact hspec.2.2 i hi
      simp [hat, hrk, show i % 2 ≠ 0 by omega, hu, hw, fin2_add_self]

/-- Exact evaluation of `(clsVarRestr d ω).apply (immPoly F 2 d) = clsPairedPoly F ω.1 (clsActiveList ω.2)`. -/
theorem cls_imm_restr_eval (F : Type) [CommSemiring F] {d : Nat} (ω : CLSSample d) :
    (clsVarRestr d ω).apply (immPoly F 2 d) = clsPairedPoly F ω.1 (clsActiveList ω.2) := by
  have hmat := congrFun (congrFun (cls_restr_matProd_eq F ω) 0) 0
  rw [Matrix.map_apply] at hmat
  change (clsVarRestr d ω).apply (immPoly F 2 d) = (List.ofFn (clsStdMat F d ω)).prod 0 0 at hmat
  rw [hmat]
  let mkAct (ℓ : Fin d) (isY : Bool) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (d * (2 * 2))) F) :=
    if isY then
      fun i j => if i = 0 ∧ j = 0 then MvPolynomial.X (clsPathVar ω.1 ℓ) else if i = 0 ∧ j = 1 then 1 else 0
    else
      fun i j => if i = 0 ∧ j = 0 then MvPolynomial.X (clsPathVar ω.1 ℓ) else if i = 1 ∧ j = 0 then 1 else 0
  have hdrop : (List.ofFn (clsStdMat F d ω)).prod =
      ((clsActiveList ω.2).zipIdx.map fun p => mkAct p.1 (decide (p.2 % 2 = 0))).prod := by
    have hofFn : List.ofFn (clsStdMat F d ω) = (List.finRange d).map (clsStdMat F d ω) := by
      apply List.ext_getElem <;> simp
    rw [hofFn]
    have hspec := clsActiveList_getElem_rank ω.2
    have hfilt : ((List.finRange d).map (clsStdMat F d ω)).prod =
        ((clsActiveList ω.2).map (clsStdMat F d ω)).prod := by
      unfold clsActiveList
      have haux : ∀ ls : List (Fin d),
          (ls.map (clsStdMat F d ω)).prod = ((ls.filter fun ℓ => ω.2 ℓ).map (clsStdMat F d ω)).prod := by
        intro ls; induction ls with
        | nil => simp
        | cons ℓ tl ih =>
            simp only [List.map_cons, List.prod_cons, List.filter_cons]
            cases ha : ω.2 ℓ
            · simp [clsStdMat, ha, ih]
            · simp [ih]
      exact haux (List.finRange d)
    rw [hfilt]
    congr 1; apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_map] at h1
      simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
      let A := clsActiveList ω.2
      have hℓ_mem : A[i] ∈ A := List.getElem_mem h1
      have hat : ω.2 A[i] = true := (List.mem_filter.mp hℓ_mem).2
      have hrk : clsActiveRank ω.2 A[i] = i := by
        simpa [A, List.get_eq_getElem] using hspec.2.2 i h1
      change clsStdMat F d ω A[i] = mkAct A[i] (decide (i % 2 = 0))
      dsimp only [clsStdMat, mkAct]
      rw [hat, hrk]
      by_cases hpar : i % 2 = 0
      · simp only [hpar, Bool.true_eq_false, ↓reduceIte, decide_true]; rfl
      · simp only [hpar, Bool.true_eq_false, ↓reduceIte]; rfl
  rw [hdrop]
  -- Two-step induction on `ls` starting from any even offset `2 * q`
  have hprod00 : ∀ (ls : List (Fin d)) (q : Nat),
      ((ls.zipIdx (2 * q)).map fun p => mkAct p.1 (decide (p.2 % 2 = 0))).prod 0 0 =
        clsPairedPoly F ω.1 ls := by
    intro ls; induction ls using List.twoStepInduction with
    | nil => intro _; simp [clsPairedPoly]
    | singleton ℓ =>
        intro q
        rw [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.prod_singleton]
        simp [Nat.mul_mod_right, mkAct, clsPairedPoly]
    | cons_cons ℓ₁ ℓ₂ rest ih =>
        intro q
        simp only [List.zipIdx_cons, List.map_cons, List.prod_cons, Nat.mul_mod_right, decide_true,
          show (2 * q + 1) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by omega, decide_false,
          show 2 * q + 1 + 1 = 2 * (q + 1) by omega]
        rw [← Matrix.mul_assoc]
        let Ppair : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (d * (2 * 2))) F) :=
          Matrix.of fun i j => if i = 0 ∧ j = 0 then
            1 + MvPolynomial.X (clsPathVar ω.1 ℓ₁) * MvPolynomial.X (clsPathVar ω.1 ℓ₂) else 0
        have hpair : mkAct ℓ₁ true * mkAct ℓ₂ false = Ppair := by
          ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp [Ppair, mkAct]
          ring
        rw [hpair, Matrix.mul_apply, Fin.sum_univ_two]
        simp [Ppair, ih (q + 1), clsPairedPoly]
  simpa using hprod00 (clsActiveList ω.2) 0

/-- **Algorithm 1 High-Rank Witness (`CLS '19` Lemma 18 Part 1):**
over every field `F`, for every `d : Nat` and EVERY sample `ω : CLSSample d` (with probability `1`),
`(partMatrix ρ.ySet ρ.zSet (ρ.apply (immPoly F 2 d))).rank = 2 ^ ((clsActiveSet ω.2).card / 2)`
and `1 / Real.sqrt 2 ≤ relrk ρ.ySet ρ.zSet (ρ.apply (immPoly F 2 d))`. -/
theorem cls_lemma18_part1 (F : Type) [Field F] {d : Nat} (ω : CLSSample d) :
    let ρ := clsVarRestr d ω
    (partMatrix ρ.ySet ρ.zSet (ρ.apply (immPoly F 2 d))).rank =
      2 ^ ((clsActiveSet ω.2).card / 2) ∧
    1 / Real.sqrt 2 ≤ relrk ρ.ySet ρ.zSet (ρ.apply (immPoly F 2 d)) := by
  intro ρ
  have hyz := clsVarRestr_yz_eq ω
  have hspec := clsActiveList_getElem_rank ω.2
  have hrk : (partMatrix ρ.ySet ρ.zSet (ρ.apply (immPoly F 2 d))).rank =
      2 ^ ((clsActiveSet ω.2).card / 2) := by
    rw [cls_imm_restr_eval F ω, hyz.1, hyz.2, clsPairedPoly_rank_eq F ω.1 (clsActiveList ω.2) hspec.1,
      hspec.2.1]
  refine ⟨hrk, ?_⟩
  unfold relrk; rw [hrk]
  have hcard_sum : ρ.ySet.card + ρ.zSet.card = (clsActiveSet ω.2).card := by
    rw [hyz.1, hyz.2, ← hspec.2.1]
    have haux : ∀ (ls : List (Fin d)), ls.Nodup →
        (clsPairedY ω.1 ls).card + (clsPairedZ ω.1 ls).card = ls.length := by
      intro ls; induction ls using List.twoStepInduction with
      | nil => intro _; simp [clsPairedY, clsPairedZ]
      | singleton ℓ => intro _; simp [clsPairedY, clsPairedZ]
      | cons_cons ℓ₁ ℓ₂ rest ih =>
          intro hnd
          have hnd1 := List.nodup_cons.mp hnd
          have hnd2 := List.nodup_cons.mp hnd1.2
          have hnotY : clsPathVar ω.1 ℓ₁ ∉ clsPairedY ω.1 rest := fun h => by
            obtain ⟨ℓ, hℓ, heq⟩ := clsPairedY_sub ω.1 rest h
            exact hnd1.1 (List.mem_cons_of_mem _ (clsPathVar_inj ω.1 heq ▸ hℓ))
          have hnotZ : clsPathVar ω.1 ℓ₂ ∉ clsPairedZ ω.1 rest := fun h => by
            obtain ⟨ℓ, hℓ, heq⟩ := clsPairedZ_sub ω.1 rest h
            exact hnd2.1 (clsPathVar_inj ω.1 heq ▸ hℓ)
          simp only [clsPairedY, clsPairedZ, Finset.card_insert_of_notMem hnotY,
            Finset.card_insert_of_notMem hnotZ, List.length_cons]
          have := ih hnd2.2; omega
    exact haux (clsActiveList ω.2) hspec.1
  rw [hcard_sum]
  let m := (clsActiveSet ω.2).card / 2
  have hle_2m1 : (clsActiveSet ω.2).card ≤ 2 * m + 1 := by omega
  have hden_le : Real.sqrt ((2 : ℝ) ^ (clsActiveSet ω.2).card) ≤ ((2 ^ m : Nat) : ℝ) * Real.sqrt 2 := by
    have hpow : (2 : ℝ) ^ (clsActiveSet ω.2).card ≤ (2 : ℝ) ^ (2 * m + 1) :=
      pow_le_pow_right₀ (by norm_num) hle_2m1
    calc Real.sqrt ((2 : ℝ) ^ (clsActiveSet ω.2).card)
        ≤ Real.sqrt ((2 : ℝ) ^ (2 * m + 1)) := Real.sqrt_le_sqrt hpow
      _ = Real.sqrt ((((2 ^ m : Nat) : ℝ) ^ 2) * 2) := by
          congr 1; push_cast; rw [pow_succ, mul_comm 2 m, pow_mul]
      _ = ((2 ^ m : Nat) : ℝ) * Real.sqrt 2 := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by positivity))]
  simpa only [one_mul, mul_comm] using hden_le

/-!
## Section 2. Random-Restriction Rank Collapse (`CLS '19` Lemma 18 Parts 2–3, Claims 19 & 21)
-/

/-- Two-stage Fubini tail bound on the product probability space `clsProbSpace d`. -/
private theorem cls_prod_two_stage {d : Nat}
    (E : CLSSample d → Prop) (Good : (Fin (d - 1) → Fin 2) → Prop)
    [DecidablePred E] [DecidablePred Good]
    {p₁ p₂ : ℝ} (hp₂_nn : 0 ≤ p₂)
    (hp₁ : (clsPiProbSpace d).probOfEvent (fun π => ¬ Good π) ≤ p₁)
    (hp₂ : ∀ π, Good π → (clsActProbSpace d).probOfEvent (fun a => E (π, a)) ≤ p₂) :
    (clsProbSpace d).probOfEvent E ≤ p₁ + p₂ := by
  classical
  unfold FinProbSpace.probOfEvent clsProbSpace; dsimp only
  have hsplit : ∑ ω ∈ Finset.univ.filter E, (clsPiProbSpace d).prob ω.1 * (clsActProbSpace d).prob ω.2 =
      (∑ π ∈ Finset.univ.filter (fun π => ¬ Good π),
        (clsPiProbSpace d).prob π * (clsActProbSpace d).probOfEvent (fun a => E (π, a))) +
      (∑ π ∈ Finset.univ.filter Good,
        (clsPiProbSpace d).prob π * (clsActProbSpace d).probOfEvent (fun a => E (π, a))) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have h1 : ∀ π : Fin (d - 1) → Fin 2,
        (∑ a : Fin d → Bool, if E (π, a) then (clsPiProbSpace d).prob π * (clsActProbSpace d).prob a else 0) =
          (clsPiProbSpace d).prob π * (clsActProbSpace d).probOfEvent (fun a => E (π, a)) := fun π => by
      unfold FinProbSpace.probOfEvent; rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    simp_rw [h1]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Good, add_comm]
  rw [hsplit]
  have h1 : ∑ π ∈ Finset.univ.filter (fun π => ¬ Good π),
        (clsPiProbSpace d).prob π * (clsActProbSpace d).probOfEvent (fun a => E (π, a)) ≤ p₁ := by
    calc ∑ π ∈ Finset.univ.filter (fun π => ¬ Good π),
            (clsPiProbSpace d).prob π * (clsActProbSpace d).probOfEvent (fun a => E (π, a))
        ≤ ∑ π ∈ Finset.univ.filter (fun π => ¬ Good π), (clsPiProbSpace d).prob π := by
          refine Finset.sum_le_sum fun π _ => ?_
          have hle1 : (clsActProbSpace d).probOfEvent (fun a => E (π, a)) ≤ 1 := by
            unfold FinProbSpace.probOfEvent
            calc ∑ a ∈ Finset.univ.filter (fun a => E (π, a)), (clsActProbSpace d).prob a
                ≤ ∑ a : Fin d → Bool, (clsActProbSpace d).prob a :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun a _ _ => (clsActProbSpace d).nonneg a
              _ = 1 := (clsActProbSpace d).sum_one
          nlinarith [(clsPiProbSpace d).nonneg π]
      _ ≤ p₁ := hp₁
  have h2 : ∑ π ∈ Finset.univ.filter Good,
        (clsPiProbSpace d).prob π * (clsActProbSpace d).probOfEvent (fun a => E (π, a)) ≤ p₂ := by
    calc ∑ π ∈ Finset.univ.filter Good,
            (clsPiProbSpace d).prob π * (clsActProbSpace d).probOfEvent (fun a => E (π, a))
        ≤ ∑ π ∈ Finset.univ.filter Good, (clsPiProbSpace d).prob π * p₂ :=
          Finset.sum_le_sum fun π hπ =>
            mul_le_mul_of_nonneg_left (hp₂ π (Finset.mem_filter.mp hπ).2)
              ((clsPiProbSpace d).nonneg π)
      _ = (∑ π ∈ Finset.univ.filter Good, (clsPiProbSpace d).prob π) * p₂ := by rw [Finset.sum_mul]
      _ ≤ 1 * p₂ := by
          refine mul_le_mul_of_nonneg_right ?_ hp₂_nn
          calc ∑ π ∈ Finset.univ.filter Good, (clsPiProbSpace d).prob π
              ≤ ∑ π : Fin (d - 1) → Fin 2, (clsPiProbSpace d).prob π :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun π _ _ => (clsPiProbSpace d).nonneg π
            _ = 1 := (clsPiProbSpace d).sum_one
      _ = p₂ := one_mul p₂
  linarith

/-- Interior same-parity layer extraction: any set `S ⊆ Fin (d * 4)` of variables touches a set
`L_par ⊆ Fin d` of interior (`1 ≤ ℓ.val ∧ ℓ.val + 1 < d`) same-parity layers with
`S.card ≤ 8 + 8 * L_par.card` and a witness variable `v ℓ ∈ S` in each layer `ℓ ∈ L_par`. -/
private theorem cls_interior_same_parity_layers {d : Nat} (S : Finset (Fin (d * (2 * 2)))) :
    ∃ (par : Nat) (L : Finset (Fin d)),
      (∀ ℓ ∈ L, 1 ≤ ℓ.val ∧ ℓ.val + 1 < d ∧ ℓ.val % 2 = par ∧
        ∃ u w : Fin 2, immVar ℓ u w ∈ S) ∧
      S.card ≤ 8 + 8 * L.card := by
  classical
  let layerOf : Fin (d * (2 * 2)) → Fin d := fun v => (finProdFinEquiv.symm v).1
  have hlayer_imm : ∀ (ℓ : Fin d) (u w : Fin 2), layerOf (immVar ℓ u w) = ℓ := fun ℓ u w => by
    unfold layerOf immVar; rw [Equiv.symm_apply_apply]
  have hfiber_le : ∀ ℓ : Fin d, (S.filter fun v => layerOf v = ℓ).card ≤ 4 := fun ℓ => by
    let f : Fin 2 × Fin 2 → Fin (d * (2 * 2)) := fun p => immVar ℓ p.1 p.2
    have hsub : S.filter (fun v => layerOf v = ℓ) ⊆ Finset.univ.image f := by
      intro v hv
      obtain ⟨ℓ', u, w, rfl⟩ := exists_immVar v
      have hEq : ℓ' = ℓ := by simpa [hlayer_imm] using (Finset.mem_filter.mp hv).2
      subst hEq; exact Finset.mem_image.mpr ⟨(u, w), Finset.mem_univ _, rfl⟩
    calc (S.filter fun v => layerOf v = ℓ).card
        ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 2 × Fin 2)).card := Finset.card_image_le
      _ = 4 := by simp
  let Sbdry := S.filter fun v => (layerOf v).val = 0 ∨ (layerOf v).val + 1 = d
  let S0 := S.filter fun v => 1 ≤ (layerOf v).val ∧ (layerOf v).val + 1 < d ∧ (layerOf v).val % 2 = 0
  let S1 := S.filter fun v => 1 ≤ (layerOf v).val ∧ (layerOf v).val + 1 < d ∧ (layerOf v).val % 2 = 1
  have hS_sub : S ⊆ Sbdry ∪ (S0 ∪ S1) := by
    intro v hv
    simp only [Sbdry, S0, S1, Finset.mem_union, Finset.mem_filter]
    have hlt := (layerOf v).isLt
    rcases Nat.mod_two_eq_zero_or_one (layerOf v).val with hpar | hpar
    · by_cases h0 : (layerOf v).val = 0
      · exact Or.inl ⟨hv, Or.inl h0⟩
      · by_cases h1 : (layerOf v).val + 1 = d
        · exact Or.inl ⟨hv, Or.inr h1⟩
        · exact Or.inr (Or.inl ⟨hv, by omega, by omega, hpar⟩)
    · by_cases h0 : (layerOf v).val = 0
      · exact Or.inl ⟨hv, Or.inl h0⟩
      · by_cases h1 : (layerOf v).val + 1 = d
        · exact Or.inl ⟨hv, Or.inr h1⟩
        · exact Or.inr (Or.inr ⟨hv, by omega, by omega, hpar⟩)
  have hbdry_le : Sbdry.card ≤ 8 := by
    by_cases hd0 : d = 0
    · subst hd0
      have hemp : Sbdry = ∅ := by ext v; exact Fin.elim0 v
      simp [hemp]
    · let l0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
      let l1 : Fin d := ⟨d - 1, by omega⟩
      have hsub : Sbdry ⊆ (S.filter fun v => layerOf v = l0) ∪ (S.filter fun v => layerOf v = l1) := by
        intro v hv
        obtain ⟨hvS, hor⟩ := Finset.mem_filter.mp hv
        simp only [Finset.mem_union, Finset.mem_filter]
        rcases hor with h0 | h1
        · exact Or.inl ⟨hvS, Fin.ext h0⟩
        · exact Or.inr ⟨hvS, Fin.ext (show (layerOf v).val = d - 1 by omega)⟩
      calc Sbdry.card
          ≤ ((S.filter fun v => layerOf v = l0) ∪ (S.filter fun v => layerOf v = l1)).card :=
            Finset.card_le_card hsub
        _ ≤ (S.filter fun v => layerOf v = l0).card + (S.filter fun v => layerOf v = l1).card :=
            Finset.card_union_le _ _
        _ ≤ 4 + 4 := Nat.add_le_add (hfiber_le l0) (hfiber_le l1)
  let L0 := S0.image layerOf
  let L1 := S1.image layerOf
  have hS0_le : S0.card ≤ 4 * L0.card := by
    have hsub : S0 ⊆ L0.biUnion fun ℓ => S.filter fun v => layerOf v = ℓ := by
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨layerOf v, Finset.mem_image_of_mem _ hv,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, rfl⟩⟩
    calc S0.card
        ≤ (L0.biUnion fun ℓ => S.filter fun v => layerOf v = ℓ).card := Finset.card_le_card hsub
      _ ≤ ∑ ℓ ∈ L0, (S.filter fun v => layerOf v = ℓ).card := Finset.card_biUnion_le
      _ ≤ ∑ _ℓ ∈ L0, 4 := Finset.sum_le_sum fun ℓ _ => hfiber_le ℓ
      _ = 4 * L0.card := by simp [mul_comm]
  have hS1_le : S1.card ≤ 4 * L1.card := by
    have hsub : S1 ⊆ L1.biUnion fun ℓ => S.filter fun v => layerOf v = ℓ := by
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨layerOf v, Finset.mem_image_of_mem _ hv,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, rfl⟩⟩
    calc S1.card
        ≤ (L1.biUnion fun ℓ => S.filter fun v => layerOf v = ℓ).card := Finset.card_le_card hsub
      _ ≤ ∑ ℓ ∈ L1, (S.filter fun v => layerOf v = ℓ).card := Finset.card_biUnion_le
      _ ≤ ∑ _ℓ ∈ L1, 4 := Finset.sum_le_sum fun ℓ _ => hfiber_le ℓ
      _ = 4 * L1.card := by simp [mul_comm]
  have hcard_S : S.card ≤ 8 + 4 * L0.card + 4 * L1.card := by
    have h1 := Finset.card_le_card hS_sub
    have h2 := Finset.card_union_le Sbdry (S0 ∪ S1)
    have h3 := Finset.card_union_le S0 S1
    omega
  by_cases hcmp : L1.card ≤ L0.card
  · refine ⟨0, L0, fun ℓ hℓ => ?_, by omega⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hℓ
    obtain ⟨hvS, h1, h2, h3⟩ := Finset.mem_filter.mp hv
    obtain ⟨ℓ', u, w, rfl⟩ := exists_immVar v
    rw [hlayer_imm] at h1 h2 h3 ⊢
    exact ⟨h1, h2, h3, u, w, hvS⟩
  · refine ⟨1, L1, fun ℓ hℓ => ?_, by omega⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hℓ
    obtain ⟨hvS, h1, h2, h3⟩ := Finset.mem_filter.mp hv
    obtain ⟨ℓ', u, w, rfl⟩ := exists_immVar v
    rw [hlayer_imm] at h1 h2 h3 ⊢
    exact ⟨h1, h2, h3, u, w, hvS⟩

/-- Disjoint 2-coordinate Chernoff bound on `clsPiProbSpace d`: for any set `L` of interior
same-parity layers and target endpoints `(u ℓ, w ℓ)`, at least `|L| / 8` layers are hit by
`clsPath π` except with probability `≤ exp(-|L| / 32)`. -/
private theorem cls_pi_hit_chernoff {d : Nat} (par : Nat) (L : Finset (Fin d))
    (hL : ∀ ℓ ∈ L, 1 ≤ ℓ.val ∧ ℓ.val + 1 < d ∧ ℓ.val % 2 = par)
    (u w : Fin d → Fin 2) :
    (clsPiProbSpace d).probOfEvent
      (fun π => ((L.filter fun ℓ => clsPath π ℓ.castSucc = u ℓ ∧ clsPath π ℓ.succ = w ℓ).card : ℝ) ≤
        (L.card : ℝ) / 8) ≤ Real.exp (-(L.card : ℝ) / 32) := by
  classical
  let B : Fin d → Finset (Fin (d - 1)) := fun ℓ =>
    if h : 1 ≤ ℓ.val ∧ ℓ.val + 1 < d then {⟨ℓ.val - 1, by omega⟩, ⟨ℓ.val, by omega⟩} else ∅
  have hdisj : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → Disjoint (B ℓ₁) (B ℓ₂) := by
    intro ℓ₁ h₁ ℓ₂ h₂ hne
    have h1 := hL ℓ₁ h₁; have h2 := hL ℓ₂ h₂
    simp only [B, h1.1, h1.2.1, h2.1, h2.2.1, and_self, ↓reduceDIte]
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj1 hj2
    have hval1 : j.val = ℓ₁.val - 1 ∨ j.val = ℓ₁.val := by
      rcases hj1 with rfl | rfl <;> simp
    have hval2 : j.val = ℓ₂.val - 1 ∨ j.val = ℓ₂.val := by
      rcases hj2 with rfl | rfl <;> simp
    have hne_val : ℓ₁.val ≠ ℓ₂.val := fun h => hne (Fin.ext h)
    omega
  let W : ∀ ℓ : Fin d, (∀ j : {j : Fin (d - 1) // j ∈ B ℓ}, Fin 2) → Bool := fun ℓ f =>
    if h : 1 ≤ ℓ.val ∧ ℓ.val + 1 < d then
      let j1 : {j : Fin (d - 1) // j ∈ B ℓ} := ⟨⟨ℓ.val - 1, by omega⟩, by simp [B, h]⟩
      let j2 : {j : Fin (d - 1) // j ∈ B ℓ} := ⟨⟨ℓ.val, by omega⟩, by simp [B, h]⟩
      decide (f j1 = u ℓ ∧ f j2 = w ℓ)
    else false
  have hchern := pi_disjoint_blocks_chernoff_lower
    (P := fun _ : Fin (d - 1) => uniformFin2Prob) L B hdisj W (ε := 1 / 2) (by norm_num)
  have hprob_each : ∀ ℓ : {ℓ : Fin d // ℓ ∈ L},
      (FinProbSpace.pi fun j : {j : Fin (d - 1) // j ∈ B ℓ.1} => uniformFin2Prob).probOfEvent
        (fun ωb => W ℓ.1 ωb = true) = 1 / 4 := by
    intro ℓ
    have h := hL ℓ.1 ℓ.2
    let j1 : {j : Fin (d - 1) // j ∈ B ℓ.1} := ⟨⟨ℓ.1.val - 1, by omega⟩, by simp [B, h.1, h.2.1]⟩
    let j2 : {j : Fin (d - 1) // j ∈ B ℓ.1} := ⟨⟨ℓ.1.val, by omega⟩, by simp [B, h.1, h.2.1]⟩
    have hj12 : j1 ≠ j2 := fun heq => by
      have := congrArg (fun x : {j : Fin (d - 1) // j ∈ B ℓ.1} => x.1.val) heq
      dsimp only [j1, j2] at this; omega
    have hBcard : (B ℓ.1).card = 2 := by
      simp only [B, h.1, h.2.1, and_self, ↓reduceDIte]
      rw [Finset.card_pair]
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    let target : ∀ j : {j : Fin (d - 1) // j ∈ B ℓ.1}, Fin 2 := fun j =>
      if j = j1 then u ℓ.1 else w ℓ.1
    have hfilt : (Finset.univ.filter fun ωb : ∀ j : {j : Fin (d - 1) // j ∈ B ℓ.1}, Fin 2 =>
        W ℓ.1 ωb = true) = {target} := by
      ext ωb; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      simp only [W, h.1, h.2.1, and_self, ↓reduceDIte, decide_eq_true_eq]
      constructor
      · rintro ⟨hu, hw⟩; funext j
        have hjmem := j.2
        simp only [B, h.1, h.2.1, and_self, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hjmem
        rcases hjmem with hEq | hEq
        · have : j = j1 := Subtype.ext hEq; subst this; simpa [target] using hu
        · have : j = j2 := Subtype.ext hEq; subst this; simpa [target, hj12.symm] using hw
      · rintro rfl
        have h1 : (⟨⟨ℓ.1.val - 1, by omega⟩, by simp [B, h.1, h.2.1]⟩ :
            {j : Fin (d - 1) // j ∈ B ℓ.1}) = j1 := rfl
        have h2 : (⟨⟨ℓ.1.val, by omega⟩, by simp [B, h.1, h.2.1]⟩ :
            {j : Fin (d - 1) // j ∈ B ℓ.1}) = j2 := rfl
        exact ⟨by simp [target, h1], by simp [target, h2, hj12.symm]⟩
    unfold FinProbSpace.probOfEvent; rw [hfilt, Finset.sum_singleton]
    simp only [FinProbSpace.pi, uniformFin2Prob, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, hBcard]
    norm_num
  have hμ : (∑ ℓ : {ℓ : Fin d // ℓ ∈ L},
      (FinProbSpace.pi fun j : {j : Fin (d - 1) // j ∈ B ℓ.1} => uniformFin2Prob).probOfEvent
        (fun ωb => W ℓ.1 ωb = true)) = (L.card : ℝ) / 4 := by
    simp only [hprob_each, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  dsimp only at hchern
  rw [hμ] at hchern
  have hsum_eq : ∀ π : Fin (d - 1) → Fin 2,
      (∑ ℓ : {ℓ : Fin d // ℓ ∈ L}, if W ℓ.1 (fun j => π j.1) then (1 : ℝ) else 0) =
        ((L.filter fun ℓ => clsPath π ℓ.castSucc = u ℓ ∧ clsPath π ℓ.succ = w ℓ).card : ℝ) := by
    intro π
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort L]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have h := hL ℓ.1 ℓ.2
    have hLval : clsPath π ℓ.1.castSucc = π ⟨ℓ.1.val - 1, by omega⟩ := by
      unfold clsPath
      have hpos : 0 < ℓ.1.castSucc.val := by simp; omega
      have hlt : ℓ.1.castSucc.val < d := ℓ.1.isLt
      simp only [hpos, hlt, ↓reduceDIte]; rfl
    have hRval : clsPath π ℓ.1.succ = π ⟨ℓ.1.val, by omega⟩ := by
      simp [clsPath, h.2.1]
    simp only [W, h.1, h.2.1, and_self, ↓reduceDIte, hLval, hRval]
    by_cases hp : π ⟨ℓ.1.val - 1, by omega⟩ = u ℓ.1 ∧ π ⟨ℓ.1.val, by omega⟩ = w ℓ.1 <;> simp [hp]
  have hconst1 : (1 - (1 / 2 : ℝ)) * ((L.card : ℝ) / 4) = (L.card : ℝ) / 8 := by ring
  have hconst2 : -((1 / 2 : ℝ) ^ 2 / 2) * ((L.card : ℝ) / 4) = -(L.card : ℝ) / 32 := by ring
  rw [hconst1, hconst2] at hchern
  refine le_trans ?_ hchern
  exact (clsPiProbSpace d).probOfEvent_mono fun π hπ => by rw [hsum_eq π]; exact hπ

/-- Disjoint nonempty subsets of `Fin d` have odd active count with exact probability `1 / 2`
independently under `clsActProbSpace d`. -/
private theorem cls_act_odd_prob {d : Nat} (P : Finset (Fin d)) (hP : P.Nonempty) :
    (FinProbSpace.pi fun _ : {ℓ : Fin d // ℓ ∈ P} => uniformBoolProb).probOfEvent
      (fun a : {ℓ : Fin d // ℓ ∈ P} → Bool =>
        (Finset.univ.filter fun ℓ : {ℓ : Fin d // ℓ ∈ P} => a ℓ = true).card % 2 = 1) = 1 / 2 := by
  classical
  obtain ⟨ℓ₀, hℓ₀⟩ := hP
  let i₀ : {ℓ : Fin d // ℓ ∈ P} := ⟨ℓ₀, hℓ₀⟩
  let flip : ({ℓ : Fin d // ℓ ∈ P} → Bool) → ({ℓ : Fin d // ℓ ∈ P} → Bool) := fun a i =>
    if i = i₀ then !a i else a i
  have hinv : Function.Involutive flip := fun a => by
    funext i; by_cases hi : i = i₀ <;> simp [flip, hi]
  have hparity : ∀ a : {ℓ : Fin d // ℓ ∈ P} → Bool,
      ((Finset.univ.filter fun ℓ => flip a ℓ = true).card % 2 = 1) ↔
        ¬ ((Finset.univ.filter fun ℓ => a ℓ = true).card % 2 = 1) := by
    intro a
    let S := Finset.univ.filter fun ℓ : {ℓ : Fin d // ℓ ∈ P} => a ℓ = true
    let S' := Finset.univ.filter fun ℓ : {ℓ : Fin d // ℓ ∈ P} => flip a ℓ = true
    cases ha0 : a i₀
    · have hS' : S' = insert i₀ S := by
        ext i; simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hi : i = i₀
        · subst hi; simp [flip, ha0]
        · simp [flip, hi]
      have hnot : i₀ ∉ S := by simp [S, ha0]
      rw [show (Finset.univ.filter fun ℓ => flip a ℓ = true) = S' from rfl, hS',
        Finset.card_insert_of_notMem hnot]
      show (S.card + 1) % 2 = 1 ↔ ¬ (S.card % 2 = 1); omega
    · have hS : S = insert i₀ S' := by
        ext i; simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hi : i = i₀
        · subst hi; simp [flip, ha0]
        · simp [flip, hi]
      have hnot : i₀ ∉ S' := by simp [S', flip, ha0]
      have hcard : S.card = S'.card + 1 := by rw [hS, Finset.card_insert_of_notMem hnot]
      show S'.card % 2 = 1 ↔ ¬ (S.card % 2 = 1); omega
  let E : ({ℓ : Fin d // ℓ ∈ P} → Bool) → Prop := fun a =>
    (Finset.univ.filter fun ℓ => a ℓ = true).card % 2 = 1
  have hprob_eq : (FinProbSpace.pi fun _ : {ℓ : Fin d // ℓ ∈ P} => uniformBoolProb).probOfEvent E =
      (FinProbSpace.pi fun _ : {ℓ : Fin d // ℓ ∈ P} => uniformBoolProb).probOfEvent (fun a => ¬ E a) := by
    unfold FinProbSpace.probOfEvent
    refine Finset.sum_bij (fun a _ => flip a) ?_ ?_ ?_ ?_
    · intro a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfa => ?_⟩
      exact ((hparity a).mp hfa) (Finset.mem_filter.mp ha).2
    · intro a₁ _ a₂ _ h; exact hinv.injective h
    · intro b hb
      refine ⟨flip b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hparity b).mpr (Finset.mem_filter.mp hb).2⟩, hinv b⟩
    · intro a _; simp [FinProbSpace.pi, uniformBoolProb]
  have hsum1 : (FinProbSpace.pi fun _ : {ℓ : Fin d // ℓ ∈ P} => uniformBoolProb).probOfEvent E +
      (FinProbSpace.pi fun _ : {ℓ : Fin d // ℓ ∈ P} => uniformBoolProb).probOfEvent (fun a => ¬ E a) = 1 := by
    unfold FinProbSpace.probOfEvent
    rw [Finset.sum_filter_add_sum_filter_not]
    exact (FinProbSpace.pi fun _ : {ℓ : Fin d // ℓ ∈ P} => uniformBoolProb).sum_one
  linarith

/-- **Many Surviving Colors (`CLS '19` Claim 19):**
for any list of `t` pairwise disjoint nonempty sets `X_0, …, X_{t-1} ⊆ Fin (d * 4)`, the number of
sets hit by `clsPath π` exceeds `τ / 8` except with probability `≤ exp(-τ / 32)`, where
`t ≤ 8 + 8 * τ`. -/
theorem cls_claim19 {d : Nat} (Xs : List (Finset (Fin (d * (2 * 2)))))
    (hpw : Xs.Pairwise Disjoint) (hne : ∀ X ∈ Xs, X.Nonempty) :
    ∃ τ : Nat, Xs.length ≤ 8 + 8 * τ ∧
      (clsPiProbSpace d).probOfEvent
        (fun π => ((Finset.univ.filter fun c : Fin Xs.length =>
          ∃ ℓ : Fin d, clsPathVar π ℓ ∈ Xs[c]).card : ℝ) ≤ (τ : ℝ) / 8) ≤
        Real.exp (-(τ : ℝ) / 32) := by
  classical
  have hpick : ∀ c : Fin Xs.length, ∃ v : Fin (d * (2 * 2)), v ∈ Xs[c] := fun c =>
    hne Xs[c] (List.getElem_mem c.isLt)
  choose rep hrep using hpick
  have hrep_inj : Function.Injective rep := by
    intro c₁ c₂ heq
    by_contra hne_c
    have hdisj : Disjoint Xs[c₁] Xs[c₂] := by
      have hpw' := List.pairwise_iff_getElem.mp hpw
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_c) with hlt | hgt
      · exact hpw' c₁.val c₂.val c₁.isLt c₂.isLt hlt
      · exact (hpw' c₂.val c₁.val c₂.isLt c₁.isLt hgt).symm
    exact Finset.disjoint_left.mp hdisj (hrep c₁) (heq ▸ hrep c₂)
  let S : Finset (Fin (d * (2 * 2))) := Finset.univ.image rep
  have hScard : S.card = Xs.length := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨par, L, hL, hSle⟩ := cls_interior_same_parity_layers S
  rw [hScard] at hSle
  have hchoose : ∀ ℓ : Fin d, ∃ p : Fin 2 × Fin 2, ℓ ∈ L → immVar ℓ p.1 p.2 ∈ S := fun ℓ => by
    by_cases hℓ : ℓ ∈ L
    · obtain ⟨_, _, _, u, w, hv⟩ := hL ℓ hℓ; exact ⟨(u, w), fun _ => hv⟩
    · exact ⟨(0, 0), fun h => absurd h hℓ⟩
  choose uw huw using hchoose
  refine ⟨L.card, hSle, le_trans ?_ (cls_pi_hit_chernoff par L
    (fun ℓ hℓ => ⟨(hL ℓ hℓ).1, (hL ℓ hℓ).2.1, (hL ℓ hℓ).2.2.1⟩) (fun ℓ => (uw ℓ).1) (fun ℓ => (uw ℓ).2))⟩
  refine (clsPiProbSpace d).probOfEvent_mono fun π hπ => le_trans ?_ hπ
  refine Nat.cast_le.mpr ?_
  -- Map each hit layer `ℓ ∈ L` to the unique color `c` with `rep c = immVar ℓ (uw ℓ).1 (uw ℓ).2`
  have hhit_col : ∀ ℓ : Fin d,
      ℓ ∈ L.filter (fun ℓ => clsPath π ℓ.castSucc = (uw ℓ).1 ∧ clsPath π ℓ.succ = (uw ℓ).2) →
      ∃ c : Fin Xs.length, rep c = immVar ℓ (uw ℓ).1 (uw ℓ).2 := fun ℓ hℓ => by
    have hmemS : immVar ℓ (uw ℓ).1 (uw ℓ).2 ∈ S := huw ℓ (Finset.mem_filter.mp hℓ).1
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmemS
    exact ⟨c, hc⟩
  by_cases hlen0 : Xs.length = 0
  · have hL0 : L = ∅ := by
      ext ℓ; simp only [Finset.notMem_empty, iff_false]; intro hℓ
      obtain ⟨_, _, _, u, w, hvS⟩ := hL ℓ hℓ
      obtain ⟨c, _, _⟩ := Finset.mem_image.mp hvS
      exact absurd c.isLt (by omega)
    simp [hL0]
  · let f' : Fin d → Fin Xs.length := fun ℓ =>
      if h : ∃ c : Fin Xs.length, rep c = immVar ℓ (uw ℓ).1 (uw ℓ).2 then Classical.choose h
      else ⟨0, Nat.pos_of_ne_zero hlen0⟩
    refine Finset.card_le_card_of_injOn f' ?_ ?_
    · intro ℓ hℓ
      have hspec := hhit_col ℓ hℓ
      have hchoose_eq : rep (f' ℓ) = immVar ℓ (uw ℓ).1 (uw ℓ).2 := by
        simp only [f', hspec, ↓reduceDIte]; exact Classical.choose_spec hspec
      have hhit := (Finset.mem_filter.mp hℓ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ, ?_⟩
      have hvar : clsPathVar π ℓ = immVar ℓ (uw ℓ).1 (uw ℓ).2 := by
        simp [clsPathVar, hhit.1, hhit.2]
      rw [hvar, ← hchoose_eq]; exact hrep (f' ℓ)
    · intro ℓ₁ h₁ ℓ₂ h₂ heq
      have hs1 := hhit_col ℓ₁ h₁; have hs2 := hhit_col ℓ₂ h₂
      have he1 : rep (f' ℓ₁) = immVar ℓ₁ (uw ℓ₁).1 (uw ℓ₁).2 := by
        simp only [f', hs1, ↓reduceDIte]; exact Classical.choose_spec hs1
      have he2 : rep (f' ℓ₂) = immVar ℓ₂ (uw ℓ₂).1 (uw ℓ₂).2 := by
        simp only [f', hs2, ↓reduceDIte]; exact Classical.choose_spec hs2
      rw [heq] at he1
      exact (immVar_inj.mp (he1.symm.trans he2)).1

-- Any partition `(Y, Z)` with odd total size `|Y| + |Z|` has `relrk Y Z P ≤ 1 / √2`.
private theorem relrk_le_inv_sqrt2_of_odd {F : Type} [Field F] {n : Nat}
    (Y Z : Finset (Fin n)) (P : MvPolynomial (Fin n) F) (hodd : (Y.card + Z.card) % 2 = 1) :
    relrk Y Z P ≤ 1 / Real.sqrt 2 := by
  have h2min : 2 * min Y.card Z.card + 1 ≤ Y.card + Z.card := by omega
  unfold relrk
  have hrk_le := partMatrix_rank_le_two_pow_min Y Z P
  have hden_ge : ((2 ^ min Y.card Z.card : Nat) : ℝ) * Real.sqrt 2 ≤
      Real.sqrt ((2 : ℝ) ^ (Y.card + Z.card)) := by
    have hsq : ((2 ^ min Y.card Z.card : Nat) : ℝ) * Real.sqrt 2 =
        Real.sqrt ((2 : ℝ) ^ (2 * min Y.card Z.card + 1)) := by
      rw [pow_succ, mul_comm 2 (min Y.card Z.card), pow_mul, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
      push_cast; rfl
    rw [hsq]
    exact Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) h2min)
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by norm_num)), one_mul]
  calc ((partMatrix Y Z P).rank : ℝ) * Real.sqrt 2
      ≤ ((2 ^ min Y.card Z.card : Nat) : ℝ) * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hrk_le) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((2 : ℝ) ^ (Y.card + Z.card)) := hden_ge

/-- **Relative-Rank Tail for `t`-Product Polynomials (`CLS '19` Lemma 18 Part 2):**
over every field `F`, for every `t ≥ 16` and every `P` satisfying `IsTProd t P`,
`Pr_ω[relrk Y Z (ρ.apply P) > 1 / Real.sqrt (2 ^ (t / 512))] ≤ 2 * Real.exp (-(t : ℝ) / 2048)`. -/
theorem cls_lemma18_part2 {F : Type} [Field F] {d t : Nat} (ht : 16 ≤ t)
    {P : MvPolynomial (Fin (d * (2 * 2))) F} (hP : IsTProd t P) :
    (clsProbSpace d).probOfEvent
      (fun ω => 1 / Real.sqrt ((2 : ℝ) ^ (t / 512)) <
        relrk (clsVarRestr d ω).ySet (clsVarRestr d ω).zSet ((clsVarRestr d ω).apply P)) ≤
      2 * Real.exp (-(t : ℝ) / 2048) := by
  classical
  obtain ⟨c, ps, hlen, hpw, hmem, rfl⟩ := hP
  let Xs := ps.map Prod.fst
  obtain ⟨τ, hτ_ge, hclaim19⟩ := cls_claim19 Xs hpw fun X hX => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hX; exact (hmem q hq).2.1
  have hXs_len : Xs.length = ps.length := List.length_map _
  rw [hXs_len] at hτ_ge
  have hτ_pos : t ≤ 16 * τ := by omega
  let Good : (Fin (d - 1) → Fin 2) → Prop := fun π =>
    (τ : ℝ) / 8 < ((Finset.univ.filter fun idx : Fin Xs.length =>
      ∃ ℓ : Fin d, clsPathVar π ℓ ∈ Xs[idx]).card : ℝ)
  have hbad1 : (clsPiProbSpace d).probOfEvent (fun π => ¬ Good π) ≤ Real.exp (-(t : ℝ) / 2048) := by
    have hnot : (clsPiProbSpace d).probOfEvent (fun π => ¬ Good π) ≤ Real.exp (-(τ : ℝ) / 32) := by
      refine le_trans ?_ hclaim19
      exact (clsPiProbSpace d).probOfEvent_mono fun π hπ => by
        dsimp only [Good] at hπ; linarith
    refine le_trans hnot (Real.exp_le_exp.mpr ?_)
    have hτ_r : (t : ℝ) ≤ 16 * (τ : ℝ) := by exact_mod_cast hτ_pos
    linarith
  have hbad2 : ∀ π, Good π →
      (clsActProbSpace d).probOfEvent
        (fun a => 1 / Real.sqrt ((2 : ℝ) ^ (t / 512)) <
          relrk (clsVarRestr d (π, a)).ySet (clsVarRestr d (π, a)).zSet
            ((clsVarRestr d (π, a)).apply (MvPolynomial.C c * (ps.map Prod.snd).prod))) ≤
        Real.exp (-(t : ℝ) / 2048) := by
    intro π hgood
    let Cπ : Finset (Fin ps.length) :=
      Finset.univ.filter fun idx : Fin ps.length => ∃ ℓ : Fin d, clsPathVar π ℓ ∈ ps[idx].1
    have hCπ_card : (τ : ℝ) / 8 < (Cπ.card : ℝ) := by
      have heq_card : Cπ.card = (Finset.univ.filter fun idx : Fin Xs.length =>
          ∃ ℓ : Fin d, clsPathVar π ℓ ∈ Xs[idx]).card := by
        refine Finset.card_bij (fun idx _ => ⟨idx.val, by rw [hXs_len]; exact idx.isLt⟩) ?_ ?_ ?_
        · intro idx hidx; simp only [Cπ, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
          simpa [Xs] using hidx
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj; refine ⟨⟨j.val, by rw [← hXs_len]; exact j.isLt⟩, ?_, Fin.ext rfl⟩
          simp only [Cπ, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa [Xs] using hj
      rw [heq_card]; exact hgood
    let Pblk : Fin ps.length → Finset (Fin d) := fun idx =>
      Finset.univ.filter fun ℓ : Fin d => clsPathVar π ℓ ∈ ps[idx].1
    have hdisj_P : ∀ i₁ ∈ Cπ, ∀ i₂ ∈ Cπ, i₁ ≠ i₂ → Disjoint (Pblk i₁) (Pblk i₂) := by
      intro i₁ _ i₂ _ hne
      rw [Finset.disjoint_left]; intro ℓ h1 h2
      have hpw' := List.pairwise_iff_getElem.mp hpw
      simp only [List.length_map, List.getElem_map] at hpw'
      have hdisj_ps : Disjoint ps[i₁].1 ps[i₂].1 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hpw' i₁.val i₂.val i₁.isLt i₂.isLt hlt
        · exact (hpw' i₂.val i₁.val i₂.isLt i₁.isLt hgt).symm
      exact Finset.disjoint_left.mp hdisj_ps (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    let W : ∀ idx : Fin ps.length, (∀ ℓ : {ℓ : Fin d // ℓ ∈ Pblk idx}, Bool) → Bool := fun idx f =>
      decide ((Finset.univ.filter fun ℓ : {ℓ : Fin d // ℓ ∈ Pblk idx} => f ℓ = true).card % 2 = 1)
    have hchern := pi_disjoint_blocks_chernoff_lower
      (P := fun _ : Fin d => uniformBoolProb) Cπ Pblk hdisj_P W (ε := 1 / 2) (by norm_num)
    have hprob_half : ∀ idx : {idx : Fin ps.length // idx ∈ Cπ},
        (FinProbSpace.pi fun _ : {ℓ : Fin d // ℓ ∈ Pblk idx.1} => uniformBoolProb).probOfEvent
          (fun ωb => W idx.1 ωb = true) = 1 / 2 := by
      intro idx
      have hne_P : (Pblk idx.1).Nonempty := by
        obtain ⟨ℓ, hℓ⟩ := (Finset.mem_filter.mp idx.2).2
        exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩⟩
      rw [← cls_act_odd_prob (Pblk idx.1) hne_P]
      unfold FinProbSpace.probOfEvent
      congr 1; ext ωb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, decide_eq_true_eq]
    have hμ : (∑ idx : {idx : Fin ps.length // idx ∈ Cπ},
        (FinProbSpace.pi fun _ : {ℓ : Fin d // ℓ ∈ Pblk idx.1} => uniformBoolProb).probOfEvent
          (fun ωb => W idx.1 ωb = true)) = (Cπ.card : ℝ) / 2 := by
      simp only [hprob_half, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
    dsimp only at hchern
    rw [hμ] at hchern
    have htail_le : Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) * ((Cπ.card : ℝ) / 2)) ≤ Real.exp (-(t : ℝ) / 2048) := by
      refine Real.exp_le_exp.mpr ?_
      have hτ_r : (t : ℝ) ≤ 16 * (τ : ℝ) := by exact_mod_cast hτ_pos
      linarith
    refine le_trans ?_ (le_trans hchern htail_le)
    refine (clsActProbSpace d).probOfEvent_mono fun a ha => ?_
    by_contra hgt; simp only [not_le] at hgt
    -- When `> Cπ.card / 4` blocks have odd live-variable count, `relrk ≤ (1 / √2) ^ (t / 512)`!
    let ρ := clsVarRestr d (π, a)
    let oddSet := Cπ.filter fun idx => W idx (fun ℓ => a ℓ.1) = true
    have hodd_card : (t / 512 : Nat) ≤ oddSet.card := by
      have hsum_eq : (∑ idx : {idx : Fin ps.length // idx ∈ Cπ},
          if W idx.1 (fun ℓ => a ℓ.1) then (1 : ℝ) else 0) = (oddSet.card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort Cπ]
        refine Finset.sum_congr rfl fun idx _ => by cases W idx.1 (fun ℓ => a ℓ.1) <;> simp
      rw [hsum_eq] at hgt
      have hτ_r : (t : ℝ) ≤ 16 * (τ : ℝ) := by exact_mod_cast hτ_pos
      have hreal : ((t / 512 : Nat) : ℝ) < (oddSet.card : ℝ) := by
        have hdiv : ((t / 512 : Nat) : ℝ) ≤ (t : ℝ) / 512 := Nat.cast_div_le
        linarith
      exact_mod_cast le_of_lt hreal
    -- Each `idx ∈ oddSet` has `(|ρ.ySet ∩ ps[idx].1| + |ρ.zSet ∩ ps[idx].1|) % 2 = 1`, hence `relrk ≤ 1 / √2`!
    have hodd_relrk : ∀ idx ∈ oddSet,
        relrk (ρ.ySet ∩ ps[idx].1) (ρ.zSet ∩ ps[idx].1) (ρ.apply ps[idx].2) ≤ 1 / Real.sqrt 2 := by
      intro idx hidx
      have hw : (Finset.univ.filter fun ℓ : {ℓ : Fin d // ℓ ∈ Pblk idx} => a ℓ.1 = true).card % 2 = 1 :=
        of_decide_eq_true (Finset.mem_filter.mp hidx).2
      have hlive_eq : (ρ.ySet ∩ ps[idx].1).card + (ρ.zSet ∩ ps[idx].1).card =
          (Finset.univ.filter fun ℓ : {ℓ : Fin d // ℓ ∈ Pblk idx} => a ℓ.1 = true).card := by
        have hdisj_yz : Disjoint (ρ.ySet ∩ ps[idx].1) (ρ.zSet ∩ ps[idx].1) :=
          ρ.disjoint_yz.mono Finset.inter_subset_left Finset.inter_subset_left
        rw [← Finset.card_union_of_disjoint hdisj_yz]
        refine Finset.card_bij (fun v _ => ⟨(finProdFinEquiv.symm v).1, ?_⟩) ?_ ?_ ?_
        · -- Wait: every `v ∈ (ρ.ySet ∪ ρ.zSet)` is `clsPathVar π ℓ` with `a ℓ = true`!
          have hyz := clsVarRestr_yz_eq (π, a)
          have hmem : v ∈ (ρ.ySet ∩ ps[idx].1) ∪ (ρ.zSet ∩ ps[idx].1) := by assumption
          have hv_ps : v ∈ ps[idx].1 := by
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact (Finset.mem_inter.mp h1).2
            · exact (Finset.mem_inter.mp h2).2
          have hv_yz : v ∈ clsPairedY π (clsActiveList a) ∨ v ∈ clsPairedZ π (clsActiveList a) := by
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact Or.inl (hyz.1 ▸ (Finset.mem_inter.mp h1).1)
            · exact Or.inr (hyz.2 ▸ (Finset.mem_inter.mp h2).1)
          have hex : ∃ ℓ ∈ clsActiveList a, v = clsPathVar π ℓ := by
            rcases hv_yz with hy | hz
            · exact clsPairedY_sub π _ hy
            · exact clsPairedZ_sub π _ hz
          obtain ⟨ℓ, _, rfl⟩ := hex
          have hℓeq : (finProdFinEquiv.symm (clsPathVar π ℓ)).1 = ℓ := by
            simp [clsPathVar, immVar, Equiv.symm_apply_apply]
          rw [hℓeq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ps⟩
        · intro v hv
          have hyz := clsVarRestr_yz_eq (π, a)
          have hv_yz : v ∈ clsPairedY π (clsActiveList a) ∨ v ∈ clsPairedZ π (clsActiveList a) := by
            rcases Finset.mem_union.mp hv with h1 | h2
            · exact Or.inl (hyz.1 ▸ (Finset.mem_inter.mp h1).1)
            · exact Or.inr (hyz.2 ▸ (Finset.mem_inter.mp h2).1)
          have hex : ∃ ℓ ∈ clsActiveList a, v = clsPathVar π ℓ := by
            rcases hv_yz with hy | hz
            · exact clsPairedY_sub π _ hy
            · exact clsPairedZ_sub π _ hz
          obtain ⟨ℓ, hℓ, rfl⟩ := hex
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, clsPathVar, immVar,
            Equiv.symm_apply_apply]
          exact (List.mem_filter.mp hℓ).2
        · intro v₁ hv₁ v₂ hv₂ heq
          have hyz := clsVarRestr_yz_eq (π, a)
          have h1 : ∃ ℓ ∈ clsActiveList a, v₁ = clsPathVar π ℓ := by
            rcases Finset.mem_union.mp hv₁ with h | h
            · exact clsPairedY_sub π _ (hyz.1 ▸ (Finset.mem_inter.mp h).1)
            · exact clsPairedZ_sub π _ (hyz.2 ▸ (Finset.mem_inter.mp h).1)
          have h2 : ∃ ℓ ∈ clsActiveList a, v₂ = clsPathVar π ℓ := by
            rcases Finset.mem_union.mp hv₂ with h | h
            · exact clsPairedY_sub π _ (hyz.1 ▸ (Finset.mem_inter.mp h).1)
            · exact clsPairedZ_sub π _ (hyz.2 ▸ (Finset.mem_inter.mp h).1)
          obtain ⟨ℓ₁, _, rfl⟩ := h1; obtain ⟨ℓ₂, _, rfl⟩ := h2
          have hℓeq : ℓ₁ = ℓ₂ := by
            have := congrArg Subtype.val heq
            simpa [clsPathVar, immVar] using this
          rw [hℓeq]
        · intro ℓ hℓ
          have hat : a ℓ.1 = true := (Finset.mem_filter.mp hℓ).2
          have hv_ps : clsPathVar π ℓ.1 ∈ ps[idx].1 := (Finset.mem_filter.mp ℓ.2).2
          refine ⟨clsPathVar π ℓ.1, ?_, Subtype.ext (by simp [clsPathVar, immVar])⟩
          have hspec := clsActiveList_getElem_rank a
          have hℓ_mem : ℓ.1 ∈ clsActiveList a := by simp [clsActiveList, hat]
          obtain ⟨i, hi, hli⟩ := List.getElem_of_mem hℓ_mem
          have hrk : clsActiveRank a ℓ.1 = i := by rw [← hli]; exact hspec.2.2 i hi
          rcases Nat.mod_two_eq_zero_or_one i with hpar | hpar
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨by
              simp [ρ, VarRestr.ySet, clsPathVar, clsVarRestr_immVar, hat, hrk, hpar, fin2_add_self], hv_ps⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨by
              simp [ρ, VarRestr.zSet, clsPathVar, clsVarRestr_immVar, hat, hrk,
                show i % 2 ≠ 0 by omega, fin2_add_self], hv_ps⟩)
      -- Odd sum implies `|Y_b| ≠ |Z_b|`, so `relrk ≤ 1 / √2`!
      exact relrk_le_inv_sqrt2_of_odd _ _ _ (by rw [hlive_eq]; exact hw)
    -- Combine via `relrk_blockProd_apply_le`!
    have hsmul : relrk ρ.ySet ρ.zSet (ρ.apply (MvPolynomial.C c * (ps.map Prod.snd).prod)) ≤
        relrk ρ.ySet ρ.zSet (ρ.apply (ps.map Prod.snd).prod) := by
      have hC : ρ.apply (MvPolynomial.C c) = MvPolynomial.C c := by
        unfold VarRestr.apply; exact MvPolynomial.aeval_C _ c
      rw [map_mul, hC]
      exact relrk_C_mul_le ρ.ySet ρ.zSet c _
    have hbp := relrk_blockProd_apply_le ρ.ySet ρ.zSet ρ ps hpw fun q hq => (hmem q hq).2.2
    have hden1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ ((ρ.ySet \ (ps.map Prod.fst).foldr (· ∪ ·) ∅).card +
        (ρ.zSet \ (ps.map Prod.fst).foldr (· ∪ ·) ∅).card)) := by
      rw [Real.one_le_sqrt]; exact one_le_pow₀ (by norm_num)
    have hprod_le : (ps.map fun p => relrk (ρ.ySet ∩ p.1) (ρ.zSet ∩ p.1) (ρ.apply p.2)).prod ≤
        1 / Real.sqrt ((2 : ℝ) ^ (t / 512)) := by
      have hlist_prod : ∀ {α : Type} (f : α → ℝ) (ls : List α),
          (ls.map f).prod = ∏ idx : Fin ls.length, f ls[idx] := by
        intro α f ls; induction ls with
        | nil => simp
        | cons q r ihr =>
            rw [List.map_cons, List.prod_cons, ihr]
            change f q * ∏ idx : Fin r.length, f r[idx] =
              ∏ idx : Fin (r.length + 1), f ((q :: r).get ⟨idx.val, idx.isLt⟩)
            rw [Fin.prod_univ_succ]; rfl
      have hfin_prod_le : ∀ (s : Finset (Fin ps.length)) (f g : Fin ps.length → ℝ),
          (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
        intro s f g h0 h1
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            refine mul_le_mul (h1 a (Finset.mem_insert_self a s))
              (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
                  (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
              (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
              (le_trans (h0 a (Finset.mem_insert_self a s)) (h1 a (Finset.mem_insert_self a s)))
      have hsqrt_pow : ∀ k : Nat, (Real.sqrt 2) ^ k = Real.sqrt ((2 : ℝ) ^ k) := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (by positivity)]
      rw [hlist_prod (fun p => relrk (ρ.ySet ∩ p.1) (ρ.zSet ∩ p.1) (ρ.apply p.2)) ps]
      calc ∏ idx : Fin ps.length, relrk (ρ.ySet ∩ ps[idx].1) (ρ.zSet ∩ ps[idx].1) (ρ.apply ps[idx].2)
          ≤ ∏ idx : Fin ps.length, (if idx ∈ oddSet then 1 / Real.sqrt 2 else 1) := by
            refine hfin_prod_le Finset.univ _ _ (fun idx _ => relrk_nonneg _ _ _) fun idx _ => ?_
            split_ifs with hidx
            · exact hodd_relrk idx hidx
            · exact relrk_le_one _ _ _
        _ = (1 / Real.sqrt 2) ^ oddSet.card := by
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
            congr 1; simp
        _ ≤ (1 / Real.sqrt 2) ^ (t / 512) := by
            refine pow_le_pow_of_le_one (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) ?_ hodd_card
            rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
            exact Real.one_le_sqrt.mpr (by norm_num)
        _ = 1 / Real.sqrt ((2 : ℝ) ^ (t / 512)) := by
            rw [div_pow, one_pow, hsqrt_pow]
    have htot : relrk ρ.ySet ρ.zSet (ρ.apply (MvPolynomial.C c * (ps.map Prod.snd).prod)) ≤
        1 / Real.sqrt ((2 : ℝ) ^ (t / 512)) := by
      have hbp' : relrk ρ.ySet ρ.zSet (ρ.apply (ps.map Prod.snd).prod) ≤
          (ps.map fun p => relrk (ρ.ySet ∩ p.1) (ρ.zSet ∩ p.1) (ρ.apply p.2)).prod :=
        le_trans hbp (div_le_self (List.prod_nonneg fun x hx => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; exact relrk_nonneg _ _ _) hden1)
      exact le_trans hsmul (le_trans hbp' hprod_le)
    linarith [ha]
  have htwo := cls_prod_two_stage
    (fun ω => 1 / Real.sqrt ((2 : ℝ) ^ (t / 512)) <
      relrk (clsVarRestr d ω).ySet (clsVarRestr d ω).zSet
        ((clsVarRestr d ω).apply (MvPolynomial.C c * (ps.map Prod.snd).prod)))
    Good (Real.exp_nonneg _) hbad1 hbad2
  linarith

/-- **Many Surviving Variables in `U` (`CLS '19` Claim 21):**
for any `r ≥ 1` and any variable set `U ⊆ Fin (d * 4)` of cardinality `|U| ≥ 800 * r`,
at least `3 * r` variables of `U` survive live (in `ρ.ySet ∪ ρ.zSet`) except with probability
`≤ 2 * Real.exp (-(r : ℝ) / 2)`. -/
theorem cls_claim21 {d r : Nat} (hr : 1 ≤ r) (U : Finset (Fin (d * (2 * 2))))
    (hU : 800 * r ≤ U.card) :
    (clsProbSpace d).probOfEvent
      (fun ω => (((clsVarRestr d ω).ySet ∩ U).card + ((clsVarRestr d ω).zSet ∩ U).card) < 3 * r) ≤
      2 * Real.exp (-(r : ℝ) / 2) := by
  classical
  obtain ⟨par, L, hL, hUle⟩ := cls_interior_same_parity_layers U
  have hLcard : 99 * r ≤ L.card := by have := hr; omega
  have hchoose : ∀ ℓ : Fin d, ∃ p : Fin 2 × Fin 2, ℓ ∈ L → immVar ℓ p.1 p.2 ∈ U := fun ℓ => by
    by_cases hℓ : ℓ ∈ L
    · obtain ⟨_, _, _, u, w, hv⟩ := hL ℓ hℓ; exact ⟨(u, w), fun _ => hv⟩
    · exact ⟨(0, 0), fun h => absurd h hℓ⟩
  choose uw huw using hchoose
  let Sπ : (Fin (d - 1) → Fin 2) → Finset (Fin d) := fun π =>
    L.filter fun ℓ => clsPath π ℓ.castSucc = (uw ℓ).1 ∧ clsPath π ℓ.succ = (uw ℓ).2
  let Good : (Fin (d - 1) → Fin 2) → Prop := fun π => (L.card : ℝ) / 8 < ((Sπ π).card : ℝ)
  have hbad1 : (clsPiProbSpace d).probOfEvent (fun π => ¬ Good π) ≤ Real.exp (-(r : ℝ) / 2) := by
    have hch := cls_pi_hit_chernoff par L
      (fun ℓ hℓ => ⟨(hL ℓ hℓ).1, (hL ℓ hℓ).2.1, (hL ℓ hℓ).2.2.1⟩) (fun ℓ => (uw ℓ).1) (fun ℓ => (uw ℓ).2)
    have h1 : (clsPiProbSpace d).probOfEvent (fun π => ¬ Good π) ≤ Real.exp (-(L.card : ℝ) / 32) :=
      le_trans ((clsPiProbSpace d).probOfEvent_mono fun π hπ => by dsimp only [Good] at hπ; linarith) hch
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have hLr : (99 * r : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hLcard
    linarith
  have hbad2 : ∀ π, Good π →
      (clsActProbSpace d).probOfEvent
        (fun a => (((clsVarRestr d (π, a)).ySet ∩ U).card +
          ((clsVarRestr d (π, a)).zSet ∩ U).card) < 3 * r) ≤ Real.exp (-(r : ℝ) / 2) := by
    intro π hgood
    let B : Fin d → Finset (Fin d) := fun ℓ => {ℓ}
    have hdisj : ∀ ℓ₁ ∈ Sπ π, ∀ ℓ₂ ∈ Sπ π, ℓ₁ ≠ ℓ₂ → Disjoint (B ℓ₁) (B ℓ₂) :=
      fun _ _ _ _ hne => Finset.disjoint_singleton.mpr hne
    let W : ∀ ℓ : Fin d, (∀ j : {j : Fin d // j ∈ B ℓ}, Bool) → Bool := fun ℓ f =>
      f ⟨ℓ, Finset.mem_singleton_self ℓ⟩
    have hchern := pi_disjoint_blocks_chernoff_lower
      (P := fun _ : Fin d => uniformBoolProb) (Sπ π) B hdisj W (ε := 1 / 2) (by norm_num)
    have hprob_half : ∀ ℓ : {ℓ : Fin d // ℓ ∈ Sπ π},
        (FinProbSpace.pi fun _ : {j : Fin d // j ∈ B ℓ.1} => uniformBoolProb).probOfEvent
          (fun ωb => W ℓ.1 ωb = true) = 1 / 2 := by
      intro ℓ
      let target : {j : Fin d // j ∈ B ℓ.1} → Bool := fun _ => true
      have hfilt : (Finset.univ.filter fun ωb : {j : Fin d // j ∈ B ℓ.1} → Bool =>
          W ℓ.1 ωb = true) = {target} := by
        ext ωb; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, W]
        constructor
        · intro h; funext j; have hj : j = ⟨ℓ.1, Finset.mem_singleton_self ℓ.1⟩ :=
            Subtype.ext (Finset.mem_singleton.mp j.2)
          rw [hj]; exact h
        · rintro rfl; rfl
      unfold FinProbSpace.probOfEvent; rw [hfilt, Finset.sum_singleton]
      simp [FinProbSpace.pi, uniformBoolProb, B]
    have hμ : (∑ ℓ : {ℓ : Fin d // ℓ ∈ Sπ π},
        (FinProbSpace.pi fun _ : {j : Fin d // j ∈ B ℓ.1} => uniformBoolProb).probOfEvent
          (fun ωb => W ℓ.1 ωb = true)) = ((Sπ π).card : ℝ) / 2 := by
      simp only [hprob_half, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
    dsimp only at hchern
    rw [hμ] at hchern
    have htail_le : Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) * (((Sπ π).card : ℝ) / 2)) ≤
        Real.exp (-(r : ℝ) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hLr : (99 * r : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hLcard
      dsimp only [Good] at hgood; linarith
    refine le_trans ?_ (le_trans hchern htail_le)
    refine (clsActProbSpace d).probOfEvent_mono fun a ha => ?_
    by_contra hgt; simp only [not_le] at hgt
    let actHit := (Sπ π).filter fun ℓ => a ℓ = true
    have hact_card : 3 * r ≤ actHit.card := by
      have hsum_eq : (∑ ℓ : {ℓ : Fin d // ℓ ∈ Sπ π},
          if W ℓ.1 (fun j => a j.1) then (1 : ℝ) else 0) = (actHit.card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort (Sπ π)]
        refine Finset.sum_congr rfl fun ℓ _ => by cases h : a ℓ.1 <;> simp [W, h]
      rw [hsum_eq] at hgt
      have hLr : (99 * r : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hLcard
      dsimp only [Good] at hgood
      have hreal : ((3 * r : Nat) : ℝ) < (actHit.card : ℝ) := by push_cast; linarith
      exact_mod_cast le_of_lt hreal
    -- Each `ℓ ∈ actHit` yields a distinct live variable `clsPathVar π ℓ ∈ (ρ.ySet ∪ ρ.zSet) ∩ U`!
    let ρ := clsVarRestr d (π, a)
    have hdisj_yz : Disjoint (ρ.ySet ∩ U) (ρ.zSet ∩ U) :=
      ρ.disjoint_yz.mono Finset.inter_subset_left Finset.inter_subset_left
    have hle_live : actHit.card ≤ (ρ.ySet ∩ U).card + (ρ.zSet ∩ U).card := by
      rw [← Finset.card_union_of_disjoint hdisj_yz]
      refine Finset.card_le_card_of_injOn (clsPathVar π) ?_ (fun _ _ _ _ h => clsPathVar_inj π h)
      intro ℓ hℓ
      obtain ⟨hℓS, hat⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨hℓL, hhit⟩ := Finset.mem_filter.mp hℓS
      have hvU : clsPathVar π ℓ ∈ U := by
        have hvar : clsPathVar π ℓ = immVar ℓ (uw ℓ).1 (uw ℓ).2 := by
          simp [clsPathVar, hhit.1, hhit.2]
        rw [hvar]; exact huw ℓ hℓL
      rcases Nat.mod_two_eq_zero_or_one (clsActiveRank a ℓ) with hpar | hpar
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨by
          simp [ρ, VarRestr.ySet, clsPathVar, clsVarRestr_immVar, hat, hpar, fin2_add_self], hvU⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨by
          simp [ρ, VarRestr.zSet, clsPathVar, clsVarRestr_immVar, hat,
            show clsActiveRank a ℓ % 2 ≠ 0 by omega, fin2_add_self], hvU⟩)
    change (ρ.ySet ∩ U).card + (ρ.zSet ∩ U).card < 3 * r at ha
    omega
  have htwo := cls_prod_two_stage
    (fun ω => (((clsVarRestr d ω).ySet ∩ U).card + ((clsVarRestr d ω).zSet ∩ U).card) < 3 * r)
    Good (Real.exp_nonneg _) hbad1 hbad2
  linarith

/-- **Relative-Rank Tail for `r`-Simple Polynomials (`CLS '19` Lemma 18 Part 3):**
over every field `F`, for every `r ≥ 1` and every `P` satisfying `IsRSimple r P`,
`Pr_ω[relrk Y Z (ρ.apply P) > 1 / Real.sqrt (2 ^ r)] ≤ 2 * Real.exp (-(r : ℝ) / 2)`. -/
theorem cls_lemma18_part3 {F : Type} [Field F] {d r : Nat} (hr : 1 ≤ r)
    {P : MvPolynomial (Fin (d * (2 * 2))) F} (hP : IsRSimple r P) :
    (clsProbSpace d).probOfEvent
      (fun ω => 1 / Real.sqrt ((2 : ℝ) ^ r) <
        relrk (clsVarRestr d ω).ySet (clsVarRestr d ω).zSet ((clsVarRestr d ω).apply P)) ≤
      2 * Real.exp (-(r : ℝ) / 2) := by
  classical
  obtain ⟨c, ls, V_G, G, hlen, hpw, hls_val, hUcard, hdepG, rfl⟩ := hP
  let U : Finset (Fin (d * (2 * 2))) := ls.foldr (fun q acc => q.1 ∪ acc) ∅
  refine le_trans ?_ (cls_claim21 hr U hUcard)
  refine (clsProbSpace d).probOfEvent_mono fun ω hω => ?_
  by_contra hge; simp only [not_lt] at hge
  let ρ := clsVarRestr d ω
  -- Build the disjoint block list `(V_G, G) :: ls.map (q.1, q.2.eval)`
  let blocks : List (Finset (Fin (d * (2 * 2))) × MvPolynomial (Fin (d * (2 * 2))) F) :=
    (V_G, G) :: ls.map fun q => (q.1, q.2.eval)
  have hbpw : (blocks.map Prod.fst).Pairwise Disjoint := by
    have : blocks.map Prod.fst = V_G :: ls.map Prod.fst := by
      dsimp only [blocks]; rw [List.map_cons, List.map_map]; rfl
    rw [this]; exact hpw
  have hbdep : ∀ b ∈ blocks, DependsOnlyOn b.2 b.1 := by
    intro b hb; rcases List.mem_cons.mp hb with rfl | hm
    · exact hdepG
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      exact dependsOnlyOn_mono (hls_val q hq).2 (RawLinForm.eval_dependsOnlyOn (hls_val q hq).1)
  have hprod_eq : MvPolynomial.C c * (ls.map fun q => q.2.eval).prod * G =
      MvPolynomial.C c * (blocks.map Prod.snd).prod := by
    simp only [blocks, List.map_cons, List.prod_cons, List.map_map]; simp only [Function.comp_def]; ring
  rw [hprod_eq] at hω
  have hsmul : relrk ρ.ySet ρ.zSet (ρ.apply (MvPolynomial.C c * (blocks.map Prod.snd).prod)) ≤
      relrk ρ.ySet ρ.zSet (ρ.apply (blocks.map Prod.snd).prod) := by
    have hC : ρ.apply (MvPolynomial.C c) = MvPolynomial.C c := by
      unfold VarRestr.apply; exact MvPolynomial.aeval_C _ c
    rw [map_mul, hC]
    exact relrk_C_mul_le ρ.ySet ρ.zSet c _
  have hbp := relrk_blockProd_apply_le ρ.ySet ρ.zSet ρ blocks hbpw hbdep
  have hden1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ ((ρ.ySet \ (blocks.map Prod.fst).foldr (· ∪ ·) ∅).card +
      (ρ.zSet \ (blocks.map Prod.fst).foldr (· ∪ ·) ∅).card)) := by
    rw [Real.one_le_sqrt]; exact one_le_pow₀ (by norm_num)
  have hbp' : relrk ρ.ySet ρ.zSet (ρ.apply (blocks.map Prod.snd).prod) ≤
      (blocks.map fun b => relrk (ρ.ySet ∩ b.1) (ρ.zSet ∩ b.1) (ρ.apply b.2)).prod :=
    le_trans hbp (div_le_self (List.prod_nonneg fun x hx => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; exact relrk_nonneg _ _ _) hden1)
  -- Bound the product over `blocks` by `2 ^ ls.length / √(2 ^ (|Y ∩ U| + |Z ∩ U|))`!
  have hlin_prod : ∀ (qs : List (Finset (Fin (d * (2 * 2))) × RawLinForm F (d * (2 * 2)))),
      (qs.map Prod.fst).Pairwise Disjoint →
      (qs.map fun q => relrk (ρ.ySet ∩ q.1) (ρ.zSet ∩ q.1) (ρ.apply q.2.eval)).prod ≤
        ((2 : ℝ) ^ qs.length) / Real.sqrt ((2 : ℝ) ^
          ((ρ.ySet ∩ qs.foldr (fun q acc => q.1 ∪ acc) ∅).card +
           (ρ.zSet ∩ qs.foldr (fun q acc => q.1 ∪ acc) ∅).card)) := by
    intro qs; induction qs with
    | nil => intro _; simp
    | cons q tl ih =>
        intro hqpw
        obtain ⟨hqd, htlpw⟩ := List.pairwise_cons.mp hqpw
        simp only [List.map_cons, List.prod_cons, List.length_cons, List.foldr_cons]
        have hlin : IsLinearPoly (ρ.apply q.2.eval) := by
          have hC : ∀ x : F, ρ.apply (MvPolynomial.C x) = MvPolynomial.C x := fun x => by
            unfold VarRestr.apply; exact MvPolynomial.aeval_C _ x
          unfold RawLinForm.eval; rw [map_add, hC]
          refine isLinearPoly_add (isLinearPoly_C _) ?_
          clear * - hC
          induction q.2.2.1 with
          | nil => simpa using isLinearPoly_C (n := d * (2 * 2)) (0 : F)
          | cons p r ihr =>
              simp only [List.map_cons, List.sum_cons, map_add, map_mul, hC]
              refine isLinearPoly_add ?_ ihr
              unfold VarRestr.apply; rw [MvPolynomial.aeval_X]
              cases ρ p.2
              · simpa using isLinearPoly_C (n := d * (2 * 2)) (0 : F)
              · simpa using isLinearPoly_C (n := d * (2 * 2)) p.1
              · exact isLinearPoly_C_mul_X p.1 p.2
              · exact isLinearPoly_C_mul_X p.1 p.2
        have hdisj_q : Disjoint (ρ.ySet ∩ q.1) (ρ.zSet ∩ q.1) :=
          ρ.disjoint_yz.mono Finset.inter_subset_left Finset.inter_subset_left
        have h1 := relrk_linear_le hdisj_q hlin
        have h2 := ih htlpw
        have hmul := mul_le_mul h1 h2
          (List.prod_nonneg fun x hx => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; exact relrk_nonneg _ _ _)
          (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
        refine le_trans hmul (le_of_eq ?_)
        have hdisj_tl : Disjoint q.1 (tl.foldr (fun p acc => p.1 ∪ acc) ∅) := by
          rw [Finset.disjoint_left]; intro v hvq hvtl
          have hmem : ∀ ls' : List (Finset (Fin (d * (2 * 2))) × RawLinForm F (d * (2 * 2))),
              v ∈ ls'.foldr (fun p acc => p.1 ∪ acc) ∅ → ∃ p ∈ ls', v ∈ p.1 := by
            intro ls'; induction ls' with
            | nil => simp
            | cons a b ihb =>
                intro h; simp only [List.foldr_cons, Finset.mem_union] at h
                rcases h with h1 | h2
                · exact ⟨a, List.mem_cons_self, h1⟩
                · obtain ⟨p, hp, hvp⟩ := ihb h2; exact ⟨p, List.mem_cons_of_mem a hp, hvp⟩
          obtain ⟨p, hp, hvp⟩ := hmem tl hvtl
          exact Finset.disjoint_left.mp (hqd p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)) hvq hvp
        have hYc : (ρ.ySet ∩ (q.1 ∪ tl.foldr (fun p acc => p.1 ∪ acc) ∅)).card =
            (ρ.ySet ∩ q.1).card + (ρ.ySet ∩ tl.foldr (fun p acc => p.1 ∪ acc) ∅).card := by
          rw [Finset.inter_union_distrib_left,
            Finset.card_union_of_disjoint (hdisj_tl.mono Finset.inter_subset_right Finset.inter_subset_right)]
        have hZc : (ρ.zSet ∩ (q.1 ∪ tl.foldr (fun p acc => p.1 ∪ acc) ∅)).card =
            (ρ.zSet ∩ q.1).card + (ρ.zSet ∩ tl.foldr (fun p acc => p.1 ∪ acc) ∅).card := by
          rw [Finset.inter_union_distrib_left,
            Finset.card_union_of_disjoint (hdisj_tl.mono Finset.inter_subset_right Finset.inter_subset_right)]
        rw [hYc, hZc, div_mul_div_comm, ← Real.sqrt_mul (by positivity), ← pow_add, pow_succ']
        congr 2; congr 1; ring
  have hblocks_le : (blocks.map fun b => relrk (ρ.ySet ∩ b.1) (ρ.zSet ∩ b.1) (ρ.apply b.2)).prod ≤
      1 / Real.sqrt ((2 : ℝ) ^ r) := by
    simp only [blocks, List.map_cons, List.prod_cons, List.map_map]
    have hG1 : relrk (ρ.ySet ∩ V_G) (ρ.zSet ∩ V_G) (ρ.apply G) ≤ 1 := relrk_le_one _ _ _
    have hnn : 0 ≤ (ls.map fun q => relrk (ρ.ySet ∩ q.1) (ρ.zSet ∩ q.1) (ρ.apply q.2.eval)).prod :=
      List.prod_nonneg fun x hx => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; exact relrk_nonneg _ _ _
    have hls_le := hlin_prod ls (List.pairwise_cons.mp hpw).2
    have hstep1 : relrk (ρ.ySet ∩ V_G) (ρ.zSet ∩ V_G) (ρ.apply G) *
        (ls.map fun q => relrk (ρ.ySet ∩ q.1) (ρ.zSet ∩ q.1) (ρ.apply q.2.eval)).prod ≤
        ((2 : ℝ) ^ ls.length) / Real.sqrt ((2 : ℝ) ^ ((ρ.ySet ∩ U).card + (ρ.zSet ∩ U).card)) := by
      calc relrk (ρ.ySet ∩ V_G) (ρ.zSet ∩ V_G) (ρ.apply G) *
              (ls.map fun q => relrk (ρ.ySet ∩ q.1) (ρ.zSet ∩ q.1) (ρ.apply q.2.eval)).prod
          ≤ 1 * (ls.map fun q => relrk (ρ.ySet ∩ q.1) (ρ.zSet ∩ q.1) (ρ.apply q.2.eval)).prod :=
            mul_le_mul_of_nonneg_right hG1 hnn
        _ = (ls.map fun q => relrk (ρ.ySet ∩ q.1) (ρ.zSet ∩ q.1) (ρ.apply q.2.eval)).prod := one_mul _
        _ ≤ ((2 : ℝ) ^ ls.length) / Real.sqrt ((2 : ℝ) ^ ((ρ.ySet ∩ U).card + (ρ.zSet ∩ U).card)) := hls_le
    refine le_trans hstep1 ?_
    have hnum : (2 : ℝ) ^ ls.length ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hlen
    have hden : Real.sqrt ((2 : ℝ) ^ (3 * r)) ≤
        Real.sqrt ((2 : ℝ) ^ ((ρ.ySet ∩ U).card + (ρ.zSet ∩ U).card)) :=
      Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hge)
    have h3r : Real.sqrt ((2 : ℝ) ^ (3 * r)) = (2 : ℝ) ^ r * Real.sqrt ((2 : ℝ) ^ r) := by
      have hpow : (2 : ℝ) ^ (3 * r) = ((2 : ℝ) ^ r) ^ 2 * (2 : ℝ) ^ r := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)), one_mul]
    calc (2 : ℝ) ^ ls.length * Real.sqrt ((2 : ℝ) ^ r)
        ≤ (2 : ℝ) ^ r * Real.sqrt ((2 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg _)
      _ = Real.sqrt ((2 : ℝ) ^ (3 * r)) := h3r.symm
      _ ≤ Real.sqrt ((2 : ℝ) ^ ((ρ.ySet ∩ U).card + (ρ.zSet ∩ U).card)) := hden
  linarith [le_trans hsmul (le_trans hbp' hblocks_le)]

/-!
## Section 3. Lower Bounds (`CLS '19` Theorem 10, Corollaries 11–13) & Characteristic-Zero Separation (Corollary 14)
-/

/-- **Core Parametric Multilinear Formula Lower Bound (`CLS '19` Theorem 10):**
over every field `F`, for every `d_tree : Nat` (product depth `Δ = d_tree + 1`), `d_imm ≥ 1`, and
`r ≥ 2048` satisfying `200 * r ≤ d_imm` and `r ≤ T(4 * d_imm, d_tree, r)`, every syntactic
multilinear `(ΣΠ)^Δ Σ` formula `Φ : SumMLTree F (d_imm * 4) d_tree` computing `immPoly F 2 d_imm`
satisfies `Real.exp ((r : ℝ) / 2048) / 4 ≤ (treeProdCount Φ : ℝ)` (and `≤ (treeFormSize Φ : ℝ)`). -/
theorem cls_thm10_parametric {F : Type} [Field F] {d_imm d_tree r : Nat}
    (hr : 2048 ≤ r) (hd : 200 * r ≤ d_imm)
    (hT : r ≤ if d_tree = 0 then d_imm * (2 * 2) - 800 * r
      else Nat.floor ((d_tree : ℝ) *
        ((((d_imm * (2 * 2) : Nat) : ℝ) / ((800 * r : Nat) : ℝ)) ^ (1 / (d_tree : ℝ)) - 1)))
    (Φ : SumMLTree F (d_imm * (2 * 2)) d_tree) (heval : Φ.eval = immPoly F 2 d_imm) :
    Real.exp ((r : ℝ) / 2048) / 4 ≤ (treeProdCount Φ : ℝ) ∧
    Real.exp ((r : ℝ) / 2048) / 4 ≤ (treeFormSize Φ : ℝ) := by
  classical
  have h1 : Real.exp ((r : ℝ) / 2048) / 4 ≤ (treeProdCount Φ : ℝ) := by
    by_contra hlt; simp only [not_le] at hlt
    obtain ⟨gs, hlen_gs, hev_gs, hgood_gs⟩ := cls_lemma15_decomp (by omega : 1 ≤ r) (by omega) Φ
    have hmin_eq : min r (if d_tree = 0 then d_imm * (2 * 2) - 800 * r
        else Nat.floor ((d_tree : ℝ) *
          ((((d_imm * (2 * 2) : Nat) : ℝ) / ((800 * r : Nat) : ℝ)) ^ (1 / (d_tree : ℝ)) - 1))) = r :=
      Nat.min_eq_left hT
    let Bad (g : MvPolynomial (Fin (d_imm * (2 * 2))) F) (ω : CLSSample d_imm) : Prop :=
      1 / Real.sqrt ((2 : ℝ) ^ (r / 512)) <
        relrk (clsVarRestr d_imm ω).ySet (clsVarRestr d_imm ω).zSet ((clsVarRestr d_imm ω).apply g)
    have hbad_each : ∀ g ∈ gs, (clsProbSpace d_imm).probOfEvent (Bad g) ≤ 2 * Real.exp (-(r : ℝ) / 2048) := by
      intro g hg
      rcases hgood_gs g hg with htp | hrs
      · rw [hmin_eq] at htp
        exact cls_lemma18_part2 (by omega) htp
      · have h3 := cls_lemma18_part3 (by omega) hrs
        have hmono : (clsProbSpace d_imm).probOfEvent (Bad g) ≤
            (clsProbSpace d_imm).probOfEvent (fun ω => 1 / Real.sqrt ((2 : ℝ) ^ r) <
              relrk (clsVarRestr d_imm ω).ySet (clsVarRestr d_imm ω).zSet ((clsVarRestr d_imm ω).apply g)) := by
          refine (clsProbSpace d_imm).probOfEvent_mono fun ω hω => lt_of_le_of_lt ?_ hω
          exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (by omega)))
        have hexp : Real.exp (-(r : ℝ) / 2) ≤ Real.exp (-(r : ℝ) / 2048) := by
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          exact Real.exp_le_exp.mpr (by linarith)
        linarith
    have hunion : (clsProbSpace d_imm).probOfEvent (fun ω => ∃ g ∈ gs, Bad g ω) ≤
        (gs.length : ℝ) * (2 * Real.exp (-(r : ℝ) / 2048)) := by
      have haux : ∀ ls : List (MvPolynomial (Fin (d_imm * (2 * 2))) F),
          (∀ g ∈ ls, (clsProbSpace d_imm).probOfEvent (Bad g) ≤ 2 * Real.exp (-(r : ℝ) / 2048)) →
          (clsProbSpace d_imm).probOfEvent (fun ω => ∃ g ∈ ls, Bad g ω) ≤
            (ls.length : ℝ) * (2 * Real.exp (-(r : ℝ) / 2048)) := by
        intro ls; induction ls with
        | nil =>
            intro _; simp only [List.not_mem_nil, false_and, exists_false, List.length_nil,
              Nat.cast_zero, zero_mul]
            unfold FinProbSpace.probOfEvent; simp
        | cons g tl ih =>
            intro h
            have h1 := h g List.mem_cons_self
            have h2 := ih fun g' hg' => h g' (List.mem_cons_of_mem g hg')
            have hsub : (clsProbSpace d_imm).probOfEvent (fun ω => ∃ g' ∈ g :: tl, Bad g' ω) ≤
                (clsProbSpace d_imm).probOfEvent (Bad g) +
                (clsProbSpace d_imm).probOfEvent (fun ω => ∃ g' ∈ tl, Bad g' ω) := by
              have hle := (clsProbSpace d_imm).probOfEvent_or_le (Bad g) (fun ω => ∃ g' ∈ tl, Bad g' ω)
              refine le_trans ((clsProbSpace d_imm).probOfEvent_mono fun ω hω => ?_) hle
              obtain ⟨g', hg', hbg⟩ := hω
              rcases List.mem_cons.mp hg' with rfl | hm
              · exact Or.inl hbg
              · exact Or.inr ⟨g', hm, hbg⟩
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
      exact haux gs hbad_each
    have hlt1 : (clsProbSpace d_imm).probOfEvent (fun ω => ∃ g ∈ gs, Bad g ω) < 1 := by
      have hgs_r : (gs.length : ℝ) ≤ (treeProdCount Φ : ℝ) := by exact_mod_cast hlen_gs
      have hmul : (gs.length : ℝ) * (2 * Real.exp (-(r : ℝ) / 2048)) <
          (Real.exp ((r : ℝ) / 2048) / 4) * (2 * Real.exp (-(r : ℝ) / 2048)) :=
        mul_lt_mul_of_pos_right (lt_of_le_of_lt hgs_r hlt) (by positivity)
      have hsimp : (Real.exp ((r : ℝ) / 2048) / 4) * (2 * Real.exp (-(r : ℝ) / 2048)) = 1 / 2 := by
        have hzero : (r : ℝ) / 2048 + -(r : ℝ) / 2048 = 0 := by ring
        calc (Real.exp ((r : ℝ) / 2048) / 4) * (2 * Real.exp (-(r : ℝ) / 2048))
            = (Real.exp ((r : ℝ) / 2048) * Real.exp (-(r : ℝ) / 2048)) / 2 := by ring
          _ = 1 / 2 := by rw [← Real.exp_add, hzero, Real.exp_zero]
      linarith
    -- Therefore there exists `ω` where EVERY `g ∈ gs` satisfies `¬ Bad g ω`!
    have hex_good : ∃ ω : CLSSample d_imm, ∀ g ∈ gs, ¬ Bad g ω := by
      by_contra hnone; push Not at hnone
      have hall : (clsProbSpace d_imm).probOfEvent (fun ω => ∃ g ∈ gs, Bad g ω) = 1 := by
        unfold FinProbSpace.probOfEvent
        have hfilt : Finset.univ.filter (fun ω => ∃ g ∈ gs, Bad g ω) = Finset.univ := by
          ext ω; simp [hnone ω]
        rw [hfilt]; exact (clsProbSpace d_imm).sum_one
      linarith
    obtain ⟨ω, hω⟩ := hex_good
    let ρ := clsVarRestr d_imm ω
    have hlb_imm := (cls_lemma18_part1 F ω).2
    have hsubadd : relrk ρ.ySet ρ.zSet (ρ.apply (immPoly F 2 d_imm)) ≤
        (gs.length : ℝ) * (1 / Real.sqrt ((2 : ℝ) ^ (r / 512))) := by
      rw [← heval, hev_gs, map_list_sum]
      have haux : ∀ ls : List (MvPolynomial (Fin (d_imm * (2 * 2))) F),
          (∀ g ∈ ls, relrk ρ.ySet ρ.zSet (ρ.apply g) ≤ 1 / Real.sqrt ((2 : ℝ) ^ (r / 512))) →
          relrk ρ.ySet ρ.zSet (ls.map ρ.apply).sum ≤
            (ls.length : ℝ) * (1 / Real.sqrt ((2 : ℝ) ^ (r / 512))) := by
        intro ls; induction ls with
        | nil =>
            intro _; simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
            unfold relrk
            have hm0 : partMatrix ρ.ySet ρ.zSet (0 : MvPolynomial _ F) = 0 := by
              ext r c; simp [partMatrix]
            rw [hm0]; simp
        | cons g tl ih =>
            intro h
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have hadd := relrk_add_le ρ.ySet ρ.zSet (ρ.apply g) (tl.map ρ.apply).sum
            have h1 := h g List.mem_cons_self
            have h2 := ih fun g' hg' => h g' (List.mem_cons_of_mem g hg')
            linarith
      exact haux gs fun g hg => not_lt.mp (hω g hg)
    -- Contradiction: `1 / √2 ≤ gs.length / √(2^(r/512)) < (exp(r/2048) / 4) / √(2^(r/512))`.
    have hgs_r : (gs.length : ℝ) ≤ (treeProdCount Φ : ℝ) := by exact_mod_cast hlen_gs
    have hbound : 1 / Real.sqrt 2 < (Real.exp ((r : ℝ) / 2048) / 4) * (1 / Real.sqrt ((2 : ℝ) ^ (r / 512))) := by
      have h1 := lt_of_le_of_lt hgs_r hlt
      have h2 := mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < 1 / Real.sqrt ((2 : ℝ) ^ (r / 512)) by positivity)
      linarith
    -- Check `Real.exp (r / 2048) ≤ √2 * √(2^(r / 512))` via `exp(1/2) ≤ 2` (`1/2 ≤ exp(-1/2)`).
    have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
      rw [Real.exp_neg] at h1
      have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have h2 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
        simpa only [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ from one_div 2] using h1
      exact (inv_le_inv₀ (by norm_num) hpos).mp h2
    have hsq_cmp : Real.exp ((r : ℝ) / 1024) ≤ 2 * (2 : ℝ) ^ (r / 512) := by
      have hdiv_le : (r : ℝ) / 1024 ≤ (((r / 512 + 1 : Nat) : ℝ)) * (1 / 2 : ℝ) := by
        have hlt_div : r < 512 * (r / 512 + 1) := by omega
        have : (r : ℝ) < 512 * (((r / 512 + 1 : Nat) : ℝ)) := by exact_mod_cast hlt_div
        linarith
      calc Real.exp ((r : ℝ) / 1024)
          ≤ Real.exp ((((r / 512 + 1 : Nat) : ℝ)) * (1 / 2 : ℝ)) := Real.exp_le_exp.mpr hdiv_le
        _ = (Real.exp (1 / 2 : ℝ)) ^ (r / 512 + 1) := by rw [Real.exp_nat_mul]
        _ ≤ (2 : ℝ) ^ (r / 512 + 1) := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_half_le _
        _ = 2 * (2 : ℝ) ^ (r / 512) := by rw [pow_succ']
    have hsqrt_cmp : Real.exp ((r : ℝ) / 2048) ≤ Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ (r / 512)) := by
      have h1 : Real.exp ((r : ℝ) / 2048) = Real.sqrt (Real.exp ((r : ℝ) / 1024)) := by
        rw [← Real.sqrt_sq (Real.exp_nonneg _), ← Real.exp_nat_mul]
        congr 2; ring
      rw [h1, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hsq_cmp
    have hprod_le : (Real.exp ((r : ℝ) / 2048) / 4) * (1 / Real.sqrt ((2 : ℝ) ^ (r / 512))) ≤
        1 / Real.sqrt 2 := by
      have hpos1 : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ (r / 512)) := Real.sqrt_pos.mpr (by positivity)
      have hpos2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) hpos2, one_mul]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc Real.exp ((r : ℝ) / 2048) * Real.sqrt 2
          ≤ (Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ (r / 512))) * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_right hsqrt_cmp (le_of_lt hpos2)
        _ = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt ((2 : ℝ) ^ (r / 512)) := by ring
        _ = 2 * Real.sqrt ((2 : ℝ) ^ (r / 512)) := by rw [hsq2]
        _ ≤ 4 * Real.sqrt ((2 : ℝ) ^ (r / 512)) := by linarith
    linarith
  exact ⟨h1, le_trans h1 (by exact_mod_cast treeProdCount_le_treeFormSize Φ)⟩

/-- **Tight Superconstant-Depth Multilinear Formula Lower Bound (`CLS '19` Theorem 10 / Corollary 12):**
over every field `F`, for every product depth `Δ ≥ 2` (`d_tree = Δ - 1 ≥ 1`) and every
`d_imm ≥ 200 * (Δ - 1) * 8192 ^ Δ`, setting
`r = Nat.floor (((Δ - 1 : Nat) : ℝ) * ((d_imm : ℝ) / (200 * ((Δ - 1 : Nat) : ℝ))) ^ (1 / (Δ : ℝ)) / 2)`
(so `r = Ω(Δ · d_imm ^ (1 / Δ))`), every syntactic multilinear `(ΣΠ)^Δ Σ` formula computing
`immPoly F 2 d_imm` has `Real.exp ((r : ℝ) / 2048) / 4 ≤ (treeProdCount Φ : ℝ) ≤ (treeFormSize Φ : ℝ)`. -/
theorem cls_cor12_formula_lb {F : Type} [Field F] {Δ d_imm : Nat}
    (hΔ : 2 ≤ Δ) (hd : 200 * (Δ - 1) * 8192 ^ Δ ≤ d_imm)
    (Φ : SumMLTree F (d_imm * (2 * 2)) (Δ - 1)) (heval : Φ.eval = immPoly F 2 d_imm) :
    let d := Δ - 1
    let r := Nat.floor ((d : ℝ) * (((d_imm : ℝ) / (200 * (d : ℝ))) ^ (1 / (Δ : ℝ))) / 2)
    4096 * d ≤ r ∧
    Real.exp ((r : ℝ) / 2048) / 4 ≤ (treeProdCount Φ : ℝ) ∧
    Real.exp ((r : ℝ) / 2048) / 4 ≤ (treeFormSize Φ : ℝ) := by
  intro d r
  have hd_pos : 1 ≤ d := by omega
  have hΔ_eq : Δ = d + 1 := by omega
  let u : ℝ := ((d_imm : ℝ) / (200 * (d : ℝ))) ^ (1 / (Δ : ℝ))
  have hu_ge : (8192 : ℝ) ≤ u := by
    have h1 : (8192 : ℝ) ^ Δ ≤ (d_imm : ℝ) / (200 * (d : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : ((200 * d * 8192 ^ Δ : Nat) : ℝ) ≤ (d_imm : ℝ) := by exact_mod_cast hd
      push_cast at this; linarith
    calc (8192 : ℝ) = ((8192 : ℝ) ^ (Δ : ℝ)) ^ (1 / (Δ : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by positivity), Real.rpow_one]
      _ = ((8192 : ℝ) ^ Δ) ^ (1 / (Δ : ℝ)) := by rw [Real.rpow_natCast]
      _ ≤ u := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hr_ge : 4096 * d ≤ r := by
    refine Nat.le_floor ?_
    push_cast; nlinarith
  have hr_le_real : (r : ℝ) ≤ (d : ℝ) * u / 2 := Nat.floor_le (by positivity)
  have hu_pow : u ^ Δ = (d_imm : ℝ) / (200 * (d : ℝ)) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
      Real.rpow_one]
  have hu_ge1 : (1 : ℝ) ≤ u := by linarith
  have h200r : 200 * r ≤ d_imm := by
    have h1 : (200 : ℝ) * (r : ℝ) ≤ 100 * (d : ℝ) * u := by linarith
    have h2 : u ≤ u ^ Δ := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ Δ := pow_le_pow_right₀ hu_ge1 (by omega)
    have h3 : 100 * (d : ℝ) * u ≤ (d_imm : ℝ) := by
      have : 200 * (d : ℝ) * u ^ Δ = (d_imm : ℝ) := by
        rw [hu_pow]; field_simp [show (d : ℝ) ≠ 0 by positivity]
      nlinarith
    exact_mod_cast le_trans h1 h3
  have hT_ok : r ≤ if d = 0 then d_imm * (2 * 2) - 800 * r
      else Nat.floor ((d : ℝ) *
        ((((d_imm * (2 * 2) : Nat) : ℝ) / ((800 * r : Nat) : ℝ)) ^ (1 / (d : ℝ)) - 1)) := by
    simp only [show d ≠ 0 by omega, ↓reduceIte]
    refine Nat.le_floor ?_
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep1 : ((r : ℝ) / (d : ℝ) + 1) ≤ u := by
      have hdiv : (r : ℝ) / (d : ℝ) ≤ u / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have hpow_le : ((r : ℝ) / (d : ℝ) + 1) ^ d * (800 * (r : ℝ)) ≤ ((d_imm * (2 * 2) : Nat) : ℝ) := by
      have h1 : ((r : ℝ) / (d : ℝ) + 1) ^ d ≤ u ^ d := pow_le_pow_left₀ (by positivity) hstep1 d
      have h2 : 800 * (r : ℝ) ≤ 400 * (d : ℝ) * u := by linarith
      have h3 : u ^ d * (400 * (d : ℝ) * u) = 400 * (d : ℝ) * u ^ Δ := by
        rw [hΔ_eq, pow_succ]; ring
      have h4 : 400 * (d : ℝ) * u ^ Δ = 2 * (d_imm : ℝ) := by
        rw [hu_pow]; field_simp [show (d : ℝ) ≠ 0 by positivity]; ring
      have h5 : ((d_imm * (2 * 2) : Nat) : ℝ) = 4 * (d_imm : ℝ) := by push_cast; ring
      have h6 := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have hdiv_le : ((r : ℝ) / (d : ℝ) + 1) ^ d ≤ ((d_imm * (2 * 2) : Nat) : ℝ) / ((800 * r : Nat) : ℝ) := by
      have h800_pos : (0 : ℝ) < ((800 * r : Nat) : ℝ) := by push_cast; linarith
      rw [le_div_iff₀ h800_pos]
      have hcast800 : ((800 * r : Nat) : ℝ) = 800 * (r : ℝ) := by push_cast; ring
      rw [hcast800]; exact hpow_le
    have hrpow : (r : ℝ) / (d : ℝ) + 1 ≤
        (((d_imm * (2 * 2) : Nat) : ℝ) / ((800 * r : Nat) : ℝ)) ^ (1 / (d : ℝ)) := by
      calc (r : ℝ) / (d : ℝ) + 1
          = ((((r : ℝ) / (d : ℝ) + 1) ^ (d : ℝ)) ^ (1 / (d : ℝ))) := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]
        _ = (((r : ℝ) / (d : ℝ) + 1) ^ d) ^ (1 / (d : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ (((d_imm * (2 * 2) : Nat) : ℝ) / ((800 * r : Nat) : ℝ)) ^ (1 / (d : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
    have hmul : (d : ℝ) * ((r : ℝ) / (d : ℝ)) ≤ (d : ℝ) *
        ((((d_imm * (2 * 2) : Nat) : ℝ) / ((800 * r : Nat) : ℝ)) ^ (1 / (d : ℝ)) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity : (0 : ℝ) ≤ (d : ℝ))
    have hsimp : (d : ℝ) * ((r : ℝ) / (d : ℝ)) = (r : ℝ) := mul_div_cancel₀ _ (by positivity)
    linarith
  have hmain := cls_thm10_parametric (by omega) h200r hT_ok Φ heval
  exact ⟨hr_ge, hmain.1, hmain.2⟩

/-- **Constant- and Superconstant-Depth Multilinear Circuit Lower Bound (`CLS '19` Corollary 11):**
over every field `F`, every `MultilinAC0Circuit F (d_imm * 4)` of product depth `≤ Δ` (`Δ ≥ 2`)
computing `immPoly F 2 d_imm` (`d_imm ≥ 200 * (Δ - 1) * 8192 ^ Δ`) satisfies
`Real.exp ((r : ℝ) / (2048 * Δ)) / 4 ≤ (1 + max 1 C.size * max 1 (d_imm * 4))`, yielding
`C.size = 2^{Ω(d_imm ^ (1 / Δ))}` whenever `Δ = o(log d_imm / log log d_imm)`. -/
theorem cls_cor11_circuit_lb {F : Type} [Field F] {Δ d_imm : Nat}
    (hΔ : 2 ≤ Δ) (hd : 200 * (Δ - 1) * 8192 ^ Δ ≤ d_imm)
    (C : MultilinAC0Circuit F (d_imm * (2 * 2))) (hpd : C.prodDepth C.output ≤ Δ)
    (heval : C.eval = immPoly F 2 d_imm) :
    let d := Δ - 1
    let r := Nat.floor ((d : ℝ) * (((d_imm : ℝ) / (200 * (d : ℝ))) ^ (1 / (Δ : ℝ))) / 2)
    Real.exp ((r : ℝ) / (2048 * (Δ : ℝ))) / 4 ≤
      ((1 + max 1 C.size * max 1 (d_imm * (2 * 2)) : Nat) : ℝ) := by
  intro d r
  have hΔ_eq : d + 1 = Δ := by omega
  obtain ⟨Φ, hΦ_eval, hΦ_cnt⟩ :=
    MultilinAC0Circuit.exists_sumMLTree_prodCount C (d := d) (hΔ_eq.symm ▸ hpd)
  have hlb := (cls_cor12_formula_lb hΔ hd Φ (hΦ_eval.trans heval)).2.1
  have hpow : Real.exp ((r : ℝ) / 2048) / 4 ≤
      (((1 + max 1 C.size * max 1 (d_imm * (2 * 2)) : Nat) : ℝ)) ^ Δ := by
    have hcnt_r : (treeProdCount Φ : ℝ) ≤
        (((1 + max 1 C.size * max 1 (d_imm * (2 * 2)) : Nat) : ℝ)) ^ Δ := by
      rw [← hΔ_eq]; exact_mod_cast hΦ_cnt
    exact le_trans hlb hcnt_r
  let B : ℝ := ((1 + max 1 C.size * max 1 (d_imm * (2 * 2)) : Nat) : ℝ)
  have hB1 : (1 : ℝ) ≤ B := by
    dsimp only [B]; exact_mod_cast (by omega : 1 ≤ 1 + max 1 C.size * max 1 (d_imm * (2 * 2)))
  have hpow_le : (Real.exp ((r : ℝ) / (2048 * (Δ : ℝ))) / 4) ^ Δ ≤ B ^ Δ := by
    calc (Real.exp ((r : ℝ) / (2048 * (Δ : ℝ))) / 4) ^ Δ
        = Real.exp ((Δ : ℝ) * ((r : ℝ) / (2048 * (Δ : ℝ)))) / (4 : ℝ) ^ Δ := by
            rw [div_pow, ← Real.exp_nat_mul]
      _ = Real.exp ((r : ℝ) / 2048) / (4 : ℝ) ^ Δ := by
            congr 2; field_simp [show (Δ : ℝ) ≠ 0 by positivity]
      _ ≤ Real.exp ((r : ℝ) / 2048) / 4 := by
            refine div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) ?_
            calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (4 : ℝ) ^ Δ := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ B ^ Δ := hpow
  by_contra hlt; simp only [not_le] at hlt
  have hstrict : B ^ Δ < (Real.exp ((r : ℝ) / (2048 * (Δ : ℝ))) / 4) ^ Δ :=
    pow_lt_pow_left₀ hlt (by positivity) (by omega)
  linarith

/-- **Tightness of Brent's `O(log s)` Depth Reduction for Multilinear Formulas (`CLS '19` Corollary 13):**
over every field `F`, for every `k ≥ 1`, `immPoly F 2 (2 ^ k)` has a polynomial-size syntactic
multilinear formula of product depth `k` (`treeFormSize ≤ 64 ^ k = (2 ^ k) ^ 6`), whereas for every
smaller product depth `Δ ≥ 2` with `200 * (Δ - 1) * 8192 ^ Δ ≤ 2 ^ k`, every syntactic multilinear
`(ΣΠ)^Δ Σ` formula computing `immPoly F 2 (2 ^ k)` has size at least
`Real.exp (r / 2048) / 4` where `r = Ω(Δ · (2 ^ k) ^ (1 / Δ))`. -/
theorem cls_cor13_brent_tightness (F : Type) [Field F] {k : Nat} (hk : 1 ≤ k) :
    (∃ Φ_ub : SumMLTree F (2 ^ k * (2 * 2)) (k - 1),
      Φ_ub.eval = immPoly F 2 (2 ^ k) ∧ treeFormSize Φ_ub ≤ (2 ^ k) ^ 6) ∧
    (∀ (Δ : Nat), 2 ≤ Δ → 200 * (Δ - 1) * 8192 ^ Δ ≤ 2 ^ k →
      ∀ (Φ_lb : SumMLTree F (2 ^ k * (2 * 2)) (Δ - 1)), Φ_lb.eval = immPoly F 2 (2 ^ k) →
        let r := Nat.floor (((Δ - 1 : Nat) : ℝ) *
          (((2 ^ k : Nat) : ℝ) / (200 * ((Δ - 1 : Nat) : ℝ))) ^ (1 / (Δ : ℝ)) / 2)
        4096 * (Δ - 1) ≤ r ∧ Real.exp ((r : ℝ) / 2048) / 4 ≤ (treeFormSize Φ_lb : ℝ)) := by
  constructor
  · obtain ⟨Φ_ub, hev, _, hsz⟩ := cls_lemma7_formula_ub F (b := 2) (Δ := k) (by omega) hk
    refine ⟨Φ_ub, hev, le_trans hsz ?_⟩
    have h64 : 8 * 2 * 2 ^ 2 = 2 ^ 6 := by norm_num
    rw [h64, ← pow_mul, mul_comm, pow_mul]
  · intro Δ hΔ hd Φ_lb hev
    have h := cls_cor12_formula_lb hΔ hd Φ_lb hev
    exact ⟨h.1, h.2.2⟩

/-! ### General Non-Multilinear Formulas & Characteristic-Zero Separation via Live GKKS Collapse -/

/-- General (non-multilinear) alternating `(ΣΠ)^{d + 1} Σ` algebraic formula over `F`:
at `d = 0`, a depth-3 `ΣΠΣ` formula (`Depth3SPS F n`); at `d + 1`, a sum of products of
`GenSPSFormula F n d` subformulas (with no variable-disjointness restriction). -/
def GenSPSFormula (F : Type) (n : Nat) : Nat → Type
  | 0 => Depth3SPS F n
  | d + 1 => List (List (GenSPSFormula F n d))

/-- Formal polynomial evaluated by a `GenSPSFormula F n d`. -/
noncomputable def GenSPSFormula.eval {F : Type} [CommSemiring F] {n : Nat} :
    ∀ {d : Nat}, GenSPSFormula F n d → MvPolynomial (Fin n) F
  | 0, C => C.toMvPoly
  | _ + 1, ts => (ts.map fun fs => (fs.map GenSPSFormula.eval).prod).sum

/-- Syntactic formula size of a `GenSPSFormula F n d` (using `depth3WireSize` at the base). -/
def GenSPSFormula.formSize {F : Type} {n : Nat} : ∀ {d : Nat}, GenSPSFormula F n d → Nat
  | 0, C => depth3WireSize C
  | _ + 1, ts => 1 + (ts.map fun fs => 1 + (fs.map GenSPSFormula.formSize).sum).sum

/-- **`CLS '19` Claim 9 via Live `GKKS '16` Depth-3 Collapse (`gkks_depth4_to_depth3_collapse`):**
over EVERY field `F` of characteristic zero (`[CharZero F]`), for every `t ≥ 1` and every
`t^2`-layer block `[off, off + t * t)` inside `d` layers, entry `(i, j)` of `immBlockMat F d off (t * t)`
is computed by a general depth-3 `ΣΠΣ` formula `C3 : Depth3SPS F (d * 4)` of wire size
`depth3WireSize C3 ≤ 64 * (d * 4 + 1) * t ^ 6 * (16 * t * 4 ^ t) ^ 4 * 2 ^ (4 * t) * (t.factorial * t ^ t)`. -/
theorem cls_claim9_gkks (F : Type) [Field F] [CharZero F] {d off t : Nat} (ht : 1 ≤ t)
    (hbound : off + t * t ≤ d) (i j : Fin 2) :
    ∃ C3 : Depth3SPS F (d * (2 * 2)),
      C3.toMvPoly = immBlockMat F d off (t * t) hbound i j ∧
      depth3WireSize C3 ≤
        64 * (d * (2 * 2) + 1) * t ^ 6 * (16 * t * 4 ^ t) ^ 4 * 2 ^ (4 * t) *
          (t.factorial * t ^ t) := by
  -- Step 1: Build explicit `D4 : Depth4SPSP ℚ (d * 4)` by splitting `[off, off + t*t)` into `t` blocks of `t` layers
  let paths (u w : Fin 2) : List (Fin (t + 1) → Fin 2) :=
    ((Finset.univ : Finset (Fin (t + 1) → Fin 2)).filter fun π => π 0 = u ∧ π (Fin.last t) = w).toList
  have hpaths_len : ∀ u w : Fin 2, (paths u w).length ≤ 2 ^ t := fun u w => by
    let S : Finset (Fin (t + 1) → Fin 2) :=
      Finset.univ.filter fun π => π 0 = u ∧ π (Fin.last t) = w
    have hcard : S.card ≤ 2 ^ t := by
      let f : (Fin (t + 1) → Fin 2) → (Fin t → Fin 2) := fun π r => π r.succ
      have hinj : Set.InjOn f (S : Set _) := by
        intro p₁ h₁ p₂ h₂ heq
        funext r
        refine Fin.cases ?_ (fun r' => congrFun heq r') r
        exact (Finset.mem_filter.mp h₁).2.1.trans (Finset.mem_filter.mp h₂).2.1.symm
      have h1 := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      simpa [Fintype.card_pi, Fintype.card_fin] using h1
    rw [Finset.length_toList]; exact hcard
  let mkBotSum (r : Fin t) (u w : Fin 2) : Depth4BotSum ℚ (d * (2 * 2)) :=
    { deg := t
      terms := (paths u w).map fun π =>
        { coeff := 1
          vars := List.ofFn fun k : Fin t =>
            immVar ⟨off + r.val * t + k.val, by
              have h1 : r.val * t + t ≤ t * t := by
                simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right t r.isLt
              have h2 := k.isLt; omega⟩ (π k.castSucc) (π k.succ) } }
  have hbot_eval : ∀ (r : Fin t) (u w : Fin 2),
      (mkBotSum r u w).toMvPoly = immBlockMat ℚ d (off + r.val * t) t (by
        have h1 : r.val * t + t ≤ t * t := by
          simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right t r.isLt
        omega) u w := by
    intro r u w
    unfold Depth4BotSum.toMvPoly immBlockMat
    rw [list_ofFn_prod_apply]
    dsimp only [mkBotSum]; rw [List.map_map]
    let mkMon : (Fin (t + 1) → Fin 2) → Depth4Monom ℚ (d * (2 * 2)) := fun π =>
      { coeff := (1 : ℚ)
        vars := List.ofFn fun k : Fin t =>
          immVar (d := d) ⟨off + r.val * t + k.val, by
            have h1 : r.val * t + t ≤ t * t := by
              simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right t r.isLt
            have h2 := k.isLt; omega⟩ (π k.castSucc) (π k.succ) }
    have hsum : ((paths u w).map fun π => (mkMon π).toMvPoly).sum =
        ∑ π ∈ (Finset.univ : Finset (Fin (t + 1) → Fin 2)).filter
          (fun π => π 0 = u ∧ π (Fin.last t) = w), (mkMon π).toMvPoly := by
      rw [Finset.sum_eq_multiset_sum]
      dsimp only [paths]
      rw [← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
    simp only [Function.comp_def]
    change ((paths u w).map fun π => (mkMon π).toMvPoly).sum = _
    rw [hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs with hπ
    · simp only [mkMon, Depth4Monom.toMvPoly, map_one, one_mul, List.map_ofFn, List.prod_ofFn]
      refine Finset.prod_congr rfl fun k _ => by simp [genMat]
    · rfl
  let D4 : Depth4SPSP ℚ (d * (2 * 2)) :=
    { gates := (paths i j).map fun π =>
        { coeff := 1
          factors := List.ofFn fun r : Fin t => mkBotSum r (π r.castSucc) (π r.succ) } }
  have hD4_eval : D4.toMvPoly = immBlockMat ℚ d off (t * t) hbound i j := by
    rw [immBlockMat_eq_prod_subblocks hbound, list_ofFn_prod_apply]
    unfold Depth4SPSP.toMvPoly; dsimp only [D4]; rw [List.map_map]
    let mkTop : (Fin (t + 1) → Fin 2) → Depth4TopGate ℚ (d * (2 * 2)) := fun π =>
      { coeff := (1 : ℚ)
        factors := List.ofFn fun r : Fin t => mkBotSum r (π r.castSucc) (π r.succ) }
    have hsum : ((paths i j).map fun π => (mkTop π).toMvPoly).sum =
        ∑ π ∈ (Finset.univ : Finset (Fin (t + 1) → Fin 2)).filter
          (fun π => π 0 = i ∧ π (Fin.last t) = j), (mkTop π).toMvPoly := by
      rw [Finset.sum_eq_multiset_sum]
      dsimp only [paths]
      rw [← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
    simp only [Function.comp_def]
    change ((paths i j).map fun π => (mkTop π).toMvPoly).sum = _
    rw [hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs with hπ
    · simp only [mkTop, Depth4TopGate.toMvPoly, map_one, one_mul, List.map_ofFn, List.prod_ofFn]
      refine Finset.prod_congr rfl fun r _ => hbot_eval r (π r.castSucc) (π r.succ)
    · rfl
  have hfold_max_le : ∀ (ls : List Nat) (B : Nat), (∀ x ∈ ls, x ≤ B) → ls.foldr max 0 ≤ B := by
    intro ls B; induction ls with
    | nil => intro _; simp
    | cons a tl ih =>
        intro h; simp only [List.foldr_cons]
        exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))
  have hfan : D4.HasFaninBounds t t := by
    refine ⟨?_, ?_⟩
    · refine hfold_max_le _ t fun x hx => ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      obtain ⟨π, _, rfl⟩ := List.mem_map.mp hg
      simp
    · refine hfold_max_le _ t fun x hx => ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      obtain ⟨π, _, rfl⟩ := List.mem_map.mp hg
      refine hfold_max_le _ t fun y hy => ?_
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hy
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hS
      refine hfold_max_le _ t fun z hz => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hz
      obtain ⟨π', _, rfl⟩ := List.mem_map.mp hm
      simp
  have hD4_size : D4.size ≤ 8 * t * 4 ^ t := by
    unfold Depth4SPSP.size; dsimp only [D4]
    have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
    have h4t : 4 ^ t = 2 ^ t * 2 ^ t := by
      have : 4 = 2 * 2 := by norm_num
      rw [this, Nat.mul_pow]
    have hgate_le : ∀ g ∈ (paths i j).map fun π =>
        ({ coeff := (1 : ℚ),
           factors := List.ofFn fun r : Fin t => mkBotSum r (π r.castSucc) (π r.succ) } :
          Depth4TopGate ℚ (d * (2 * 2))),
        1 + g.factors.length + (g.factors.map fun S => S.terms.length).sum ≤ 3 * t * 2 ^ t := by
      intro g hg
      obtain ⟨π, _, rfl⟩ := List.mem_map.mp hg
      simp only [List.length_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_def]
      have hsum_r : ∑ r : Fin t, (mkBotSum r (π r.castSucc) (π r.succ)).terms.length ≤ t * 2 ^ t := by
        calc ∑ r : Fin t, (mkBotSum r (π r.castSucc) (π r.succ)).terms.length
            ≤ ∑ _r : Fin t, 2 ^ t := Finset.sum_le_sum fun r _ => by
              simp only [mkBotSum, List.length_map]; exact hpaths_len _ _
          _ = t * 2 ^ t := by simp
      have ht1 : 1 ≤ t * 2 ^ t := Nat.mul_pos ht h2t
      have htt : t ≤ t * 2 ^ t := Nat.le_mul_of_pos_right t h2t
      have h3t : 3 * t * 2 ^ t = t * 2 ^ t + t * 2 ^ t + t * 2 ^ t := by ring
      omega
    have hsum_gates : ∀ (ls : List (Depth4TopGate ℚ (d * (2 * 2)))),
        (∀ g ∈ ls, 1 + g.factors.length + (g.factors.map fun S => S.terms.length).sum ≤ 3 * t * 2 ^ t) →
        (ls.map fun g => 1 + g.factors.length + (g.factors.map fun S => S.terms.length).sum).sum ≤
          ls.length * (3 * t * 2 ^ t) := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a tl ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [Nat.succ_mul tl.length]
          have := h a List.mem_cons_self; have := ih fun b hb => h b (List.mem_cons_of_mem a hb); omega
    have hpl := hpaths_len i j
    have h1 := hsum_gates _ hgate_le
    simp only [List.length_map] at h1 ⊢
    calc 1 + (paths i j).length + _
        ≤ 1 + 2 ^ t + 2 ^ t * (3 * t * 2 ^ t) := by
          have : (paths i j).length * (3 * t * 2 ^ t) ≤ 2 ^ t * (3 * t * 2 ^ t) :=
            Nat.mul_le_mul_right _ hpl
          omega
      _ ≤ 8 * t * (2 ^ t * 2 ^ t) := by nlinarith
      _ = 8 * t * 4 ^ t := by rw [h4t]
  -- Step 2: Apply LIVE `gkks_depth4_to_depth3_collapse`!
  obtain ⟨C3Q, hC3Q_poly, hC3Q_deg, hC3Q_sz⟩ := gkks_depth4_to_depth3_collapse D4 hfan
  have hmax_t : max 1 t = t := max_eq_right ht
  simp only [hmax_t] at hC3Q_deg hC3Q_sz
  -- Step 3: Map `C3Q` along `Rat.castHom F : ℚ →+* F` to ANY `[Field F] [CharZero F]`!
  let C3 : Depth3SPS F (d * (2 * 2)) := depth3SPSMap (Rat.castHom F) C3Q
  refine ⟨C3, ?_, ?_⟩
  · rw [depth3SPSMap_toMvPoly, hC3Q_poly, hD4_eval]
    -- `MvPolynomial.map (Rat.castHom F)` sends `immBlockMat ℚ` to `immBlockMat F`!
    unfold immBlockMat
    have hmap_prod : ∀ (ms : List (Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (d * (2 * 2))) ℚ))),
        MvPolynomial.map (Rat.castHom F) (ms.prod i j) =
          (ms.map (Matrix.map · (MvPolynomial.map (Rat.castHom F)))).prod i j := by
      intro ms
      have hfull : ms.prod.map (MvPolynomial.map (Rat.castHom F)) =
          (ms.map (Matrix.map · (MvPolynomial.map (Rat.castHom F)))).prod := by
        induction ms with
        | nil => ext a b; fin_cases a <;> fin_cases b <;> simp
        | cons M tl ih =>
            simp only [List.prod_cons, List.map_cons, ← ih]
            ext a b; simp [Matrix.mul_apply, map_mul]
      simpa [Matrix.map_apply] using congrFun (congrFun hfull i) j
    rw [hmap_prod, List.map_ofFn]
    have hlist_eq : List.ofFn ((fun M => Matrix.map M (MvPolynomial.map (Rat.castHom F))) ∘
        fun k : Fin (t * t) => genMat ℚ 2 d ⟨off + k.val, by have := k.isLt; omega⟩) =
        List.ofFn (fun k : Fin (t * t) => genMat F 2 d ⟨off + k.val, by have := k.isLt; omega⟩) := by
      apply List.ext_getElem
      · simp
      · intro r hr1 hr2; ext a b; simp [genMat]
    rw [hlist_eq]
  · -- Bound `depth3WireSize C3` cleanly!
    have hdeg_F : C3.HasProdDegreeBound ((D4.size + t) * 2 ^ t * (t * t)) := by
      intro G hG
      obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG
      simpa [depth3ProdGateMap] using hC3Q_deg G0 hG0
    have hsz_F : C3.size = C3Q.size := by simp [C3, depth3SPSMap, Depth3SPS.size]
    have hwire := depth3WireSize_le_of_bound C3 hdeg_F
    rw [hsz_F] at hwire
    set S0 := 16 * t * 4 ^ t
    have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
    have h4t : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
    have hS1 : 1 ≤ S0 := Nat.mul_pos (Nat.mul_pos (by omega) ht) h4t
    have hS0_ge : D4.size + t ≤ S0 := by
      have ht4 : t ≤ t * 4 ^ t := Nat.le_mul_of_pos_right t h4t
      have h16 : S0 = 8 * t * 4 ^ t + 8 * (t * 4 ^ t) := by dsimp only [S0]; ring
      omega
    have hD4_le : D4.size ≤ S0 := by omega
    have hfac_pos : 1 ≤ t.factorial * t ^ t :=
      Nat.mul_pos (Nat.factorial_pos t) (Nat.pow_pos (by omega))
    have hD_le : (D4.size + t) * 2 ^ t * (t * t) ≤ S0 * 2 ^ t * t ^ 2 := by
      calc (D4.size + t) * 2 ^ t * (t * t)
          ≤ S0 * 2 ^ t * (t * t) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS0_ge)
        _ = S0 * 2 ^ t * t ^ 2 := by ring
    have hC3Q_le : C3Q.size ≤ 10 * t ^ 4 * S0 ^ 3 * 2 ^ (3 * t) * (t.factorial * t ^ t) := by
      have hterm1 : (D4.size + t) * 2 ^ t * t + 1 ≤ 2 * t * S0 * 2 ^ t := by
        have h1 : (D4.size + t) * 2 ^ t * t ≤ S0 * 2 ^ t * t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS0_ge)
        have h2 : 1 ≤ S0 * 2 ^ t * t := Nat.mul_pos (Nat.mul_pos hS1 h2t) ht
        have h3 : 2 * t * S0 * 2 ^ t = S0 * 2 ^ t * t + S0 * 2 ^ t * t := by ring
        omega
      have hterm2 : (((D4.size + t) * 2 ^ t * (t * t) + 1) * (2 * t * t.factorial * t ^ t) + 1) ≤
          5 * t ^ 3 * S0 * 2 ^ t * (t.factorial * t ^ t) := by
        have h1 : (D4.size + t) * 2 ^ t * (t * t) + 1 ≤ 2 * t ^ 2 * S0 * 2 ^ t := by
          have h1a : (D4.size + t) * 2 ^ t * (t * t) ≤ S0 * 2 ^ t * (t * t) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS0_ge)
          have h1b : 1 ≤ S0 * 2 ^ t * (t * t) :=
            Nat.mul_pos (Nat.mul_pos hS1 h2t) (Nat.mul_pos ht ht)
          have h1c : 2 * t ^ 2 * S0 * 2 ^ t = S0 * 2 ^ t * (t * t) + S0 * 2 ^ t * (t * t) := by ring
          omega
        have h2 : ((D4.size + t) * 2 ^ t * (t * t) + 1) * (2 * t * t.factorial * t ^ t) ≤
            (2 * t ^ 2 * S0 * 2 ^ t) * (2 * t * t.factorial * t ^ t) := Nat.mul_le_mul_right _ h1
        have h3 : (2 * t ^ 2 * S0 * 2 ^ t) * (2 * t * t.factorial * t ^ t) =
            4 * t ^ 3 * S0 * 2 ^ t * (t.factorial * t ^ t) := by ring
        have h4 : 1 ≤ t ^ 3 * S0 * 2 ^ t * (t.factorial * t ^ t) := by
          have ht3 : 1 ≤ t ^ 3 := Nat.one_le_pow 3 t (by omega)
          exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ht3 hS1) h2t) hfac_pos
        have h5 : 5 * t ^ 3 * S0 * 2 ^ t * (t.factorial * t ^ t) =
            4 * t ^ 3 * S0 * 2 ^ t * (t.factorial * t ^ t) +
              t ^ 3 * S0 * 2 ^ t * (t.factorial * t ^ t) := by ring
        omega
      have hprod : D4.size * 2 ^ t * ((D4.size + t) * 2 ^ t * t + 1) *
            (((D4.size + t) * 2 ^ t * (t * t) + 1) * (2 * t * t.factorial * t ^ t) + 1) ≤
          (S0 * 2 ^ t) * (2 * t * S0 * 2 ^ t) * (5 * t ^ 3 * S0 * 2 ^ t * (t.factorial * t ^ t)) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hD4_le) hterm1) hterm2
      have hsimp : (S0 * 2 ^ t) * (2 * t * S0 * 2 ^ t) *
            (5 * t ^ 3 * S0 * 2 ^ t * (t.factorial * t ^ t)) =
          10 * t ^ 4 * S0 ^ 3 * 2 ^ (3 * t) * (t.factorial * t ^ t) := by
        have h23 : 2 ^ (3 * t) = 2 ^ t * 2 ^ t * 2 ^ t := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        rw [h23]; ring
      exact le_trans hC3Q_sz (hsimp ▸ hprod)
    have hfac_wire : 2 + (D4.size + t) * 2 ^ t * (t * t) * (d * (2 * 2) + 1) ≤
        3 * (d * (2 * 2) + 1) * t ^ 2 * S0 * 2 ^ t := by
      have h1 : (D4.size + t) * 2 ^ t * (t * t) * (d * (2 * 2) + 1) ≤
          S0 * 2 ^ t * t ^ 2 * (d * (2 * 2) + 1) := Nat.mul_le_mul_right _ hD_le
      have h2 : 1 ≤ S0 * 2 ^ t * t ^ 2 * (d * (2 * 2) + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS1 h2t) (Nat.one_le_pow 2 t (by omega))) (by omega)
      have h3 : 3 * (d * (2 * 2) + 1) * t ^ 2 * S0 * 2 ^ t =
          S0 * 2 ^ t * t ^ 2 * (d * (2 * 2) + 1) +
          S0 * 2 ^ t * t ^ 2 * (d * (2 * 2) + 1) +
          S0 * 2 ^ t * t ^ 2 * (d * (2 * 2) + 1) := by ring
      omega
    have hmul_w : C3Q.size * (2 + (D4.size + t) * 2 ^ t * (t * t) * (d * (2 * 2) + 1)) ≤
        (10 * t ^ 4 * S0 ^ 3 * 2 ^ (3 * t) * (t.factorial * t ^ t)) *
          (3 * (d * (2 * 2) + 1) * t ^ 2 * S0 * 2 ^ t) :=
      Nat.mul_le_mul hC3Q_le hfac_wire
    have hsimp_w : (10 * t ^ 4 * S0 ^ 3 * 2 ^ (3 * t) * (t.factorial * t ^ t)) *
          (3 * (d * (2 * 2) + 1) * t ^ 2 * S0 * 2 ^ t) =
        30 * (d * (2 * 2) + 1) * t ^ 6 * S0 ^ 4 * 2 ^ (4 * t) * (t.factorial * t ^ t) := by
      have h24 : 2 ^ (4 * t) = 2 ^ (3 * t) * 2 ^ t := by rw [← pow_add]; congr 1; ring
      rw [h24]; ring
    have hpos_rhs : 1 ≤ (d * (2 * 2) + 1) * t ^ 6 * S0 ^ 4 * 2 ^ (4 * t) * (t.factorial * t ^ t) := by
      have ht6 : 1 ≤ t ^ 6 := Nat.one_le_pow 6 t (by omega)
      have hS4 : 1 ≤ S0 ^ 4 := Nat.one_le_pow 4 S0 hS1
      have h24 : 1 ≤ 2 ^ (4 * t) := Nat.one_le_pow (4 * t) 2 (by omega)
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) ht6) hS4) h24) hfac_pos
    calc depth3WireSize C3
        ≤ 1 + C3Q.size * (2 + (D4.size + t) * 2 ^ t * (t * t) * (d * (2 * 2) + 1)) := hwire
      _ ≤ 1 + 30 * (d * (2 * 2) + 1) * t ^ 6 * S0 ^ 4 * 2 ^ (4 * t) * (t.factorial * t ^ t) := by
          rw [hsimp_w] at hmul_w; omega
      _ ≤ 64 * (d * (2 * 2) + 1) * t ^ 6 * S0 ^ 4 * 2 ^ (4 * t) * (t.factorial * t ^ t) := by
          have h64 : 64 * (d * (2 * 2) + 1) * t ^ 6 * S0 ^ 4 * 2 ^ (4 * t) * (t.factorial * t ^ t) =
              30 * (d * (2 * 2) + 1) * t ^ 6 * S0 ^ 4 * 2 ^ (4 * t) * (t.factorial * t ^ t) +
              34 * ((d * (2 * 2) + 1) * t ^ 6 * S0 ^ 4 * 2 ^ (4 * t) * (t.factorial * t ^ t)) := by
            ring
          omega

/-- **General Non-Multilinear Depth-`Δ` Formula Upper Bound (`CLS '19` Lemma 8):**
over every `[Field F] [CharZero F]`, for every `Δ ≥ 1` and `t ≥ 1`, `immPoly F 2 (t ^ (Δ + 1))`
is computed by a general `(ΣΠ)^Δ Σ` formula `G : GenSPSFormula F ((t ^ (Δ + 1)) * 4) (Δ - 1)` of
size `G.formSize ≤ (8 * t * 2 ^ t) ^ (Δ - 1) * B_gkks(t, t ^ (Δ + 1))`. -/
theorem cls_lemma8_gen_formula_ub (F : Type) [Field F] [CharZero F] {t Δ : Nat}
    (ht : 1 ≤ t) (hΔ : 1 ≤ Δ) :
    let d := t ^ (Δ + 1)
    let B3 := 64 * (d * (2 * 2) + 1) * t ^ 6 * (16 * t * 4 ^ t) ^ 4 * 2 ^ (4 * t) *
      (t.factorial * t ^ t)
    ∃ G : GenSPSFormula F (d * (2 * 2)) (Δ - 1),
      G.eval = immPoly F 2 d ∧
      G.formSize ≤ (8 * t * 2 ^ t) ^ (Δ - 1) * B3 := by
  intro d B3
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Δ ≠ 0)
  have hblk : ∀ (m : Nat) (off : Nat) (hbound : off + t ^ (m + 2) ≤ d) (i j : Fin 2),
      ∃ G : GenSPSFormula F (d * (2 * 2)) m,
        G.eval = immBlockMat F d off (t ^ (m + 2)) hbound i j ∧
        G.formSize ≤ (8 * t * 2 ^ t) ^ m * B3 := by
    intro m; induction m with
    | zero =>
        intro off hbound i j
        have hsq : t ^ 2 = t * t := pow_two t
        obtain ⟨C3, hev, hsz⟩ := cls_claim9_gkks F ht (hsq ▸ hbound) i j
        refine ⟨C3, ?_, by simpa [GenSPSFormula.formSize] using hsz⟩
        simp only [GenSPSFormula.eval, hev]; congr 1; exact hsq.symm
    | succ m ih =>
        intro off hbound i j
        let step := t ^ (m + 2)
        have hstep_eq : t ^ (m + 3) = t * step := by dsimp only [step]; rw [pow_succ']
        have hbound' : off + t * step ≤ d := hstep_eq ▸ hbound
        have hsub : ∀ (r : Fin t) (u w : Fin 2),
            ∃ G : GenSPSFormula F (d * (2 * 2)) m,
              G.eval = immBlockMat F d (off + r.val * step) step (by
                have h1 : r.val * step + step ≤ t * step := by
                  simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right step r.isLt
                omega) u w ∧
              G.formSize ≤ (8 * t * 2 ^ t) ^ m * B3 :=
          fun r u w => ih (off + r.val * step) (by
            have h1 : r.val * step + step ≤ t * step := by
              simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right step r.isLt
            dsimp only [step] at h1 hbound' ⊢; omega) u w
        choose subG hsub_ev hsub_sz using hsub
        let paths : List (Fin (t + 1) → Fin 2) :=
          ((Finset.univ : Finset (Fin (t + 1) → Fin 2)).filter fun π =>
            π 0 = i ∧ π (Fin.last t) = j).toList
        have hpaths_len : paths.length ≤ 2 ^ t := by
          let S : Finset (Fin (t + 1) → Fin 2) :=
            Finset.univ.filter fun π => π 0 = i ∧ π (Fin.last t) = j
          have hcard : S.card ≤ 2 ^ t := by
            let f : (Fin (t + 1) → Fin 2) → (Fin t → Fin 2) := fun π r => π r.succ
            have hinj : Set.InjOn f (S : Set _) := by
              intro p₁ h₁ p₂ h₂ heq
              funext r
              refine Fin.cases ?_ (fun r' => congrFun heq r') r
              exact (Finset.mem_filter.mp h₁).2.1.trans (Finset.mem_filter.mp h₂).2.1.symm
            have h1 := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
            simpa [Fintype.card_pi, Fintype.card_fin] using h1
          rw [Finset.length_toList]; exact hcard
        let G : GenSPSFormula F (d * (2 * 2)) (m + 1) :=
          paths.map fun π => List.ofFn fun r : Fin t => subG r (π r.castSucc) (π r.succ)
        refine ⟨G, ?_, ?_⟩
        · have hmat : immBlockMat F d off (t ^ (m + 3)) hbound =
              immBlockMat F d off (t * step) hbound' := by congr 1
          rw [hmat, immBlockMat_eq_prod_subblocks hbound', list_ofFn_prod_apply]
          simp only [G, GenSPSFormula.eval, List.map_map, Function.comp_def]
          have hsum : (paths.map fun π =>
              ((List.ofFn fun r : Fin t => subG r (π r.castSucc) (π r.succ)).map GenSPSFormula.eval).prod).sum =
              ∑ π ∈ (Finset.univ : Finset (Fin (t + 1) → Fin 2)).filter
                (fun π => π 0 = i ∧ π (Fin.last t) = j),
                ((List.ofFn fun r : Fin t => subG r (π r.castSucc) (π r.succ)).map GenSPSFormula.eval).prod := by
            rw [Finset.sum_eq_multiset_sum]
            dsimp only [paths]
            rw [← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
          rw [hsum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun π _ => ?_
          split_ifs with hπ
          · simp only [List.map_ofFn, List.prod_ofFn]
            exact Finset.prod_congr rfl fun r _ => hsub_ev r (π r.castSucc) (π r.succ)
          · rfl
        · simp only [G, GenSPSFormula.formSize, List.map_map]
          set M := (8 * t * 2 ^ t) ^ m * B3
          have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
          have hB_pos : 1 ≤ M := by
            have h1 : 1 ≤ (8 * t * 2 ^ t) ^ m :=
              Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (by omega) ht) h2t)
            have h2 : 1 ≤ B3 := by
              dsimp only [B3]
              have h4t : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
              have hS1 : 1 ≤ 16 * t * 4 ^ t := Nat.mul_pos (Nat.mul_pos (by omega) ht) h4t
              have h24 : 1 ≤ 2 ^ (4 * t) := Nat.one_le_pow (4 * t) 2 (by omega)
              have hfac : 1 ≤ t.factorial * t ^ t :=
                Nat.mul_pos (Nat.factorial_pos t) (Nat.pow_pos (by omega))
              have h64d : 1 ≤ 64 * (d * (2 * 2) + 1) := by omega
              exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
                h64d (Nat.one_le_pow 6 t (by omega)))
                (Nat.one_le_pow 4 _ hS1)) h24) hfac
            exact Nat.mul_pos h1 h2
          have heach : ∀ π : Fin (t + 1) → Fin 2, 1 + ((List.ofFn fun r : Fin t =>
              subG r (π r.castSucc) (π r.succ)).map GenSPSFormula.formSize).sum ≤ 2 * t * M := by
            intro π
            simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
            have hsum_r : ∑ r : Fin t, (subG r (π r.castSucc) (π r.succ)).formSize ≤ t * M := by
              calc ∑ r : Fin t, (subG r (π r.castSucc) (π r.succ)).formSize
                  ≤ ∑ _r : Fin t, M := Finset.sum_le_sum fun r _ => hsub_sz r _ _
                _ = t * M := by simp
            have htM : 1 ≤ t * M := Nat.mul_pos ht hB_pos
            have h2M : 2 * t * M = t * M + t * M := by ring
            omega
          have hsum_p : ∀ ls : List (Fin (t + 1) → Fin 2),
              (ls.map fun π => 1 + ((List.ofFn fun r : Fin t =>
                subG r (π r.castSucc) (π r.succ)).map GenSPSFormula.formSize).sum).sum ≤
                ls.length * (2 * t * M) := by
            intro ls; induction ls with
            | nil => simp
            | cons a tl ihs =>
                simp only [List.map_cons, List.sum_cons, List.length_cons]
                rw [Nat.succ_mul tl.length]
                have := heach a; omega
          calc 1 + _
              ≤ 1 + paths.length * (2 * t * M) :=
                Nat.add_le_add_left (hsum_p paths) 1
            _ ≤ 1 + 2 ^ t * (2 * t * M) :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ hpaths_len) 1
            _ ≤ (8 * t * 2 ^ t) * M := by
                have hpos : 1 ≤ t * 2 ^ t * M := Nat.mul_pos (Nat.mul_pos ht h2t) hB_pos
                have h8 : (8 * t * 2 ^ t) * M = 2 ^ t * (2 * t * M) + 6 * (t * 2 ^ t * M) := by ring
                omega
            _ = (8 * t * 2 ^ t) ^ (m + 1) * B3 := by dsimp only [M]; rw [pow_succ']; ring
  obtain ⟨G, hev, hsz⟩ := hblk k 0 (by simp [d]) 0 0
  refine ⟨G, ?_, hsz⟩
  rw [hev]; unfold immBlockMat immPoly
  have hlist : (List.ofFn fun r : Fin d =>
      genMat F 2 d ⟨0 + r.val, by have := r.isLt; omega⟩) = List.ofFn (genMat F 2 d) := by
    apply List.ext_getElem <;> simp
  rw [hlist]

/-- **Characteristic-Zero General vs. Multilinear Depth-`Δ` Formula Separation (`CLS '19` Corollary 14):**
over EVERY field `F` of characteristic zero (`[CharZero F]`), for EVERY product depth `Δ ≥ 2` and
EVERY polynomial blowup exponent `K : Nat`, there exists `d_imm ≥ 1` and a general non-multilinear
`(ΣΠ)^Δ Σ` formula `G` computing `immPoly F 2 d_imm` such that EVERY syntactic multilinear
`(ΣΠ)^Δ Σ` formula `Φ` computing `immPoly F 2 d_imm` satisfies `(G.formSize + 2) ^ K < treeFormSize Φ`. -/
theorem cls_cor14_gen_vs_multilin_sep (F : Type) [Field F] [CharZero F] {Δ : Nat}
    (hΔ : 2 ≤ Δ) (K : Nat) :
    ∃ (d_imm : Nat) (G : GenSPSFormula F (d_imm * (2 * 2)) (Δ - 1)),
      1 ≤ d_imm ∧
      G.eval = immPoly F 2 d_imm ∧
      ∀ (Φ : SumMLTree F (d_imm * (2 * 2)) (Δ - 1)),
        Φ.eval = immPoly F 2 d_imm →
        (G.formSize + 2) ^ K < treeFormSize Φ := by
  obtain ⟨E, hE_def⟩ : ∃ E : Nat, E = 20 * (K + 1) * Δ ^ 2 + 20 := ⟨_, rfl⟩
  have hE_ge : 100 ≤ E := by
    have hΔ2 : 4 ≤ Δ ^ 2 := by
      have : 2 ^ 2 ≤ Δ ^ 2 := Nat.pow_le_pow_left hΔ 2
      norm_num at this; exact this
    have hK : Δ ^ 2 ≤ (K + 1) * Δ ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    have h20 : 20 * (K + 1) * Δ ^ 2 = 20 * ((K + 1) * Δ ^ 2) := by ring
    omega
  obtain ⟨N, hN_def⟩ : ∃ N : Nat, N = 2 ^ E := ⟨_, rfl⟩
  have hN_ge : 16384 ≤ N := by
    rw [hN_def]
    have h14 : 16384 = 2 ^ 14 := by norm_num
    rw [h14]; exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨t, ht_def⟩ : ∃ t : Nat, t = N ^ (2 * Δ) := ⟨_, rfl⟩
  have ht_ge16 : 16 ≤ t := by
    have : N ≤ t := by
      rw [ht_def]
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ (2 * Δ) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let d_imm : Nat := t ^ (Δ + 1)
  have hd_pos : 1 ≤ d_imm := Nat.one_le_pow (Δ + 1) t (by omega)
  obtain ⟨G, hG_ev, hG_sz⟩ := cls_lemma8_gen_formula_ub F (t := t) (Δ := Δ) (by omega) (by omega)
  refine ⟨d_imm, G, hd_pos, hG_ev, fun Φ hΦ_ev => ?_⟩
  -- Helper: `16384 * m^2 + 16384 ≤ 2^m` for all `m ≥ 26`
  have hpow2_quad : ∀ m : Nat, 26 ≤ m → 16384 * m ^ 2 + 16384 ≤ 2 ^ m := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction k with
    | zero => norm_num
    | succ k ih =>
        have hstep : 16384 * (26 + (k + 1)) ^ 2 + 16384 ≤ 2 * (16384 * (26 + k) ^ 2 + 16384) := by
          have hdiff : 2 * (16384 * (26 + k) ^ 2 + 16384) =
              16384 * (26 + (k + 1)) ^ 2 + 16384 + (16384 * k ^ 2 + 819200 * k + 10223616) := by
            ring
          omega
        have hpow : 2 ^ (26 + (k + 1)) = 2 * 2 ^ (26 + k) := by rw [← Nat.add_assoc, pow_succ']
        rw [hpow]; omega
  have hN_quad : 16384 * E ^ 2 + 16384 ≤ N := hN_def ▸ hpow2_quad E (by omega)
  have h200_le : 200 * (Δ - 1) ≤ N := by
    have hΔ2 : Δ ≤ Δ ^ 2 := Nat.le_self_pow (by omega) Δ
    have hΔE : Δ ≤ E := by
      have h1 : Δ ^ 2 ≤ (K + 1) * Δ ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 20 * (K + 1) * Δ ^ 2 = 20 * ((K + 1) * Δ ^ 2) := by ring
      omega
    have hEE2 : E ≤ E ^ 2 := Nat.le_self_pow (by omega) E
    omega
  have hd_ge : 200 * (Δ - 1) * 8192 ^ Δ ≤ d_imm := by
    have h1 : 8192 ^ Δ ≤ N ^ Δ := Nat.pow_le_pow_left (by omega) Δ
    have h2 : N * N ^ Δ ≤ t := by
      rw [ht_def]
      have : N * N ^ Δ = N ^ (Δ + 1) := by rw [pow_succ']
      rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : t ≤ d_imm := by
      dsimp only [d_imm]
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ (Δ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc 200 * (Δ - 1) * 8192 ^ Δ ≤ N * N ^ Δ := Nat.mul_le_mul h200_le h1
      _ ≤ t := h2
      _ ≤ d_imm := h3
  have hlb := (cls_cor12_formula_lb hΔ hd_ge Φ hΦ_ev).2.2
  set r := Nat.floor (((Δ - 1 : Nat) : ℝ) *
    (((d_imm : ℝ) / (200 * ((Δ - 1 : Nat) : ℝ))) ^ (1 / (Δ : ℝ))) / 2)
  -- Show `t * N / 2 ≤ r` (since `d_imm / (200*(Δ-1)) ≥ (t * N)^Δ`!)
  have hr_ge : t * N / 2 ≤ r := by
    have hΔ1_r : (1 : ℝ) ≤ ((Δ - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ - 1)
    have h200Δ_pos : (0 : ℝ) < 200 * ((Δ - 1 : Nat) : ℝ) := by linarith
    have hΔ_rpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    have hΔ_rne : (Δ : ℝ) ≠ 0 := ne_of_gt hΔ_rpos
    have hdiv_ge : ((t * N : Nat) : ℝ) ^ Δ ≤ (d_imm : ℝ) / (200 * ((Δ - 1 : Nat) : ℝ)) := by
      rw [le_div_iff₀ h200Δ_pos]
      have hnat : (t * N) ^ Δ * (200 * (Δ - 1)) ≤ d_imm := by
        have hpow_eq : (t * N) ^ Δ * N = N ^ (2 * Δ ^ 2 + Δ + 1) := by
          rw [ht_def, mul_pow, ← pow_mul, ← pow_add, ← pow_succ]
          congr 1; ring
        have hd_eq : d_imm = N ^ (2 * Δ ^ 2 + 2 * Δ) := by
          dsimp only [d_imm]; rw [ht_def, ← pow_mul]; congr 1; ring
        calc (t * N) ^ Δ * (200 * (Δ - 1))
            ≤ (t * N) ^ Δ * N := Nat.mul_le_mul_left _ h200_le
          _ = N ^ (2 * Δ ^ 2 + Δ + 1) := hpow_eq
          _ ≤ N ^ (2 * Δ ^ 2 + 2 * Δ) := Nat.pow_le_pow_right (by omega) (by omega)
          _ = d_imm := hd_eq.symm
      have hr_nat : (((t * N) ^ Δ * (200 * (Δ - 1)) : Nat) : ℝ) ≤ (d_imm : ℝ) := by exact_mod_cast hnat
      push_cast at hr_nat ⊢; linarith
    have hu_ge : ((t * N : Nat) : ℝ) ≤ ((d_imm : ℝ) / (200 * ((Δ - 1 : Nat) : ℝ))) ^ (1 / (Δ : ℝ)) := by
      have htN_nn : (0 : ℝ) ≤ ((t * N : Nat) : ℝ) := Nat.cast_nonneg _
      have hinvΔ_nn : (0 : ℝ) ≤ 1 / (Δ : ℝ) := div_nonneg (by norm_num) (le_of_lt hΔ_rpos)
      calc ((t * N : Nat) : ℝ)
          = ((((t * N : Nat) : ℝ) ^ (Δ : ℝ)) ^ (1 / (Δ : ℝ))) := by
              rw [← Real.rpow_mul htN_nn, mul_one_div_cancel hΔ_rne, Real.rpow_one]
        _ = (((t * N : Nat) : ℝ) ^ Δ) ^ (1 / (Δ : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ ((d_imm : ℝ) / (200 * ((Δ - 1 : Nat) : ℝ))) ^ (1 / (Δ : ℝ)) :=
              Real.rpow_le_rpow (pow_nonneg htN_nn Δ) hdiv_ge hinvΔ_nn
    refine Nat.le_floor ?_
    have hdiv2 : ((t * N / 2 : Nat) : ℝ) ≤ ((t * N : Nat) : ℝ) / 2 := Nat.cast_div_le
    have hmul_u : ((t * N : Nat) : ℝ) ≤ ((Δ - 1 : Nat) : ℝ) *
        (((d_imm : ℝ) / (200 * ((Δ - 1 : Nat) : ℝ))) ^ (1 / (Δ : ℝ))) := by
      calc ((t * N : Nat) : ℝ)
          = 1 * ((t * N : Nat) : ℝ) := (one_mul _).symm
        _ ≤ ((Δ - 1 : Nat) : ℝ) * (((d_imm : ℝ) / (200 * ((Δ - 1 : Nat) : ℝ))) ^ (1 / (Δ : ℝ))) :=
            mul_le_mul hΔ1_r hu_ge (Nat.cast_nonneg _) (by linarith)
    linarith
  -- Upper bound `G.formSize + 2 ≤ t ^ (20 * Δ * t)`!
  have hG_pow : G.formSize + 2 ≤ t ^ (20 * Δ * t) := by
    have h2t_le : 2 ^ t ≤ t ^ t := Nat.pow_le_pow_left (by omega) t
    have h4t_le : 4 ^ t ≤ t ^ t := Nat.pow_le_pow_left (by omega) t
    have hfac_le : t.factorial ≤ t ^ t := Nat.factorial_le_pow t
    have hbase1 : 8 * t * 2 ^ t ≤ t ^ (t + 2) := by
      calc 8 * t * 2 ^ t ≤ t * t * t ^ t := Nat.mul_le_mul (Nat.mul_le_mul_right t (by omega)) h2t_le
        _ = t ^ (t + 2) := by rw [pow_add, pow_two]; ring
    have hpow1 : (8 * t * 2 ^ t) ^ (Δ - 1) ≤ t ^ (Δ * (t + 2)) := by
      have hmul_le : (t + 2) * (Δ - 1) ≤ Δ * (t + 2) := by
        rw [Nat.mul_comm Δ]; exact Nat.mul_le_mul_left (t + 2) (by omega)
      calc (8 * t * 2 ^ t) ^ (Δ - 1)
          ≤ (t ^ (t + 2)) ^ (Δ - 1) := Nat.pow_le_pow_left hbase1 _
        _ = t ^ ((t + 2) * (Δ - 1)) := by rw [← pow_mul]
        _ ≤ t ^ (Δ * (t + 2)) := Nat.pow_le_pow_right (by omega) hmul_le
    have hS0_le : 16 * t * 4 ^ t ≤ t ^ (t + 2) := by
      calc 16 * t * 4 ^ t ≤ t * t * t ^ t := Nat.mul_le_mul (Nat.mul_le_mul_right t (by omega)) h4t_le
        _ = t ^ (t + 2) := by rw [pow_add, pow_two]; ring
    have hd4_le : d_imm * (2 * 2) + 1 ≤ t ^ (Δ + 2) := by
      dsimp only [d_imm]
      have h1 : 1 ≤ t ^ (Δ + 1) := hd_pos
      calc t ^ (Δ + 1) * 4 + 1 ≤ t ^ (Δ + 1) * 5 := by omega
        _ ≤ t ^ (Δ + 1) * t := Nat.mul_le_mul_left _ (by omega)
        _ = t ^ (Δ + 2) := by rw [← pow_succ]
    have h64_le : 64 ≤ t ^ 2 := by
      have h8 : 8 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at h8; exact h8
    have h24t_le : 2 ^ (4 * t) ≤ t ^ (4 * t) := Nat.pow_le_pow_left (by omega) (4 * t)
    have hB3_le : 64 * (d_imm * (2 * 2) + 1) * t ^ 6 * (16 * t * 4 ^ t) ^ 4 * 2 ^ (4 * t) *
          (t.factorial * t ^ t) ≤ t ^ (Δ + 10 * t + 18) := by
      have h1 : 64 * (d_imm * (2 * 2) + 1) ≤ t ^ 2 * t ^ (Δ + 2) := Nat.mul_le_mul h64_le hd4_le
      have h2 : (16 * t * 4 ^ t) ^ 4 ≤ t ^ (4 * (t + 2)) := by
        calc (16 * t * 4 ^ t) ^ 4 ≤ (t ^ (t + 2)) ^ 4 := Nat.pow_le_pow_left hS0_le 4
          _ = t ^ (4 * (t + 2)) := by rw [← pow_mul, mul_comm]
      have h3 : t.factorial * t ^ t ≤ t ^ t * t ^ t := Nat.mul_le_mul_right _ hfac_le
      calc 64 * (d_imm * (2 * 2) + 1) * t ^ 6 * (16 * t * 4 ^ t) ^ 4 * 2 ^ (4 * t) *
              (t.factorial * t ^ t)
          ≤ (t ^ 2 * t ^ (Δ + 2)) * t ^ 6 * t ^ (4 * (t + 2)) * t ^ (4 * t) * (t ^ t * t ^ t) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2) h24t_le) h3
        _ = t ^ (Δ + 10 * t + 18) := by simp only [← pow_add]; congr 1; ring
    have hG_le1 : G.formSize ≤ t ^ (Δ * (t + 2) + (Δ + 10 * t + 18)) := by
      calc G.formSize ≤ (8 * t * 2 ^ t) ^ (Δ - 1) * _ := hG_sz
        _ ≤ t ^ (Δ * (t + 2)) * t ^ (Δ + 10 * t + 18) := Nat.mul_le_mul hpow1 hB3_le
        _ = t ^ (Δ * (t + 2) + (Δ + 10 * t + 18)) := by rw [← pow_add]
    have hexp_le : Δ * (t + 2) + (Δ + 10 * t + 18) + 1 ≤ 20 * Δ * t := by
      have hΔt : 3 * Δ ≤ Δ * t := by
        have := Nat.mul_le_mul_left Δ (by omega : 3 ≤ t); rw [Nat.mul_comm 3]; exact this
      have htΔ : 10 * t ≤ 10 * (Δ * t) := by
        have := Nat.mul_le_mul_right t (by omega : 1 ≤ Δ); omega
      have h19 : 19 ≤ Δ * t := by
        have := Nat.mul_le_mul (by omega : 2 ≤ Δ) (by omega : 16 ≤ t); omega
      have hlhs : Δ * (t + 2) + (Δ + 10 * t + 18) + 1 = Δ * t + 3 * Δ + 10 * t + 19 := by ring
      have hrhs : 20 * Δ * t = 20 * (Δ * t) := by ring
      omega
    have hG_pos : 2 ≤ t ^ (Δ * (t + 2) + (Δ + 10 * t + 18)) := by
      calc 2 ≤ t := by omega
        _ = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ (Δ * (t + 2) + (Δ + 10 * t + 18)) := Nat.pow_le_pow_right (by omega) (by omega)
    calc G.formSize + 2
        ≤ t ^ (Δ * (t + 2) + (Δ + 10 * t + 18)) * 2 := by omega
      _ ≤ t ^ (Δ * (t + 2) + (Δ + 10 * t + 18)) * t := Nat.mul_le_mul_left _ (by omega)
      _ = t ^ (Δ * (t + 2) + (Δ + 10 * t + 18) + 1) := by rw [pow_succ]
      _ ≤ t ^ (20 * Δ * t) := Nat.pow_le_pow_right (by omega) hexp_le
  -- Now compare `(G.formSize + 2)^K ≤ 2 ^ (40 * K * Δ^2 * E * t)` against `exp(r / 2048) / 4 ≤ treeFormSize Φ`!
  have hGK_pow2 : (G.formSize + 2) ^ K ≤ 2 ^ (40 * K * Δ ^ 2 * E * t) := by
    have ht_eq : t = 2 ^ (2 * Δ * E) := by rw [ht_def, hN_def, ← pow_mul]; congr 1; ring
    calc (G.formSize + 2) ^ K
        ≤ (t ^ (20 * Δ * t)) ^ K := Nat.pow_le_pow_left hG_pow K
      _ = t ^ (20 * Δ * t * K) := by rw [← pow_mul]
      _ = 2 ^ (2 * Δ * E * (20 * Δ * t * K)) := by rw [ht_eq, ← pow_mul]
      _ = 2 ^ (40 * K * Δ ^ 2 * E * t) := by congr 1; ring
  have hstrict_real : (((G.formSize + 2) ^ K : Nat) : ℝ) < (treeFormSize Φ : ℝ) := by
    have h2_le_exp : (2 : ℝ) ^ (40 * K * Δ ^ 2 * E * t) ≤ Real.exp ((40 * K * Δ ^ 2 * E * t : Nat) : ℝ) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      calc (2 : ℝ) ^ (40 * K * Δ ^ 2 * E * t)
          ≤ (Real.exp 1) ^ (40 * K * Δ ^ 2 * E * t) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp ((40 * K * Δ ^ 2 * E * t : Nat) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have h4_le_exp : (4 : ℝ) ≤ Real.exp 2 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2e 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_gap : ((40 * K * Δ ^ 2 * E * t : Nat) : ℝ) + 2 < (r : ℝ) / 2048 := by
      have h40 : 40 * K * Δ ^ 2 ≤ 2 * E := by
        have hE2 : 2 * E = 40 * K * Δ ^ 2 + 40 * Δ ^ 2 + 40 := by rw [hE_def]; ring
        omega
      have hmulE : 40 * K * Δ ^ 2 * E ≤ 2 * E ^ 2 := by
        calc 40 * K * Δ ^ 2 * E ≤ (2 * E) * E := Nat.mul_le_mul_right E h40
          _ = 2 * E ^ 2 := by ring
      have hbig : 2048 * (40 * K * Δ ^ 2 * E * t + 2) < t * N / 2 := by
        have h1 : 4096 * (40 * K * Δ ^ 2 * E * t + 2) + 2 ≤ t * N := by
          have h2a : 4096 * (40 * K * Δ ^ 2 * E * t) ≤ 4096 * (2 * E ^ 2 * t) :=
            Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right t hmulE)
          have h2b : 4096 * (2 * E ^ 2 * t) = 8192 * E ^ 2 * t := by ring
          have h2c : 8192 * E ^ 2 * t + 8194 ≤ (16384 * E ^ 2 + 16384) * t := by
            have h16t : 16384 ≤ 16384 * t := Nat.le_mul_of_pos_right 16384 (by omega)
            have hexp : (16384 * E ^ 2 + 16384) * t = 8192 * E ^ 2 * t + 8192 * E ^ 2 * t + 16384 * t := by
              ring
            omega
          have h3 : (16384 * E ^ 2 + 16384) * t ≤ N * t := Nat.mul_le_mul_right t hN_quad
          have hNt : N * t = t * N := Nat.mul_comm N t
          omega
        omega
      have hbig_r : (2048 : ℝ) * (((40 * K * Δ ^ 2 * E * t : Nat) : ℝ) + 2) < (r : ℝ) := by
        have h1 : ((2048 * (40 * K * Δ ^ 2 * E * t + 2) : Nat) : ℝ) < (r : ℝ) := by
          exact_mod_cast lt_of_lt_of_le hbig hr_ge
        push_cast at h1 ⊢; linarith
      linarith
    have hlt_exp : Real.exp ((40 * K * Δ ^ 2 * E * t : Nat) : ℝ) < Real.exp ((r : ℝ) / 2048) / 4 := by
      have h1 : Real.exp (((40 * K * Δ ^ 2 * E * t : Nat) : ℝ) + 2) < Real.exp ((r : ℝ) / 2048) :=
        Real.exp_lt_exp.mpr hexp_gap
      rw [Real.exp_add] at h1
      have h2 : Real.exp ((40 * K * Δ ^ 2 * E * t : Nat) : ℝ) * 4 ≤
          Real.exp ((40 * K * Δ ^ 2 * E * t : Nat) : ℝ) * Real.exp 2 :=
        mul_le_mul_of_nonneg_left h4_le_exp (Real.exp_nonneg _)
      linarith
    have hGK_r : (((G.formSize + 2) ^ K : Nat) : ℝ) ≤ (2 : ℝ) ^ (40 * K * Δ ^ 2 * E * t) := by
      exact_mod_cast hGK_pow2
    linarith
  exact_mod_cast hstrict_real

/-- **Characteristic-2 Polarization Degeneracy Counterexample (`ZMod 2`):**
over `ZMod 2`, `2 = 0` and `(X 0 + X 1)^2 - X 0^2 - X 1^2 = 0` while `X 0 * X 1 ≠ 0`, witnessing
why characteristic-zero (`char ≠ 2`) polarization (`2 x y = (x + y)^2 - x^2 - y^2`) used in
`GKKS '16` / `CLS '19` Corollary 14 requires `char ≠ 2`. -/
theorem cls_char2_polarization_counterexample :
    (2 : ZMod 2) = 0 ∧
    ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 -
      MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 = 0) ∧
    ((MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) ≠ 0) := by
  refine ⟨by decide, ?_, ?_⟩
  · have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
      have : (2 : MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.C (2 : ZMod 2) :=
        (map_ofNat MvPolynomial.C 2).symm
      rw [this, show (2 : ZMod 2) = 0 by decide, map_zero]
    calc (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 -
          MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
        = 2 * (MvPolynomial.X 0 * MvPolynomial.X 1) := by ring
      _ = 0 := by rw [h2, zero_mul]
  · intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ZMod 2))) h0
    simp at hev

end PNP.CLSIMM2LowerBoundsAndSeparation

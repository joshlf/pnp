/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cook85NC1ReducibilityCore
import PNP.Cook85DETEquivalenceWebCore
import PNP.BerkowitzNC2DeterminantCore
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.ZMod.Basic

/-!
# Cook (1985): `DET ⊆ NC²`, Linear-Algebra Equivalence Web, Parallel Taxonomy Chain, and `CVP`

Assembles the main parallel-complexity theorems of Stephen A. Cook (*A taxonomy of problems with
fast parallel algorithms*, *Information and Control* 64(1–3):2–22, 1985,
`doi:10.1016/s0019-9958(85)80041-3`):

1. **Balanced Binary-Tree Matrix Products & Berkowitz Identities (`Section 1`):**
   - Compiles balanced binary-tree iterated products of `L` matrices of dimension `d × d` over
     `ZMod (2 ^ W)` (`emitBalMatProdMod`) using `O(log L · (log d + log W))` depth and polynomial
     size (`emitBalMatProdMod_spec`).
   - Proves padded square multiplication compatibility (`padSquareMat_mul_padSquareMat`) and
     extracts the exact determinant from `PNP.BerkowitzNC2Determinant.berkowitz_charpoly_eq_prod_toeplitz`
     over every commutative ring `[CommRing R]` (`berkowitz_det_eq_prod_entry`).

2. **`INT_DET ∈ NC²` and Cook's `DET ⊆ NC²` Inclusion (`Section 2`):**
   - Instantiates the Samuelson–Berkowitz Toeplitz factorization directly over `ZMod (2 ^ detOutBits n)`
     using `emitBalMatProdMod` to prove `intDetProblem_inNC2 : InNC2 intDetProblem`.
   - Applies downward closure of `NC²` under `≤_{NC¹}` to obtain `cook85_det_in_nc2 : InDET f → InNC2 f`.

3. **`INT_DET ≡_{NC¹} ITMATPROD` and Full `DET` Equivalence Web (`Section 3`):**
   - Reduces `INT_DET ≤_{NC¹} ITMATPROD` (`intDet_nc1Reduces_itMatProd`) in two parallel oracle
     layers via Berkowitz's Toeplitz factorization, completing `itMatProd_nc1Equiv_intDet` and
     packaging Cook's full linear-algebra equivalence web (`cook85_det_equivalence_web`).

4. **Deterministic Logspace (`InL`), Savitch (`STCONN ∈ NC²`), & Parallel Taxonomy (`Section 4`):**
   - Formalizes polynomial-size deterministic branching programs (`LGraph`, `InL`), proves
     `inNC1_subset_inL` via circuit unwinding and series-parallel branching-program compilation,
     proves `inL_subset_inNL`, derives `stconnProblem_inNC2`, and packages Cook's inclusion chain
     `NC¹ ⊆ L ⊆ NL ⊆ DET ⊆ NC² ⊆ NC ⊆ P/poly` (`cook85_parallel_taxonomy_chain`).

5. **Concrete `3 × 3` Matrix Witnesses & `CVP` `P/poly`-Completeness Boundary (`Section 5`):**
   - Verifies explicit `3 × 3` integer matrix witnesses for Cook's block shift-matrix determinant
     identity, Cramer's adjugate identity, and Berkowitz's Toeplitz determinant factorization.
   - Defines the Circuit Value Problem (`cvpProblem`), proves `cvpProblem_inPPoly`, proves
     `inPPoly_nc1Reduces_cvp` for every single-output `f ∈ P/poly`, and establishes the parallel
     boundary equivalence `cvp_in_nc_iff_ppoly_eq_nc`.
-/

namespace PNP.Cook85DETInNC2AndTaxonomy

open scoped BigOperators
open Matrix
open PNP.Cook85NC1Reducibility
open PNP.Cook85DETEquivalenceWeb
open PNP.BerkowitzNC2Determinant

/-! ## Section 1: Balanced Binary-Tree Matrix Products & Berkowitz Identities -/

/-- Exact depth increment of one `d × d` matrix multiplication over `ZMod (2 ^ W)`. -/
def matMulDepth (d W : Nat) : Nat :=
  14 * Nat.log2 W + 22 + 12 * (Nat.log2 d + 1) + 2 * Nat.log2 W + 9

/-- Exact gate-size budget of one `d × d` matrix multiplication over `ZMod (2 ^ W)`. -/
def matMulSize (d W : Nat) : Nat :=
  let S_mul := 1 + W * W + 2 * (Nat.log2 W + 1) * (W * (1 + 15 * W)) +
    (1 + W * (12 + 3 * (Nat.log2 W + 1)))
  let S_add := 2 * (Nat.log2 d + 1) * (d * (1 + 15 * W)) +
    (1 + W * (12 + 3 * (Nat.log2 W + 1)))
  d * (d * (d * S_mul + S_add))

/-- Evaluate a `d × d` matrix of `W`-bit wire vectors in builder `b` on input `x` as a matrix
over `ZMod (2 ^ W)`. -/
def matEval {g : BoolProblem} {inN d W : Nat} (b : NCBuilder g inN) (x : Fin inN → Bool)
    (M : Fin d → Fin d → Fin W → WireRef inN) : Matrix (Fin d) (Fin d) (ZMod (2 ^ W)) :=
  Matrix.of fun r c => bitsToZMod (fun t => b.evalWire x (M r c t))

/-- Matrix evaluation is invariant under builder prefix extension for valid wire matrices. -/
theorem matEval_of_isPrefix {g : BoolProblem} {inN d W D : Nat} {b₁ b₂ : NCBuilder g inN}
    (hp : b₁.IsPrefix b₂) (M : Fin d → Fin d → Fin W → WireRef inN)
    (hM : ∀ i j t, b₁.WireOk D (M i j t)) (x : Fin inN → Bool) :
    matEval b₂ x M = matEval b₁ x M := by
  ext i j; dsimp only [matEval, Matrix.of_apply]
  congr 1; funext t; exact NCBuilder.evalWire_of_isPrefix hp x (hM i j t).1

/-- One pairwise multiplication layer of a balanced binary-tree matrix product over `ZMod (2 ^ W)`. -/
def emitBalMatLayer {g : BoolProblem} {inN d W : Nat} (b : NCBuilder g inN) :
    List (Fin d → Fin d → Fin W → WireRef inN) →
    NCBuilder g inN × List (Fin d → Fin d → Fin W → WireRef inN)
  | [] => (b, [])
  | [M] => (b, [M])
  | M₁ :: M₂ :: rest =>
      let (b1, P) := emitMatMulMod b M₁ M₂
      let (b2, tl) := emitBalMatLayer b1 rest
      (b2, P :: tl)

/-- Specification of `emitBalMatLayer`: halves list length, preserves the ordered matrix product,
and adds one matrix multiplication depth (`matMulDepth d W`). -/
theorem emitBalMatLayer_spec {g : BoolProblem} {inN d W D : Nat} :
    ∀ (ms : List (Fin d → Fin d → Fin W → WireRef inN)) (b : NCBuilder g inN),
      (∀ M ∈ ms, ∀ i j t, b.WireOk D (M i j t)) →
      let res := emitBalMatLayer b ms
      BuildBounds b res.1 (ms.length * matMulSize d W) (D + matMulDepth d W) ∧
      res.2.length ≤ (ms.length + 1) / 2 ∧
      (∀ M ∈ res.2, ∀ i j t, res.1.WireOk (D + matMulDepth d W) (M i j t)) ∧
      ∀ x, (res.2.map (matEval res.1 x)).prod = (ms.map (matEval b x)).prod
  | [], b, _ => by
      dsimp only [emitBalMatLayer]
      exact ⟨BuildBounds.refl b _ (D + matMulDepth d W), (by simp),
        (fun _ h _ _ _ => nomatch h), fun _ => rfl⟩
  | [M], b, hok => by
      dsimp only [emitBalMatLayer]
      refine ⟨BuildBounds.refl b _ (D + matMulDepth d W), by simp, fun N hN i j t => ?_,
        fun _ => rfl⟩
      rcases List.mem_singleton.mp hN with rfl
      exact (hok _ List.mem_cons_self i j t).mono (NCBuilder.IsPrefix.refl b) (Nat.le_add_right _ _)
  | M₁ :: M₂ :: rest, b, hok => by
      dsimp only [emitBalMatLayer]
      have h1 := emitMatMulMod_spec b M₁ M₂ (hok M₁ List.mem_cons_self)
        (hok M₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      set b1 := (emitMatMulMod b M₁ M₂).1; set P := (emitMatMulMod b M₁ M₂).2
      have hrestOk : ∀ M ∈ rest, ∀ i j t, b1.WireOk D (M i j t) := fun M hM i j t =>
        (hok M (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hM)) i j t).mono h1.1.pref (le_refl D)
      have h2 := emitBalMatLayer_spec rest b1 hrestOk
      set b2 := (emitBalMatLayer b1 rest).1; set tl := (emitBalMatLayer b1 rest).2
      have htot : BuildBounds b b2 ((M₁ :: M₂ :: rest).length * matMulSize d W) (D + matMulDepth d W) :=
        (h1.1.trans h2.1).mono
          (by simp only [List.length_cons]; change matMulSize d W + rest.length * matMulSize d W ≤ _; nlinarith)
          (by dsimp only [matMulDepth]; omega)
      refine ⟨htot, ?_, fun N hN i j t => ?_, fun x => ?_⟩
      · have htl := h2.2.1; change (P :: tl).length ≤ _
        simp only [List.length_cons] at *; dsimp only [tl]; omega
      · rcases List.mem_cons.mp hN with rfl | htl
        · exact (h1.2.1 i j t).mono h2.1.pref (by dsimp only [matMulDepth]; omega)
        · exact h2.2.2.1 N htl i j t
      · simp only [List.map_cons, List.prod_cons]
        rw [matEval_of_isPrefix h2.1.pref P h1.2.1 x, h2.2.2.2 x]
        have hP : matEval b1 x P = matEval b x M₁ * matEval b x M₂ := by
          ext i j; exact h1.2.2 x i j
        have hrestEq : rest.map (matEval b1 x) = rest.map (matEval b x) :=
          List.map_congr_left fun M hM => matEval_of_isPrefix h1.1.pref M
            (hok M (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hM))) x
        rw [hP, hrestEq, Matrix.mul_assoc]

/-- Iterate `emitBalMatLayer` for `fuel` rounds. -/
def emitBalMatLoop {g : BoolProblem} {inN d W : Nat} :
    Nat → NCBuilder g inN → List (Fin d → Fin d → Fin W → WireRef inN) →
    NCBuilder g inN × List (Fin d → Fin d → Fin W → WireRef inN)
  | 0, b, ms => (b, ms)
  | fuel + 1, b, ms =>
      let (b1, ms1) := emitBalMatLayer b ms
      emitBalMatLoop fuel b1 ms1

/-- Specification of `emitBalMatLoop`: after `fuel` rounds with `ms.length ≤ 2 ^ fuel`, the output
list has length `≤ 1`, preserves the product, and has depth `D + fuel * matMulDepth d W`. -/
theorem emitBalMatLoop_spec {g : BoolProblem} {inN d W : Nat} :
    ∀ (fuel D : Nat) (b : NCBuilder g inN) (ms : List (Fin d → Fin d → Fin W → WireRef inN)),
      (∀ M ∈ ms, ∀ i j t, b.WireOk D (M i j t)) →
      let res := emitBalMatLoop fuel b ms
      BuildBounds b res.1 (fuel * ms.length * matMulSize d W) (D + fuel * matMulDepth d W) ∧
      (ms.length ≤ 2 ^ fuel → res.2.length ≤ 1) ∧
      (∀ M ∈ res.2, ∀ i j t, res.1.WireOk (D + fuel * matMulDepth d W) (M i j t)) ∧
      ∀ x, (res.2.map (matEval res.1 x)).prod = (ms.map (matEval b x)).prod
  | 0, D, b, ms, hok => by
      dsimp only [emitBalMatLoop]
      exact ⟨BuildBounds.refl b _ _, fun h => by simpa using h, by simpa using hok, fun _ => rfl⟩
  | fuel + 1, D, b, ms, hok => by
      dsimp only [emitBalMatLoop]
      have h1 := emitBalMatLayer_spec (D := D) ms b hok
      set b1 := (emitBalMatLayer b ms).1; set ms1 := (emitBalMatLayer b ms).2
      have h2 := emitBalMatLoop_spec fuel (D + matMulDepth d W) b1 ms1 h1.2.2.1
      have hlenLe : ms1.length ≤ ms.length := by have h1l := h1.2.1; dsimp only [ms1]; omega
      have hSzLe : ms.length * matMulSize d W + fuel * ms1.length * matMulSize d W ≤
          (fuel + 1) * ms.length * matMulSize d W := by
        have h1' : fuel * ms1.length ≤ fuel * ms.length := Nat.mul_le_mul_left fuel hlenLe
        have h2' := Nat.mul_le_mul_right (matMulSize d W) h1'
        have hr : (fuel + 1) * ms.length * matMulSize d W =
            ms.length * matMulSize d W + fuel * ms.length * matMulSize d W := by ring
        linarith
      have hDLe : D + matMulDepth d W + fuel * matMulDepth d W = D + (fuel + 1) * matMulDepth d W := by
        ring
      have htot : BuildBounds b (emitBalMatLoop fuel b1 ms1).1
          ((fuel + 1) * ms.length * matMulSize d W) (D + (fuel + 1) * matMulDepth d W) :=
        (h1.1.trans h2.1).mono hSzLe (by omega)
      refine ⟨htot, fun hpow => ?_, fun M hM i j t => ?_, fun x => ?_⟩
      · apply h2.2.1
        have hpow2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; ring
        have h1l := h1.2.1; dsimp only [ms1]; omega
      · exact (h2.2.2.1 M hM i j t).mono (NCBuilder.IsPrefix.refl _) (le_of_eq hDLe)
      · rw [h2.2.2.2 x, h1.2.2.2 x]

/-- Unit-LSB `W`-bit vector represents `1 : ZMod (2 ^ W)` for every bit width `W` (including `W = 0`). -/
theorem bitsToZMod_unitLSB (W : Nat) :
    bitsToZMod (fun t : Fin W => decide (t.val = 0)) = (1 : ZMod (2 ^ W)) := by
  cases W with
  | zero =>
      have : Subsingleton (ZMod (2 ^ 0)) := by rw [Nat.pow_zero]; infer_instance
      exact Subsingleton.elim _ _
  | succ W' =>
      dsimp only [bitsToZMod, bitsToNat]
      have htail : (fun i : Fin W' => decide (i.succ.val = 0)) = fun _ => false := by
        funext i; simp
      rw [htail, bitsToNat_false]; simp

/-- **Balanced Binary-Tree Iterated Matrix Product (`emitBalMatProdMod`):**
Multiplies a list `ms` of `d × d` matrices over `ZMod (2 ^ W)` in depth
`O(log (|ms| + 2) · (log d + log W))` and polynomial size. -/
def emitBalMatProdMod {g : BoolProblem} {inN d W : Nat} (b : NCBuilder g inN)
    (ms : List (Fin d → Fin d → Fin W → WireRef inN)) :
    NCBuilder g inN × (Fin d → Fin d → Fin W → WireRef inN) :=
  let (b0, wF) := b.emitConst false
  let (b1, wT) := b0.emitConst true
  let (b2, msOut) := emitBalMatLoop (Nat.log2 ms.length + 1) b1 ms
  match msOut with
  | M :: _ => (b2, M)
  | [] => (b2, fun i j t => if i = j then (if t.val = 0 then wT else wF) else wF)

/-- Specification of `emitBalMatProdMod`. -/
theorem emitBalMatProdMod_spec {g : BoolProblem} {inN d W D : Nat} (b : NCBuilder g inN)
    (ms : List (Fin d → Fin d → Fin W → WireRef inN))
    (hok : ∀ M ∈ ms, ∀ i j t, b.WireOk D (M i j t)) :
    let res := emitBalMatProdMod b ms
    let D_out := D + (Nat.log2 ms.length + 1) * matMulDepth d W
    BuildBounds b res.1 (2 + (Nat.log2 ms.length + 1) * ms.length * matMulSize d W) D_out ∧
    (∀ i j t, res.1.WireOk D_out (res.2 i j t)) ∧
    ∀ x, matEval res.1 x res.2 = (ms.map (matEval b x)).prod := by
  dsimp only [emitBalMatProdMod]
  have h0 := b.emitConst_spec false D
  set b0 := (b.emitConst false).1; set wF := (b.emitConst false).2
  have h1 := b0.emitConst_spec true D
  set b1 := (b0.emitConst true).1; set wT := (b0.emitConst true).2
  have hp01 : b.IsPrefix b1 := h0.1.pref.trans h1.1.pref
  have hok1 : ∀ M ∈ ms, ∀ i j t, b1.WireOk D (M i j t) := fun M hM i j t =>
    (hok M hM i j t).mono hp01 (le_refl D)
  have h2 := emitBalMatLoop_spec (Nat.log2 ms.length + 1) D b1 ms hok1
  set b2 := (emitBalMatLoop (Nat.log2 ms.length + 1) b1 ms).1
  have hlen1 : (emitBalMatLoop (Nat.log2 ms.length + 1) b1 ms).2.length ≤ 1 :=
    h2.2.1 (Nat.le_of_lt (lt_two_pow_log2_succ ms.length))
  have htot : BuildBounds b b2 (2 + (Nat.log2 ms.length + 1) * ms.length * matMulSize d W)
      (D + (Nat.log2 ms.length + 1) * matMulDepth d W) :=
    ((h0.1.trans h1.1).trans h2.1).mono (by omega) (by omega)
  have hmsEq : ∀ x, ms.map (matEval b1 x) = ms.map (matEval b x) := fun x =>
    List.map_congr_left fun M hM => matEval_of_isPrefix hp01 M (hok M hM) x
  rcases hmsOut : (emitBalMatLoop (Nat.log2 ms.length + 1) b1 ms).2 with _ | ⟨M, tl⟩
  · refine ⟨htot, fun i j t => ?_, fun x => ?_⟩
    · dsimp only; split_ifs
      · exact h1.2.1.mono h2.1.pref (Nat.le_add_right _ _)
      · exact h0.2.1.mono (h1.1.pref.trans h2.1.pref) (Nat.le_add_right _ _)
      · exact h0.2.1.mono (h1.1.pref.trans h2.1.pref) (Nat.le_add_right _ _)
    · have hprod := h2.2.2.2 x; rw [hmsOut, hmsEq x] at hprod
      simp only [List.map_nil, List.prod_nil] at hprod
      rw [← hprod]; ext i j; dsimp only [matEval, Matrix.of_apply, Matrix.one_apply]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        have heq : (fun t : Fin W => b2.evalWire x (if t.val = 0 then wT else wF)) =
            fun t : Fin W => decide (t.val = 0) := by
          funext t; by_cases ht : t.val = 0
          · simp only [ht, ↓reduceIte, decide_true]
            exact (NCBuilder.evalWire_of_isPrefix h2.1.pref x h1.2.1.1).trans (h1.2.2 x)
          · simp only [ht, ↓reduceIte, decide_false]
            exact (NCBuilder.evalWire_of_isPrefix (h1.1.pref.trans h2.1.pref) x h0.2.1.1).trans (h0.2.2 x)
        rw [heq, bitsToZMod_unitLSB]
      · simp only [hij, ↓reduceIte]
        have heq : (fun _ : Fin W => b2.evalWire x wF) = fun _ : Fin W => false := by
          funext _; exact (NCBuilder.evalWire_of_isPrefix (h1.1.pref.trans h2.1.pref) x h0.2.1.1).trans (h0.2.2 x)
        rw [heq]; dsimp only [bitsToZMod]; rw [bitsToNat_false, Nat.cast_zero]
  · have htlNil : tl = [] := by rw [hmsOut] at hlen1; cases tl with | nil => rfl | cons _ _ => simp at hlen1
    subst htlNil
    refine ⟨htot, h2.2.2.1 M (by rw [hmsOut]; exact List.mem_cons_self), fun x => ?_⟩
    have hprod := h2.2.2.2 x; rw [hmsOut, hmsEq x] at hprod
    simpa using hprod

/-- Padded square matrix multiplication commutes with `padSquareMat` whenever the inner dimension
fits in `D`. -/
theorem padSquareMat_mul_padSquareMat {R : Type} [CommRing R] {D r c s : Nat}
    (hc : c ≤ D) (A : Matrix (Fin r) (Fin c) R) (B : Matrix (Fin c) (Fin s) R) :
    padSquareMat D A * padSquareMat D B = padSquareMat D (A * B) := by
  ext i j; simp only [Matrix.mul_apply, padSquareMat, Matrix.of_apply]
  by_cases hi : i.val < r
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.val < s
    · simp only [hj, ↓reduceDIte]
      let f : Nat → R := fun k =>
        (if hk : k < c then A ⟨i.val, hi⟩ ⟨k, hk⟩ else 0) *
        (if hk : k < c then B ⟨k, hk⟩ ⟨j.val, hj⟩ else 0)
      rw [show (∑ x : Fin D, (if hk : x.val < c then A ⟨i.val, hi⟩ ⟨x.val, hk⟩ else 0) *
            (if hk : x.val < c then B ⟨x.val, hk⟩ ⟨j.val, hj⟩ else 0)) =
          ∑ k ∈ Finset.range D, f k from Fin.sum_univ_eq_sum_range f D]
      have htrunc : ∑ k ∈ Finset.range D, f k = ∑ k ∈ Finset.range c, f k := by
        symm; refine Finset.sum_subset (Finset.range_mono hc) fun k _ hnot => ?_
        have hkc : ¬ (k < c) := fun h => hnot (Finset.mem_range.mpr h)
        dsimp only [f]; simp only [hkc, ↓reduceDIte, zero_mul]
      rw [htrunc, ← Fin.sum_univ_eq_sum_range f c]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f]; simp only [x.isLt, ↓reduceDIte]
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun x _ => ?_; split_ifs <;> simp
  · simp only [hi, ↓reduceDIte, zero_mul, Finset.sum_const_zero]

/-- Positive powers of a padded square matrix equal the padded power of the inner matrix. -/
theorem padSquareMat_pow_succ {R : Type} [CommRing R] {D m : Nat} (hm : m ≤ D)
    (M : Matrix (Fin m) (Fin m) R) :
    ∀ k : Nat, padSquareMat D M ^ (k + 1) = padSquareMat D (M ^ (k + 1))
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ (padSquareMat D M), pow_succ M, padSquareMat_pow_succ hm M k,
        padSquareMat_mul_padSquareMat hm]

/-- **Berkowitz Quadratic Form via Uniform `D × D` Matrix Product (`berkQuad_eq_padProd`):**
For any `(m + 1) × (m + 1)` matrix `B` over `[CommRing R]` with `m ≤ D` and `1 ≤ D`, and every
exponent `k : Nat`, the scalar `(berkRow B * (berkMinor B) ^ k * berkCol B) 0 0` equals the `(0, 0)`
entry of the `D × D` list product `[padSquareMat D (berkRow B)] ++ replicate k (padSquareMat D (berkMinor B))
++ [padSquareMat D (berkCol B)]`. -/
theorem berkQuad_eq_padProd {R : Type} [CommRing R] {D m : Nat} (hD : 1 ≤ D) (hm : m ≤ D)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (k : Nat) :
    (berkRow B * (berkMinor B) ^ k * berkCol B) 0 0 =
      (([padSquareMat D (berkRow B)] ++ List.replicate k (padSquareMat D (berkMinor B)) ++
        [padSquareMat D (berkCol B)]).prod) ⟨0, hD⟩ ⟨0, hD⟩ := by
  simp only [List.prod_append, List.prod_singleton, List.prod_replicate]
  cases k with
  | zero =>
      simp only [pow_zero, Matrix.mul_one, padSquareMat_mul_padSquareMat hm]
      simp [padSquareMat]
  | succ k' =>
      rw [padSquareMat_pow_succ hm, padSquareMat_mul_padSquareMat hm,
        padSquareMat_mul_padSquareMat hm]
      simp [padSquareMat]

/-- **Berkowitz Determinant Extraction (`berkowitz_det_eq_prod_entry`):**
Over every commutative ring `[CommRing R]`, `A.det` equals `(-1)^n` times entry `(Fin.last n, 0)`
of the product of the `n` padded `(n + 1) × (n + 1)` Berkowitz Toeplitz matrices. -/
theorem berkowitz_det_eq_prod_entry {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) :
    A.det = (-1 : R) ^ n *
      ((List.finRange n).map (berkowitzPaddedToeplitz A)).prod (Fin.last n) 0 := by
  have h1 := sign_mul_charpolyCoeffsVec_last A
  rw [(berkowitz_charpoly_eq_prod_toeplitz A).2] at h1
  rw [← h1]; congr 1
  rw [Matrix.mul_apply, Fintype.sum_eq_single (0 : Fin (n + 1))]
  · simp [berkUnitVec]
  · intro j hj; simp [berkUnitVec, hj]

/-! ## Section 2: `INT_DET ∈ NC²` and Cook's `DET ⊆ NC²` Inclusion -/

private theorem flat3_lt {N : Nat} (i j b : Fin N) :
    (i.val * N + j.val) * N + b.val < N * N * N := by
  have hi := i.isLt; have hj := j.isLt; have hb := b.isLt
  have h1 : i.val * N + j.val < N * N := by nlinarith
  nlinarith

private theorem flat3_div_mod {N : Nat} (i j b : Fin N) :
    (((i.val * N + j.val) * N + b.val) / N = i.val * N + j.val) ∧
    (((i.val * N + j.val) * N + b.val) % N = b.val) ∧
    ((i.val * N + j.val) / N = i.val) ∧ ((i.val * N + j.val) % N = j.val) := by
  have hN : 0 < N := by have := i.isLt; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  · rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  · rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private def signExtWire (n W : Nat) (hn : n ≠ 0) (r c : Fin n) (t : Fin W) :
    WireRef (n * n * n) :=
  let bIdx := if t.val < n then t.val else n - 1
  .inp ⟨(r.val * n + c.val) * n + bIdx, by
    have _ := hn; have hr := r.isLt; have hc := c.isLt
    have h1 : r.val * n + c.val < n * n := by nlinarith
    have hb : bIdx < n := by dsimp only [bIdx]; split_ifs <;> omega
    nlinarith⟩

private theorem eval_signExtWire {g : BoolProblem} {n W : Nat} (hn : n ≠ 0) (hW : n ≤ W)
    (b : NCBuilder g (n * n * n)) (x : Fin (n * n * n) → Bool) (r c : Fin n) :
    bitsToZMod (fun t : Fin W => b.evalWire x (signExtWire n W hn r c t)) =
      ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W)) := by
  have hse : (fun t : Fin W => b.evalWire x (signExtWire n W hn r c t)) =
      signExtBool W (fun k : Fin n => x ⟨(r.val * n + c.val) * n + k.val, flat3_lt r c k⟩) := by
    funext t; dsimp only [signExtWire, signExtBool]; simp only [hn, ↓reduceDIte]; split_ifs <;> rfl
  rw [hse, ← intCast_bitsToInt, bitsToInt_signExtBool (by omega) hW]; rfl

private def berkRowWires (n W : Nat) (hn : n ≠ 0) (wF : WireRef (n * n * n)) (t : Fin n) :
    Fin n → Fin n → Fin W → WireRef (n * n * n) := fun i j b =>
  if i.val = 0 then
    if hj : t.val + 1 + j.val < n then signExtWire n W hn t ⟨t.val + 1 + j.val, hj⟩ b else wF
  else wF

private def berkColWires (n W : Nat) (hn : n ≠ 0) (wF : WireRef (n * n * n)) (t : Fin n) :
    Fin n → Fin n → Fin W → WireRef (n * n * n) := fun i j b =>
  if j.val = 0 then
    if hi : t.val + 1 + i.val < n then signExtWire n W hn ⟨t.val + 1 + i.val, hi⟩ t b else wF
  else wF

private def berkMinorWires (n W : Nat) (hn : n ≠ 0) (wF : WireRef (n * n * n)) (t : Fin n) :
    Fin n → Fin n → Fin W → WireRef (n * n * n) := fun i j b =>
  if hi : t.val + 1 + i.val < n then
    if hj : t.val + 1 + j.val < n then
      signExtWire n W hn ⟨t.val + 1 + i.val, hi⟩ ⟨t.val + 1 + j.val, hj⟩ b
    else wF
  else wF

private def berkNC2Stage1 (n : Nat) (hn : n ≠ 0) :
    NCBuilder emptyOracle (n * n * n) × WireRef (n * n * n) × WireRef (n * n * n) ×
    (Fin n → Fin (detOutBits n) → WireRef (n * n * n)) ×
    (Fin n → Fin n → Fin (detOutBits n) → WireRef (n * n * n)) :=
  let W := detOutBits n
  let r0 := (NCBuilder.empty emptyOracle (n * n * n)).emitConst false
  let r1 := r0.1.emitConst true
  let r2 := emitFinMap r1.1 fun t bt => emitNegMod bt (signExtWire n W hn t t)
  let r3 := emitFinMap r2.1 fun t bt => emitFinMap bt fun k bk =>
    let ms := [berkRowWires n W hn r0.2 t] ++
      List.replicate k.val (berkMinorWires n W hn r0.2 t) ++ [berkColWires n W hn r0.2 t]
    let p := emitBalMatProdMod bk ms
    emitNegMod p.1 (p.2 ⟨0, by omega⟩ ⟨0, by omega⟩)
  (r3.1, r0.2, r1.2, r2.2, r3.2)

private theorem berkNC2Stage1_spec {n : Nat} (hn : n ≠ 0) :
    let W := detOutBits n
    let st := berkNC2Stage1 n hn
    let b3 := st.1; let wF := st.2.1; let wT := st.2.2.1
    let negD := st.2.2.2.1; let negQ := st.2.2.2.2
    let D_s1 := (Nat.log2 (n + 1) + 1) * matMulDepth n W + 2 * Nat.log2 W + 10
    let S_neg := 3 + W * (13 + 3 * (Nat.log2 W + 1))
    let S_quad := 2 + (Nat.log2 (n + 1) + 1) * (n + 1) * matMulSize n W + S_neg
    BuildBounds (NCBuilder.empty emptyOracle (n * n * n)) b3
      (2 + n * S_neg + n * (n * S_quad)) D_s1 ∧
    b3.WireOk D_s1 wF ∧ b3.WireOk D_s1 wT ∧
    (∀ x, b3.evalWire x wF = false) ∧ (∀ x, b3.evalWire x wT = true) ∧
    (∀ t b, b3.WireOk D_s1 (negD t b)) ∧
    (∀ t k b, b3.WireOk D_s1 (negQ t k b)) ∧
    (∀ x t, bitsToZMod (fun b => b3.evalWire x (negD t b)) =
      -(((decodeIntMat n n x t t : ℤ) : ZMod (2 ^ W)))) ∧
    ∀ x (t k : Fin n),
      let Amod : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) :=
        Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))
      bitsToZMod (fun b => b3.evalWire x (negQ t k b)) =
        -(berkRow (berkTrailingSubmat Amod t) *
          (berkMinor (berkTrailingSubmat Amod t)) ^ k.val *
          berkCol (berkTrailingSubmat Amod t)) 0 0 := by
  dsimp only [berkNC2Stage1]
  set W := detOutBits n
  have hWge : n ≤ W := by
    have := Nat.le_mul_self n; dsimp only [W, detOutBits]; nlinarith
  have h0 := (NCBuilder.empty emptyOracle (n * n * n)).emitConst_spec false 0
  set b0 := ((NCBuilder.empty emptyOracle (n * n * n)).emitConst false).1
  set wF := ((NCBuilder.empty emptyOracle (n * n * n)).emitConst false).2
  have h1 := b0.emitConst_spec true 0
  set b1 := (b0.emitConst true).1; set wT := (b0.emitConst true).2
  set S_neg := 3 + W * (13 + 3 * (Nat.log2 W + 1))
  set D_neg := 0 + 2 * Nat.log2 W + 10
  have h2 := emitFinMap_spec b1 (fun t bt => emitNegMod bt (signExtWire n W hn t t))
    (fun b' t w => (∀ b, b'.WireOk D_neg (w b)) ∧
      ∀ x, bitsToZMod (fun b => b'.evalWire x (w b)) =
        -(((decodeIntMat n n x t t : ℤ) : ZMod (2 ^ W))))
    (fun hp t w h => ⟨fun b => (h.1 b).mono hp (le_refl _), fun x => by
      rw [show (fun b => _) = (fun b => _) from funext fun b => NCBuilder.evalWire_of_isPrefix hp x (h.1 b).1]
      exact h.2 x⟩)
    S_neg D_neg (fun t bt _ => by
      have hne := emitNegMod_spec bt (signExtWire n W hn t t) (D := 0) (fun _ => bt.wireOk_inp 0 _)
      refine ⟨hne.1, hne.2.1, fun x => ?_⟩
      rw [hne.2.2 x, eval_signExtWire hn hWge bt x t t])
  set b2 := (emitFinMap b1 fun t bt => emitNegMod bt (signExtWire n W hn t t)).1
  set negD := (emitFinMap b1 fun t bt => emitNegMod bt (signExtWire n W hn t t)).2
  set D_s1 := (Nat.log2 (n + 1) + 1) * matMulDepth n W + 2 * Nat.log2 W + 10
  set S_quad := 2 + (Nat.log2 (n + 1) + 1) * (n + 1) * matMulSize n W + S_neg
  have h3 := emitFinMap_spec b2
    (fun t bt => emitFinMap bt fun k bk =>
      let ms := [berkRowWires n W hn wF t] ++
        List.replicate k.val (berkMinorWires n W hn wF t) ++ [berkColWires n W hn wF t]
      let p := emitBalMatProdMod bk ms
      emitNegMod p.1 (p.2 ⟨0, by omega⟩ ⟨0, by omega⟩))
    (fun b' t row => ∀ k : Fin n, (∀ b, b'.WireOk D_s1 (row k b)) ∧
      ∀ x, let Amod : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) :=
            Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))
          bitsToZMod (fun b => b'.evalWire x (row k b)) =
            -(berkRow (berkTrailingSubmat Amod t) *
              (berkMinor (berkTrailingSubmat Amod t)) ^ k.val *
              berkCol (berkTrailingSubmat Amod t)) 0 0)
    (fun hp t row h k => ⟨fun b => ((h k).1 b).mono hp (le_refl _), fun x => by
      rw [show (fun b => _) = (fun b => _) from funext fun b => NCBuilder.evalWire_of_isPrefix hp x ((h k).1 b).1]
      exact (h k).2 x⟩)
    (n * S_quad) D_s1 (fun t bt hp1 => by
      have hc := emitFinMap_spec bt (fun (k : Fin n) bk =>
        let ms := [berkRowWires n W hn wF t] ++
          List.replicate k.val (berkMinorWires n W hn wF t) ++ [berkColWires n W hn wF t]
        let p := emitBalMatProdMod bk ms
        emitNegMod p.1 (p.2 ⟨0, by omega⟩ ⟨0, by omega⟩))
        (fun b' k w => (∀ b, b'.WireOk D_s1 (w b)) ∧
          ∀ x, let Amod : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) :=
                Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))
              bitsToZMod (fun b => b'.evalWire x (w b)) =
                -(berkRow (berkTrailingSubmat Amod t) *
                  (berkMinor (berkTrailingSubmat Amod t)) ^ k.val *
                  berkCol (berkTrailingSubmat Amod t)) 0 0)
        (fun hp k w h => ⟨fun b => (h.1 b).mono hp (le_refl _), fun x => by
          rw [show (fun b => _) = (fun b => _) from funext fun b => NCBuilder.evalWire_of_isPrefix hp x (h.1 b).1]
          exact h.2 x⟩)
        S_quad D_s1 (fun k bk hp2 => by
          let ms := [berkRowWires n W hn wF t] ++
            List.replicate k.val (berkMinorWires n W hn wF t) ++ [berkColWires n W hn wF t]
          have hlenMs : ms.length = k.val + 2 := by simp [ms]
          have hlenLe : ms.length ≤ n + 1 := by have := k.isLt; omega
          have hlogLe : Nat.log2 ms.length ≤ Nat.log2 (n + 1) := nat_log2_mono hlenLe
          have hwFbk : bk.WireOk 0 wF :=
            h0.2.1.mono (((h1.1.pref.trans h2.1.pref).trans hp1).trans hp2) (le_refl 0)
          have heFbk : ∀ x, bk.evalWire x wF = false := fun x =>
            (NCBuilder.evalWire_of_isPrefix (((h1.1.pref.trans h2.1.pref).trans hp1).trans hp2)
              x h0.2.1.1).trans (h0.2.2 x)
          have hmsOk : ∀ M ∈ ms, ∀ i j b, bk.WireOk 0 (M i j b) := fun M hM i j b => by
            simp only [ms, List.mem_append, List.mem_singleton, List.mem_replicate] at hM
            rcases hM with (rfl | ⟨_, rfl⟩) | rfl
            · dsimp only [berkRowWires]; split_ifs
              · exact bk.wireOk_inp 0 _
              · exact hwFbk
              · exact hwFbk
            · dsimp only [berkMinorWires]; split_ifs
              · exact bk.wireOk_inp 0 _
              · exact hwFbk
              · exact hwFbk
            · dsimp only [berkColWires]; split_ifs
              · exact bk.wireOk_inp 0 _
              · exact hwFbk
              · exact hwFbk
          have hp := emitBalMatProdMod_spec bk ms hmsOk
          have hne := emitNegMod_spec (emitBalMatProdMod bk ms).1
            ((emitBalMatProdMod bk ms).2 ⟨0, by omega⟩ ⟨0, by omega⟩) (hp.2.1 ⟨0, by omega⟩ ⟨0, by omega⟩)
          have hSmono : 2 + (Nat.log2 ms.length + 1) * ms.length * matMulSize n W + S_neg ≤ S_quad := by
            have hA : (Nat.log2 ms.length + 1) * ms.length ≤ (Nat.log2 (n + 1) + 1) * (n + 1) :=
              Nat.mul_le_mul (Nat.succ_le_succ hlogLe) hlenLe
            have hB := Nat.mul_le_mul_right (matMulSize n W) hA
            dsimp only [S_quad]; omega
          have hDmono : 0 + (Nat.log2 ms.length + 1) * matMulDepth n W + 2 * Nat.log2 W + 10 ≤ D_s1 := by
            have hA : (Nat.log2 ms.length + 1) * matMulDepth n W ≤
                (Nat.log2 (n + 1) + 1) * matMulDepth n W :=
              Nat.mul_le_mul_right (matMulDepth n W) (by omega)
            dsimp only [D_s1]; omega
          refine ⟨(hp.1.trans hne.1).mono hSmono (by omega), fun b => (hne.2.1 b).mono (NCBuilder.IsPrefix.refl _)
            hDmono, fun x => ?_⟩
          set Amod : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) :=
            Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))
          rw [hne.2.2 x]
          have h00 : bitsToZMod (fun b => (emitBalMatProdMod bk ms).1.evalWire x
              ((emitBalMatProdMod bk ms).2 ⟨0, by omega⟩ ⟨0, by omega⟩ b)) =
              (ms.map (matEval bk x)).prod ⟨0, by omega⟩ ⟨0, by omega⟩ := by
            have hpe := congrArg (fun M => M ⟨0, by omega⟩ ⟨0, by omega⟩) (hp.2.2 x)
            exact hpe
          change -bitsToZMod _ = -(berkRow (berkTrailingSubmat Amod t) *
            (berkMinor (berkTrailingSubmat Amod t)) ^ k.val * berkCol (berkTrailingSubmat Amod t)) 0 0
          rw [h00, berkQuad_eq_padProd (by omega : 1 ≤ n) (by omega : n - 1 - t.val ≤ n)
            (berkTrailingSubmat Amod t) k.val]
          congr 1; apply congrArg (fun l : List (Matrix (Fin n) (Fin n) (ZMod (2 ^ W))) =>
            l.prod ⟨0, by omega⟩ ⟨0, by omega⟩)
          dsimp only [ms]; simp only [List.map_append, List.map_singleton, List.map_replicate]
          have hz0 : bitsToZMod (fun _ : Fin W => false) = (0 : ZMod (2 ^ W)) := by
            dsimp only [bitsToZMod]; rw [bitsToNat_false, Nat.cast_zero]
          have hRow : matEval bk x (berkRowWires n W hn wF t) =
              padSquareMat n (berkRow (berkTrailingSubmat Amod t)) := by
            ext i j; dsimp only [matEval, berkRowWires, padSquareMat, berkRow, berkTrailingSubmat,
              Amod, Matrix.of_apply]
            by_cases hi0 : i.val = 0
            · simp only [hi0, Nat.zero_lt_one, ↓reduceIte, ↓reduceDIte]
              by_cases hj : t.val + 1 + j.val < n
              · have hj' : j.val < n - 1 - t.val := by omega
                simp only [hj, hj', ↓reduceDIte]
                rw [eval_signExtWire hn hWge bk x t ⟨t.val + 1 + j.val, hj⟩]
                congr 2; exact Fin.ext (by simp; omega)
              · have hj' : ¬ (j.val < n - 1 - t.val) := by omega
                simp only [hj, hj', ↓reduceDIte, heFbk x, hz0]
            · have hi1 : ¬ (i.val < 1) := by omega
              simp only [hi0, hi1, ↓reduceIte, ↓reduceDIte, heFbk x, hz0]
          have hCol : matEval bk x (berkColWires n W hn wF t) =
              padSquareMat n (berkCol (berkTrailingSubmat Amod t)) := by
            ext i j; dsimp only [matEval, berkColWires, padSquareMat, berkCol, berkTrailingSubmat,
              Amod, Matrix.of_apply]
            by_cases hj0 : j.val = 0
            · simp only [hj0, Nat.zero_lt_one, ↓reduceIte, ↓reduceDIte]
              by_cases hi : t.val + 1 + i.val < n
              · have hi' : i.val < n - 1 - t.val := by omega
                simp only [hi, hi', ↓reduceDIte]
                rw [eval_signExtWire hn hWge bk x ⟨t.val + 1 + i.val, hi⟩ t]
                congr 2; exact Fin.ext (by simp; omega)
              · have hi' : ¬ (i.val < n - 1 - t.val) := by omega
                simp only [hi, hi', ↓reduceDIte, heFbk x, hz0]
            · have hj1 : ¬ (j.val < 1) := by omega
              by_cases hi' : i.val < n - 1 - t.val <;>
                simp only [hj0, hj1, hi', ↓reduceIte, ↓reduceDIte, heFbk x, hz0]
          have hMin : matEval bk x (berkMinorWires n W hn wF t) =
              padSquareMat n (berkMinor (berkTrailingSubmat Amod t)) := by
            ext i j; dsimp only [matEval, berkMinorWires, padSquareMat, berkMinor, berkTrailingSubmat,
              Amod, Matrix.of_apply, Matrix.submatrix_apply]
            by_cases hi : t.val + 1 + i.val < n
            · have hi' : i.val < n - 1 - t.val := by omega
              simp only [hi, hi', ↓reduceDIte]
              by_cases hj : t.val + 1 + j.val < n
              · have hj' : j.val < n - 1 - t.val := by omega
                simp only [hj, hj', ↓reduceDIte]
                rw [eval_signExtWire hn hWge bk x ⟨t.val + 1 + i.val, hi⟩ ⟨t.val + 1 + j.val, hj⟩]
                congr 2 <;> exact Fin.ext (by simp; omega)
              · have hj' : ¬ (j.val < n - 1 - t.val) := by omega
                simp only [hj, hj', ↓reduceDIte, heFbk x, hz0]
            · have hi' : ¬ (i.val < n - 1 - t.val) := by omega
              simp only [hi, hi', ↓reduceDIte, heFbk x, hz0]
          rw [hRow, hMin, hCol])
      exact ⟨hc.1, hc.2⟩)
  have htot : BuildBounds (NCBuilder.empty emptyOracle (n * n * n))
      (emitFinMap b2 fun t bt => emitFinMap bt fun (k : Fin n) bk =>
        let ms := [berkRowWires n W hn wF t] ++
          List.replicate k.val (berkMinorWires n W hn wF t) ++ [berkColWires n W hn wF t]
        let p := emitBalMatProdMod bk ms
        emitNegMod p.1 (p.2 ⟨0, by omega⟩ ⟨0, by omega⟩)).1
      (2 + n * S_neg + n * (n * S_quad)) D_s1 :=
    (((h0.1.trans h1.1).trans h2.1).trans h3.1).mono
      (le_of_eq (by ring))
      (by dsimp only [D_s1, D_neg]; omega)
  refine ⟨htot, h0.2.1.mono ((h1.1.pref.trans h2.1.pref).trans h3.1.pref) (by omega),
    h1.2.1.mono (h2.1.pref.trans h3.1.pref) (by omega),
    fun x => (NCBuilder.evalWire_of_isPrefix ((h1.1.pref.trans h2.1.pref).trans h3.1.pref) x h0.2.1.1).trans (h0.2.2 x),
    fun x => (NCBuilder.evalWire_of_isPrefix (h2.1.pref.trans h3.1.pref) x h1.2.1.1).trans (h1.2.2 x),
    fun t b => ((h2.2 t).1 b).mono h3.1.pref (by dsimp only [D_s1, D_neg]; omega),
    fun t k b => (h3.2 t k).1 b,
    fun x t => by
      rw [show (fun b => _) = (fun b => _) from funext fun b =>
        NCBuilder.evalWire_of_isPrefix h3.1.pref x ((h2.2 t).1 b).1]
      exact (h2.2 t).2 x,
    fun x t k => (h3.2 t k).2 x⟩

private def berkToeplitzWires (n : Nat) (wF wT : WireRef (n * n * n))
    (negD : Fin n → Fin (detOutBits n) → WireRef (n * n * n))
    (negQ : Fin n → Fin n → Fin (detOutBits n) → WireRef (n * n * n)) (t : Fin n) :
    Fin (n + 1) → Fin (n + 1) → Fin (detOutBits n) → WireRef (n * n * n) := fun i j b =>
  let m := n - 1 - t.val
  if i.val < m + 2 ∧ j.val < m + 1 then
    if i.val < j.val then wF
    else if i.val = j.val then (if b.val = 0 then wT else wF)
    else if i.val = j.val + 1 then negD t b
    else if hk : i.val - j.val - 2 < n then negQ t ⟨i.val - j.val - 2, hk⟩ b else wF
  else wF

private def berkNC2Circ (n : Nat) : NCOracleCircuit emptyOracle (n * n * n) (detOutBits n) :=
  if hn : n = 0 then
    let r0 := (NCBuilder.empty emptyOracle (n * n * n)).emitConst false
    let r1 := r0.1.emitConst true
    r1.1.toCircuit fun j => if j.val = 0 then r1.2 else r0.2
  else
    let st := berkNC2Stage1 n hn
    let Ts := (List.finRange n).map (berkToeplitzWires n st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2)
    let r4 := emitBalMatProdMod st.1 Ts
    let entry := r4.2 (Fin.last n) 0
    if n % 2 = 0 then r4.1.toCircuit entry
    else
      let r5 := emitNegMod r4.1 entry
      r5.1.toCircuit r5.2

private theorem matMulSize_poly_le (d W : Nat) :
    matMulSize d W ≤ 120 * (d + 1) ^ 4 * (W + 1) ^ 3 := by
  dsimp only [matMulSize]
  have hlogW : Nat.log2 W ≤ W := Nat.log2_le_self W
  have hlogd : Nat.log2 d ≤ d := Nat.log2_le_self d
  set S_mul := 1 + W * W + 2 * (Nat.log2 W + 1) * (W * (1 + 15 * W)) +
    (1 + W * (12 + 3 * (Nat.log2 W + 1)))
  set S_add := 2 * (Nat.log2 d + 1) * (d * (1 + 15 * W)) +
    (1 + W * (12 + 3 * (Nat.log2 W + 1)))
  have hSmul : S_mul ≤ 60 * (W + 1) ^ 3 := by
    have h1 : 2 * (Nat.log2 W + 1) * (W * (1 + 15 * W)) ≤ 2 * (W + 1) * (W * (1 + 15 * W)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hlogW))
    have h2 : W * (12 + 3 * (Nat.log2 W + 1)) ≤ W * (12 + 3 * (W + 1)) :=
      Nat.mul_le_mul_left W (by omega)
    have hr1 : 1 + W * W + 2 * (W + 1) * (W * (1 + 15 * W)) + (1 + W * (12 + 3 * (W + 1))) =
        30 * W ^ 3 + 36 * W ^ 2 + 17 * W + 2 := by ring
    have hr2 : (W + 1) ^ 3 = W ^ 3 + 3 * W ^ 2 + 3 * W + 1 := by ring
    dsimp only [S_mul]; nlinarith
  have hSadd : S_add ≤ 60 * (d + 1) ^ 2 * (W + 1) ^ 2 := by
    have h1 : 2 * (Nat.log2 d + 1) * (d * (1 + 15 * W)) ≤ 2 * (d + 1) * (d * (1 + 15 * W)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hlogd))
    have h2 : W * (12 + 3 * (Nat.log2 W + 1)) ≤ W * (12 + 3 * (W + 1)) :=
      Nat.mul_le_mul_left W (by omega)
    have h3 : 2 * (d + 1) * (d * (1 + 15 * W)) ≤ 30 * (d + 1) ^ 2 * (W + 1) := by
      have hA : d * (1 + 15 * W) ≤ (d + 1) * (15 * (W + 1)) := Nat.mul_le_mul (by omega) (by omega)
      have hB := Nat.mul_le_mul_left (2 * (d + 1)) hA
      have hr : 2 * (d + 1) * ((d + 1) * (15 * (W + 1))) = 30 * (d + 1) ^ 2 * (W + 1) := by ring
      linarith
    have h4 : 1 + W * (12 + 3 * (W + 1)) ≤ 16 * (W + 1) ^ 2 := by
      have hr : (W + 1) ^ 2 = W ^ 2 + 2 * W + 1 := by ring
      nlinarith
    have h5 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have h6 : W + 1 ≤ (W + 1) ^ 2 := by nlinarith
    have h7 : 30 * (d + 1) ^ 2 * (W + 1) ≤ 30 * (d + 1) ^ 2 * (W + 1) ^ 2 :=
      Nat.mul_le_mul_left _ h6
    have h8 : 16 * (W + 1) ^ 2 ≤ 16 * (d + 1) ^ 2 * (W + 1) ^ 2 := by
      calc 16 * (W + 1) ^ 2 = 16 * 1 * (W + 1) ^ 2 := by ring
        _ ≤ 16 * (d + 1) ^ 2 * (W + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 h5)
    dsimp only [S_add]; linarith
  have h1 : d * S_mul + S_add ≤ 120 * (d + 1) ^ 2 * (W + 1) ^ 3 := by
    have hA : d * S_mul ≤ (d + 1) * (60 * (W + 1) ^ 3) := Nat.mul_le_mul (by omega) hSmul
    have hB : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
    have hC : (d + 1) * (60 * (W + 1) ^ 3) ≤ (d + 1) ^ 2 * (60 * (W + 1) ^ 3) :=
      Nat.mul_le_mul_right _ hB
    have hD : (W + 1) ^ 2 ≤ (W + 1) ^ 3 :=
      Nat.pow_le_pow_right (by omega : 1 ≤ W + 1) (by decide : 2 ≤ 3)
    have hE : 60 * (d + 1) ^ 2 * (W + 1) ^ 2 ≤ 60 * (d + 1) ^ 2 * (W + 1) ^ 3 :=
      Nat.mul_le_mul_left _ hD
    have hr : (d + 1) ^ 2 * (60 * (W + 1) ^ 3) = 60 * (d + 1) ^ 2 * (W + 1) ^ 3 := by ring
    linarith
  have hdd : d * d ≤ (d + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  calc d * (d * (d * S_mul + S_add))
      = (d * d) * (d * S_mul + S_add) := by ring
    _ ≤ (d + 1) ^ 2 * (120 * (d + 1) ^ 2 * (W + 1) ^ 3) := Nat.mul_le_mul hdd h1
    _ = 120 * (d + 1) ^ 4 * (W + 1) ^ 3 := by ring

/-- **Berkowitz's Theorem in Cook's Boolean Model (`intDetProblem_inNC2`):**
Computing the exact determinant of an `n × n` `n`-bit signed integer matrix belongs to `NC²`
(`O(log² n)` depth, polynomial size, oracle-free). -/
theorem intDetProblem_inNC2 : InNC2 intDetProblem := by
  have hspec : ∀ n, (berkNC2Circ n).IsOracleFree ∧
      (berkNC2Circ n).size ≤ 6000000 * (n * n * n + 2) ^ 6 ∧
      (berkNC2Circ n).depth ≤ 600 * oracleGateDepth (n * n * n) ^ 2 ∧
      ∀ x, (berkNC2Circ n).eval x = intDetProblem.eval n x := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 := (NCBuilder.empty emptyOracle 0).emitConst_spec false 0
      set b0 := ((NCBuilder.empty emptyOracle 0).emitConst false).1
      have h1 := b0.emitConst_spec true 0; have htot := h0.1.trans h1.1
      refine ⟨by dsimp only [berkNC2Circ]; simp only [↓reduceDIte]
                 exact htot.free (fun _ h => nomatch h),
        by have hs : (berkNC2Circ 0).size ≤ 2 := by
             dsimp only [berkNC2Circ]; simp only [↓reduceDIte]
             simpa [b0, NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.size,
               NCBuilder.empty, gatesSize] using htot.size_le
           omega,
        by have hd : (berkNC2Circ 0).depth ≤ 0 := by
             dsimp only [berkNC2Circ]; simp only [↓reduceDIte]
             simpa [b0, NCOracleCircuit.depth, NCBuilder.toCircuit, NCBuilder.depth,
               NCBuilder.empty, gateDepths, listMax] using htot.depth_le
           omega,
        fun x => funext fun j => by
          dsimp only [berkNC2Circ, intDetProblem, NCOracleCircuit.eval, NCBuilder.toCircuit]
          simp only [↓reduceDIte, Matrix.det_fin_zero]
          change (b0.emitConst true).1.evalWire x (if j.val = 0 then (b0.emitConst true).2
            else ((NCBuilder.empty emptyOracle 0).emitConst false).2) = intToBits 2 1 j
          have h2b : ∀ k : Fin 2, intToBits 2 1 k = decide (k.val = 0) := by decide
          split_ifs with hj0
          · rw [h1.2.2 x, h2b j]; simp [hj0]
          · rw [NCBuilder.evalWire_of_isPrefix h1.1.pref x h0.2.1.1, h0.2.2 x, h2b j]; simp [hj0]⟩
    · set W := detOutBits n
      have hst := berkNC2Stage1_spec hn
      set st := berkNC2Stage1 n hn
      set b3 := st.1; set wF := st.2.1; set wT := st.2.2.1
      set negD := st.2.2.2.1; set negQ := st.2.2.2.2
      set D_s1 := (Nat.log2 (n + 1) + 1) * matMulDepth n W + 2 * Nat.log2 W + 10
      set S_neg := 3 + W * (13 + 3 * (Nat.log2 W + 1))
      set S_quad := 2 + (Nat.log2 (n + 1) + 1) * (n + 1) * matMulSize n W + S_neg
      let Ts := (List.finRange n).map (berkToeplitzWires n wF wT negD negQ)
      have hTsLen : Ts.length = n := by simp [Ts]
      have hTsOk : ∀ M ∈ Ts, ∀ i j b, b3.WireOk D_s1 (M i j b) := fun M hM i j b => by
        rcases List.mem_map.mp hM with ⟨t, _, rfl⟩
        dsimp only [berkToeplitzWires]; split_ifs
        · exact hst.2.1
        · exact hst.2.2.1
        · exact hst.2.1
        · exact hst.2.2.2.2.2.1 t b
        · exact hst.2.2.2.2.2.2.1 t _ b
        · exact hst.2.1
        · exact hst.2.1
      have h4 := emitBalMatProdMod_spec b3 Ts hTsOk
      set b4 := (emitBalMatProdMod b3 Ts).1; set prodMat := (emitBalMatProdMod b3 Ts).2
      set D_s4 := D_s1 + (Nat.log2 Ts.length + 1) * matMulDepth (n + 1) W
      set S_s4 := 2 + (Nat.log2 Ts.length + 1) * Ts.length * matMulSize (n + 1) W
      have h5 := emitNegMod_spec b4 (prodMat (Fin.last n) 0) (h4.2.1 (Fin.last n) 0)
      have htot4 := hst.1.trans h4.1
      have htot5 := htot4.trans h5.1
      set B_in := n * n * n + 2
      have hnPos : 1 ≤ n := by omega
      have hBpos : 1 ≤ B_in := by dsimp only [B_in]; omega
      have hWle : W + 1 ≤ 5 * (n * n) := by
        have : 1 ≤ n * n := by nlinarith
        have hr : 2 * n * n = 2 * (n * n) := by ring
        dsimp only [W, detOutBits]; omega
      have hW3 : (W + 1) ^ 3 ≤ 125 * (n * n * n) ^ 2 := by
        calc (W + 1) ^ 3 ≤ (5 * (n * n)) ^ 3 := Nat.pow_le_pow_left hWle 3
          _ = 125 * (n * n * n) ^ 2 := by ring
      have hn3B : n * n * n ≤ B_in := by dsimp only [B_in]; omega
      have hnB : n ≤ B_in := by
        have h1 : n ≤ n * n := Nat.le_mul_self n
        have h2 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hnnB : n * n ≤ B_in := by
        have := Nat.le_mul_of_pos_right (n * n) (by omega : 0 < n); omega
      have hBpow : ∀ k ≤ 6, B_in ^ k ≤ B_in ^ 6 := fun k hk => Nat.pow_le_pow_right hBpos hk
      have hSnegB : S_neg ≤ 500 * B_in ^ 2 := by
        have hlogW := Nat.log2_le_self W
        have hA := Nat.mul_le_mul_left W (show 13 + 3 * (Nat.log2 W + 1) ≤ 16 + 3 * W by omega)
        have hW2 : (W + 1) ^ 2 ≤ 25 * B_in ^ 2 := by
          have : W + 1 ≤ 5 * B_in := by omega
          calc (W + 1) ^ 2 ≤ (5 * B_in) ^ 2 := Nat.pow_le_pow_left this 2
            _ = 25 * B_in ^ 2 := by ring
        have h1 : 3 + W * (16 + 3 * W) ≤ 20 * (W + 1) ^ 2 := by nlinarith
        dsimp only [S_neg]; linarith
      have hTotSz : 2 + n * S_neg + n * (n * S_quad) + S_s4 + S_neg ≤ 6000000 * B_in ^ 6 := by
        have hnp2_4 : (n + 2) ^ 4 ≤ 81 * (n * n * n) * n := by
          have hle : n + 2 ≤ 3 * n := by omega
          calc (n + 2) ^ 4 ≤ (3 * n) ^ 4 := Nat.pow_le_pow_left hle 4
            _ = 81 * (n * n * n) * n := by ring
        have hnp1_4 : (n + 1) ^ 4 ≤ 16 * (n * n * n) * n := by
          have hle : n + 1 ≤ 2 * n := by omega
          calc (n + 1) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left hle 4
            _ = 16 * (n * n * n) * n := by ring
        have hlog1 : Nat.log2 (n + 1) + 1 ≤ 3 * n := by have := Nat.log2_le_self (n + 1); omega
        have hlog2 : Nat.log2 Ts.length + 1 ≤ 3 * n := by rw [hTsLen]; have := Nat.log2_le_self n; omega
        have hQuadMain : n * (n * ((Nat.log2 (n + 1) + 1) * (n + 1) * matMulSize n W)) ≤
            1500000 * B_in ^ 6 := by
          have hA : (Nat.log2 (n + 1) + 1) * (n + 1) ≤ (3 * n) * (2 * n) :=
            Nat.mul_le_mul hlog1 (by omega)
          have hB : n * (n * ((Nat.log2 (n + 1) + 1) * (n + 1))) ≤ 6 * (n * n * n) * n := by
            have := Nat.mul_le_mul_left n (Nat.mul_le_mul_left n hA)
            have hr : n * (n * (3 * n * (2 * n))) = 6 * (n * n * n) * n := by ring
            linarith
          have hMM : matMulSize n W ≤ 120 * (16 * (n * n * n) * n) * (125 * (n * n * n) ^ 2) :=
            le_trans (matMulSize_poly_le n W) (Nat.mul_le_mul (Nat.mul_le_mul_left 120 hnp1_4) hW3)
          have hP : (n * (n * ((Nat.log2 (n + 1) + 1) * (n + 1)))) * matMulSize n W ≤
              1440000 * (n * n * n) ^ 4 * (n * n) := by
            have := Nat.mul_le_mul hB hMM
            have hr : 6 * (n * n * n) * n * (120 * (16 * (n * n * n) * n) * (125 * (n * n * n) ^ 2)) =
                1440000 * (n * n * n) ^ 4 * (n * n) := by ring
            linarith
          have hPow : (n * n * n) ^ 4 * (n * n) ≤ B_in ^ 5 := by
            have h1 := Nat.pow_le_pow_left hn3B 4
            calc (n * n * n) ^ 4 * (n * n) ≤ B_in ^ 4 * B_in := Nat.mul_le_mul h1 hnnB
              _ = B_in ^ 5 := by ring
          have h56 := hBpow 5 (by decide)
          have hr : n * (n * ((Nat.log2 (n + 1) + 1) * (n + 1) * matMulSize n W)) =
              (n * (n * ((Nat.log2 (n + 1) + 1) * (n + 1)))) * matMulSize n W := by ring
          nlinarith
        have hS4Main : (Nat.log2 Ts.length + 1) * Ts.length * matMulSize (n + 1) W ≤
            4000000 * B_in ^ 6 := by
          have hA : (Nat.log2 Ts.length + 1) * Ts.length ≤ 3 * (n * n) := by
            rw [hTsLen]; have hmul := Nat.mul_le_mul_right n hlog2
            rw [hTsLen] at hmul
            have hr : 3 * n * n = 3 * (n * n) := by ring
            omega
          have hMM : matMulSize (n + 1) W ≤ 120 * (81 * (n * n * n) * n) * (125 * (n * n * n) ^ 2) :=
            le_trans (matMulSize_poly_le (n + 1) W) (Nat.mul_le_mul (Nat.mul_le_mul_left 120 hnp2_4) hW3)
          have hP : (Nat.log2 Ts.length + 1) * Ts.length * matMulSize (n + 1) W ≤
              3645000 * (n * n * n) ^ 4 := by
            have := Nat.mul_le_mul hA hMM
            have hr : 3 * (n * n) * (120 * (81 * (n * n * n) * n) * (125 * (n * n * n) ^ 2)) =
                3645000 * (n * n * n) ^ 4 := by ring
            linarith
          have hPow : (n * n * n) ^ 4 ≤ B_in ^ 6 := le_trans (Nat.pow_le_pow_left hn3B 4) (hBpow 4 (by decide))
          nlinarith
        have hQexp : n * (n * S_quad) = 2 * (n * n) +
            n * (n * ((Nat.log2 (n + 1) + 1) * (n + 1) * matMulSize n W)) + n * (n * S_neg) := by
          dsimp only [S_quad]; ring
        have hnnS : n * (n * S_neg) ≤ 500 * B_in ^ 3 := by
          calc n * (n * S_neg) = (n * n) * S_neg := by ring
            _ ≤ B_in * (500 * B_in ^ 2) := Nat.mul_le_mul hnnB hSnegB
            _ = 500 * B_in ^ 3 := by ring
        have hnS : n * S_neg ≤ 500 * B_in ^ 3 := by
          calc n * S_neg ≤ B_in * (500 * B_in ^ 2) := Nat.mul_le_mul hnB hSnegB
            _ = 500 * B_in ^ 3 := by ring
        have h16 : 1 ≤ B_in ^ 6 := Nat.one_le_pow 6 B_in hBpos
        have h26 := hBpow 2 (by decide); have h36 := hBpow 3 (by decide)
        have h11 : B_in ≤ B_in ^ 6 := by
          conv_lhs => rw [← Nat.pow_one B_in]
          exact hBpow 1 (by decide)
        dsimp only [S_s4] at *; rw [hQexp]; linarith
      have hTotDep : D_s4 + 2 * Nat.log2 W + 10 ≤ 600 * oracleGateDepth (n * n * n) ^ 2 := by
        set L := oracleGateDepth (n * n * n)
        have hLpos : 1 ≤ L := oracleGateDepth_pos (n * n * n)
        have hLle : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_self L
        have h1le : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hLpos
        have hlogN1 : Nat.log2 (n + 1) ≤ L := by
          have hle : n + 1 ≤ n * n * n + 1 := by
            have : n ≤ n * n := Nat.le_mul_self n
            have : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
            omega
          exact le_trans (nat_log2_mono hle) (Nat.le_succ _)
        have hlogN : Nat.log2 n ≤ L := le_trans (nat_log2_mono (Nat.le_succ n)) hlogN1
        have hlogW : Nat.log2 W ≤ 3 * L := by
          have hW4 : W ≤ 4 * (n * n * n + 1) := by
            have h1 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
            have hr : 2 * n * n = 2 * (n * n) := by ring
            dsimp only [W, detOutBits]; rw [hr]; omega
          have hm := le_trans (nat_log2_mono hW4) (nat_log2_mul_le 4 (n * n * n + 1))
          have h4 : Nat.log2 4 = 2 := by decide
          dsimp only [L, oracleGateDepth]; omega
        have hDmm1 : matMulDepth n W ≤ 120 * L := by dsimp only [matMulDepth]; omega
        have hDmm2 : matMulDepth (n + 1) W ≤ 120 * L := by dsimp only [matMulDepth]; omega
        have hP1 : (Nat.log2 (n + 1) + 1) * matMulDepth n W ≤ 240 * L ^ 2 := by
          have hA : Nat.log2 (n + 1) + 1 ≤ 2 * L := by omega
          have := Nat.mul_le_mul hA hDmm1
          have hr : 2 * L * (120 * L) = 240 * L ^ 2 := by ring
          linarith
        have hP2 : (Nat.log2 Ts.length + 1) * matMulDepth (n + 1) W ≤ 240 * L ^ 2 := by
          rw [hTsLen]
          have hA : Nat.log2 n + 1 ≤ 2 * L := by omega
          have := Nat.mul_le_mul hA hDmm2
          have hr : 2 * L * (120 * L) = 240 * L ^ 2 := by ring
          linarith
        dsimp only [D_s4, D_s1]; omega
      have hProdEval : ∀ x, bitsToZMod (fun b => b4.evalWire x (prodMat (Fin.last n) 0 b)) =
          ((List.finRange n).map (berkowitzPaddedToeplitz
            (Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))))).prod
              (Fin.last n) 0 := by
        intro x
        set Amod : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) :=
          Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))
        have hpe := congrArg (fun M => M (Fin.last n) 0) (h4.2.2 x)
        change matEval b4 x prodMat (Fin.last n) 0 = _
        rw [hpe]
        apply congrArg (fun l : List (Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod (2 ^ W))) =>
          l.prod (Fin.last n) 0)
        dsimp only [Ts]; rw [List.map_map]
        refine List.map_congr_left fun t _ => ?_
        ext i j
        dsimp only [Function.comp_def, matEval, berkToeplitzWires, berkowitzPaddedToeplitz,
          padSquareMat, berkowitzToeplitz, Matrix.of_apply]
        have hfwF : bitsToZMod (fun _ : Fin W => b3.evalWire x wF) = (0 : ZMod (2 ^ W)) := by
          have heq : (fun _ : Fin W => b3.evalWire x wF) = fun _ => false :=
            funext fun _ => hst.2.2.2.1 x
          rw [heq]; dsimp only [bitsToZMod]; rw [bitsToNat_false, Nat.cast_zero]
        by_cases hbd : i.val < n - 1 - t.val + 2 ∧ j.val < n - 1 - t.val + 1
        · simp only [hbd.1, hbd.2, and_self, ↓reduceIte, ↓reduceDIte]
          by_cases hlt : i.val < j.val
          · simp only [hlt, ↓reduceIte]; exact hfwF
          · simp only [hlt, ↓reduceIte]
            by_cases heq : i.val = j.val
            · simp only [heq, ↓reduceIte]
              have h1w : (fun b : Fin W => b3.evalWire x (if b.val = 0 then wT else wF)) =
                  fun b : Fin W => decide (b.val = 0) := by
                funext b; by_cases hb : b.val = 0
                · simp only [hb, ↓reduceIte, decide_true]; exact hst.2.2.2.2.1 x
                · simp only [hb, ↓reduceIte, decide_false]; exact hst.2.2.2.1 x
              rw [h1w, bitsToZMod_unitLSB]
            · simp only [heq, ↓reduceIte]
              by_cases hs1 : i.val = j.val + 1
              · simp only [hs1, ↓reduceIte, berkTrailingSubmat, Matrix.of_apply, Fin.val_zero,
                  Nat.add_zero, Amod]
                exact hst.2.2.2.2.2.2.2.1 x t
              · have hklt : i.val - j.val - 2 < n := by have := i.isLt; omega
                simp only [hs1, hklt, ↓reduceIte, ↓reduceDIte]
                exact hst.2.2.2.2.2.2.2.2 x t ⟨i.val - j.val - 2, hklt⟩
        · by_cases h1 : i.val < n - 1 - t.val + 2
          · have h2 : ¬ (j.val < n - 1 - t.val + 1) := fun h => hbd ⟨h1, h⟩
            simp only [h1, h2, and_false, ↓reduceIte, ↓reduceDIte]; exact hfwF
          · simp only [h1, false_and, ↓reduceIte, ↓reduceDIte]; exact hfwF
      have hDetMod : ∀ x,
          ((-1 : ZMod (2 ^ W)) ^ n) *
            ((List.finRange n).map (berkowitzPaddedToeplitz
              (Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))))).prod
                (Fin.last n) 0 =
            (((decodeIntMat n n x).det : ℤ) : ZMod (2 ^ W)) := by
        intro x
        rw [← berkowitz_det_eq_prod_entry]
        have hmap : (Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))) =
            (Int.castRingHom (ZMod (2 ^ W))).mapMatrix (decodeIntMat n n x) := rfl
        rw [hmap, ← RingHom.map_det]; rfl
      by_cases hev : n % 2 = 0
      · have hcircEq : berkNC2Circ n = b4.toCircuit (prodMat (Fin.last n) 0) := by
          dsimp only [berkNC2Circ]; simp only [hn, hev, ↓reduceDIte, ↓reduceIte]; rfl
        refine ⟨by rw [hcircEq]; exact htot4.free (fun _ h => nomatch h), ?_, ?_, fun x => ?_⟩
        · rw [hcircEq]; have hs := htot4.size_le
          have h0s : (NCBuilder.empty emptyOracle (n * n * n)).size = 0 := by
            simp [NCBuilder.empty, NCBuilder.size, gatesSize]
          rw [h0s, Nat.zero_add] at hs
          exact le_trans hs (by dsimp only [S_s4, S_quad, S_neg, W] at hTotSz ⊢; omega)
        · rw [hcircEq]; have hd := htot4.depth_le
          have h0d : (NCBuilder.empty emptyOracle (n * n * n)).depth = 0 := by
            simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
          rw [h0d] at hd
          exact le_trans hd (by dsimp only [D_s4, D_s1, W] at hTotDep ⊢; omega)
        · funext j; rw [hcircEq]
          dsimp only [intDetProblem, intToBits, NCOracleCircuit.eval, NCBuilder.toCircuit]
          have hz := congrFun (zmodToBits_bitsToZMod (fun b => b4.evalWire x (prodMat (Fin.last n) 0 b))) j
          rw [hProdEval x] at hz
          have hdm := hDetMod x
          rw [Even.neg_one_pow (Nat.even_iff.mpr hev), one_mul] at hdm
          rw [hdm] at hz; exact hz.symm
      · have hcircEq : berkNC2Circ n = (emitNegMod b4 (prodMat (Fin.last n) 0)).1.toCircuit
            (emitNegMod b4 (prodMat (Fin.last n) 0)).2 := by
          dsimp only [berkNC2Circ]; simp only [hn, hev, ↓reduceDIte, ↓reduceIte]; rfl
        refine ⟨by rw [hcircEq]; exact htot5.free (fun _ h => nomatch h), ?_, ?_, fun x => ?_⟩
        · rw [hcircEq]; have hs := htot5.size_le
          have h0s : (NCBuilder.empty emptyOracle (n * n * n)).size = 0 := by
            simp [NCBuilder.empty, NCBuilder.size, gatesSize]
          rw [h0s, Nat.zero_add] at hs
          exact le_trans hs (by dsimp only [S_s4, S_quad, S_neg, W] at hTotSz ⊢; omega)
        · rw [hcircEq]; have hd := htot5.depth_le
          have h0d : (NCBuilder.empty emptyOracle (n * n * n)).depth = 0 := by
            simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
          rw [h0d] at hd
          exact le_trans hd (by dsimp only [D_s4, D_s1, W] at hTotDep ⊢; omega)
        · funext j; rw [hcircEq]
          dsimp only [intDetProblem, intToBits, NCOracleCircuit.eval, NCBuilder.toCircuit]
          have hz := congrFun (zmodToBits_bitsToZMod (fun b =>
            (emitNegMod b4 (prodMat (Fin.last n) 0)).1.evalWire x
              ((emitNegMod b4 (prodMat (Fin.last n) 0)).2 b))) j
          rw [h5.2.2 x, hProdEval x] at hz
          have hdm := hDetMod x
          have hodd : (-1 : ZMod (2 ^ W)) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
          rw [hodd, neg_one_mul] at hdm
          rw [hdm] at hz; exact hz.symm
  exact ⟨berkNC2Circ, 6000000, 6, 600, fun n => (hspec n).1, fun n => (hspec n).2.1,
    fun n => (hspec n).2.2.1, fun n x => (hspec n).2.2.2 x⟩

/-- **Cook's `DET ⊆ NC²` Inclusion (`cook85_det_in_nc2`):**
Every problem `NC¹`-reducible to the integer determinant belongs to `NC²`. -/
theorem cook85_det_in_nc2 {f : BoolProblem} (hf : InDET f) : InNC2 f :=
  nc1Reduces_preserves_NC2 hf intDetProblem_inNC2

/-! ## Section 3: `INT_DET ≤_{NC¹} ITMATPROD` and Cook's `DET` Equivalence Web -/

private def intDetToItMatQuadArgs (n : Nat) (hn : n ≠ 0) (wF wT : WireRef (n * n * n))
    (t k : Fin n) (idx : Fin ((n + 2) * ((n + 2) * (n + 2) * (n + 2)))) : WireRef (n * n * n) :=
  let N := n + 2
  have hN : 0 < N := by omega
  let matIdx := idx.val / (N * N * N)
  let rem := idx.val % (N * N * N)
  let cell := rem / N; let row := cell / N; let col := cell % N
  let bit : Fin N := ⟨rem % N, Nat.mod_lt _ hN⟩
  if matIdx = 0 then
    if row = 0 then
      if hc : t.val + 1 + col < n then signExtWire n N hn t ⟨t.val + 1 + col, hc⟩ bit else wF
    else wF
  else if matIdx ≤ k.val then
    if hr : t.val + 1 + row < n then
      if hc : t.val + 1 + col < n then
        signExtWire n N hn ⟨t.val + 1 + row, hr⟩ ⟨t.val + 1 + col, hc⟩ bit
      else wF
    else wF
  else if matIdx = k.val + 1 then
    if col = 0 then
      if hr : t.val + 1 + row < n then signExtWire n N hn ⟨t.val + 1 + row, hr⟩ t bit else wF
    else wF
  else if row = col then (if bit.val = 0 then wT else wF) else wF

private theorem flat4_div_mod {N : Nat} (s i j b : Fin N) :
    ((s.val * (N * N * N) + ((i.val * N + j.val) * N + b.val)) / (N * N * N) = s.val) ∧
    ((s.val * (N * N * N) + ((i.val * N + j.val) * N + b.val)) % (N * N * N) =
      (i.val * N + j.val) * N + b.val) := by
  have hN : 0 < N * N * N := by have := s.isLt; nlinarith
  have hlt : (i.val * N + j.val) * N + b.val < N * N * N := flat3_lt i j b
  constructor
  · rw [Nat.mul_comm s.val _, Nat.mul_add_div hN, Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [Nat.mul_comm s.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private def intDetToItMatStage1 (n : Nat) (hn : n ≠ 0) :
    NCBuilder itMatProdProblem (n * n * n) × WireRef (n * n * n) × WireRef (n * n * n) ×
    (Fin n → Fin (detOutBits n) → WireRef (n * n * n)) ×
    (Fin n → Fin n → Fin (detOutBits n) → WireRef (n * n * n)) :=
  let W := detOutBits n; let N := n + 2
  have hWle : W ≤ detOutBits N := by dsimp only [W, N, detOutBits]; nlinarith
  let r0 := (NCBuilder.empty itMatProdProblem (n * n * n)).emitConst false
  let r1 := r0.1.emitConst true
  let r2 := emitFinMap r1.1 fun t bt => emitNegMod bt (signExtWire n W hn t t)
  let r3 := emitFinMap r2.1 fun t bt => emitFinMap bt fun k bk =>
    let p := bk.emitOracle N (intDetToItMatQuadArgs n hn r0.2 r1.2 t k)
    let lowBits : Fin W → WireRef (n * n * n) := fun b =>
      p.2 ⟨b.val, lt_of_lt_of_le (lt_of_lt_of_le b.isLt hWle) (by
        dsimp only [itMatProdProblem]; have : 1 ≤ N * N := by dsimp only [N]; nlinarith
        have h1 : 1 * detOutBits N ≤ (N * N) * detOutBits N := Nat.mul_le_mul_right _ this
        omega)⟩
    emitNegMod p.1 lowBits
  (r3.1, r0.2, r1.2, r2.2, r3.2)

private theorem intDetToItMatStage1_spec {n : Nat} (hn : n ≠ 0) :
    let W := detOutBits n; let N := n + 2
    let st := intDetToItMatStage1 n hn
    let b3 := st.1; let wF := st.2.1; let wT := st.2.2.1
    let negD := st.2.2.2.1; let negQ := st.2.2.2.2
    let D_s1 := oracleGateDepth (N * (N * N * N)) + 2 * Nat.log2 W + 10
    let S_neg := 3 + W * (13 + 3 * (Nat.log2 W + 1))
    let S_q := N * (N * N * N) + 1 + S_neg
    OracleBounds (NCBuilder.empty itMatProdProblem (n * n * n)) b3
      (2 + n * S_neg + n * (n * S_q)) D_s1 ∧
    b3.WireOk D_s1 wF ∧ b3.WireOk D_s1 wT ∧
    (∀ x, b3.evalWire x wF = false) ∧ (∀ x, b3.evalWire x wT = true) ∧
    (∀ t b, b3.WireOk D_s1 (negD t b)) ∧ (∀ t k b, b3.WireOk D_s1 (negQ t k b)) ∧
    (∀ x t, bitsToZMod (fun b => b3.evalWire x (negD t b)) =
      -(((decodeIntMat n n x t t : ℤ) : ZMod (2 ^ W)))) ∧
    ∀ x (t k : Fin n),
      let Amod : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) :=
        Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))
      bitsToZMod (fun b => b3.evalWire x (negQ t k b)) =
        -(berkRow (berkTrailingSubmat Amod t) *
          (berkMinor (berkTrailingSubmat Amod t)) ^ k.val *
          berkCol (berkTrailingSubmat Amod t)) 0 0 := by
  dsimp only [intDetToItMatStage1]
  set W := detOutBits n; set N := n + 2
  have hWge : n ≤ W := by
    have := Nat.le_mul_self n; dsimp only [W, detOutBits]; nlinarith
  have hWle : W ≤ detOutBits N := by dsimp only [W, N, detOutBits]; nlinarith
  have hNge2 : 2 ≤ N := by dsimp only [N]; omega
  have h0 := (NCBuilder.empty itMatProdProblem (n * n * n)).emitConst_spec false 0
  set b0 := ((NCBuilder.empty itMatProdProblem (n * n * n)).emitConst false).1
  set wF := ((NCBuilder.empty itMatProdProblem (n * n * n)).emitConst false).2
  have h1 := b0.emitConst_spec true 0; set b1 := (b0.emitConst true).1; set wT := (b0.emitConst true).2
  set S_neg := 3 + W * (13 + 3 * (Nat.log2 W + 1)); set D_neg := 0 + 2 * Nat.log2 W + 10
  have h2 := emitFinMap_spec b1 (fun t bt => emitNegMod bt (signExtWire n W hn t t))
    (fun b' t w => (∀ b, b'.WireOk D_neg (w b)) ∧
      ∀ x, bitsToZMod (fun b => b'.evalWire x (w b)) =
        -(((decodeIntMat n n x t t : ℤ) : ZMod (2 ^ W))))
    (fun hp t w h => ⟨fun b => (h.1 b).mono hp (le_refl _), fun x => by
      rw [show (fun b => _) = (fun b => _) from funext fun b => NCBuilder.evalWire_of_isPrefix hp x (h.1 b).1]
      exact h.2 x⟩)
    S_neg D_neg (fun t bt _ => by
      have hne := emitNegMod_spec bt (signExtWire n W hn t t) (D := 0) (fun _ => bt.wireOk_inp 0 _)
      refine ⟨hne.1, hne.2.1, fun x => ?_⟩; rw [hne.2.2 x, eval_signExtWire hn hWge bt x t t])
  set b2 := (emitFinMap b1 fun t bt => emitNegMod bt (signExtWire n W hn t t)).1
  set D_s1 := oracleGateDepth (N * (N * N * N)) + 2 * Nat.log2 W + 10
  set S_q := N * (N * N * N) + 1 + S_neg
  have h3 := emitFinMap_oracle_spec b2
    (fun t bt => emitFinMap bt fun k bk =>
      let p := bk.emitOracle N (intDetToItMatQuadArgs n hn wF wT t k)
      let lowBits : Fin W → WireRef (n * n * n) := fun b =>
        p.2 ⟨b.val, lt_of_lt_of_le (lt_of_lt_of_le b.isLt hWle) (by
          dsimp only [itMatProdProblem]; have : 1 ≤ N * N := by dsimp only [N]; nlinarith
          have h1' : 1 * detOutBits N ≤ (N * N) * detOutBits N := Nat.mul_le_mul_right _ this; omega)⟩
      emitNegMod p.1 lowBits)
    (fun b' t row => ∀ k : Fin n, (∀ b, b'.WireOk D_s1 (row k b)) ∧
      ∀ x, let Amod : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) :=
            Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))
          bitsToZMod (fun b => b'.evalWire x (row k b)) =
            -(berkRow (berkTrailingSubmat Amod t) *
              (berkMinor (berkTrailingSubmat Amod t)) ^ k.val *
              berkCol (berkTrailingSubmat Amod t)) 0 0)
    (fun hp t row h k => ⟨fun b => ((h k).1 b).mono hp (le_refl _), fun x => by
      rw [show (fun b => _) = (fun b => _) from funext fun b => NCBuilder.evalWire_of_isPrefix hp x ((h k).1 b).1]
      exact (h k).2 x⟩)
    (n * S_q) D_s1 (fun t bt hp1 => by
      have hc := emitFinMap_oracle_spec bt (fun k bk =>
        let p := bk.emitOracle N (intDetToItMatQuadArgs n hn wF wT t k)
        let lowBits : Fin W → WireRef (n * n * n) := fun b =>
          p.2 ⟨b.val, lt_of_lt_of_le (lt_of_lt_of_le b.isLt hWle) (by
            dsimp only [itMatProdProblem]; have : 1 ≤ N * N := by dsimp only [N]; nlinarith
            have h1' : 1 * detOutBits N ≤ (N * N) * detOutBits N := Nat.mul_le_mul_right _ this; omega)⟩
        emitNegMod p.1 lowBits)
        (fun b' k w => (∀ b, b'.WireOk D_s1 (w b)) ∧
          ∀ x, let Amod : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) :=
                Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))
              bitsToZMod (fun b => b'.evalWire x (w b)) =
                -(berkRow (berkTrailingSubmat Amod t) *
                  (berkMinor (berkTrailingSubmat Amod t)) ^ k.val *
                  berkCol (berkTrailingSubmat Amod t)) 0 0)
        (fun hp k w h => ⟨fun b => (h.1 b).mono hp (le_refl _), fun x => by
          rw [show (fun b => _) = (fun b => _) from funext fun b => NCBuilder.evalWire_of_isPrefix hp x (h.1 b).1]
          exact h.2 x⟩)
        S_q D_s1 (fun k bk hp2 => by
          have hwFbk : bk.WireOk 0 wF :=
            h0.2.1.mono (((h1.1.pref.trans h2.1.pref).trans hp1).trans hp2) (le_refl 0)
          have hwTbk : bk.WireOk 0 wT :=
            h1.2.1.mono ((h2.1.pref.trans hp1).trans hp2) (le_refl 0)
          have heFbk : ∀ x, bk.evalWire x wF = false := fun x =>
            (NCBuilder.evalWire_of_isPrefix (((h1.1.pref.trans h2.1.pref).trans hp1).trans hp2)
              x h0.2.1.1).trans (h0.2.2 x)
          have heTbk : ∀ x, bk.evalWire x wT = true := fun x =>
            (NCBuilder.evalWire_of_isPrefix ((h2.1.pref.trans hp1).trans hp2) x h1.2.1.1).trans (h1.2.2 x)
          have hor := emitOracle_bounds bk N (D := 0) (intDetToItMatQuadArgs n hn wF wT t k) (fun idx => by
            dsimp only [intDetToItMatQuadArgs]; split_ifs
            · exact bk.wireOk_inp 0 _
            · exact hwFbk
            · exact hwFbk
            · exact bk.wireOk_inp 0 _
            · exact hwFbk
            · exact hwFbk
            · exact bk.wireOk_inp 0 _
            · exact hwFbk
            · exact hwFbk
            · exact hwTbk
            · exact hwFbk
            · exact hwFbk)
          let p := bk.emitOracle N (intDetToItMatQuadArgs n hn wF wT t k)
          let lowBits : Fin W → WireRef (n * n * n) := fun b =>
            p.2 ⟨b.val, lt_of_lt_of_le (lt_of_lt_of_le b.isLt hWle) (by
              dsimp only [itMatProdProblem]; have : 1 ≤ N * N := by dsimp only [N]; nlinarith
              have h1' : 1 * detOutBits N ≤ (N * N) * detOutBits N := Nat.mul_le_mul_right _ this; omega)⟩
          have hne := emitNegMod_spec p.1 lowBits (D := 0 + oracleGateDepth (N * (N * N * N)))
            (fun b => hor.2.1 _)
          refine ⟨(hor.1.trans (toOracleBounds hne.1)).mono (by dsimp only [S_q, S_neg, W, N, itMatProdProblem]; omega)
            (by dsimp only [D_s1, W, N, itMatProdProblem]; omega),
            fun b => (hne.2.1 b).mono (NCBuilder.IsPrefix.refl _) (by dsimp only [D_s1, W, N]; omega), fun x => ?_⟩
          rw [hne.2.2 x]
          set A : Matrix (Fin n) (Fin n) ℤ := decodeIntMat n n x
          set Amod : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) := Matrix.of fun r c => (A r c : ZMod (2 ^ W))
          have hAs : ∀ s : Fin N, decodeIntMat N N (fun idx =>
              bk.evalWire x (intDetToItMatQuadArgs n hn wF wT t k
                ⟨s.val * (N * N * N) + idx.val, by
                  have hs := s.isLt; have hi := idx.isLt
                  have h1' : (s.val + 1) * (N * N * N) ≤ N * (N * N * N) := Nat.mul_le_mul_right _ hs
                  have h2' : (s.val + 1) * (N * N * N) = s.val * (N * N * N) + N * N * N := by ring
                  change _ < N * (N * N * N); omega⟩)) =
              if s.val = 0 then padSquareMat N (berkRow (berkTrailingSubmat A t))
              else if s.val ≤ k.val then padSquareMat N (berkMinor (berkTrailingSubmat A t))
              else if s.val = k.val + 1 then padSquareMat N (berkCol (berkTrailingSubmat A t))
              else 1 := by
            intro s; ext row col; dsimp only [decodeIntMat, Matrix.of_apply]
            have hse : ∀ (r c : Fin n),
                bitsToInt (fun bit : Fin N => bk.evalWire x (signExtWire n N hn r c bit)) = A r c := by
              intro r c
              have h1' : (fun bit : Fin N => bk.evalWire x (signExtWire n N hn r c bit)) =
                  signExtBool N (fun b : Fin n => x ⟨(r.val * n + c.val) * n + b.val, flat3_lt r c b⟩) := by
                funext bit; dsimp only [signExtWire, signExtBool]; simp only [hn, ↓reduceDIte]; split_ifs <;> rfl
              rw [h1', bitsToInt_signExtBool (by omega) (by dsimp only [N]; omega)]; rfl
            have hbits : ∀ bit : Fin N, bk.evalWire x (intDetToItMatQuadArgs n hn wF wT t k
                ⟨s.val * (N * N * N) + ((row.val * N + col.val) * N + bit.val), by
                  have hs := s.isLt; have h3' := flat3_lt row col bit
                  have h1' : (s.val + 1) * (N * N * N) ≤ N * (N * N * N) := Nat.mul_le_mul_right _ hs
                  have h2' : (s.val + 1) * (N * N * N) = s.val * (N * N * N) + N * N * N := by ring
                  change _ < N * (N * N * N); omega⟩) =
                if s.val = 0 then
                  if row.val = 0 then
                    if hc : t.val + 1 + col.val < n then
                      bk.evalWire x (signExtWire n N hn t ⟨t.val + 1 + col.val, hc⟩ bit)
                    else false
                  else false
                else if s.val ≤ k.val then
                  if hr : t.val + 1 + row.val < n then
                    if hc : t.val + 1 + col.val < n then
                      bk.evalWire x (signExtWire n N hn ⟨t.val + 1 + row.val, hr⟩ ⟨t.val + 1 + col.val, hc⟩ bit)
                    else false
                  else false
                else if s.val = k.val + 1 then
                  if col.val = 0 then
                    if hr : t.val + 1 + row.val < n then
                      bk.evalWire x (signExtWire n N hn ⟨t.val + 1 + row.val, hr⟩ t bit)
                    else false
                  else false
                else if row.val = col.val then decide (bit.val = 0) else false := by
              intro bit; dsimp only [intDetToItMatQuadArgs]
              obtain ⟨hdivS, hmodS⟩ := flat4_div_mod s row col bit
              obtain ⟨hd1, hm1, hd2, hm2⟩ := flat3_div_mod row col bit
              have hbitF : (⟨(s.val * (N * N * N) + ((row.val * N + col.val) * N + bit.val)) %
                  (N * N * N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = bit :=
                Fin.ext (by dsimp only; rw [hmodS, hm1])
              have hR : (s.val * (N * N * N) + ((row.val * N + col.val) * N + bit.val)) %
                  (N * N * N) / N / N = row.val := by rw [hmodS, hd1, hd2]
              have hC : (s.val * (N * N * N) + ((row.val * N + col.val) * N + bit.val)) %
                  (N * N * N) / N % N = col.val := by rw [hmodS, hd1, hm2]
              have hB : (s.val * (N * N * N) + ((row.val * N + col.val) * N + bit.val)) %
                  (N * N * N) % N = bit.val := by rw [hmodS, hm1]
              dsimp only [N] at hdivS hR hC hB ⊢
              simp only [hdivS, hR, hC, hB]
              split_ifs <;> simp_all
            rw [show (fun bit : Fin N => bk.evalWire x (intDetToItMatQuadArgs n hn wF wT t k _)) = _ from
              funext hbits]
            by_cases hs0 : s.val = 0
            · simp only [hs0, ↓reduceIte, padSquareMat, berkRow, berkTrailingSubmat, Matrix.of_apply]
              by_cases hr0 : row.val = 0
              · simp only [hr0, Nat.zero_lt_one, ↓reduceIte, ↓reduceDIte]
                by_cases hc : t.val + 1 + col.val < n
                · have hc' : col.val < n - 1 - t.val := by omega
                  simp only [hc, hc', ↓reduceDIte]; rw [hse]
                  congr 1; exact Fin.ext (by simp; omega)
                · have hc' : ¬ (col.val < n - 1 - t.val) := by omega
                  simp only [hc, hc', ↓reduceDIte]; exact bitsToInt_zero N
              · have hr1 : ¬ (row.val < 1) := by omega
                simp only [hr0, hr1, ↓reduceIte, ↓reduceDIte]; exact bitsToInt_zero N
            · simp only [hs0, ↓reduceIte]
              by_cases hsk : s.val ≤ k.val
              · simp only [hsk, ↓reduceIte, padSquareMat, berkMinor, berkTrailingSubmat, Matrix.of_apply,
                  Matrix.submatrix_apply]
                by_cases hr : t.val + 1 + row.val < n
                · have hr' : row.val < n - 1 - t.val := by omega
                  simp only [hr, hr', ↓reduceDIte]
                  by_cases hc : t.val + 1 + col.val < n
                  · have hc' : col.val < n - 1 - t.val := by omega
                    simp only [hc, hc', ↓reduceDIte]; rw [hse]
                    congr 1 <;> exact Fin.ext (by simp; omega)
                  · have hc' : ¬ (col.val < n - 1 - t.val) := by omega
                    simp only [hc, hc', ↓reduceDIte]; exact bitsToInt_zero N
                · have hr' : ¬ (row.val < n - 1 - t.val) := by omega
                  simp only [hr, hr', ↓reduceDIte]; exact bitsToInt_zero N
              · simp only [hsk, ↓reduceIte]
                by_cases hsk1 : s.val = k.val + 1
                · simp only [hsk1, ↓reduceIte, padSquareMat, berkCol, berkTrailingSubmat, Matrix.of_apply]
                  by_cases hc0 : col.val = 0
                  · simp only [hc0, Nat.zero_lt_one, ↓reduceIte, ↓reduceDIte]
                    by_cases hr : t.val + 1 + row.val < n
                    · have hr' : row.val < n - 1 - t.val := by omega
                      simp only [hr, hr', ↓reduceDIte]; rw [hse]
                      congr 1; exact Fin.ext (by simp; omega)
                    · have hr' : ¬ (row.val < n - 1 - t.val) := by omega
                      simp only [hr, hr', ↓reduceDIte]; exact bitsToInt_zero N
                  · have hc1 : ¬ (col.val < 1) := by omega
                    by_cases hr' : row.val < n - 1 - t.val <;>
                      simp only [hc0, hc1, hr', ↓reduceIte, ↓reduceDIte, bitsToInt_zero]
                · simp only [hsk1, ↓reduceIte, Matrix.one_apply]
                  by_cases hrc : row.val = col.val
                  · have hfeq : row = col := Fin.ext hrc
                    simp only [hfeq, ↓reduceIte]; exact bitsToInt_one hNge2
                  · have hfne : row ≠ col := fun h => hrc (congrArg Fin.val h)
                    simp only [hrc, hfne, ↓reduceIte]; exact bitsToInt_zero N
          have hListProd : ((List.finRange N).map fun s : Fin N =>
              decodeIntMat N N (fun idx => bk.evalWire x (intDetToItMatQuadArgs n hn wF wT t k
                ⟨s.val * (N * N * N) + idx.val, by
                  have hs := s.isLt; have hi := idx.isLt
                  have h1' : (s.val + 1) * (N * N * N) ≤ N * (N * N * N) := Nat.mul_le_mul_right _ hs
                  have h2' : (s.val + 1) * (N * N * N) = s.val * (N * N * N) + N * N * N := by ring
                  change _ < N * (N * N * N); omega⟩))).prod =
              ([padSquareMat N (berkRow (berkTrailingSubmat A t))] ++
                List.replicate k.val (padSquareMat N (berkMinor (berkTrailingSubmat A t))) ++
                [padSquareMat N (berkCol (berkTrailingSubmat A t))]).prod := by
            rw [List.map_congr_left (fun s _ => hAs s)]
            let f : Nat → Matrix (Fin N) (Fin N) ℤ := fun s =>
              if s = 0 then padSquareMat N (berkRow (berkTrailingSubmat A t))
              else if s ≤ k.val then padSquareMat N (berkMinor (berkTrailingSubmat A t))
              else if s = k.val + 1 then padSquareMat N (berkCol (berkTrailingSubmat A t))
              else 1
            have hrange : (List.finRange N).map (fun s : Fin N => f s.val) =
                (List.range N).map f := List.ext_getElem (by simp) fun i hi _ => by simp
            rw [hrange]
            have hsplit : List.range N = [0] ++ (List.range k.val).map (· + 1) ++
                [k.val + 1] ++ (List.range (N - (k.val + 2))).map (· + (k.val + 2)) := by
              have hNeq : N = (k.val + 2) + (N - (k.val + 2)) := by have := k.isLt; dsimp only [N]; omega
              conv_lhs => rw [hNeq, List.range_add]
              rw [show k.val + 2 = (k.val + 1) + 1 by omega, List.range_succ,
                show k.val + 1 = 1 + k.val by omega, List.range_add]
              simp [List.range_one, List.append_assoc, Nat.add_comm]
            rw [hsplit]; simp only [List.map_append, List.map_singleton, List.map_map, List.prod_append,
              List.prod_singleton]
            have h0f : f 0 = padSquareMat N (berkRow (berkTrailingSubmat A t)) := by simp [f]
            have h1f : (List.range k.val).map (f ∘ (· + 1)) =
                List.replicate k.val (padSquareMat N (berkMinor (berkTrailingSubmat A t))) := by
              apply List.ext_getElem (by simp) fun i hi _ => by
                simp only [List.getElem_map, List.getElem_range, Function.comp_def, List.getElem_replicate]
                dsimp only [f]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
                have hi' : i < k.val := by simpa using hi
                simp [show i + 1 ≤ k.val by omega]
            have h2f : f (k.val + 1) = padSquareMat N (berkCol (berkTrailingSubmat A t)) := by
              dsimp only [f]; simp
            have h3f : ((List.range (N - (k.val + 2))).map (f ∘ (· + (k.val + 2)))).prod = 1 := by
              have : (List.range (N - (k.val + 2))).map (f ∘ (· + (k.val + 2))) =
                  List.replicate (N - (k.val + 2)) 1 := by
                apply List.ext_getElem (by simp) fun i _ _ => by
                  simp only [List.getElem_map, List.getElem_range, Function.comp_def, List.getElem_replicate]
                  simp [f, show ¬ (i + (k.val + 2) ≤ k.val) by omega,
                    show i + (k.val + 2) ≠ k.val + 1 by omega]
              rw [this, List.prod_replicate, one_pow]
            rw [h0f, h1f, h2f, h3f, Matrix.mul_one]
          have hlowZ : bitsToZMod (fun b => p.1.evalWire x (lowBits b)) =
              (((berkRow (berkTrailingSubmat A t) * (berkMinor (berkTrailingSubmat A t)) ^ k.val *
                berkCol (berkTrailingSubmat A t)) 0 0 : ℤ) : ZMod (2 ^ W)) := by
            have hbitsEq : (fun b : Fin W => p.1.evalWire x (lowBits b)) =
                intToBits W ((berkRow (berkTrailingSubmat A t) *
                  (berkMinor (berkTrailingSubmat A t)) ^ k.val *
                  berkCol (berkTrailingSubmat A t)) 0 0) := by
              funext b; dsimp only [lowBits]; rw [hor.2.2 x]
              have hitEv : itMatProdProblem.eval N
                    (fun i => bk.evalWire x (intDetToItMatQuadArgs n hn wF wT t k i))
                    ⟨b.val, lt_of_lt_of_le (lt_of_lt_of_le b.isLt hWle) (by
                      dsimp only [itMatProdProblem]; have : 1 ≤ N * N := by dsimp only [N]; nlinarith
                      have h1' : 1 * detOutBits N ≤ (N * N) * detOutBits N := Nat.mul_le_mul_right _ this; omega)⟩ =
                  intToBits (detOutBits N) (((List.finRange N).map fun s : Fin N =>
                    decodeIntMat N N (fun idx => bk.evalWire x (intDetToItMatQuadArgs n hn wF wT t k
                      ⟨s.val * (N * N * N) + idx.val, by
                        have hs := s.isLt; have hi := idx.isLt
                        have h1' : (s.val + 1) * (N * N * N) ≤ N * (N * N * N) := Nat.mul_le_mul_right _ hs
                        have h2' : (s.val + 1) * (N * N * N) = s.val * (N * N * N) + N * N * N := by ring
                        change _ < N * (N * N * N); omega⟩))).prod ⟨0, by omega⟩ ⟨0, by omega⟩)
                    ⟨b.val, lt_of_lt_of_le b.isLt hWle⟩ := by
                show encodeIntMat N (detOutBits N) _ _ = _
                dsimp only [encodeIntMat]
                have hWN : detOutBits N ≠ 0 := by dsimp only [detOutBits]; omega
                have hNne : N ≠ 0 := by omega
                have hltWN : b.val < detOutBits N := lt_of_lt_of_le b.isLt hWle
                simp only [hWN, hNne, ↓reduceDIte, Nat.div_eq_of_lt hltWN, Nat.zero_div, Nat.zero_mod,
                  Nat.mod_eq_of_lt hltWN]
              rw [hitEv, hListProd, ← berkQuad_eq_padProd (by omega : 1 ≤ N)
                (by dsimp only [N]; omega : n - 1 - t.val ≤ N) (berkTrailingSubmat A t) k.val]
              exact intToBits_truncate hWle _ b
            rw [hbitsEq]; exact bitsToZMod_zmodToBits _
          rw [hlowZ]
          have hhom : ((berkRow (berkTrailingSubmat A t) * (berkMinor (berkTrailingSubmat A t)) ^ k.val *
                berkCol (berkTrailingSubmat A t)) 0 0 : ZMod (2 ^ W)) =
              (berkRow (berkTrailingSubmat Amod t) * (berkMinor (berkTrailingSubmat Amod t)) ^ k.val *
                berkCol (berkTrailingSubmat Amod t)) 0 0 := by
            let φ := Int.castRingHom (ZMod (2 ^ W))
            have h1' : berkRow (berkTrailingSubmat Amod t) = (berkRow (berkTrailingSubmat A t)).map φ := rfl
            have h2' : berkMinor (berkTrailingSubmat Amod t) = φ.mapMatrix (berkMinor (berkTrailingSubmat A t)) := rfl
            have h3' : berkCol (berkTrailingSubmat Amod t) = (berkCol (berkTrailingSubmat A t)).map φ := rfl
            rw [h1', h2', h3', ← map_pow]
            have h2m : φ.mapMatrix ((berkMinor (berkTrailingSubmat A t)) ^ k.val) =
                ((berkMinor (berkTrailingSubmat A t)) ^ k.val).map φ := rfl
            rw [h2m, ← Matrix.map_mul, ← Matrix.map_mul]; rfl
          rw [hhom])
      exact ⟨hc.1, hc.2⟩)
  have htot := (((toOracleBounds h0.1).trans (toOracleBounds h1.1)).trans
    (toOracleBounds h2.1)).trans h3.1
  refine ⟨htot.mono (by omega) (by dsimp only [D_s1, D_neg]; omega),
    h0.2.1.mono ((h1.1.pref.trans h2.1.pref).trans h3.1.pref) (by omega),
    h1.2.1.mono (h2.1.pref.trans h3.1.pref) (by omega),
    fun x => (NCBuilder.evalWire_of_isPrefix ((h1.1.pref.trans h2.1.pref).trans h3.1.pref) x h0.2.1.1).trans (h0.2.2 x),
    fun x => (NCBuilder.evalWire_of_isPrefix (h2.1.pref.trans h3.1.pref) x h1.2.1.1).trans (h1.2.2 x),
    fun t b => ((h2.2 t).1 b).mono h3.1.pref (by dsimp only [D_s1, D_neg]; omega),
    fun t k b => (h3.2 t k).1 b,
    fun x t => by
      rw [show (fun b => _) = (fun b => _) from funext fun b =>
        NCBuilder.evalWire_of_isPrefix h3.1.pref x ((h2.2 t).1 b).1]
      exact (h2.2 t).2 x,
    fun x t k => (h3.2 t k).2 x⟩

private def intDetToItMatStage2Args (n : Nat) (wF wT : WireRef (n * n * n))
    (negD : Fin n → Fin (detOutBits n) → WireRef (n * n * n))
    (negQ : Fin n → Fin n → Fin (detOutBits n) → WireRef (n * n * n))
    (idx : Fin ((detOutBits n + n + 2) *
      ((detOutBits n + n + 2) * (detOutBits n + n + 2) * (detOutBits n + n + 2)))) :
    WireRef (n * n * n) :=
  let W := detOutBits n; let N₂ := W + n + 2
  have hN₂ : 0 < N₂ := by dsimp only [N₂, W, detOutBits]; omega
  let matIdx := idx.val / (N₂ * N₂ * N₂)
  let rem := idx.val % (N₂ * N₂ * N₂)
  let cell := rem / N₂; let row := cell / N₂; let col := cell % N₂
  let bit := rem % N₂
  if ht : matIdx < n then
    let m := n - 1 - matIdx
    if row < m + 2 ∧ col < m + 1 then
      if row < col then wF
      else if row = col then (if bit = 0 then wT else wF)
      else if row = col + 1 then
        if hb : bit < W then negD ⟨matIdx, ht⟩ ⟨bit, hb⟩ else wF
      else if hk : row - col - 2 < n then
        if hb : bit < W then negQ ⟨matIdx, ht⟩ ⟨row - col - 2, hk⟩ ⟨bit, hb⟩ else wF
      else wF
    else wF
  else if row = col then (if bit = 0 then wT else wF) else wF

private theorem detOutBits_le_of_le {a b : Nat} (h : a ≤ b) : detOutBits a ≤ detOutBits b := by
  dsimp only [detOutBits]
  have h1 : a * a ≤ b * b := Nat.mul_le_mul h h
  have h2 : 2 * a * a = 2 * (a * a) := by ring
  have h3 : 2 * b * b = 2 * (b * b) := by ring
  omega

private theorem intDetToItMat_hltIdx {n : Nat} (j : Fin (detOutBits n)) :
    let W := detOutBits n; let N₂ := W + n + 2
    (n * N₂ + 0) * detOutBits N₂ + j.val < N₂ * N₂ * detOutBits N₂ := by
  dsimp only
  let N₂ := detOutBits n + n + 2
  have hj : j.val < detOutBits N₂ :=
    lt_of_lt_of_le j.isLt (detOutBits_le_of_le (by dsimp only [N₂, detOutBits]; omega))
  have hcell : n * N₂ + 1 ≤ N₂ * N₂ :=
    Nat.mul_lt_mul_of_pos_right (by dsimp only [N₂, detOutBits]; omega) (by dsimp only [N₂, detOutBits]; omega)
  have h1 := Nat.mul_le_mul_right (detOutBits N₂) hcell
  have h2 : (n * N₂ + 1) * detOutBits N₂ = n * N₂ * detOutBits N₂ + detOutBits N₂ := by ring
  change (n * N₂ + 0) * detOutBits N₂ + j.val < N₂ * N₂ * detOutBits N₂
  simp only [Nat.add_zero]; omega

private def intDetToItMatCirc (n : Nat) :
    NCOracleCircuit itMatProdProblem (n * n * n) (detOutBits n) :=
  if hn : n = 0 then
    let r0 := (NCBuilder.empty itMatProdProblem (n * n * n)).emitConst false
    let r1 := r0.1.emitConst true
    r1.1.toCircuit fun j => if j.val = 0 then r1.2 else r0.2
  else
    let W := detOutBits n; let N₂ := W + n + 2
    let st := intDetToItMatStage1 n hn
    let r4 := st.1.emitOracle N₂ (intDetToItMatStage2Args n st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2)
    let entryBits : Fin W → WireRef (n * n * n) :=
      fun j => r4.2 ⟨(n * N₂ + 0) * detOutBits N₂ + j.val, intDetToItMat_hltIdx j⟩
    if n % 2 = 0 then r4.1.toCircuit entryBits
    else
      let r5 := emitNegMod r4.1 entryBits
      r5.1.toCircuit r5.2

private theorem bitsToInt_zeroExt_cast {W N : Nat} (hWN : W < N) (bs : Fin W → Bool) :
    ((bitsToInt (fun t : Fin N => if ht : t.val < W then bs ⟨t.val, ht⟩ else false) : ℤ) : ZMod (2 ^ W)) =
      bitsToZMod bs := by
  have htop : (if ht : N - 1 < W then bs ⟨N - 1, ht⟩ else false) = false := by
    simp [show ¬ (N - 1 < W) by omega]
  have hnat : bitsToNat (fun t : Fin N => if ht : t.val < W then bs ⟨t.val, ht⟩ else false) = bitsToNat bs := by
    have hbits : (fun t : Fin N => if ht : t.val < W then bs ⟨t.val, ht⟩ else false) =
        natToBits N (bitsToNat bs) := by
      funext t; dsimp only [natToBits]
      by_cases ht : t.val < W
      · simp only [ht, ↓reduceDIte]; exact (testBit_bitsToNat bs ⟨t.val, ht⟩).symm
      · simp only [ht, ↓reduceDIte]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToNat_lt bs)
          (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    rw [hbits, bitsToNat_natToBits]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (bitsToNat_lt bs) (Nat.pow_le_pow_right (by decide) (by omega)))
  dsimp only [bitsToInt]
  simp only [show N ≠ 0 by omega, ↓reduceDIte, htop, Bool.false_eq_true, ↓reduceIte, hnat]
  dsimp only [bitsToZMod]; push_cast; rfl

private theorem intDetToItMatStage2_factor {n : Nat} (hn : n ≠ 0)
    (x : Fin (n * n * n) → Bool) (s : Fin (detOutBits n + n + 2)) :
    let W := detOutBits n; let N₂ := W + n + 2
    let st := intDetToItMatStage1 n hn
    let args2 := intDetToItMatStage2Args n st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2
    let Amod : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) :=
      Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))
    (Int.castRingHom (ZMod (2 ^ W))).mapMatrix
      (decodeIntMat N₂ N₂ (fun idx => st.1.evalWire x (args2
        ⟨s.val * (N₂ * N₂ * N₂) + idx.val, by
          have hs := s.isLt; have hi := idx.isLt
          have h1' : (s.val + 1) * (N₂ * N₂ * N₂) ≤ N₂ * (N₂ * N₂ * N₂) := Nat.mul_le_mul_right _ hs
          have h2' : (s.val + 1) * (N₂ * N₂ * N₂) = s.val * (N₂ * N₂ * N₂) + N₂ * N₂ * N₂ := by ring
          change _ < N₂ * (N₂ * N₂ * N₂); omega⟩))) =
      if hs : s.val < n then padSquareMat N₂ (berkowitzPaddedToeplitz Amod ⟨s.val, hs⟩) else 1 := by
  dsimp only
  have hst := intDetToItMatStage1_spec hn
  let W := detOutBits n; let N₂ := W + n + 2
  let st := intDetToItMatStage1 n hn
  let b3 := st.1; let wF := st.2.1; let wT := st.2.2.1
  let negD := st.2.2.2.1; let negQ := st.2.2.2.2
  let args2 := intDetToItMatStage2Args n wF wT negD negQ
  let Amod : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) :=
    Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))
  have hN₂ge2 : 2 ≤ N₂ := by dsimp only [N₂, W, detOutBits]; omega
  have hWN : W < N₂ := by dsimp only [N₂]; omega
  ext row col
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, decodeIntMat, Matrix.of_apply]
  have hbits : ∀ bit : Fin N₂, b3.evalWire x (args2
      ⟨s.val * (N₂ * N₂ * N₂) + ((row.val * N₂ + col.val) * N₂ + bit.val), by
        have hs : s.val < N₂ := s.isLt
        have h3' : (row.val * N₂ + col.val) * N₂ + bit.val < N₂ * N₂ * N₂ := flat3_lt row col bit
        have h1' : (s.val + 1) * (N₂ * N₂ * N₂) ≤ N₂ * (N₂ * N₂ * N₂) := Nat.mul_le_mul_right _ hs
        have h2' : (s.val + 1) * (N₂ * N₂ * N₂) = s.val * (N₂ * N₂ * N₂) + N₂ * N₂ * N₂ := by ring
        change _ < N₂ * (N₂ * N₂ * N₂); omega⟩) =
      if hs : s.val < n then
        if row.val < n - 1 - s.val + 2 ∧ col.val < n - 1 - s.val + 1 then
          if row.val < col.val then false
          else if row.val = col.val then decide (bit.val = 0)
          else if row.val = col.val + 1 then
            if hb : bit.val < W then b3.evalWire x (negD ⟨s.val, hs⟩ ⟨bit.val, hb⟩) else false
          else if hk : row.val - col.val - 2 < n then
            if hb : bit.val < W then b3.evalWire x (negQ ⟨s.val, hs⟩ ⟨row.val - col.val - 2, hk⟩ ⟨bit.val, hb⟩)
            else false
          else false
        else false
      else if row.val = col.val then decide (bit.val = 0) else false := by
    intro bit; dsimp only [args2, intDetToItMatStage2Args]
    have heF : st.1.evalWire x st.2.1 = false := hst.2.2.2.1 x
    have heT : st.1.evalWire x st.2.2.1 = true := hst.2.2.2.2.1 x
    obtain ⟨hdivS, hmodS⟩ := flat4_div_mod (N := N₂) s row col bit
    obtain ⟨hd1, hm1, hd2, hm2⟩ := flat3_div_mod (N := N₂) row col bit
    have hR : (s.val * (N₂ * N₂ * N₂) + ((row.val * N₂ + col.val) * N₂ + bit.val)) %
        (N₂ * N₂ * N₂) / N₂ / N₂ = row.val := by rw [hmodS, hd1, hd2]
    have hC : (s.val * (N₂ * N₂ * N₂) + ((row.val * N₂ + col.val) * N₂ + bit.val)) %
        (N₂ * N₂ * N₂) / N₂ % N₂ = col.val := by rw [hmodS, hd1, hm2]
    have hB : (s.val * (N₂ * N₂ * N₂) + ((row.val * N₂ + col.val) * N₂ + bit.val)) %
        (N₂ * N₂ * N₂) % N₂ = bit.val := by rw [hmodS, hm1]
    dsimp only [N₂, W, b3, wF, wT, negD, negQ] at hdivS hR hC hB ⊢
    simp only [hdivS, hR, hC, hB]
    by_cases hs : s.val < n
    · simp only [hs, ↓reduceDIte]
      by_cases hbd : row.val < n - 1 - s.val + 2 ∧ col.val < n - 1 - s.val + 1
      · simp only [hbd.1, hbd.2, and_self, ↓reduceIte]
        by_cases hlt : row.val < col.val
        · simp only [hlt, ↓reduceIte]; exact heF
        · simp only [hlt, ↓reduceIte]
          by_cases heq : row.val = col.val
          · simp only [heq, ↓reduceIte]
            by_cases hb0 : bit.val = 0 <;>
              (simp only [hb0, ↓reduceIte, decide_true, decide_false]; first | exact heT | exact heF)
          · simp only [heq, ↓reduceIte]
            by_cases hs1 : row.val = col.val + 1
            · simp only [hs1, ↓reduceIte]
              by_cases hb : bit.val < detOutBits n <;> (simp only [hb, ↓reduceDIte]; try exact heF)
            · simp only [hs1, ↓reduceIte]
              by_cases hk : row.val - col.val - 2 < n
              · simp only [hk, ↓reduceDIte]
                by_cases hb : bit.val < detOutBits n <;> (simp only [hb, ↓reduceDIte]; try exact heF)
              · simp only [hk, ↓reduceDIte]; exact heF
      · simp only [hbd, ↓reduceIte]; exact heF
    · simp only [hs, ↓reduceDIte]
      by_cases heq : row.val = col.val
      · simp only [heq, ↓reduceIte]
        by_cases hb0 : bit.val = 0 <;>
          (simp only [hb0, ↓reduceIte, decide_true, decide_false]; first | exact heT | exact heF)
      · simp only [heq, ↓reduceIte]; exact heF
  rw [show (fun bit : Fin N₂ => st.1.evalWire x (intDetToItMatStage2Args n st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 _)) =
      _ from funext hbits]
  by_cases hs : s.val < n
  · simp only [hs, ↓reduceDIte, padSquareMat, berkowitzPaddedToeplitz, berkowitzToeplitz, Matrix.of_apply]
    by_cases hbd : row.val < n - 1 - s.val + 2 ∧ col.val < n - 1 - s.val + 1
    · have hrn1 : row.val < n + 1 := by omega
      have hcn1 : col.val < n + 1 := by omega
      simp only [hrn1, hcn1, hbd.1, hbd.2, and_self, ↓reduceIte, ↓reduceDIte]
      by_cases hlt : row.val < col.val
      · simp only [hlt, ↓reduceIte]; rw [bitsToInt_zero]; exact Int.cast_zero
      · simp only [hlt, ↓reduceIte]
        by_cases heq : row.val = col.val
        · simp only [heq, ↓reduceIte]; rw [bitsToInt_one hN₂ge2]; exact Int.cast_one
        · simp only [heq, ↓reduceIte]
          by_cases hs1 : row.val = col.val + 1
          · simp only [hs1, ↓reduceIte, berkTrailingSubmat, Matrix.of_apply, Fin.val_zero, Nat.add_zero]
            exact (bitsToInt_zeroExt_cast hWN _).trans (hst.2.2.2.2.2.2.2.1 x ⟨s.val, hs⟩)
          · have hklt : row.val - col.val - 2 < n := by omega
            simp only [hs1, hklt, ↓reduceIte, ↓reduceDIte]
            exact (bitsToInt_zeroExt_cast hWN _).trans
              (hst.2.2.2.2.2.2.2.2 x ⟨s.val, hs⟩ ⟨row.val - col.val - 2, hklt⟩)
    · simp only [hbd, ↓reduceIte]; rw [bitsToInt_zero, map_zero]
      by_cases hrn1 : row.val < n + 1
      · by_cases hcn1 : col.val < n + 1
        · by_cases h1 : row.val < n - 1 - s.val + 2
          · have h2 : ¬ (col.val < n - 1 - s.val + 1) := fun h => hbd ⟨h1, h⟩
            simp only [hrn1, hcn1, h1, h2, ↓reduceDIte]
          · simp only [hrn1, hcn1, h1, ↓reduceDIte]
        · simp only [hrn1, hcn1, ↓reduceDIte]
      · simp only [hrn1, ↓reduceDIte]
  · simp only [hs, ↓reduceDIte, Matrix.one_apply]
    by_cases hrc : row.val = col.val
    · have hfeq : row = col := Fin.ext hrc
      simp only [hfeq, ↓reduceIte]; rw [bitsToInt_one hN₂ge2]; exact Int.cast_one
    · have hfne : row ≠ col := fun h => hrc (congrArg Fin.val h)
      simp only [hrc, hfne, ↓reduceIte]; rw [bitsToInt_zero]; exact Int.cast_zero

private theorem intDetToItMat_args2Ok {n : Nat} (hn : n ≠ 0) :
    let W := detOutBits n; let N₁ := n + 2; let st := intDetToItMatStage1 n hn
    let D_s1 := oracleGateDepth (N₁ * (N₁ * N₁ * N₁)) + 2 * Nat.log2 W + 10
    ∀ idx, st.1.WireOk D_s1 (intDetToItMatStage2Args n st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 idx) := by
  dsimp only; intro idx; have hst := intDetToItMatStage1_spec hn
  dsimp only [intDetToItMatStage2Args]
  split_ifs <;> first
    | exact hst.2.1 | exact hst.2.2.1 | exact hst.2.2.2.2.2.1 _ _ | exact hst.2.2.2.2.2.2.1 _ _ _

private theorem intDetToItMat_eval {n : Nat} (hn : n ≠ 0) (x : Fin (n * n * n) → Bool) :
    (intDetToItMatCirc n).eval x = intDetProblem.eval n x := by
  set W := detOutBits n; set N₁ := n + 2; set N₂ := W + n + 2
  have hWle : W ≤ detOutBits N₂ := detOutBits_le_of_le (by dsimp only [N₂, W, detOutBits]; omega)
  set st := intDetToItMatStage1 n hn
  set b3 := st.1; set wF := st.2.1; set wT := st.2.2.1
  set negD := st.2.2.2.1; set negQ := st.2.2.2.2
  set D_s1 := oracleGateDepth (N₁ * (N₁ * N₁ * N₁)) + 2 * Nat.log2 W + 10
  let args2 := intDetToItMatStage2Args n wF wT negD negQ
  have hor2 := emitOracle_bounds b3 N₂ (D := D_s1) args2 (intDetToItMat_args2Ok hn)
  set b4 := (b3.emitOracle N₂ args2).1; set out4 := (b3.emitOracle N₂ args2).2
  let entryBits : Fin W → WireRef (n * n * n) :=
    fun j => out4 ⟨(n * N₂ + 0) * detOutBits N₂ + j.val, intDetToItMat_hltIdx j⟩
  set Amod : Matrix (Fin n) (Fin n) (ZMod (2 ^ W)) :=
    Matrix.of fun r c => ((decodeIntMat n n x r c : ℤ) : ZMod (2 ^ W))
  have hProdEval : bitsToZMod (fun j => b4.evalWire x (entryBits j)) =
      ((List.finRange n).map (berkowitzPaddedToeplitz Amod)).prod (Fin.last n) 0 := by
    let φ := Int.castRingHom (ZMod (2 ^ W))
    let Mlist : List (Matrix (Fin N₂) (Fin N₂) ℤ) := (List.finRange N₂).map fun s : Fin N₂ =>
      decodeIntMat N₂ N₂ (fun idx => b3.evalWire x (args2
        ⟨s.val * (N₂ * N₂ * N₂) + idx.val, by
          have hs := s.isLt; have hi := idx.isLt
          have h1' : (s.val + 1) * (N₂ * N₂ * N₂) ≤ N₂ * (N₂ * N₂ * N₂) := Nat.mul_le_mul_right _ hs
          have h2' : (s.val + 1) * (N₂ * N₂ * N₂) = s.val * (N₂ * N₂ * N₂) + N₂ * N₂ * N₂ := by ring
          change _ < N₂ * (N₂ * N₂ * N₂); omega⟩))
    have hEntryZ : bitsToZMod (fun j => b4.evalWire x (entryBits j)) =
        (Mlist.prod ⟨n, by dsimp only [N₂, W, detOutBits]; omega⟩
          ⟨0, by dsimp only [N₂, W, detOutBits]; omega⟩ : ZMod (2 ^ W)) := by
      have heq : (fun j : Fin W => b4.evalWire x (entryBits j)) =
          intToBits W (Mlist.prod ⟨n, by dsimp only [N₂, W, detOutBits]; omega⟩
            ⟨0, by dsimp only [N₂, W, detOutBits]; omega⟩) := by
        funext j; dsimp only [entryBits]; rw [hor2.2.2 x]
        have hitEv : itMatProdProblem.eval N₂ (fun i => b3.evalWire x (args2 i))
              ⟨(n * N₂ + 0) * detOutBits N₂ + j.val, intDetToItMat_hltIdx j⟩ =
            intToBits (detOutBits N₂) (Mlist.prod ⟨n, by dsimp only [N₂, W, detOutBits]; omega⟩
              ⟨0, by dsimp only [N₂, W, detOutBits]; omega⟩) ⟨j.val, lt_of_lt_of_le j.isLt hWle⟩ := by
          show encodeIntMat N₂ (detOutBits N₂) Mlist.prod _ = _
          dsimp only [encodeIntMat]
          have hW2pos : 0 < detOutBits N₂ := by dsimp only [detOutBits]; omega
          have hN2pos : 0 < N₂ := by dsimp only [N₂, W, detOutBits]; omega
          have hjlt : j.val < detOutBits N₂ := lt_of_lt_of_le j.isLt hWle
          have hd1 : ((n * N₂ + 0) * detOutBits N₂ + j.val) / detOutBits N₂ = n * N₂ := by
            rw [Nat.mul_comm _ (detOutBits N₂), Nat.mul_add_div hW2pos, Nat.div_eq_of_lt hjlt]; simp
          have hm1 : ((n * N₂ + 0) * detOutBits N₂ + j.val) % detOutBits N₂ = j.val := by
            rw [Nat.mul_comm _ (detOutBits N₂), Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
          have hd2 : (n * N₂) / N₂ = n := Nat.mul_div_cancel n hN2pos
          have hm2 : (n * N₂) % N₂ = 0 := Nat.mul_mod_left n N₂
          simp only [show detOutBits N₂ ≠ 0 by omega, show N₂ ≠ 0 by omega, ↓reduceDIte,
            hd1, hm1, hd2, hm2]
        rw [hitEv]; exact intToBits_truncate hWle _ j
      rw [heq]; exact bitsToZMod_zmodToBits _
    rw [hEntryZ]
    have hmapProd : φ.mapMatrix Mlist.prod = (Mlist.map φ.mapMatrix).prod := by
      clear hEntryZ; induction Mlist with
      | nil => simp
      | cons M tl ih => simp only [List.map_cons, List.prod_cons, map_mul, ih]
    have hEntryMap : (Mlist.prod ⟨n, by dsimp only [N₂, W, detOutBits]; omega⟩
          ⟨0, by dsimp only [N₂, W, detOutBits]; omega⟩ : ZMod (2 ^ W)) =
        (Mlist.map φ.mapMatrix).prod ⟨n, by dsimp only [N₂, W, detOutBits]; omega⟩
          ⟨0, by dsimp only [N₂, W, detOutBits]; omega⟩ := by
      rw [← hmapProd]; rfl
    rw [hEntryMap]
    have hMlistMap : Mlist.map φ.mapMatrix =
        ((List.finRange n).map fun t : Fin n => padSquareMat N₂ (berkowitzPaddedToeplitz Amod t)) ++
        List.replicate (N₂ - n) 1 := by
      apply List.ext_getElem (by simp [Mlist]; dsimp only [N₂, W, detOutBits]; omega)
      intro i hi _
      have hiN₂ : i < N₂ := by simpa [Mlist] using hi
      dsimp only [Mlist]
      rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
      simp only [Fin.val_cast]
      have hfac : φ.mapMatrix (decodeIntMat N₂ N₂ (fun idx => b3.evalWire x (args2
          ⟨i * (N₂ * N₂ * N₂) + idx.val, by
            have h1' : (i + 1) * (N₂ * N₂ * N₂) ≤ N₂ * (N₂ * N₂ * N₂) := Nat.mul_le_mul_right _ hiN₂
            have h2' : (i + 1) * (N₂ * N₂ * N₂) = i * (N₂ * N₂ * N₂) + N₂ * N₂ * N₂ := by ring
            have := idx.isLt; change _ < N₂ * (N₂ * N₂ * N₂); omega⟩))) =
          if hs : i < n then padSquareMat N₂ (berkowitzPaddedToeplitz Amod ⟨i, hs⟩) else 1 :=
        intDetToItMatStage2_factor hn x ⟨i, hiN₂⟩
      rw [hfac]
      by_cases hin : i < n
      · rw [List.getElem_append_left (by simp; omega)]; simp [hin]
      · rw [List.getElem_append_right (by simp; omega)]; simp [hin]
    rw [hMlistMap, List.prod_append, List.prod_replicate, one_pow, Matrix.mul_one]
    have hpadProd : ∀ (ls : List (Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod (2 ^ W)))),
        ls ≠ [] → (ls.map (padSquareMat N₂)).prod = padSquareMat N₂ ls.prod := by
      intro ls hne
      induction ls with
      | nil => exact absurd rfl hne
      | cons M tl ih =>
          cases tl with
          | nil => simp
          | cons M2 tl2 =>
              rw [List.map_cons, List.prod_cons, List.prod_cons, ih (by simp),
                padSquareMat_mul_padSquareMat (by dsimp only [N₂, W, detOutBits]; omega)]
    have hmap2 : ((List.finRange n).map fun t : Fin n => padSquareMat N₂ (berkowitzPaddedToeplitz Amod t)) =
        ((List.finRange n).map (berkowitzPaddedToeplitz Amod)).map (padSquareMat N₂) := by
      rw [List.map_map]; rfl
    rw [hmap2, hpadProd _ (by simp [hn])]
    dsimp only [padSquareMat, Matrix.of_apply]
    simp only [show n < n + 1 by omega, show (0 : Nat) < n + 1 by omega, ↓reduceDIte]; rfl
  have hDetMod : ((-1 : ZMod (2 ^ W)) ^ n) *
      ((List.finRange n).map (berkowitzPaddedToeplitz Amod)).prod (Fin.last n) 0 =
      (((decodeIntMat n n x).det : ℤ) : ZMod (2 ^ W)) := by
    rw [← berkowitz_det_eq_prod_entry]
    have hmap : Amod = (Int.castRingHom (ZMod (2 ^ W))).mapMatrix (decodeIntMat n n x) := rfl
    rw [hmap, ← RingHom.map_det]; rfl
  by_cases hev : n % 2 = 0
  · have hcircEq : intDetToItMatCirc n = b4.toCircuit entryBits := by
      dsimp only [intDetToItMatCirc]; simp only [hn, hev, ↓reduceDIte, ↓reduceIte]; rfl
    funext j; rw [hcircEq]
    dsimp only [intDetProblem, intToBits, NCOracleCircuit.eval, NCBuilder.toCircuit]
    have hz := congrFun (zmodToBits_bitsToZMod (fun b => b4.evalWire x (entryBits b))) j
    rw [hProdEval] at hz
    have hdm := hDetMod
    rw [Even.neg_one_pow (Nat.even_iff.mpr hev), one_mul] at hdm
    rw [hdm] at hz; exact hz.symm
  · have h5 := emitNegMod_spec b4 entryBits (D := D_s1 + oracleGateDepth (N₂ * (N₂ * N₂ * N₂)))
      (fun j => hor2.2.1 _)
    have hcircEq : intDetToItMatCirc n = (emitNegMod b4 entryBits).1.toCircuit
        (emitNegMod b4 entryBits).2 := by
      dsimp only [intDetToItMatCirc]; simp only [hn, hev, ↓reduceDIte, ↓reduceIte]; rfl
    funext j; rw [hcircEq]
    dsimp only [intDetProblem, intToBits, NCOracleCircuit.eval, NCBuilder.toCircuit]
    have hz := congrFun (zmodToBits_bitsToZMod (fun b =>
      (emitNegMod b4 entryBits).1.evalWire x ((emitNegMod b4 entryBits).2 b))) j
    rw [h5.2.2 x, hProdEval] at hz
    have hdm := hDetMod
    have hodd : (-1 : ZMod (2 ^ W)) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    rw [hodd, neg_one_mul] at hdm
    rw [hdm] at hz; exact hz.symm

/-- **`INT_DET ≤_{NC¹} ITMATPROD` (`intDet_nc1Reduces_itMatProd`):**
Reduces `INT_DET` to two parallel layers of `ITMATPROD` oracle calls via Berkowitz's Toeplitz
factorization over `ZMod (2 ^ detOutBits n)`. -/
theorem intDet_nc1Reduces_itMatProd : NC1Reduces intDetProblem itMatProdProblem := by
  obtain ⟨B, _, hB⟩ := oracleGateDepth_poly_le 1000 4
  have hspec : ∀ n, (intDetToItMatCirc n).size ≤ 10000 * (n * n * n + 2) ^ 4 ∧
      (intDetToItMatCirc n).depth ≤ (10 * B + 40) * oracleGateDepth (n * n * n) ∧
      ∀ x, (intDetToItMatCirc n).eval x = intDetProblem.eval n x := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 := (NCBuilder.empty itMatProdProblem 0).emitConst_spec false 0
      set b0 := ((NCBuilder.empty itMatProdProblem 0).emitConst false).1
      have h1 := b0.emitConst_spec true 0; have htot := h0.1.trans h1.1
      refine ⟨by have hs : (intDetToItMatCirc 0).size ≤ 2 := by
                   dsimp only [intDetToItMatCirc]; simp only [↓reduceDIte]
                   simpa [b0, NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.size,
                     NCBuilder.empty, gatesSize] using htot.size_le
                 omega,
        by have hd : (intDetToItMatCirc 0).depth ≤ 0 := by
             dsimp only [intDetToItMatCirc]; simp only [↓reduceDIte]
             simpa [b0, NCOracleCircuit.depth, NCBuilder.toCircuit, NCBuilder.depth,
               NCBuilder.empty, gateDepths, listMax] using htot.depth_le
           omega,
        fun x => funext fun j => by
          dsimp only [intDetToItMatCirc, intDetProblem, NCOracleCircuit.eval, NCBuilder.toCircuit]
          simp only [↓reduceDIte, Matrix.det_fin_zero]
          change (b0.emitConst true).1.evalWire x (if j.val = 0 then (b0.emitConst true).2
            else ((NCBuilder.empty itMatProdProblem 0).emitConst false).2) = intToBits 2 1 j
          have h2b : ∀ k : Fin 2, intToBits 2 1 k = decide (k.val = 0) := by decide
          split_ifs with hj0
          · rw [h1.2.2 x, h2b j]; simp [hj0]
          · rw [NCBuilder.evalWire_of_isPrefix h1.1.pref x h0.2.1.1, h0.2.2 x, h2b j]; simp [hj0]⟩
    · set W := detOutBits n; set N₁ := n + 2; set N₂ := W + n + 2
      have hst := intDetToItMatStage1_spec hn
      set st := intDetToItMatStage1 n hn
      set b3 := st.1; set wF := st.2.1; set wT := st.2.2.1
      set negD := st.2.2.2.1; set negQ := st.2.2.2.2
      set D_s1 := oracleGateDepth (N₁ * (N₁ * N₁ * N₁)) + 2 * Nat.log2 W + 10
      set S_neg := 3 + W * (13 + 3 * (Nat.log2 W + 1))
      set S_q := N₁ * (N₁ * N₁ * N₁) + 1 + S_neg
      let args2 := intDetToItMatStage2Args n wF wT negD negQ
      have hor2 := emitOracle_bounds b3 N₂ (D := D_s1) args2 (intDetToItMat_args2Ok hn)
      set b4 := (b3.emitOracle N₂ args2).1; set out4 := (b3.emitOracle N₂ args2).2
      let entryBits : Fin W → WireRef (n * n * n) :=
        fun j => out4 ⟨(n * N₂ + 0) * detOutBits N₂ + j.val, intDetToItMat_hltIdx j⟩
      have h5 := emitNegMod_spec b4 entryBits (D := D_s1 + oracleGateDepth (N₂ * (N₂ * N₂ * N₂)))
        (fun j => hor2.2.1 _)
      have htot4 := hst.1.trans hor2.1
      have htot5 := htot4.trans (toOracleBounds h5.1)
      set B_in := n * n * n + 2
      have hBpos : 1 ≤ B_in := by dsimp only [B_in]; omega
      have hnB : n ≤ B_in := by
        have := Nat.le_mul_self n; have := Nat.le_mul_of_pos_right (n * n) (by omega : 0 < n)
        dsimp only [B_in]; omega
      have hnnB : n * n ≤ B_in := by
        have := Nat.le_mul_of_pos_right (n * n) (by omega : 0 < n); dsimp only [B_in]; omega
      have hN₂le : N₂ ≤ 4 * B_in := by
        have h1 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
        have h2 : n ≤ n * n := Nat.le_mul_self n
        have hr : 2 * n * n = 2 * (n * n) := by ring
        dsimp only [N₂, W, detOutBits, B_in]; rw [hr]; omega
      have hN₂_4 : N₂ * (N₂ * N₂ * N₂) ≤ 256 * B_in ^ 4 := by
        calc N₂ * (N₂ * N₂ * N₂) = N₂ ^ 4 := by ring
          _ ≤ (4 * B_in) ^ 4 := Nat.pow_le_pow_left hN₂le 4
          _ = 256 * B_in ^ 4 := by ring
      have hN₁_4 : N₁ * (N₁ * N₁ * N₁) ≤ 81 * (n * n * n) * n := by
        have hle : N₁ ≤ 3 * n := by dsimp only [N₁]; omega
        calc N₁ * (N₁ * N₁ * N₁) = N₁ ^ 4 := by ring
          _ ≤ (3 * n) ^ 4 := Nat.pow_le_pow_left hle 4
          _ = 81 * (n * n * n) * n := by ring
      have hSnegB : S_neg ≤ 320 * B_in ^ 2 := by
        have hlogW := Nat.log2_le_self W
        have hA := Nat.mul_le_mul_left W (show 13 + 3 * (Nat.log2 W + 1) ≤ 16 + 3 * W by omega)
        have hW4 : W + 1 ≤ 4 * B_in := by dsimp only [N₂] at hN₂le; omega
        have hW2 : (W + 1) ^ 2 ≤ 16 * B_in ^ 2 := by
          calc (W + 1) ^ 2 ≤ (4 * B_in) ^ 2 := Nat.pow_le_pow_left hW4 2
            _ = 16 * B_in ^ 2 := by ring
        have h1 : 3 + W * (16 + 3 * W) ≤ 20 * (W + 1) ^ 2 := by nlinarith
        dsimp only [S_neg]; linarith
      have hTotSz : 2 + n * S_neg + n * (n * S_q) + (N₂ * (N₂ * N₂ * N₂) + 1) + S_neg ≤
          10000 * B_in ^ 4 := by
        have hnnN1 : n * (n * (N₁ * (N₁ * N₁ * N₁))) ≤ 81 * B_in ^ 2 := by
          have h1 := Nat.mul_le_mul_left n (Nat.mul_le_mul_left n hN₁_4)
          have hr : n * (n * (81 * (n * n * n) * n)) = 81 * (n * n * n) * (n * n * n) := by ring
          have h2 : (n * n * n) * (n * n * n) ≤ B_in ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul (by dsimp only [B_in]; omega) (by dsimp only [B_in]; omega)
          nlinarith
        have hnnS : n * (n * S_neg) ≤ 320 * B_in ^ 3 := by
          calc n * (n * S_neg) = (n * n) * S_neg := by ring
            _ ≤ B_in * (320 * B_in ^ 2) := Nat.mul_le_mul hnnB hSnegB
            _ = 320 * B_in ^ 3 := by ring
        have hnS : n * S_neg ≤ 320 * B_in ^ 3 := by
          calc n * S_neg ≤ B_in * (320 * B_in ^ 2) := Nat.mul_le_mul hnB hSnegB
            _ = 320 * B_in ^ 3 := by ring
        have hExp : n * (n * S_q) = n * (n * (N₁ * (N₁ * N₁ * N₁))) + n * n + n * (n * S_neg) := by
          dsimp only [S_q]; ring
        have hB1 : 1 ≤ B_in ^ 4 := Nat.one_le_pow 4 B_in hBpos
        have hB2 : B_in ^ 2 ≤ B_in ^ 4 := Nat.pow_le_pow_right hBpos (by decide)
        have hB3 : B_in ^ 3 ≤ B_in ^ 4 := Nat.pow_le_pow_right hBpos (by decide)
        have hB1' : B_in ≤ B_in ^ 4 := le_trans (by nlinarith) hB2
        rw [hExp]; omega
      have hTotDep : D_s1 + oracleGateDepth (N₂ * (N₂ * N₂ * N₂)) + 2 * Nat.log2 W + 10 ≤
          (10 * B + 40) * oracleGateDepth (n * n * n) := by
        have hN₁leN₂ : N₁ ≤ N₂ := by dsimp only [N₁, N₂, W, detOutBits]; omega
        have h14 : N₁ * (N₁ * N₁ * N₁) ≤ N₂ * (N₂ * N₂ * N₂) := by
          calc N₁ * (N₁ * N₁ * N₁) = N₁ ^ 4 := by ring
            _ ≤ N₂ ^ 4 := Nat.pow_le_pow_left hN₁leN₂ 4
            _ = N₂ * (N₂ * N₂ * N₂) := by ring
        have hN2_1000 : N₂ * (N₂ * N₂ * N₂) ≤ 1000 * B_in ^ 4 :=
          le_trans hN₂_4 (Nat.mul_le_mul_right (B_in ^ 4) (by decide))
        have hlog2 := le_trans (oracleGateDepth_mono hN2_1000) (hB (n * n * n))
        have hlog1 := le_trans (oracleGateDepth_mono h14) hlog2
        have hlogW : Nat.log2 W ≤ oracleGateDepth (N₂ * (N₂ * N₂ * N₂)) := by
          have h1 : W ≤ N₂ := by dsimp only [N₂]; omega
          have h2 : N₂ ≤ N₂ * (N₂ * N₂ * N₂) + 1 := by
            have := Nat.le_mul_self N₂; have := Nat.le_mul_of_pos_right (N₂ * N₂) (by omega : 0 < N₂)
            have := Nat.le_mul_of_pos_right (N₂ * N₂ * N₂) (by omega : 0 < N₂)
            nlinarith
          exact le_trans (nat_log2_mono (le_trans h1 h2)) (Nat.le_succ _)
        have hposD := oracleGateDepth_pos (n * n * n)
        have hr : (10 * B + 40) * oracleGateDepth (n * n * n) =
            10 * (B * oracleGateDepth (n * n * n)) + 40 * oracleGateDepth (n * n * n) := by ring
        dsimp only [D_s1]; omega
      have h0s : (NCBuilder.empty itMatProdProblem (n * n * n)).size = 0 := by
        simp [NCBuilder.empty, NCBuilder.size, gatesSize]
      have h0d : (NCBuilder.empty itMatProdProblem (n * n * n)).depth = 0 := by
        simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
      by_cases hev : n % 2 = 0
      · have hcircEq : intDetToItMatCirc n = b4.toCircuit entryBits := by
          dsimp only [intDetToItMatCirc]; simp only [hn, hev, ↓reduceDIte, ↓reduceIte]; rfl
        refine ⟨?_, ?_, intDetToItMat_eval hn⟩
        · rw [hcircEq]; have hs := htot4.size_le; rw [h0s, Nat.zero_add] at hs
          change b4.size ≤ 10000 * B_in ^ 4
          have hs' : b4.size ≤ 2 + n * S_neg + n * (n * S_q) + (N₂ * (N₂ * N₂ * N₂) + 1) := hs; omega
        · rw [hcircEq]; have hd := htot4.depth_le; rw [h0d] at hd
          have hd' : b4.depth ≤ max (max 0 D_s1) (D_s1 + oracleGateDepth (N₂ * (N₂ * N₂ * N₂))) := hd
          change b4.depth ≤ (10 * B + 40) * oracleGateDepth (n * n * n); omega
      · have hcircEq : intDetToItMatCirc n = (emitNegMod b4 entryBits).1.toCircuit
            (emitNegMod b4 entryBits).2 := by
          dsimp only [intDetToItMatCirc]; simp only [hn, hev, ↓reduceDIte, ↓reduceIte]; rfl
        refine ⟨?_, ?_, intDetToItMat_eval hn⟩
        · rw [hcircEq]; have hs := htot5.size_le; rw [h0s, Nat.zero_add] at hs
          change (emitNegMod b4 entryBits).1.size ≤ 10000 * B_in ^ 4
          have hs' : (emitNegMod b4 entryBits).1.size ≤
              2 + n * S_neg + n * (n * S_q) + (N₂ * (N₂ * N₂ * N₂) + 1) + S_neg := hs; omega
        · rw [hcircEq]; have hd := htot5.depth_le; rw [h0d] at hd
          have hd' : (emitNegMod b4 entryBits).1.depth ≤
              max (max (max 0 D_s1) (D_s1 + oracleGateDepth (N₂ * (N₂ * N₂ * N₂))))
                (D_s1 + oracleGateDepth (N₂ * (N₂ * N₂ * N₂)) + 2 * Nat.log2 W + 10) := hd
          change (emitNegMod b4 entryBits).1.depth ≤ (10 * B + 40) * oracleGateDepth (n * n * n); omega
  exact ⟨intDetToItMatCirc, 10000, 4, 10 * B + 40, fun n => (hspec n).1, fun n => (hspec n).2.1,
    fun n x => (hspec n).2.2 x⟩

/-- **Cook's `ITMATPROD ≡_{NC¹} INT_DET` Equivalence (`itMatProd_nc1Equiv_intDet`):** -/
theorem itMatProd_nc1Equiv_intDet : NC1Equiv itMatProdProblem intDetProblem :=
  ⟨itMatProd_nc1Reduces_intDet, intDet_nc1Reduces_itMatProd⟩

/-- **Cook's Full `DET` Linear-Algebra `NC¹`-Equivalence Web (`cook85_det_equivalence_web`):**
Packages the core linear-algebra equivalences and reductions of Cook (1985):
`INT_DET ≡_{NC¹} CHARPOLY ≡_{NC¹} ADJUGATE ≡_{NC¹} MATINV ≡_{NC¹} ITMATPROD`,
`MATPOW ≤_{NC¹} INT_DET`, `STCONN ≤_{NC¹} MATPOW`, and `NL ⊆ DET`. -/
theorem cook85_det_equivalence_web :
    NC1Equiv charpolyProblem intDetProblem ∧
    NC1Equiv adjugateProblem intDetProblem ∧
    NC1Equiv matInvProblem intDetProblem ∧
    NC1Equiv itMatProdProblem intDetProblem ∧
    NC1Reduces matPowProblem intDetProblem ∧
    NC1Reduces stconnProblem matPowProblem ∧
    (∀ f, InNL f → InDET f) :=
  ⟨charpoly_nc1Equiv_intDet, adjugate_nc1Equiv_intDet, matInv_nc1Equiv_intDet,
   itMatProd_nc1Equiv_intDet, matpow_nc1Reduces_intDet, stconn_nc1Reduces_matpow,
   fun _ hf => nl_subset_det hf⟩

/-! ## Section 4: Deterministic Logspace (`InL`), Savitch, and Parallel Taxonomy Chain -/

/-- Boolean negation of a local configuration-graph edge condition. -/
def edgeCondNeg {inN : Nat} : EdgeCond inN → EdgeCond inN
  | .constFalse => .constTrue
  | .constTrue => .constFalse
  | .posBit i => .negBit i
  | .negBit i => .posBit i

/-- Evaluating `edgeCondNeg c` negates `c.eval`. -/
theorem edgeCondNeg_eval {inN : Nat} (x : Fin inN → Bool) (c : EdgeCond inN) :
    (edgeCondNeg c).eval x = !(c.eval x) := by
  cases c <;> simp [edgeCondNeg, EdgeCond.eval]

/-- A deterministic logspace branching program (`LGraph`) with `numStates ≥ 2` configurations,
start state `0`, absorbing reject sink `numStates - 2`, and absorbing accept sink `numStates - 1`. -/
structure LGraph (inN : Nat) where
  -- Total number of deterministic configurations (at least 2).
  numStates : Nat
  -- Proof that at least 2 configurations exist (distinct reject and accept sinks).
  hPos : 2 ≤ numStates
  -- Local input-bit condition tested at each configuration.
  cond : Fin numStates → EdgeCond inN
  -- Successor configuration when `cond u` evaluates to `true`.
  nextT : Fin numStates → Fin numStates
  -- Successor configuration when `cond u` evaluates to `false`.
  nextF : Fin numStates → Fin numStates
  -- Accept sink `numStates - 1` is absorbing on the `true` branch.
  hAcceptT : nextT ⟨numStates - 1, by omega⟩ = ⟨numStates - 1, by omega⟩
  -- Accept sink `numStates - 1` is absorbing on the `false` branch.
  hAcceptF : nextF ⟨numStates - 1, by omega⟩ = ⟨numStates - 1, by omega⟩
  -- Reject sink `numStates - 2` is absorbing on the `true` branch.
  hRejectT : nextT ⟨numStates - 2, by omega⟩ = ⟨numStates - 2, by omega⟩
  -- Reject sink `numStates - 2` is absorbing on the `false` branch.
  hRejectF : nextF ⟨numStates - 2, by omega⟩ = ⟨numStates - 2, by omega⟩

/-- Start configuration `0` of an `LGraph`. -/
def LGraph.start {inN : Nat} (G : LGraph inN) : Fin G.numStates :=
  ⟨0, by have := G.hPos; omega⟩

/-- Accepting sink configuration `numStates - 1` of an `LGraph`. -/
def LGraph.accept {inN : Nat} (G : LGraph inN) : Fin G.numStates :=
  ⟨G.numStates - 1, by have := G.hPos; omega⟩

/-- Rejecting sink configuration `numStates - 2` of an `LGraph`. -/
def LGraph.reject {inN : Nat} (G : LGraph inN) : Fin G.numStates :=
  ⟨G.numStates - 2, by have := G.hPos; omega⟩

/-- Single deterministic transition step of `G` on input `x`. -/
def LGraph.step {inN : Nat} (G : LGraph inN) (x : Fin inN → Bool)
    (u : Fin G.numStates) : Fin G.numStates :=
  if (G.cond u).eval x then G.nextT u else G.nextF u

/-- Iterate `G.step x` for `k` deterministic transitions starting from configuration `u`. -/
def LGraph.run {inN : Nat} (G : LGraph inN) (x : Fin inN → Bool) :
    Nat → Fin G.numStates → Fin G.numStates
  | 0, u => u
  | k + 1, u => G.run x k (G.step x u)

/-- Evaluate an `LGraph` by checking whether `G.numStates` steps from `start` reach `accept`. -/
def LGraph.eval {inN : Nat} (G : LGraph inN) (x : Fin inN → Bool) : Bool :=
  decide (G.run x G.numStates G.start = G.accept)

/-- **Concrete Deterministic Logspace (`InL`):**
A decision problem (`outLen n = 1`) belongs to `L` if it is decided by a polynomial-size family
of deterministic branching programs `LGraph`. -/
def InL (f : BoolProblem) : Prop :=
  (∀ n, f.outLen n = 1) ∧
  ∃ (G : (n : Nat) → LGraph (f.inLen n)) (c d : Nat),
    (∀ n, (G n).numStates ≤ c * (f.inLen n + 2) ^ d) ∧
    ∀ n x j, f.eval n x j = (G n).eval x

/-- Sequential composition of `LGraph.run`. -/
theorem LGraph.run_add {inN : Nat} (G : LGraph inN) (x : Fin inN → Bool) :
    ∀ (a b : Nat) (u : Fin G.numStates), G.run x (a + b) u = G.run x b (G.run x a u)
  | 0, _, _ => by simp [LGraph.run]
  | a + 1, b, u => by rw [Nat.succ_add, LGraph.run, LGraph.run, G.run_add x a b (G.step x u)]

/-- The accept sink is a fixed point of `G.step x`. -/
theorem LGraph.step_accept {inN : Nat} (G : LGraph inN) (x : Fin inN → Bool) :
    G.step x G.accept = G.accept := by
  dsimp only [LGraph.step, LGraph.accept]; split_ifs
  · exact G.hAcceptT
  · exact G.hAcceptF

/-- The reject sink is a fixed point of `G.step x`. -/
theorem LGraph.step_reject {inN : Nat} (G : LGraph inN) (x : Fin inN → Bool) :
    G.step x G.reject = G.reject := by
  dsimp only [LGraph.step, LGraph.reject]; split_ifs
  · exact G.hRejectT
  · exact G.hRejectF

/-- The accept sink is preserved by any number of steps. -/
theorem LGraph.run_accept {inN : Nat} (G : LGraph inN) (x : Fin inN → Bool) :
    ∀ k : Nat, G.run x k G.accept = G.accept
  | 0 => rfl
  | k + 1 => by rw [LGraph.run, G.step_accept, G.run_accept x k]

/-- The reject sink is preserved by any number of steps. -/
theorem LGraph.run_reject {inN : Nat} (G : LGraph inN) (x : Fin inN → Bool) :
    ∀ k : Nat, G.run x k G.reject = G.reject
  | 0 => rfl
  | k + 1 => by rw [LGraph.run, G.step_reject, G.run_reject x k]

/-- Embed any deterministic `LGraph` into a nondeterministic `NLGraph` with identical state count. -/
def LGraph.toNLGraph {inN : Nat} (G : LGraph inN) : NLGraph inN where
  numStates := G.numStates
  hPos := by have := G.hPos; omega
  edge := fun u v =>
    if v = G.nextT u then
      if v = G.nextF u then .constTrue else G.cond u
    else if v = G.nextF u then edgeCondNeg (G.cond u) else .constFalse

/-- Directed edges of `G.toNLGraph` correspond exactly to `G.step x`. -/
theorem LGraph.toNLGraph_edge_iff {inN : Nat} (G : LGraph inN) (x : Fin inN → Bool)
    (u v : Fin G.numStates) :
    (G.toNLGraph.edge u v).eval x = true ↔ v = G.step x u := by
  dsimp only [LGraph.toNLGraph, LGraph.step]
  cases hc : (G.cond u).eval x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2 h3
    · exact ⟨fun _ => h2, fun _ => rfl⟩
    · rw [hc]; exact ⟨fun h => Bool.noConfusion h, fun h => absurd h h2⟩
    · rw [edgeCondNeg_eval, hc]; exact ⟨fun _ => h3, fun _ => rfl⟩
    · exact ⟨fun h => Bool.noConfusion h, fun h => absurd h h3⟩
  · simp only [↓reduceIte]
    split_ifs with h1 h2 h3
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · rw [hc]; exact ⟨fun _ => h1, fun _ => rfl⟩
    · rw [edgeCondNeg_eval, hc]; exact ⟨fun h => Bool.noConfusion h, fun h => absurd h h1⟩
    · exact ⟨fun h => Bool.noConfusion h, fun h => absurd h h1⟩

/-- `k`-step reachability in `G.toNLGraph` is equivalent to `G.run` reaching `v` in `≤ k` steps. -/
theorem LGraph.toNLGraph_reachIn_iff {inN : Nat} (G : LGraph inN) (x : Fin inN → Bool) :
    ∀ (k : Nat) (u v : Fin G.numStates),
      ReachIn G.numStates (fun a b => (G.toNLGraph.edge a b).eval x) k u v ↔
        ∃ j ≤ k, G.run x j u = v
  | 0, u, v => by
      constructor
      · intro h; exact ⟨0, le_refl 0, h⟩
      · rintro ⟨j, hj, hrun⟩
        have hj0 : j = 0 := by omega
        subst hj0; exact hrun
  | k + 1, u, v => by
      dsimp only [ReachIn]
      rw [G.toNLGraph_reachIn_iff x k u v]
      constructor
      · rintro (⟨j, hj, hrun⟩ | ⟨w, hw, hreach⟩)
        · exact ⟨j, by omega, hrun⟩
        · rw [G.toNLGraph_edge_iff] at hw
          obtain ⟨j, hj, hrun⟩ := (G.toNLGraph_reachIn_iff x k w v).mp hreach
          exact ⟨j + 1, by omega, by rw [LGraph.run, ← hw]; exact hrun⟩
      · rintro ⟨j, hj, hrun⟩
        cases j with
        | zero => exact Or.inl ⟨0, Nat.zero_le k, hrun⟩
        | succ j' =>
            right; refine ⟨G.step x u, (G.toNLGraph_edge_iff x u _).mpr rfl, ?_⟩
            exact (G.toNLGraph_reachIn_iff x k _ v).mpr ⟨j', by omega, hrun⟩

/-- **Deterministic Logspace in Nondeterministic Logspace (`inL_subset_inNL`):** `L ⊆ NL`. -/
theorem inL_subset_inNL {f : BoolProblem} (hf : InL f) : InNL f := by
  obtain ⟨hout, G, c, d, hsz, hev⟩ := hf
  refine ⟨hout, fun n => (G n).toNLGraph, c, d, hsz, fun n x j => ?_⟩
  rw [hev n x j]
  dsimp only [LGraph.eval, NLGraph.eval]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, reachInBool_eq_true_iff]
  change (G n).run x (G n).numStates (G n).start = (G n).accept ↔
    ReachIn (G n).numStates (fun a b => ((G n).toNLGraph.edge a b).eval x) (G n).numStates
      (G n).start (G n).accept
  rw [(G n).toNLGraph_reachIn_iff x (G n).numStates (G n).start (G n).accept]
  constructor
  · intro h; exact ⟨(G n).numStates, le_refl _, h⟩
  · rintro ⟨k, hk, hrun⟩
    have h1 := (G n).run_add x k ((G n).numStates - k) (G n).start
    rw [Nat.add_sub_cancel' hk, hrun, (G n).run_accept] at h1
    exact h1

/-- Fan-in-2 De Morgan Boolean formula tree on `inN` primary inputs (used to unwind `NC¹` circuits
into series-parallel `LGraph` branching programs). -/
inductive NCFormula (inN : Nat) : Type where
  | const (b : Bool)
  | inp (i : Fin inN)
  | not (φ : NCFormula inN)
  | and (φ ψ : NCFormula inN)
  | or (φ ψ : NCFormula inN)

/-- Evaluate an `NCFormula` on Boolean assignment `x`. -/
def NCFormula.eval {inN : Nat} (x : Fin inN → Bool) : NCFormula inN → Bool
  | .const b => b
  | .inp i => x i
  | .not φ => !(φ.eval x)
  | .and φ ψ => (φ.eval x) && (ψ.eval x)
  | .or φ ψ => (φ.eval x) || (ψ.eval x)

/-- Depth of an `NCFormula` tree. -/
def NCFormula.fDepth {inN : Nat} : NCFormula inN → Nat
  | .const _ => 0
  | .inp _ => 0
  | .not φ => φ.fDepth + 1
  | .and φ ψ => max φ.fDepth ψ.fDepth + 1
  | .or φ ψ => max φ.fDepth ψ.fDepth + 1

private def unwindWireAux {inN : Nat} (gs : List (NCOracleGate emptyOracle inN)) :
    Nat → WireRef inN → NCFormula inN
  | _, .inp i => .inp i
  | 0, .gate _ _ => .const false
  | fuel + 1, .gate k _ =>
      if k < fuel + 1 then
        match gs[k]? with
        | some (.const b) => .const b
        | some (.not a) => .not (unwindWireAux gs k a)
        | some (.and a b) => .and (unwindWireAux gs k a) (unwindWireAux gs k b)
        | some (.or a b) => .or (unwindWireAux gs k a) (unwindWireAux gs k b)
        | _ => .const false
      else .const false
termination_by fuel _ => fuel

private theorem unwindWireAux_spec {inN : Nat} (gs : List (NCOracleGate emptyOracle inN))
    (hfree : ∀ gt ∈ gs, gt.isOracle = false) :
    ∀ (fuel : Nat), fuel ≤ gs.length → ∀ (w : WireRef inN),
      (∀ x, (unwindWireAux gs fuel w).eval x = evalWire x (evalGates x [] (gs.take fuel)) w) ∧
      (unwindWireAux gs fuel w).fDepth ≤ wireDepth (gateDepths [] (gs.take fuel)) w := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      intro hfuel w
      cases w with
      | inp i =>
          cases fuel <;> simp [unwindWireAux, NCFormula.eval, NCFormula.fDepth, evalWire, wireDepth]
      | gate k j =>
          cases fuel with
          | zero =>
              simp [unwindWireAux, NCFormula.eval, NCFormula.fDepth, evalWire, evalGates, wireDepth]
          | succ fuel' =>
              rw [unwindWireAux]
              by_cases hk : k < fuel' + 1
              · simp only [hk, ↓reduceIte]
                have hklen : k < gs.length := by omega
                have hget : gs[k]? = some gs[k] := List.getElem?_eq_getElem hklen
                rw [hget]
                have htakeSplit : gs.take (fuel' + 1) =
                    gs.take k ++ [gs[k]] ++ (gs.drop (k + 1)).take (fuel' - k) := by
                  apply List.ext_getElem
                  · simp; omega
                  · intro i hi _
                    have hi' : i < fuel' + 1 := by simp at hi; omega
                    rw [List.getElem_take]
                    by_cases hik : i < k
                    · rw [List.getElem_append_left (by simp; omega),
                        List.getElem_append_left (by simp; omega), List.getElem_take]
                    · by_cases hieq : i = k
                      · subst hieq
                        rw [List.getElem_append_left (by simp; omega),
                          List.getElem_append_right (by simp)]
                        simp [show i - min i gs.length = 0 by omega]
                      · rw [List.getElem_append_right (by simp; omega), List.getElem_take,
                          List.getElem_drop]
                        congr 1; simp; omega
                have hgtEval : ∀ x, evalWire x (evalGates x [] (gs.take (fuel' + 1))) (.gate k j) =
                    evalGate x (evalGates x [] (gs.take k)) gs[k] j := fun x => by
                  rw [htakeSplit, evalGates_append, evalGates_append]
                  have hlenK : (evalGates x [] (gs.take k)).length = k := by
                    rw [evalGates_length]; simp; omega
                  have hltK1 : k < (evalGates x (evalGates x [] (gs.take k)) [gs[k]]).length := by
                    rw [evalGates_length, hlenK]; simp
                  dsimp only [evalWire]
                  rw [evalGates_prefix_getD x _ _ k hltK1]
                  dsimp only [evalGates]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenK,
                    Nat.sub_self]; rfl
                have hgtDep : wireDepth (gateDepths [] (gs.take (fuel' + 1))) (.gate k j : WireRef inN) =
                    gateDepth (gateDepths [] (gs.take k)) gs[k] := by
                  rw [htakeSplit, gateDepths_append, gateDepths_append]
                  have hlenK : (gateDepths [] (gs.take k)).length = k := by
                    rw [gateDepths_length]; simp; omega
                  have hltK1 : k < (gateDepths (gateDepths [] (gs.take k)) [gs[k]]).length := by
                    rw [gateDepths_length, hlenK]; simp
                  dsimp only [wireDepth]
                  rw [gateDepths_prefix_getD _ _ k hltK1]
                  dsimp only [gateDepths]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenK,
                    Nat.sub_self]; rfl
                have hnotOr : gs[k].isOracle = false := hfree gs[k] (List.getElem_mem hklen)
                cases hgk : gs[k] with
                | const b =>
                    refine ⟨fun x => by rw [hgtEval x, hgk]; rfl, by simp [NCFormula.fDepth]⟩
                | not a =>
                    have iha := ih k hk (by omega) a
                    refine ⟨fun x => by rw [hgtEval x, hgk]; exact congrArg (! ·) (iha.1 x), ?_⟩
                    rw [hgtDep, hgk]; dsimp only [NCFormula.fDepth, gateDepth]; have := iha.2; omega
                | and a b =>
                    have iha := ih k hk (by omega) a; have ihb := ih k hk (by omega) b
                    refine ⟨fun x => by rw [hgtEval x, hgk]; exact congrArg₂ (· && ·) (iha.1 x) (ihb.1 x), ?_⟩
                    rw [hgtDep, hgk]; dsimp only [NCFormula.fDepth, gateDepth]
                    have := iha.2; have := ihb.2; omega
                | or a b =>
                    have iha := ih k hk (by omega) a; have ihb := ih k hk (by omega) b
                    refine ⟨fun x => by rw [hgtEval x, hgk]; exact congrArg₂ (· || ·) (iha.1 x) (ihb.1 x), ?_⟩
                    rw [hgtDep, hgk]; dsimp only [NCFormula.fDepth, gateDepth]
                    have := iha.2; have := ihb.2; omega
                | oracle _ _ =>
                    rw [hgk] at hnotOr; simp [NCOracleGate.isOracle] at hnotOr
              · simp only [hk, ↓reduceIte]
                have hge : (evalGates (g := emptyOracle) (inN := inN) (fun _ => false) []
                    (gs.take (fuel' + 1))).length ≤ k := by
                  rw [evalGates_length]; simp; omega
                refine ⟨fun x => ?_, by simp [NCFormula.fDepth]⟩
                dsimp only [NCFormula.eval, evalWire]
                have hgeX : (evalGates x [] (gs.take (fuel' + 1))).length ≤ k := by
                  rw [evalGates_length]; simp; omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgeX]; rfl

private def bpConst {inN : Nat} (b : Bool) : LGraph inN where
  numStates := 3
  hPos := by decide
  cond := fun _ => .constTrue
  nextT := fun u => if u.val = 0 then (if b then ⟨2, by decide⟩ else ⟨1, by decide⟩) else u
  nextF := fun u => if u.val = 0 then (if b then ⟨2, by decide⟩ else ⟨1, by decide⟩) else u
  hAcceptT := by simp
  hAcceptF := by simp
  hRejectT := by simp
  hRejectF := by simp

private def bpInp {inN : Nat} (i : Fin inN) : LGraph inN where
  numStates := 3
  hPos := by decide
  cond := fun u => if u.val = 0 then .posBit i else .constTrue
  nextT := fun u => if u.val = 0 then ⟨2, by decide⟩ else u
  nextF := fun u => if u.val = 0 then ⟨1, by decide⟩ else u
  hAcceptT := by decide
  hAcceptF := by decide
  hRejectT := by decide
  hRejectF := by decide

private def swapSink (m : Nat) (hm : 3 ≤ m) (u : Fin m) : Fin m :=
  if u.val = m - 1 then ⟨m - 2, by omega⟩
  else if u.val = m - 2 then ⟨m - 1, by omega⟩
  else u

private def bpNot {inN : Nat} (P : LGraph inN) (hP3 : 3 ≤ P.numStates) : LGraph inN where
  numStates := P.numStates
  hPos := P.hPos
  cond := fun u => if u.val < P.numStates - 2 then P.cond u else .constTrue
  nextT := fun u => if u.val < P.numStates - 2 then swapSink P.numStates hP3 (P.nextT u) else u
  nextF := fun u => if u.val < P.numStates - 2 then swapSink P.numStates hP3 (P.nextF u) else u
  hAcceptT := by have := P.hPos; simp [show ¬ (P.numStates - 1 < P.numStates - 2) by omega]
  hAcceptF := by have := P.hPos; simp [show ¬ (P.numStates - 1 < P.numStates - 2) by omega]
  hRejectT := by simp
  hRejectF := by simp

private def bpSeqNext {inN : Nat} (P Q : LGraph inN) (onAcc : Bool)
    (fP : Fin P.numStates → Fin P.numStates) (fQ : Fin Q.numStates → Fin Q.numStates)
    (u : Fin (P.numStates + Q.numStates)) : Fin (P.numStates + Q.numStates) :=
  if hu : u.val < P.numStates - 2 then
    ⟨(fP ⟨u.val, by omega⟩).val, by have := (fP ⟨u.val, by omega⟩).isLt; omega⟩
  else if h1 : u.val = P.numStates - 1 then
    if onAcc then ⟨P.numStates, by have := Q.hPos; omega⟩
    else ⟨P.numStates + Q.numStates - 1, by have := Q.hPos; omega⟩
  else if h2 : u.val = P.numStates - 2 then
    if onAcc then ⟨P.numStates + Q.numStates - 2, by have := Q.hPos; omega⟩
    else ⟨P.numStates, by have := Q.hPos; omega⟩
  else
    have hge : P.numStates ≤ u.val := by have := P.hPos; omega
    ⟨P.numStates + (fQ ⟨u.val - P.numStates, by have := u.isLt; omega⟩).val,
      by have := (fQ ⟨u.val - P.numStates, by have := u.isLt; omega⟩).isLt; omega⟩

private theorem bpSeqNext_sink {inN : Nat} (P Q : LGraph inN) (onAcc : Bool)
    (fP : Fin P.numStates → Fin P.numStates) (fQ : Fin Q.numStates → Fin Q.numStates)
    (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hf : fQ ⟨Q.numStates - d, by have := Q.hPos; omega⟩ =
      ⟨Q.numStates - d, by have := Q.hPos; omega⟩) :
    bpSeqNext P Q onAcc fP fQ ⟨P.numStates + Q.numStates - d, by have := P.hPos; have := Q.hPos; omega⟩ =
      ⟨P.numStates + Q.numStates - d, by have := P.hPos; have := Q.hPos; omega⟩ := by
  have hP := P.hPos; have hQ := Q.hPos
  apply Fin.ext; dsimp only [bpSeqNext]
  simp only [show ¬ (P.numStates + Q.numStates - d < P.numStates - 2) by omega,
    show P.numStates + Q.numStates - d ≠ P.numStates - 1 by omega,
    show P.numStates + Q.numStates - d ≠ P.numStates - 2 by omega, ↓reduceDIte]
  have hfeq : (⟨P.numStates + Q.numStates - d - P.numStates, by omega⟩ : Fin Q.numStates) =
      ⟨Q.numStates - d, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hq : (fQ ⟨Q.numStates - d, by omega⟩).val = Q.numStates - d := congrArg Fin.val hf
  change P.numStates + (fQ ⟨P.numStates + Q.numStates - d - P.numStates, by omega⟩).val =
    P.numStates + Q.numStates - d
  rw [hfeq, hq]; omega

private def bpSeq {inN : Nat} (P Q : LGraph inN) (onAcc : Bool) : LGraph inN where
  numStates := P.numStates + Q.numStates
  hPos := by have := P.hPos; have := Q.hPos; omega
  cond := fun u =>
    if hu : u.val < P.numStates - 2 then P.cond ⟨u.val, by omega⟩
    else if hu2 : u.val < P.numStates then .constTrue
    else Q.cond ⟨u.val - P.numStates, by have := u.isLt; omega⟩
  nextT := bpSeqNext P Q onAcc P.nextT Q.nextT
  nextF := bpSeqNext P Q onAcc P.nextF Q.nextF
  hAcceptT := bpSeqNext_sink P Q onAcc P.nextT Q.nextT 1 (le_refl 1) (by decide) Q.hAcceptT
  hAcceptF := bpSeqNext_sink P Q onAcc P.nextF Q.nextF 1 (le_refl 1) (by decide) Q.hAcceptF
  hRejectT := bpSeqNext_sink P Q onAcc P.nextT Q.nextT 2 (by decide) (le_refl 2) Q.hRejectT
  hRejectF := bpSeqNext_sink P Q onAcc P.nextF Q.nextF 2 (by decide) (le_refl 2) Q.hRejectF

/-- Compile any `NCFormula` into a deterministic branching program (`LGraph`) via series-parallel
composition. -/
def NCFormula.toLGraph {inN : Nat} : NCFormula inN → { G : LGraph inN // 3 ≤ G.numStates }
  | .const b => ⟨bpConst b, le_refl 3⟩
  | .inp i => ⟨bpInp i, le_refl 3⟩
  | .not φ =>
      let ⟨P, hP⟩ := φ.toLGraph
      ⟨bpNot P hP, hP⟩
  | .and φ ψ =>
      let ⟨P, hP⟩ := φ.toLGraph
      let ⟨Q, hQ⟩ := ψ.toLGraph
      ⟨bpSeq P Q true, by dsimp [bpSeq]; omega⟩
  | .or φ ψ =>
      let ⟨P, hP⟩ := φ.toLGraph
      let ⟨Q, hQ⟩ := ψ.toLGraph
      ⟨bpSeq P Q false, by dsimp [bpSeq]; omega⟩

private theorem bpNot_run {inN : Nat} (P : LGraph inN) (hP3 : 3 ≤ P.numStates)
    (x : Fin inN → Bool) :
    ∀ (k : Nat) (u : Fin P.numStates),
      (bpNot P hP3).run x k (swapSink P.numStates hP3 u) =
        swapSink P.numStates hP3 (P.run x k u)
  | 0, _ => rfl
  | k + 1, u => by
      dsimp only [LGraph.run]
      rw [← bpNot_run P hP3 x k (P.step x u)]
      congr 1; apply Fin.ext
      by_cases hu1 : u.val = P.numStates - 1
      · have huAcc : u = P.accept := Fin.ext hu1
        subst huAcc; rw [P.step_accept x]
        dsimp only [LGraph.step, bpNot, swapSink, LGraph.accept]; simp
      · by_cases hu2 : u.val = P.numStates - 2
        · have huRej : u = P.reject := Fin.ext hu2
          subst huRej; rw [P.step_reject x]
          dsimp only [LGraph.step, bpNot, swapSink, LGraph.reject]
          have hne : P.numStates - 2 ≠ P.numStates - 1 := by omega
          have hnl : ¬ (P.numStates - 1 < P.numStates - 2) := by omega
          simp only [hne, hnl, ↓reduceIte]; split_ifs <;> rfl
        · have hlt : u.val < P.numStates - 2 := by have := u.isLt; omega
          dsimp only [LGraph.step, bpNot, swapSink]
          simp only [hu1, hu2, hlt, ↓reduceIte]; split_ifs <;> rfl

private theorem bpSeq_run_left {inN : Nat} (P Q : LGraph inN) (onAcc : Bool)
    (x : Fin inN → Bool) :
    ∀ (k : Nat) (u : Fin P.numStates),
      (∀ j < k, (P.run x j u).val < P.numStates - 2) →
      (bpSeq P Q onAcc).run x k ⟨u.val, by dsimp only [bpSeq]; have := u.isLt; omega⟩ =
        ⟨(P.run x k u).val, by dsimp only [bpSeq]; have := (P.run x k u).isLt; omega⟩
  | 0, _, _ => rfl
  | k + 1, u, hstay => by
      have hu : u.val < P.numStates - 2 := hstay 0 (Nat.zero_lt_succ k)
      have hstep : (bpSeq P Q onAcc).step x ⟨u.val, by dsimp only [bpSeq]; have := u.isLt; omega⟩ =
          ⟨(P.step x u).val, by dsimp only [bpSeq]; have := (P.step x u).isLt; omega⟩ := by
        apply Fin.ext; dsimp only [LGraph.step, bpSeq, bpSeqNext]
        simp only [hu, ↓reduceDIte]
        have heq : (⟨u.val, by omega⟩ : Fin P.numStates) = u := Fin.ext rfl
        cases hc : (P.cond u).eval x <;> simp [heq]
      dsimp only [LGraph.run]; rw [hstep]
      exact bpSeq_run_left P Q onAcc x k (P.step x u) (fun j hj => hstay (j + 1) (Nat.succ_lt_succ hj))

private theorem bpSeq_run_right {inN : Nat} (P Q : LGraph inN) (onAcc : Bool)
    (x : Fin inN → Bool) :
    ∀ (k : Nat) (v : Fin Q.numStates),
      (bpSeq P Q onAcc).run x k ⟨P.numStates + v.val, by dsimp only [bpSeq]; have := v.isLt; omega⟩ =
        ⟨P.numStates + (Q.run x k v).val, by dsimp only [bpSeq]; have := (Q.run x k v).isLt; omega⟩
  | 0, _ => rfl
  | k + 1, v => by
      have hstep : (bpSeq P Q onAcc).step x ⟨P.numStates + v.val, by dsimp only [bpSeq]; have := v.isLt; omega⟩ =
          ⟨P.numStates + (Q.step x v).val, by dsimp only [bpSeq]; have := (Q.step x v).isLt; omega⟩ := by
        have hP := P.hPos; apply Fin.ext; dsimp only [LGraph.step, bpSeq, bpSeqNext]
        simp only [show ¬ (P.numStates + v.val < P.numStates - 2) by omega,
          show ¬ (P.numStates + v.val < P.numStates) by omega,
          show P.numStates + v.val ≠ P.numStates - 1 by omega,
          show P.numStates + v.val ≠ P.numStates - 2 by omega, ↓reduceDIte]
        have heq : (⟨P.numStates + v.val - P.numStates, by omega⟩ : Fin Q.numStates) = v := Fin.ext (by simp)
        cases hc : (Q.cond v).eval x <;> simp [hc]
      dsimp only [LGraph.run]; rw [hstep]
      exact bpSeq_run_right P Q onAcc x k (Q.step x v)

private theorem bpSeq_spec {inN : Nat} (P Q : LGraph inN) (onAcc : Bool) (x : Fin inN → Bool)
    (bP bQ : Bool)
    (hP : ∃ kP ≤ P.numStates - 1, P.run x kP P.start = if bP then P.accept else P.reject)
    (hQ : ∃ kQ ≤ Q.numStates - 1, Q.run x kQ Q.start = if bQ then Q.accept else Q.reject) :
    ∃ k ≤ (bpSeq P Q onAcc).numStates - 1,
      (bpSeq P Q onAcc).run x k (bpSeq P Q onAcc).start =
        if (if onAcc then bP && bQ else bP || bQ) then (bpSeq P Q onAcc).accept
        else (bpSeq P Q onAcc).reject := by
  obtain ⟨kP, hkP, hrP⟩ := hP; obtain ⟨kQ, hkQ, hrQ⟩ := hQ
  have hPn := P.hPos; have hQn := Q.hPos
  have hexSink : ∃ k, ¬ ((P.run x k P.start).val < P.numStates - 2) :=
    ⟨kP, by rw [hrP]; split_ifs <;> dsimp only [LGraph.accept, LGraph.reject] <;> omega⟩
  classical
  set k0 := Nat.find hexSink
  have hk0_spec : ¬ ((P.run x k0 P.start).val < P.numStates - 2) := Nat.find_spec hexSink
  have hk0_le : k0 ≤ kP := Nat.find_min' hexSink (by
    rw [hrP]; split_ifs <;> dsimp only [LGraph.accept, LGraph.reject] <;> omega)
  have hk0_min : ∀ j < k0, (P.run x j P.start).val < P.numStates - 2 := fun j hj =>
    Classical.byContradiction fun h => Nat.find_min hexSink hj h
  have hhit0 : P.run x k0 P.start = if bP then P.accept else P.reject := by
    have hdisj : P.run x k0 P.start = P.accept ∨ P.run x k0 P.start = P.reject := by
      have hlt := (P.run x k0 P.start).isLt
      by_cases h1 : (P.run x k0 P.start).val = P.numStates - 1
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext (by dsimp only [LGraph.reject]; omega))
    have hadd := P.run_add x k0 (kP - k0) P.start
    rw [Nat.add_sub_cancel' hk0_le, hrP] at hadd
    rcases hdisj with hA | hR
    · rw [hA, P.run_accept] at hadd; rw [hA]; exact hadd.symm
    · rw [hR, P.run_reject] at hadd; rw [hR]; exact hadd.symm
  have hleft : (bpSeq P Q onAcc).run x k0 ⟨P.start.val, by dsimp only [bpSeq]; have := P.start.isLt; omega⟩ =
      ⟨(if bP then P.accept else P.reject).val,
        by dsimp only [bpSeq]; have := (if bP then P.accept else P.reject).isLt; omega⟩ := by
    rw [bpSeq_run_left P Q onAcc x k0 P.start hk0_min]
    exact Fin.ext (congrArg Fin.val hhit0 : (P.run x k0 P.start).val = (if bP then P.accept else P.reject).val)
  have hst : (bpSeq P Q onAcc).start = ⟨P.start.val, by dsimp only [bpSeq]; have := P.start.isLt; omega⟩ := rfl
  have hfinQ : (⟨P.numStates + (Q.run x kQ Q.start).val, by
      dsimp only [bpSeq]; have := (Q.run x kQ Q.start).isLt; omega⟩ :
      Fin (bpSeq P Q onAcc).numStates) =
      if bQ then (bpSeq P Q onAcc).accept else (bpSeq P Q onAcc).reject := by
    apply Fin.ext; dsimp only; rw [hrQ]
    cases bQ <;> (simp only [Bool.false_eq_true, ↓reduceIte, LGraph.reject, LGraph.accept, bpSeq]; omega)
  cases onAcc <;> cases bP
  · refine ⟨k0 + 1 + kQ, by dsimp only [bpSeq]; omega, ?_⟩
    rw [LGraph.run_add, LGraph.run_add, hst, hleft]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    have hjump : (bpSeq P Q false).run x 1 ⟨P.reject.val, by dsimp only [bpSeq]; have := P.reject.isLt; omega⟩ =
        ⟨P.numStates + Q.start.val, by dsimp only [bpSeq]; have := Q.start.isLt; omega⟩ := by
      apply Fin.ext; dsimp only [LGraph.run, LGraph.step, bpSeq, bpSeqNext, LGraph.reject, LGraph.start]
      simp [show P.numStates - 2 ≠ P.numStates - 1 by omega, EdgeCond.eval]
    rw [hjump, bpSeq_run_right]; exact hfinQ
  · refine ⟨k0 + 1, by dsimp only [bpSeq]; omega, ?_⟩
    rw [LGraph.run_add, hst, hleft]; simp only [↓reduceIte, Bool.true_or]
    apply Fin.ext; dsimp only [LGraph.run, LGraph.step, bpSeq, bpSeqNext, LGraph.accept]
    simp [show ¬ (P.numStates - 1 < P.numStates - 2) by omega, EdgeCond.eval]
  · refine ⟨k0 + 1, by dsimp only [bpSeq]; omega, ?_⟩
    rw [LGraph.run_add, hst, hleft]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    apply Fin.ext; dsimp only [LGraph.run, LGraph.step, bpSeq, bpSeqNext, LGraph.reject]
    simp [show P.numStates - 2 ≠ P.numStates - 1 by omega, EdgeCond.eval]
  · refine ⟨k0 + 1 + kQ, by dsimp only [bpSeq]; omega, ?_⟩
    rw [LGraph.run_add, LGraph.run_add, hst, hleft]; simp only [↓reduceIte, Bool.true_and]
    have hjump : (bpSeq P Q true).run x 1 ⟨P.accept.val, by dsimp only [bpSeq]; have := P.accept.isLt; omega⟩ =
        ⟨P.numStates + Q.start.val, by dsimp only [bpSeq]; have := Q.start.isLt; omega⟩ := by
      apply Fin.ext; dsimp only [LGraph.run, LGraph.step, bpSeq, bpSeqNext, LGraph.accept, LGraph.start]
      simp [show ¬ (P.numStates - 1 < P.numStates - 2) by omega, EdgeCond.eval]
    rw [hjump, bpSeq_run_right]; exact hfinQ

/-- Specification of `NCFormula.toLGraph`: size `≤ 3 * 2 ^ φ.fDepth`, hits the exact accept/reject
sink within `numStates - 1` steps, and evaluates identically to `φ.eval`. -/
theorem NCFormula.toLGraph_spec {inN : Nat} :
    ∀ (φ : NCFormula inN),
      (φ.toLGraph.1).numStates ≤ 3 * 2 ^ φ.fDepth ∧
      ∀ x, ∃ k ≤ (φ.toLGraph.1).numStates - 1,
        (φ.toLGraph.1).run x k (φ.toLGraph.1).start =
          if φ.eval x then (φ.toLGraph.1).accept else (φ.toLGraph.1).reject
  | .const b => ⟨by simp [NCFormula.toLGraph, bpConst, NCFormula.fDepth], fun _ =>
      ⟨1, by dsimp only [NCFormula.toLGraph, bpConst]; omega, by cases b <;> rfl⟩⟩
  | .inp i => ⟨by simp [NCFormula.toLGraph, bpInp, NCFormula.fDepth], fun x =>
      ⟨1, by dsimp only [NCFormula.toLGraph, bpInp]; omega, by
        apply Fin.ext; dsimp only [NCFormula.toLGraph, NCFormula.eval, bpInp, LGraph.run, LGraph.step,
          LGraph.start, LGraph.accept, LGraph.reject, EdgeCond.eval]
        by_cases hxi : x i = true <;> simp [hxi]⟩⟩
  | .not φ => by
      obtain ⟨hsz, hrun⟩ := NCFormula.toLGraph_spec φ
      refine ⟨by dsimp only [NCFormula.toLGraph, bpNot, NCFormula.fDepth]
                 have : 2 ^ φ.fDepth ≤ 2 ^ (φ.fDepth + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
                 omega, fun x => ?_⟩
      obtain ⟨k, hk, hkr⟩ := hrun x
      refine ⟨k, hk, ?_⟩
      dsimp only [NCFormula.toLGraph]
      have h3 := φ.toLGraph.2
      have hstart : (bpNot φ.toLGraph.1 h3).start = swapSink φ.toLGraph.1.numStates h3 φ.toLGraph.1.start := by
        apply Fin.ext; dsimp only [LGraph.start, bpNot, swapSink]
        simp [show (0 : Nat) ≠ φ.toLGraph.1.numStates - 1 by omega,
          show (0 : Nat) ≠ φ.toLGraph.1.numStates - 2 by omega]
      rw [hstart, bpNot_run, hkr]
      cases hφ : φ.eval x
      · apply Fin.ext; dsimp only [NCFormula.eval, bpNot, LGraph.accept, LGraph.reject, swapSink]
        simp [hφ, show φ.toLGraph.1.numStates - 2 ≠ φ.toLGraph.1.numStates - 1 by omega]
      · apply Fin.ext; dsimp only [NCFormula.eval, bpNot, LGraph.accept, LGraph.reject, swapSink]
        simp [hφ]
  | .and φ ψ | .or φ ψ => by
      obtain ⟨hszP, hrunP⟩ := NCFormula.toLGraph_spec φ
      obtain ⟨hszQ, hrunQ⟩ := NCFormula.toLGraph_spec ψ
      refine ⟨?_, fun x => by
        dsimp only [NCFormula.toLGraph, NCFormula.eval]
        exact bpSeq_spec φ.toLGraph.1 ψ.toLGraph.1 _ x (φ.eval x) (ψ.eval x) (hrunP x) (hrunQ x)⟩
      dsimp only [NCFormula.toLGraph, bpSeq, NCFormula.fDepth]
      have h1 : 2 ^ φ.fDepth ≤ 2 ^ max φ.fDepth ψ.fDepth := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      have h2 : 2 ^ ψ.fDepth ≤ 2 ^ max φ.fDepth ψ.fDepth := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      have h3 : 2 ^ (max φ.fDepth ψ.fDepth + 1) = 2 * 2 ^ max φ.fDepth ψ.fDepth := by rw [Nat.pow_succ]; ring
      omega

/-- **`NC¹ ⊆ L` (`inNC1_subset_inL`):**
Every single-output `NC¹` decision problem is computed by a polynomial-size deterministic branching
program (`InL`), obtained by unwinding the `O(log n)`-depth circuit into an `NCFormula` tree and
compiling it via `NCFormula.toLGraph`. -/
theorem inNC1_subset_inL {f : BoolProblem} (hout : ∀ n, f.outLen n = 1) (hf : InNC1 f) :
    InL f := by
  obtain ⟨C, cs, ds, cd, hfree, _, hdp, hev⟩ := hf
  let mkF : (n : Nat) → NCFormula (f.inLen n) := fun n =>
    unwindWireAux (C n).gates (C n).gates.length ((C n).outputs ⟨0, by rw [hout n]; decide⟩)
  refine ⟨hout, fun n => (mkF n).toLGraph.1, 3 * 2 ^ cd, cd, fun n => ?_, fun n x j => ?_⟩
  · have hspec := NCFormula.toLGraph_spec (mkF n)
    have hu := unwindWireAux_spec (C n).gates (hfree n) (C n).gates.length (le_refl _)
      ((C n).outputs ⟨0, by rw [hout n]; decide⟩)
    rw [List.take_length] at hu
    have hdepF : (mkF n).fDepth ≤ cd * oracleGateDepth (f.inLen n) :=
      le_trans (le_trans hu.2 (wireDepth_le_circuitDepth (C n) _)) (by simpa [Nat.pow_one] using hdp n)
    have hpow2 : 2 ^ oracleGateDepth (f.inLen n) ≤ 2 * (f.inLen n + 2) := by
      dsimp only [oracleGateDepth]; rw [Nat.pow_succ]
      have hle : 2 ^ Nat.log2 (f.inLen n + 1) ≤ f.inLen n + 1 := Nat.log2_self_le (by omega)
      omega
    have hpowCd : 2 ^ (mkF n).fDepth ≤ 2 ^ cd * (f.inLen n + 2) ^ cd := by
      calc 2 ^ (mkF n).fDepth
          ≤ 2 ^ (cd * oracleGateDepth (f.inLen n)) := Nat.pow_le_pow_right (by decide) hdepF
        _ = (2 ^ oracleGateDepth (f.inLen n)) ^ cd := by rw [Nat.mul_comm, Nat.pow_mul]
        _ ≤ (2 * (f.inLen n + 2)) ^ cd := Nat.pow_le_pow_left hpow2 cd
        _ = 2 ^ cd * (f.inLen n + 2) ^ cd := Nat.mul_pow 2 (f.inLen n + 2) cd
    calc ((mkF n).toLGraph.1).numStates
        ≤ 3 * 2 ^ (mkF n).fDepth := hspec.1
      _ ≤ 3 * (2 ^ cd * (f.inLen n + 2) ^ cd) := Nat.mul_le_mul_left 3 hpowCd
      _ = 3 * 2 ^ cd * (f.inLen n + 2) ^ cd := by ring
  · have hj0 : j = ⟨0, by rw [hout n]; decide⟩ :=
      Fin.ext (by dsimp only; have hjlt : j.val < 1 := (by simpa [hout n] using j.isLt); omega)
    rw [hj0, ← hev n x]
    have hu := unwindWireAux_spec (C n).gates (hfree n) (C n).gates.length (le_refl _)
      ((C n).outputs ⟨0, by rw [hout n]; decide⟩)
    rw [List.take_length] at hu
    have hevalF : (C n).eval x ⟨0, by rw [hout n]; decide⟩ = (mkF n).eval x := (hu.1 x).symm
    rw [hevalF]
    obtain ⟨k, hk, hrun⟩ := (NCFormula.toLGraph_spec (mkF n)).2 x
    let G := (mkF n).toLGraph.1
    have hkle : k ≤ G.numStates := by dsimp only [G] at *; have := (mkF n).toLGraph.1.hPos; omega
    have hadd := G.run_add x k (G.numStates - k) G.start
    rw [Nat.add_sub_cancel' hkle, hrun] at hadd
    dsimp only [LGraph.eval]; change (mkF n).eval x = decide (G.run x G.numStates G.start = G.accept)
    rw [hadd]
    cases hfe : (mkF n).eval x
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [G.run_reject]
      have hne : G.reject ≠ G.accept := fun h => by
        have := congrArg Fin.val h; dsimp only [LGraph.reject, LGraph.accept] at this
        have := G.hPos; omega
      simp [hne]
    · simp only [↓reduceIte]; rw [G.run_accept]; simp

/-- **Savitch's `STCONN ∈ NC²` Corollary (`stconnProblem_inNC2`):**
Directed `s–t` reachability lies in `NC²` via `STCONN ∈ DET ⊆ NC²`. -/
theorem stconnProblem_inNC2 : InNC2 stconnProblem :=
  cook85_det_in_nc2 stconn_inDET

/-- **Cook's Parallel Complexity Taxonomy Chain (`cook85_parallel_taxonomy_chain`):**
Unconditional inclusion chain across Cook (1985):
`NC¹ ⊆ L ⊆ NL ⊆ DET ⊆ NC² ⊆ NC ⊆ P/poly` (with decision-problem restriction `outLen n = 1` for
`L`/`NL`, and unrestricted function-problem inclusions `NC¹ ⊆ DET ⊆ NC² ⊆ NC ⊆ P/poly`),
together with `STCONN ∈ NC²` and `INT_DET ∈ NC²`. -/
theorem cook85_parallel_taxonomy_chain :
    (∀ f, (∀ n, f.outLen n = 1) → InNC1 f → InL f) ∧
    (∀ f, InL f → InNL f) ∧
    (∀ f, InNL f → InDET f) ∧
    (∀ f, InDET f → InNC2 f) ∧
    (∀ f, InNC2 f → InNC f) ∧
    (∀ f, InNC f → InPPoly f) ∧
    (∀ f, InNC1 f → InDET f) ∧
    InNC2 stconnProblem ∧
    InNC2 intDetProblem :=
  ⟨fun _ hout hf => inNC1_subset_inL hout hf,
   fun _ hf => inL_subset_inNL hf,
   fun _ hf => nl_subset_det hf,
   fun _ hf => cook85_det_in_nc2 hf,
   fun _ hf => inNC2_subset_inNC hf,
   fun _ hf => inNC_subset_inPPoly hf,
   fun _ hf => inNC1_subset_inDET hf,
   stconnProblem_inNC2,
   intDetProblem_inNC2⟩

/-! ## Section 5: Concrete `3 × 3` Matrix Witnesses and `CVP` `P/poly`-Completeness Boundary -/

/-- Explicit `3 × 3` integer witness matrix `[[2, 1, 0], [1, 3, -1], [0, 2, 1]]` of determinant `9`. -/
def witnessMat3 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, 1, 0; 1, 3, -1; 0, 2, 1]

/-- Exact determinant of `witnessMat3` is `9`. -/
theorem witnessMat3_det : witnessMat3.det = 9 := by
  decide

/-- **Concrete `3 × 3` Block-Determinant Matrix-Power Witness (`cook85_block_det_3x3_witness`):**
Verifies Cook's block shift-matrix determinant identity on `witnessMat3` for `m = 2`, together
with concrete square entry `(witnessMat3 ^ 2) 0 2 = -1`. -/
theorem cook85_block_det_3x3_witness :
    (∀ i j : Fin 3,
      ((cookBlockMat (fun _ : Fin 2 => witnessMat3)).updateRow
        (Fin.last 2, j) (Pi.single (⟨0, by decide⟩, i) 1)).det = (witnessMat3 ^ 2) i j) ∧
    (witnessMat3 ^ 2) 0 2 = -1 :=
  ⟨fun i j => cook85_block_det_eq_matpow witnessMat3 i j, by decide⟩

/-- **Concrete `3 × 3` Cramer Adjugate Witness (`cramer_adjugate_3x3_witness`):**
Verifies `witnessMat3 * witnessMat3.adjugate = 9 • 1` and `(witnessMat3.adjugate) 0 0 = 5`. -/
theorem cramer_adjugate_3x3_witness :
    witnessMat3 * witnessMat3.adjugate = (9 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
    witnessMat3.adjugate 0 0 = 5 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_adjugate, witnessMat3_det]
  · rw [cramer_adjugate_eq_det_updateRow]; decide

/-- **Concrete `3 × 3` Berkowitz Toeplitz Determinant Witness (`berkowitz_det_3x3_witness`):**
Verifies that `(-1)^3` times entry `(3, 0)` of the product of the 3 Berkowitz Toeplitz matrices
of `witnessMat3` equals `witnessMat3.det = 9`. -/
theorem berkowitz_det_3x3_witness :
    (-1 : ℤ) ^ 3 *
      ((List.finRange 3).map (berkowitzPaddedToeplitz witnessMat3)).prod (Fin.last 3) 0 = 9 := by
  rw [← berkowitz_det_eq_prod_entry, witnessMat3_det]

/-- Input bit-length of the Circuit Value Problem (`cvpProblem`) at parameter `n`:
`n` primary input bits followed by `n` topological gate descriptors, each carrying `3` opcode bits
and two `2 * n`-bit one-hot wire selectors (for inputs `0..n-1` and prior gates `n..2*n-1`). -/
def cvpInLen (n : Nat) : Nat :=
  n + n * (3 + 4 * n)

/-- Bit offset of gate descriptor `k` inside a `cvpInLen n`-bit encoding. -/
def cvpGateOff (n k : Nat) : Nat :=
  n + k * (3 + 4 * n)

private theorem cvp_idx_lt {n : Nat} (k : Fin n) {off : Nat} (hoff : off < 3 + 4 * n) :
    cvpGateOff n k.val + off < cvpInLen n := by
  dsimp only [cvpGateOff, cvpInLen]
  have hk := k.isLt
  have h1 : (k.val + 1) * (3 + 4 * n) ≤ n * (3 + 4 * n) := Nat.mul_le_mul_right _ hk
  have h2 : (k.val + 1) * (3 + 4 * n) = k.val * (3 + 4 * n) + (3 + 4 * n) := by ring
  omega

/-- Evaluate gate `k` of a `cvpProblem` instance given prior gate values `vals`. -/
def cvpGateVal (n : Nat) (x : Fin (cvpInLen n) → Bool) (vals : List Bool) (k : Fin n) : Bool :=
  let op0 := x ⟨cvpGateOff n k.val + 0, cvp_idx_lt k (by omega)⟩
  let op1 := x ⟨cvpGateOff n k.val + 1, cvp_idx_lt k (by omega)⟩
  let op2 := x ⟨cvpGateOff n k.val + 2, cvp_idx_lt k (by omega)⟩
  let wireVal : Nat → Bool := fun j =>
    if h : j < n then x ⟨j, by dsimp only [cvpInLen]; omega⟩
    else vals.getD (j - n) false
  let wA := (List.finRange (2 * n)).any fun j =>
    x ⟨cvpGateOff n k.val + (3 + j.val), cvp_idx_lt k (by have := j.isLt; omega)⟩ && wireVal j.val
  let wB := (List.finRange (2 * n)).any fun j =>
    x ⟨cvpGateOff n k.val + (3 + 2 * n + j.val), cvp_idx_lt k (by have := j.isLt; omega)⟩ &&
      wireVal j.val
  if op0 then (wA || wB)
  else if op1 then (if op2 then (wA && wB) else !wA)
  else op2

/-- Sequentially evaluate the first `m` gates (`m ≤ n`) of a `cvpProblem` instance. -/
def cvpEvalPrefix (n : Nat) (x : Fin (cvpInLen n) → Bool) : (m : Nat) → m ≤ n → List Bool
  | 0, _ => []
  | m + 1, hm =>
      let prev := cvpEvalPrefix n x m (Nat.le_of_succ_le hm)
      prev ++ [cvpGateVal n x prev ⟨m, hm⟩]

private theorem cvpEvalPrefix_length (n : Nat) (x : Fin (cvpInLen n) → Bool) :
    ∀ (m : Nat) (hm : m ≤ n), (cvpEvalPrefix n x m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by simp [cvpEvalPrefix, cvpEvalPrefix_length n x m (Nat.le_of_succ_le hm)]

/-- **Circuit Value Problem (`cvpProblem`):**
At parameter `n`, evaluates a topologically ordered `n`-gate fan-in-2 Boolean circuit on `n` input
bits and outputs the final gate value (`false` for `n = 0`). -/
def cvpProblem : BoolProblem where
  inLen := cvpInLen
  outLen := fun _ => 1
  eval := fun n x _ =>
    if n = 0 then false
    else (cvpEvalPrefix n x n (le_refl n)).getD (n - 1) false

private def emitOrList {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (acc : WireRef inN) : List (WireRef inN) → NCBuilder g inN × WireRef inN
  | [] => (b, acc)
  | w :: ws =>
      let (b1, o) := b.emitOr acc w
      emitOrList b1 o ws

private theorem emitOrList_spec {g : BoolProblem} {inN : Nat} :
    ∀ (ws : List (WireRef inN)) (b : NCBuilder g inN) (acc : WireRef inN),
      acc.ValidIn b.gates.length → (∀ w ∈ ws, w.ValidIn b.gates.length) →
      let res := emitOrList b acc ws
      b.IsPrefix res.1 ∧ res.1.size ≤ b.size + ws.length ∧
      (b.IsOracleFree → res.1.IsOracleFree) ∧
      res.2.ValidIn res.1.gates.length ∧
      ∀ x, res.1.evalWire x res.2 = (b.evalWire x acc || ws.any (b.evalWire x))
  | [], b, acc, hacc, _ => by
      dsimp only [emitOrList]
      exact ⟨NCBuilder.IsPrefix.refl b, by omega, id, hacc, fun _ => by simp⟩
  | w :: ws, b, acc, hacc, hws => by
      dsimp only [emitOrList]
      have ho := b.emitOr_spec (D := max (b.wireDepth acc) (b.wireDepth w))
        ⟨hacc, le_max_left _ _⟩ ⟨hws w List.mem_cons_self, le_max_right _ _⟩
      set b1 := (b.emitOr acc w).1; set o := (b.emitOr acc w).2
      have ih := emitOrList_spec ws b1 o ho.2.1.1 (fun u hu =>
        ((hws u (List.mem_cons_of_mem _ hu))).mono ho.1.pref.length_le)
      refine ⟨ho.1.pref.trans ih.1, by
          have h1 : b1.size ≤ b.size + 1 := ho.1.size_le
          have h2 : (emitOrList b1 o ws).1.size ≤ b1.size + ws.length := ih.2.1
          change (emitOrList b1 o ws).1.size ≤ _; simp only [List.length_cons]; omega,
        fun hf => ih.2.2.1 (ho.1.free hf), ih.2.2.2.1, fun x => ?_⟩
      rw [ih.2.2.2.2 x, ho.2.2 x]
      have hwsEq : ws.any (b1.evalWire x) = ws.any (b.evalWire x) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        constructor <;> rintro ⟨u, hu, he⟩ <;> refine ⟨u, hu, ?_⟩
        · rwa [NCBuilder.evalWire_of_isPrefix ho.1.pref x (hws u (List.mem_cons_of_mem _ hu))] at he
        · rwa [NCBuilder.evalWire_of_isPrefix ho.1.pref x (hws u (List.mem_cons_of_mem _ hu))]
      rw [hwsEq]; simp [List.any_cons, Bool.or_assoc]

private def emitMux {inN : Nat} (b : NCBuilder emptyOracle inN)
    (c t e : WireRef inN) : NCBuilder emptyOracle inN × WireRef inN :=
  let (b1, nc) := b.emitNot c
  let (b2, a1) := b1.emitAnd c t
  let (b3, a2) := b2.emitAnd nc e
  b3.emitOr a1 a2

private theorem emitMux_spec {inN : Nat} (b : NCBuilder emptyOracle inN) (c t e : WireRef inN)
    (hc : c.ValidIn b.gates.length) (ht : t.ValidIn b.gates.length) (he : e.ValidIn b.gates.length) :
    let res := emitMux b c t e
    b.IsPrefix res.1 ∧ res.1.size ≤ b.size + 4 ∧ (b.IsOracleFree → res.1.IsOracleFree) ∧
    res.2.ValidIn res.1.gates.length ∧
    ∀ x, res.1.evalWire x res.2 = if b.evalWire x c then b.evalWire x t else b.evalWire x e := by
  dsimp only [emitMux]
  have h1 := b.emitNot_spec (D := b.wireDepth c) ⟨hc, le_refl _⟩
  set b1 := (b.emitNot c).1; set nc := (b.emitNot c).2
  have h2 := b1.emitAnd_spec (D := max (b1.wireDepth c) (b1.wireDepth t))
    ⟨hc.mono h1.1.pref.length_le, le_max_left _ _⟩ ⟨ht.mono h1.1.pref.length_le, le_max_right _ _⟩
  set b2 := (b1.emitAnd c t).1; set a1 := (b1.emitAnd c t).2
  have h3 := b2.emitAnd_spec (D := max (b2.wireDepth nc) (b2.wireDepth e))
    ⟨h1.2.1.1.mono h2.1.pref.length_le, le_max_left _ _⟩
    ⟨he.mono (h1.1.pref.trans h2.1.pref).length_le, le_max_right _ _⟩
  set b3 := (b2.emitAnd nc e).1; set a2 := (b2.emitAnd nc e).2
  have h4 := b3.emitOr_spec (D := max (b3.wireDepth a1) (b3.wireDepth a2))
    ⟨h2.2.1.1.mono h3.1.pref.length_le, le_max_left _ _⟩ ⟨h3.2.1.1, le_max_right _ _⟩
  refine ⟨((h1.1.pref.trans h2.1.pref).trans h3.1.pref).trans h4.1.pref, by
      have hs1 : b1.size ≤ b.size + 1 := h1.1.size_le
      have hs2 : b2.size ≤ b1.size + 1 := h2.1.size_le
      have hs3 : b3.size ≤ b2.size + 1 := h3.1.size_le
      have hs4 : (b3.emitOr a1 a2).1.size ≤ b3.size + 1 := h4.1.size_le
      change (b3.emitOr a1 a2).1.size ≤ _; omega,
    fun hf => h4.1.free (h3.1.free (h2.1.free (h1.1.free hf))), h4.2.1.1, fun x => ?_⟩
  rw [h4.2.2 x, NCBuilder.evalWire_of_isPrefix h3.1.pref x h2.2.1.1, h2.2.2 x, h3.2.2 x,
    NCBuilder.evalWire_of_isPrefix h1.1.pref x hc, NCBuilder.evalWire_of_isPrefix h1.1.pref x ht,
    NCBuilder.evalWire_of_isPrefix h2.1.pref x h1.2.1.1, h1.2.2 x,
    NCBuilder.evalWire_of_isPrefix (h1.1.pref.trans h2.1.pref) x he]
  cases b.evalWire x c <;> simp

private def emitCvpSel {n : Nat} (b : NCBuilder emptyOracle (cvpInLen n))
    (wF : WireRef (cvpInLen n)) (prevWires : List (WireRef (cvpInLen n)))
    (k : Fin n) (baseOff : Nat) (hbase : baseOff + 2 * n ≤ 3 + 4 * n) :
    NCBuilder emptyOracle (cvpInLen n) × WireRef (cvpInLen n) :=
  let (b1, terms) := emitFinMap b fun (j : Fin (2 * n)) bj =>
    let selW : WireRef (cvpInLen n) := .inp ⟨cvpGateOff n k.val + (baseOff + j.val),
      cvp_idx_lt k (by have := j.isLt; omega)⟩
    let valW : WireRef (cvpInLen n) :=
      if hj : j.val < n then .inp ⟨j.val, by dsimp only [cvpInLen]; omega⟩
      else prevWires.getD (j.val - n) wF
    bj.emitAnd selW valW
  emitOrList b1 wF ((List.finRange (2 * n)).map terms)

private def emitCvpGateStep {n : Nat} (wF : WireRef (cvpInLen n)) (k : Fin n)
    (b0 : NCBuilder emptyOracle (cvpInLen n)) (prev0 : List (WireRef (cvpInLen n))) :
    NCBuilder emptyOracle (cvpInLen n) × WireRef (cvpInLen n) :=
  let (b1, wA) := emitCvpSel b0 wF prev0 k 3 (by omega)
  let (b2, wB) := emitCvpSel b1 wF prev0 k (3 + 2 * n) (by omega)
  let (b3, wNotA) := b2.emitNot wA
  let (b4, wAnd) := b3.emitAnd wA wB
  let (b5, wOr) := b4.emitOr wA wB
  let op0 : WireRef (cvpInLen n) := .inp ⟨cvpGateOff n k.val + 0, cvp_idx_lt k (by omega)⟩
  let op1 : WireRef (cvpInLen n) := .inp ⟨cvpGateOff n k.val + 1, cvp_idx_lt k (by omega)⟩
  let op2 : WireRef (cvpInLen n) := .inp ⟨cvpGateOff n k.val + 2, cvp_idx_lt k (by omega)⟩
  let (b6, w1) := emitMux b5 op2 wAnd wNotA
  let (b7, w2) := emitMux b6 op1 w1 op2
  emitMux b7 op0 wOr w2

private def emitCvpGates (n : Nat) (wF : WireRef (cvpInLen n)) :
    (m : Nat) → m ≤ n → NCBuilder emptyOracle (cvpInLen n) → List (WireRef (cvpInLen n)) →
    NCBuilder emptyOracle (cvpInLen n) × List (WireRef (cvpInLen n))
  | 0, _, b, prev => (b, prev)
  | m + 1, hm, b, prev =>
      let (b0, prev0) := emitCvpGates n wF m (Nat.le_of_succ_le hm) b prev
      let (b8, wOut) := emitCvpGateStep wF ⟨m, hm⟩ b0 prev0
      (b8, prev0 ++ [wOut])

private theorem emitCvpSel_spec {n : Nat} (b : NCBuilder emptyOracle (cvpInLen n))
    (wF : WireRef (cvpInLen n)) (hwF : wF.ValidIn b.gates.length) (heF : ∀ x, b.evalWire x wF = false)
    (prevWires : List (WireRef (cvpInLen n))) (hprevOk : ∀ w ∈ prevWires, w.ValidIn b.gates.length)
    (k : Fin n) (baseOff : Nat) (hbase : baseOff + 2 * n ≤ 3 + 4 * n) :
    let res := emitCvpSel b wF prevWires k baseOff hbase
    b.IsPrefix res.1 ∧ res.1.size ≤ b.size + 4 * n ∧ (b.IsOracleFree → res.1.IsOracleFree) ∧
    res.2.ValidIn res.1.gates.length ∧
    ∀ x, res.1.evalWire x res.2 =
      (List.finRange (2 * n)).any fun j =>
        x ⟨cvpGateOff n k.val + (baseOff + j.val), cvp_idx_lt k (by have := j.isLt; omega)⟩ &&
          (if hj : j.val < n then x ⟨j.val, by dsimp only [cvpInLen]; omega⟩
           else (prevWires.map (b.evalWire x)).getD (j.val - n) false) := by
  dsimp only [emitCvpSel]
  have hPrevGet : ∀ idx, (prevWires.getD idx wF).ValidIn b.gates.length := fun idx => by
    rw [List.getD_eq_getElem?_getD]
    cases hget : prevWires[idx]? with
    | none => exact hwF
    | some w => exact hprevOk w (List.mem_of_getElem? hget)
  have hPrevEv : ∀ x idx, b.evalWire x (prevWires.getD idx wF) =
      (prevWires.map (b.evalWire x)).getD idx false := fun x idx => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases prevWires[idx]? with
    | none => exact heF x
    | some _ => rfl
  have hm := emitFinMap_spec b (fun (j : Fin (2 * n)) bj =>
    let selW : WireRef (cvpInLen n) := .inp ⟨cvpGateOff n k.val + (baseOff + j.val),
      cvp_idx_lt k (by have := j.isLt; omega)⟩
    let valW : WireRef (cvpInLen n) :=
      if hj : j.val < n then .inp ⟨j.val, by dsimp only [cvpInLen]; omega⟩
      else prevWires.getD (j.val - n) wF
    bj.emitAnd selW valW)
    (fun b' j w => w.ValidIn b'.gates.length ∧ ∀ x, b'.evalWire x w =
      (x ⟨cvpGateOff n k.val + (baseOff + j.val), cvp_idx_lt k (by have := j.isLt; omega)⟩ &&
        (if hj : j.val < n then x ⟨j.val, by dsimp only [cvpInLen]; omega⟩
         else (prevWires.map (b.evalWire x)).getD (j.val - n) false)))
    (fun hp j w h => ⟨h.1.mono hp.length_le, fun x => by
      rw [NCBuilder.evalWire_of_isPrefix hp x h.1]; exact h.2 x⟩)
    1 (b.depth + 1) (fun j bj hp => by
      let selW : WireRef (cvpInLen n) := .inp ⟨cvpGateOff n k.val + (baseOff + j.val),
        cvp_idx_lt k (by have := j.isLt; omega)⟩
      let valW : WireRef (cvpInLen n) :=
        if hj : j.val < n then .inp ⟨j.val, by dsimp only [cvpInLen]; omega⟩
        else prevWires.getD (j.val - n) wF
      have hv : valW.ValidIn b.gates.length := by
        dsimp only [valW]; split_ifs
        · trivial
        · exact hPrevGet (j.val - n)
      have hvD : bj.WireOk b.depth valW := by
        refine ⟨hv.mono hp.length_le, ?_⟩
        dsimp only [valW]; split_ifs
        · exact Nat.zero_le _
        · rw [NCBuilder.wireDepth_of_isPrefix hp (hPrevGet (j.val - n))]
          cases hw : prevWires.getD (j.val - n) wF with
          | inp _ => exact Nat.zero_le _
          | gate idx _ => exact getD_le_listMax _ idx
      have ha := bj.emitAnd_spec
        (bj.wireOk_inp b.depth ⟨cvpGateOff n k.val + (baseOff + j.val), cvp_idx_lt k (by have := j.isLt; omega)⟩)
        hvD
      refine ⟨ha.1, ha.2.1.1, fun x => ?_⟩
      rw [ha.2.2 x]
      have hsel : bj.evalWire x selW =
          x ⟨cvpGateOff n k.val + (baseOff + j.val), cvp_idx_lt k (by have := j.isLt; omega)⟩ := rfl
      rw [hsel]; congr 1
      rw [NCBuilder.evalWire_of_isPrefix hp x hv]
      dsimp only [valW]; split_ifs
      · rfl
      · exact hPrevEv x (j.val - n))
  set b1 := (emitFinMap b _).1; set terms := (emitFinMap b _).2
  have hor := emitOrList_spec ((List.finRange (2 * n)).map terms) b1 wF
    (hwF.mono hm.1.pref.length_le) (fun w hw => by
      rcases List.mem_map.mp hw with ⟨j, _, rfl⟩; exact (hm.2 j).1)
  refine ⟨hm.1.pref.trans hor.1, by
      have h1 : b1.size ≤ b.size + 2 * n * 1 := hm.1.size_le
      have h2 : (emitOrList b1 wF ((List.finRange (2 * n)).map terms)).1.size ≤
          b1.size + ((List.finRange (2 * n)).map terms).length := hor.2.1
      change (emitOrList b1 wF _).1.size ≤ _
      simp only [List.length_map, List.length_finRange] at h2; omega,
    fun hf => hor.2.2.1 (hm.1.free hf), hor.2.2.2.1, fun x => ?_⟩
  rw [hor.2.2.2.2 x, NCBuilder.evalWire_of_isPrefix hm.1.pref x hwF, heF x, Bool.false_or,
    List.any_map]
  congr 1; funext j; exact (hm.2 j).2 x

private theorem emitCvpGateStep_spec {n : Nat} (wF : WireRef (cvpInLen n)) (k : Fin n)
    (b0 : NCBuilder emptyOracle (cvpInLen n)) (hwF0 : wF.ValidIn b0.gates.length)
    (heF0 : ∀ x, b0.evalWire x wF = false)
    (prev0 : List (WireRef (cvpInLen n))) (hprev0 : ∀ w ∈ prev0, w.ValidIn b0.gates.length) :
    let res := emitCvpGateStep wF k b0 prev0
    b0.IsPrefix res.1 ∧ res.1.size ≤ b0.size + (8 * n + 15) ∧
    (b0.IsOracleFree → res.1.IsOracleFree) ∧ res.2.ValidIn res.1.gates.length ∧
    ∀ x, res.1.evalWire x res.2 = cvpGateVal n x (prev0.map (b0.evalWire x)) k := by
  dsimp only [emitCvpGateStep]
  have h1 := emitCvpSel_spec b0 wF hwF0 heF0 prev0 hprev0 k 3 (by omega)
  generalize h1e : emitCvpSel b0 wF prev0 k 3 (by omega) = r1 at h1 ⊢
  rcases r1 with ⟨b1, wA⟩; dsimp only at h1 ⊢
  have hwF1 : wF.ValidIn b1.gates.length := hwF0.mono h1.1.length_le
  have heF1 : ∀ x, b1.evalWire x wF = false := fun x =>
    (NCBuilder.evalWire_of_isPrefix h1.1 x hwF0).trans (heF0 x)
  have h2 := emitCvpSel_spec b1 wF hwF1 heF1 prev0
    (fun w hw => (hprev0 w hw).mono h1.1.length_le) k (3 + 2 * n) (by omega)
  generalize h2e : emitCvpSel b1 wF prev0 k (3 + 2 * n) (by omega) = r2 at h2 ⊢
  rcases r2 with ⟨b2, wB⟩; dsimp only at h2 ⊢
  have h3 := b2.emitNot_spec (D := b2.wireDepth wA) ⟨h1.2.2.2.1.mono h2.1.length_le, le_refl _⟩
  generalize h3e : b2.emitNot wA = r3 at h3 ⊢; rcases r3 with ⟨b3, wNotA⟩; dsimp only at h3 ⊢
  have h4 := b3.emitAnd_spec (D := max (b3.wireDepth wA) (b3.wireDepth wB))
    ⟨h1.2.2.2.1.mono (h2.1.trans h3.1.pref).length_le, le_max_left _ _⟩
    ⟨h2.2.2.2.1.mono h3.1.pref.length_le, le_max_right _ _⟩
  generalize h4e : b3.emitAnd wA wB = r4 at h4 ⊢; rcases r4 with ⟨b4, wAnd⟩; dsimp only at h4 ⊢
  have h5 := b4.emitOr_spec (D := max (b4.wireDepth wA) (b4.wireDepth wB))
    ⟨h1.2.2.2.1.mono ((h2.1.trans h3.1.pref).trans h4.1.pref).length_le, le_max_left _ _⟩
    ⟨h2.2.2.2.1.mono (h3.1.pref.trans h4.1.pref).length_le, le_max_right _ _⟩
  generalize h5e : b4.emitOr wA wB = r5 at h5 ⊢; rcases r5 with ⟨b5, wOr⟩; dsimp only at h5 ⊢
  let op0 : WireRef (cvpInLen n) := .inp ⟨cvpGateOff n k.val + 0, cvp_idx_lt k (by omega)⟩
  let op1 : WireRef (cvpInLen n) := .inp ⟨cvpGateOff n k.val + 1, cvp_idx_lt k (by omega)⟩
  let op2 : WireRef (cvpInLen n) := .inp ⟨cvpGateOff n k.val + 2, cvp_idx_lt k (by omega)⟩
  have h6 := emitMux_spec b5 op2 wAnd wNotA trivial
    (h4.2.1.1.mono h5.1.pref.length_le) (h3.2.1.1.mono (h4.1.pref.trans h5.1.pref).length_le)
  generalize h6e : emitMux b5 op2 wAnd wNotA = r6 at h6 ⊢; rcases r6 with ⟨b6, w1⟩; dsimp only at h6 ⊢
  have h7 := emitMux_spec b6 op1 w1 op2 trivial h6.2.2.2.1 trivial
  generalize h7e : emitMux b6 op1 w1 op2 = r7 at h7 ⊢; rcases r7 with ⟨b7, w2⟩; dsimp only at h7 ⊢
  have h8 := emitMux_spec b7 op0 wOr w2 trivial
    (h5.2.1.1.mono (h6.1.trans h7.1).length_le) h7.2.2.2.1
  generalize h8e : emitMux b7 op0 wOr w2 = r8 at h8 ⊢; rcases r8 with ⟨b8, wOut⟩; dsimp only at h8 ⊢
  refine ⟨((((((h1.1.trans h2.1).trans h3.1.pref).trans h4.1.pref).trans h5.1.pref).trans h6.1).trans
      h7.1).trans h8.1, by
      have hs1 := h1.2.1; have hs2 := h2.2.1; have hs3 := h3.1.size_le; have hs4 := h4.1.size_le
      have hs5 := h5.1.size_le; have hs6 := h6.2.1; have hs7 := h7.2.1; have hs8 := h8.2.1; omega,
    fun hf => h8.2.2.1 (h7.2.2.1 (h6.2.2.1 (h5.1.free (h4.1.free (h3.1.free (h2.2.2.1 (h1.2.2.1 hf))))))),
    h8.2.2.2.1, fun x => ?_⟩
  have hprev1 : prev0.map (b1.evalWire x) = prev0.map (b0.evalWire x) :=
    List.map_congr_left fun w hw => NCBuilder.evalWire_of_isPrefix h1.1 x (hprev0 w hw)
  have hwB_ev := h2.2.2.2.2 x; rw [hprev1] at hwB_ev
  rw [h8.2.2.2.2 x, h7.2.2.2.2 x, h6.2.2.2.2 x,
    NCBuilder.evalWire_of_isPrefix (h6.1.trans h7.1) x h5.2.1.1, h5.2.2 x,
    NCBuilder.evalWire_of_isPrefix h5.1.pref x h4.2.1.1, h4.2.2 x,
    NCBuilder.evalWire_of_isPrefix (h4.1.pref.trans h5.1.pref) x h3.2.1.1, h3.2.2 x,
    NCBuilder.evalWire_of_isPrefix ((h2.1.trans h3.1.pref).trans h4.1.pref) x h1.2.2.2.1,
    NCBuilder.evalWire_of_isPrefix (h2.1.trans h3.1.pref) x h1.2.2.2.1,
    NCBuilder.evalWire_of_isPrefix h2.1 x h1.2.2.2.1,
    NCBuilder.evalWire_of_isPrefix (h3.1.pref.trans h4.1.pref) x h2.2.2.2.1,
    NCBuilder.evalWire_of_isPrefix h3.1.pref x h2.2.2.2.1, h1.2.2.2.2 x, hwB_ev]; rfl

private theorem emitCvpGates_spec (n : Nat) (b : NCBuilder emptyOracle (cvpInLen n))
    (wF : WireRef (cvpInLen n)) (hwF : wF.ValidIn b.gates.length) (heF : ∀ x, b.evalWire x wF = false) :
    ∀ (m : Nat) (hm : m ≤ n),
      let res := emitCvpGates n wF m hm b []
      b.IsPrefix res.1 ∧ res.1.size ≤ b.size + m * (8 * n + 15) ∧
      (b.IsOracleFree → res.1.IsOracleFree) ∧
      (∀ w ∈ res.2, w.ValidIn res.1.gates.length) ∧
      ∀ x, res.2.map (res.1.evalWire x) = cvpEvalPrefix n x m hm
  | 0, _ => by
      dsimp only [emitCvpGates, cvpEvalPrefix]
      exact ⟨NCBuilder.IsPrefix.refl b, by omega, id, fun _ h => by simp at h, fun _ => rfl⟩
  | m + 1, hm => by
      dsimp only [emitCvpGates]
      have ih := emitCvpGates_spec n b wF hwF heF m (Nat.le_of_succ_le hm)
      generalize h0e : emitCvpGates n wF m (Nat.le_of_succ_le hm) b [] = r0 at ih ⊢
      rcases r0 with ⟨b0, prev0⟩; dsimp only at ih ⊢
      have hstep := emitCvpGateStep_spec wF ⟨m, hm⟩ b0 (hwF.mono ih.1.length_le)
        (fun x => (NCBuilder.evalWire_of_isPrefix ih.1 x hwF).trans (heF x)) prev0 ih.2.2.2.1
      generalize hse : emitCvpGateStep wF ⟨m, hm⟩ b0 prev0 = r1 at hstep ⊢
      rcases r1 with ⟨b8, wOut⟩; dsimp only at hstep ⊢
      refine ⟨ih.1.trans hstep.1, by
          have hs0 := ih.2.1; have hs1 := hstep.2.1
          have hr : (m + 1) * (8 * n + 15) = m * (8 * n + 15) + (8 * n + 15) := (by ring); omega,
        fun hf => hstep.2.2.1 (ih.2.2.1 hf), fun w hw => by
          rcases List.mem_append.mp hw with hp | hEq
          · exact (ih.2.2.2.1 w hp).mono hstep.1.length_le
          · rcases List.mem_singleton.mp hEq with rfl; exact hstep.2.2.2.1,
        fun x => by
          simp only [List.map_append, List.map_singleton, cvpEvalPrefix]
          have hpm : prev0.map (b8.evalWire x) = cvpEvalPrefix n x m (Nat.le_of_succ_le hm) := by
            rw [← ih.2.2.2.2 x]
            exact List.map_congr_left fun w hw => NCBuilder.evalWire_of_isPrefix hstep.1 x (ih.2.2.2.1 w hw)
          rw [hpm, hstep.2.2.2.2 x, ih.2.2.2.2 x]⟩

/-- **`CVP ∈ P/poly` (`cvpProblem_inPPoly`):**
The Circuit Value Problem is computed by a polynomial-size family of oracle-free Boolean circuits. -/
theorem cvpProblem_inPPoly : InPPoly cvpProblem := by
  let C : (n : Nat) → NCOracleCircuit emptyOracle (cvpInLen n) 1 := fun n =>
    let (b0, wF) := (NCBuilder.empty emptyOracle (cvpInLen n)).emitConst false
    let (b1, outs) := emitCvpGates n wF n (le_refl n) b0 []
    b1.toCircuit fun _ => if n = 0 then wF else outs.getD (n - 1) wF
  refine ⟨C, 25, 2, fun n => ?_, fun n => ?_, fun n x => ?_⟩
  · have h0 := (NCBuilder.empty emptyOracle (cvpInLen n)).emitConst_spec false 0
    have h1 := emitCvpGates_spec n _ _ h0.2.1.1 h0.2.2 n (le_refl n)
    exact h1.2.2.1 (h0.1.free (fun _ h => nomatch h))
  · have h0 := (NCBuilder.empty emptyOracle (cvpInLen n)).emitConst_spec false 0
    set b0 := ((NCBuilder.empty emptyOracle (cvpInLen n)).emitConst false).1
    set wF := ((NCBuilder.empty emptyOracle (cvpInLen n)).emitConst false).2
    have h1 := emitCvpGates_spec n b0 wF h0.2.1.1 h0.2.2 n (le_refl n)
    have hsz : (C n).size ≤ 1 + n * (8 * n + 15) := by
      have hs0 : b0.size ≤ 1 := by
        simpa [b0, NCBuilder.empty, NCBuilder.size, gatesSize] using h0.1.size_le
      have hs1 : (emitCvpGates n wF n (le_refl n) b0 []).1.size ≤ b0.size + n * (8 * n + 15) := h1.2.1
      change (emitCvpGates n wF n (le_refl n) b0 []).1.size ≤ _; omega
    have hlen : n ≤ cvpInLen n := by dsimp only [cvpInLen]; omega
    have hsq : n * n ≤ (cvpInLen n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h1le : 1 ≤ (cvpInLen n + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have hnle : n ≤ (cvpInLen n + 2) ^ 2 := by nlinarith
    have hr : n * (8 * n + 15) = 8 * (n * n) + 15 * n := by ring
    change (C n).size ≤ 25 * (cvpInLen n + 2) ^ 2; omega
  · have h0 := (NCBuilder.empty emptyOracle (cvpInLen n)).emitConst_spec false 0
    set b0 := ((NCBuilder.empty emptyOracle (cvpInLen n)).emitConst false).1
    set wF := ((NCBuilder.empty emptyOracle (cvpInLen n)).emitConst false).2
    have h1 := emitCvpGates_spec n b0 wF h0.2.1.1 h0.2.2 n (le_refl n)
    set b1 := (emitCvpGates n wF n (le_refl n) b0 []).1
    set outs := (emitCvpGates n wF n (le_refl n) b0 []).2
    funext _; dsimp only [C, cvpProblem, NCOracleCircuit.eval, NCBuilder.toCircuit]
    by_cases hn : n = 0
    · have hev0 : b1.evalWire x wF = false :=
        (NCBuilder.evalWire_of_isPrefix h1.1 x h0.2.1.1).trans (h0.2.2 x)
      subst hn; exact hev0
    · simp only [hn, ↓reduceIte]
      have hget : b1.evalWire x (outs.getD (n - 1) wF) =
          (outs.map (b1.evalWire x)).getD (n - 1) false := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases outs[n - 1]? with
        | none => exact (NCBuilder.evalWire_of_isPrefix h1.1 x h0.2.1.1).trans (h0.2.2 x)
        | some _ => rfl
      change b1.evalWire x (outs.getD (n - 1) wF) = _
      rw [hget, h1.2.2.2.2 x]

private def cvpWireSelBit {inN : Nat} (N k : Nat) (w : WireRef inN) (j : Nat) : Bool :=
  match w with
  | .inp i => decide (j = i.val)
  | .gate idx _ => decide (idx < k ∧ j = N + idx)

private def encodeCircuitForCvp {inN : Nat} (C : NCOracleCircuit emptyOracle inN 1)
    (N : Nat) (wF wT : WireRef inN) (idx : Fin (cvpInLen N)) : WireRef inN :=
  if idx.val < N then
    if hi : idx.val < inN then .inp ⟨idx.val, hi⟩ else wF
  else
    let rel := idx.val - N
    let k := rel / (3 + 4 * N)
    let off := rel % (3 + 4 * N)
    let gt : NCOracleGate emptyOracle inN :=
      if k < C.gates.length then C.gates.getD k (.const false)
      else if k = N - 1 then .or (C.outputs ⟨0, Nat.zero_lt_one⟩) (C.outputs ⟨0, Nat.zero_lt_one⟩)
      else .const false
    let bit : Bool :=
      match gt with
      | .const false => false
      | .const true => decide (off = 2)
      | .not a =>
          if off = 1 then true
          else if 3 ≤ off ∧ off < 3 + 2 * N then cvpWireSelBit N k a (off - 3)
          else false
      | .and a b =>
          if off = 1 ∨ off = 2 then true
          else if 3 ≤ off ∧ off < 3 + 2 * N then cvpWireSelBit N k a (off - 3)
          else if 3 + 2 * N ≤ off ∧ off < 3 + 4 * N then cvpWireSelBit N k b (off - (3 + 2 * N))
          else false
      | .or a b =>
          if off = 0 then true
          else if 3 ≤ off ∧ off < 3 + 2 * N then cvpWireSelBit N k a (off - 3)
          else if 3 + 2 * N ≤ off ∧ off < 3 + 4 * N then cvpWireSelBit N k b (off - (3 + 2 * N))
          else false
      | .oracle _ _ => false
    if bit then wT else wF

private theorem cvp_sel_any_eq {inN : Nat} (N k : Nat) (hin : inN ≤ N) (hk : k ≤ N)
    (x : Fin inN → Bool) (vals : List Bool) (w : WireRef inN) :
    (List.finRange (2 * N)).any (fun j => cvpWireSelBit N k w j.val &&
      (if _hj : j.val < N then (if hi : j.val < inN then x ⟨j.val, hi⟩ else false)
       else vals.getD (j.val - N) false)) =
      match w with
      | .inp i => x i
      | .gate idx _ => if idx < k then vals.getD idx false else false := by
  cases w with
  | inp i =>
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, cvpWireSelBit,
        decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj, hval⟩
        have hlt : i.val < N := lt_of_lt_of_le i.isLt hin
        simpa [hj, hlt, i.isLt] using hval
      · intro hx
        refine ⟨⟨i.val, by have := i.isLt; omega⟩, rfl, ?_⟩
        have hlt : i.val < N := lt_of_lt_of_le i.isLt hin
        simpa [hlt, i.isLt] using hx
  | gate idx bit =>
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, cvpWireSelBit,
        decide_eq_true_eq]
      constructor
      · rintro ⟨j, ⟨hidx, hj⟩, hval⟩
        simp only [hidx, ↓reduceIte]
        have hge : ¬ (N + idx < N) := by omega
        simpa [hj, hge, Nat.add_sub_cancel_left] using hval
      · intro hval
        by_cases hidx : idx < k
        · simp only [hidx, ↓reduceIte] at hval
          refine ⟨⟨N + idx, by omega⟩, ⟨hidx, rfl⟩, ?_⟩
          have hge : ¬ (N + idx < N) := by omega
          simpa [hge, Nat.add_sub_cancel_left] using hval
        · simp [hidx] at hval

/-- **`P/poly`-Hardness of `CVP` under `≤_{NC¹}` (`inPPoly_nc1Reduces_cvp`):**
Every single-output `P/poly` decision problem `NC¹`-reduces to `cvpProblem` via a single `CVP`
oracle call of polynomial parameter `N = max (f.inLen n) (C n).gates.length + 1`. -/
theorem inPPoly_nc1Reduces_cvp {f : BoolProblem} (hout : ∀ n, f.outLen n = 1) (hf : InPPoly f) :
    NC1Reduces f cvpProblem := by
  obtain ⟨C, cs, ds, hfree, hsz, hev⟩ := hf
  let C1 : (n : Nat) → NCOracleCircuit emptyOracle (f.inLen n) 1 := fun n =>
    { gates := (C n).gates, outputs := fun _ => (C n).outputs ⟨0, by rw [hout n]; decide⟩ }
  let NOf : Nat → Nat := fun n => max (f.inLen n) (C n).gates.length + 1
  let mkCirc : (n : Nat) → NCOracleCircuit cvpProblem (f.inLen n) (f.outLen n) := fun n =>
    let (b0, wF) := (NCBuilder.empty cvpProblem (f.inLen n)).emitConst false
    let (b1, wT) := b0.emitConst true
    let (b2, out) := b1.emitOracle (NOf n) (encodeCircuitForCvp (C1 n) (NOf n) wF wT)
    b2.toCircuit fun _ => out ⟨0, Nat.zero_lt_one⟩
  let deg := max ds 1
  let K := cs + 2
  obtain ⟨B, _, hB⟩ := oracleGateDepth_poly_le (8 * K * K) (2 * deg)
  have hspec : ∀ n, (mkCirc n).size ≤ (8 * K * K + 4) * (f.inLen n + 2) ^ (2 * deg) ∧
      (mkCirc n).depth ≤ (B + 2) * oracleGateDepth (f.inLen n) ∧
      ∀ x, (mkCirc n).eval x = f.eval n x := by
    intro n
    have hlenLe : (C n).gates.length ≤ (C n).size := by
      have h1 : ∀ (gs : List (NCOracleGate emptyOracle (f.inLen n))), gs.length ≤ gatesSize gs := by
        intro gs; induction gs with
        | nil => simp [gatesSize]
        | cons gt tl ih =>
            simp only [gatesSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
            have := gt.gateSize_pos; omega
      exact h1 (C n).gates
    have hNle : NOf n ≤ K * (f.inLen n + 2) ^ deg := by
      have hpow1 : (f.inLen n + 2) ^ ds ≤ (f.inLen n + 2) ^ deg :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hpow2 : f.inLen n + 2 ≤ (f.inLen n + 2) ^ deg := by
        conv_lhs => rw [← Nat.pow_one (f.inLen n + 2)]
        exact Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have h1 : (C n).gates.length ≤ cs * (f.inLen n + 2) ^ deg :=
        le_trans (le_trans hlenLe (hsz n)) (Nat.mul_le_mul_left cs hpow1)
      have hpos : 1 ≤ (f.inLen n + 2) ^ deg := Nat.one_le_pow deg _ (by omega)
      have hmul : (cs + 2) * (f.inLen n + 2) ^ deg =
          cs * (f.inLen n + 2) ^ deg + 2 * (f.inLen n + 2) ^ deg := by ring
      dsimp only [NOf, K]; omega
    have hCvpLen : cvpInLen (NOf n) ≤ 8 * K * K * (f.inLen n + 2) ^ (2 * deg) := by
      have h1 : cvpInLen (NOf n) ≤ 8 * (NOf n) * (NOf n) := by
        dsimp only [cvpInLen]; have : 1 ≤ NOf n := by dsimp only [NOf]; omega
        nlinarith
      have h2 : NOf n * NOf n ≤ K * K * (f.inLen n + 2) ^ (2 * deg) := by
        have hsq := Nat.mul_le_mul hNle hNle
        have hr : K * (f.inLen n + 2) ^ deg * (K * (f.inLen n + 2) ^ deg) =
            K * K * (f.inLen n + 2) ^ (2 * deg) := by
          rw [show 2 * deg = deg + deg by omega, Nat.pow_add]; ring
        linarith
      have hr : 8 * (NOf n) * (NOf n) = 8 * (NOf n * NOf n) := by ring
      have hr2 : 8 * (K * K * (f.inLen n + 2) ^ (2 * deg)) =
          8 * K * K * (f.inLen n + 2) ^ (2 * deg) := by ring
      omega
    have h0 := (NCBuilder.empty cvpProblem (f.inLen n)).emitConst_spec false 0
    set b0 := ((NCBuilder.empty cvpProblem (f.inLen n)).emitConst false).1
    set wF := ((NCBuilder.empty cvpProblem (f.inLen n)).emitConst false).2
    have h1 := b0.emitConst_spec true 0
    set b1 := (b0.emitConst true).1; set wT := (b0.emitConst true).2
    have hor := emitOracle_bounds b1 (NOf n) (D := 0) (encodeCircuitForCvp (C1 n) (NOf n) wF wT)
      (fun idx => by
        dsimp only [encodeCircuitForCvp]
        split_ifs <;> first
          | exact b1.wireOk_inp 0 _ | exact h1.2.1 | exact h0.2.1.mono h1.1.pref (le_refl 0))
    have htot := ((toOracleBounds h0.1).trans (toOracleBounds h1.1)).trans hor.1
    refine ⟨?_, ?_, fun x => ?_⟩
    · have hszC : (mkCirc n).size ≤ 1 + 1 + (cvpInLen (NOf n) + 1) := by
        simpa [mkCirc, b0, b1, wF, wT, cvpProblem, NCOracleCircuit.size, NCBuilder.toCircuit,
          NCBuilder.size, NCBuilder.empty, gatesSize] using htot.size_le
      have hpos : 1 ≤ (f.inLen n + 2) ^ (2 * deg) := Nat.one_le_pow _ _ (by omega)
      have hr : (8 * K * K + 4) * (f.inLen n + 2) ^ (2 * deg) =
          8 * K * K * (f.inLen n + 2) ^ (2 * deg) + 4 * (f.inLen n + 2) ^ (2 * deg) := by ring
      omega
    · have hdpC : (mkCirc n).depth ≤ oracleGateDepth (cvpInLen (NOf n)) := by
        have hd := htot.depth_le
        have h0d : (NCBuilder.empty cvpProblem (f.inLen n)).depth = 0 := by
          simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
        rw [h0d] at hd
        have hsimp : max (max 0 0) (0 + oracleGateDepth (cvpInLen (NOf n))) =
            oracleGateDepth (cvpInLen (NOf n)) := by omega
        simpa [mkCirc, b0, b1, wF, wT, cvpProblem, NCOracleCircuit.depth, NCBuilder.toCircuit,
          NCBuilder.depth, hsimp] using hd
      have hlog := le_trans (oracleGateDepth_mono hCvpLen) (hB (f.inLen n))
      have hpos := oracleGateDepth_pos (f.inLen n)
      have hr : (B + 2) * oracleGateDepth (f.inLen n) =
          B * oracleGateDepth (f.inLen n) + 2 * oracleGateDepth (f.inLen n) := by ring
      omega
    · funext j
      have hj0 : j = ⟨0, by rw [hout n]; decide⟩ :=
        Fin.ext (by dsimp only; have hjlt : j.val < 1 := (by simpa [hout n] using j.isLt); omega)
      rw [hj0, ← hev n x]
      dsimp only [mkCirc, NCOracleCircuit.eval, NCBuilder.toCircuit]
      change (b1.emitOracle (NOf n) _).1.evalWire x ((b1.emitOracle (NOf n) _).2 ⟨0, Nat.zero_lt_one⟩) = _
      rw [hor.2.2 x ⟨0, Nat.zero_lt_one⟩]
      set N := NOf n
      let inp : Fin (cvpInLen N) → Bool := fun i => b1.evalWire x (encodeCircuitForCvp (C1 n) N wF wT i)
      have heF : b1.evalWire x wF = false :=
        (NCBuilder.evalWire_of_isPrefix h1.1.pref x h0.2.1.1).trans (h0.2.2 x)
      have heT : b1.evalWire x wT = true := h1.2.2 x
      have hinpLow : ∀ (idx : Nat) (h : idx < N),
          inp ⟨idx, by dsimp only [cvpInLen]; omega⟩ =
            if hi : idx < f.inLen n then x ⟨idx, hi⟩ else false := fun idx h => by
        dsimp only [inp, encodeCircuitForCvp]
        simp only [h, ↓reduceIte]; split_ifs
        · rfl
        · exact heF
      have hinpGate : ∀ (k : Fin N) (off : Nat) (hoff : off < 3 + 4 * N),
          inp ⟨cvpGateOff N k.val + off, cvp_idx_lt k hoff⟩ =
            let gt := if k.val < (C n).gates.length then (C n).gates.getD k.val (.const false)
              else if k.val = N - 1 then .or ((C n).outputs ⟨0, by rw [hout n]; decide⟩)
                ((C n).outputs ⟨0, by rw [hout n]; decide⟩)
              else .const false
            match gt with
            | .const false => false
            | .const true => decide (off = 2)
            | .not a => if off = 1 then true
                else if 3 ≤ off ∧ off < 3 + 2 * N then cvpWireSelBit N k.val a (off - 3) else false
            | .and a b => if off = 1 ∨ off = 2 then true
                else if 3 ≤ off ∧ off < 3 + 2 * N then cvpWireSelBit N k.val a (off - 3)
                else if 3 + 2 * N ≤ off ∧ off < 3 + 4 * N then cvpWireSelBit N k.val b (off - (3 + 2 * N))
                else false
            | .or a b => if off = 0 then true
                else if 3 ≤ off ∧ off < 3 + 2 * N then cvpWireSelBit N k.val a (off - 3)
                else if 3 + 2 * N ≤ off ∧ off < 3 + 4 * N then cvpWireSelBit N k.val b (off - (3 + 2 * N))
                else false
            | .oracle _ _ => false := fun k off hoff => by
        dsimp only [inp, encodeCircuitForCvp, cvpGateOff, C1]
        have hge : ¬ (N + k.val * (3 + 4 * N) + off < N) := by omega
        have hrel : N + k.val * (3 + 4 * N) + off - N = k.val * (3 + 4 * N) + off := by omega
        have hdiv : (k.val * (3 + 4 * N) + off) / (3 + 4 * N) = k.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hoff, Nat.add_zero]
        have hmod : (k.val * (3 + 4 * N) + off) % (3 + 4 * N) = off := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
        simp only [hge, ↓reduceIte, hrel, hdiv, hmod]
        have hBool : ∀ b : Bool, b1.evalWire x (if b = true then wT else wF) = b :=
          fun b => by cases b <;> first | exact heF | exact heT
        rw [hBool]
        cases (if k.val < (C n).gates.length then (C n).gates.getD k.val (.const false)
          else if k.val = N - 1 then .or ((C n).outputs ⟨0, by rw [hout n]; decide⟩)
            ((C n).outputs ⟨0, by rw [hout n]; decide⟩) else .const false) with
        | const b => cases b <;> rfl
        | _ => rfl
      have hcvpStep : ∀ (k : Fin N) (vals : List Bool),
          (∀ idx < k.val, vals.getD idx false =
            if idx < (C n).gates.length then
              ((evalGates x [] (C n).gates).getD idx (fun _ => false)) 0
            else false) →
          cvpGateVal N inp vals k =
            if k.val < (C n).gates.length then
              ((evalGates x [] (C n).gates).getD k.val (fun _ => false)) 0
            else if k.val = N - 1 then (C n).eval x ⟨0, by rw [hout n]; decide⟩
            else false := fun k vals hvals => by
        have hwireVal : ∀ w : WireRef (f.inLen n),
            (List.finRange (2 * N)).any (fun j => cvpWireSelBit N k.val w j.val &&
              (if hj : j.val < N then inp ⟨j.val, by dsimp only [cvpInLen]; omega⟩
               else vals.getD (j.val - N) false)) =
            match w with
            | .inp i => x i
            | .gate idx _ => if idx < k.val then vals.getD idx false else false := fun w => by
          have heq : (fun j : Fin (2 * N) => cvpWireSelBit N k.val w j.val &&
              (if hj : j.val < N then inp ⟨j.val, by dsimp only [cvpInLen]; omega⟩
               else vals.getD (j.val - N) false)) =
              (fun j : Fin (2 * N) => cvpWireSelBit N k.val w j.val &&
                (if _hj : j.val < N then (if hi : j.val < f.inLen n then x ⟨j.val, hi⟩ else false)
                 else vals.getD (j.val - N) false)) := by
            funext j; congr 1; by_cases hj : j.val < N
            · simp only [hj, ↓reduceDIte]; exact hinpLow j.val hj
            · simp only [hj, ↓reduceDIte]
          rw [heq, cvp_sel_any_eq N k.val (by dsimp only [N, NOf]; omega) (Nat.le_of_lt k.isLt) x vals w]
          cases w <;> rfl
        have hwireEq : ∀ (m : Nat) (hm : m ≤ k.val) (hmC : m ≤ (C n).gates.length)
            (w : WireRef (f.inLen n)),
            (∀ idx < m, vals.getD idx false =
              ((evalGates x [] (C n).gates).getD idx (fun _ => false)) 0) →
            (match w with
             | .inp i => x i
             | .gate idx _ => if idx < m then vals.getD idx false else false) =
            evalWire x (evalGates x [] ((C n).gates.take m)) w := fun m hm hmC w hv => by
          cases w with
          | inp i => rfl
          | gate idx bit =>
              dsimp only [evalWire]
              by_cases hlt : idx < m
              · simp only [hlt, ↓reduceIte]
                rw [hv idx hlt]
                have hsplit : (C n).gates = (C n).gates.take m ++ (C n).gates.drop m :=
                  (List.take_append_drop m (C n).gates).symm
                have hlenM : (evalGates x [] ((C n).gates.take m)).length = m := by
                  rw [evalGates_length]; simp; omega
                have hpref := evalGates_prefix_getD x (evalGates x [] ((C n).gates.take m))
                  ((C n).gates.drop m) idx (by omega)
                rw [← evalGates_append, ← hsplit] at hpref
                rw [hpref]
                have hgtFree : ∀ (gs : List (NCOracleGate emptyOracle (f.inLen n))),
                    (∀ g ∈ gs, g.isOracle = false) → ∀ (i : Nat), i < gs.length →
                      ((evalGates x [] gs).getD i (fun _ => false)) bit =
                      ((evalGates x [] gs).getD i (fun _ => false)) 0 := fun gs hfr i hi => by
                  have hsp : gs = gs.take i ++ [gs[i]] ++ gs.drop (i + 1) := by
                    rw [← List.take_succ_eq_append_getElem hi, List.take_append_drop]
                  rw [hsp, evalGates_append, evalGates_append]
                  have hlenI : (evalGates x [] (gs.take i)).length = i := by
                    rw [evalGates_length]; simp; omega
                  have hltI : i < (evalGates x (evalGates x [] (gs.take i)) [gs[i]]).length := by
                    rw [evalGates_length, hlenI]; simp
                  rw [evalGates_prefix_getD x _ _ i hltI]; dsimp only [evalGates]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenI,
                    Nat.sub_self]; dsimp only [List.getElem?_cons_zero, Option.getD_some]
                  have hfI := hfr gs[i] (List.getElem_mem hi)
                  cases hgi : gs[i] with
                  | const _ | not _ | and _ _ | or _ _ => rfl
                  | oracle _ _ => rw [hgi] at hfI; simp [NCOracleGate.isOracle] at hfI
                have hidxC : idx < (C n).gates.length := by omega
                have hEqBit := hgtFree (C n).gates (hfree n) idx hidxC
                rw [hpref] at hEqBit; exact hEqBit.symm
              · simp only [hlt, ↓reduceIte]
                have hge : (evalGates x [] ((C n).gates.take m)).length ≤ idx := by
                  rw [evalGates_length]; simp; omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
        dsimp only [cvpGateVal]
        rw [hinpGate k 0 (by omega), hinpGate k 1 (by omega), hinpGate k 2 (by omega)]
        have hSel : ∀ (base : Nat) (hb : base + 2 * N ≤ 3 + 4 * N) (fS : Nat → Bool),
            (∀ j : Fin (2 * N),
              inp ⟨cvpGateOff N k.val + (base + j.val), cvp_idx_lt k (by have := j.isLt; omega)⟩ =
                fS j.val) →
            (List.finRange (2 * N)).any (fun j =>
              inp ⟨cvpGateOff N k.val + (base + j.val), cvp_idx_lt k (by have := j.isLt; omega)⟩ &&
                (if hj : j.val < N then inp ⟨j.val, by dsimp only [cvpInLen]; omega⟩
                 else vals.getD (j.val - N) false)) =
            (List.finRange (2 * N)).any (fun j => fS j.val &&
              (if hj : j.val < N then inp ⟨j.val, by dsimp only [cvpInLen]; omega⟩
               else vals.getD (j.val - N) false)) := fun _ _ _ hfS => by
          congr 1; funext j; rw [hfS j]
        by_cases hkC : k.val < (C n).gates.length
        · simp only [hkC, ↓reduceIte]
          have hgetK : (C n).gates.getD k.val (.const false) = (C n).gates[k.val] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkC]; rfl
          rw [hgetK]
          have hgtK : ((evalGates x [] (C n).gates).getD k.val (fun _ => false)) 0 =
              evalGate x (evalGates x [] ((C n).gates.take k.val)) (C n).gates[k.val] 0 := by
            have hsp : (C n).gates = (C n).gates.take k.val ++ [(C n).gates[k.val]] ++
                (C n).gates.drop (k.val + 1) := by
              rw [← List.take_succ_eq_append_getElem hkC, List.take_append_drop]
            conv_lhs => rw [hsp, evalGates_append, evalGates_append]
            have hlenK : (evalGates x [] ((C n).gates.take k.val)).length = k.val := by
              rw [evalGates_length]; simp; omega
            have hltK : k.val < (evalGates x (evalGates x [] ((C n).gates.take k.val))
                [(C n).gates[k.val]]).length := by
              rw [evalGates_length, hlenK]; simp
            rw [evalGates_prefix_getD x _ _ k.val hltK]
            dsimp only [evalGates]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenK,
              Nat.sub_self]; rfl
          rw [hgtK]
          have hfrK := hfree n (C n).gates[k.val] (List.getElem_mem hkC)
          have hvK : ∀ idx < k.val, vals.getD idx false =
              ((evalGates x [] (C n).gates).getD idx (fun _ => false)) 0 := fun idx hi => by
            have h' := hvals idx hi
            simp only [show idx < (C n).gates.length by omega, ↓reduceIte] at h'; exact h'
          cases hgk : (C n).gates[k.val] with
          | const b => cases b <;> simp [evalGate]
          | not a =>
              have hA := hSel 3 (by omega) (cvpWireSelBit N k.val a) (fun j => by
                have := hinpGate k (3 + j.val) (by have := j.isLt; omega)
                simp only [hkC, ↓reduceIte, hgetK, hgk] at this
                simpa [show ¬ (3 + j.val = 1) by omega,
                  show 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + 2 * N by have := j.isLt; omega] using this)
              simp only [show (0 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 1 by decide,
                show ¬ (3 ≤ (0 : Nat) ∧ 0 < 3 + 2 * N) by omega,
                show ¬ (3 ≤ (2 : Nat) ∧ 2 < 3 + 2 * N) by omega, ↓reduceIte, Bool.false_eq_true]
              rw [hA, hwireVal a, hwireEq k.val (le_refl _) (Nat.le_of_lt hkC) a hvK]; rfl
          | and a b =>
              have hA := hSel 3 (by omega) (cvpWireSelBit N k.val a) (fun j => by
                have := hinpGate k (3 + j.val) (by have := j.isLt; omega)
                simp only [hkC, ↓reduceIte, hgetK, hgk] at this
                simpa [show ¬ (3 + j.val = 1 ∨ 3 + j.val = 2) by omega,
                  show 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + 2 * N by have := j.isLt; omega] using this)
              have hB := hSel (3 + 2 * N) (by omega) (cvpWireSelBit N k.val b) (fun j => by
                have := hinpGate k (3 + 2 * N + j.val) (by have := j.isLt; omega)
                simp only [hkC, ↓reduceIte, hgetK, hgk] at this
                simpa [show ¬ (3 + 2 * N + j.val = 1 ∨ 3 + 2 * N + j.val = 2) by omega,
                  show ¬ (3 ≤ 3 + 2 * N + j.val ∧ 3 + 2 * N + j.val < 3 + 2 * N) by omega,
                  show 3 + 2 * N ≤ 3 + 2 * N + j.val ∧ 3 + 2 * N + j.val < 3 + 4 * N by
                    have := j.isLt; omega] using this)
              rw [hA, hB, hwireVal a, hwireVal b,
                hwireEq k.val (le_refl _) (Nat.le_of_lt hkC) a hvK,
                hwireEq k.val (le_refl _) (Nat.le_of_lt hkC) b hvK]; rfl
          | or a b =>
              have hA := hSel 3 (by omega) (cvpWireSelBit N k.val a) (fun j => by
                have := hinpGate k (3 + j.val) (by have := j.isLt; omega)
                simp only [hkC, ↓reduceIte, hgetK, hgk] at this
                simpa [show 3 + j.val ≠ 0 by omega,
                  show 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + 2 * N by have := j.isLt; omega] using this)
              have hB := hSel (3 + 2 * N) (by omega) (cvpWireSelBit N k.val b) (fun j => by
                have := hinpGate k (3 + 2 * N + j.val) (by have := j.isLt; omega)
                simp only [hkC, ↓reduceIte, hgetK, hgk] at this
                simpa [show 3 + 2 * N + j.val ≠ 0 by omega,
                  show ¬ (3 ≤ 3 + 2 * N + j.val ∧ 3 + 2 * N + j.val < 3 + 2 * N) by omega,
                  show 3 + 2 * N ≤ 3 + 2 * N + j.val ∧ 3 + 2 * N + j.val < 3 + 4 * N by
                    have := j.isLt; omega] using this)
              simp only [↓reduceIte]
              rw [hA, hB, hwireVal a, hwireVal b,
                hwireEq k.val (le_refl _) (Nat.le_of_lt hkC) a hvK,
                hwireEq k.val (le_refl _) (Nat.le_of_lt hkC) b hvK]; rfl
          | oracle _ _ => rw [hgk] at hfrK; simp [NCOracleGate.isOracle] at hfrK
        · simp only [hkC, ↓reduceIte]
          by_cases hkLast : k.val = N - 1
          · set outW := (C n).outputs ⟨0, by rw [hout n]; decide⟩
            have hgtL : (if k.val = N - 1 then (NCOracleGate.or outW outW : NCOracleGate emptyOracle _)
                else .const false) = .or outW outW := by simp [hkLast]
            have hA := hSel 3 (by omega) (cvpWireSelBit N k.val outW) (fun j => by
              have h1 := hinpGate k (3 + j.val) (by have := j.isLt; omega)
              simp only [hkC, ↓reduceIte] at h1; rw [hgtL] at h1
              simpa [show 3 + j.val ≠ 0 by omega,
                show 3 ≤ 3 + j.val ∧ 3 + j.val < 3 + 2 * N by have := j.isLt; omega, outW] using h1)
            have hB := hSel (3 + 2 * N) (by omega) (cvpWireSelBit N k.val outW) (fun j => by
              have h1 := hinpGate k (3 + 2 * N + j.val) (by have := j.isLt; omega)
              simp only [hkC, ↓reduceIte] at h1; rw [hgtL] at h1
              simpa [show 3 + 2 * N + j.val ≠ 0 by omega,
                show ¬ (3 ≤ 3 + 2 * N + j.val ∧ 3 + 2 * N + j.val < 3 + 2 * N) by omega,
                show 3 + 2 * N ≤ 3 + 2 * N + j.val ∧ 3 + 2 * N + j.val < 3 + 4 * N by
                  have := j.isLt; omega, outW] using h1)
            have hrhs : (if k.val = N - 1 then (C n).eval x ⟨0, by rw [hout n]; decide⟩ else false) =
                (C n).eval x ⟨0, by rw [hout n]; decide⟩ := by simp [hkLast]
            rw [hA, hB, hwireVal outW, hgtL, hrhs]; simp only [↓reduceIte, Bool.or_self]
            have hMatch : (match outW with
                | .inp i => x i | .gate idx _ => if idx < k.val then vals.getD idx false else false) =
                (match outW with
                | .inp i => x i
                | .gate idx _ => if idx < (C n).gates.length then vals.getD idx false else false) := by
              cases outW with
              | inp _ => rfl
              | gate idx _ =>
                  by_cases h1' : idx < (C n).gates.length
                  · have h2' : idx < k.val := by dsimp only [N, NOf] at hkLast; omega
                    simp only [h1', h2', ↓reduceIte]
                  · by_cases h2' : idx < k.val
                    · simp only [h1', h2', ↓reduceIte]; rw [hvals idx h2']; simp only [h1', ↓reduceIte]
                    · simp only [h1', h2', ↓reduceIte]
            rw [hMatch, hwireEq (C n).gates.length (by dsimp only [N, NOf] at hkLast; omega)
              (le_refl _) outW (fun idx hi => by
                have h' := hvals idx (by dsimp only [N, NOf] at hkLast; omega)
                simp only [hi, ↓reduceIte] at h'; exact h'), List.take_length]; rfl
          · simp only [hkLast, ↓reduceIte, Bool.false_eq_true]
      have hPref : ∀ (m : Nat) (hm : m ≤ N) (idx : Nat), idx < m →
          (cvpEvalPrefix N inp m hm).getD idx false =
            if idx < (C n).gates.length then
              ((evalGates x [] (C n).gates).getD idx (fun _ => false)) 0
            else if idx = N - 1 then (C n).eval x ⟨0, by rw [hout n]; decide⟩ else false := by
        intro m; induction m with
        | zero => intro _ _ hi; omega
        | succ m' ih =>
            intro hm idx hi; dsimp only [cvpEvalPrefix]
            have hlen := cvpEvalPrefix_length N inp m' (Nat.le_of_succ_le hm)
            by_cases him : idx < m'
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD]; exact ih (Nat.le_of_succ_le hm) idx him
            · have hieq : idx = m' := by omega
              subst hieq
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
                Nat.sub_self]; dsimp only [List.getElem?_cons_zero, Option.getD_some]
              exact hcvpStep ⟨idx, hm⟩ _ (fun q hq => by
                have hq' := ih (Nat.le_of_succ_le hm) q hq
                have hne : q ≠ N - 1 := by omega
                simp only [hne, ↓reduceIte] at hq'; exact hq')
      have hNne : N ≠ 0 := by dsimp only [N, NOf]; omega
      have hcvpEv : cvpProblem.eval N inp ⟨0, Nat.zero_lt_one⟩ =
          (cvpEvalPrefix N inp N (le_refl N)).getD (N - 1) false := by
        dsimp only [cvpProblem]; simp only [hNne, ↓reduceIte]
      change cvpProblem.eval N inp ⟨0, Nat.zero_lt_one⟩ = _
      rw [hcvpEv, hPref N (le_refl N) (N - 1) (by omega)]
      have hgeC : ¬ (N - 1 < (C n).gates.length) := by dsimp only [N, NOf]; omega
      simp only [hgeC, ↓reduceIte]; rfl
  exact ⟨mkCirc, 8 * K * K + 4, 2 * deg, B + 2, fun n => (hspec n).1, fun n => (hspec n).2.1,
    fun n x => (hspec n).2.2 x⟩

/-- **Cook's Parallel Boundary Equivalence (`cvp_in_nc_iff_ppoly_eq_nc`):**
The Circuit Value Problem belongs to `NC` if and only if every single-output `P/poly` decision
problem belongs to `NC`. -/
theorem cvp_in_nc_iff_ppoly_eq_nc :
    InNC cvpProblem ↔ ∀ f, (∀ n, f.outLen n = 1) → InPPoly f → InNC f :=
  ⟨fun hcvp _ hout hf => nc1Reduces_preserves_NC (inPPoly_nc1Reduces_cvp hout hf) hcvp,
   fun hall => hall cvpProblem (fun _ => rfl) cvpProblem_inPPoly⟩

end PNP.Cook85DETInNC2AndTaxonomy

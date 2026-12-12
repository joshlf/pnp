/-
Copyright (c) 2026 Josh Liebow-Feeser.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PNP.BF13CancellationFreeXORCore
import PNP.GKW21LinearCircuitRigidityCore

/-!
# BF13 Sierpinski Exact Lower Bound & Complementation Gap (`Prop 3–4`, `Thm 10–11`, `Cor 3`)

This module mechanizes the exact `n/2 · log₂ n` lower and upper bounds for the Sierpinski
(Pascal modulo 2) matrix family `S_n` (`n = 2 ^ t`) and the `Θ(log n)` `OR`-circuit
complementation gap from Joan Boyar and Magnus Gausdal Find, *"Cancellation-Free Circuits in
Unbounded and Bounded Depth"*, *Theoretical Computer Science* `572`:1–15 (`2015`,
`https://doi.org/10.1016/j.tcs.2014.10.014`; *FCT* `2013`,
`https://doi.org/10.1007/978-3-642-40164-0_17`; `arXiv:1305.3041`):

1. **Section 1 — Sierpinski `S_n` and Set-Intersection `K_n` Definitions & Identities:**
   - Defines `sierpinskiBool t`, `sierpinskiMat R t`, `sierpinskiZ2 t`, `setInterBool t`,
     `setInterZ2 t`, and `sierpinskiComplementBool t`.
   - Proves exact recursive block decompositions (`S_{2n} = [[S_n, 0], [S_n, S_n]]`),
     lower triangularity (`j ≤ i`), and the exact row-reversal complement identity
     `sierpinskiComplementBool t i j = setInterBool t (Fin.rev i) j`.
2. **Section 2 — Full Rank Over Every Commutative Ring & Field (`Prop 3`):**
   - Proves `(sierpinskiMat R t).det = 1` over any commutative ring `R`, hence full rank
     `(sierpinskiMat F t).rank = 2 ^ t` over any field `F` (including `ZMod 2` and `ℝ`).
3. **Section 3 — Matching Cancellation-Free Upper Bound (`Prop 4`):**
   - Constructs `sierpinskiCFCircuit t` explicitly and proves it is well-formed,
     cancellation-free, computes `sierpinskiZ2 t`, and satisfies `2 * C.size = t * 2 ^ t`.
4. **Section 4 — Exact `OR` & Cancellation-Free Lower Bounds (`Thm 11`, `Thm 10`, & §6 Cut):**
   - Proves `t * 2 ^ t ≤ 2 * C.size` for every well-formed `BF13ORCircuit` computing
     `sierpinskiBool t` (`bf13_thm11_sierpinski_or_lb`) via the `C₁ / C₂ / C₃` gate partition
     and pointwise max-support injectivity, immediately implying `bf13_thm10_sierpinski_cf_lb`
     and exact complexity `bf13_sierpinski_exact_complexity`.
   - Also proves the `𝔽₂`-rank cut bound `bf13_sierpinski_xor_no_cross_cut_lb` for general
     `XOR` circuits with cancellation having no paths from right inputs to top outputs (BF13 §6).
5. **Section 5 — Exact `Θ(log n)` `OR`-Circuit Complementation Gap (`Cor 3`):**
   - Factors `K_n = B ∨ Bᵀ` (Boolean matrix product), derives `C_∨(S̄_n) = C_∨(K_n) ≤ 12 * n`
     for all `t ≥ 1` via constructive Lupanov (`bf13_lupanov_col_cf`, `bf13_lupanov_row_cf`)
     and sequential `OR` composition, proves the matching lower bound `n - 1 ≤ C_∨(S̄_n)` for all
     `t ≥ 2`, and packages the two-sided `Θ(log n)` complementation separation.
-/

namespace PNP.BF13SierpinskiExactLowerBoundTheorem

open PNP.GKW21LinearCircuitRigidityCore
open PNP.BF13CancellationFreeXORCore

/-! ## Section 1: Sierpinski `S_n` and Set-Intersection `K_n` -/

/-- The `2^t × 2^t` Boolean Sierpinski (bitwise-subset) matrix `S_{2^t}`: entry `(i, j)` is `true`
iff every `1`-bit of `j` is also a `1`-bit of `i`. -/
def sierpinskiBool (t : Nat) : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) Bool :=
  Matrix.of fun i j => decide (∀ b < t, j.val.testBit b = true → i.val.testBit b = true)

/-- The `2^t × 2^t` Sierpinski matrix over an arbitrary ring/semiring `R` with `0` and `1`. -/
def sierpinskiMat (R : Type*) [Zero R] [One R] (t : Nat) : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) R :=
  Matrix.of fun i j => if sierpinskiBool t i j = true then 1 else 0

/-- The `2^t × 2^t` Sierpinski matrix over `ZMod 2`. -/
abbrev sierpinskiZ2 (t : Nat) : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2) :=
  sierpinskiMat (ZMod 2) t

/-- Entrywise Boolean complement `S̄_{2^t}` of `sierpinskiBool t`. -/
def sierpinskiComplementBool (t : Nat) : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) Bool :=
  Matrix.of fun i j => !(sierpinskiBool t i j)

/-- The `2^t × 2^t` Boolean set-intersection (disjointness complement) matrix `K_{2^t}`:
entry `(i, j)` is `true` iff `i` and `j` share at least one `1`-bit below `t`. -/
def setInterBool (t : Nat) : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) Bool :=
  Matrix.of fun i j => decide (∃ b < t, i.val.testBit b = true ∧ j.val.testBit b = true)

/-- The `2^t × 2^t` set-intersection matrix `K_{2^t}` over `ZMod 2`. -/
def setInterZ2 (t : Nat) : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) (ZMod 2) :=
  Matrix.of fun i j => if setInterBool t i j = true then 1 else 0

/-- `z2MatToBool (sierpinskiZ2 t)` coincides with `sierpinskiBool t`. -/
theorem z2MatToBool_sierpinskiZ2 (t : Nat) :
    z2MatToBool (sierpinskiZ2 t) = sierpinskiBool t := by
  ext i j
  simp only [z2MatToBool, sierpinskiZ2, sierpinskiMat, Matrix.of_apply]
  cases sierpinskiBool t i j <;> decide

private theorem testBit_top_of_ge {t x : Nat} (hge : 2 ^ t ≤ x) (hlt : x < 2 ^ (t + 1)) :
    x.testBit t = true := by
  have hy : x - 2 ^ t < 2 ^ t := by rw [Nat.pow_succ, Nat.mul_two] at hlt; omega
  rw [show x = 2 ^ t + (x - 2 ^ t) by omega, Nat.testBit_two_pow_add_eq,
    Nat.testBit_lt_two_pow hy]
  rfl

private theorem testBit_lt_of_ge {t x b : Nat} (hge : 2 ^ t ≤ x) (hb : b < t) :
    x.testBit b = (x - 2 ^ t).testBit b := by
  conv_lhs => rw [show x = 2 ^ t + (x - 2 ^ t) by omega]
  rw [Nat.testBit_two_pow_add_gt hb]

/-- Bitwise complement characterization of `2^t - 1 - x` on all bit positions `< t`. -/
theorem testBit_sub_one_sub {t x b : Nat} (hx : x < 2 ^ t) (hb : b < t) :
    (2 ^ t - 1 - x).testBit b = !(x.testBit b) := by
  induction t generalizing x b with
  | zero => omega
  | succ t ih =>
      have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ, Nat.mul_two]
      by_cases hlt : x < 2 ^ t
      · have hcomp_ge : 2 ^ t ≤ 2 ^ (t + 1) - 1 - x := by omega
        have hcomp_lt : 2 ^ (t + 1) - 1 - x < 2 ^ (t + 1) := by omega
        by_cases hbt : b = t
        · subst hbt
          rw [testBit_top_of_ge hcomp_ge hcomp_lt, Nat.testBit_lt_two_pow hlt]; rfl
        · have hb' : b < t := by omega
          rw [testBit_lt_of_ge hcomp_ge hb',
            show 2 ^ (t + 1) - 1 - x - 2 ^ t = 2 ^ t - 1 - x by omega, ih hlt hb']
      · have hge : 2 ^ t ≤ x := Nat.le_of_not_lt hlt
        have hy : x - 2 ^ t < 2 ^ t := by omega
        have hcomp_eq : 2 ^ (t + 1) - 1 - x = 2 ^ t - 1 - (x - 2 ^ t) := by omega
        have hcomp_lt : 2 ^ (t + 1) - 1 - x < 2 ^ t := by omega
        by_cases hbt : b = t
        · subst hbt
          rw [Nat.testBit_lt_two_pow hcomp_lt, testBit_top_of_ge hge hx]; rfl
        · have hb' : b < t := by omega
          rw [hcomp_eq, ih hy hb', testBit_lt_of_ge hge hb']

/-- Diagonal entries of `sierpinskiBool t` are `true`. -/
theorem sierpinskiBool_self (t : Nat) (i : Fin (2 ^ t)) :
    sierpinskiBool t i i = true := by
  simp [sierpinskiBool]

/-- Bitwise inclusion implies numerical inequality (`S_{2^t}` is lower triangular). -/
theorem sierpinskiBool_le (t : Nat) {i j : Fin (2 ^ t)} (h : sierpinskiBool t i j = true) :
    j.val ≤ i.val := by
  simp only [sierpinskiBool, Matrix.of_apply, decide_eq_true_eq] at h
  suffices aux : ∀ (k a c : Nat), a < 2 ^ k → c < 2 ^ k →
      (∀ b < k, c.testBit b = true → a.testBit b = true) → c ≤ a from
    aux t i.val j.val i.isLt j.isLt h
  intro k
  induction k with
  | zero => intro a c ha hc _; omega
  | succ k ih =>
      intro a c ha hc hsub
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
      by_cases hclt : c < 2 ^ k
      · by_cases halt : a < 2 ^ k
        · exact ih a c halt hclt fun b hb => hsub b (by omega)
        · omega
      · have hcge : 2 ^ k ≤ c := Nat.le_of_not_lt hclt
        by_cases halt : a < 2 ^ k
        · have h1 := hsub k (by omega) (testBit_top_of_ge hcge hc)
          rw [Nat.testBit_lt_two_pow halt] at h1
          exact absurd h1 (by decide)
        · have hage : 2 ^ k ≤ a := Nat.le_of_not_lt halt
          have hih := ih (a - 2 ^ k) (c - 2 ^ k) (by omega) (by omega) fun b hb hcb => by
            have := hsub b (by omega) (by rwa [testBit_lt_of_ge hcge hb])
            rwa [testBit_lt_of_ge hage hb] at this
          omega

/-- Antisymmetry of `sierpinskiBool t`: if `S i j` and `S j i`, then `i = j`. -/
theorem sierpinskiBool_antisymm (t : Nat) {i j : Fin (2 ^ t)}
    (hij : sierpinskiBool t i j = true) (hji : sierpinskiBool t j i = true) : i = j :=
  Fin.ext (Nat.le_antisymm (sierpinskiBool_le t hji) (sierpinskiBool_le t hij))

/-- Top-left block of `S_{2^(t+1)}` equals `S_{2^t}`. -/
theorem sierpinskiBool_succ_tl (t : Nat) (i j : Fin (2 ^ t))
    (hi : i.val < 2 ^ (t + 1)) (hj : j.val < 2 ^ (t + 1)) :
    sierpinskiBool (t + 1) ⟨i.val, hi⟩ ⟨j.val, hj⟩ = sierpinskiBool t i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [sierpinskiBool, Matrix.of_apply, decide_eq_true_eq]
  constructor
  · intro h b hb; exact h b (by omega)
  · intro h b hb hjb
    by_cases hbt : b = t
    · subst hbt; rw [Nat.testBit_lt_two_pow j.isLt] at hjb; exact absurd hjb (by decide)
    · exact h b (by omega) hjb

/-- Top-right block of `S_{2^(t+1)}` is identically `false`. -/
theorem sierpinskiBool_succ_tr (t : Nat) (i j : Fin (2 ^ t))
    (hi : i.val < 2 ^ (t + 1)) (hj : 2 ^ t + j.val < 2 ^ (t + 1)) :
    sierpinskiBool (t + 1) ⟨i.val, hi⟩ ⟨2 ^ t + j.val, hj⟩ = false := by
  by_contra h
  have ht : sierpinskiBool (t + 1) ⟨i.val, hi⟩ ⟨2 ^ t + j.val, hj⟩ = true := by
    cases hval : sierpinskiBool (t + 1) ⟨i.val, hi⟩ ⟨2 ^ t + j.val, hj⟩ <;> simp_all
  have hle := sierpinskiBool_le (t + 1) ht
  dsimp only at hle
  omega

/-- Bottom-left block of `S_{2^(t+1)}` equals `S_{2^t}`. -/
theorem sierpinskiBool_succ_bl (t : Nat) (i j : Fin (2 ^ t))
    (hi : 2 ^ t + i.val < 2 ^ (t + 1)) (hj : j.val < 2 ^ (t + 1)) :
    sierpinskiBool (t + 1) ⟨2 ^ t + i.val, hi⟩ ⟨j.val, hj⟩ = sierpinskiBool t i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [sierpinskiBool, Matrix.of_apply, decide_eq_true_eq]
  constructor
  · intro h b hb hjb
    have := h b (by omega) hjb
    rwa [Nat.testBit_two_pow_add_gt hb] at this
  · intro h b hb hjb
    by_cases hbt : b = t
    · subst hbt; rw [Nat.testBit_lt_two_pow j.isLt] at hjb; exact absurd hjb (by decide)
    · rw [Nat.testBit_two_pow_add_gt (by omega : b < t)]; exact h b (by omega) hjb

/-- Bottom-right block of `S_{2^(t+1)}` equals `S_{2^t}`. -/
theorem sierpinskiBool_succ_br (t : Nat) (i j : Fin (2 ^ t))
    (hi : 2 ^ t + i.val < 2 ^ (t + 1)) (hj : 2 ^ t + j.val < 2 ^ (t + 1)) :
    sierpinskiBool (t + 1) ⟨2 ^ t + i.val, hi⟩ ⟨2 ^ t + j.val, hj⟩ = sierpinskiBool t i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [sierpinskiBool, Matrix.of_apply, decide_eq_true_eq]
  constructor
  · intro h b hb hjb
    have := h b (by omega) (by rw [Nat.testBit_two_pow_add_gt hb]; exact hjb)
    rwa [Nat.testBit_two_pow_add_gt hb] at this
  · intro h b hb hjb
    by_cases hbt : b = t
    · subst hbt; exact testBit_top_of_ge (by omega) hi
    · have hb' : b < t := by omega
      rw [Nat.testBit_two_pow_add_gt hb'] at hjb ⊢
      exact h b hb' hjb

/-- Exact row-reversal complement identity: `S̄_{2^t}(i, j) = K_{2^t}(Fin.rev i, j)`. -/
theorem sierpinskiComplementBool_eq_setInter_rev (t : Nat) (i j : Fin (2 ^ t)) :
    sierpinskiComplementBool t i j = setInterBool t (Fin.rev i) j := by
  apply Bool.eq_iff_iff.mpr
  simp only [sierpinskiComplementBool, sierpinskiBool, setInterBool, Matrix.of_apply,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  push Not
  constructor
  · rintro ⟨b, hb, hjb, hib⟩
    refine ⟨b, hb, ?_, hjb⟩
    rw [Fin.val_rev, show 2 ^ t - (i.val + 1) = 2 ^ t - 1 - i.val by omega,
      testBit_sub_one_sub i.isLt hb]
    cases hi : i.val.testBit b <;> simp_all
  · rintro ⟨b, hb, hrev, hjb⟩
    refine ⟨b, hb, hjb, ?_⟩
    rw [Fin.val_rev, show 2 ^ t - (i.val + 1) = 2 ^ t - 1 - i.val by omega,
      testBit_sub_one_sub i.isLt hb] at hrev
    cases hi : i.val.testBit b <;> simp_all

/-! ## Section 2: Full Rank Over Any Ring / Field (`Prop 3`) -/

/-- The Sierpinski matrix `S_{2^t}` has determinant `1` over any commutative ring `R`. -/
theorem sierpinskiMat_det_eq_one (R : Type*) [CommRing R] (t : Nat) :
    (sierpinskiMat R t).det = 1 := by
  rw [← Matrix.det_transpose]
  have hut : Matrix.BlockTriangular (sierpinskiMat R t).transpose id := by
    intro i j hji
    simp only [Matrix.transpose_apply, sierpinskiMat, Matrix.of_apply, ite_eq_right_iff]
    intro htrue
    have hle := sierpinskiBool_le t htrue
    have hlt : j.val < i.val := hji
    omega
  rw [Matrix.det_of_isUpperTriangular hut]
  exact Finset.prod_eq_one fun i _ => by
    simp [sierpinskiMat, sierpinskiBool_self]

/-- **BF13 Proposition 3 (Full Rank of `S_{2^t}`):**
Over any field `F` (including `ZMod 2` and `ℝ`), `sierpinskiMat F t` has determinant `1` and full
rank `2 ^ t`. -/
theorem bf13_prop3_sierpinski_full_rank (F : Type*) [Field F] (t : Nat) :
    (sierpinskiMat F t).det = 1 ∧ (sierpinskiMat F t).rank = 2 ^ t := by
  have hdet : (sierpinskiMat F t).det = 1 := sierpinskiMat_det_eq_one F t
  refine ⟨hdet, ?_⟩
  have hunit : IsUnit (sierpinskiMat F t).det := hdet ▸ isUnit_one
  have hinj : Function.Injective (sierpinskiMat F t).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hinv := (Matrix.isUnit_iff_isUnit_det (sierpinskiMat F t)).mpr hunit
    rcases hinv with ⟨u, hu⟩
    have hmul : (↑u⁻¹ : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) F) * sierpinskiMat F t = 1 := by
      rw [← hu]; exact u.inv_mul
    have hv0 : (sierpinskiMat F t).mulVec v = 0 := hv
    calc v = (1 : Matrix _ _ F).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((↑u⁻¹ : Matrix _ _ F) * sierpinskiMat F t).mulVec v := by rw [hmul]
      _ = (↑u⁻¹ : Matrix _ _ F).mulVec ((sierpinskiMat F t).mulVec v) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv0, Matrix.mulVec_zero]
  have hrg := LinearMap.finrank_range_of_inj hinj
  dsimp only [Matrix.rank]
  rw [hrg, Module.finrank_pi_fintype]
  simp [Module.finrank_self]

/-! ## Section 3: Matching Cancellation-Free Upper Bound (`Prop 4`) -/

private def sierpinskiLeftWire (n w : Nat) : Nat :=
  if w < 1 + n then w else w + n

private def sierpinskiRightWire (n s w : Nat) : Nat :=
  if w = 0 then 0
  else if w < 1 + n then w + n
  else w + n + s

private def sierpinskiCFData : (t : Nat) → List F2LinGate × (Fin (2 ^ t) → Nat)
  | 0 => ([], fun _ => 1)
  | t + 1 =>
      let prev := sierpinskiCFData t
      let n := 2 ^ t
      let s := prev.1.length
      let gL := prev.1.map fun g =>
        ({ lhs := sierpinskiLeftWire n g.lhs, rhs := sierpinskiLeftWire n g.rhs } : F2LinGate)
      let gR := prev.1.map fun g =>
        ({ lhs := sierpinskiRightWire n s g.lhs, rhs := sierpinskiRightWire n s g.rhs } : F2LinGate)
      let gSum := (List.finRange n).map fun i =>
        let oL := prev.2 i
        ({ lhs := sierpinskiLeftWire n oL, rhs := sierpinskiRightWire n s oL } : F2LinGate)
      (gL ++ gR ++ gSum, fun o =>
        if h : o.val < n then sierpinskiLeftWire n (prev.2 ⟨o.val, h⟩)
        else 1 + 2 ^ (t + 1) + 2 * s + (o.val - n))

/-- Recursive cancellation-free `F2LinearCircuit` for `S_{2^t}` of exact size `t * 2^(t - 1)`. -/
def sierpinskiCFCircuit (t : Nat) : F2LinearCircuit :=
  { varCount := 2 ^ t
    outCount := 2 ^ t
    gates := (sierpinskiCFData t).1
    outputs := (sierpinskiCFData t).2 }

private theorem sierpinskiCFCircuit_varCount (t : Nat) :
    (sierpinskiCFCircuit t).varCount = 2 ^ t := rfl

private theorem sierpinskiCFCircuit_outCount (t : Nat) :
    (sierpinskiCFCircuit t).outCount = 2 ^ t := rfl

private theorem sierpinskiCFCircuit_size_eq (t : Nat) :
    2 * (sierpinskiCFCircuit t).size = t * 2 ^ t := by
  induction t with
  | zero => simp [sierpinskiCFCircuit, sierpinskiCFData, F2LinearCircuit.size]
  | succ t ih =>
      have hlen : (sierpinskiCFCircuit (t + 1)).size =
          2 * (sierpinskiCFCircuit t).size + 2 ^ t := by
        simp only [sierpinskiCFCircuit, sierpinskiCFData, F2LinearCircuit.size,
          List.length_append, List.length_map, List.length_finRange]
        omega
      rw [hlen, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 2, Nat.mul_assoc, ih]
      rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]; ring

private theorem z2_eq_of_wireSupp_iff {m n : Nat} {C : F2LinearCircuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hoc : C.outCount = m)
    {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : ∀ (o : Fin m) (i : Fin n),
      (⟨i.val, hvc.symm ▸ i.isLt⟩ : Fin C.varCount) ∈
        wireSupp C (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) ↔ M o i = 1) :
    C.ComputesMatrix M := by
  refine ⟨hvc, hoc, fun x o => ?_⟩
  have he := congrFun (C.eval_eq_toMatrix_mulVec hwf (fun i : Fin C.varCount =>
    x ⟨i.val, hvc ▸ i.isLt⟩)) ⟨o.val, hoc.symm ▸ o.isLt⟩
  rw [he]
  dsimp only [Matrix.mulVec, dotProduct, F2LinearCircuit.toMatrix, Matrix.of_apply]
  let e : Fin C.varCount ≃ Fin n := finCongr hvc
  rw [← Fintype.sum_equiv e.symm _ _ fun i => rfl]
  apply Finset.sum_congr rfl; intro i _
  congr 1
  have hi := h o i
  simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one
      (C.wireVec (C.outputs ⟨o.val, hoc.symm ▸ o.isLt⟩) (e.symm i)) with h0 | h1
  · have hne : M o i ≠ 1 := fun hm1 => by
      have := hi.mpr hm1; change C.wireVec _ (e.symm i) = 1 at this
      rw [h0] at this; exact absurd this (by decide)
    rw [h0, (GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one (M o i)).resolve_right hne]
  · rw [h1, hi.mp h1]

/-- **BF13 Proposition 4 (Constructive Cancellation-Free Upper Bound for `S_{2^t}`):**
`sierpinskiCFCircuit t` is well-formed, cancellation-free, computes `sierpinskiZ2 t`, and satisfies
`2 * C.size = t * 2 ^ t` (so `C.size = t * 2 ^ (t - 1)` for `t ≥ 1`). -/
theorem bf13_prop4_sierpinski_cf_ub (t : Nat) :
    (sierpinskiCFCircuit t).WellFormed ∧
    IsCancellationFree (sierpinskiCFCircuit t) ∧
    2 * (sierpinskiCFCircuit t).size = t * 2 ^ t ∧
    (sierpinskiCFCircuit t).ComputesMatrix (sierpinskiZ2 t) := by
  suffices hmain : (sierpinskiCFCircuit t).WellFormed ∧
      IsCancellationFree (sierpinskiCFCircuit t) ∧
      (sierpinskiCFCircuit t).ComputesMatrix (sierpinskiZ2 t) from
    ⟨hmain.1, hmain.2.1, sierpinskiCFCircuit_size_eq t, hmain.2.2⟩
  induction t with
  | zero =>
      have hwf : (sierpinskiCFCircuit 0).WellFormed :=
        ⟨fun o => by fin_cases o; decide,
         fun j hj => by simp [sierpinskiCFCircuit, sierpinskiCFData] at hj⟩
      have hcf : IsCancellationFree (sierpinskiCFCircuit 0) :=
        fun j hj => by simp [sierpinskiCFCircuit, sierpinskiCFData] at hj
      refine ⟨hwf, hcf, z2_eq_of_wireSupp_iff hwf rfl rfl fun o i => ?_⟩
      fin_cases o; fin_cases i
      have hi0 := wireSupp_input (sierpinskiCFCircuit 0) (⟨0, by decide⟩ : Fin (sierpinskiCFCircuit 0).varCount)
      change (⟨0, by decide⟩ : Fin (sierpinskiCFCircuit 0).varCount) ∈
        wireSupp (sierpinskiCFCircuit 0) (1 + (⟨0, by decide⟩ : Fin (sierpinskiCFCircuit 0).varCount).val) ↔ _
      rw [hi0]; decide
  | succ t ih =>
      rcases ih with ⟨hwfP, hcfP, hcompP⟩
      let prev := sierpinskiCFCircuit t
      let C := sierpinskiCFCircuit (t + 1)
      let n := 2 ^ t
      let s := prev.gates.length
      have hpow : 2 ^ (t + 1) = n + n := by dsimp only [n]; rw [Nat.pow_succ, Nat.mul_two]
      have hlenC : C.gates.length = s + s + n := by
        simp only [C, prev, s, n, sierpinskiCFCircuit, sierpinskiCFData, List.length_append,
          List.length_map, List.length_finRange]
      let gL := (sierpinskiCFData t).1.map fun g =>
        ({ lhs := sierpinskiLeftWire n g.lhs, rhs := sierpinskiLeftWire n g.rhs } : F2LinGate)
      let gR := (sierpinskiCFData t).1.map fun g =>
        ({ lhs := sierpinskiRightWire n s g.lhs, rhs := sierpinskiRightWire n s g.rhs } : F2LinGate)
      let gS := (List.finRange n).map fun i =>
        ({ lhs := sierpinskiLeftWire n ((sierpinskiCFData t).2 i),
           rhs := sierpinskiRightWire n s ((sierpinskiCFData t).2 i) } : F2LinGate)
      have hget_eq : ∀ {l₁ l₂ : List F2LinGate} (heq : l₁ = l₂) {k : Nat} (hk : k < l₁.length),
          l₁[k]'hk = l₂[k]'(heq ▸ hk) := by rintro l₁ l₂ rfl _ _; rfl
      have hgatesC : C.gates = (gL ++ gR) ++ gS := rfl
      have hlenL : gL.length = s := by simp [gL, s, prev, sierpinskiCFCircuit]
      have hlenR : gR.length = s := by simp [gR, s, prev, sierpinskiCFCircuit]
      have hlenLR : (gL ++ gR).length = s + s := by rw [List.length_append, hlenL, hlenR]
      have hgateL : ∀ j (hj : j < s),
          C.gates[j]'(by rw [hlenC]; linarith) =
            ⟨sierpinskiLeftWire n (prev.gates[j]'hj).lhs,
             sierpinskiLeftWire n (prev.gates[j]'hj).rhs⟩ := by
        intro j hj
        rw [hget_eq hgatesC, List.getElem_append_left (by rw [hlenLR]; omega),
          List.getElem_append_left (by rw [hlenL]; omega)]
        simp [gL, prev, sierpinskiCFCircuit]
      have hgateR : ∀ j (hj : j < s),
          C.gates[s + j]'(by rw [hlenC]; linarith) =
            ⟨sierpinskiRightWire n s (prev.gates[j]'hj).lhs,
             sierpinskiRightWire n s (prev.gates[j]'hj).rhs⟩ := by
        intro j hj
        rw [hget_eq hgatesC, List.getElem_append_left (by rw [hlenLR]; omega),
          List.getElem_append_right (by rw [hlenL]; omega)]
        simp [gR, hlenL, prev, sierpinskiCFCircuit]
      have hgateS : ∀ i : Fin n,
          C.gates[s + s + i.val]'(by rw [hlenC]; have := i.isLt; linarith) =
            ⟨sierpinskiLeftWire n (prev.outputs i),
             sierpinskiRightWire n s (prev.outputs i)⟩ := by
        intro i
        rw [hget_eq hgatesC, List.getElem_append_right (by rw [hlenLR]; omega)]
        simp only [gS, List.getElem_map, List.getElem_finRange, hlenLR, Nat.add_sub_cancel_left]
        rfl
      have hmapL_lt : ∀ {w k : Nat}, w < 1 + n + k → sierpinskiLeftWire n w < 1 + 2 ^ (t + 1) + k := by
        intro w k hw; dsimp only [sierpinskiLeftWire]; rw [hpow]; split_ifs <;> linarith
      have hmapR_lt : ∀ {w k : Nat}, w < 1 + n + k →
          sierpinskiRightWire n s w < 1 + 2 ^ (t + 1) + (s + k) := by
        intro w k hw; dsimp only [sierpinskiRightWire]; rw [hpow]; split_ifs <;> linarith
      have hwfC : C.WellFormed := by
        constructor
        · intro o
          rw [hlenC]
          change (if h : o.val < n then sierpinskiLeftWire n (prev.outputs ⟨o.val, h⟩)
            else 1 + 2 ^ (t + 1) + 2 * s + (o.val - n)) < 1 + 2 ^ (t + 1) + (s + s + n)
          split_ifs with ho
          · have hpo : prev.outputs ⟨o.val, ho⟩ < 1 + n + s := hwfP.1 ⟨o.val, ho⟩
            have := hmapL_lt hpo; omega
          · have ho_lt : o.val < 2 ^ (t + 1) := o.isLt
            omega
        · intro j hj
          have hj' : j < s + s + n := hlenC ▸ hj
          by_cases h1 : j < s
          · rw [hgateL j h1]
            have hp : (prev.gates[j]'h1).lhs < 1 + n + j ∧ (prev.gates[j]'h1).rhs < 1 + n + j := hwfP.2 j h1
            exact ⟨hmapL_lt hp.1, hmapL_lt hp.2⟩
          · by_cases h2 : j < s + s
            · have hj2 : j - s < s := by omega
              have hjeq : s + (j - s) = j := by omega
              have hg' : C.gates[j]'hj = C.gates[s + (j - s)]'(by rw [hlenC]; omega) := by
                congr 1; omega
              rw [hg', hgateR (j - s) hj2]
              have hp : (prev.gates[j - s]'hj2).lhs < 1 + n + (j - s) ∧
                  (prev.gates[j - s]'hj2).rhs < 1 + n + (j - s) := hwfP.2 (j - s) hj2
              have hl := hmapR_lt hp.1; have hr := hmapR_lt hp.2
              exact ⟨by change _ < 1 + 2 ^ (t + 1) + j; exact lt_of_lt_of_eq hl (by omega),
                by change _ < 1 + 2 ^ (t + 1) + j; exact lt_of_lt_of_eq hr (by omega)⟩
            · let i₀ : Fin n := ⟨j - (s + s), by omega⟩
              have hg' : C.gates[j]'hj = C.gates[s + s + i₀.val]'(by rw [hlenC]; have := i₀.isLt; omega) := by
                congr 1; dsimp only [i₀]; omega
              rw [hg', hgateS i₀]
              have hpo : prev.outputs i₀ < 1 + n + s := hwfP.1 i₀
              have hl := hmapL_lt hpo; have hr := hmapR_lt hpo
              have hle1 : s ≤ j := by omega
              have hle2 : s + s ≤ j := by omega
              exact ⟨by change _ < 1 + 2 ^ (t + 1) + j; exact lt_of_lt_of_le hl (by omega),
                by change _ < 1 + 2 ^ (t + 1) + j; exact lt_of_lt_of_le hr (by omega)⟩
      have hsuppL : ∀ w < 1 + n + s, ∀ i : Fin C.varCount,
          (i ∈ wireSupp C (sierpinskiLeftWire n w)) ↔
            (∃ hi : i.val < n, (⟨i.val, hi⟩ : Fin prev.varCount) ∈ wireSupp prev w) := by
        intro w hw
        induction w using Nat.strong_induction_on with
        | h w ihw =>
            intro i
            by_cases h0 : w = 0
            · subst h0
              have : sierpinskiLeftWire n 0 = 0 := by simp [sierpinskiLeftWire]
              rw [this, wireSupp_zero, wireSupp_zero]; simp
            · by_cases hin : w < 1 + n
              · have : sierpinskiLeftWire n w = w := by simp [sierpinskiLeftWire, hin]
                rw [this]
                let j₀ : Fin C.varCount := ⟨w - 1, by change w - 1 < 2 ^ (t + 1); omega⟩
                let jP : Fin prev.varCount := ⟨w - 1, by change w - 1 < n; omega⟩
                have hw1 : w = 1 + j₀.val := by dsimp only [j₀]; omega
                have hw2 : w = 1 + jP.val := by dsimp only [jP]; omega
                have hL1 : wireSupp C w = {j₀} := hw1.symm ▸ wireSupp_input C j₀
                have hL2 : wireSupp prev w = {jP} := hw2.symm ▸ wireSupp_input prev jP
                rw [hL1, hL2]
                simp only [Finset.mem_singleton, Fin.ext_iff]
                constructor
                · intro h; dsimp only [j₀] at h
                  exact ⟨by omega, by dsimp only [jP]; omega⟩
                · rintro ⟨_, h⟩; dsimp only [jP] at h; dsimp only [j₀]; omega
              · let g : Nat := w - (1 + n)
                have hg_lt : g < s := by omega
                have hw_eq : w = 1 + prev.varCount + g := by change w = 1 + n + g; omega
                have hLw : sierpinskiLeftWire n w = 1 + C.varCount + g := by
                  simp only [sierpinskiLeftWire, hin, ↓reduceIte]
                  change w + n = 1 + 2 ^ (t + 1) + g; omega
                have hCg := hgateL g hg_lt
                have hp : (prev.gates[g]'hg_lt).lhs < 1 + n + g ∧ (prev.gates[g]'hg_lt).rhs < 1 + n + g :=
                  hwfP.2 g hg_lt
                have hdisjP := hcfP g hg_lt
                have hdisjC : Disjoint (wireSupp C (C.gates[g]'(by rw [hlenC]; omega)).lhs)
                    (wireSupp C (C.gates[g]'(by rw [hlenC]; omega)).rhs) := by
                  rw [hCg, Finset.disjoint_left]; intro k hk1 hk2
                  rcases (ihw (prev.gates[g]'hg_lt).lhs (by omega) (by omega) k).mp hk1 with ⟨hklt, hkl⟩
                  rcases (ihw (prev.gates[g]'hg_lt).rhs (by omega) (by omega) k).mp hk2 with ⟨_, hkr⟩
                  exact Finset.disjoint_left.mp hdisjP hkl hkr
                rw [hLw, hw_eq]
                have hgateC : wireSupp C (1 + C.varCount + g) =
                    wireSupp C (C.gates[g]'(by rw [hlenC]; omega)).lhs ∪
                    wireSupp C (C.gates[g]'(by rw [hlenC]; omega)).rhs := by
                  ext k
                  simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_union]
                  rw [wireVec_gate hwfC (by rw [hlenC]; omega) k]
                  have hnb : ¬ (C.wireVec (C.gates[g]'(by rw [hlenC]; omega)).lhs k = 1 ∧
                      C.wireVec (C.gates[g]'(by rw [hlenC]; omega)).rhs k = 1) := by
                    rintro ⟨hl, hr⟩
                    exact Finset.disjoint_left.mp hdisjC
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
                  rcases GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one
                      (C.wireVec (C.gates[g]'(by rw [hlenC]; omega)).lhs k) with hl | hl <;>
                    rcases GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one
                      (C.wireVec (C.gates[g]'(by rw [hlenC]; omega)).rhs k) with hr | hr
                  · simp [hl, hr]
                  · simp [hl, hr]
                  · simp [hl, hr]
                  · exact absurd ⟨hl, hr⟩ hnb
                rw [hgateC, hCg]
                simp only [Finset.mem_union]
                rw [ihw (prev.gates[g]'hg_lt).lhs (by omega) (by omega) i,
                  ihw (prev.gates[g]'hg_lt).rhs (by omega) (by omega) i,
                  wireSupp_gate_of_cf hwfP hcfP hg_lt]
                simp only [Finset.mem_union]
                constructor
                · rintro (⟨hi, hl⟩ | ⟨hi, hr⟩)
                  · exact ⟨hi, Or.inl hl⟩
                  · exact ⟨hi, Or.inr hr⟩
                · rintro ⟨hi, hl | hr⟩
                  · exact Or.inl ⟨hi, hl⟩
                  · exact Or.inr ⟨hi, hr⟩
      have hsuppR : ∀ w < 1 + n + s, ∀ i : Fin C.varCount,
          (i ∈ wireSupp C (sierpinskiRightWire n s w)) ↔
            (∃ hi : n ≤ i.val,
              (⟨i.val - n, by
                have hlt : i.val < 2 ^ (t + 1) := i.isLt
                change i.val - n < n; omega⟩ : Fin prev.varCount) ∈
                wireSupp prev w) := by
        intro w hw
        induction w using Nat.strong_induction_on with
        | h w ihw =>
            intro i
            by_cases h0 : w = 0
            · subst h0
              have : sierpinskiRightWire n s 0 = 0 := by simp [sierpinskiRightWire]
              rw [this, wireSupp_zero, wireSupp_zero]; simp
            · by_cases hin : w < 1 + n
              · have : sierpinskiRightWire n s w = w + n := by
                  simp [sierpinskiRightWire, h0, hin]
                rw [this]
                let j₀ : Fin C.varCount := ⟨n + (w - 1), by change n + (w - 1) < 2 ^ (t + 1); omega⟩
                let jP : Fin prev.varCount := ⟨w - 1, by change w - 1 < n; omega⟩
                have hw1 : w + n = 1 + j₀.val := by dsimp only [j₀]; omega
                have hw2 : w = 1 + jP.val := by dsimp only [jP]; omega
                have hR1 : wireSupp C (w + n) = {j₀} := hw1.symm ▸ wireSupp_input C j₀
                have hR2 : wireSupp prev w = {jP} := hw2.symm ▸ wireSupp_input prev jP
                rw [hR1, hR2]
                simp only [Finset.mem_singleton, Fin.ext_iff]
                constructor
                · intro h; dsimp only [j₀] at h
                  exact ⟨by omega, by dsimp only [jP]; omega⟩
                · rintro ⟨_, h⟩; dsimp only [jP] at h; dsimp only [j₀]; omega
              · let g : Nat := w - (1 + n)
                have hg_lt : g < s := by omega
                have hw_eq : w = 1 + prev.varCount + g := by change w = 1 + n + g; omega
                have hRw : sierpinskiRightWire n s w = 1 + C.varCount + (s + g) := by
                  simp only [sierpinskiRightWire, h0, hin, ↓reduceIte]
                  change w + n + s = 1 + 2 ^ (t + 1) + (s + g); omega
                have hCg := hgateR g hg_lt
                have hp : (prev.gates[g]'hg_lt).lhs < 1 + n + g ∧ (prev.gates[g]'hg_lt).rhs < 1 + n + g :=
                  hwfP.2 g hg_lt
                have hdisjP := hcfP g hg_lt
                have hdisjC : Disjoint (wireSupp C (C.gates[s + g]'(by rw [hlenC]; omega)).lhs)
                    (wireSupp C (C.gates[s + g]'(by rw [hlenC]; omega)).rhs) := by
                  rw [hCg, Finset.disjoint_left]; intro k hk1 hk2
                  rcases (ihw (prev.gates[g]'hg_lt).lhs (by omega) (by omega) k).mp hk1 with ⟨hkge, hkl⟩
                  rcases (ihw (prev.gates[g]'hg_lt).rhs (by omega) (by omega) k).mp hk2 with ⟨_, hkr⟩
                  exact Finset.disjoint_left.mp hdisjP hkl hkr
                rw [hRw, hw_eq]
                have hgateC : wireSupp C (1 + C.varCount + (s + g)) =
                    wireSupp C (C.gates[s + g]'(by rw [hlenC]; omega)).lhs ∪
                    wireSupp C (C.gates[s + g]'(by rw [hlenC]; omega)).rhs := by
                  ext k
                  simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_union]
                  rw [wireVec_gate hwfC (by rw [hlenC]; omega) k]
                  have hnb : ¬ (C.wireVec (C.gates[s + g]'(by rw [hlenC]; omega)).lhs k = 1 ∧
                      C.wireVec (C.gates[s + g]'(by rw [hlenC]; omega)).rhs k = 1) := by
                    rintro ⟨hl, hr⟩
                    exact Finset.disjoint_left.mp hdisjC
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
                  rcases GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one
                      (C.wireVec (C.gates[s + g]'(by rw [hlenC]; omega)).lhs k) with hl | hl <;>
                    rcases GKW21LinearCircuitRigidityCore.zmod2_eq_zero_or_one
                      (C.wireVec (C.gates[s + g]'(by rw [hlenC]; omega)).rhs k) with hr | hr
                  · simp [hl, hr]
                  · simp [hl, hr]
                  · simp [hl, hr]
                  · exact absurd ⟨hl, hr⟩ hnb
                rw [hgateC, hCg]
                simp only [Finset.mem_union]
                rw [ihw (prev.gates[g]'hg_lt).lhs (by omega) (by omega) i,
                  ihw (prev.gates[g]'hg_lt).rhs (by omega) (by omega) i,
                  wireSupp_gate_of_cf hwfP hcfP hg_lt]
                simp only [Finset.mem_union]
                constructor
                · rintro (⟨hi, hl⟩ | ⟨hi, hr⟩)
                  · exact ⟨hi, Or.inl hl⟩
                  · exact ⟨hi, Or.inr hr⟩
                · rintro ⟨hi, hl | hr⟩
                  · exact Or.inl ⟨hi, hl⟩
                  · exact Or.inr ⟨hi, hr⟩
      have hcfC : IsCancellationFree C := by
        intro j hj
        have hj' : j < s + s + n := hlenC ▸ hj
        by_cases h1 : j < s
        · rw [hgateL j h1, Finset.disjoint_left]; intro k hk1 hk2
          have hp : (prev.gates[j]'h1).lhs < 1 + n + j ∧ (prev.gates[j]'h1).rhs < 1 + n + j := hwfP.2 j h1
          rcases (hsuppL (prev.gates[j]'h1).lhs (by omega) k).mp hk1 with ⟨_, hkl⟩
          rcases (hsuppL (prev.gates[j]'h1).rhs (by omega) k).mp hk2 with ⟨_, hkr⟩
          exact Finset.disjoint_left.mp (hcfP j h1) hkl hkr
        · by_cases h2 : j < s + s
          · have hj2 : j - s < s := by omega
            have hg : C.gates[j]'hj = C.gates[s + (j - s)]'(by rw [hlenC]; omega) := by
              congr 1; omega
            have hp : (prev.gates[j - s]'hj2).lhs < 1 + n + (j - s) ∧
                (prev.gates[j - s]'hj2).rhs < 1 + n + (j - s) := hwfP.2 (j - s) hj2
            rw [hg, hgateR (j - s) hj2, Finset.disjoint_left]; intro k hk1 hk2
            rcases (hsuppR (prev.gates[j - s]'hj2).lhs (by omega) k).mp hk1 with ⟨_, hkl⟩
            rcases (hsuppR (prev.gates[j - s]'hj2).rhs (by omega) k).mp hk2 with ⟨_, hkr⟩
            exact Finset.disjoint_left.mp (hcfP (j - s) hj2) hkl hkr
          · let i₀ : Fin n := ⟨j - (s + s), by omega⟩
            have hg : C.gates[j]'hj = C.gates[s + s + i₀.val]'(by rw [hlenC]; have := i₀.isLt; omega) := by
              congr 1; dsimp only [i₀]; omega
            have hpo : prev.outputs i₀ < 1 + n + s := hwfP.1 i₀
            rw [hg, hgateS i₀, Finset.disjoint_left]; intro k hk1 hk2
            rcases (hsuppL _ hpo k).mp hk1 with ⟨hlt, _⟩
            rcases (hsuppR _ hpo k).mp hk2 with ⟨hge, _⟩
            omega
      have hprev_supp : ∀ (o i : Fin prev.varCount),
          i ∈ wireSupp prev (prev.outputs o) ↔ sierpinskiBool t o i = true := by
        intro o i
        let o0 : Fin (2 ^ t) := ⟨o.val, o.isLt⟩
        let i0 : Fin (2 ^ t) := ⟨i.val, i.isLt⟩
        rcases hcompP with ⟨_, _, heval⟩
        have he := heval (fun k => if k = i0 then 1 else 0) o0
        have hdot : (sierpinskiZ2 t).mulVec (fun k => if k = i0 then 1 else 0) o0 =
            sierpinskiZ2 t o0 i0 := by simp [Matrix.mulVec, dotProduct]
        rw [hdot] at he
        have he' : prev.wireVec (prev.outputs o) i = sierpinskiZ2 t o0 i0 := he
        simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [he']
        change (if sierpinskiBool t o0 i0 = true then (1 : ZMod 2) else 0) = 1 ↔ _
        cases h : sierpinskiBool t o0 i0
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, false_iff, Bool.not_eq_true]
          exact h
        · simp only [↓reduceIte, true_iff]; exact h
      refine ⟨hwfC, hcfC, z2_eq_of_wireSupp_iff hwfC rfl rfl fun o i => ?_⟩
      let iC : Fin C.varCount := ⟨i.val, i.isLt⟩
      change iC ∈ wireSupp C (C.outputs o) ↔ sierpinskiZ2 (t + 1) o i = 1
      have hmat : sierpinskiZ2 (t + 1) o i = 1 ↔ sierpinskiBool (t + 1) o i = true := by
        change (if sierpinskiBool (t + 1) o i = true then (1 : ZMod 2) else 0) = 1 ↔ _
        cases sierpinskiBool (t + 1) o i <;> simp
      rw [hmat]
      have ho_lt : o.val < 2 ^ (t + 1) := o.isLt
      have hi_lt : i.val < 2 ^ (t + 1) := i.isLt
      by_cases ho : o.val < n
      · have hout : C.outputs o = sierpinskiLeftWire n (prev.outputs ⟨o.val, ho⟩) := by
          change (if h : o.val < n then sierpinskiLeftWire n (prev.outputs ⟨o.val, h⟩) else _) = _
          simp only [ho, ↓reduceDIte]
        have hpo : prev.outputs ⟨o.val, ho⟩ < 1 + n + s := hwfP.1 ⟨o.val, ho⟩
        rw [hout, hsuppL _ hpo iC]
        by_cases hi : i.val < n
        · have hiC : iC.val < n := hi
          simp only [hiC, exists_true_left]
          have htl := sierpinskiBool_succ_tl t ⟨o.val, ho⟩ ⟨i.val, hi⟩ ho_lt hi_lt
          exact (hprev_supp ⟨o.val, ho⟩ ⟨iC.val, hiC⟩).trans
            (iff_of_eq (congrArg (· = true) htl).symm)
        · have hiC : ¬ iC.val < n := hi
          simp only [hiC, IsEmpty.exists_iff, false_iff]
          let j' : Fin n := ⟨i.val - n, by omega⟩
          have hj'_lt : 2 ^ t + j'.val < 2 ^ (t + 1) := by dsimp only [j', n]; omega
          have htr := sierpinskiBool_succ_tr t ⟨o.val, ho⟩ j' ho_lt hj'_lt
          have hieq : (⟨2 ^ t + j'.val, hj'_lt⟩ : Fin (2 ^ (t + 1))) = i :=
            Fin.ext (by dsimp only [j', n]; omega)
          have hoeq : (⟨(⟨o.val, ho⟩ : Fin n).val, ho_lt⟩ : Fin (2 ^ (t + 1))) = o := rfl
          rw [hieq, hoeq] at htr; rw [htr]; decide
      · let o' : Fin n := ⟨o.val - n, by omega⟩
        have hg_lt : s + s + o'.val < C.gates.length := by rw [hlenC]; have := o'.isLt; linarith
        have hout : C.outputs o = 1 + C.varCount + (s + s + o'.val) := by
          change (if h : o.val < n then _ else 1 + 2 ^ (t + 1) + 2 * s + (o.val - n)) = _
          simp only [ho, ↓reduceDIte]; change _ = 1 + 2 ^ (t + 1) + (s + s + (o.val - n)); omega
        have hCg := hgateS o'
        have hpo : prev.outputs o' < 1 + n + s := hwfP.1 o'
        rw [hout, wireSupp_gate_of_cf hwfC hcfC hg_lt, hCg, Finset.mem_union,
          hsuppL _ hpo iC, hsuppR _ hpo iC]
        by_cases hi : i.val < n
        · have hiC : iC.val < n := hi
          have hnge : ¬ n ≤ iC.val := by dsimp only [iC]; omega
          simp only [hiC, exists_true_left, hnge, IsEmpty.exists_iff, or_false]
          have ho'_lt : 2 ^ t + o'.val < 2 ^ (t + 1) := by dsimp only [o', n]; omega
          have hbl := sierpinskiBool_succ_bl t o' ⟨i.val, hi⟩ ho'_lt hi_lt
          have hoeq : (⟨2 ^ t + o'.val, ho'_lt⟩ : Fin (2 ^ (t + 1))) = o :=
            Fin.ext (by dsimp only [o', n]; omega)
          rw [hoeq] at hbl
          exact (hprev_supp o' ⟨iC.val, hiC⟩).trans (iff_of_eq (congrArg (· = true) hbl).symm)
        · have hge : n ≤ iC.val := by dsimp only [iC]; omega
          have hiC : ¬ iC.val < n := hi
          let i' : Fin prev.varCount := ⟨i.val - n, by change i.val - n < n; omega⟩
          simp only [hiC, IsEmpty.exists_iff, hge, exists_true_left, false_or]
          have ho'_lt : 2 ^ t + o'.val < 2 ^ (t + 1) := by dsimp only [o', n]; omega
          have hi'_lt : 2 ^ t + i'.val < 2 ^ (t + 1) := by dsimp only [i', n]; omega
          have hbr := sierpinskiBool_succ_br t o' i' ho'_lt hi'_lt
          have hoeq : (⟨2 ^ t + o'.val, ho'_lt⟩ : Fin (2 ^ (t + 1))) = o :=
            Fin.ext (by dsimp only [o', n]; omega)
          have hieq : (⟨2 ^ t + i'.val, hi'_lt⟩ : Fin (2 ^ (t + 1))) = i :=
            Fin.ext (by dsimp only [i', n]; omega)
          rw [hoeq, hieq] at hbr
          exact (hprev_supp o' i').trans (iff_of_eq (congrArg (· = true) hbr).symm)

/-! ## Section 4: Exact `OR` & Cancellation-Free Lower Bounds (`Thm 11`, `Thm 10`, §6 Cut) -/

private def hasRightInput (C : BF13ORCircuit) (n w : Nat) : Bool :=
  decide (∃ i : Fin C.varCount, n ≤ i.val ∧ i ∈ C.wireSupp w)

private theorem hasRightInput_zero (C : BF13ORCircuit) (n : Nat) :
    hasRightInput C n 0 = false := by
  simp [hasRightInput, BF13ORCircuit.wireSupp_zero]

private theorem hasRightInput_input (C : BF13ORCircuit) (n : Nat) (i : Fin C.varCount) :
    hasRightInput C n (1 + i.val) = decide (n ≤ i.val) := by
  simp [hasRightInput, BF13ORCircuit.wireSupp_input]

private theorem hasRightInput_gate {C : BF13ORCircuit} (hwf : C.WellFormed) (n : Nat)
    {g : Nat} (hg : g < C.gates.length) :
    hasRightInput C n (1 + C.varCount + g) =
      (hasRightInput C n (C.gates[g]'hg).lhs || hasRightInput C n (C.gates[g]'hg).rhs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasRightInput, C.wireSupp_gate hwf hg, Finset.mem_union,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hni, hl | hr⟩
    · exact Or.inl ⟨i, hni, hl⟩
    · exact Or.inr ⟨i, hni, hr⟩
  · rintro (⟨i, hni, hl⟩ | ⟨i, hni, hr⟩)
    · exact ⟨i, hni, Or.inl hl⟩
    · exact ⟨i, hni, Or.inr hr⟩

private theorem idxOf_lt_of_pairwise_lt {α : Type*} [LinearOrder α] [DecidableEq α]
    {L : List α} (hpair : L.Pairwise (· < ·)) {a b : α}
    (ha : a ∈ L) (hb : b ∈ L) (hab : a < b) : L.idxOf a < L.idxOf b := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
      rw [List.pairwise_cons] at hpair
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha'
      · simp only [List.idxOf_cons_self]
        rcases hb with rfl | hb'
        · exact absurd hab (lt_irrefl _)
        · have hne : a ≠ b := ne_of_lt hab
          simp [hne]
      · rcases hb with rfl | hb'
        · exact absurd (lt_trans (hpair.1 a ha') hab) (lt_irrefl _)
        · have hxa : x ≠ a := ne_of_lt (hpair.1 a ha')
          have hxb : x ≠ b := ne_of_lt (hpair.1 b hb')
          simp only [List.idxOf_cons, beq_iff_eq, hxa, hxb, ↓reduceIte]
          exact Nat.succ_lt_succ (ih hpair.2 ha' hb')

private def map2Helper_wf {C : BF13ORCircuit} (hwf : C.WellFormed) (n : Nat)
    (L2 : List (Fin C.gates.length)) (w : Nat) : Nat :=
  if hasRightInput C n w = false then 0
  else if w < 1 + C.varCount then 1 + (w - 1 - n)
  else if hg : w - (1 + C.varCount) < C.gates.length then
    let g : Fin C.gates.length := ⟨w - (1 + C.varCount), hg⟩
    if hasRightInput C n (C.gates[g.val]'hg).lhs = true ∧
       hasRightInput C n (C.gates[g.val]'hg).rhs = true then
      1 + n + L2.idxOf g
    else if hasRightInput C n (C.gates[g.val]'hg).lhs = true then
      map2Helper_wf hwf n L2 (C.gates[g.val]'hg).lhs
    else
      map2Helper_wf hwf n L2 (C.gates[g.val]'hg).rhs
  else 0
termination_by w
decreasing_by
  · have hwf_g := hwf.2 (w - (1 + C.varCount)) hg; omega
  · have hwf_g := hwf.2 (w - (1 + C.varCount)) hg; omega

/-- **BF13 Theorem 11 (Exact `OR`-Circuit Lower Bound for `S_{2^t}`):**
Every well-formed fan-in-2 monotone `OR` circuit computing `sierpinskiBool t` satisfies
`t * 2 ^ t ≤ 2 * C.size` (i.e., `C.size ≥ (n / 2) * log₂ n` for `n = 2 ^ t`). -/
theorem bf13_thm11_sierpinski_or_lb (t : Nat) (C : BF13ORCircuit)
    (hwf : C.WellFormed) (hcomp : C.ComputesBoolMatrix (sierpinskiBool t)) :
    t * 2 ^ t ≤ 2 * C.size := by
  induction t generalizing C with
  | zero => simp
  | succ t ih =>
      rcases hcomp with ⟨hvc, hoc, hceval⟩
      have hsupp_out := (C.computesBoolMatrix_iff_wireSupp hwf hvc hoc (sierpinskiBool (t + 1))).mp
        hceval
      let n := 2 ^ t
      have hn_def : n = 2 ^ t := rfl
      have hn_pos : 1 ≤ n := Nat.one_le_pow t 2 (by decide)
      have hpow : 2 ^ (t + 1) = n + n := by dsimp only [n]; rw [Nat.pow_succ, Nat.mul_two]
      have hvc' : C.varCount = n + n := hvc.trans hpow
      have hoc' : C.outCount = n + n := hoc.trans hpow
      let p1 (g : Fin C.gates.length) : Bool :=
        !(hasRightInput C n (C.gates[g.val]'g.isLt).lhs) &&
        !(hasRightInput C n (C.gates[g.val]'g.isLt).rhs)
      let p2 (g : Fin C.gates.length) : Bool :=
        hasRightInput C n (C.gates[g.val]'g.isLt).lhs &&
        hasRightInput C n (C.gates[g.val]'g.isLt).rhs
      let p3 (g : Fin C.gates.length) : Bool :=
        (!(hasRightInput C n (C.gates[g.val]'g.isLt).lhs) &&
          hasRightInput C n (C.gates[g.val]'g.isLt).rhs) ||
        (hasRightInput C n (C.gates[g.val]'g.isLt).lhs &&
          !(hasRightInput C n (C.gates[g.val]'g.isLt).rhs))
      let C1 := (Finset.univ : Finset (Fin C.gates.length)).filter fun g => p1 g = true
      let C2 := (Finset.univ : Finset (Fin C.gates.length)).filter fun g => p2 g = true
      let C3 := (Finset.univ : Finset (Fin C.gates.length)).filter fun g => p3 g = true
      have hpart : C1.card + C2.card + C3.card = C.gates.length := by
        have hd12 : Disjoint C1 C2 := by
          rw [Finset.disjoint_left]; intro g h1 h2
          simp only [C1, C2, p1, p2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          cases hl : hasRightInput C n (C.gates[g.val]'g.isLt).lhs <;>
            cases hr : hasRightInput C n (C.gates[g.val]'g.isLt).rhs <;> simp_all
        have hd123 : Disjoint (C1 ∪ C2) C3 := by
          rw [Finset.disjoint_left]; intro g h12 h3
          simp only [C1, C2, C3, p1, p2, p3, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and] at h12 h3
          cases hl : hasRightInput C n (C.gates[g.val]'g.isLt).lhs <;>
            cases hr : hasRightInput C n (C.gates[g.val]'g.isLt).rhs <;> simp_all
        have hunion : C1 ∪ C2 ∪ C3 = Finset.univ := by
          ext g
          simp only [C1, C2, C3, p1, p2, p3, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          cases hl : hasRightInput C n (C.gates[g.val]'g.isLt).lhs <;>
            cases hr : hasRightInput C n (C.gates[g.val]'g.isLt).rhs <;> simp
        rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123,
          hunion, Finset.card_univ, Fintype.card_fin]
      -- Bound 1: compress `C1` into a `BF13ORCircuit` computing `S_{2^t}`.
      let L1 := (List.finRange C.gates.length).filter p1
      have hL1_nodup : L1.Nodup := (List.nodup_finRange _).filter _
      have hL1_pair : L1.Pairwise (· < ·) := by
        refine List.Pairwise.filter _ ?_
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp [hab]
      have hL1_len : L1.length = C1.card := by
        rw [← List.toFinset_card_of_nodup hL1_nodup]
        congr 1; ext g; simp [L1, C1]
      let map1 (w : Nat) : Nat :=
        if w < 1 + C.varCount then w
        else if hg : w - (1 + C.varCount) < C.gates.length then
          1 + n + L1.idxOf ⟨w - (1 + C.varCount), hg⟩
        else 0
      let D1 : BF13ORCircuit :=
        { varCount := n
          outCount := n
          gates := L1.map fun g => ⟨map1 (C.gates[g.val]'g.isLt).lhs,
            map1 (C.gates[g.val]'g.isLt).rhs⟩
          outputs := fun o => map1 (C.outputs ⟨o.val, by omega⟩) }
      have hmap1_bound : ∀ {w : Nat} {gLim : Fin C.gates.length},
          gLim ∈ L1 → w < 1 + C.varCount + gLim.val → hasRightInput C n w = false →
          map1 w < 1 + n + L1.idxOf gLim := by
        intro w gLim hgLim hw hnr
        dsimp only [map1]
        by_cases hin : w < 1 + C.varCount
        · simp only [hin, ↓reduceIte]
          by_cases h0 : w = 0
          · omega
          · let i₀ : Fin C.varCount := ⟨w - 1, by omega⟩
            have hw_eq : w = 1 + i₀.val := by dsimp only [i₀]; omega
            rw [hw_eq, hasRightInput_input] at hnr
            simp only [decide_eq_false_iff_not, not_le, i₀] at hnr
            omega
        · simp only [hin, ↓reduceIte]
          have hg' : w - (1 + C.varCount) < C.gates.length := by omega
          simp only [hg', ↓reduceDIte]
          let g' : Fin C.gates.length := ⟨w - (1 + C.varCount), hg'⟩
          have hw_eq : w = 1 + C.varCount + g'.val := by dsimp only [g']; omega
          rw [hw_eq, hasRightInput_gate hwf n hg'] at hnr
          simp only [Bool.or_eq_false_iff] at hnr
          have hg'_mem : g' ∈ L1 := by
            simp only [L1, List.mem_filter, List.mem_finRange, true_and, p1, g', hnr.1, hnr.2]; rfl
          have hlt : L1.idxOf g' < L1.idxOf gLim :=
            idxOf_lt_of_pairwise_lt hL1_pair hg'_mem hgLim (by dsimp only [g']; omega)
          dsimp only [g'] at hlt; omega
      have hmap1_lt_all : ∀ {w : Nat}, w < 1 + C.varCount + C.gates.length →
          hasRightInput C n w = false → map1 w < 1 + n + L1.length := by
        intro w hw hnr
        dsimp only [map1]
        by_cases hin : w < 1 + C.varCount
        · simp only [hin, ↓reduceIte]
          by_cases h0 : w = 0
          · omega
          · let i₀ : Fin C.varCount := ⟨w - 1, by omega⟩
            have hw_eq : w = 1 + i₀.val := by dsimp only [i₀]; omega
            rw [hw_eq, hasRightInput_input] at hnr
            simp only [decide_eq_false_iff_not, not_le, i₀] at hnr
            omega
        · simp only [hin, ↓reduceIte]
          have hg' : w - (1 + C.varCount) < C.gates.length := by omega
          simp only [hg', ↓reduceDIte]
          let g' : Fin C.gates.length := ⟨w - (1 + C.varCount), hg'⟩
          have hw_eq : w = 1 + C.varCount + g'.val := by dsimp only [g']; omega
          rw [hw_eq, hasRightInput_gate hwf n hg'] at hnr
          simp only [Bool.or_eq_false_iff] at hnr
          have hg'_mem : g' ∈ L1 := by
            simp only [L1, List.mem_filter, List.mem_finRange, true_and, p1, g', hnr.1, hnr.2]; rfl
          have hlt := List.idxOf_lt_length_of_mem hg'_mem
          dsimp only [g'] at hlt; omega
      have hD1_wf : D1.WellFormed := by
        constructor
        · intro o
          have ho : o.val < n := o.isLt
          have ho_lt : o.val < C.outCount := by omega
          have hout_nr : hasRightInput C n (C.outputs ⟨o.val, ho_lt⟩) = false := by
            simp only [hasRightInput, decide_eq_false_iff_not]
            rintro ⟨i, hni, hi⟩
            have hi_lt : i.val < 2 ^ (t + 1) := by have := i.isLt; omega
            let j' : Fin n := ⟨i.val - n, by omega⟩
            have hj' : 2 ^ t + j'.val < 2 ^ (t + 1) := by dsimp only [j']; omega
            have htr := sierpinskiBool_succ_tr t o j' (by omega) hj'
            have hi' := (hsupp_out ⟨o.val, by omega⟩ ⟨i.val, hi_lt⟩).mp
              (by convert hi using 1)
            have hieq : (⟨2 ^ t + j'.val, by dsimp only [j']; omega⟩ : Fin (2 ^ (t + 1))) =
                ⟨i.val, hi_lt⟩ := Fin.ext (by dsimp only [j', n]; omega)
            rw [hieq] at htr; rw [htr] at hi'; exact absurd hi' (by decide)
          simpa [D1] using hmap1_lt_all (hwf.1 ⟨o.val, ho_lt⟩) hout_nr
        · intro k hk
          have hk' : k < L1.length := by simpa [D1] using hk
          let g := L1[k]'hk'
          have hg_mem : g ∈ L1 := List.getElem_mem hk'
          have hidx : L1.idxOf g = k := hL1_nodup.idxOf_getElem k hk'
          have hp1g : p1 g = true := (List.mem_filter.mp hg_mem).2
          simp only [p1, Bool.and_eq_true, Bool.not_eq_true'] at hp1g
          have hwfg := hwf.2 g.val g.isLt
          have hgD1 : D1.gates[k]'hk =
              ⟨map1 (C.gates[g.val]'g.isLt).lhs, map1 (C.gates[g.val]'g.isLt).rhs⟩ := by
            simp [D1, g]
          rw [hgD1]
          exact ⟨hidx ▸ hmap1_bound hg_mem hwfg.1 hp1g.1,
            hidx ▸ hmap1_bound hg_mem hwfg.2 hp1g.2⟩
      have hD1_supp : ∀ w < 1 + C.varCount + C.gates.length, hasRightInput C n w = false →
          ∀ j : Fin n, j ∈ D1.wireSupp (map1 w) ↔
            (⟨j.val, by have := j.isLt; omega⟩ : Fin C.varCount) ∈ C.wireSupp w := by
        intro w hw hnr
        induction w using Nat.strong_induction_on with
        | h w ihw =>
            intro j
            by_cases h0 : w = 0
            · subst h0
              have hm0 : map1 0 = 0 := by simp [map1]
              rw [hm0, BF13ORCircuit.wireSupp_zero, BF13ORCircuit.wireSupp_zero]
              simp
            · by_cases hin : w < 1 + C.varCount
              · have hmw : map1 w = w := by simp [map1, hin]
                let iC : Fin C.varCount := ⟨w - 1, by omega⟩
                have hwC : w = 1 + iC.val := by dsimp only [iC]; omega
                rw [hwC, hasRightInput_input] at hnr
                simp only [decide_eq_false_iff_not, not_le, iC] at hnr
                let iD : Fin n := ⟨w - 1, by omega⟩
                have hwD : w = 1 + iD.val := by dsimp only [iD]; omega
                have hL1w : D1.wireSupp (map1 w) = {iD} := by
                  rw [hmw, hwD]; exact D1.wireSupp_input iD
                have hL2w : C.wireSupp w = {iC} := by
                  rw [hwC]; exact C.wireSupp_input iC
                rw [hL1w, hL2w]
                simp only [Finset.mem_singleton, Fin.ext_iff, iD, iC]
              · have hg' : w - (1 + C.varCount) < C.gates.length := by omega
                let g : Fin C.gates.length := ⟨w - (1 + C.varCount), hg'⟩
                have hw_eq : w = 1 + C.varCount + g.val := by dsimp only [g]; omega
                rw [hw_eq, hasRightInput_gate hwf n hg'] at hnr
                simp only [Bool.or_eq_false_iff] at hnr
                have hg_mem : g ∈ L1 := by
                  simp only [L1, List.mem_filter, List.mem_finRange, true_and, p1, g, hnr.1, hnr.2]
                  rfl
                let k := L1.idxOf g
                have hk : k < D1.gates.length := by
                  simpa [D1] using List.idxOf_lt_length_of_mem hg_mem
                have hmw : map1 w = 1 + D1.varCount + k := by
                  simp only [map1, hin, ↓reduceIte, hg', ↓reduceDIte, D1, k, g]
                have hLg : L1[k]'(by simpa [D1] using hk) = g := List.getElem_idxOf _
                have hgD1 : D1.gates[k]'hk =
                    ⟨map1 (C.gates[g.val]'hg').lhs, map1 (C.gates[g.val]'hg').rhs⟩ := by
                  simp [D1, hLg]
                have hwfg := hwf.2 g.val hg'
                rw [hmw, D1.wireSupp_gate hD1_wf hk, hgD1, hw_eq, C.wireSupp_gate hwf hg']
                simp only [Finset.mem_union]
                exact or_congr
                  (ihw (C.gates[g.val]'hg').lhs (by omega) (by omega) hnr.1 j)
                  (ihw (C.gates[g.val]'hg').rhs (by omega) (by omega) hnr.2 j)
      have hD1_comp : D1.ComputesBoolMatrix (sierpinskiBool t) := by
        refine ⟨rfl, rfl, (D1.computesBoolMatrix_iff_wireSupp hD1_wf rfl rfl (sierpinskiBool t)).mpr
          fun o j => ?_⟩
        have ho : o.val < n := o.isLt
        have hj : j.val < n := j.isLt
        have ho_lt : o.val < C.outCount := by omega
        have hout_nr : hasRightInput C n (C.outputs ⟨o.val, ho_lt⟩) = false := by
          simp only [hasRightInput, decide_eq_false_iff_not]
          rintro ⟨i, hni, hi⟩
          have hi_lt : i.val < 2 ^ (t + 1) := by have := i.isLt; omega
          let j' : Fin n := ⟨i.val - n, by omega⟩
          have hj' : 2 ^ t + j'.val < 2 ^ (t + 1) := by dsimp only [j']; omega
          have htr := sierpinskiBool_succ_tr t o j' (by omega) hj'
          have hi' := (hsupp_out ⟨o.val, by omega⟩ ⟨i.val, hi_lt⟩).mp (by convert hi using 1)
          have hieq : (⟨2 ^ t + j'.val, by dsimp only [j']; omega⟩ : Fin (2 ^ (t + 1))) =
              ⟨i.val, hi_lt⟩ := Fin.ext (by dsimp only [j', n]; omega)
          rw [hieq] at htr; rw [htr] at hi'; exact absurd hi' (by decide)
        change j ∈ D1.wireSupp (map1 (C.outputs ⟨o.val, ho_lt⟩)) ↔ _
        rw [hD1_supp _ (hwf.1 _) hout_nr j]
        have h1 := hsupp_out ⟨o.val, by omega⟩ ⟨j.val, by omega⟩
        rw [sierpinskiBool_succ_tl t o j (by omega) (by omega)] at h1
        exact h1
      have hB1 : t * n ≤ 2 * C1.card := by
        have := ih D1 hD1_wf hD1_comp
        simpa [D1, BF13ORCircuit.size, hL1_len, n] using this
      -- Bound 2: forward `C3` gates and compress `C2` into `D2` computing `S_{2^t}` on `x_R`.
      let L2 := (List.finRange C.gates.length).filter p2
      have hL2_nodup : L2.Nodup := (List.nodup_finRange _).filter _
      have hL2_pair : L2.Pairwise (· < ·) := by
        refine List.Pairwise.filter _ ?_
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab; simp [hab]
      have hL2_len : L2.length = C2.card := by
        rw [← List.toFinset_card_of_nodup hL2_nodup]
        congr 1; ext g; simp [L2, C2]
      let map2 := map2Helper_wf hwf n L2
      have hmap2_bound : ∀ (w : Nat) {gLim : Fin C.gates.length},
          gLim ∈ L2 → w < 1 + C.varCount + gLim.val →
          map2 w < 1 + n + L2.idxOf gLim := by
        intro w
        induction w using Nat.strong_induction_on with
        | h w ihw =>
            intro gLim hgLim hw
            dsimp only [map2]; rw [map2Helper_wf]
            cases hnr : hasRightInput C n w
            · simp only [↓reduceIte]; omega
            · simp only [Bool.true_eq_false, ↓reduceIte]
              by_cases hin : w < 1 + C.varCount
              · simp only [hin, ↓reduceIte]; omega
              · simp only [hin, ↓reduceIte]
                have hg : w - (1 + C.varCount) < C.gates.length := by have := gLim.isLt; omega
                simp only [hg, ↓reduceDIte]
                let g' : Fin C.gates.length := ⟨w - (1 + C.varCount), hg⟩
                have hwfg := hwf.2 (w - (1 + C.varCount)) hg
                cases hl : hasRightInput C n (C.gates[w - (1 + C.varCount)]'hg).lhs <;>
                  cases hr : hasRightInput C n (C.gates[w - (1 + C.varCount)]'hg).rhs
                · simp only [Bool.false_eq_true, and_self, ↓reduceIte]
                  exact ihw (C.gates[w - (1 + C.varCount)]'hg).rhs (by omega) hgLim (by omega)
                · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
                  exact ihw (C.gates[w - (1 + C.varCount)]'hg).rhs (by omega) hgLim (by omega)
                · simp only [Bool.false_eq_true, and_false, ↓reduceIte]
                  exact ihw (C.gates[w - (1 + C.varCount)]'hg).lhs (by omega) hgLim (by omega)
                · simp only [and_self, ↓reduceIte]
                  have hg'_mem : g' ∈ L2 := by
                    simp only [L2, List.mem_filter, List.mem_finRange, true_and, p2, g', hl, hr]; rfl
                  have hlt := idxOf_lt_of_pairwise_lt hL2_pair hg'_mem hgLim
                    (show g'.val < gLim.val by dsimp only [g']; omega)
                  dsimp only [g'] at hlt; omega
      have hmap2_lt_all : ∀ w < 1 + C.varCount + C.gates.length,
          map2 w < 1 + n + L2.length := by
        intro w
        induction w using Nat.strong_induction_on with
        | h w ihw =>
            intro hw
            dsimp only [map2]; rw [map2Helper_wf]
            cases hnr : hasRightInput C n w
            · simp only [↓reduceIte]; omega
            · simp only [Bool.true_eq_false, ↓reduceIte]
              by_cases hin : w < 1 + C.varCount
              · simp only [hin, ↓reduceIte]; omega
              · simp only [hin, ↓reduceIte]
                have hg : w - (1 + C.varCount) < C.gates.length := by omega
                simp only [hg, ↓reduceDIte]
                let g' : Fin C.gates.length := ⟨w - (1 + C.varCount), hg⟩
                have hwfg := hwf.2 (w - (1 + C.varCount)) hg
                cases hl : hasRightInput C n (C.gates[w - (1 + C.varCount)]'hg).lhs <;>
                  cases hr : hasRightInput C n (C.gates[w - (1 + C.varCount)]'hg).rhs
                · simp only [Bool.false_eq_true, and_self, ↓reduceIte]
                  exact ihw (C.gates[w - (1 + C.varCount)]'hg).rhs (by omega) (by omega)
                · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
                  exact ihw (C.gates[w - (1 + C.varCount)]'hg).rhs (by omega) (by omega)
                · simp only [Bool.false_eq_true, and_false, ↓reduceIte]
                  exact ihw (C.gates[w - (1 + C.varCount)]'hg).lhs (by omega) (by omega)
                · simp only [and_self, ↓reduceIte]
                  have hg'_mem : g' ∈ L2 := by
                    simp only [L2, List.mem_filter, List.mem_finRange, true_and, p2, g', hl, hr]; rfl
                  have hlt := List.idxOf_lt_length_of_mem hg'_mem
                  dsimp only [g'] at hlt; omega
      let D2 : BF13ORCircuit :=
        { varCount := n
          outCount := n
          gates := L2.map fun g => ⟨map2 (C.gates[g.val]'g.isLt).lhs,
            map2 (C.gates[g.val]'g.isLt).rhs⟩
          outputs := fun o => map2 (C.outputs ⟨n + o.val, by have := o.isLt; omega⟩) }
      have hD2_wf : D2.WellFormed := by
        constructor
        · intro o
          have ho : o.val < n := o.isLt
          simpa [D2] using hmap2_lt_all _ (hwf.1 ⟨n + o.val, by omega⟩)
        · intro k hk
          have hk' : k < L2.length := by simpa [D2] using hk
          let g := L2[k]'hk'
          have hg_mem : g ∈ L2 := List.getElem_mem hk'
          have hidx : L2.idxOf g = k := hL2_nodup.idxOf_getElem k hk'
          have hwfg := hwf.2 g.val g.isLt
          have hgD2 : D2.gates[k]'hk =
              ⟨map2 (C.gates[g.val]'g.isLt).lhs, map2 (C.gates[g.val]'g.isLt).rhs⟩ := by
            simp [D2, g]
          rw [hgD2]
          exact ⟨hidx ▸ hmap2_bound _ hg_mem hwfg.1, hidx ▸ hmap2_bound _ hg_mem hwfg.2⟩
      have hD2_supp : ∀ w < 1 + C.varCount + C.gates.length, ∀ j : Fin n,
          j ∈ D2.wireSupp (map2 w) ↔
            (⟨n + j.val, by have := j.isLt; omega⟩ : Fin C.varCount) ∈ C.wireSupp w := by
        intro w
        induction w using Nat.strong_induction_on with
        | h w ihw =>
            intro hw j
            have hj : j.val < n := j.isLt
            cases hnr : hasRightInput C n w
            · have hm0 : map2 w = 0 := by dsimp only [map2]; rw [map2Helper_wf]; simp [hnr]
              rw [hm0, BF13ORCircuit.wireSupp_zero]
              simp only [Finset.notMem_empty, false_iff]
              intro hjmem
              simp only [hasRightInput, decide_eq_false_iff_not] at hnr
              exact hnr ⟨⟨n + j.val, by omega⟩, by simp, hjmem⟩
            · by_cases hin : w < 1 + C.varCount
              · have hne0 : w ≠ 0 := by
                  intro h0; subst h0; rw [hasRightInput_zero] at hnr; exact absurd hnr (by decide)
                let iC : Fin C.varCount := ⟨w - 1, by omega⟩
                have hwC : w = 1 + iC.val := by dsimp only [iC]; omega
                rw [hwC, hasRightInput_input, decide_eq_true_eq] at hnr
                let iD : Fin n := ⟨w - 1 - n, by omega⟩
                have hmw : map2 w = 1 + iD.val := by
                  dsimp only [map2]; rw [map2Helper_wf]
                  have htr : hasRightInput C n w = true := by
                    rw [hwC, hasRightInput_input, decide_eq_true_eq]; exact hnr
                  simp [htr, hin, iD]
                rw [hmw, BF13ORCircuit.wireSupp_input, hwC, BF13ORCircuit.wireSupp_input]
                simp only [Finset.mem_singleton, Fin.ext_iff, iD, iC]
                omega
              · have hg' : w - (1 + C.varCount) < C.gates.length := by omega
                let g : Fin C.gates.length := ⟨w - (1 + C.varCount), hg'⟩
                have hw_eq : w = 1 + C.varCount + g.val := by dsimp only [g]; omega
                have hwfg := hwf.2 g.val hg'
                have htr_or : hasRightInput C n (C.gates[w - (1 + C.varCount)]'hg').lhs = true ∨
                    hasRightInput C n (C.gates[w - (1 + C.varCount)]'hg').rhs = true := by
                  have h1 := hnr; rw [hw_eq, hasRightInput_gate hwf n hg', Bool.or_eq_true] at h1
                  exact h1
                cases hl : hasRightInput C n (C.gates[w - (1 + C.varCount)]'hg').lhs <;>
                  cases hr : hasRightInput C n (C.gates[w - (1 + C.varCount)]'hg').rhs
                · simp [hl, hr] at htr_or
                · have hmw : map2 w = map2 (C.gates[w - (1 + C.varCount)]'hg').rhs := by
                    dsimp only [map2]; rw [map2Helper_wf]
                    simp only [hnr, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, hin, hg',
                      ↓reduceDIte, hl, false_and]
                  have hws : C.wireSupp w =
                      C.wireSupp (C.gates[g.val]'hg').lhs ∪ C.wireSupp (C.gates[g.val]'hg').rhs :=
                    hw_eq.symm ▸ C.wireSupp_gate hwf hg'
                  rw [hmw, ihw (C.gates[w - (1 + C.varCount)]'hg').rhs (by dsimp only [g] at hwfg; omega)
                    (by dsimp only [g] at hwfg; omega) j, hws, Finset.mem_union]
                  have hnotl : (⟨n + j.val, by omega⟩ : Fin C.varCount) ∉
                      C.wireSupp (C.gates[g.val]'hg').lhs := by
                    intro hmem; simp only [hasRightInput, decide_eq_false_iff_not] at hl
                    exact hl ⟨⟨n + j.val, by omega⟩, by simp, hmem⟩
                  simp [g, hnotl]
                · have hmw : map2 w = map2 (C.gates[w - (1 + C.varCount)]'hg').lhs := by
                    dsimp only [map2]; rw [map2Helper_wf]
                    simp only [hnr, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, hin, hg',
                      ↓reduceDIte, hl, hr, and_false]
                  have hws : C.wireSupp w =
                      C.wireSupp (C.gates[g.val]'hg').lhs ∪ C.wireSupp (C.gates[g.val]'hg').rhs :=
                    hw_eq.symm ▸ C.wireSupp_gate hwf hg'
                  rw [hmw, ihw (C.gates[w - (1 + C.varCount)]'hg').lhs (by dsimp only [g] at hwfg; omega)
                    (by dsimp only [g] at hwfg; omega) j, hws, Finset.mem_union]
                  have hnotr : (⟨n + j.val, by omega⟩ : Fin C.varCount) ∉
                      C.wireSupp (C.gates[g.val]'hg').rhs := by
                    intro hmem; simp only [hasRightInput, decide_eq_false_iff_not] at hr
                    exact hr ⟨⟨n + j.val, by omega⟩, by simp, hmem⟩
                  simp [g, hnotr]
                · have hg_mem : g ∈ L2 := by
                    simp only [L2, List.mem_filter, List.mem_finRange, true_and, p2, g, hl, hr]; rfl
                  let k := L2.idxOf g
                  have hk : k < D2.gates.length := by
                    simpa [D2] using List.idxOf_lt_length_of_mem hg_mem
                  have hmw : map2 w = 1 + D2.varCount + k := by
                    dsimp only [map2]; rw [map2Helper_wf]
                    simp only [hnr, Bool.true_eq_false, ↓reduceIte, hin, hg', ↓reduceDIte,
                      hl, hr, and_self, D2, k, g]
                  have hLg : L2[k]'(by simpa [D2] using hk) = g := List.getElem_idxOf _
                  have hgD2 : D2.gates[k]'hk =
                      ⟨map2 (C.gates[g.val]'hg').lhs, map2 (C.gates[g.val]'hg').rhs⟩ := by
                    simp [D2, hLg]
                  rw [hmw, D2.wireSupp_gate hD2_wf hk, hgD2, hw_eq, C.wireSupp_gate hwf hg']
                  simp only [Finset.mem_union]
                  exact or_congr
                    (ihw (C.gates[g.val]'hg').lhs (by omega) (by omega) j)
                    (ihw (C.gates[g.val]'hg').rhs (by omega) (by omega) j)
      have hD2_comp : D2.ComputesBoolMatrix (sierpinskiBool t) := by
        refine ⟨rfl, rfl, (D2.computesBoolMatrix_iff_wireSupp hD2_wf rfl rfl (sierpinskiBool t)).mpr
          fun o j => ?_⟩
        have ho : o.val < n := o.isLt
        have hj : j.val < n := j.isLt
        change j ∈ D2.wireSupp (map2 (C.outputs ⟨n + o.val, by omega⟩)) ↔ _
        rw [hD2_supp _ (hwf.1 _) j]
        have h1 := hsupp_out ⟨n + o.val, by omega⟩ ⟨n + j.val, by omega⟩
        have hbr := sierpinskiBool_succ_br t o j (by omega) (by omega)
        have heq1 : (⟨2 ^ t + o.val, by omega⟩ : Fin (2 ^ (t + 1))) = ⟨n + o.val, by omega⟩ :=
          Fin.ext rfl
        have heq2 : (⟨2 ^ t + j.val, by omega⟩ : Fin (2 ^ (t + 1))) = ⟨n + j.val, by omega⟩ :=
          Fin.ext rfl
        rw [heq1, heq2] at hbr
        rw [hbr] at h1
        exact h1
      have hB2 : t * n ≤ 2 * C2.card := by
        have := ih D2 hD2_wf hD2_comp
        simpa [D2, BF13ORCircuit.size, hL2_len, n] using this
      -- Bound 3: pointwise max-support injectivity gives `n ≤ C3.card`.
      let leftSupp (w : Nat) : Finset (Fin n) :=
        Finset.univ.filter fun j : Fin n =>
          (⟨j.val, by have := j.isLt; omega⟩ : Fin C.varCount) ∈ C.wireSupp w
      let c3LeftSupp (g : Fin C.gates.length) : Finset (Fin n) :=
        if hasRightInput C n (C.gates[g.val]'g.isLt).lhs = false then
          leftSupp (C.gates[g.val]'g.isLt).lhs
        else leftSupp (C.gates[g.val]'g.isLt).rhs
      have hcover : ∀ w < 1 + C.varCount + C.gates.length, hasRightInput C n w = true →
          ∀ j ∈ leftSupp w, ∃ g ∈ C3, j ∈ c3LeftSupp g ∧ c3LeftSupp g ⊆ leftSupp w := by
        intro w
        induction w using Nat.strong_induction_on with
        | h w ihw =>
            intro hw htr j hj
            by_cases h0 : w = 0
            · subst h0; rw [hasRightInput_zero] at htr; exact absurd htr (by decide)
            · by_cases hin : w < 1 + C.varCount
              · let iC : Fin C.varCount := ⟨w - 1, by omega⟩
                have hwC : w = 1 + iC.val := by dsimp only [iC]; omega
                rw [hwC, hasRightInput_input, decide_eq_true_eq] at htr
                simp only [leftSupp, Finset.mem_filter, Finset.mem_univ, true_and,
                  hwC, BF13ORCircuit.wireSupp_input, Finset.mem_singleton, Fin.ext_iff] at hj
                omega
              · have hg' : w - (1 + C.varCount) < C.gates.length := by omega
                let g : Fin C.gates.length := ⟨w - (1 + C.varCount), hg'⟩
                have hw_eq : w = 1 + C.varCount + g.val := by dsimp only [g]; omega
                have hwfg := hwf.2 g.val hg'
                have hleft_un : leftSupp w =
                    leftSupp (C.gates[g.val]'hg').lhs ∪ leftSupp (C.gates[g.val]'hg').rhs := by
                  ext k; simp only [leftSupp, Finset.mem_union, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  rw [hw_eq, C.wireSupp_gate hwf hg', Finset.mem_union]
                rw [hleft_un, Finset.mem_union] at hj
                rw [hw_eq, hasRightInput_gate hwf n hg', Bool.or_eq_true] at htr
                rcases hj with hjl | hjr
                · by_cases hlR : hasRightInput C n (C.gates[g.val]'hg').lhs = true
                  · rcases ihw (C.gates[g.val]'hg').lhs (by omega) (by omega) hlR j hjl with
                      ⟨g', hg'3, hjg', hsub⟩
                    exact ⟨g', hg'3, hjg', hsub.trans (hleft_un ▸ Finset.subset_union_left)⟩
                  · have hlf : hasRightInput C n (C.gates[g.val]'hg').lhs = false := by
                      cases h : hasRightInput C n (C.gates[g.val]'hg').lhs <;> simp_all
                    have hrR : hasRightInput C n (C.gates[g.val]'hg').rhs = true :=
                      htr.resolve_left hlR
                    have hg3 : g ∈ C3 := by
                      simp only [C3, p3, Finset.mem_filter, Finset.mem_univ, true_and, g, hlf, hrR]
                      rfl
                    have hcl : c3LeftSupp g = leftSupp (C.gates[g.val]'hg').lhs := by
                      simp [c3LeftSupp, hlf]
                    exact ⟨g, hg3, hcl ▸ hjl, hcl ▸ (hleft_un ▸ Finset.subset_union_left)⟩
                · by_cases hrR : hasRightInput C n (C.gates[g.val]'hg').rhs = true
                  · rcases ihw (C.gates[g.val]'hg').rhs (by omega) (by omega) hrR j hjr with
                      ⟨g', hg'3, hjg', hsub⟩
                    exact ⟨g', hg'3, hjg', hsub.trans (hleft_un ▸ Finset.subset_union_right)⟩
                  · have hrf : hasRightInput C n (C.gates[g.val]'hg').rhs = false := by
                      cases h : hasRightInput C n (C.gates[g.val]'hg').rhs <;> simp_all
                    have hlR : hasRightInput C n (C.gates[g.val]'hg').lhs = true :=
                      htr.resolve_right hrR
                    have hg3 : g ∈ C3 := by
                      simp only [C3, p3, Finset.mem_filter, Finset.mem_univ, true_and, g, hlR, hrf]
                      rfl
                    have hcl : c3LeftSupp g = leftSupp (C.gates[g.val]'hg').rhs := by
                      simp [c3LeftSupp, hlR]
                    exact ⟨g, hg3, hcl ▸ hjr, hcl ▸ (hleft_un ▸ Finset.subset_union_right)⟩
      have hex_g : ∀ a : Fin n, ∃ g : C3,
          a ∈ c3LeftSupp g.1 ∧
          c3LeftSupp g.1 ⊆ leftSupp (C.outputs ⟨n + a.val, by have := a.isLt; omega⟩) := by
        intro a
        let wa := C.outputs ⟨n + a.val, by have := a.isLt; omega⟩
        have hwa_R : hasRightInput C n wa = true := by
          have ha : a.val < n := a.isLt
          simp only [hasRightInput, decide_eq_true_eq]
          refine ⟨⟨n + a.val, by omega⟩, by simp, ?_⟩
          have h1 := (hsupp_out ⟨n + a.val, by omega⟩ ⟨n + a.val, by omega⟩).mpr
            (sierpinskiBool_self (t + 1) _)
          exact h1
        have ha_in : a ∈ leftSupp wa := by
          simp only [leftSupp, Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := (hsupp_out ⟨n + a.val, by have := a.isLt; omega⟩
            ⟨a.val, by have := a.isLt; omega⟩).mpr
            (by rw [sierpinskiBool_succ_bl t a a (by have := a.isLt; omega)
                  (by have := a.isLt; omega)]
                exact sierpinskiBool_self t a)
          exact h1
        rcases hcover wa (hwf.1 _) hwa_R a ha_in with ⟨g, hg3, hag, hsub⟩
        exact ⟨⟨g, hg3⟩, hag, hsub⟩
      let pick : Fin n → C3 := fun a => Classical.choose (hex_g a)
      have hpick_inj : Function.Injective pick := by
        intro a₁ a₂ heq
        have h1 := Classical.choose_spec (hex_g a₁)
        have h2 := Classical.choose_spec (hex_g a₂)
        have ha1_in_2 : a₁ ∈ leftSupp (C.outputs ⟨n + a₂.val, by have := a₂.isLt; omega⟩) := by
          have := h1.1; change a₁ ∈ c3LeftSupp (pick a₁).1 at this
          rw [heq] at this; exact h2.2 this
        have ha2_in_1 : a₂ ∈ leftSupp (C.outputs ⟨n + a₁.val, by have := a₁.isLt; omega⟩) := by
          have := h2.1; change a₂ ∈ c3LeftSupp (pick a₂).1 at this
          rw [← heq] at this; exact h1.2 this
        simp only [leftSupp, Finset.mem_filter, Finset.mem_univ, true_and] at ha1_in_2 ha2_in_1
        have hs21 : sierpinskiBool t a₂ a₁ = true := by
          have := (hsupp_out ⟨n + a₂.val, by have := a₂.isLt; omega⟩
            ⟨a₁.val, by have := a₁.isLt; omega⟩).mp ha1_in_2
          rwa [sierpinskiBool_succ_bl t a₂ a₁ (by have := a₂.isLt; omega)
            (by have := a₁.isLt; omega)] at this
        have hs12 : sierpinskiBool t a₁ a₂ = true := by
          have := (hsupp_out ⟨n + a₁.val, by have := a₁.isLt; omega⟩
            ⟨a₂.val, by have := a₂.isLt; omega⟩).mp ha2_in_1
          rwa [sierpinskiBool_succ_bl t a₁ a₂ (by have := a₁.isLt; omega)
            (by have := a₂.isLt; omega)] at this
        exact sierpinskiBool_antisymm t hs12 hs21
      have hB3 : n ≤ C3.card := by
        have := Fintype.card_le_of_injective pick hpick_inj
        simpa [Fintype.card_coe] using this
      have hsz : C.size = C1.card + C2.card + C3.card := by
        dsimp only [BF13ORCircuit.size]; exact hpart.symm
      have hmul : (t + 1) * (n + n) = t * n + t * n + 2 * n := by ring
      rw [hsz, hpow, hmul]; omega

/-- **BF13 Theorem 10 (Exact Cancellation-Free Lower Bound for `S_{2^t}`):**
Immediate corollary of `bf13_thm11_sierpinski_or_lb` via `bf13_prop1_or_le_cf`. -/
theorem bf13_thm10_sierpinski_cf_lb (t : Nat) (C : F2LinearCircuit)
    (hwf : C.WellFormed) (hcf : IsCancellationFree C)
    (hcomp : C.ComputesMatrix (sierpinskiZ2 t)) :
    t * 2 ^ t ≤ 2 * C.size := by
  have hor := bf13_prop1_or_le_cf hwf hcf hcomp
  rw [← hor.2.1]
  have hcb : (toORCircuit C).ComputesBoolMatrix (sierpinskiBool t) := by
    rw [← z2MatToBool_sierpinskiZ2]; exact hor.2.2
  exact bf13_thm11_sierpinski_or_lb t (toORCircuit C) hor.1 hcb

/-- **BF13 Exact Sierpinski Complexity Package (`Prop 4` + `Thm 10` + `Thm 11`):**
Establishes matching exact complexity `C_{CF}(S_{2^t}) = C_∨(S_{2^t}) = t * 2 ^ (t - 1)`. -/
theorem bf13_sierpinski_exact_complexity (t : Nat) :
    (∃ C : F2LinearCircuit, C.WellFormed ∧ IsCancellationFree C ∧
      2 * C.size = t * 2 ^ t ∧ C.ComputesMatrix (sierpinskiZ2 t)) ∧
    (∀ C : BF13ORCircuit, C.WellFormed → C.ComputesBoolMatrix (sierpinskiBool t) →
      t * 2 ^ t ≤ 2 * C.size) ∧
    (∀ C : F2LinearCircuit, C.WellFormed → IsCancellationFree C →
      C.ComputesMatrix (sierpinskiZ2 t) → t * 2 ^ t ≤ 2 * C.size) :=
  ⟨⟨sierpinskiCFCircuit t, bf13_prop4_sierpinski_cf_ub t⟩,
   fun C hwf hc => bf13_thm11_sierpinski_or_lb t C hwf hc,
   fun C hwf hcf hc => bf13_thm10_sierpinski_cf_lb t C hwf hcf hc⟩

/-- Structural reachability of a wire from the right half of inputs (`≥ n`) in an `F2LinearCircuit`. -/
def reachRightXOR (C : F2LinearCircuit) (hwf : C.WellFormed) (n w : Nat) : Bool :=
  if w = 0 then false
  else if w < 1 + C.varCount then decide (n ≤ w - 1)
  else if hg : w - (1 + C.varCount) < C.gates.length then
    reachRightXOR C hwf n (C.gates[w - (1 + C.varCount)]'hg).lhs ||
    reachRightXOR C hwf n (C.gates[w - (1 + C.varCount)]'hg).rhs
  else false
termination_by w
decreasing_by
  · have := hwf.2 (w - (1 + C.varCount)) hg; omega
  · have := hwf.2 (w - (1 + C.varCount)) hg; omega

/-- **BF13 `§6` "Circuits With Cancellation" `𝔽₂`-Rank Cut Bound:**
In ANY `F2LinearCircuit` (even with arbitrary cancellations) computing `S_{2^(t+1)}`, the number
of cross-cut gates combining a left-only wire (`reachRightXOR = false`) with a right-reachable
wire (`reachRightXOR = true`) is at least `2 ^ t`. -/
theorem bf13_sierpinski_xor_no_cross_cut_lb (t : Nat) (C : F2LinearCircuit)
    (hwf : C.WellFormed) (hcomp : C.ComputesMatrix (sierpinskiZ2 (t + 1))) :
    2 ^ t ≤ (Finset.univ.filter fun g : Fin C.gates.length =>
      (reachRightXOR C hwf (2 ^ t) (C.gates[g.val]'g.isLt).lhs = false ∧
       reachRightXOR C hwf (2 ^ t) (C.gates[g.val]'g.isLt).rhs = true) ∨
      (reachRightXOR C hwf (2 ^ t) (C.gates[g.val]'g.isLt).lhs = true ∧
       reachRightXOR C hwf (2 ^ t) (C.gates[g.val]'g.isLt).rhs = false)).card := by
  rcases hcomp with ⟨hvc, hoc, hceval⟩
  let n := 2 ^ t
  have hpow : 2 ^ (t + 1) = n + n := by dsimp only [n]; rw [Nat.pow_succ, Nat.mul_two]
  have hvc' : C.varCount = n + n := hvc.trans hpow
  have hoc' : C.outCount = n + n := hoc.trans hpow
  let C3 := (Finset.univ : Finset (Fin C.gates.length)).filter fun g =>
    (reachRightXOR C hwf n (C.gates[g.val]'g.isLt).lhs = false ∧
     reachRightXOR C hwf n (C.gates[g.val]'g.isLt).rhs = true) ∨
    (reachRightXOR C hwf n (C.gates[g.val]'g.isLt).lhs = true ∧
     reachRightXOR C hwf n (C.gates[g.val]'g.isLt).rhs = false)
  let leftVec (w : Nat) : Fin n → ZMod 2 := fun j =>
    C.wireVec w ⟨j.val, by have := j.isLt; omega⟩
  let c3Vec (g : Fin C.gates.length) : Fin n → ZMod 2 :=
    if reachRightXOR C hwf n (C.gates[g.val]'g.isLt).lhs = false then
      leftVec (C.gates[g.val]'g.isLt).lhs
    else leftVec (C.gates[g.val]'g.isLt).rhs
  let S : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) (c3Vec '' (C3 : Set (Fin C.gates.length)))
  have hmemS : ∀ w < 1 + C.varCount + C.gates.length,
      reachRightXOR C hwf n w = true → leftVec w ∈ S := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ihw =>
        intro hw hrR
        by_cases h0 : w = 0
        · subst h0; rw [reachRightXOR] at hrR; simp at hrR
        · by_cases hin : w < 1 + C.varCount
          · have hge : n ≤ w - 1 := by
              rw [reachRightXOR] at hrR; simpa [h0, hin] using hrR
            have hzero : leftVec w = 0 := by
              funext j
              let i₀ : Fin C.varCount := ⟨w - 1, by omega⟩
              have hw_eq : w = 1 + i₀.val := by dsimp only [i₀]; omega
              dsimp only [leftVec]
              rw [hw_eq, F2LinearCircuit.wireVec, F2LinearCircuit.evalWire_input]
              have hne : (⟨j.val, by have := j.isLt; omega⟩ : Fin C.varCount) ≠ i₀ := by
                intro h; have := congrArg Fin.val h; dsimp only [i₀] at this
                have := j.isLt; omega
              simp [Ne.symm hne]
            rw [hzero]; exact S.zero_mem
          · have hg' : w - (1 + C.varCount) < C.gates.length := by omega
            let g : Fin C.gates.length := ⟨w - (1 + C.varCount), hg'⟩
            have hw_eq : w = 1 + C.varCount + g.val := by dsimp only [g]; omega
            have hwfg := hwf.2 g.val hg'
            have hadd : leftVec w = leftVec (C.gates[g.val]'hg').lhs +
                leftVec (C.gates[g.val]'hg').rhs := by
              funext j; dsimp only [leftVec, Pi.add_apply]
              rw [hw_eq, wireVec_gate hwf hg']
            rw [reachRightXOR] at hrR
            simp only [h0, hin, ↓reduceIte, hg', ↓reduceDIte, Bool.or_eq_true] at hrR
            rw [hadd]
            cases hl : reachRightXOR C hwf n (C.gates[g.val]'hg').lhs <;>
              cases hr : reachRightXOR C hwf n (C.gates[g.val]'hg').rhs
            · dsimp only [g] at hl hr; rw [hl, hr] at hrR; simp at hrR
            · have hg3 : g ∈ C3 := by
                simp only [C3, Finset.mem_filter, Finset.mem_univ, true_and, hl, hr]; tauto
              have hcl : leftVec (C.gates[g.val]'hg').lhs = c3Vec g := by
                simp only [c3Vec, hl, ↓reduceIte]
              rw [hcl]
              exact S.add_mem (Submodule.subset_span ⟨g, hg3, rfl⟩)
                (ihw (C.gates[g.val]'hg').rhs (by omega) (by omega) hr)
            · have hg3 : g ∈ C3 := by
                simp only [C3, Finset.mem_filter, Finset.mem_univ, true_and, hl, hr]; tauto
              have hcr : leftVec (C.gates[g.val]'hg').rhs = c3Vec g := by
                simp only [c3Vec, hl, Bool.true_eq_false, ↓reduceIte]
              rw [hcr]
              exact S.add_mem (ihw (C.gates[g.val]'hg').lhs (by omega) (by omega) hl)
                (Submodule.subset_span ⟨g, hg3, rfl⟩)
            · exact S.add_mem (ihw (C.gates[g.val]'hg').lhs (by omega) (by omega) hl)
                (ihw (C.gates[g.val]'hg').rhs (by omega) (by omega) hr)
  -- For any `w` with `reachRightXOR w = false`, no right input contributes to `wireVec w`.
  have hnoR_vec : ∀ w < 1 + C.varCount + C.gates.length,
      reachRightXOR C hwf n w = false →
      ∀ r : Fin n, C.wireVec w ⟨n + r.val, by have := r.isLt; omega⟩ = 0 := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ihw =>
        intro hw hnf r
        by_cases h0 : w = 0
        · subst h0; exact F2LinearCircuit.evalWire_zero C _
        · by_cases hin : w < 1 + C.varCount
          · have hlt : w - 1 < n := by
              rw [reachRightXOR] at hnf; simpa [h0, hin] using hnf
            let i₀ : Fin C.varCount := ⟨w - 1, by omega⟩
            have hw_eq : w = 1 + i₀.val := by dsimp only [i₀]; omega
            rw [hw_eq, F2LinearCircuit.wireVec, F2LinearCircuit.evalWire_input]
            have hne : (⟨n + r.val, by have := r.isLt; omega⟩ : Fin C.varCount) ≠ i₀ := by
              intro h; have := congrArg Fin.val h; dsimp only [i₀] at this; omega
            simp [Ne.symm hne]
          · have hg' : w - (1 + C.varCount) < C.gates.length := by omega
            let g : Fin C.gates.length := ⟨w - (1 + C.varCount), hg'⟩
            have hw_eq : w = 1 + C.varCount + g.val := by dsimp only [g]; omega
            have hwfg := hwf.2 g.val hg'
            rw [reachRightXOR] at hnf
            simp only [h0, hin, ↓reduceIte, hg', ↓reduceDIte, Bool.or_eq_false_iff] at hnf
            rw [hw_eq, wireVec_gate hwf hg',
              ihw (C.gates[g.val]'hg').lhs (by omega) (by omega) hnf.1 r,
              ihw (C.gates[g.val]'hg').rhs (by omega) (by omega) hnf.2 r, add_zero]
  -- Each bottom output `n + a` satisfies `reachRightXOR = true` and its `leftVec` is row `a` of `S_n`.
  have hout_row : ∀ a : Fin n, (fun j : Fin n => sierpinskiZ2 t a j) ∈ S := by
    intro a
    let wa := C.outputs ⟨n + a.val, by have := a.isLt; omega⟩
    have hvec_eq : ∀ k : Fin (2 ^ (t + 1)),
        C.wireVec wa ⟨k.val, hvc.symm ▸ k.isLt⟩ =
          sierpinskiZ2 (t + 1) ⟨n + a.val, by have := a.isLt; omega⟩ k := by
      intro k
      have he := hceval (fun m => if m = k then 1 else 0) ⟨n + a.val, by have := a.isLt; omega⟩
      have hdot : (sierpinskiZ2 (t + 1)).mulVec (fun m => if m = k then 1 else 0)
            ⟨n + a.val, by have := a.isLt; omega⟩ =
          sierpinskiZ2 (t + 1) ⟨n + a.val, by have := a.isLt; omega⟩ k := by
        simp [Matrix.mulVec, dotProduct]
      rw [hdot] at he
      have hin : (fun m : Fin C.varCount => if (⟨m.val, hvc ▸ m.isLt⟩ : Fin (2 ^ (t + 1))) = k
          then (1 : ZMod 2) else 0) =
          (fun m : Fin C.varCount => if m = ⟨k.val, hvc.symm ▸ k.isLt⟩ then 1 else 0) := by
        funext m; simp [Fin.ext_iff]
      dsimp only [F2LinearCircuit.eval] at he
      rw [hin] at he; exact he
    have hwa_R : reachRightXOR C hwf n wa = true := by
      by_contra hnf
      have hf : reachRightXOR C hwf n wa = false := by
        cases h : reachRightXOR C hwf n wa <;> simp_all
      have h0 := hnoR_vec wa (hwf.1 _) hf a
      rw [hvec_eq ⟨n + a.val, by have := a.isLt; omega⟩] at h0
      simp only [sierpinskiZ2, sierpinskiMat, Matrix.of_apply, sierpinskiBool_self, ↓reduceIte] at h0
      exact one_ne_zero h0
    have hlv : leftVec wa = fun j : Fin n => sierpinskiZ2 t a j := by
      funext j
      dsimp only [leftVec]
      rw [hvec_eq ⟨j.val, by have := j.isLt; omega⟩]
      have ha : a.val < n := a.isLt
      have hj : j.val < n := j.isLt
      have hn_def : n = 2 ^ t := rfl
      have hbl := sierpinskiBool_succ_bl t a j (by omega) (by omega)
      have heq1 : (⟨2 ^ t + a.val, by omega⟩ : Fin (2 ^ (t + 1))) = ⟨n + a.val, by omega⟩ :=
        Fin.ext rfl
      rw [heq1] at hbl
      simp only [sierpinskiZ2, sierpinskiMat, Matrix.of_apply, hbl]
    rw [← hlv]
    exact hmemS wa (hwf.1 _) hwa_R
  -- Since `S_n` is invertible over `ZMod 2`, its rows span all of `Fin n → ZMod 2`.
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hdet : IsUnit (sierpinskiZ2 t).transpose.det := by
      rw [Matrix.det_transpose, sierpinskiMat_det_eq_one]; exact isUnit_one
    rcases (Matrix.isUnit_iff_isUnit_det (sierpinskiZ2 t).transpose).mpr hdet with ⟨u, hu⟩
    let c : Fin n → ZMod 2 := (↑u⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)).mulVec v
    have hv_eq : v = ∑ a : Fin n, c a • (fun j : Fin n => sierpinskiZ2 t a j) := by
      have hmul : (sierpinskiZ2 t).transpose.mulVec c = v := by
        dsimp only [c]; rw [Matrix.mulVec_mulVec, ← hu, u.mul_inv, Matrix.one_mulVec]
      funext j
      have hj := congrFun hmul j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hj ⊢
      rw [← hj]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hv_eq]
    exact S.sum_mem fun a _ => S.smul_mem (c a) (hout_row a)
  have hfin_top : Module.finrank (ZMod 2) S = n := by
    rw [hS_top, finrank_top, Module.finrank_pi_fintype]; simp [Module.finrank_self]
  have hfin_le : Module.finrank (ZMod 2) S ≤ C3.card := by
    have himg : (c3Vec '' (C3 : Set (Fin C.gates.length))) = ↑(C3.image c3Vec) := by
      ext x; simp
    have hS_eq : S = Submodule.span (ZMod 2) (↑(C3.image c3Vec) : Set (Fin n → ZMod 2)) := by
      dsimp only [S]; rw [himg]
    calc Module.finrank (ZMod 2) S
        = Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2) (↑(C3.image c3Vec) : Set (Fin n → ZMod 2))) :=
          congrArg (fun M : Submodule (ZMod 2) (Fin n → ZMod 2) => Module.finrank (ZMod 2) M) hS_eq
      _ ≤ (C3.image c3Vec).card := by
          have hcard : (↑(C3.image c3Vec) : Set (Fin n → ZMod 2)).toFinset.card =
              (C3.image c3Vec).card := by
            congr 1; ext x; simp
          rw [← hcard]
          exact finrank_span_le_card (↑(C3.image c3Vec) : Set (Fin n → ZMod 2))
      _ ≤ C3.card := Finset.card_image_le
  rw [hfin_top] at hfin_le
  exact hfin_le

/-! ## Section 5: Exact `Θ(log n)` `OR`-Circuit Complementation Gap (`Cor 3`) -/

/-- The `2^t × t` binary-incidence matrix `B_t` whose `(i, b)` entry is bit `b` of `i`. -/
def bitIncidenceZ2 (t : Nat) : Matrix (Fin (2 ^ t)) (Fin t) (ZMod 2) :=
  Matrix.of fun i b => if i.val.testBit b.val = true then 1 else 0

/-- Boolean matrix factorization `K_{2^t} = B_t ∨ B_tᵀ`. -/
theorem setInterBool_eq_boolOrMatMul (t : Nat) :
    setInterBool t = boolOrMatMul (z2MatToBool (bitIncidenceZ2 t))
      (z2MatToBool (bitIncidenceZ2 t).transpose) := by
  ext i j
  apply Bool.eq_iff_iff.mpr
  simp only [setInterBool, boolOrMatMul, z2MatToBool, bitIncidenceZ2, Matrix.of_apply,
    Matrix.transpose_apply, decide_eq_true_eq, z2ToBool_eq_true_iff]
  constructor
  · rintro ⟨b, hb, hi, hj⟩
    refine ⟨⟨b, hb⟩, ?_, ?_⟩ <;> simp [hi, hj]
  · rintro ⟨b, hi, hj⟩
    refine ⟨b.val, b.isLt, ?_, ?_⟩
    · cases h : i.val.testBit b.val <;> simp_all
    · cases h : j.val.testBit b.val <;> simp_all

/-- Constructive `O(n)` `OR`-circuit upper bound (`≤ 12 * 2^t`) for `K_{2^t}` (all `t ≥ 1`). -/
theorem bf13_setInter_or_ub {t : Nat} (ht : 1 ≤ t) :
    ∃ C : BF13ORCircuit, C.WellFormed ∧ C.size ≤ 12 * 2 ^ t ∧
      C.ComputesBoolMatrix (setInterBool t) := by
  let b := max 1 (t / 2)
  have hb : 1 ≤ b := le_max_left 1 _
  let q := (t + b - 1) / b
  have hq_le3 : q ≤ 3 := by
    dsimp only [q, b]
    by_cases ht4 : t < 4
    · interval_cases t <;> decide
    · have hb_eq : max 1 (t / 2) = t / 2 := max_eq_right (by omega)
      rw [hb_eq]
      have hnum : t + t / 2 - 1 < 4 * (t / 2) := by omega
      have hdiv : (t + t / 2 - 1) / (t / 2) < 4 := Nat.div_lt_of_lt_mul (by linarith)
      omega
  have hb2b_le : b * 2 ^ b ≤ 2 ^ t := by
    by_cases ht2 : t < 2
    · have ht1 : t = 1 := by omega
      subst ht1; decide
    · have hb_eq : b = t / 2 := max_eq_right (by omega)
      have hb_le_tb : b ≤ t - b := by omega
      have h1 : b ≤ 2 ^ b := le_of_lt Nat.lt_two_pow_self
      have h2 : 2 ^ b ≤ 2 ^ (t - b) := Nat.pow_le_pow_right (by decide) hb_le_tb
      calc b * 2 ^ b ≤ 2 ^ (t - b) * 2 ^ b := Nat.mul_le_mul_right _ (h1.trans h2)
        _ = 2 ^ (t - b + b) := (Nat.pow_add 2 (t - b) b).symm
        _ = 2 ^ t := by congr 1; omega
  have h2b_le : 2 ^ b ≤ 2 ^ t :=
    (Nat.le_mul_of_pos_left (2 ^ b) (by omega : 0 < b)).trans hb2b_le
  rcases bf13_lupanov_col_cf hb (bitIncidenceZ2 t) with ⟨C1, hwf1, hcf1, hsz1, hcomp1⟩
  rcases bf13_lupanov_row_cf hb (bitIncidenceZ2 t).transpose with ⟨C2, hwf2, hcf2, hsz2, hcomp2⟩
  have hO1 := bf13_prop1_or_le_cf hwf1 hcf1 hcomp1
  have hO2 := bf13_prop1_or_le_cf hwf2 hcf2 hcomp2
  rcases BF13ORCircuit.comp_computesBoolMatrix hO2.1 hO1.1 hO2.2.2 hO1.2.2 with
    ⟨C, hwfC, hszC, hcompC⟩
  refine ⟨C, hwfC, ?_, setInterBool_eq_boolOrMatMul t ▸ hcompC⟩
  rw [hszC, hO1.2.1, hO2.2.1]
  have h1 : C1.size ≤ 6 * 2 ^ t := by
    have ha : q * 2 ^ b ≤ 3 * 2 ^ t := Nat.mul_le_mul hq_le3 h2b_le
    have hc : 2 ^ t * q ≤ 3 * 2 ^ t := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hq_le3
    dsimp only [q] at ha hc; omega
  have h2 : C2.size ≤ 6 * 2 ^ t := by
    have ha : q * (2 ^ t + b * 2 ^ b) ≤ 3 * (2 ^ t + 2 ^ t) :=
      Nat.mul_le_mul hq_le3 (Nat.add_le_add_left hb2b_le _)
    dsimp only [q] at ha; omega
  omega

/-- Lower bound `2 ^ t - 1 ≤ C.size` for any `BF13ORCircuit` computing `setInterBool t` (`t ≥ 2`). -/
theorem bf13_setInter_or_lb {t : Nat} (ht : 2 ≤ t) (C : BF13ORCircuit)
    (hwf : C.WellFormed) (hcomp : C.ComputesBoolMatrix (setInterBool t)) :
    2 ^ t - 1 ≤ C.size := by
  rcases hcomp with ⟨hvc, hoc, hceval⟩
  have hsupp := (C.computesBoolMatrix_iff_wireSupp hwf hvc hoc (setInterBool t)).mp hceval
  let NZ := (Finset.univ : Finset (Fin (2 ^ t))).filter fun i => i.val ≠ 0
  have hNZ_card : NZ.card = 2 ^ t - 1 := by
    have h1 : NZ = Finset.univ.erase (⟨0, Nat.pow_pos (by decide)⟩ : Fin (2 ^ t)) := by
      ext i
      simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        ne_eq, Fin.ext_iff, and_true]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hout_ge : ∀ i ∈ NZ, 1 + C.varCount ≤ C.outputs ⟨i.val, hoc.symm ▸ i.isLt⟩ := by
    intro i hi
    have hne0 : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
    have hbit_ex : ∃ b < t, i.val.testBit b = true := by
      by_contra hno; push Not at hno
      have h0 : i.val = 0 := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.zero_testBit]
        by_cases hbt : b < t
        · cases h : i.val.testBit b <;> simp_all
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le i.isLt
            (Nat.pow_le_pow_right (by decide) (by omega)))
      exact hne0 h0
    rcases hbit_ex with ⟨b, hb, hib⟩
    let j1 : Fin (2 ^ t) := ⟨2 ^ b, Nat.pow_lt_pow_right (by decide) hb⟩
    let j2 : Fin (2 ^ t) := ⟨2 ^ t - 1, by have := Nat.pow_pos (a := 2) (n := t) (by decide); omega⟩
    have hj12 : j1 ≠ j2 := by
      intro heq
      have hv := congrArg Fin.val heq; dsimp only [j1, j2] at hv
      have hle : 2 ^ b ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hpos : 2 ≤ 2 ^ (t - 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ t - 1); simpa using this
      omega
    have hm1 : (⟨j1.val, hvc.symm ▸ j1.isLt⟩ : Fin C.varCount) ∈
        C.wireSupp (C.outputs ⟨i.val, hoc.symm ▸ i.isLt⟩) := by
      apply (hsupp i j1).mpr
      simp only [setInterBool, Matrix.of_apply, decide_eq_true_eq]
      exact ⟨b, hb, hib, by simp [j1]⟩
    have hm2 : (⟨j2.val, hvc.symm ▸ j2.isLt⟩ : Fin C.varCount) ∈
        C.wireSupp (C.outputs ⟨i.val, hoc.symm ▸ i.isLt⟩) := by
      apply (hsupp i j2).mpr
      simp only [setInterBool, Matrix.of_apply, decide_eq_true_eq]
      refine ⟨b, hb, hib, ?_⟩
      have hsub := testBit_sub_one_sub (t := t) (x := 0) (Nat.pow_pos (by decide)) hb
      simpa [j2] using hsub
    have hcard2 : 2 ≤ (C.wireSupp (C.outputs ⟨i.val, hoc.symm ▸ i.isLt⟩)).card := by
      let u1 : Fin C.varCount := ⟨j1.val, hvc.symm ▸ j1.isLt⟩
      let u2 : Fin C.varCount := ⟨j2.val, hvc.symm ▸ j2.isLt⟩
      have hu : u1 ≠ u2 := fun h => hj12 (Fin.ext (congrArg (fun x : Fin C.varCount => x.val) h))
      have hsub : ({u1, u2} : Finset (Fin C.varCount)) ⊆
          C.wireSupp (C.outputs ⟨i.val, hoc.symm ▸ i.isLt⟩) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      simpa [Finset.card_pair hu] using Finset.card_le_card hsub
    by_contra hlt
    have hw := Nat.lt_of_not_le hlt
    by_cases h0 : C.outputs ⟨i.val, hoc.symm ▸ i.isLt⟩ = 0
    · rw [h0, BF13ORCircuit.wireSupp_zero] at hcard2; simp at hcard2
    · let i₀ : Fin C.varCount := ⟨C.outputs ⟨i.val, hoc.symm ▸ i.isLt⟩ - 1, by omega⟩
      have heq : C.outputs ⟨i.val, hoc.symm ▸ i.isLt⟩ = 1 + i₀.val := by dsimp only [i₀]; omega
      rw [heq, BF13ORCircuit.wireSupp_input] at hcard2; simp at hcard2
  let f : NZ → Fin C.gates.length := fun i =>
    ⟨C.outputs ⟨i.1.val, hoc.symm ▸ i.1.isLt⟩ - (1 + C.varCount),
     by have := hwf.1 ⟨i.1.val, hoc.symm ▸ i.1.isLt⟩; have := hout_ge i.1 i.2; omega⟩
  have hf_inj : Function.Injective f := by
    intro a c h
    have hv := congrArg Fin.val h; dsimp only [f] at hv
    have ha := hout_ge a.1 a.2; have hc := hout_ge c.1 c.2
    have hout_eq : C.outputs ⟨a.1.val, hoc.symm ▸ a.1.isLt⟩ =
        C.outputs ⟨c.1.val, hoc.symm ▸ c.1.isLt⟩ := by omega
    apply Subtype.ext; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro b
    by_cases hbt : b < t
    · let eb : Fin (2 ^ t) := ⟨2 ^ b, Nat.pow_lt_pow_right (by decide) hbt⟩
      have hiff : setInterBool t a.1 eb = true ↔ setInterBool t c.1 eb = true := by
        rw [← hsupp a.1 eb, ← hsupp c.1 eb, hout_eq]
      have hsingle : ∀ x : Fin (2 ^ t), setInterBool t x eb = true ↔ x.val.testBit b = true := by
        intro x
        simp only [setInterBool, Matrix.of_apply, decide_eq_true_eq, eb, Nat.testBit_two_pow]
        constructor
        · rintro ⟨d, _, hxd, hbd⟩
          have hdeq : b = d := by simpa [Nat.testBit_two_pow] using hbd
          subst hdeq; exact hxd
        · intro hxb; exact ⟨b, hbt, hxb, by simp⟩
      rw [hsingle, hsingle] at hiff
      exact Bool.eq_iff_iff.mpr hiff
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.1.isLt
          (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le c.1.isLt
          (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, hNZ_card, Fintype.card_fin] at hle
  exact hle

/-- **BF13 Corollary 3 (Exact `Θ(log n)` `OR`-Circuit Complementation Gap):**
For every `t ≥ 2` (`n = 2 ^ t`):
1. Every `BF13ORCircuit` computing `S_n` requires `t * 2 ^ t ≤ 2 * C.size` (`C_∨(S_n) = (n/2) log₂ n`).
2. There exists a `BF13ORCircuit` computing the complement `S̄_n` of size `≤ 12 * 2 ^ t`.
3. Every `BF13ORCircuit` computing `S̄_n` requires at least `2 ^ t - 1` gates (`C_∨(S̄_n) = Θ(n)`).
Hence every `OR` circuit for `S_n` exceeds the optimal `OR` circuit for `S̄_n` by a `Θ(log n)`
factor (`t * C_ub ≤ 24 * C_lb`). -/
theorem bf13_cor3_or_complementation_gap {t : Nat} (ht : 2 ≤ t) :
    (∀ C : BF13ORCircuit, C.WellFormed → C.ComputesBoolMatrix (sierpinskiBool t) →
      t * 2 ^ t ≤ 2 * C.size) ∧
    (∃ C : BF13ORCircuit, C.WellFormed ∧ C.size ≤ 12 * 2 ^ t ∧
      C.ComputesBoolMatrix (sierpinskiComplementBool t)) ∧
    (∀ C : BF13ORCircuit, C.WellFormed → C.ComputesBoolMatrix (sierpinskiComplementBool t) →
      2 ^ t - 1 ≤ C.size) := by
  refine ⟨fun C hwf hc => bf13_thm11_sierpinski_or_lb t C hwf hc, ?_, ?_⟩
  · rcases bf13_setInter_or_ub (by omega : 1 ≤ t) with ⟨C, hwf, hsz, hvc, hoc, heval⟩
    let Crev : BF13ORCircuit :=
      { varCount := C.varCount
        outCount := C.outCount
        gates := C.gates
        outputs := fun o => C.outputs ⟨(Fin.rev (⟨o.val, hoc ▸ o.isLt⟩ : Fin (2 ^ t))).val,
          by have hlt := (Fin.rev (⟨o.val, hoc ▸ o.isLt⟩ : Fin (2 ^ t))).isLt; omega⟩ }
    have hwfRev : Crev.WellFormed := ⟨fun o => hwf.1 _, hwf.2⟩
    have hsupp := (C.computesBoolMatrix_iff_wireSupp hwf hvc hoc (setInterBool t)).mp heval
    refine ⟨Crev, hwfRev, hsz, hvc, hoc,
      (Crev.computesBoolMatrix_iff_wireSupp hwfRev hvc hoc (sierpinskiComplementBool t)).mpr
        fun o i => ?_⟩
    rw [sierpinskiComplementBool_eq_setInter_rev]
    exact hsupp (Fin.rev o) i
  · intro C hwf ⟨hvc, hoc, heval⟩
    let Crev : BF13ORCircuit :=
      { varCount := C.varCount
        outCount := C.outCount
        gates := C.gates
        outputs := fun o => C.outputs ⟨(Fin.rev (⟨o.val, hoc ▸ o.isLt⟩ : Fin (2 ^ t))).val,
          by have hlt := (Fin.rev (⟨o.val, hoc ▸ o.isLt⟩ : Fin (2 ^ t))).isLt; omega⟩ }
    have hwfRev : Crev.WellFormed := ⟨fun o => hwf.1 _, hwf.2⟩
    have hsupp := (C.computesBoolMatrix_iff_wireSupp hwf hvc hoc (sierpinskiComplementBool t)).mp heval
    have hcompK : Crev.ComputesBoolMatrix (setInterBool t) :=
      ⟨hvc, hoc,
        (Crev.computesBoolMatrix_iff_wireSupp hwfRev hvc hoc (setInterBool t)).mpr fun o i => by
          have h1 := hsupp (Fin.rev o) i
          rw [sierpinskiComplementBool_eq_setInter_rev, Fin.rev_rev] at h1
          exact h1⟩
    exact bf13_setInter_or_lb ht Crev hwfRev hcompK

end PNP.BF13SierpinskiExactLowerBoundTheorem

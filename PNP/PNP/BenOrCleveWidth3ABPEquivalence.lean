/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import PNP.BenOrCleveFormulaToSL3Compiler

/-!
# Width-3 ABPs, Three-Register Programs, and Log-Depth Formulas Coincide

This module proves the converse of the Ben-Or–Cleve compiler and the resulting equivalence,
together with a sharpness result for two registers.

1. **Converse by balanced matrix products (`iterated_mat3_to_log_depth_formula`,
   `threeRegSLP_to_balanced_formula`).** A product of `T` layers of `3 × 3` matrices whose entries
   are constants, variables, or negated variables is computed, entry by entry, by algebraic
   formulas of depth at most `1 + 3 ⌈log₂ T⌉` and size below `3 · 7 ^ ⌈log₂ T⌉ ≤ 3 (2T + 1)³`.
   The proof multiplies the layers along a complete binary tree of height `⌈log₂ T⌉` (padding
   with identity layers); each `3 × 3` product adds three levels of depth. Only associativity is
   used, so the result holds over every ring. Consequently every value computed by a
   three-register program or a width-3 ABP of length `T` has an `O(log T)`-depth,
   `T^{O(1)}`-size formula.

2. **Equivalence (`ben_or_cleve_vf_eq_threeRegSLP_eq_width3ABP`).** For a family
   `f : ℕ → (ι → R) → R` over any ring, the following are equivalent:
   * `f` has formulas of size `(N + 2)^{O(1)}` and depth `O(log N)`;
   * `f` has three-register programs of length `(N + 2)^{O(1)}` that leave `f N x` in register
     `2` when started from `(1, 0, 0)`;
   * `f` has width-3 ABPs of length `(N + 2)^{O(1)}` whose `(2, 0)` entry is `f N x`.

3. **Two registers do not suffice (`two_register_vs_three_register_separation`).** Over `𝔽₂`,
   every program on two registers that cleanly computes an offset `f` (adding `f(x) · r_j` to
   `r_i` and restoring the other register) computes an *affine* function: `f(x)` equals the sum
   of the instruction coefficients at `x` (`twoReg_offset_eq_coefSum`). The proof uses the sign
   character of `SL_2(𝔽₂) ≅ S_3`: each transvection with coefficient `e` has sign `e`. Affine
   functions have vanishing second differences, so no two-register program cleanly computes
   `x_u x_v` or `x_0 x_1 + x_2 x_3`, while the three-register commutator computes `x_u x_v`
   with four instructions over every ring. Conversely, two registers cleanly compute every sum
   of constants and signed variables over every ring (`twoReg_computes_coefSum`).

## Scope

The two-register impossibility concerns *clean* computation (`ComputesOffset`), the notion used
by Ben-Or and Cleve, over `𝔽₂`. It says nothing about two-register programs that may leave
garbage in the other register, nor about width-2 ABPs with general affine edge labels (studied
by Allender and Wang, 2016). The equivalence is stated for log-depth formulas of polynomial
size; turning arbitrary polynomial-size formulas into log-depth ones (Brent's theorem) is not
formalized here.
-/

namespace PNP.BenOrCleveWidth3ABPEquivalence

open Matrix PNP.BenOrCleveThreeRegister PNP.BenOrCleveFormulaToSL3Compiler

variable {R : Type*} {ι : Type*}

/-! ### 1. Matrices of formulas -/

/-- A `3 × 3` matrix of algebraic formulas. -/
abbrev FMat (R : Type*) (ι : Type*) : Type _ := Fin 3 → Fin 3 → AlgFormula R ι

namespace FMat

/-- Entrywise evaluation of a formula matrix. -/
def eval [Ring R] (A : FMat R ι) (x : ι → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun a b => (A a b).eval x

/-- Formula matrix of a product: entry `(a, b)` is `(A a 0 · B 0 b + A a 1 · B 1 b) + A a 2 · B 2 b`.
-/
def mul (A B : FMat R ι) : FMat R ι := fun a b =>
  .add (.add (.mul (A a 0) (B 0 b)) (.mul (A a 1) (B 1 b))) (.mul (A a 2) (B 2 b))

/-- The identity formula matrix. -/
def one [Ring R] : FMat R ι := fun a b => if a = b then .const 1 else .const 0

/-- Evaluation turns `FMat.mul` into matrix multiplication. -/
theorem eval_mul [Ring R] (A B : FMat R ι) (x : ι → R) :
    (A.mul B).eval x = A.eval x * B.eval x := by
  ext a b
  simp [eval, mul, AlgFormula.eval, Matrix.mul_apply, Fin.sum_univ_three]

/-- The identity formula matrix evaluates to the identity matrix. -/
theorem eval_one [Ring R] (x : ι → R) : (one : FMat R ι).eval x = 1 := by
  ext a b
  by_cases h : a = b <;> simp [eval, one, h, AlgFormula.eval, Matrix.one_apply]

/-- `Bounded D S A`: every entry of `A` has depth at most `D` and `size + 1 ≤ S`. -/
def Bounded (D S : ℕ) (A : FMat R ι) : Prop :=
  ∀ a b, (A a b).depth ≤ D ∧ (A a b).size + 1 ≤ S

/-- Multiplying two bounded formula matrices adds `3` to the depth and multiplies the size
bound by `7`. -/
theorem Bounded.mul {D S : ℕ} {A B : FMat R ι} (hA : Bounded D S A) (hB : Bounded D S B) :
    Bounded (D + 3) (7 * S) (A.mul B) := by
  intro a b
  obtain ⟨d0, s0⟩ := hA a 0
  obtain ⟨d1, s1⟩ := hA a 1
  obtain ⟨d2, s2⟩ := hA a 2
  obtain ⟨e0, t0⟩ := hB 0 b
  obtain ⟨e1, t1⟩ := hB 1 b
  obtain ⟨e2, t2⟩ := hB 2 b
  simp only [FMat.mul, AlgFormula.depth, AlgFormula.size]
  constructor <;> omega

/-- The identity matrix has entries of depth `0` and size `1`. -/
theorem bounded_one [Ring R] : Bounded 1 3 (one : FMat R ι) := by
  intro a b
  by_cases h : a = b <;> simp [one, h, AlgFormula.depth, AlgFormula.size]

end FMat

/-- An edge label as a formula: `x_k`, `c`, or `-x_k`. -/
def coefToFormula : Coef R ι → AlgFormula R ι
  | .const c => .const c
  | .var k => .var k
  | .negVar k => .neg (.var k)

/-- The formula of an edge label evaluates to the label's value. -/
theorem eval_coefToFormula [Ring R] (c : Coef R ι) (x : ι → R) :
    (coefToFormula c).eval x = c.eval x := by
  cases c <;> rfl

/-- The formula matrix of an ABP layer. -/
def layerF (L : Matrix (Fin 3) (Fin 3) (Coef R ι)) : FMat R ι := fun a b => coefToFormula (L a b)

/-- Evaluating the formula matrix of a layer evaluates the layer. -/
theorem eval_layerF [Ring R] (L : Matrix (Fin 3) (Fin 3) (Coef R ι)) (x : ι → R) :
    (layerF L).eval x = L.map (Coef.eval x) := by
  ext a b
  simp [FMat.eval, layerF, eval_coefToFormula]

/-- Layer formulas have depth at most `1` and size at most `2`. -/
theorem bounded_layerF (L : Matrix (Fin 3) (Fin 3) (Coef R ι)) : FMat.Bounded 1 3 (layerF L) := by
  intro a b
  simp only [layerF]
  cases L a b <;> simp [coefToFormula, AlgFormula.depth, AlgFormula.size]

/-! ### 2. Balanced products -/

/-- Balanced product of the `2 ^ h` formula matrices `f 0, …, f (2 ^ h - 1)`, later indices on
the left, along a complete binary tree of height `h`. -/
def treeProd : ℕ → (ℕ → FMat R ι) → FMat R ι
  | 0, f => f 0
  | h + 1, f => (treeProd h (fun i => f (i + 2 ^ h))).mul (treeProd h f)

/-- The balanced product of bounded matrices has depth bound `D + 3 h` and size bound
`S · 7 ^ h`. -/
theorem bounded_treeProd {D S : ℕ} : ∀ (h : ℕ) (f : ℕ → FMat R ι),
    (∀ i, FMat.Bounded D S (f i)) → FMat.Bounded (D + 3 * h) (S * 7 ^ h) (treeProd h f)
  | 0, f, hf => by simpa [treeProd] using hf 0
  | h + 1, f, hf => by
      have h1 := bounded_treeProd h (fun i => f (i + 2 ^ h)) (fun i => hf _)
      have h2 := bounded_treeProd h f hf
      have := h1.mul h2
      rw [show D + 3 * (h + 1) = D + 3 * h + 3 by ring, show S * 7 ^ (h + 1) = 7 * (S * 7 ^ h) by
        ring]
      exact this

/-- Ordered product `g (m - 1) * ⋯ * g 1 * g 0` of the first `m` matrices of a sequence. -/
def prodSeg [Ring R] (g : ℕ → Matrix (Fin 3) (Fin 3) R) : ℕ → Matrix (Fin 3) (Fin 3) R
  | 0 => 1
  | m + 1 => g m * prodSeg g m

/-- Splitting an ordered product into two consecutive blocks. -/
theorem prodSeg_add [Ring R] (g : ℕ → Matrix (Fin 3) (Fin 3) R) (a : ℕ) :
    ∀ b, prodSeg g (a + b) = prodSeg (fun i => g (i + a)) b * prodSeg g a
  | 0 => by simp [prodSeg]
  | b + 1 => by
      rw [← Nat.add_assoc, prodSeg, prodSeg_add g a b, prodSeg, Matrix.mul_assoc,
        Nat.add_comm a b]

/-- Trailing identity factors do not change an ordered product. -/
theorem prodSeg_stable [Ring R] (g : ℕ → Matrix (Fin 3) (Fin 3) R) (T : ℕ)
    (hg : ∀ i, T ≤ i → g i = 1) : ∀ m, T ≤ m → prodSeg g m = prodSeg g T
  | 0, hm => by rw [Nat.le_zero.mp hm]
  | m + 1, hm => by
      rcases Nat.eq_or_lt_of_le hm with h | h
      · rw [h]
      · rw [prodSeg, hg m (by omega), Matrix.one_mul, prodSeg_stable g T hg m (by omega)]

/-- The balanced product evaluates to the ordered product of the first `2 ^ h` factors. -/
theorem eval_treeProd [Ring R] (x : ι → R) : ∀ (h : ℕ) (f : ℕ → FMat R ι),
    (treeProd h f).eval x = prodSeg (fun i => (f i).eval x) (2 ^ h)
  | 0, f => by simp [treeProd, prodSeg]
  | h + 1, f => by
      rw [treeProd, FMat.eval_mul, eval_treeProd x h, eval_treeProd x h, pow_succ, Nat.mul_two,
        prodSeg_add]

/-- The sequence of layer formula matrices of an ABP, padded with identity matrices. -/
def seqOf [Ring R] (A : Width3ABP R ι) (i : ℕ) : FMat R ι :=
  match A[i]? with
  | some L => layerF L
  | none => FMat.one

/-- Every padded layer matrix is bounded by `(1, 3)`. -/
theorem bounded_seqOf [Ring R] (A : Width3ABP R ι) (i : ℕ) : FMat.Bounded 1 3 (seqOf A i) := by
  unfold seqOf
  split
  · exact bounded_layerF _
  · exact FMat.bounded_one

/-- The ABP matrix is the ordered product of its padded layer sequence. -/
theorem abpMatrix_eq_prodSeg [Ring R] (A : Width3ABP R ι) (x : ι → R) :
    abpMatrix A x = prodSeg (fun i => (seqOf A i).eval x) A.length := by
  induction A with
  | nil => rfl
  | cons L A ih =>
      rw [List.length_cons, Nat.add_comm, prodSeg_add, abpMatrix, ih]
      congr 1
      simp [prodSeg, seqOf, eval_layerF]

/-- `2 ^ ⌈log₂ T⌉ ≤ 2 T + 1`. -/
theorem two_pow_clog_le (T : ℕ) : 2 ^ Nat.clog 2 T ≤ 2 * T + 1 := by
  rcases Nat.lt_or_ge T 2 with hT | hT
  · rw [Nat.clog_of_right_le_one (by omega)]; omega
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := T) (by omega)
    have h2 := Nat.clog_pos (b := 2) (by norm_num) (n := T) (by omega)
    have h3 : Nat.clog 2 T = (Nat.clog 2 T).pred + 1 := (Nat.succ_pred_eq_of_pos h2).symm
    rw [h3, pow_succ]
    omega

/-- **Iterated `3 × 3` products have log-depth formulas
(`iterated_mat3_to_log_depth_formula`).** For every width-3 ABP `A` with `T` layers over any
ring there is a matrix of formulas computing `abpMatrix A` whose entries have depth at most
`1 + 3 ⌈log₂ T⌉` and `size + 1 ≤ 3 · 7 ^ ⌈log₂ T⌉ ≤ 3 (2T + 1)³`. -/
theorem iterated_mat3_to_log_depth_formula [Ring R] (A : Width3ABP R ι) :
    ∃ M : FMat R ι, (∀ x, M.eval x = abpMatrix A x) ∧
      ∀ a b, (M a b).depth ≤ 1 + 3 * Nat.clog 2 A.length ∧
        (M a b).size + 1 ≤ 3 * 7 ^ Nat.clog 2 A.length ∧
        (M a b).size + 1 ≤ 3 * (2 * A.length + 1) ^ 3 := by
  refine ⟨treeProd (Nat.clog 2 A.length) (seqOf A), fun x => ?_, fun a b => ?_⟩
  · rw [eval_treeProd, abpMatrix_eq_prodSeg]
    apply prodSeg_stable
    · intro i hi
      simp [seqOf, List.getElem?_eq_none hi, FMat.eval_one]
    · exact Nat.le_pow_clog (by norm_num) _
  · obtain ⟨hd, hs⟩ := bounded_treeProd (Nat.clog 2 A.length) (seqOf A) (bounded_seqOf A) a b
    refine ⟨hd, hs, hs.trans ?_⟩
    have h7 : 7 ^ Nat.clog 2 A.length ≤ (2 ^ Nat.clog 2 A.length) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) _
    have h2 := Nat.pow_le_pow_left (two_pow_clog_le A.length) 3
    omega

/-- Reading register `i` after starting from the basis state `e_j` gives entry `(i, j)`. -/
theorem mulVec_single_one_apply [Ring R] (M : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    (M *ᵥ Pi.single j 1) i = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **Three-register programs have balanced formulas (`threeRegSLP_to_balanced_formula`).** For
every three-register program `P` of length `T` over any ring and registers `i, j`, there is a
formula of depth at most `1 + 3 ⌈log₂ T⌉` and `size + 1 ≤ 3 (2T + 1)³` whose value at `x` is
register `i` after running `P` from the basis state `e_j`. -/
theorem threeRegSLP_to_balanced_formula [Ring R] (P : ThreeRegSLP R ι) (i j : Fin 3) :
    ∃ F : AlgFormula R ι, F.depth ≤ 1 + 3 * Nat.clog 2 P.length ∧
      F.size + 1 ≤ 3 * (2 * P.length + 1) ^ 3 ∧
      ∀ x, F.eval x = exec P x (Pi.single j 1) i := by
  obtain ⟨M, hM, hb⟩ := iterated_mat3_to_log_depth_formula (slpToABP P)
  rw [length_slpToABP] at hb
  obtain ⟨hd, -, hs⟩ := hb i j
  refine ⟨M i j, hd, hs, fun x => ?_⟩
  have := congrFun (congrFun (hM x) i) j
  rw [exec_eq_slpMatrix_mulVec, mulVec_single_one_apply, ← abpMatrix_slpToABP, ← this]
  rfl

/-- **Clean offsets have balanced formulas.** If a three-register program of length `T` cleanly
computes the offset `f` on registers `i ≠ j`, then `f` has a formula of depth at most
`1 + 3 ⌈log₂ T⌉` and size below `3 (2T + 1)³`. -/
theorem computesOffset_to_balanced_formula [Ring R] {P : ThreeRegSLP R ι} {i j : Fin 3}
    (hij : i ≠ j) {f : (ι → R) → R} (hP : ComputesOffset P i j f) :
    ∃ F : AlgFormula R ι, F.depth ≤ 1 + 3 * Nat.clog 2 P.length ∧
      F.size + 1 ≤ 3 * (2 * P.length + 1) ^ 3 ∧ ∀ x, F.eval x = f x := by
  obtain ⟨F, hd, hs, hF⟩ := threeRegSLP_to_balanced_formula P i j
  refine ⟨F, hd, hs, fun x => ?_⟩
  rw [hF, hP]
  simp [hij]

/-! ### 3. The equivalence -/

/-- The logarithmic scale `⌊log₂ (N + 2)⌋ ≥ 1` used for families indexed by `N`. -/
def lg (N : ℕ) : ℕ := Nat.log 2 (N + 2)

/-- `2 ^ lg N ≤ N + 2`. -/
theorem pow_lg_le (N : ℕ) : 2 ^ lg N ≤ N + 2 := Nat.pow_log_le_self 2 (by omega)

/-- `N + 2 < 2 ^ (lg N + 1)`. -/
theorem lt_pow_lg (N : ℕ) : N + 2 < 2 ^ (lg N + 1) := Nat.lt_pow_succ_log_self (by norm_num) _

/-- A family has formulas of polynomial size and logarithmic depth (the class `VF`). -/
def HasPolySizeLogDepthFormulas [Ring R] (f : ℕ → (ι → R) → R) : Prop :=
  ∃ c : ℕ, ∀ N, ∃ F : AlgFormula R ι, F.depth ≤ c * (lg N + 1) ∧ F.size ≤ (N + 2) ^ c ∧
    ∀ x, F.eval x = f N x

/-- A family has polynomial-length three-register programs that, started from `(1, 0, 0)`,
leave `f N x` in register `2`. -/
def HasPolyLengthThreeRegSLP [Ring R] (f : ℕ → (ι → R) → R) : Prop :=
  ∃ c : ℕ, ∀ N, ∃ P : ThreeRegSLP R ι, P.length ≤ (N + 2) ^ c ∧
    ∀ x, exec P x (Pi.single 0 1) 2 = f N x

/-- A family has polynomial-length width-3 ABPs whose `(2, 0)` entry is `f N x`. -/
def HasPolyLengthWidth3ABP [Ring R] (f : ℕ → (ι → R) → R) : Prop :=
  ∃ c : ℕ, ∀ N, ∃ A : Width3ABP R ι, A.length ≤ (N + 2) ^ c ∧ ∀ x, abpMatrix A x 2 0 = f N x

/-- `4 ^ (c (lg N + 1)) ≤ (N + 2) ^ (4 c)`. -/
theorem four_pow_le (c N : ℕ) : 4 ^ (c * (lg N + 1)) ≤ (N + 2) ^ (4 * c) := by
  have h1 : 4 ^ (lg N + 1) ≤ (N + 2) ^ 4 := by
    have hp := pow_lg_le N
    have hsq : (2 ^ lg N) ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left hp 2
    have h4 : 4 ≤ (N + 2) ^ 2 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 4 ^ (lg N + 1) = 4 * (2 ^ lg N) ^ 2 := by
          rw [pow_succ, ← pow_mul, mul_comm (lg N) 2, pow_mul]; norm_num; ring
      _ ≤ (N + 2) ^ 2 * (N + 2) ^ 2 := Nat.mul_le_mul h4 hsq
      _ = (N + 2) ^ 4 := by ring
  calc 4 ^ (c * (lg N + 1)) = (4 ^ (lg N + 1)) ^ c := by rw [mul_comm, pow_mul]
    _ ≤ ((N + 2) ^ 4) ^ c := Nat.pow_le_pow_left h1 c
    _ = (N + 2) ^ (4 * c) := by rw [← pow_mul]

/-- If `T ≤ (N + 2) ^ c` then `⌈log₂ T⌉ ≤ c (lg N + 1)`. -/
theorem clog_le_of_le_poly {T c N : ℕ} (hT : T ≤ (N + 2) ^ c) :
    Nat.clog 2 T ≤ c * (lg N + 1) := by
  apply Nat.clog_le_of_le_pow
  calc T ≤ (N + 2) ^ c := hT
    _ ≤ (2 ^ (lg N + 1)) ^ c := Nat.pow_le_pow_left (lt_pow_lg N).le c
    _ = 2 ^ (c * (lg N + 1)) := by rw [← pow_mul, mul_comm]

/-- Converting a polynomial-length ABP into a formula: the size bound in terms of `N`. -/
theorem size_bound_of_le_poly {T c N s : ℕ} (hT : T ≤ (N + 2) ^ c)
    (hs : s + 1 ≤ 3 * 7 ^ Nat.clog 2 T) : s ≤ (N + 2) ^ (6 * c + 2) := by
  have hh := clog_le_of_le_poly hT
  have h7 : 7 ^ Nat.clog 2 T ≤ 8 ^ (c * (lg N + 1)) :=
    (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) hh)
  have h8 : 8 ^ (c * (lg N + 1)) ≤ (N + 2) ^ (6 * c) := by
    have hb : 2 ^ (lg N + 1) ≤ (N + 2) ^ 2 := by
      have := pow_lg_le N
      rw [pow_succ]; nlinarith
    calc 8 ^ (c * (lg N + 1)) = ((2 ^ (lg N + 1)) ^ 3) ^ c := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 1
          ring
      _ ≤ (((N + 2) ^ 2) ^ 3) ^ c := Nat.pow_le_pow_left (Nat.pow_le_pow_left hb 3) c
      _ = (N + 2) ^ (6 * c) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
  have h4 : 3 ≤ (N + 2) ^ 2 :=
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc s ≤ 3 * (N + 2) ^ (6 * c) := by omega
    _ ≤ (N + 2) ^ 2 * (N + 2) ^ (6 * c) := Nat.mul_le_mul_right _ h4
    _ = (N + 2) ^ (6 * c + 2) := by ring

/-- Formulas to programs: log-depth formulas give polynomial-length three-register programs. -/
theorem threeRegSLP_of_formulas [Ring R] {f : ℕ → (ι → R) → R}
    (h : HasPolySizeLogDepthFormulas f) : HasPolyLengthThreeRegSLP f := by
  obtain ⟨c, hc⟩ := h
  refine ⟨4 * c, fun N => ?_⟩
  obtain ⟨F, hd, -, hF⟩ := hc N
  refine ⟨compile F 2 0 two_ne_zero_fin3 true, ?_, fun x => ?_⟩
  · calc (compile F 2 0 two_ne_zero_fin3 true).length ≤ 4 ^ F.depth :=
          compileFormula_length_le_four_pow_depth F 2 0 _ true
      _ ≤ 4 ^ (c * (lg N + 1)) := Nat.pow_le_pow_right (by norm_num) hd
      _ ≤ (N + 2) ^ (4 * c) := four_pow_le c N
  · rw [(exec_compile_initial_apply F x).2.2, hF]

/-- Programs to ABPs: one layer per instruction. -/
theorem width3ABP_of_threeRegSLP [Ring R] {f : ℕ → (ι → R) → R}
    (h : HasPolyLengthThreeRegSLP f) : HasPolyLengthWidth3ABP f := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun N => ?_⟩
  obtain ⟨P, hlen, hP⟩ := hc N
  refine ⟨slpToABP P, by rw [length_slpToABP]; exact hlen, fun x => ?_⟩
  rw [abpMatrix_slpToABP, ← hP x, exec_eq_slpMatrix_mulVec, mulVec_single_one_apply]

/-- ABPs to formulas: balanced products give polynomial-size log-depth formulas. -/
theorem formulas_of_width3ABP [Ring R] {f : ℕ → (ι → R) → R}
    (h : HasPolyLengthWidth3ABP f) : HasPolySizeLogDepthFormulas f := by
  obtain ⟨c, hc⟩ := h
  refine ⟨6 * c + 2, fun N => ?_⟩
  obtain ⟨A, hlen, hA⟩ := hc N
  obtain ⟨M, hM, hb⟩ := iterated_mat3_to_log_depth_formula A
  obtain ⟨hd, hs, -⟩ := hb 2 0
  refine ⟨M 2 0, ?_, size_bound_of_le_poly hlen hs, fun x => ?_⟩
  · have := clog_le_of_le_poly hlen
    nlinarith
  · rw [← hA, ← hM]; rfl

/-- **Ben-Or–Cleve equivalence (`ben_or_cleve_vf_eq_threeRegSLP_eq_width3ABP`).** Over any ring,
a family has polynomial-size log-depth formulas iff it has polynomial-length three-register
programs iff it has polynomial-length width-3 ABPs. -/
theorem ben_or_cleve_vf_eq_threeRegSLP_eq_width3ABP [Ring R] (f : ℕ → (ι → R) → R) :
    (HasPolySizeLogDepthFormulas f ↔ HasPolyLengthThreeRegSLP f) ∧
      (HasPolyLengthThreeRegSLP f ↔ HasPolyLengthWidth3ABP f) :=
  ⟨⟨threeRegSLP_of_formulas, fun h => formulas_of_width3ABP (width3ABP_of_threeRegSLP h)⟩,
    ⟨width3ABP_of_threeRegSLP, fun h => threeRegSLP_of_formulas (formulas_of_width3ABP h)⟩⟩

/-! ### 4. Two registers over `𝔽₂` compute only affine offsets -/

/-- Determinant of a `2 × 2` matrix over `𝔽₂`, written out. -/
def det2 (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) : ZMod 2 := M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- The sign character of `SL_2(𝔽₂) ≅ S_3`, written as a polynomial in the entries: `0` on the
identity and the two elements of order `3`, `1` on the three elements of order `2`. -/
def sgn2 (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) : ZMod 2 :=
  M 0 1 + M 1 0 + (1 + M 0 0) * (1 + M 1 1)

/-- Right multiplication by `tv 0 1 e` on a determinant-one matrix keeps determinant one and adds
`e` to the sign. -/
theorem key01 : ∀ a b c d e : ZMod 2, a * d - b * c = 1 →
    a * (c * e + d) - (a * e + b) * c = 1 ∧
      (a * e + b) + c + (1 + a) * (1 + (c * e + d)) = b + c + (1 + a) * (1 + d) + e := by
  decide

/-- Right multiplication by `tv 1 0 e` on a determinant-one matrix keeps determinant one and adds
`e` to the sign. -/
theorem key10 : ∀ a b c d e : ZMod 2, a * d - b * c = 1 →
    (a + b * e) * d - b * (c + d * e) = 1 ∧
      b + (c + d * e) + (1 + (a + b * e)) * (1 + d) = b + c + (1 + a) * (1 + d) + e := by
  decide

/-- Entries of `M * tv 0 1 e`. -/
theorem mul_tv01 (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) (e : ZMod 2) :
    (M * tv (0 : Fin 2) 1 e) 0 0 = M 0 0 ∧ (M * tv (0 : Fin 2) 1 e) 0 1 = M 0 0 * e + M 0 1 ∧
      (M * tv (0 : Fin 2) 1 e) 1 0 = M 1 0 ∧
      (M * tv (0 : Fin 2) 1 e) 1 1 = M 1 0 * e + M 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, tv_apply]

/-- Entries of `M * tv 1 0 e`. -/
theorem mul_tv10 (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) (e : ZMod 2) :
    (M * tv (1 : Fin 2) 0 e) 0 0 = M 0 0 + M 0 1 * e ∧ (M * tv (1 : Fin 2) 0 e) 0 1 = M 0 1 ∧
      (M * tv (1 : Fin 2) 0 e) 1 0 = M 1 0 + M 1 1 * e ∧ (M * tv (1 : Fin 2) 0 e) 1 1 = M 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, tv_apply]

/-- Sum of the instruction coefficients of a program at the input `x`. -/
def coefSum {w : ℕ} (P : SLP (ZMod 2) ι w) (x : ι → ZMod 2) : ZMod 2 :=
  (P.map fun I => I.coef.eval x).sum

/-- **Sign invariant.** Every two-register program over `𝔽₂` has a determinant-one matrix whose
sign is the sum of the instruction coefficients. -/
theorem twoReg_det_sgn (P : TwoRegSLP (ZMod 2) ι) (x : ι → ZMod 2) :
    det2 (slpMatrix P x) = 1 ∧ sgn2 (slpMatrix P x) = coefSum P x := by
  induction P with
  | nil =>
      simp only [slpMatrix_nil, det2, sgn2, coefSum, List.map_nil, List.sum_nil]
      decide
  | cons I P ih =>
      obtain ⟨hdet, hsgn⟩ := ih
      rcases I with ⟨d, s, hne, c⟩
      simp only [slpMatrix_cons, instrMatrix, coefSum, List.map_cons, List.sum_cons] at *
      fin_cases d <;> fin_cases s
      · exact absurd rfl hne
      · obtain ⟨h00, h01, h10, h11⟩ := mul_tv01 (slpMatrix P x) (c.eval x)
        obtain ⟨k1, k2⟩ := key01 _ _ _ _ (c.eval x) hdet
        simp only [det2, sgn2, Fin.zero_eta, Fin.mk_one] at *
        rw [h00, h01, h10, h11]
        refine ⟨k1, ?_⟩
        rw [k2, hsgn, add_comm]
      · obtain ⟨h00, h01, h10, h11⟩ := mul_tv10 (slpMatrix P x) (c.eval x)
        obtain ⟨k1, k2⟩ := key10 _ _ _ _ (c.eval x) hdet
        simp only [det2, sgn2, Fin.zero_eta, Fin.mk_one] at *
        rw [h00, h01, h10, h11]
        refine ⟨k1, ?_⟩
        rw [k2, hsgn, add_comm]
      · exact absurd rfl hne

/-- The sign of a transvection on two registers is its coefficient. -/
theorem sgn2_tv : ∀ (i j : Fin 2), i ≠ j → ∀ e : ZMod 2, sgn2 (tv i j e) = e := by
  intro i j hij e
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [sgn2, tv_apply]; revert e; decide
  · simp only [sgn2, tv_apply]; revert e; decide
  · exact absurd rfl hij

/-- **Two registers compute only affine offsets over `𝔽₂` (`twoReg_offset_eq_coefSum`).** If a
two-register program cleanly computes the offset `f` on registers `i ≠ j`, then `f x` is the sum
of the instruction coefficients at `x`, an affine function of `x`. -/
theorem twoReg_offset_eq_coefSum {P : TwoRegSLP (ZMod 2) ι} {i j : Fin 2} (hij : i ≠ j)
    {f : (ι → ZMod 2) → ZMod 2} (hP : ComputesOffset P i j f) (x : ι → ZMod 2) :
    f x = coefSum P x := by
  have hm := (computesOffset_iff_slpMatrix P i j f).mp hP x
  rw [← (twoReg_det_sgn P x).2, hm, sgn2_tv i j hij]

/-- The four corners of the square spanned by the variables `u` and `v`: `x_u = a`, `x_v = b`,
and all other variables `0`. -/
def corner [DecidableEq ι] (u v : ι) (a b : ZMod 2) : ι → ZMod 2 :=
  fun k => if k = u then a else if k = v then b else 0

/-- The second difference `f(0,0) + f(1,0) + f(0,1) + f(1,1)` of `f` on the square spanned by
`u` and `v`. -/
def secondDiff [DecidableEq ι] (u v : ι) (f : (ι → ZMod 2) → ZMod 2) : ZMod 2 :=
  f (corner u v 0 0) + f (corner u v 1 0) + f (corner u v 0 1) + f (corner u v 1 1)

/-- Each instruction coefficient has vanishing second difference. -/
theorem secondDiff_coef [DecidableEq ι] {u v : ι} (huv : u ≠ v) (c : Coef (ZMod 2) ι) :
    secondDiff u v (fun x => c.eval x) = 0 := by
  cases c with
  | const c => simp only [secondDiff, Coef.eval]; revert c; decide
  | var k =>
      simp only [secondDiff, Coef.eval, corner]
      by_cases hku : k = u
      · subst hku; simp; decide
      · by_cases hkv : k = v
        · subst hkv; simp [hku]; decide
        · simp [hku, hkv]
  | negVar k =>
      simp only [secondDiff, Coef.eval, corner]
      by_cases hku : k = u
      · subst hku; simp; decide
      · by_cases hkv : k = v
        · subst hkv; simp [hku]; decide
        · simp [hku, hkv]

/-- Sums of instruction coefficients have vanishing second differences. -/
theorem secondDiff_coefSum [DecidableEq ι] {u v : ι} (huv : u ≠ v) {w : ℕ}
    (P : SLP (ZMod 2) ι w) : secondDiff u v (coefSum P) = 0 := by
  induction P with
  | nil => simp [secondDiff, coefSum]
  | cons I P ih =>
      have hc := secondDiff_coef huv I.coef
      simp only [secondDiff, coefSum, List.map_cons, List.sum_cons] at *
      linear_combination hc + ih

/-- Clean two-register offsets over `𝔽₂` have vanishing second differences. -/
theorem twoReg_offset_secondDiff [DecidableEq ι] {u v : ι} (huv : u ≠ v)
    {P : TwoRegSLP (ZMod 2) ι} {i j : Fin 2} (hij : i ≠ j) {f : (ι → ZMod 2) → ZMod 2}
    (hP : ComputesOffset P i j f) : secondDiff u v f = 0 := by
  have := secondDiff_coefSum huv P
  simp only [secondDiff] at *
  rwa [twoReg_offset_eq_coefSum hij hP, twoReg_offset_eq_coefSum hij hP,
    twoReg_offset_eq_coefSum hij hP, twoReg_offset_eq_coefSum hij hP]

/-- No two-register program over `𝔽₂` cleanly computes an offset with nonzero second difference.
-/
theorem twoReg_cannot_compute_of_secondDiff [DecidableEq ι] {u v : ι} (huv : u ≠ v)
    {f : (ι → ZMod 2) → ZMod 2} (hf : secondDiff u v f ≠ 0) :
    ¬∃ (P : TwoRegSLP (ZMod 2) ι) (i j : Fin 2), i ≠ j ∧ ComputesOffset P i j f := by
  rintro ⟨P, i, j, hij, hP⟩
  exact hf (twoReg_offset_secondDiff huv hij hP)

/-- The product `x_u x_v` has second difference `1`. -/
theorem secondDiff_mul [DecidableEq ι] {u v : ι} (huv : u ≠ v) :
    secondDiff u v (fun x => x u * x v) = 1 := by
  simp [secondDiff, corner, huv.symm]

/-- **Two registers cannot cleanly compute `x_u x_v` over `𝔽₂`.** -/
theorem twoReg_cannot_compute_mul [DecidableEq ι] {u v : ι} (huv : u ≠ v) :
    ¬∃ (P : TwoRegSLP (ZMod 2) ι) (i j : Fin 2), i ≠ j ∧
      ComputesOffset P i j (fun x => x u * x v) :=
  twoReg_cannot_compute_of_secondDiff huv (by rw [secondDiff_mul huv]; decide)

/-- **Two registers cannot cleanly compute the inner product `x_0 x_1 + x_2 x_3` over `𝔽₂`.** -/
theorem twoReg_cannot_compute_inner_product :
    ¬∃ (P : TwoRegSLP (ZMod 2) (Fin 4)) (i j : Fin 2), i ≠ j ∧
      ComputesOffset P i j (fun x => x 0 * x 1 + x 2 * x 3) := by
  apply twoReg_cannot_compute_of_secondDiff (u := 0) (v := 1) (by decide)
  simp [secondDiff, corner]

/-- Two registers cleanly compute every sum of instruction coefficients, over every ring: the
program `r_0 ← r_0 + c_k · r_1` for each coefficient `c_k` in turn. -/
theorem twoReg_computes_coefSum [Ring R] (L : List (Coef R ι)) :
    ComputesOffset (L.map fun c => (⟨0, 1, by decide, c⟩ : Instr R ι 2)) 0 1
      (fun x => (L.map fun c => c.eval x).sum) := by
  induction L with
  | nil => intro x r; simp
  | cons c L ih =>
      have h := ComputesOffset.append (by decide : (0 : Fin 2) ≠ 1)
        (computesOffset_single (⟨0, 1, by decide, c⟩ : Instr R ι 2)) ih
      exact h.congr (fun x => by simp)

/-- **Two versus three registers (`two_register_vs_three_register_separation`).** For distinct
variables `u, v`: over every ring, four three-register instructions cleanly compute the offset
`x_u x_v`; over `𝔽₂`, no two-register program does. -/
theorem two_register_vs_three_register_separation [DecidableEq ι] {u v : ι} (huv : u ≠ v) :
    (∀ (S : Type*) [Ring S], ∃ P : ThreeRegSLP S ι, P.length = 4 ∧
      ComputesOffset P 2 0 (fun x => x u * x v)) ∧
    ¬∃ (P : TwoRegSLP (ZMod 2) ι) (i j : Fin 2), i ≠ j ∧
      ComputesOffset P i j (fun x => x u * x v) := by
  refine ⟨fun S _ => ?_, twoReg_cannot_compute_mul huv⟩
  refine ⟨compile (.mul (.var u) (.var v) : AlgFormula S ι) 2 0 two_ne_zero_fin3 true, rfl, ?_⟩
  exact (compile_correct _ 2 0 two_ne_zero_fin3 true).congr (fun x => rfl)

end PNP.BenOrCleveWidth3ABPEquivalence

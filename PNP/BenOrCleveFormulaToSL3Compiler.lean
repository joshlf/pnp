/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import PNP.BenOrCleveThreeRegisterCore
import PNP.FregeTreeAndDepthCore

/-!
# The Ben-Or–Cleve Compiler: Formulas into Three-Register Programs and Width-3 ABPs

This module implements the compiler of Ben-Or and Cleve (*STOC 1988*; *SIAM J. Comput.*
21(1):54–58, 1992) and proves it correct over every ring `R`, commutative or not:

1. **The compiler (`compile`).** `compile F i j h s` is a three-register program that adds
   `± F(x) · r_j` to register `r_i` (sign `+` when `s = true`) and restores every other
   register. Leaves become one instruction; negation flips the sign at no cost; addition
   concatenates; and multiplication `F * G` uses the third register `k = third i j` and the
   commutator pattern `F(i,k,-) · G(k,j,+) · F(i,k,+) · G(k,j,-)` from
   `ComputesOffset.commutator`.

2. **Correctness (`compile_correct`, `compileFormula_correct`).** The program computes the clean
   offset `± F(x)`; equivalently its matrix is the transvection `tv i j (± F(x))`. Starting from
   the state `(1, 0, 0)` with `i = 2, j = 0`, the program ends in `(1, 0, F(x))`
   (`exec_compile_initial`).

3. **Length bounds.** The program has exactly `compileLen F` instructions
   (`length_compile`), and `compileLen F ≤ 2 ^ mulDepth F * leafCount F ≤ 4 ^ depth F`
   (`compileLen_le_two_pow_mulDepth_mul_leafCount`,
   `compileFormula_length_le_four_pow_depth`). The first bound is sharper when few
   multiplications are nested: additions and negations cost nothing beyond their leaves.

4. **Width-3 algebraic branching programs (`Width3ABP`, `formula_to_width3_abp`).** Each
   instruction is a layer whose `3 × 3` edge labels are constants, variables, or negated
   variables, so every depth-`d` formula is the `(2, 0)` entry of a layered width-3 ABP with at
   most `4 ^ d` layers.

5. **Boolean corollary over `SL_3(𝔽₂)` (`boolean_formula_to_sl3_f2_program`).** Over
   `R = ZMod 2`, Boolean formulas (`PNP.FregeTreeAndDepth.BForm`) translate into algebraic
   formulas (`x ∧ y = x y`, `¬x = 1 + x`, `x ∨ y = x + y + x y`) of at most twice the depth.
   Compiling them yields, for each Boolean formula of depth `d`, a program of at most `16 ^ d`
   instructions, each of which selects one of two elements of `SL_3(𝔽₂)` according to a single
   input bit, whose product is the identity on falsifying inputs and the fixed non-identity
   transvection `tv 2 0 1` on satisfying inputs (`boolean_formula_to_sl3_f2_group_program`).
   This is a width-3 linear analogue of Barrington's width-5 permutation branching programs.
-/

namespace PNP.BenOrCleveFormulaToSL3Compiler

open Matrix PNP.BenOrCleveThreeRegister

variable {R : Type*} {ι : Type*}

/-! ### 1. The third register -/

/-- The register in `Fin 3` different from both `i` and `j` (meaningful when `i ≠ j`). -/
def third (i j : Fin 3) : Fin 3 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

/-- The third register differs from the first. -/
theorem third_ne_left : ∀ i j : Fin 3, i ≠ j → third i j ≠ i := by decide

/-- The third register differs from the second. -/
theorem third_ne_right : ∀ i j : Fin 3, i ≠ j → third i j ≠ j := by decide

/-! ### 2. The compiler -/

/-- `signed s a` is `a` when `s = true` and `-a` when `s = false`. -/
def signed [Ring R] (s : Bool) (a : R) : R := if s then a else -a

/-- Flipping the sign negates. -/
theorem signed_not [Ring R] (s : Bool) (a : R) : signed (!s) a = -signed s a := by
  cases s <;> simp [signed]

/-- The Ben-Or–Cleve compiler. `compile F i j h s` adds `signed s (F x) * r_j` to `r_i`. -/
def compile [Ring R] : AlgFormula R ι → (i j : Fin 3) → i ≠ j → Bool → ThreeRegSLP R ι
  | .const c, i, j, h, s => [⟨i, j, h, .const (signed s c)⟩]
  | .var v, i, j, h, s => [⟨i, j, h, if s then .var v else .negVar v⟩]
  | .neg F, i, j, h, s => compile F i j h (!s)
  | .add F G, i, j, h, s => compile F i j h s ++ compile G i j h s
  | .mul F G, i, j, h, s =>
      compile F i (third i j) (third_ne_left i j h).symm (!s) ++
        compile G (third i j) j (third_ne_right i j h) true ++
        compile F i (third i j) (third_ne_left i j h).symm s ++
        compile G (third i j) j (third_ne_right i j h) false

/-- **Correctness of the compiler.** `compile F i j h s` cleanly computes the offset
`signed s (F.eval x)` from register `j` into register `i`, over every ring. -/
theorem compile_correct [Ring R] (F : AlgFormula R ι) :
    ∀ (i j : Fin 3) (h : i ≠ j) (s : Bool),
      ComputesOffset (compile F i j h s) i j (fun x => signed s (F.eval x)) := by
  induction F with
  | const c =>
      intro i j h s
      exact computesOffset_single (⟨i, j, h, .const (signed s c)⟩ : Instr R ι 3)
  | var v =>
      intro i j h s
      refine (computesOffset_single
        (⟨i, j, h, if s then .var v else .negVar v⟩ : Instr R ι 3)).congr ?_
      intro x
      cases s <;> rfl
  | neg F ihF =>
      intro i j h s
      refine (ihF i j h (!s)).congr ?_
      intro x
      cases s <;> simp [signed, AlgFormula.eval]
  | add F G ihF ihG =>
      intro i j h s
      refine (ComputesOffset.append h (ihF i j h s) (ihG i j h s)).congr ?_
      intro x
      cases s <;> simp [signed, AlgFormula.eval]
      abel
  | mul F G ihF ihG =>
      intro i j h s
      have hik : i ≠ third i j := (third_ne_left i j h).symm
      have hkj : third i j ≠ j := third_ne_right i j h
      have h₁ := (ihF i (third i j) hik (!s)).congr
        (g := fun x => -signed s (F.eval x)) (fun x => signed_not s _)
      have h₂ := (ihG (third i j) j hkj true).congr (g := fun x => G.eval x) (fun x => rfl)
      have h₃ := ihF i (third i j) hik s
      have h₄ := (ihG (third i j) j hkj false).congr (g := fun x => -G.eval x) (fun x => rfl)
      refine (ComputesOffset.commutator hik hkj h h₁ h₂ h₃ h₄).congr ?_
      intro x
      cases s <;> simp [signed, AlgFormula.eval, neg_mul]

/-- **Matrix form of correctness (`compileFormula_correct`).** The matrix of
`compile F i j h true` at `x` is the transvection `tv i j (F.eval x)`, and the matrix of
`compile F i j h false` is `tv i j (-F.eval x)`. -/
theorem compileFormula_correct [Ring R] (F : AlgFormula R ι) (i j : Fin 3) (h : i ≠ j)
    (x : ι → R) :
    slpMatrix (compile F i j h true) x = tv i j (F.eval x) ∧
      slpMatrix (compile F i j h false) x = tv i j (-F.eval x) :=
  ⟨(computesOffset_iff_slpMatrix _ _ _ _).mp (compile_correct F i j h true) x,
    (computesOffset_iff_slpMatrix _ _ _ _).mp (compile_correct F i j h false) x⟩

/-- Register `2` differs from register `0`. -/
theorem two_ne_zero_fin3 : (2 : Fin 3) ≠ 0 := by decide

/-- Running the compiled program for `F` from the state `(1, 0, 0)` (`Pi.single 0 1`) with
`i = 2, j = 0` ends in the state `(1, 0, F x)`. -/
theorem exec_compile_initial [Ring R] (F : AlgFormula R ι) (x : ι → R) :
    exec (compile F 2 0 two_ne_zero_fin3 true) x (Pi.single 0 1) =
      Function.update (Pi.single 0 1) 2 (F.eval x) := by
  rw [compile_correct F 2 0 two_ne_zero_fin3 true x]
  simp [signed]

/-- The three registers after running the compiled program from `(1, 0, 0)`:
`r_0 = 1`, `r_1 = 0`, `r_2 = F x`. -/
theorem exec_compile_initial_apply [Ring R] (F : AlgFormula R ι) (x : ι → R) :
    exec (compile F 2 0 two_ne_zero_fin3 true) x (Pi.single 0 1) 0 = 1 ∧
      exec (compile F 2 0 two_ne_zero_fin3 true) x (Pi.single 0 1) 1 = 0 ∧
      exec (compile F 2 0 two_ne_zero_fin3 true) x (Pi.single 0 1) 2 = F.eval x := by
  rw [exec_compile_initial]
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-! ### 3. Length bounds -/

/-- Exact instruction count of the compiled program. -/
def compileLen : AlgFormula R ι → ℕ
  | .const _ => 1
  | .var _ => 1
  | .neg F => compileLen F
  | .add F G => compileLen F + compileLen G
  | .mul F G => 2 * (compileLen F + compileLen G)

/-- The compiled program has exactly `compileLen F` instructions, whatever the registers and
sign. -/
theorem length_compile [Ring R] (F : AlgFormula R ι) :
    ∀ (i j : Fin 3) (h : i ≠ j) (s : Bool), (compile F i j h s).length = compileLen F := by
  induction F with
  | const c => intro i j h s; rfl
  | var v => intro i j h s; rfl
  | neg F ihF => intro i j h s; simp [compile, compileLen, ihF]
  | add F G ihF ihG => intro i j h s; simp [compile, compileLen, ihF, ihG]
  | mul F G ihF ihG =>
      intro i j h s
      simp only [compile, compileLen, List.length_append, ihF, ihG]
      ring

/-- **Refined length bound:** `compileLen F ≤ 2 ^ mulDepth F * leafCount F`. Only
multiplication gates double the cost. -/
theorem compileLen_le_two_pow_mulDepth_mul_leafCount (F : AlgFormula R ι) :
    compileLen F ≤ 2 ^ F.mulDepth * F.leafCount := by
  induction F with
  | const c => simp [compileLen, AlgFormula.mulDepth, AlgFormula.leafCount]
  | var v => simp [compileLen, AlgFormula.mulDepth, AlgFormula.leafCount]
  | neg F ihF => simpa [compileLen, AlgFormula.mulDepth, AlgFormula.leafCount] using ihF
  | add F G ihF ihG =>
      simp only [compileLen, AlgFormula.mulDepth, AlgFormula.leafCount]
      have h1 : 2 ^ F.mulDepth ≤ 2 ^ max F.mulDepth G.mulDepth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ G.mulDepth ≤ 2 ^ max F.mulDepth G.mulDepth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      have h3 := Nat.mul_le_mul_right F.leafCount h1
      have h4 := Nat.mul_le_mul_right G.leafCount h2
      rw [Nat.mul_add]
      omega
  | mul F G ihF ihG =>
      simp only [compileLen, AlgFormula.mulDepth, AlgFormula.leafCount]
      have h1 : 2 ^ F.mulDepth ≤ 2 ^ max F.mulDepth G.mulDepth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ G.mulDepth ≤ 2 ^ max F.mulDepth G.mulDepth :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      have h3 := Nat.mul_le_mul_right F.leafCount h1
      have h4 := Nat.mul_le_mul_right G.leafCount h2
      have hsum : compileLen F + compileLen G ≤
          2 ^ max F.mulDepth G.mulDepth * (F.leafCount + G.leafCount) := by
        rw [Nat.mul_add]; omega
      rw [pow_succ, Nat.mul_comm (2 ^ _) 2, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 hsum

/-- **Sharp length bound (`compileFormula_length_le_four_pow_depth`):** the compiled program for
a depth-`d` formula has at most `4 ^ d` instructions. -/
theorem compileFormula_length_le_four_pow_depth [Ring R] (F : AlgFormula R ι) (i j : Fin 3)
    (h : i ≠ j) (s : Bool) : (compile F i j h s).length ≤ 4 ^ F.depth := by
  rw [length_compile]
  calc compileLen F ≤ 2 ^ F.mulDepth * F.leafCount :=
        compileLen_le_two_pow_mulDepth_mul_leafCount F
    _ ≤ 2 ^ F.depth * 2 ^ F.depth :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) F.mulDepth_le_depth)
          F.leafCount_le_two_pow_depth
    _ = 4 ^ F.depth := by rw [← Nat.mul_pow]

/-- Size-based form of the refined bound: `length ≤ 2 ^ mulDepth F * size F`. -/
theorem compile_length_le_two_pow_mulDepth_mul_size [Ring R] (F : AlgFormula R ι)
    (i j : Fin 3) (h : i ≠ j) (s : Bool) :
    (compile F i j h s).length ≤ 2 ^ F.mulDepth * F.size := by
  have hls : F.leafCount ≤ F.size := by
    induction F with
    | const _ => simp [AlgFormula.leafCount, AlgFormula.size]
    | var _ => simp [AlgFormula.leafCount, AlgFormula.size]
    | neg F ihF => simp only [AlgFormula.leafCount, AlgFormula.size]; omega
    | add F G ihF ihG => simp only [AlgFormula.leafCount, AlgFormula.size]; omega
    | mul F G ihF ihG => simp only [AlgFormula.leafCount, AlgFormula.size]; omega
  rw [length_compile]
  exact (compileLen_le_two_pow_mulDepth_mul_leafCount F).trans (Nat.mul_le_mul_left _ hls)

/-- **Ben-Or–Cleve theorem, program form.** Every depth-`d` formula over any ring is computed
by a three-register program of at most `4 ^ d` instructions which, started from `(1, 0, 0)`,
leaves `F x` in register `2` and restores registers `0` and `1`; its matrix is
`tv 2 0 (F x)`. -/
theorem ben_or_cleve_formula_to_threeRegSLP [Ring R] (F : AlgFormula R ι) :
    ∃ P : ThreeRegSLP R ι, P.length ≤ 4 ^ F.depth ∧ ComputesOffset P 2 0 F.eval ∧
      (∀ x, slpMatrix P x = tv 2 0 (F.eval x)) ∧
      ∀ x, exec P x (Pi.single 0 1) = Function.update (Pi.single 0 1) 2 (F.eval x) := by
  refine ⟨compile F 2 0 two_ne_zero_fin3 true,
    compileFormula_length_le_four_pow_depth F 2 0 _ true, ?_,
    fun x => (compileFormula_correct F 2 0 two_ne_zero_fin3 x).1,
    exec_compile_initial F⟩
  exact (compile_correct F 2 0 two_ne_zero_fin3 true).congr (fun x => rfl)

/-! ### 4. Width-3 algebraic branching programs -/

/-- A layered algebraic branching program of width `w`: a list of layers, each a `w × w`
matrix of edge labels (constants, variables, or negated variables). Its value is the product of
the evaluated layers, later layers on the left. -/
abbrev ABP (R : Type*) (ι : Type*) (w : ℕ) : Type _ := List (Matrix (Fin w) (Fin w) (Coef R ι))

/-- Width-3 layered algebraic branching programs. -/
abbrev Width3ABP (R : Type*) (ι : Type*) : Type _ := ABP R ι 3

/-- The matrix computed by an ABP at the input `x`. -/
def abpMatrix [Ring R] {w : ℕ} : ABP R ι w → (ι → R) → Matrix (Fin w) (Fin w) R
  | [], _ => 1
  | L :: A, x => abpMatrix A x * L.map (Coef.eval x)

/-- The layer of edge labels of a single instruction: identity labels on the diagonal, the
instruction coefficient at `(dst, src)`, and `0` elsewhere. -/
def instrLayer [Ring R] {w : ℕ} (I : Instr R ι w) : Matrix (Fin w) (Fin w) (Coef R ι) :=
  fun s t => if s = I.dst ∧ t = I.src then I.coef else if s = t then .const 1 else .const 0

/-- Evaluating the layer of an instruction gives its transvection matrix. -/
theorem instrLayer_eval [Ring R] {w : ℕ} (I : Instr R ι w) (x : ι → R) :
    (instrLayer I).map (Coef.eval x) = instrMatrix I x := by
  ext s t
  simp only [Matrix.map_apply, instrLayer, instrMatrix, tv_apply]
  by_cases h1 : s = I.dst ∧ t = I.src
  · obtain ⟨rfl, rfl⟩ := h1
    simp [I.ne]
  · have h1' : ¬(I.dst = s ∧ I.src = t) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
    by_cases h2 : s = t
    · subst h2
      have h3 : ¬(I.dst = s ∧ I.src = s) := fun h => I.ne (h.1.trans h.2.symm)
      simp [h1, h3, Coef.eval]
    · simp [h1, h1', h2, Coef.eval]

/-- The ABP whose layers are the instructions of a program. -/
def slpToABP [Ring R] {w : ℕ} (P : SLP R ι w) : ABP R ι w := P.map instrLayer

/-- The ABP of a program has one layer per instruction. -/
theorem length_slpToABP [Ring R] {w : ℕ} (P : SLP R ι w) : (slpToABP P).length = P.length :=
  List.length_map _

/-- The ABP of a program computes the program's matrix. -/
theorem abpMatrix_slpToABP [Ring R] {w : ℕ} (P : SLP R ι w) (x : ι → R) :
    abpMatrix (slpToABP P) x = slpMatrix P x := by
  induction P with
  | nil => rfl
  | cons I P ih =>
      simp only [slpToABP, List.map_cons, abpMatrix, slpMatrix_cons] at *
      rw [ih, instrLayer_eval]

/-- **Formulas to width-3 ABPs (`formula_to_width3_abp`).** Every depth-`d` formula over any
ring is computed by a layered width-3 ABP with at most `4 ^ d` layers: the ABP's matrix is
`tv 2 0 (F x)`, so its `(2, 0)` entry is `F x`. -/
theorem formula_to_width3_abp [Ring R] (F : AlgFormula R ι) :
    ∃ A : Width3ABP R ι, A.length ≤ 4 ^ F.depth ∧
      (∀ x, abpMatrix A x = tv 2 0 (F.eval x)) ∧ ∀ x, abpMatrix A x 2 0 = F.eval x := by
  obtain ⟨P, hlen, _, hmat, _⟩ := ben_or_cleve_formula_to_threeRegSLP F
  refine ⟨slpToABP P, by rw [length_slpToABP]; exact hlen, fun x => ?_, fun x => ?_⟩
  · rw [abpMatrix_slpToABP, hmat]
  · rw [abpMatrix_slpToABP, hmat, tv_apply]
    simp

/-! ### 5. Determinant one and the Boolean corollary over `SL_3(𝔽₂)` -/

/-- Over a commutative ring, `tv` agrees with Mathlib's `Matrix.transvection`. -/
theorem tv_eq_transvection {S : Type*} [CommRing S] {w : ℕ} (i j : Fin w) (a : S) :
    tv i j a = Matrix.transvection i j a := rfl

/-- Over a commutative ring every instruction matrix has determinant `1`. -/
theorem det_instrMatrix {S : Type*} [CommRing S] {w : ℕ} (I : Instr S ι w) (x : ι → S) :
    (instrMatrix I x).det = 1 := by
  rw [instrMatrix, tv_eq_transvection]
  exact Matrix.det_transvection_of_ne _ _ I.ne _

/-- An instruction as an element of the special linear group `SL_w(S)`. -/
def instrSL {S : Type*} [CommRing S] {w : ℕ} (I : Instr S ι w) (x : ι → S) :
    Matrix.SpecialLinearGroup (Fin w) S :=
  ⟨instrMatrix I x, det_instrMatrix I x⟩

/-- A program as a product in the special linear group, later instructions on the left. -/
def slpSL {S : Type*} [CommRing S] {w : ℕ} : SLP S ι w → (ι → S) →
    Matrix.SpecialLinearGroup (Fin w) S
  | [], _ => 1
  | I :: P, x => slpSL P x * instrSL I x

/-- The group product of a program is its matrix. -/
theorem coe_slpSL {S : Type*} [CommRing S] {w : ℕ} (P : SLP S ι w) (x : ι → S) :
    (slpSL P x : Matrix (Fin w) (Fin w) S) = slpMatrix P x := by
  induction P with
  | nil => simp [slpSL]
  | cons I P ih => rw [slpSL, Matrix.SpecialLinearGroup.coe_mul, ih]; rfl

/-- Over a commutative ring every program matrix has determinant `1`. -/
theorem det_slpMatrix {S : Type*} [CommRing S] {w : ℕ} (P : SLP S ι w) (x : ι → S) :
    (slpMatrix P x).det = 1 := by
  rw [← coe_slpSL]; exact (slpSL P x).2

open PNP.FregeTreeAndDepth

/-- The field element `1` for `true` and `0` for `false`. -/
def bitOf (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Arithmetization of Boolean formulas over `𝔽₂`: `¬a = 1 + a`, `a ∧ b = a b`,
`a ∨ b = a + b + a b`, and `a → b = 1 + a + a b`. -/
def boolToAlg : BForm → AlgFormula (ZMod 2) ℕ
  | .var n => .var n
  | .bot => .const 0
  | .top => .const 1
  | .neg φ => .add (.const 1) (boolToAlg φ)
  | .and φ ψ => .mul (boolToAlg φ) (boolToAlg ψ)
  | .or φ ψ => .add (.add (boolToAlg φ) (boolToAlg ψ)) (.mul (boolToAlg φ) (boolToAlg ψ))
  | .imp φ ψ => .add (.add (.const 1) (boolToAlg φ)) (.mul (boolToAlg φ) (boolToAlg ψ))

/-- The arithmetization is exact on Boolean inputs. -/
theorem eval_boolToAlg (ρ : ℕ → Bool) (φ : BForm) :
    (boolToAlg φ).eval (fun n => bitOf (ρ n)) = bitOf (φ.bEval ρ) := by
  induction φ with
  | var n => rfl
  | bot => rfl
  | top => rfl
  | neg φ ih =>
      simp only [boolToAlg, AlgFormula.eval, BForm.bEval, ih]
      cases φ.bEval ρ <;> decide
  | and φ ψ ihφ ihψ =>
      simp only [boolToAlg, AlgFormula.eval, BForm.bEval, ihφ, ihψ]
      cases φ.bEval ρ <;> cases ψ.bEval ρ <;> decide
  | or φ ψ ihφ ihψ =>
      simp only [boolToAlg, AlgFormula.eval, BForm.bEval, ihφ, ihψ]
      cases φ.bEval ρ <;> cases ψ.bEval ρ <;> decide
  | imp φ ψ ihφ ihψ =>
      simp only [boolToAlg, AlgFormula.eval, BForm.bEval, ihφ, ihψ]
      cases φ.bEval ρ <;> cases ψ.bEval ρ <;> decide

/-- The arithmetization at most doubles depth. -/
theorem depth_boolToAlg_le (φ : BForm) : (boolToAlg φ).depth ≤ 2 * φ.bDepth := by
  induction φ with
  | var n => simp [boolToAlg, AlgFormula.depth]
  | bot => simp [boolToAlg, AlgFormula.depth]
  | top => simp [boolToAlg, AlgFormula.depth]
  | neg φ ih => simp only [boolToAlg, AlgFormula.depth, BForm.bDepth]; omega
  | and φ ψ ihφ ihψ => simp only [boolToAlg, AlgFormula.depth, BForm.bDepth]; omega
  | or φ ψ ihφ ihψ => simp only [boolToAlg, AlgFormula.depth, BForm.bDepth]; omega
  | imp φ ψ ihφ ihψ => simp only [boolToAlg, AlgFormula.depth, BForm.bDepth]; omega

/-- The transvection `tv 2 0 (bitOf b)` is `tv 2 0 1` when `b` holds and the identity
otherwise. -/
theorem tv_bitOf (b : Bool) :
    tv (2 : Fin 3) 0 (bitOf b) = if b then tv 2 0 1 else 1 := by
  cases b <;> simp [bitOf]

/-- The transvection `tv 2 0 1` over `𝔽₂` is not the identity. -/
theorem tv_two_zero_one_ne_one : tv (2 : Fin 3) 0 (1 : ZMod 2) ≠ 1 := by
  intro h
  have := congrFun (congrFun h 2) 0
  rw [tv_apply] at this
  revert this
  decide

/-- **Boolean corollary (`boolean_formula_to_sl3_f2_program`).** Every Boolean formula `φ` of
depth `d` is computed by a three-register program over `𝔽₂` with at most `16 ^ d`
instructions, each a transvection in `SL_3(𝔽₂)` controlled by a constant or one input bit,
whose matrix on the input `ρ` is `tv 2 0 1` if `φ` is true and the identity otherwise. -/
theorem boolean_formula_to_sl3_f2_program (φ : BForm) :
    ∃ P : ThreeRegSLP (ZMod 2) ℕ, P.length ≤ 16 ^ φ.bDepth ∧
      ∀ ρ : ℕ → Bool, slpMatrix P (fun n => bitOf (ρ n)) =
        if φ.bEval ρ then tv 2 0 1 else 1 := by
  obtain ⟨P, hlen, _, hmat, _⟩ := ben_or_cleve_formula_to_threeRegSLP (boolToAlg φ)
  refine ⟨P, ?_, fun ρ => ?_⟩
  · calc P.length ≤ 4 ^ (boolToAlg φ).depth := hlen
      _ ≤ 4 ^ (2 * φ.bDepth) := Nat.pow_le_pow_right (by norm_num) (depth_boolToAlg_le φ)
      _ = 16 ^ φ.bDepth := by rw [pow_mul]; norm_num
  · rw [hmat, eval_boolToAlg, tv_bitOf]

/-- **Group-program form over `SL_3(𝔽₂)`.** With `σ = tv 2 0 1 ∈ SL_3(𝔽₂)` (`σ ≠ 1`), every
Boolean formula of depth `d` has a program of at most `16 ^ d` instructions whose product in
`SL_3(𝔽₂)` equals `σ` on satisfying inputs and `1` on falsifying inputs. -/
theorem boolean_formula_to_sl3_f2_group_program (φ : BForm) :
    ∃ (P : ThreeRegSLP (ZMod 2) ℕ) (σ : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)),
      σ ≠ 1 ∧ P.length ≤ 16 ^ φ.bDepth ∧
      ∀ ρ : ℕ → Bool, slpSL P (fun n => bitOf (ρ n)) = if φ.bEval ρ then σ else 1 := by
  obtain ⟨P, hlen, hmat⟩ := boolean_formula_to_sl3_f2_program φ
  refine ⟨P, instrSL (⟨2, 0, two_ne_zero_fin3, .const 1⟩ : Instr (ZMod 2) ℕ 3) (fun _ => 0), ?_,
    hlen, fun ρ => ?_⟩
  · intro h
    apply tv_two_zero_one_ne_one
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) =>
      (g : Matrix (Fin 3) (Fin 3) (ZMod 2))) h
    simpa [instrSL, instrMatrix, Coef.eval] using this
  · apply Subtype.ext
    rw [coe_slpSL, hmat]
    split_ifs <;> simp [instrSL, instrMatrix, Coef.eval]

end PNP.BenOrCleveFormulaToSL3Compiler

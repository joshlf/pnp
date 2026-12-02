/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BenOrCleveWidth3ABPEquivalence
import PNP.NonCommutativeFormulaAndABPCore
import PNP.SpiraFormulaBalancing

/-!
# Atlas: Algebraic Formulas with a Constant Number of Registers (Ben-Or–Cleve 1992)

This module collects the results of

* `PNP.BenOrCleveThreeRegisterCore` (transvections, register programs, and the commutator
  identity over every ring),
* `PNP.BenOrCleveFormulaToSL3Compiler` (the compiler from depth-`d` formulas to `4 ^ d`
  three-register instructions, width-3 ABPs, and the `SL_3(𝔽₂)` Boolean corollary), and
* `PNP.BenOrCleveWidth3ABPEquivalence` (the balanced-product converse, the equivalence of
  log-depth formulas, three-register programs, and width-3 ABPs, and the two-register
  obstruction over `𝔽₂`),

and connects them to two earlier developments:

1. **Non-commutative formulas (`PNP.NonCommutativeFormulaAndABPCore`).** `NCFormula R n` has the
   same five constructors as `AlgFormula R (Fin n)`. The translations `toNC` and `ofNC` are
   mutually inverse, preserve size, and intertwine `AlgFormula.eval` with
   `NCFormula.evalPoint`. Hence every `NCFormula` over any ring compiles into a three-register
   program (`ncFormula_to_threeRegSLP`), and every three-register program is computed by an
   `NCFormula` of polynomial size (`threeRegSLP_to_ncFormula`).

2. **Spira's balancing theorem (`PNP.SpiraFormulaBalancing`).** Every Boolean formula of size
   `s` is equivalent to one of depth at most `6 ⌊log₂ (s + 2)⌋ + 4` (`bDepth_spiraBalance_le`).
   Composed with the `SL_3(𝔽₂)` corollary this gives, for every Boolean formula of size `s`, a
   program of at most `2 ^ 16 · (s + 2) ^ 24` instructions over `SL_3(𝔽₂)` whose product is
   `tv 2 0 1` on satisfying inputs and the identity otherwise
   (`boolean_formula_to_poly_sl3_f2_program`): Boolean `NC¹` formulas have polynomial-length
   width-3 linear branching programs over `𝔽₂`.

The summary theorem `ben_or_cleve_atlas` states the main results together.

## Scope

The equivalence concerns formulas of polynomial size *and* logarithmic depth. For Boolean
formulas, Spira's theorem removes the depth hypothesis; the analogous balancing theorem for
algebraic formulas (Brent 1974) is not formalized here. The two-register lower bound is for
clean computation over `𝔽₂`; see `PNP.BenOrCleveWidth3ABPEquivalence` for details.
-/

namespace PNP.ConstantRegisterAlgebraicBC92Atlas

open Matrix PNP.BenOrCleveThreeRegister PNP.BenOrCleveFormulaToSL3Compiler
  PNP.BenOrCleveWidth3ABPEquivalence

variable {R : Type*}

/-! ### 1. Non-commutative formulas -/

open PNP.NonCommutativeFormulaAndABP

/-- Translation of an algebraic formula over `Fin n` into an `NCFormula`. -/
def toNC {n : ℕ} : AlgFormula R (Fin n) → NCFormula R n
  | .const c => .const c
  | .var i => .var i
  | .add F G => .add (toNC F) (toNC G)
  | .neg F => .neg (toNC F)
  | .mul F G => .mul (toNC F) (toNC G)

/-- Translation of an `NCFormula` into an algebraic formula over `Fin n`. -/
def ofNC {n : ℕ} : NCFormula R n → AlgFormula R (Fin n)
  | .const c => .const c
  | .var i => .var i
  | .add F G => .add (ofNC F) (ofNC G)
  | .neg F => .neg (ofNC F)
  | .mul F G => .mul (ofNC F) (ofNC G)

/-- `ofNC` undoes `toNC`. -/
theorem ofNC_toNC {n : ℕ} (F : AlgFormula R (Fin n)) : ofNC (toNC F) = F := by
  induction F with
  | const c => rfl
  | var i => rfl
  | add F G ihF ihG => simp [toNC, ofNC, ihF, ihG]
  | neg F ihF => simp [toNC, ofNC, ihF]
  | mul F G ihF ihG => simp [toNC, ofNC, ihF, ihG]

/-- `toNC` undoes `ofNC`. -/
theorem toNC_ofNC {n : ℕ} (G : NCFormula R n) : toNC (ofNC G) = G := by
  induction G with
  | const c => rfl
  | var i => rfl
  | add F G ihF ihG => simp [toNC, ofNC, ihF, ihG]
  | neg F ihF => simp [toNC, ofNC, ihF]
  | mul F G ihF ihG => simp [toNC, ofNC, ihF, ihG]

/-- `toNC` preserves size. -/
theorem size_toNC {n : ℕ} (F : AlgFormula R (Fin n)) : (toNC F).size = F.size := by
  induction F with
  | const c => rfl
  | var i => rfl
  | add F G ihF ihG => simp [toNC, NCFormula.size, AlgFormula.size, ihF, ihG]
  | neg F ihF => simp [toNC, NCFormula.size, AlgFormula.size, ihF]
  | mul F G ihF ihG => simp [toNC, NCFormula.size, AlgFormula.size, ihF, ihG]

/-- `ofNC` preserves size. -/
theorem size_ofNC {n : ℕ} (G : NCFormula R n) : (ofNC G).size = G.size := by
  rw [← size_toNC, toNC_ofNC]

/-- `toNC` intertwines evaluation with `NCFormula.evalPoint`. -/
theorem evalPoint_toNC [Ring R] {n : ℕ} (F : AlgFormula R (Fin n)) (x : Fin n → R) :
    (toNC F).evalPoint x = F.eval x := by
  induction F with
  | const c => rfl
  | var i => rfl
  | add F G ihF ihG => simp [toNC, NCFormula.evalPoint, AlgFormula.eval, ihF, ihG]
  | neg F ihF => simp [toNC, NCFormula.evalPoint, AlgFormula.eval, ihF]
  | mul F G ihF ihG => simp [toNC, NCFormula.evalPoint, AlgFormula.eval, ihF, ihG]

/-- `ofNC` intertwines `NCFormula.evalPoint` with evaluation. -/
theorem eval_ofNC [Ring R] {n : ℕ} (G : NCFormula R n) (x : Fin n → R) :
    (ofNC G).eval x = G.evalPoint x := by
  rw [← evalPoint_toNC, toNC_ofNC]

/-- Nesting depth of an `NCFormula` (leaves `0`, each gate `+1`). -/
def ncDepth {n : ℕ} (G : NCFormula R n) : ℕ := (ofNC G).depth

/-- **Non-commutative formulas compile into three registers (`ncFormula_to_threeRegSLP`).**
Every `NCFormula R n` over any ring, of depth `d` and size `s`, is computed by a three-register
program of at most `min (4 ^ d) (2 ^ d * s)` instructions that, started from `(1, 0, 0)`,
leaves the formula's value in register `2`. -/
theorem ncFormula_to_threeRegSLP [Ring R] {n : ℕ} (G : NCFormula R n) :
    ∃ P : ThreeRegSLP R (Fin n), P.length ≤ 4 ^ ncDepth G ∧
      P.length ≤ 2 ^ ncDepth G * G.size ∧
      ∀ x, exec P x (Pi.single 0 1) 2 = G.evalPoint x := by
  refine ⟨compile (ofNC G) 2 0 two_ne_zero_fin3 true,
    compileFormula_length_le_four_pow_depth _ 2 0 _ true, ?_, fun x => ?_⟩
  · calc (compile (ofNC G) 2 0 two_ne_zero_fin3 true).length
          ≤ 2 ^ (ofNC G).mulDepth * (ofNC G).size :=
            compile_length_le_two_pow_mulDepth_mul_size _ 2 0 _ true
      _ ≤ 2 ^ ncDepth G * G.size := by
            rw [size_ofNC]
            exact Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by norm_num) (AlgFormula.mulDepth_le_depth _))
  · rw [(exec_compile_initial_apply (ofNC G) x).2.2, eval_ofNC]

/-- **Three-register programs have polynomial-size `NCFormula`s (`threeRegSLP_to_ncFormula`).**
For every three-register program of length `T` over any ring there is an `NCFormula` of size
below `3 (2T + 1)³` and depth at most `1 + 3 ⌈log₂ T⌉` computing register `2` from
`(1, 0, 0)`. -/
theorem threeRegSLP_to_ncFormula [Ring R] {n : ℕ} (P : ThreeRegSLP R (Fin n)) :
    ∃ G : NCFormula R n, ncDepth G ≤ 1 + 3 * Nat.clog 2 P.length ∧
      G.size + 1 ≤ 3 * (2 * P.length + 1) ^ 3 ∧
      ∀ x, G.evalPoint x = exec P x (Pi.single 0 1) 2 := by
  obtain ⟨F, hd, hs, hF⟩ := threeRegSLP_to_balanced_formula P 2 0
  refine ⟨toNC F, ?_, by rw [size_toNC]; exact hs, fun x => by rw [evalPoint_toNC, hF]⟩
  rw [ncDepth, ofNC_toNC]; exact hd

/-! ### 2. Boolean formulas via Spira balancing -/

open PNP.FregeTreeAndDepth PNP.SpiraFormulaBalancing

/-- **Polynomial-size Boolean formulas have polynomial-length `SL_3(𝔽₂)` programs
(`boolean_formula_to_poly_sl3_f2_program`).** Every Boolean formula `φ` of size `s` is computed
by a three-register program over `𝔽₂` of at most `2 ^ 16 · (s + 2) ^ 24` instructions whose
matrix is `tv 2 0 1` on satisfying inputs and the identity on falsifying inputs. -/
theorem boolean_formula_to_poly_sl3_f2_program (φ : BForm) :
    ∃ P : ThreeRegSLP (ZMod 2) ℕ, P.length ≤ 2 ^ 16 * (φ.bSize + 2) ^ 24 ∧
      ∀ ρ : ℕ → Bool, slpMatrix P (fun n => bitOf (ρ n)) =
        if φ.bEval ρ then tv 2 0 1 else 1 := by
  obtain ⟨P, hlen, hP⟩ := boolean_formula_to_sl3_f2_program (spiraBalance φ)
  refine ⟨P, ?_, fun ρ => by rw [hP, bEval_spiraBalance]⟩
  set L := Nat.log2 (φ.bSize + 2)
  have hd := bDepth_spiraBalance_le φ
  have hL : 2 ^ L ≤ φ.bSize + 2 := Nat.log2_self_le (by omega)
  calc P.length ≤ 16 ^ (spiraBalance φ).bDepth := hlen
    _ ≤ 16 ^ (6 * L + 4) := Nat.pow_le_pow_right (by norm_num) hd
    _ = 2 ^ 16 * (2 ^ L) ^ 24 := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
        ring_nf
    _ ≤ 2 ^ 16 * (φ.bSize + 2) ^ 24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 24)

/-! ### 3. Summary -/

/-- **Atlas of the Ben-Or–Cleve theorem (`ben_or_cleve_atlas`).** Over every ring `R`:
1. the commutator identity `tv i k a * tv k j b * tv i k (-a) * tv k j (-b) = tv i j (a * b)`
   holds for pairwise distinct `i, k, j : Fin 3`;
2. every depth-`d` formula has a three-register program of at most `4 ^ d` instructions that
   cleanly computes it;
3. every three-register program of length `T` has, for its register `2` started from
   `(1, 0, 0)`, a formula of depth at most `1 + 3 ⌈log₂ T⌉` and size below `3 (2T + 1)³`;
4. polynomial-size log-depth formulas, polynomial-length three-register programs, and
   polynomial-length width-3 ABPs define the same families;
and, over `𝔽₂`:
5. no two-register program cleanly computes `x_0 x_1` (for `ι = Fin 2`), and
6. every Boolean formula of size `s` has an `SL_3(𝔽₂)` program of at most
   `2 ^ 16 · (s + 2) ^ 24` instructions. -/
theorem ben_or_cleve_atlas [Ring R] (ι : Type*) :
    (∀ (i k j : Fin 3), i ≠ k → k ≠ j → i ≠ j → ∀ a b : R,
      tv i k a * tv k j b * tv i k (-a) * tv k j (-b) = tv i j (a * b)) ∧
    (∀ F : AlgFormula R ι, ∃ P : ThreeRegSLP R ι, P.length ≤ 4 ^ F.depth ∧
      ComputesOffset P 2 0 F.eval) ∧
    (∀ P : ThreeRegSLP R ι, ∃ F : AlgFormula R ι, F.depth ≤ 1 + 3 * Nat.clog 2 P.length ∧
      F.size + 1 ≤ 3 * (2 * P.length + 1) ^ 3 ∧ ∀ x, F.eval x = exec P x (Pi.single 0 1) 2) ∧
    (∀ f : ℕ → (ι → R) → R,
      (HasPolySizeLogDepthFormulas f ↔ HasPolyLengthThreeRegSLP f) ∧
        (HasPolyLengthThreeRegSLP f ↔ HasPolyLengthWidth3ABP f)) ∧
    (¬∃ (P : TwoRegSLP (ZMod 2) (Fin 2)) (i j : Fin 2), i ≠ j ∧
      ComputesOffset P i j (fun x => x 0 * x 1)) ∧
    (∀ φ : BForm, ∃ P : ThreeRegSLP (ZMod 2) ℕ, P.length ≤ 2 ^ 16 * (φ.bSize + 2) ^ 24 ∧
      ∀ ρ : ℕ → Bool, slpMatrix P (fun n => bitOf (ρ n)) =
        if φ.bEval ρ then tv 2 0 1 else 1) := by
  refine ⟨fun i k j hik hkj hij a b => sl3_commutator_identity hik hkj hij a b, fun F => ?_,
    fun P => threeRegSLP_to_balanced_formula P 2 0, ben_or_cleve_vf_eq_threeRegSLP_eq_width3ABP,
    twoReg_cannot_compute_mul (by decide), boolean_formula_to_poly_sl3_f2_program⟩
  obtain ⟨P, hlen, hP, -⟩ := ben_or_cleve_formula_to_threeRegSLP F
  exact ⟨P, hlen, hP⟩

end PNP.ConstantRegisterAlgebraicBC92Atlas

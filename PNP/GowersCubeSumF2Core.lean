/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NaturalProofsBarrier
import PNP.CompositeModulusPolynomialCore
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Integer Gowers Cube Sums Over `𝔽₂ⁿ`, Iterated Derivatives, and Exact Reed–Muller Characterization

This module develops the exact integer-only Gowers `U^k` cube-sum calculus over `𝔽₂ⁿ`
(`F2Vec n := Fin n → ZMod 2`), establishing both structural foundations and the exact
algebraic derivative-determinant identity used by the downstream random-polynomial first moment
and degenerate-cube/GIP analyses:

1. **Exact Truth-Table Bijection (`Section 1`):**
   - Connects `F2Vec n → Bool` bijectively to `2^n`-bit truth-table words
     (`PNP.NaturalProofsBarrier.allTruthTables n`), proving `uniformHits_eq_card_filter`.
2. **Integer Gowers Cube Sum & Structural Identities (`Section 2`):**
   - Defines `cubeCorner`, `cubeProd`, `iterDerivBool`, and the integer cube sum
     `cubeSum k f := ∑ x, ∑ h : Fin k → F2Vec n, ∏ ω : Fin k → Bool, sgnBool (f (x + ω·h))`.
   - Proves **F1** (`cubeSum_succ_eq_sum_sq`, `cubeSum_nonneg`): last-direction factorization
     `cubeSum (k + 1) f = ∑ h : Fin k → F2Vec n, (∑ x, cubeProd f x h)^2 ≥ 0`.
   - Proves the upper bound `cubeSum k f ≤ (2^n)^(k + 1)` (`cubeSum_le_max`) and exact
     equality characterization `cubeSum k f = (2^n)^(k + 1) ↔ ∀ x h, iterDerivBool h f x = false`.
3. **Exact `𝔽₂`-Degree Characterization & Derivative-Determinant Formula (`Section 3`):**
   - Constructs the unique multilinear `𝔽₂`-polynomial `polyOfF2Fn f : ZModMLPoly 2 n` via
     `PNP.CompositeModulusPolynomialCore.multilinear_mobius_inversion`.
   - Proves **F2** (`cubeSum_eq_max_iff_deg_lt`): for every `k ≥ 1`,
     `cubeSum k f = (2^n)^(k + 1) ↔ (polyOfF2Fn f).degree < k`.
   - Proves the exact degree-`k` derivative-determinant formula
     (`iterDerivZ2_monomial_emb_eq_det`, `iterDerivZ2_poly_degLe_eq_sum_det`): for any
     `P : ZModMLPoly 2 n` with `P.degLe k`,
     `iterDerivZ2 h P.eval x = ∑_{|S| = k} P(S) · det(H_S)` (independent of `x`).
4. **Raw Gowers `U^k` Threshold Predicate `Q_k` (`Section 4`):**
   - Defines `gowersRawProp k : TruthTableProperty` testing
     `2^(2^k) * cubeSum k T ≤ (2^n)^(k + 1)` directly without any small-`n` bypass disjunction,
     and proves that every polynomial of degree `< k` is rejected (`gowersRawThresholdFn_false_of_deg_lt`).

## References & Prior-Art Credits

- W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. 11(3):465–588, 2001,
  `doi:10.1007/s00039-001-0332-9`.
- Emanuele Viola and Avi Wigderson, *Norms, XOR Lemmas, and Lower Bounds for Polynomials and
  Protocols*, Theory Comput. 4(1):137–168, 2008, `doi:10.4086/toc.2008.v004a007`.
- We credit existing Lean 4 real-valued Gowers-norm formalizations in
  `https://github.com/cslib-community/cslib-frontier` (`Fourier/GowersNorm`) and
  `https://github.com/facebookresearch/atlas-lean` (`Additive/GowersNorm`), as well as the
  exact Reed–Muller degree property `isDeg` in `cslib-frontier`
  (`Computability/MCSP/PolynomialBarrier.lean`). This development adds the exact integer
  `cubeSum` formulation, derivative-determinant identity, and `TruthTableProperty` bridge.
-/

namespace PNP.GowersCubeSumF2Core

open scoped BigOperators
open PNP.ConstructiveKarpLipton
open PNP.NaturalProofsBarrier
open PNP.ModularBoundedArith
open PNP.CompositeModulusPolynomialCore

/-! ## Section 1: `𝔽₂ⁿ` Vectors, Sign Encoding, and Truth-Table Bijection -/

/-- `n`-dimensional vector space over `𝔽₂ = ZMod 2`. -/
abbrev F2Vec (n : Nat) := Fin n → ZMod 2

/-- Embed a Boolean into `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Project an element of `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (a : ZMod 2) : Bool :=
  decide (a = 1)

/-- Round-trip `zmod2ToBool (boolToZMod2 b) = b`. -/
@[simp] theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

/-- Round-trip `boolToZMod2 (zmod2ToBool a) = a`. -/
@[simp] theorem boolToZMod2_zmod2ToBool (a : ZMod 2) : boolToZMod2 (zmod2ToBool a) = a := by
  revert a; decide

/-- `boolToZMod2` turns Boolean `xor` into addition in `ZMod 2`. -/
@[simp] theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- `zmod2ToBool` turns addition in `ZMod 2` into Boolean `xor`. -/
@[simp] theorem zmod2ToBool_add (a b : ZMod 2) :
    zmod2ToBool (a + b) = xor (zmod2ToBool a) (zmod2ToBool b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- `zmod2ToBool` sends `0` to `false`. -/
@[simp] theorem zmod2ToBool_zero : zmod2ToBool 0 = false := by decide

/-- `zmod2ToBool` sends `1` to `true`. -/
@[simp] theorem zmod2ToBool_one : zmod2ToBool 1 = true := by decide

/-- `boolToZMod2` is injective. -/
theorem boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro a b h
  have := congrArg zmod2ToBool h
  simpa using this

/-- Characteristic-2 cancellation in `ZMod 2`: `a + a = 0`. -/
@[simp] theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- Characteristic-2 negation in `ZMod 2`: `-a = a`. -/
@[simp] theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  revert a; decide

/-- Characteristic-2 cancellation in `F2Vec n`: `x + x = 0`. -/
@[simp] theorem f2Vec_add_self {n : Nat} (x : F2Vec n) : x + x = 0 := by
  ext i
  exact zmod2_add_self (x i)

/-- Characteristic-2 double shift in `F2Vec n`: `x + h + h = x`. -/
@[simp] theorem f2Vec_add_cancel_right {n : Nat} (x h : F2Vec n) : x + h + h = x := by
  rw [add_assoc, f2Vec_add_self, add_zero]

/-- Exact `{±1}` sign encoding of a Boolean: `false ↦ +1`, `true ↦ -1`. -/
def sgnBool (b : Bool) : Int :=
  if b then -1 else 1

/-- Exact `{±1}` sign encoding of a `ZMod 2` value: `0 ↦ +1`, `1 ↦ -1`. -/
def sgnZMod2 (a : ZMod 2) : Int :=
  sgnBool (zmod2ToBool a)

/-- `sgnBool` turns Boolean `xor` into integer multiplication. -/
@[simp] theorem sgnBool_xor (a b : Bool) : sgnBool (xor a b) = sgnBool a * sgnBool b := by
  cases a <;> cases b <;> rfl

/-- Squaring `sgnBool b` always gives `1`. -/
@[simp] theorem sgnBool_mul_self (b : Bool) : sgnBool b * sgnBool b = 1 := by
  cases b <;> rfl

/-- `sgnBool b` is always at most `1`. -/
theorem sgnBool_le_one (b : Bool) : sgnBool b ≤ 1 := by
  cases b <;> decide

/-- `sgnZMod2` turns addition in `ZMod 2` into integer multiplication. -/
@[simp] theorem sgnZMod2_add (a b : ZMod 2) : sgnZMod2 (a + b) = sgnZMod2 a * sgnZMod2 b := by
  fin_cases a <;> fin_cases b <;> decide

/-- `sgnZMod2 (boolToZMod2 b) = sgnBool b`. -/
@[simp] theorem sgnZMod2_boolToZMod2 (b : Bool) : sgnZMod2 (boolToZMod2 b) = sgnBool b := by
  cases b <;> decide

/-- Canonical equivalence `(Fin n → Bool) ≃ F2Vec n`. -/
def boolVecEquivF2Vec (n : Nat) : (Fin n → Bool) ≃ F2Vec n where
  toFun x i := boolToZMod2 (x i)
  invFun x i := zmod2ToBool (x i)
  left_inv x := by ext i; exact zmod2ToBool_boolToZMod2 (x i)
  right_inv x := by ext i; exact boolToZMod2_zmod2ToBool (x i)

/-- Convert an `F2Vec n` into an `n`-bit `Word` (`List Bool`). -/
def f2VecToWord {n : Nat} (x : F2Vec n) : PNP.NaturalProofsBarrier.Word :=
  List.ofFn (fun i => zmod2ToBool (x i))

/-- `f2VecToWord x` always has exact length `n`. -/
@[simp] theorem f2VecToWord_length {n : Nat} (x : F2Vec n) : (f2VecToWord x).length = n := by
  simp [f2VecToWord]

/-- Convert a `Word` into an `F2Vec n` via `wordAssignment`. -/
def wordToF2Vec (n : Nat) (w : PNP.NaturalProofsBarrier.Word) : F2Vec n :=
  fun i => boolToZMod2 (wordAssignment (m := n) w i)

/-- Left inverse `wordToF2Vec n (f2VecToWord x) = x`. -/
@[simp] theorem wordToF2Vec_f2VecToWord {n : Nat} (x : F2Vec n) :
    wordToF2Vec n (f2VecToWord x) = x := by
  ext i
  simp only [wordToF2Vec, f2VecToWord, wordAssignment, PNP.OracleCircuit.lookup,
    List.getElem?_eq_getElem (by simp : i.val < (List.ofFn (fun j => zmod2ToBool (x j))).length),
    Option.getD_some, List.getElem_ofFn, Fin.eta, boolToZMod2_zmod2ToBool]

/-- Right inverse `f2VecToWord (wordToF2Vec n w) = w` for every `n`-bit word `w`. -/
theorem f2VecToWord_wordToF2Vec {n : Nat} {w : PNP.NaturalProofsBarrier.Word} (hw : w.length = n) :
    f2VecToWord (wordToF2Vec n w) = w := by
  refine List.ext_getElem (by simp [hw]) fun i hi1 hi2 => ?_
  have hin : i < n := by omega
  simp only [f2VecToWord, wordToF2Vec, List.getElem_ofFn, zmod2ToBool_boolToZMod2,
    wordAssignment, PNP.OracleCircuit.lookup, List.getElem?_eq_getElem hi2, Option.getD_some]

/-- Interpret a `2^n`-bit truth-table `Word` as a Boolean function `F2Vec n → Bool`. -/
def tableToF2Fn (n : Nat) (T : PNP.NaturalProofsBarrier.Word) : F2Vec n → Bool :=
  fun x => evalTable n T (f2VecToWord x)

/-- Encode a Boolean function `f : F2Vec n → Bool` as a `2^n`-bit truth-table `Word`. -/
def f2FnToTable (n : Nat) (f : F2Vec n → Bool) : PNP.NaturalProofsBarrier.Word :=
  (wordsOfLen n).map (fun w => f (wordToF2Vec n w))

/-- `f2FnToTable n f` always has length `2 ^ n`. -/
@[simp] theorem f2FnToTable_length (n : Nat) (f : F2Vec n → Bool) :
    (f2FnToTable n f).length = 2 ^ n := by
  simp [f2FnToTable]

/-- `f2FnToTable n f` lies in `allTruthTables n`. -/
theorem f2FnToTable_mem_allTruthTables (n : Nat) (f : F2Vec n → Bool) :
    f2FnToTable n f ∈ allTruthTables n :=
  (mem_allTruthTables_iff n _).mpr (f2FnToTable_length n f)

private theorem evalTable_map_of_mem_words {n : Nat} (g : PNP.NaturalProofsBarrier.Word → Bool)
    {z : PNP.NaturalProofsBarrier.Word} (hz : z ∈ wordsOfLen n) :
    evalTable n ((wordsOfLen n).map g) z = g z := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  have hlen : ((wordsOfLen n).map g).length = 2 ^ n := by
    simp only [List.length_map, wordsOfLen_length]
  have hi1 : i < ((wordsOfLen n).map (evalTable n ((wordsOfLen n).map g))).length := by
    simpa only [List.length_map] using hi
  have hi2 : i < ((wordsOfLen n).map g).length := by
    simpa only [List.length_map] using hi
  have hget := congrArg (fun l => l[i]?) (map_evalTable_eq_of_length (n := n) hlen)
  simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, List.getElem_map] at hget
  exact Option.some.inj hget

/-- Round-trip `tableToF2Fn n (f2FnToTable n f) = f`. -/
@[simp] theorem tableToF2Fn_f2FnToTable (n : Nat) (f : F2Vec n → Bool) :
    tableToF2Fn n (f2FnToTable n f) = f := by
  ext x
  have hmem : f2VecToWord x ∈ wordsOfLen n := (mem_wordsOfLen_iff n _).mpr (f2VecToWord_length x)
  simp only [tableToF2Fn, f2FnToTable, evalTable_map_of_mem_words _ hmem, wordToF2Vec_f2VecToWord]

/-- Round-trip `f2FnToTable n (tableToF2Fn n T) = T` for every `2^n`-bit truth table `T`. -/
theorem f2FnToTable_tableToF2Fn {n : Nat} {T : PNP.NaturalProofsBarrier.Word}
    (hT : T.length = 2 ^ n) : f2FnToTable n (tableToF2Fn n T) = T := by
  have hmap : (wordsOfLen n).map (fun w => tableToF2Fn n T (wordToF2Vec n w)) =
      (wordsOfLen n).map (evalTable n T) := by
    refine List.map_congr_left fun w hw => ?_
    have hlen : w.length = n := (mem_wordsOfLen_iff n w).mp hw
    simp only [tableToF2Fn, f2VecToWord_wordToF2Vec hlen]
  exact hmap.trans (map_evalTable_eq_of_length hT)

/-- Exact cardinality bridge between `NaturalProofsBarrier.uniformHits` over `allTruthTables n`
and `Finset.card` over `F2Vec n → Bool`. -/
theorem uniformHits_eq_card_filter (P : TruthTableProperty) (n : Nat)
    (Pfn : (F2Vec n → Bool) → Bool)
    (hagree : ∀ T : PNP.NaturalProofsBarrier.Word, T.length = 2 ^ n →
      P n T = Pfn (tableToF2Fn n T)) :
    uniformHits P n = (Finset.univ.filter (fun f : F2Vec n → Bool => Pfn f = true)).card := by
  unfold uniformHits
  have hnd : ((allTruthTables n).filter (P n)).Nodup := (allTruthTables_nodup n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun T _ => tableToF2Fn n T) ?_ ?_ ?_
  · intro T hT
    rw [List.mem_toFinset, List.mem_filter] at hT
    have hlen : T.length = 2 ^ n := (mem_allTruthTables_iff n T).mp hT.1
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [← hagree T hlen]; exact hT.2⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [List.mem_toFinset, List.mem_filter] at hT₁ hT₂
    have hlen₁ := (mem_allTruthTables_iff n T₁).mp hT₁.1
    have hlen₂ := (mem_allTruthTables_iff n T₂).mp hT₂.1
    rw [← f2FnToTable_tableToF2Fn hlen₁, ← f2FnToTable_tableToF2Fn hlen₂, heq]
  · intro f hf
    rw [Finset.mem_filter] at hf
    refine ⟨f2FnToTable n f, ?_, tableToF2Fn_f2FnToTable n f⟩
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨f2FnToTable_mem_allTruthTables n f, ?_⟩
    rw [hagree _ (f2FnToTable_length n f), tableToF2Fn_f2FnToTable]
    exact hf.2

/-! ## Section 2: Integer Gowers Cube Sums, F1 Non-Negativity, and F2 Upper Bound -/

/-- Corner `x + ∑_{j < k} ω_j · h_j` of the `k`-dimensional parallelotope `(x, h)`. -/
def cubeCorner {n k : Nat} (x : F2Vec n) (h : Fin k → F2Vec n) (ω : Fin k → Bool) : F2Vec n :=
  x + ∑ j : Fin k, if ω j then h j else 0

/-- Corner product `∏_{ω ∈ {0,1}^k} sgnBool (f (x + ω · h))` of a `k`-dimensional cube. -/
def cubeProd {n k : Nat} (f : F2Vec n → Bool) (x : F2Vec n) (h : Fin k → F2Vec n) : Int :=
  ∏ ω : Fin k → Bool, sgnBool (f (cubeCorner x h ω))

/-- Single directional Boolean derivative `(Δ_h f)(x) = f(x + h) ⊕ f(x)`. -/
def dirDerivBool {n : Nat} (h : F2Vec n) (f : F2Vec n → Bool) : F2Vec n → Bool :=
  fun x => xor (f (x + h)) (f x)

/-- Iterated `k`-fold directional Boolean derivative `Δ_{h_0} ⋯ Δ_{h_{k-1}} f`. -/
def iterDerivBool {n : Nat} : ∀ {k : Nat}, (Fin k → F2Vec n) → (F2Vec n → Bool) → F2Vec n → Bool
  | 0, _, f => f
  | _ + 1, h, f => dirDerivBool (h 0) (iterDerivBool (h ∘ Fin.succ) f)

/-- Integer Gowers `U^k` cube sum `∑_{x, h_1, ..., h_k} ∏_{ω ∈ {0,1}^k} sgnBool (f (x + ω · h))`. -/
def cubeSum (k : Nat) {n : Nat} (f : F2Vec n → Bool) : Int :=
  ∑ x : F2Vec n, ∑ h : Fin k → F2Vec n, cubeProd f x h

/-- Splitting a `(k + 1)`-cube product along direction `h 0`. -/
theorem cubeProd_succ {n k : Nat} (f : F2Vec n → Bool) (x : F2Vec n)
    (h : Fin (k + 1) → F2Vec n) :
    cubeProd f x h = cubeProd f x (h ∘ Fin.succ) * cubeProd f (x + h 0) (h ∘ Fin.succ) := by
  unfold cubeProd
  let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
    { toFun := fun ω => (ω 0, ω ∘ Fin.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun ω => by ext i; refine Fin.cases rfl (fun _ => rfl) i
      right_inv := fun ⟨b, ω'⟩ => by ext <;> simp }
  rw [Fintype.prod_equiv e _ (fun p => sgnBool (f (cubeCorner x h (Fin.cons p.1 p.2)))) (fun ω => by
    change sgnBool (f (cubeCorner x h ω)) = sgnBool (f (cubeCorner x h (e.symm (e ω))))
    rw [e.symm_apply_apply])]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  have hfalse : ∀ ω' : Fin k → Bool,
      cubeCorner x h (Fin.cons false ω') = cubeCorner x (h ∘ Fin.succ) ω' := by
    intro ω'
    simp only [cubeCorner, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true,
      ↓reduceIte, zero_add, Function.comp_apply]
  have htrue : ∀ ω' : Fin k → Bool,
      cubeCorner x h (Fin.cons true ω') = cubeCorner (x + h 0) (h ∘ Fin.succ) ω' := by
    intro ω'
    simp only [cubeCorner, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ↓reduceIte,
      add_assoc, Function.comp_apply]
  simp only [hfalse, htrue, mul_comm]

/-- Exact equivalence between the `2^k`-corner sign product `cubeProd` and the sign of the
`k`-fold iterated directional derivative `iterDerivBool`. -/
theorem cubeProd_eq_sgn_iterDeriv {n : Nat} :
    ∀ {k : Nat} (f : F2Vec n → Bool) (x : F2Vec n) (h : Fin k → F2Vec n),
      cubeProd f x h = sgnBool (iterDerivBool h f x)
  | 0, f, x, h => by
      simp [cubeProd, cubeCorner, iterDerivBool]
  | k + 1, f, x, h => by
      rw [cubeProd_succ, cubeProd_eq_sgn_iterDeriv f x (h ∘ Fin.succ),
        cubeProd_eq_sgn_iterDeriv f (x + h 0) (h ∘ Fin.succ), iterDerivBool, dirDerivBool,
        sgnBool_xor, mul_comm]

/-- Every `cubeProd` takes values in `{-1, +1}`, hence squares to `1`. -/
theorem cubeProd_mul_self {n k : Nat} (f : F2Vec n → Bool) (x : F2Vec n) (h : Fin k → F2Vec n) :
    cubeProd f x h * cubeProd f x h = 1 := by
  rw [cubeProd_eq_sgn_iterDeriv, sgnBool_mul_self]

/-- Every `cubeProd` is bounded above by `1`. -/
theorem cubeProd_le_one {n k : Nat} (f : F2Vec n → Bool) (x : F2Vec n) (h : Fin k → F2Vec n) :
    cubeProd f x h ≤ 1 := by
  rw [cubeProd_eq_sgn_iterDeriv]
  exact sgnBool_le_one _

/-- **F1 (Last-Direction Factorization / Sum of Squares):**
`cubeSum (k + 1) f = ∑_{h : Fin k → F2Vec n} (∑_{x : F2Vec n} cubeProd f x h)^2`. -/
theorem cubeSum_succ_eq_sum_sq (k : Nat) {n : Nat} (f : F2Vec n → Bool) :
    cubeSum (k + 1) f = ∑ h : Fin k → F2Vec n, (∑ x : F2Vec n, cubeProd f x h) ^ 2 := by
  unfold cubeSum
  let e : (Fin (k + 1) → F2Vec n) ≃ F2Vec n × (Fin k → F2Vec n) :=
    { toFun := fun h => (h 0, h ∘ Fin.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun h => by ext i; refine Fin.cases rfl (fun _ => rfl) i
      right_inv := fun ⟨h₀, h'⟩ => by ext <;> simp }
  have hsplit : ∀ x : F2Vec n,
      (∑ h : Fin (k + 1) → F2Vec n, cubeProd f x h) =
        ∑ h₀ : F2Vec n, ∑ h' : Fin k → F2Vec n,
          cubeProd f x h' * cubeProd f (x + h₀) h' := by
    intro x
    rw [Fintype.sum_equiv e _ (fun p => cubeProd f x (Fin.cons p.1 p.2)) (fun h => by
      change cubeProd f x h = cubeProd f x (e.symm (e h))
      rw [e.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h₀ _ => Finset.sum_congr rfl fun h' _ => ?_
    rw [cubeProd_succ]
    simp [Function.comp_def]
  simp_rw [hsplit]
  calc
    (∑ x : F2Vec n, ∑ h₀ : F2Vec n, ∑ h' : Fin k → F2Vec n,
        cubeProd f x h' * cubeProd f (x + h₀) h')
      = ∑ x : F2Vec n, ∑ h' : Fin k → F2Vec n, ∑ h₀ : F2Vec n,
          cubeProd f x h' * cubeProd f (x + h₀) h' :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ h' : Fin k → F2Vec n, ∑ x : F2Vec n, ∑ h₀ : F2Vec n,
          cubeProd f x h' * cubeProd f (x + h₀) h' := Finset.sum_comm
    _ = ∑ h' : Fin k → F2Vec n, (∑ x : F2Vec n, cubeProd f x h') ^ 2 := by
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        exact Fintype.sum_equiv (Equiv.addLeft x) _ (fun y => cubeProd f x h' * cubeProd f y h')
          (fun h₀ => by simp)

/-- **F1 Non-Negativity:** For every `k ≥ 1`, `0 ≤ cubeSum k f`. -/
theorem cubeSum_nonneg {k : Nat} (hk : 1 ≤ k) {n : Nat} (f : F2Vec n → Bool) :
    0 ≤ cubeSum k f := by
  cases k with
  | zero => omega
  | succ m =>
      rw [cubeSum_succ_eq_sum_sq]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Exact cardinality of `F2Vec n`: `Fintype.card (F2Vec n) = 2 ^ n`. -/
@[simp] theorem card_f2Vec (n : Nat) : Fintype.card (F2Vec n) = 2 ^ n := by
  simp [F2Vec]

/-- Exact cardinality of `Fin k → F2Vec n`: `(2 ^ n) ^ k`. -/
@[simp] theorem card_f2Vec_tuple (k n : Nat) :
    Fintype.card (Fin k → F2Vec n) = (2 ^ n) ^ k := by
  simp [F2Vec]

/-- **F2 Upper Bound:** For all `k, n` and every `f : F2Vec n → Bool`,
`cubeSum k f ≤ (2 ^ n) ^ (k + 1)`. -/
theorem cubeSum_le_max (k : Nat) {n : Nat} (f : F2Vec n → Bool) :
    cubeSum k f ≤ ((2 ^ n : Int) ^ (k + 1)) := by
  unfold cubeSum
  calc
    ∑ x : F2Vec n, ∑ h : Fin k → F2Vec n, cubeProd f x h
      ≤ ∑ _x : F2Vec n, ∑ _h : Fin k → F2Vec n, (1 : Int) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun h _ => cubeProd_le_one f x h
    _ = ((2 ^ n : Int) ^ (k + 1)) := by
        simp [pow_succ, mul_comm]

/-- Equality in `cubeSum k f ≤ (2^n)^(k+1)` holds iff every `k`-cube product equals `1`. -/
theorem cubeSum_eq_max_iff_forall_cubeProd_eq_one (k : Nat) {n : Nat} (f : F2Vec n → Bool) :
    cubeSum k f = ((2 ^ n : Int) ^ (k + 1)) ↔
      ∀ (x : F2Vec n) (h : Fin k → F2Vec n), cubeProd f x h = 1 := by
  constructor
  · intro heq x h
    have hsum_pair :
        (∑ p : F2Vec n × (Fin k → F2Vec n), (1 : Int)) =
          ∑ p : F2Vec n × (Fin k → F2Vec n), cubeProd f p.1 p.2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      change (∑ _ : F2Vec n, ∑ _ : Fin k → F2Vec n, (1 : Int)) = cubeSum k f
      rw [heq]
      simp only [Finset.sum_const, Finset.card_univ, card_f2Vec, card_f2Vec_tuple, nsmul_eq_mul,
        mul_one]
      push_cast
      rw [pow_succ, mul_comm]
    have hdiff : ∑ p : F2Vec n × (Fin k → F2Vec n), (1 - cubeProd f p.1 p.2) = 0 := by
      rw [Finset.sum_sub_distrib, ← hsum_pair, sub_self]
    have hzero : 1 - cubeProd f x h = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
        sub_nonneg.mpr (cubeProd_le_one f p.1 p.2)).mp hdiff (x, h) (Finset.mem_univ _)
    omega
  · intro hall
    unfold cubeSum
    simp only [hall, Finset.sum_const, Finset.card_univ, card_f2Vec, card_f2Vec_tuple,
      nsmul_eq_mul, mul_one]
    push_cast
    rw [pow_succ, mul_comm]

/-- Equality in `cubeSum k f ≤ (2^n)^(k+1)` holds iff every `k`-fold directional derivative
vanishes identically. -/
theorem cubeSum_eq_max_iff_forall_iterDeriv_false (k : Nat) {n : Nat} (f : F2Vec n → Bool) :
    cubeSum k f = ((2 ^ n : Int) ^ (k + 1)) ↔
      ∀ (x : F2Vec n) (h : Fin k → F2Vec n), iterDerivBool h f x = false := by
  rw [cubeSum_eq_max_iff_forall_cubeProd_eq_one]
  refine forall₂_congr fun x h => ?_
  rw [cubeProd_eq_sgn_iterDeriv]
  cases iterDerivBool h f x <;> decide

/-- Extensionality of `cubeSum` for pointwise equal Boolean functions. -/
theorem cubeSum_congr {k n : Nat} {f g : F2Vec n → Bool} (h : ∀ x, f x = g x) :
    cubeSum k f = cubeSum k g := by
  have hfg : f = g := funext h
  rw [hfg]

/-- Invariance of `cubeSum` under any additive equivalence `e : F2Vec n₁ ≃+ F2Vec n₂`
(for example, coordinate reindexing). -/
theorem cubeSum_comp_addEquiv {k n₁ n₂ : Nat} (e : F2Vec n₁ ≃+ F2Vec n₂)
    (f : F2Vec n₂ → Bool) :
    cubeSum k (fun x => f (e x)) = cubeSum k f := by
  unfold cubeSum
  refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
  let eTuple : (Fin k → F2Vec n₁) ≃ (Fin k → F2Vec n₂) := Equiv.arrowCongr (Equiv.refl (Fin k)) e.toEquiv
  refine Fintype.sum_equiv eTuple _ _ fun h => ?_
  unfold cubeProd
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hcorner : e (cubeCorner x h ω) = cubeCorner (e.toEquiv x) (eTuple h) ω := by
    simp only [cubeCorner, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    cases ω j
    · exact map_zero e
    · rfl
  dsimp only
  rw [hcorner]

/-! ## Section 3: Exact `𝔽₂`-Polynomial Derivatives, F2 Reed–Muller Theorem, and Determinants -/

/-- Single directional derivative over `ZMod 2`: `(Δ_h g)(x) = g(x + h) + g(x)`. -/
def dirDerivZ2 {n : Nat} (h : F2Vec n) (g : F2Vec n → ZMod 2) : F2Vec n → ZMod 2 :=
  fun x => g (x + h) + g x

/-- Iterated `k`-fold directional derivative over `ZMod 2`. -/
def iterDerivZ2 {n : Nat} : ∀ {k : Nat}, (Fin k → F2Vec n) → (F2Vec n → ZMod 2) → F2Vec n → ZMod 2
  | 0, _, g => g
  | _ + 1, h, g => dirDerivZ2 (h 0) (iterDerivZ2 (h ∘ Fin.succ) g)

/-- `iterDerivZ2` commutes with `boolToZMod2` on Boolean functions. -/
theorem iterDerivZ2_boolToZMod2 {n : Nat} :
    ∀ {k : Nat} (h : Fin k → F2Vec n) (f : F2Vec n → Bool) (x : F2Vec n),
      iterDerivZ2 h (fun y => boolToZMod2 (f y)) x = boolToZMod2 (iterDerivBool h f x)
  | 0, _, _, _ => rfl
  | _ + 1, h, f, x => by
      simp only [iterDerivZ2, iterDerivBool, dirDerivZ2, dirDerivBool, boolToZMod2_xor,
        iterDerivZ2_boolToZMod2]

/-- Additivity of `dirDerivZ2` in the function argument. -/
theorem dirDerivZ2_add {n : Nat} (h : F2Vec n) (g₁ g₂ : F2Vec n → ZMod 2) (x : F2Vec n) :
    dirDerivZ2 h (fun y => g₁ y + g₂ y) x = dirDerivZ2 h g₁ x + dirDerivZ2 h g₂ x := by
  simp only [dirDerivZ2]
  ring

/-- Scalar linearity of `dirDerivZ2`. -/
theorem dirDerivZ2_const_mul {n : Nat} (h : F2Vec n) (c : ZMod 2) (g : F2Vec n → ZMod 2)
    (x : F2Vec n) :
    dirDerivZ2 h (fun y => c * g y) x = c * dirDerivZ2 h g x := by
  simp only [dirDerivZ2]
  ring

/-- Additivity of `iterDerivZ2` in the function argument. -/
theorem iterDerivZ2_add {n : Nat} :
    ∀ {k : Nat} (h : Fin k → F2Vec n) (g₁ g₂ : F2Vec n → ZMod 2) (x : F2Vec n),
      iterDerivZ2 h (fun y => g₁ y + g₂ y) x = iterDerivZ2 h g₁ x + iterDerivZ2 h g₂ x
  | 0, _, _, _, _ => rfl
  | _ + 1, h, g₁, g₂, x => by
      simp only [iterDerivZ2, dirDerivZ2, iterDerivZ2_add]
      ring

/-- Scalar linearity of `iterDerivZ2`. -/
theorem iterDerivZ2_const_mul {n : Nat} :
    ∀ {k : Nat} (h : Fin k → F2Vec n) (c : ZMod 2) (g : F2Vec n → ZMod 2) (x : F2Vec n),
      iterDerivZ2 h (fun y => c * g y) x = c * iterDerivZ2 h g x
  | 0, _, _, _, _ => rfl
  | _ + 1, h, c, g, x => by
      simp only [iterDerivZ2, dirDerivZ2, iterDerivZ2_const_mul]
      ring

/-- `iterDerivZ2` sends the identically zero function to `0`. -/
theorem iterDerivZ2_zero {n : Nat} :
    ∀ {k : Nat} (h : Fin k → F2Vec n) (x : F2Vec n), iterDerivZ2 h (fun _ => 0) x = 0
  | 0, _, _ => rfl
  | _ + 1, h, x => by
      simp only [iterDerivZ2, dirDerivZ2, iterDerivZ2_zero, add_zero]

/-- `iterDerivZ2` commutes with finite sums of functions. -/
theorem iterDerivZ2_sum {n : Nat} {ι : Type*} (s : Finset ι) (k : Nat)
    (h : Fin k → F2Vec n) (g : ι → F2Vec n → ZMod 2) (x : F2Vec n) :
    iterDerivZ2 h (fun y => ∑ a ∈ s, g a y) x = ∑ a ∈ s, iterDerivZ2 h (g a) x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp [iterDerivZ2_zero]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [iterDerivZ2_add, ih]

/-- Square-free monomial `∏_{i ∈ S} x_i` on `F2Vec n`. -/
def monomialF2 {n : Nat} (S : Finset (Fin n)) (x : F2Vec n) : ZMod 2 :=
  ∏ i ∈ S, x i

/-- Evaluation of a `ZModMLPoly 2 n` on `x : F2Vec n` as a linear combination of `monomialF2`. -/
theorem zmodMLPoly_eval_eq_sum_monomial {n : Nat} (P : ZModMLPoly 2 n) (x : F2Vec n) :
    P.eval x = ∑ S : Finset (Fin n), P S * monomialF2 S x := rfl

/-- Evaluating `P.evalBool` on `boolVecEquivF2Vec.symm x` equals `P.eval x`. -/
theorem zmodMLPoly_evalBool_equiv {n : Nat} (P : ZModMLPoly 2 n) (x : F2Vec n) :
    P.evalBool ((boolVecEquivF2Vec n).symm x) = P.eval x := by
  unfold ZModMLPoly.evalBool
  congr 1
  ext i
  exact boolToZMod2_zmod2ToBool (x i)

private theorem zmod2_powerset_sum_eq_ite {n : Nat} (U : Finset (Fin n)) :
    (∑ _B ∈ U.powerset, (1 : ZMod 2)) = if U = ∅ then 1 else 0 := by
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one]
  by_cases hU : U = ∅
  · subst hU; simp
  · simp only [hU, ↓reduceIte]
    have hpos : 1 ≤ U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
    rw [hm, pow_succ, Nat.cast_mul]
    have h2 : ((2 : Nat) : ZMod 2) = 0 := by decide
    rw [h2, mul_zero]

/-- Unique multilinear `𝔽₂`-polynomial representing `f : F2Vec n → Bool`, constructed by
Möbius inversion over `ZMod 2`. -/
def polyOfF2Fn {n : Nat} (f : F2Vec n → Bool) : ZModMLPoly 2 n :=
  fun S => ∑ T ∈ S.powerset, boolToZMod2 (f (fun i => boolToZMod2 (indicatorVec T i)))

/-- `polyOfF2Fn f` evaluates to `boolToZMod2 (f x)` at every `x : F2Vec n`. -/
theorem eval_polyOfF2Fn {n : Nat} (f : F2Vec n → Bool) (x : F2Vec n) :
    (polyOfF2Fn f).eval x = boolToZMod2 (f x) := by
  let U : Finset (Fin n) := Finset.univ.filter fun i => x i = 1
  have hxU : MultilinearPoly.boolVecToRing (R := ZMod 2) (indicatorVec U) = x := by
    ext i
    simp only [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, indicatorVec, U,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hxi := boolToZMod2_zmod2ToBool (x i)
    cases hz : zmod2ToBool (x i) with
    | false =>
        have h0 : x i = 0 := by simpa [hz, boolToZMod2] using hxi.symm
        simp [h0]
    | true =>
        have h1 : x i = 1 := by simpa [hz, boolToZMod2] using hxi.symm
        simp [h1]
  rw [← hxU, eval_indicatorVec_eq_powerset_sum]
  simp only [polyOfF2Fn]
  have hswap : (∑ S ∈ U.powerset, ∑ T ∈ S.powerset,
        boolToZMod2 (f (fun i => boolToZMod2 (indicatorVec T i)))) =
      ∑ T ∈ U.powerset,
        (∑ _S ∈ U.powerset.filter (fun S => T ⊆ S), (1 : ZMod 2)) *
          boolToZMod2 (f (fun i => boolToZMod2 (indicatorVec T i))) := by
    have hlhs : ∀ S ∈ U.powerset,
        (∑ T ∈ S.powerset, boolToZMod2 (f (fun i => boolToZMod2 (indicatorVec T i)))) =
          ∑ T ∈ U.powerset,
            if T ⊆ S then boolToZMod2 (f (fun i => boolToZMod2 (indicatorVec T i))) else 0 := by
      intro S hS
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hTS => ⟨hTS.trans (Finset.mem_powerset.mp hS), hTS⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  rw [hswap]
  have hcount : ∀ T ∈ U.powerset,
      (∑ _S ∈ U.powerset.filter (fun S => T ⊆ S), (1 : ZMod 2)) =
        if T = U then 1 else 0 := by
    intro T hT
    have hTU : T ⊆ U := Finset.mem_powerset.mp hT
    have hbij : (∑ _S ∈ U.powerset.filter (fun S => T ⊆ S), (1 : ZMod 2)) =
        ∑ _B ∈ (U \ T).powerset, (1 : ZMod 2) := by
      refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff hS.1 (Finset.Subset.refl T)
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
      · intro B hB
        rw [Finset.mem_powerset] at hB
        refine ⟨B ∪ T, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset (hB.trans Finset.sdiff_subset) hTU, Finset.subset_union_right⟩
        · exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hB Finset.sdiff_disjoint)
      · intro _ _; rfl
    rw [hbij, zmod2_powerset_sum_eq_ite]
    have hiff : U \ T = ∅ ↔ T = U := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hUT => Finset.Subset.antisymm hTU hUT, fun h => h ▸ Finset.Subset.refl U⟩
    by_cases hEq : T = U
    · simp [hEq]
    · simp [mt hiff.mp hEq, hEq]
  rw [Finset.sum_congr rfl fun T hT => by rw [hcount T hT]]
  rw [Finset.sum_eq_single U]
  · simp only [↓reduceIte, one_mul]
    congr 2
  · intro T _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_powerset_self U) h

/-- Uniqueness of multilinear `𝔽₂`-polynomial representation on `F2Vec n`. -/
theorem zmodMLPoly_eq_of_eval_eq {n : Nat} {P Q : ZModMLPoly 2 n}
    (h : ∀ x : F2Vec n, P.eval x = Q.eval x) : P = Q := by
  refine multilinear_unique_of_evalBool_eq (R := ZMod 2) (n := n) (P := P) (Q := Q) fun v => ?_
  exact h (MultilinearPoly.boolVecToRing v)

/-- `polyOfF2Fn` of the Boolean function induced by `P : ZModMLPoly 2 n` recovers `P`. -/
theorem polyOfF2Fn_eval {n : Nat} (P : ZModMLPoly 2 n) :
    polyOfF2Fn (fun x => zmod2ToBool (P.eval x)) = P := by
  refine zmodMLPoly_eq_of_eval_eq fun x => ?_
  rw [eval_polyOfF2Fn, boolToZMod2_zmod2ToBool]

/-- Product expansion `(x + h)^S = ∑_{A ⊆ S} (∏_{j ∈ S \ A} h_j) · m_A(x)` over `ZMod 2`. -/
theorem monomialF2_add {n : Nat} (S : Finset (Fin n)) (x h : F2Vec n) :
    monomialF2 S (x + h) = ∑ A ∈ S.powerset, (∏ j ∈ S \ A, h j) * monomialF2 A x := by
  simp only [monomialF2, Pi.add_apply, Finset.prod_add]
  refine Finset.sum_congr rfl fun A _ => mul_comm _ _

/-- Exact directional derivative of a square-free monomial `m_S`:
`Δ_h m_S(x) = ∑_{A ⊂neq S} (∏_{j ∈ S \ A} h_j) · m_A(x)`. -/
theorem dirDerivZ2_monomial {n : Nat} (h : F2Vec n) (S : Finset (Fin n)) (x : F2Vec n) :
    dirDerivZ2 h (monomialF2 S) x =
      ∑ A ∈ S.ssubsets, (∏ j ∈ S \ A, h j) * monomialF2 A x := by
  unfold dirDerivZ2
  rw [monomialF2_add]
  have hmem : S ∈ S.powerset := Finset.mem_powerset_self S
  have herase : S.powerset.erase S = S.ssubsets := by
    ext A
    simp [Finset.mem_ssubsets, Finset.ssubset_iff_subset_ne, and_comm]
  rw [← Finset.add_sum_erase _ _ hmem, herase]
  simp only [Finset.sdiff_self, Finset.prod_empty, one_mul]
  rw [add_comm (monomialF2 S x), add_assoc, zmod2_add_self, add_zero]

/-- Commutativity of `dirDerivZ2` with `iterDerivZ2`: placing direction `v` outermost or
innermost produces the same `(k + 1)`-fold derivative. -/
theorem dirDerivZ2_iterDerivZ2_comm {n : Nat} :
    ∀ {k : Nat} (v : F2Vec n) (h : Fin k → F2Vec n) (g : F2Vec n → ZMod 2) (x : F2Vec n),
      dirDerivZ2 v (iterDerivZ2 h g) x = iterDerivZ2 h (dirDerivZ2 v g) x
  | 0, _, _, _, _ => rfl
  | _ + 1, v, h, g, x => by
      change dirDerivZ2 v (dirDerivZ2 (h 0) (iterDerivZ2 (h ∘ Fin.succ) g)) x =
        dirDerivZ2 (h 0) (iterDerivZ2 (h ∘ Fin.succ) (dirDerivZ2 v g)) x
      have hswap : ∀ f : F2Vec n → ZMod 2,
          dirDerivZ2 v (dirDerivZ2 (h 0) f) x = dirDerivZ2 (h 0) (dirDerivZ2 v f) x := by
        intro f
        simp only [dirDerivZ2, add_assoc]
        rw [add_comm v (h 0)]
        ring
      rw [hswap]
      change dirDerivZ2 v (iterDerivZ2 (h ∘ Fin.succ) g) (x + h 0) +
          dirDerivZ2 v (iterDerivZ2 (h ∘ Fin.succ) g) x =
        iterDerivZ2 (h ∘ Fin.succ) (dirDerivZ2 v g) (x + h 0) +
          iterDerivZ2 (h ∘ Fin.succ) (dirDerivZ2 v g) x
      rw [dirDerivZ2_iterDerivZ2_comm, dirDerivZ2_iterDerivZ2_comm]

/-- Degree-drop vanishing: any `k`-fold directional derivative of a monomial of degree `< k`
vanishes identically. -/
theorem iterDerivZ2_monomial_eq_zero_of_card_lt {n : Nat} :
    ∀ {k : Nat} (h : Fin k → F2Vec n) {S : Finset (Fin n)}, S.card < k →
      ∀ x : F2Vec n, iterDerivZ2 h (monomialF2 S) x = 0
  | 0, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | k + 1, h, S, hlt, x => by
      have hcomm : iterDerivZ2 h (monomialF2 S) x =
          iterDerivZ2 (h ∘ Fin.succ) (dirDerivZ2 (h 0) (monomialF2 S)) x := by
        change dirDerivZ2 (h 0) (iterDerivZ2 (h ∘ Fin.succ) (monomialF2 S)) x = _
        exact dirDerivZ2_iterDerivZ2_comm (h 0) (h ∘ Fin.succ) (monomialF2 S) x
      rw [hcomm]
      have hfn : dirDerivZ2 (h 0) (monomialF2 S) =
          fun y => ∑ A ∈ S.ssubsets, (∏ j ∈ S \ A, h 0 j) * monomialF2 A y :=
        funext (dirDerivZ2_monomial (h 0) S)
      rw [hfn, iterDerivZ2_sum]
      refine Finset.sum_eq_zero fun A hA => ?_
      rw [iterDerivZ2_const_mul]
      have hcard : A.card < k := by
        have hltA : A.card < S.card := Finset.card_lt_card (Finset.mem_ssubsets.mp hA)
        omega
      rw [iterDerivZ2_monomial_eq_zero_of_card_lt (h ∘ Fin.succ) hcard x, mul_zero]

/-- Any `k`-fold directional derivative of a polynomial of degree `< k` vanishes identically. -/
theorem iterDerivZ2_poly_eq_zero_of_deg_lt {n k : Nat} {P : ZModMLPoly 2 n}
    (hdeg : P.degree < k) (h : Fin k → F2Vec n) (x : F2Vec n) :
    iterDerivZ2 h (fun y => P.eval y) x = 0 := by
  have hfn : (fun y => P.eval y) = fun y => ∑ S : Finset (Fin n), P S * monomialF2 S y := rfl
  rw [hfn, iterDerivZ2_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [iterDerivZ2_const_mul]
  by_cases hPS : P S = 0
  · simp [hPS]
  · have hcard : S.card < k := Nat.lt_of_le_of_lt (P.card_le_degree_of_ne_zero hPS) hdeg
    rw [iterDerivZ2_monomial_eq_zero_of_card_lt h hcard x, mul_zero]

/-- Standard basis vector `e_i ∈ F2Vec n`. -/
def stdBasisF2 {n : Nat} (i : Fin n) : F2Vec n :=
  fun j => if j = i then 1 else 0

/-- Directional derivative along `e_i` acts as formal partial differentiation `∂/∂x_i` on
monomials: `Δ_{e_i} m_T = m_{T \ {i}}` if `i ∈ T`, and `0` otherwise. -/
theorem dirDerivZ2_stdBasis_monomial {n : Nat} (i : Fin n) (T : Finset (Fin n)) (x : F2Vec n) :
    dirDerivZ2 (stdBasisF2 i) (monomialF2 T) x =
      if i ∈ T then monomialF2 (T.erase i) x else 0 := by
  by_cases hi : i ∈ T
  · simp only [hi, ↓reduceIte, dirDerivZ2, monomialF2]
    rw [← Finset.mul_prod_erase T _ hi, ← Finset.mul_prod_erase T _ hi]
    have hrest : (∏ j ∈ T.erase i, (x + stdBasisF2 i) j) = ∏ j ∈ T.erase i, x j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [stdBasisF2, hne]
    rw [hrest]
    simp only [Pi.add_apply, stdBasisF2, ↓reduceIte]
    have hcoeff : (x i + 1) * (∏ j ∈ T.erase i, x j) + x i * (∏ j ∈ T.erase i, x j) =
        (x i + x i + 1) * (∏ j ∈ T.erase i, x j) := by ring
    rw [hcoeff, zmod2_add_self, zero_add, one_mul]
  · simp only [hi, ↓reduceIte, dirDerivZ2, monomialF2]
    have hsame : (∏ j ∈ T, (x + stdBasisF2 i) j) = ∏ j ∈ T, x j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [stdBasisF2, hne]
    rw [hsame, zmod2_add_self]

/-- Iterated partial differentiation along distinct coordinates `idx : Fin k ↪ Fin n`
extracts the cofactor monomial `m_{T \ range idx}` when `range idx ⊆ T` and `0` otherwise. -/
theorem iterDerivZ2_stdBasis_monomial {n : Nat} :
    ∀ {k : Nat} (idx : Fin k ↪ Fin n) (T : Finset (Fin n)) (x : F2Vec n),
      iterDerivZ2 (fun j => stdBasisF2 (idx j)) (monomialF2 T) x =
        if Finset.univ.map idx ⊆ T then monomialF2 (T \ Finset.univ.map idx) x else 0
  | 0, _, T, x => by
      simp [iterDerivZ2]
  | k + 1, idx, T, x => by
      let idx' : Fin k ↪ Fin n := (Fin.succEmb k).trans idx
      have hcomp : (fun j : Fin (k + 1) => stdBasisF2 (idx j)) ∘ Fin.succ =
          fun j : Fin k => stdBasisF2 (idx' j) := rfl
      change dirDerivZ2 (stdBasisF2 (idx 0))
          (iterDerivZ2 ((fun j => stdBasisF2 (idx j)) ∘ Fin.succ) (monomialF2 T)) x = _
      rw [hcomp]
      have hfn : iterDerivZ2 (fun j => stdBasisF2 (idx' j)) (monomialF2 T) =
          fun y => if Finset.univ.map idx' ⊆ T then monomialF2 (T \ Finset.univ.map idx') y else 0 :=
        funext (iterDerivZ2_stdBasis_monomial idx' T)
      rw [hfn]
      have hmap_eq : Finset.univ.map idx = insert (idx 0) (Finset.univ.map idx') := by
        ext a
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, idx',
          Function.Embedding.trans_apply]
        constructor
        · rintro ⟨j, rfl⟩
          refine Fin.cases (Or.inl rfl) (fun r => Or.inr ⟨r, rfl⟩) j
        · rintro (rfl | ⟨r, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨r.succ, rfl⟩
      have hnotmem : idx 0 ∉ Finset.univ.map idx' := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, idx', Function.Embedding.trans_apply,
          not_exists]
        intro r hr
        have h0 := idx.injective hr
        exact Fin.succ_ne_zero r h0
      by_cases hsub' : Finset.univ.map idx' ⊆ T
      · simp only [hsub', ↓reduceIte, dirDerivZ2_stdBasis_monomial]
        have hmem_iff : idx 0 ∈ T \ Finset.univ.map idx' ↔ idx 0 ∈ T := by
          simp [Finset.mem_sdiff, hnotmem]
        have hsub_iff : Finset.univ.map idx ⊆ T ↔ idx 0 ∈ T := by
          rw [hmap_eq, Finset.insert_subset_iff]
          exact ⟨fun h => h.1, fun h => ⟨h, hsub'⟩⟩
        by_cases hi : idx 0 ∈ T
        · simp only [hmem_iff.mpr hi, hsub_iff.mpr hi, ↓reduceIte]
          congr 1
          rw [hmap_eq]
          ext a
          simp [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
          tauto
        · simp [mt hmem_iff.mp hi, mt hsub_iff.mp hi]
      · have hnot : ¬(Finset.univ.map idx ⊆ T) := by
          rw [hmap_eq, Finset.insert_subset_iff]
          exact fun h => hsub' h.2
        simp only [hsub', hnot, ↓reduceIte, dirDerivZ2, add_zero]

/-- **F2 (Exact Reed–Muller Characterization of Maximal Cube Sum):**
For every `k ≥ 1`, `n : Nat`, and `f : F2Vec n → Bool`:
`cubeSum k f = (2^n)^(k + 1) ↔ (polyOfF2Fn f).degree < k`. -/
theorem cubeSum_eq_max_iff_deg_lt {k : Nat} (hk : 1 ≤ k) {n : Nat} (f : F2Vec n → Bool) :
    cubeSum k f = ((2 ^ n : Int) ^ (k + 1)) ↔ (polyOfF2Fn f).degree < k := by
  rw [cubeSum_eq_max_iff_forall_iterDeriv_false]
  constructor
  · intro hall
    have hdegLe : (polyOfF2Fn f).degLe (k - 1) := by
      intro S hS
      have hkS : k ≤ S.card := by omega
      obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hkS
      let idx : Fin k ↪ Fin n :=
        (A.orderIsoOfFin hAcard).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
      have hmapA : Finset.univ.map idx = A := by
        ext a
        simp only [Finset.mem_map, Finset.mem_univ, true_and, idx, Function.Embedding.trans_apply,
          Equiv.toEmbedding_apply, Function.Embedding.subtype_apply]
        constructor
        · rintro ⟨j, rfl⟩
          exact (A.orderIsoOfFin hAcard j).2
        · intro ha
          exact ⟨(A.orderIsoOfFin hAcard).symm ⟨a, ha⟩, by simp⟩
      let Q : ZModMLPoly 2 n := fun U =>
        if Disjoint U A then polyOfF2Fn f (U ∪ A) else 0
      have hQeval : ∀ x : F2Vec n, Q.eval x = 0 := by
        intro x
        have hzero : iterDerivZ2 (fun j => stdBasisF2 (idx j)) (fun y => (polyOfF2Fn f).eval y) x = 0 := by
          have hfn : (fun y => (polyOfF2Fn f).eval y) = fun y => boolToZMod2 (f y) :=
            funext (eval_polyOfF2Fn f)
          rw [hfn, iterDerivZ2_boolToZMod2, hall x _, boolToZMod2]
          rfl
        rw [← hzero, zmodMLPoly_eval_eq_sum_monomial]
        have hfn : (fun y => (polyOfF2Fn f).eval y) =
            fun y => ∑ T : Finset (Fin n), polyOfF2Fn f T * monomialF2 T y := rfl
        rw [hfn, iterDerivZ2_sum]
        have hterm : ∀ T : Finset (Fin n),
            iterDerivZ2 (fun j => stdBasisF2 (idx j))
              (fun y => polyOfF2Fn f T * monomialF2 T y) x =
            if A ⊆ T then polyOfF2Fn f T * monomialF2 (T \ A) x else 0 := by
          intro T
          rw [iterDerivZ2_const_mul, iterDerivZ2_stdBasis_monomial, hmapA]
          split_ifs <;> simp
        simp_rw [hterm]
        rw [← Finset.sum_filter]
        have hQsum : (∑ U : Finset (Fin n), Q U * monomialF2 U x) =
            ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => Disjoint U A),
              polyOfF2Fn f (U ∪ A) * monomialF2 U x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun U _ => ?_
          simp only [Q]
          split_ifs <;> simp
        rw [hQsum]
        refine Finset.sum_bij (fun U _ => U ∪ A) ?_ ?_ ?_ ?_
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
          exact Finset.subset_union_right
        · intro U₁ hU₁ U₂ hU₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU₁ hU₂
          have h1 : (U₁ ∪ A) \ A = U₁ := Finset.union_sdiff_cancel_right hU₁
          have h2 : (U₂ ∪ A) \ A = U₂ := Finset.union_sdiff_cancel_right hU₂
          rw [← h1, ← h2, heq]
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          refine ⟨T \ A, ?_, Finset.sdiff_union_of_subset hT⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.sdiff_disjoint
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
          rw [Finset.union_sdiff_cancel_right hU]
      have hQzero : Q = 0 := zmodMLPoly_eq_of_eval_eq (fun x => by rw [hQeval x]; simp [MultilinearPoly.eval])
      have hSdisj : Disjoint (S \ A) A := Finset.sdiff_disjoint
      have hQS := congrFun hQzero (S \ A)
      simp only [Q, hSdisj, ↓reduceIte, Finset.sdiff_union_of_subset hAS, Pi.zero_apply] at hQS
      exact hQS
    have hle := (polyOfF2Fn f).degree_le_of_degLe hdegLe
    omega
  · intro hdeg x h
    have hz := iterDerivZ2_poly_eq_zero_of_deg_lt hdeg h x
    have hfn : (fun y => (polyOfF2Fn f).eval y) = fun y => boolToZMod2 (f y) :=
      funext (eval_polyOfF2Fn f)
    rw [hfn, iterDerivZ2_boolToZMod2] at hz
    exact boolToZMod2_injective hz

/-- The `k × k` direction submatrix `H_e(i, j) = h_i(e_j)` associated to an embedding
`e : Fin k ↪ Fin n`. -/
def dirSubmatrixEmb {k n : Nat} (h : Fin k → F2Vec n) (e : Fin k ↪ Fin n) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  fun i j => h i (e j)

/-- Exact `k`-fold derivative of a degree-`k` monomial equals the `𝔽₂`-determinant of the
restricted direction matrix `dirSubmatrixEmb h e` (independent of `x`). -/
theorem iterDerivZ2_monomial_emb_eq_det {n : Nat} :
    ∀ {k : Nat} (h : Fin k → F2Vec n) (e : Fin k ↪ Fin n) (x : F2Vec n),
      iterDerivZ2 h (monomialF2 (Finset.univ.map e)) x = (dirSubmatrixEmb h e).det
  | 0, _, _, _ => by
      simp [iterDerivZ2, monomialF2]
  | k + 1, h, e, x => by
      let S := Finset.univ.map e
      have hcomm : iterDerivZ2 h (monomialF2 S) x =
          iterDerivZ2 (h ∘ Fin.succ) (dirDerivZ2 (h 0) (monomialF2 S)) x := by
        change dirDerivZ2 (h 0) (iterDerivZ2 (h ∘ Fin.succ) (monomialF2 S)) x = _
        exact dirDerivZ2_iterDerivZ2_comm (h 0) (h ∘ Fin.succ) (monomialF2 S) x
      rw [hcomm]
      have hfn : dirDerivZ2 (h 0) (monomialF2 S) =
          fun y => ∑ A ∈ S.ssubsets, (∏ j ∈ S \ A, h 0 j) * monomialF2 A y :=
        funext (dirDerivZ2_monomial (h 0) S)
      rw [hfn, iterDerivZ2_sum]
      have hcardS : S.card = k + 1 := by simp [S]
      have hsplit : (∑ A ∈ S.ssubsets, iterDerivZ2 (h ∘ Fin.succ)
            (fun y => (∏ j ∈ S \ A, h 0 j) * monomialF2 A y) x) =
          ∑ A ∈ S.ssubsets.filter (fun A => A.card = k),
            (∏ j ∈ S \ A, h 0 j) * iterDerivZ2 (h ∘ Fin.succ) (monomialF2 A) x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [iterDerivZ2_const_mul]
        have hltA : A.card < k + 1 := hcardS ▸ Finset.card_lt_card (Finset.mem_ssubsets.mp hA)
        by_cases hAk : A.card = k
        · simp [hAk]
        · have hlt : A.card < k := by omega
          simp [hAk, iterDerivZ2_monomial_eq_zero_of_card_lt (h ∘ Fin.succ) hlt x]
      rw [hsplit, Matrix.det_succ_row_zero]
      symm
      refine Finset.sum_bij (fun j _ => S.erase (e j)) ?_ ?_ ?_ ?_
      · intro j _
        have hmem : e j ∈ S := Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
        rw [Finset.mem_filter, Finset.mem_ssubsets]
        refine ⟨Finset.erase_ssubset hmem, ?_⟩
        rw [Finset.card_erase_of_mem hmem, hcardS]
        omega
      · intro j₁ _ j₂ _ heq
        by_contra hne
        have hmem₁ : e j₁ ∈ S := Finset.mem_map.mpr ⟨j₁, Finset.mem_univ j₁, rfl⟩
        have hne_val : e j₁ ≠ e j₂ := fun h => hne (e.injective h)
        have hmem_rhs : e j₁ ∈ S.erase (e j₂) := Finset.mem_erase.mpr ⟨hne_val, hmem₁⟩
        rw [← heq] at hmem_rhs
        exact (Finset.mem_erase.mp hmem_rhs).1 rfl
      · intro A hA
        rw [Finset.mem_filter, Finset.mem_ssubsets] at hA
        have hsub : A ⊆ S := hA.1.subset
        have hdiff_card : (S \ A).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcardS, hA.2]; omega
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have haS : a ∈ S := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)).1
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp haS
        refine ⟨j, Finset.mem_univ j, ?_⟩
        ext b
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hne, hbS⟩
          by_contra hbA
          have hbm : b ∈ S \ A := Finset.mem_sdiff.mpr ⟨hbS, hbA⟩
          rw [ha_eq, Finset.mem_singleton] at hbm
          exact hne hbm
        · intro hbA
          refine ⟨?_, hsub hbA⟩
          intro heqb
          have hnotA := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self (e j))).2
          exact hnotA (heqb ▸ hbA)
      · intro j _
        have hneg1 : (-1 : ZMod 2) ^ (j : Nat) = 1 := by
          have : (-1 : ZMod 2) = 1 := by decide
          rw [this, one_pow]
        have hmem : e j ∈ S := Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have hsdiff : S \ S.erase (e j) = {e j} := by
          ext a
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
          by_cases ha : a = e j
          · subst ha; simp [hmem]
          · simp [ha]
        let ej : Fin k ↪ Fin n := (Fin.succAboveEmb j).trans e
        have hmap_ej : Finset.univ.map ej = S.erase (e j) := by
          ext a
          simp only [Finset.mem_map, Finset.mem_univ, true_and, ej, Function.Embedding.trans_apply,
            Fin.succAboveEmb_apply, Finset.mem_erase, S]
          constructor
          · rintro ⟨r, rfl⟩
            exact ⟨fun h => Fin.succAbove_ne j r (e.injective h), ⟨j.succAbove r, rfl⟩⟩
          · rintro ⟨hne, ⟨i, rfl⟩⟩
            have hij : i ≠ j := fun h => hne (congrArg e h)
            obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
            exact ⟨r, rfl⟩
        rw [hneg1, one_mul, hsdiff, Finset.prod_singleton, ← hmap_ej]
        rw [iterDerivZ2_monomial_emb_eq_det (h ∘ Fin.succ) ej x]
        rfl

/-- Canonical `k × k` direction submatrix `H_S` for a `k`-element subset `S ⊆ Fin n`. -/
def dirSubmatrix {k n : Nat} (h : Fin k → F2Vec n) (S : Finset (Fin n)) (hS : S.card = k) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  dirSubmatrixEmb h ((S.orderIsoOfFin hS).toEquiv.toEmbedding.trans (Function.Embedding.subtype _))

/-- Exact `k`-fold derivative of `monomialF2 S` (`|S| = k`) equals `(dirSubmatrix h S hS).det`. -/
theorem iterDerivZ2_monomial_eq_det {k n : Nat} (h : Fin k → F2Vec n)
    (S : Finset (Fin n)) (hS : S.card = k) (x : F2Vec n) :
    iterDerivZ2 h (monomialF2 S) x = (dirSubmatrix h S hS).det := by
  let e : Fin k ↪ Fin n :=
    (S.orderIsoOfFin hS).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have hmap : Finset.univ.map e = S := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨j, rfl⟩; exact (S.orderIsoOfFin hS j).2
    · intro ha; exact ⟨(S.orderIsoOfFin hS).symm ⟨a, ha⟩, by simp⟩
  rw [dirSubmatrix, ← iterDerivZ2_monomial_emb_eq_det h e x, hmap]

/-- **Exact Degree-`k` Polynomial Derivative-Determinant Identity:**
For every `P : ZModMLPoly 2 n` of degree `≤ k`, its `k`-fold directional derivative is
independent of `x` and equals `∑_{|S| = k} P(S) · det(H_S)`. -/
theorem iterDerivZ2_poly_degLe_eq_sum_det {k n : Nat} {P : ZModMLPoly 2 n} (hdeg : P.degLe k)
    (h : Fin k → F2Vec n) (x : F2Vec n) :
    iterDerivZ2 h (fun y => P.eval y) x =
      ∑ S : {S : Finset (Fin n) // S.card = k}, P S.1 * (dirSubmatrix h S.1 S.2).det := by
  have hfn : (fun y => P.eval y) = fun y => ∑ S : Finset (Fin n), P S * monomialF2 S y := rfl
  rw [hfn, iterDerivZ2_sum]
  have hfilt : (∑ S : Finset (Fin n), iterDerivZ2 h (fun y => P S * monomialF2 S y) x) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
        P S * iterDerivZ2 h (monomialF2 S) x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [iterDerivZ2_const_mul]
    by_cases hcard : S.card = k
    · simp [hcard]
    · simp only [hcard, ↓reduceIte]
      rcases Nat.lt_or_gt_of_ne hcard with hlt | hgt
      · rw [iterDerivZ2_monomial_eq_zero_of_card_lt h hlt x, mul_zero]
      · rw [hdeg S hgt, zero_mul]
  rw [hfilt, Finset.sum_subtype (Finset.univ.filter fun S : Finset (Fin n) => S.card = k)
    (p := fun S => S.card = k) (fun S => by simp)
    (fun S => P S * iterDerivZ2 h (monomialF2 S) x)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [iterDerivZ2_monomial_eq_det h S.1 S.2 x]

/-! ## Section 4: Raw Gowers `U^k` Threshold Predicate `Q_k` -/

/-- Raw Gowers `U^k` threshold test on `f : F2Vec n → Bool`:
`2^(2^k) * cubeSum k f ≤ (2^n)^(k + 1)` (i.e. `‖f‖_{U^k} ≤ 1/2`). -/
def gowersRawThresholdFn (k n : Nat) (f : F2Vec n → Bool) : Bool :=
  decide ((2 ^ (2 ^ k) : Int) * cubeSum k f ≤ (2 ^ n : Int) ^ (k + 1))

/-- Raw Gowers `U^k` truth-table property `Q_k : TruthTableProperty` (with NO small-`n`
bypass disjunction): accepts a `2^n`-bit truth table `T` iff
`2^(2^k) * cubeSum k T ≤ (2^n)^(k + 1)`. -/
def gowersRawProp (k : Nat) : TruthTableProperty :=
  fun n T => gowersRawThresholdFn k n (tableToF2Fn n T)

/-- Unfolding characterization of `gowersRawProp k n T = true`. -/
theorem gowersRawProp_eq_true_iff (k n : Nat) (T : PNP.NaturalProofsBarrier.Word) :
    gowersRawProp k n T = true ↔
      (2 ^ (2 ^ k) : Int) * cubeSum k (tableToF2Fn n T) ≤ (2 ^ n : Int) ^ (k + 1) := by
  simp [gowersRawProp, gowersRawThresholdFn]

/-- Exact hit count of `gowersRawProp k` on slice `n` as a `Finset.card` over `F2Vec n → Bool`. -/
theorem uniformHits_gowersRawProp (k n : Nat) :
    uniformHits (gowersRawProp k) n =
      (Finset.univ.filter (fun f : F2Vec n → Bool => gowersRawThresholdFn k n f = true)).card :=
  uniformHits_eq_card_filter (gowersRawProp k) n (gowersRawThresholdFn k n) (fun _ _ => rfl)

/-- **Usefulness Against `RM(k - 1, n)`:** Every Boolean function of `𝔽₂`-degree `< k`
achieves maximal cube sum `(2^n)^(k + 1)` and is therefore unconditionally rejected by `Q_k`. -/
theorem gowersRawThresholdFn_false_of_deg_lt {k : Nat} (hk : 1 ≤ k) {n : Nat}
    (f : F2Vec n → Bool) (hdeg : (polyOfF2Fn f).degree < k) :
    gowersRawThresholdFn k n f = false := by
  simp only [gowersRawThresholdFn, decide_eq_false_iff_not, not_le]
  rw [(cubeSum_eq_max_iff_deg_lt hk f).mpr hdeg]
  have hNpos : (0 : Int) < (2 ^ n : Int) ^ (k + 1) := by positivity
  have h2k : (2 : Int) ≤ (2 ^ (2 ^ k) : Int) := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hle : (2 : Nat) ^ 1 ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide) hpow
    exact_mod_cast hle
  nlinarith

end PNP.GowersCubeSumF2Core

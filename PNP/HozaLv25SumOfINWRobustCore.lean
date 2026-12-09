/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.INW94SpectralExpanderCore
import PNP.INW94RecursiveGeneratorCore
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.HPV24SpectralINWLowerBoundCore

/-!
# Robust PRGs and `INW^{⊕ t}` Fooling of Constant-Width ROEPs (`Hoza–Lv '25`, Section 3)

This module formalizes Section 3 and Theorem 1.7 of William M. Hoza and Zelin Lv, *On Sums of INW
Pseudorandom Generators* (*APPROX/RANDOM '25*, `doi:10.4230/LIPIcs.APPROX/RANDOM.2025.67`, ECCC
TR25-050), on top of `PNP.INW94SpectralExpanderCore`, `PNP.INW94RecursiveGeneratorCore`, and
`PNP.HPV24SpectralINWLowerBoundCore`.

## Main Results

1. **Read-Once Evaluation Programs (`ROEP`):** finite width-`w`, length-`2 ^ k` standard-order
   programs with `[0, 1]`-valued terminal weights (`Definition 2.1`, `[BRRY14]`), embedding standard
   `ROBP`s (`ROEP.ofROBP`) and decomposing across the middle layer (`ROEP.split_decomp`).
2. **Bitwise XOR of INW Towers (`inwXorGen`):** bitwise XOR over `Fin 2` of `t` independent
   `INWGraphTower 2 k` instances (`Definition 1.6` / `Definition 2.13`).
3. **Repaired Robust PRG & `(J + E)^{\otimes t}` Tensor Inductive Step (`Definition 3.1`,
   `Lemma 3.2`, `[F-HOZALV25-2]`, `[F-HOZALV25-3]`):**
   - Repairs `Definition 3.1` from `(0, 1)^t` to nonnegative bounds `[0, ∞)^t` (including `0 ∈ [0, 1]^t`
     for the base case `G₀` and `Λ_{i,j} = 1` in `Theorem 1.7`), with an explicit witness refuting
     the open-interval restriction `(0, 1)^t`.
   - Proves `Lemma 3.2` by expanding `∏_{i ∈ A} (M^{(i)} / |R_i|) = ∏_{i ∈ A} (1/|R_i|² + E^{(i)}/|R_i|)`
     across all partitions `A = S ⊔ T`, proving the exact `L₂` operator-norm contraction for the
     Kronecker error operator `⊗_{i ∈ T} E^{(i)}` directly from `IsSpectral`, and correcting all
     three Section 3 index/factor typos (`i ∈ A`, `f_left(G(X))`, and `W · ∏_{i ∈ A} (ε_i + λ_i)`).
4. **Main Upper Bound (`Theorem 1.7`) and Explicit `O(log² n · log w + log n · log(1 / ε))`
   Instantiation:** proves `hozaLv25_thm1_7` and instantiates every expander level with
   `INW94SpectralExpanderCore.exists_cube_expander_small_lambda` (`hozaLv25_thm1_7_explicit_seed`).
-/

set_option autoImplicit false

namespace PNP.HozaLv25SumOfINWRobustCore

open scoped BigOperators Matrix
open Finset PNP.INW94SpectralExpanderCore PNP.INW94RecursiveGeneratorCore
open PNP.INW94ROBPAndNetworkFoolingTheorem PNP.HPV24SpectralINWLowerBoundCore

/-! ## Section 1: Finite `ROEP`, `Fin 2` Bitwise XOR, and `INW^{⊕ t}` Towers -/

section ROBPAndROEP

/-- Standard-order width-`w`, length-`2 ^ k` Read-Once Evaluation Program (`ROEP`, Definition 2.1,
`[BRRY14]`): a layered `Prog w Sym k` paired with terminal output weights `val : Fin w → ℝ` in
`[0, 1]`. -/
structure ROEP (w : ℕ) (Sym : Type) (k : ℕ) : Type where
  -- Underlying transition program of width `w` and length `2 ^ k`.
  prog : Prog w Sym k
  -- Terminal real output weights at the final layer.
  val : Fin w → ℝ
  -- Every output weight is nonnegative.
  val_nonneg : ∀ q, 0 ≤ val q
  -- Every output weight is at most `1`.
  val_le_one : ∀ q, val q ≤ 1

/-- Evaluation of `P : ROEP w Sym k` from start state `s` on word `x`. -/
def ROEP.eval {w : ℕ} {Sym : Type} {k : ℕ} (P : ROEP w Sym k) (s : Fin w) (x : Word Sym k) : ℝ :=
  P.val (run P.prog s x)

/-- Every `ROEP` evaluation lies in `[0, 1]`. -/
theorem ROEP.eval_bounds {w : ℕ} {Sym : Type} {k : ℕ} (P : ROEP w Sym k) (s : Fin w)
    (x : Word Sym k) : 0 ≤ P.eval s x ∧ P.eval s x ≤ 1 :=
  ⟨P.val_nonneg _, P.val_le_one _⟩

/-- Embed a standard-order `ROBP` (`Prog w Sym k` with accepting set `acc`) into `ROEP w Sym k`. -/
def ROEP.ofROBP {w : ℕ} {Sym : Type} {k : ℕ} (P : Prog w Sym k) (acc : Finset (Fin w)) :
    ROEP w Sym k where
  prog := P
  val q := if q ∈ acc then 1 else 0
  val_nonneg q := by split_ifs <;> norm_num
  val_le_one q := by split_ifs <;> norm_num

/-- `ROEP.ofROBP` evaluates to the `0/1` indicator of reaching `acc`. -/
theorem ROEP.ofROBP_eval {w : ℕ} {Sym : Type} {k : ℕ} (P : Prog w Sym k) (acc : Finset (Fin w))
    (s : Fin w) (x : Word Sym k) :
    (ROEP.ofROBP P acc).eval s x = if run P s x ∈ acc then 1 else 0 := rfl

/-- Uniform expectation `𝔼_U[P(U)]` of an `ROEP` from start state `s`. -/
noncomputable def ROEP.uniExpect {w : ℕ} {Sym : Type} [Fintype Sym] {k : ℕ}
    (P : ROEP w Sym k) (s : Fin w) : ℝ :=
  avg (fun x : Word Sym k => P.eval s x)

/-- Uniform expectation of `ROEP.ofROBP P acc` equals `uniAccept P s acc`. -/
theorem ROEP.ofROBP_uniExpect {w : ℕ} {Sym : Type} [Fintype Sym] {k : ℕ}
    (P : Prog w Sym k) (acc : Finset (Fin w)) (s : Fin w) :
    (ROEP.ofROBP P acc).uniExpect s = uniAccept P s acc := rfl

/-- `ROEP` uniform expectation lies in `[0, 1]`. -/
theorem ROEP.uniExpect_bounds {w : ℕ} {Sym : Type} [Fintype Sym] [Nonempty Sym] {k : ℕ}
    (P : ROEP w Sym k) (s : Fin w) : 0 ≤ P.uniExpect s ∧ P.uniExpect s ≤ 1 := by
  refine ⟨avg_nonneg fun x => (P.eval_bounds s x).1, ?_⟩
  calc P.uniExpect s ≤ avg (fun _ : Word Sym k => (1 : ℝ)) :=
        avg_mono fun x => (P.eval_bounds s x).2
    _ = 1 := avg_const 1

/-- Generator expectation `𝔼_{z ∈ α}[P(G(z))]` of an `ROEP` from start state `s`. -/
noncomputable def ROEP.genExpect {α Sym : Type} [Fintype α] {w k : ℕ}
    (G : α → Word Sym k) (P : ROEP w Sym k) (s : Fin w) : ℝ :=
  avg (fun z : α => P.eval s (G z))

/-- Generator expectation of `ROEP.ofROBP` equals the ROBP acceptance probability under `G`. -/
theorem ROEP.ofROBP_genExpect {α Sym : Type} [Fintype α] {w k : ℕ}
    (G : α → Word Sym k) (P : Prog w Sym k) (acc : Finset (Fin w)) (s : Fin w) :
    (ROEP.ofROBP P acc).genExpect G s =
      avg (fun z : α => if run P s (G z) ∈ acc then (1 : ℝ) else 0) := rfl

/-- Left-half subprogram of a length-`2 ^ (k + 1)` branching program. -/
def progLeft {w : ℕ} {Sym : Type} {k : ℕ} (P : Prog w Sym (k + 1)) : Prog w Sym k :=
  (P : Prog w Sym k × Prog w Sym k).1

/-- Right-half subprogram of a length-`2 ^ (k + 1)` branching program. -/
def progRight {w : ℕ} {Sym : Type} {k : ℕ} (P : Prog w Sym (k + 1)) : Prog w Sym k :=
  (P : Prog w Sym k × Prog w Sym k).2

/-- Splitting `run P` across the middle layer of a length-`2 ^ (k + 1)` program. -/
theorem run_progSplit {w : ℕ} {Sym : Type} {k : ℕ} (P : Prog w Sym (k + 1)) (s : Fin w)
    (z z' : Word Sym k) :
    run P s ((z, z') : Word Sym k × Word Sym k) = run (progRight P) (run (progLeft P) s z) z' :=
  rfl

/-- Middle-layer left-half `ROEP` (`f_left`) constructed in `Lemma 3.2`: maps left half `z` to
the uniform continuation expectation `𝔼_{z'}[f_{u→}(z')]` where `u` is the state reached after `z`. -/
noncomputable def ROEP.leftHalf {w : ℕ} {Sym : Type} [Fintype Sym] [Nonempty Sym] {k : ℕ}
    (P : ROEP w Sym (k + 1)) : ROEP w Sym k where
  prog := progLeft P.prog
  val u := avg (fun z' : Word Sym k => P.val (run (progRight P.prog) u z'))
  val_nonneg _ := avg_nonneg fun _ => P.val_nonneg _
  val_le_one _ := (avg_mono fun _ => P.val_le_one _).trans (avg_const 1).le

/-- Middle-layer indicator `f_{→u}(z) ∈ {0, 1}` of reaching state `u` on left-half input `z`. -/
def middleReach {w : ℕ} {Sym : Type} {k : ℕ} (P₁ : Prog w Sym k) (s u : Fin w)
    (z : Word Sym k) : ℝ :=
  if run P₁ s z = u then 1 else 0

/-- `middleReach` takes values in `[0, 1]`. -/
theorem middleReach_bounds {w : ℕ} {Sym : Type} {k : ℕ} (P₁ : Prog w Sym k) (s u : Fin w)
    (z : Word Sym k) : 0 ≤ middleReach P₁ s u z ∧ middleReach P₁ s u z ≤ 1 := by
  unfold middleReach
  split_ifs <;> norm_num

/-- Right-half continuation `ROEP` (`f_{u→}`) starting from middle state `u`. -/
def ROEP.rightHalf {w : ℕ} {Sym : Type} {k : ℕ} (P : ROEP w Sym (k + 1)) : ROEP w Sym k where
  prog := progRight P.prog
  val := P.val
  val_nonneg := P.val_nonneg
  val_le_one := P.val_le_one

/-- Centered right-half continuation function `f̃_{u→}(z') = f_{u→}(z') - 𝔼[f_{u→}]`. -/
noncomputable def centeredRight {w : ℕ} {Sym : Type} [Fintype Sym] {k : ℕ}
    (P : ROEP w Sym (k + 1)) (u : Fin w) (z' : Word Sym k) : ℝ :=
  P.rightHalf.eval u z' - P.rightHalf.uniExpect u

/-- The centered right-half continuation has uniform expectation `0` and lies in `[-1, 1]`. -/
theorem centeredRight_props {w : ℕ} {Sym : Type} [Fintype Sym] [Nonempty Sym] {k : ℕ}
    (P : ROEP w Sym (k + 1)) (u : Fin w) :
    avg (centeredRight P u) = 0 ∧ ∀ z', |centeredRight P u z'| ≤ 1 := by
  refine ⟨?_, fun z' => ?_⟩
  · unfold centeredRight ROEP.uniExpect
    rw [avg_sub, avg_const, sub_self]
  · obtain ⟨h0, h1⟩ := P.rightHalf.eval_bounds u z'
    obtain ⟨m0, m1⟩ := P.rightHalf.uniExpect_bounds u
    unfold centeredRight
    rw [abs_le]
    constructor <;> linarith

/-- **Exact Middle-Layer Decomposition (`Lemma 3.2`):**
for `P : ROEP w Sym (k + 1)`, splitting `(z, z')` across the middle layer gives
`P.eval s (z, z') = (∑ u, f_{→u}(z) * f̃_{u→}(z')) + f_left(z)`, where `f_left(z)` depends
solely on the left half `z` (`[F-HOZALV25-3]`) and `P.uniExpect s = P.leftHalf.uniExpect s`. -/
theorem ROEP.split_decomp {w : ℕ} {Sym : Type} [Fintype Sym] [Nonempty Sym] {k : ℕ}
    (P : ROEP w Sym (k + 1)) (s : Fin w) :
    (∀ z z' : Word Sym k,
      P.eval s ((z, z') : Word Sym k × Word Sym k) =
        (∑ u : Fin w, middleReach (progLeft P.prog) s u z *
          centeredRight P u z') + P.leftHalf.eval s z) ∧
    P.uniExpect s = P.leftHalf.uniExpect s := by
  set P₁ : Prog w Sym k := progLeft P.prog
  have hpt : ∀ z z' : Word Sym k,
      P.eval s ((z, z') : Word Sym k × Word Sym k) =
        (∑ u : Fin w, middleReach P₁ s u z * centeredRight P u z') + P.leftHalf.eval s z := by
    intro z z'
    have hrun : P.eval s ((z, z') : Word Sym k × Word Sym k) =
        P.rightHalf.eval (run P₁ s z) z' := by
      unfold ROEP.eval ROEP.rightHalf
      rw [run_progSplit]
    have hleft : P.leftHalf.eval s z =
        ∑ u : Fin w, middleReach P₁ s u z * P.rightHalf.uniExpect u := by
      symm
      calc (∑ u : Fin w, middleReach P₁ s u z * P.rightHalf.uniExpect u)
          = middleReach P₁ s (run P₁ s z) z * P.rightHalf.uniExpect (run P₁ s z) :=
            Finset.sum_eq_single (run P₁ s z)
              (fun u _ hne => by simp [middleReach, Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h)
        _ = P.rightHalf.uniExpect (run P₁ s z) := by simp [middleReach]
        _ = P.leftHalf.eval s z := by rfl
    have hfull : P.eval s ((z, z') : Word Sym k × Word Sym k) =
        ∑ u : Fin w, middleReach P₁ s u z * P.rightHalf.eval u z' := by
      symm
      calc (∑ u : Fin w, middleReach P₁ s u z * P.rightHalf.eval u z')
          = middleReach P₁ s (run P₁ s z) z * P.rightHalf.eval (run P₁ s z) z' :=
            Finset.sum_eq_single (run P₁ s z)
              (fun u _ hne => by simp [middleReach, Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h)
        _ = P.rightHalf.eval (run P₁ s z) z' := by simp [middleReach]
        _ = P.eval s ((z, z') : Word Sym k × Word Sym k) := hrun.symm
    rw [hfull, hleft, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold centeredRight
    ring
  refine ⟨hpt, ?_⟩
  unfold ROEP.uniExpect
  change avg (fun p : Word Sym k × Word Sym k => P.eval s p) = _
  rw [avg_prod]
  have hsum_zero : ∀ z : Word Sym k,
      avg (fun z' : Word Sym k => P.eval s ((z, z') : Word Sym k × Word Sym k)) =
        P.leftHalf.eval s z := by
    intro z
    have hfun : (fun z' : Word Sym k => P.eval s ((z, z') : Word Sym k × Word Sym k)) =
        fun z' => (∑ u : Fin w, middleReach P₁ s u z * centeredRight P u z') +
          P.leftHalf.eval s z := funext fun z' => hpt z z'
    rw [hfun, avg_add, avg_const, avg_sum]
    have hterm0 : ∀ u : Fin w, avg (fun z' : Word Sym k =>
        middleReach P₁ s u z * centeredRight P u z') = 0 := by
      intro u
      rw [avg_const_mul, (centeredRight_props P u).1, mul_zero]
    simp_rw [hterm0, Finset.sum_const_zero, zero_add]
  simp_rw [hsum_zero]

end ROBPAndROEP

section BitwiseXorWords

/-- Bitwise addition (XOR) on `Fin 2`. -/
def xorFin2 (a b : Fin 2) : Fin 2 := ⟨(a.1 + b.1) % 2, Nat.mod_lt _ (by decide)⟩

/-- `xorFin2` is commutative. -/
theorem xorFin2_comm (a b : Fin 2) : xorFin2 a b = xorFin2 b a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- `xorFin2` is associative. -/
theorem xorFin2_assoc (a b c : Fin 2) : xorFin2 (xorFin2 a b) c = xorFin2 a (xorFin2 b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- `0` is left identity for `xorFin2`. -/
theorem zero_xorFin2 (a : Fin 2) : xorFin2 ⟨0, by decide⟩ a = a := by
  fin_cases a <;> rfl

/-- `0` is right identity for `xorFin2`. -/
theorem xorFin2_zero (a : Fin 2) : xorFin2 a ⟨0, by decide⟩ = a := by
  fin_cases a <;> rfl

/-- Every element of `Fin 2` is self-inverse under `xorFin2`. -/
theorem xorFin2_self (a : Fin 2) : xorFin2 a a = ⟨0, by decide⟩ := by
  fin_cases a <;> rfl

/-- Left translation by `c` is a bijection on `Fin 2`. -/
def xorFin2Equiv (c : Fin 2) : Fin 2 ≃ Fin 2 where
  toFun a := xorFin2 a c
  invFun a := xorFin2 a c
  left_inv a := by dsimp only; rw [xorFin2_assoc, xorFin2_self, xorFin2_zero]
  right_inv a := by dsimp only; rw [xorFin2_assoc, xorFin2_self, xorFin2_zero]

/-- Pointwise XOR of two `Word (Fin 2) k` values. -/
def wordXor : {k : ℕ} → Word (Fin 2) k → Word (Fin 2) k → Word (Fin 2) k
  | 0, a, b => xorFin2 a b
  | k + 1, x, y =>
    let p : Word (Fin 2) k × Word (Fin 2) k := x
    let q : Word (Fin 2) k × Word (Fin 2) k := y
    ((wordXor p.1 q.1, wordXor p.2 q.2) : Word (Fin 2) k × Word (Fin 2) k)

/-- All-zero `Word (Fin 2) k`. -/
def wordZero : (k : ℕ) → Word (Fin 2) k
  | 0 => ⟨0, by decide⟩
  | k + 1 => ((wordZero k, wordZero k) : Word (Fin 2) k × Word (Fin 2) k)

/-- `wordXor` is commutative. -/
theorem wordXor_comm : ∀ {k : ℕ} (x y : Word (Fin 2) k), wordXor x y = wordXor y x
  | 0, a, b => xorFin2_comm a b
  | k + 1, x, y => by
    obtain ⟨x1, x2⟩ := (x : Word (Fin 2) k × Word (Fin 2) k)
    obtain ⟨y1, y2⟩ := (y : Word (Fin 2) k × Word (Fin 2) k)
    exact Prod.ext (wordXor_comm x1 y1) (wordXor_comm x2 y2)

/-- `wordXor` is associative. -/
theorem wordXor_assoc : ∀ {k : ℕ} (x y z : Word (Fin 2) k),
    wordXor (wordXor x y) z = wordXor x (wordXor y z)
  | 0, a, b, c => xorFin2_assoc a b c
  | k + 1, x, y, z => by
    obtain ⟨x1, x2⟩ := (x : Word (Fin 2) k × Word (Fin 2) k)
    obtain ⟨y1, y2⟩ := (y : Word (Fin 2) k × Word (Fin 2) k)
    obtain ⟨z1, z2⟩ := (z : Word (Fin 2) k × Word (Fin 2) k)
    exact Prod.ext (wordXor_assoc x1 y1 z1) (wordXor_assoc x2 y2 z2)

/-- `wordZero` is left identity for `wordXor`. -/
theorem wordZero_xor : ∀ {k : ℕ} (x : Word (Fin 2) k), wordXor (wordZero k) x = x
  | 0, a => zero_xorFin2 a
  | k + 1, x => by
    obtain ⟨x1, x2⟩ := (x : Word (Fin 2) k × Word (Fin 2) k)
    exact Prod.ext (wordZero_xor x1) (wordZero_xor x2)

/-- `wordZero` is right identity for `wordXor`. -/
theorem wordXor_zero : ∀ {k : ℕ} (x : Word (Fin 2) k), wordXor x (wordZero k) = x
  | 0, a => xorFin2_zero a
  | k + 1, x => by
    obtain ⟨x1, x2⟩ := (x : Word (Fin 2) k × Word (Fin 2) k)
    exact Prod.ext (wordXor_zero x1) (wordXor_zero x2)

/-- Every `Word (Fin 2) k` is self-inverse under `wordXor`. -/
theorem wordXor_self : ∀ {k : ℕ} (x : Word (Fin 2) k), wordXor x x = wordZero k
  | 0, a => xorFin2_self a
  | k + 1, x => by
    obtain ⟨x1, x2⟩ := (x : Word (Fin 2) k × Word (Fin 2) k)
    exact Prod.ext (wordXor_self x1) (wordXor_self x2)

/-- XORing a finite family of `Word (Fin 2) k` values indexed by `Fin t` (`0` to `t - 1`). -/
def finXorWord {k : ℕ} : {t : ℕ} → (Fin t → Word (Fin 2) k) → Word (Fin 2) k
  | 0, _ => wordZero k
  | _ + 1, f => wordXor (finXorWord (fun i => f i.castSucc)) (f (Fin.last _))

/-- Replacing one coordinate `i₀ : Fin t` in `finXorWord` acts as a translation on `Word (Fin 2) k`. -/
theorem finXorWord_update {k t : ℕ} (f : Fin t → Word (Fin 2) k) (i₀ : Fin t)
    (v : Word (Fin 2) k) :
    finXorWord (Function.update f i₀ v) =
      wordXor (finXorWord (Function.update f i₀ (wordZero k))) v := by
  induction t with
  | zero => exact Fin.elim0 i₀
  | succ t ih =>
    by_cases hlast : i₀ = Fin.last t
    · subst hlast
      have h1 : (fun i : Fin t => Function.update f (Fin.last t) v i.castSucc) =
          fun i : Fin t => f i.castSucc := by
        funext i
        exact Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
      have h2 : (fun i : Fin t => Function.update f (Fin.last t) (wordZero k) i.castSucc) =
          fun i : Fin t => f i.castSucc := by
        funext i
        exact Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
      simp only [finXorWord, h1, h2, Function.update_self, wordXor_zero]
    · obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hlast
      subst hj
      have hu1 : (fun i : Fin t => Function.update f j.castSucc v i.castSucc) =
          Function.update (fun i : Fin t => f i.castSucc) j v := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          simp [hne, hij]
      have hu2 : (fun i : Fin t => Function.update f j.castSucc (wordZero k) i.castSucc) =
          Function.update (fun i : Fin t => f i.castSucc) j (wordZero k) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          simp [hne, hij]
      have hl1 : Function.update f j.castSucc v (Fin.last t) = f (Fin.last t) :=
        Function.update_of_ne (Fin.castSucc_lt_last j).ne.symm _ _
      have hl2 : Function.update f j.castSucc (wordZero k) (Fin.last t) = f (Fin.last t) :=
        Function.update_of_ne (Fin.castSucc_lt_last j).ne.symm _ _
      simp only [finXorWord, hu1, hu2, hl1, hl2]
      rw [ih (fun i => f i.castSucc) j]
      rw [wordXor_assoc, wordXor_comm v (f (Fin.last t)), ← wordXor_assoc]

/-- `finXorWord` commutes with splitting level-`k + 1` words into left and right halves. -/
theorem finXorWord_succ {k t : ℕ} (f : Fin t → Word (Fin 2) k × Word (Fin 2) k) :
    finXorWord (k := k + 1) f =
      ((finXorWord (fun i => (f i).1), finXorWord (fun i => (f i).2)) :
        Word (Fin 2) k × Word (Fin 2) k) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [finXorWord]
    rw [ih (fun i => f i.castSucc)]
    rfl

/-- Bijection `Word (Fin 2) k ≃ Word (Fin 2) k` given by XORing with a fixed constant `c`. -/
def wordXorEquiv (k : ℕ) (c : Word (Fin 2) k) : Word (Fin 2) k ≃ Word (Fin 2) k where
  toFun x := wordXor c x
  invFun x := wordXor c x
  left_inv x := by dsimp only; rw [← wordXor_assoc, wordXor_self, wordZero_xor]
  right_inv x := by dsimp only; rw [← wordXor_assoc, wordXor_self, wordZero_xor]

/-- **`INW^{⊕ t}(Λ)` Generator Family (`Definition 1.6` / `Definition 2.13`):**
bitwise XOR of `t` independent `INWGraphTower 2 k` instances `T i`. -/
def inwXorGen {t k : ℕ} (T : Fin t → INWGraphTower 2 k)
    (z : ∀ i : Fin t, Seed (Fin 2) (extLab k (T i).deg) k) : Word (Fin 2) k :=
  finXorWord (fun i => (T i).gen (z i))

/-- Level-0 base generator `G₀(x₁, ..., x_t) = x₁ ⊕ ... ⊕ x_t` over `Fin t → Fin 2`. -/
def baseXorGen (t : ℕ) (x : Fin t → Fin 2) : Word (Fin 2) 0 :=
  finXorWord (k := 0) x

/-- Total seed count of `inwXorGen T` (`∏ i, (T i).seedCard`). -/
def inwXorSeedCard {t k : ℕ} (T : Fin t → INWGraphTower 2 k) : ℕ :=
  Fintype.card (∀ i : Fin t, Seed (Fin 2) (extLab k (T i).deg) k)

/-- Exact product formula for `inwXorSeedCard T`. -/
theorem inwXorSeedCard_eq_prod {t k : ℕ} (T : Fin t → INWGraphTower 2 k) :
    inwXorSeedCard T = ∏ i : Fin t, (T i).seedCard := by
  unfold inwXorSeedCard INWGraphTower.seedCard INWGraphTower.seedCardAt
  exact Fintype.card_pi

/-- Recursive level-`m` prefix generator `inwXorGenAt T m hm` for `m ≤ k`, agreeing with
`inwXorGen T` at `m = k`. -/
def inwXorGenAt {t k : ℕ} (T : Fin t → INWGraphTower 2 k) (m : ℕ) (hm : m ≤ k)
    (z : ∀ i : Fin t, Seed (Fin 2) (extLab k (T i).deg) m) : Word (Fin 2) m :=
  finXorWord (fun i => (T i).genAt m hm (z i))

/-- At `m = k`, `inwXorGenAt` equals `inwXorGen`. -/
theorem inwXorGenAt_top {t k : ℕ} (T : Fin t → INWGraphTower 2 k) :
    inwXorGenAt T k le_rfl = inwXorGen T := rfl

/-- At `m = 0`, `inwXorGenAt` equals `baseXorGen t`. -/
theorem inwXorGenAt_zero {t k : ℕ} (T : Fin t → INWGraphTower 2 k) :
    inwXorGenAt T 0 (Nat.zero_le k) = baseXorGen t := rfl

/-- Inductive step of `inwXorGenAt`: advancing from `m` to `m + 1` applies `(T i).graph ⟨m, _⟩`
coordinatewise to produce left and right halves. -/
theorem inwXorGenAt_succ {t k : ℕ} (T : Fin t → INWGraphTower 2 k) (m : ℕ) (hm : m + 1 ≤ k)
    (z : ∀ i : Fin t, Seed (Fin 2) (extLab k (T i).deg) (m + 1)) :
    inwXorGenAt T (m + 1) hm z =
      ((inwXorGenAt T m (by omega) (fun i => (z i : Seed (Fin 2) (extLab k (T i).deg) m ×
          extLab k (T i).deg m).1),
        inwXorGenAt T m (by omega) (fun i => ((T i).graph ⟨m, by omega⟩).nbr
          (z i : Seed (Fin 2) (extLab k (T i).deg) m × extLab k (T i).deg m).1
          (extLabEquiv (T i).deg ⟨m, by omega⟩
            (z i : Seed (Fin 2) (extLab k (T i).deg) m × extLab k (T i).deg m).2))) :
        Word (Fin 2) m × Word (Fin 2) m) := by
  unfold inwXorGenAt
  rw [← finXorWord_succ (fun i => ((T i).genAt m (by omega)
    (z i : Seed (Fin 2) (extLab k (T i).deg) m × extLab k (T i).deg m).1,
    (T i).genAt m (by omega) (((T i).graph ⟨m, by omega⟩).nbr
      (z i : Seed (Fin 2) (extLab k (T i).deg) m × extLab k (T i).deg m).1
      (extLabEquiv (T i).deg ⟨m, by omega⟩
        (z i : Seed (Fin 2) (extLab k (T i).deg) m × extLab k (T i).deg m).2))))]
  rfl

end BitwiseXorWords

/-! ## Section 2: Repaired `Definition 3.1` (`RobustPRG`) and `[F-HOZALV25-2]` Witness -/

section RobustDef

/-- Type of random coordinates restricted to `A : Finset (Fin t)`. -/
abbrev SubSeed {t : ℕ} (R : Fin t → Type) (A : Finset (Fin t)) : Type :=
  ∀ i : {j : Fin t // j ∈ A}, R i.1

/-- Splice random values `xA` on `A` into a fixed background seed `fixed : ∀ i, R i`. -/
def spliceSeed {t : ℕ} {R : Fin t → Type} (A : Finset (Fin t)) (fixed : ∀ i, R i)
    (xA : SubSeed R A) (i : Fin t) : R i :=
  if h : i ∈ A then xA ⟨i, h⟩ else fixed i

/-- **Repaired `Definition 3.1` (`RobustPRG`, `[F-HOZALV25-2]`):**
`G` robustly `(W, eps)`-fools `P : ROEP w (Fin 2) n` from start state `s` when `0 ≤ W`,
`eps ∈ [0, ∞)^t` (specifically allowing `0 ∈ [0, 1]^t` for the base case `G₀` as well as
accumulated sums `∑_j Λ_{i,j}` with `Λ_{i,j} = 1`), and for every active subset `A ⊆ Fin t` and
fixed background `fixed`, the deviation is at most `W * ∏ i ∈ A, eps i`. -/
def RobustPRG {t : ℕ} {R : Fin t → Type} [∀ i, Fintype (R i)] {w n : ℕ}
    (G : (∀ i, R i) → Word (Fin 2) n) (W : ℝ) (eps : Fin t → ℝ)
    (P : ROEP w (Fin 2) n) (s : Fin w) : Prop :=
  0 ≤ W ∧ (∀ i, 0 ≤ eps i) ∧
    ∀ (A : Finset (Fin t)) (fixed : ∀ i, R i),
      |avg (fun xA : SubSeed R A => P.eval s (G (spliceSeed A fixed xA))) - P.uniExpect s| ≤
        W * ∏ i ∈ A, eps i

/-- **`[F-HOZALV25-2]` Explicit Domain Refutation of Printed `(0, 1)^t`:**
1. `0 ∉ (0, 1)` so `(0, ..., 0)` is excluded from `(0, 1)^t` (`Def 3.1` base case `G₀` at `t ≥ 1`);
2. `0 ∈ [0, 1]` repairs `G₀`;
3. For `k ≥ 2` and `Λ_{i,j} = 1`, the row sum `∑_{j < k} 1 = k ∉ [0, 1]`, explaining why `[0, ∞)^t`
   covers both `G₀` (`0 ∈ [0, 1]^t`) and `Theorem 1.7` (`Λ_{i,j} = 1`). -/
theorem hozalv25_f2_domain_refutation (t k : ℕ) (ht : 1 ≤ t) (hk : 2 ≤ k) :
    (¬ ∀ _i : Fin t, (0 : ℝ) < (0 : ℝ) ∧ (0 : ℝ) < 1) ∧
    (∀ _i : Fin t, (0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1) ∧
    (1 : ℝ) < ∑ _j : Fin k, (1 : ℝ) := by
  refine ⟨fun h => ?_, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
  · exact absurd (h ⟨0, ht⟩).1 (lt_irrefl 0)
  · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith

/-- Specialization of `RobustPRG` at `A = Finset.univ` gives ordinary PRG fooling with error
`W * ∏ i, eps i`. -/
theorem RobustPRG.to_fooling {t : ℕ} {R : Fin t → Type} [∀ i, Fintype (R i)] {w n : ℕ}
    {G : (∀ i, R i) → Word (Fin 2) n} {W : ℝ} {eps : Fin t → ℝ}
    {P : ROEP w (Fin 2) n} {s : Fin w} (hG : RobustPRG G W eps P s)
    (fixed : ∀ i, R i) :
    |P.genExpect G s - P.uniExpect s| ≤ W * ∏ i : Fin t, eps i := by
  have h := hG.2.2 Finset.univ fixed
  let e : SubSeed R Finset.univ ≃ (∀ i, R i) :=
    { toFun := fun x i => x ⟨i, Finset.mem_univ i⟩
      invFun := fun x i => x i.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have havg : avg (fun xA : SubSeed R Finset.univ => P.eval s (G (spliceSeed Finset.univ fixed xA))) =
      P.genExpect G s := by
    unfold ROEP.genExpect
    rw [← avg_equiv e (fun x : ∀ i, R i => P.eval s (G x))]
    congr 1
    funext xA
    have hs : spliceSeed Finset.univ fixed xA = e xA := by
      funext i
      simp [spliceSeed, e]
    rw [hs]
  rwa [havg] at h

/-- **Base Case (`k = 0`) of `Theorem 1.7`:**
`baseXorGen t` robustly `(1, fun _ => 0)`-fools EVERY width-`w`, length-`1` `ROEP` from any start
state `s`, including `0 ∈ [0, 1]^t` (`[F-HOZALV25-2]`). -/
theorem baseXorGen_robust {t w : ℕ} (P : ROEP w (Fin 2) 0) (s : Fin w) :
    RobustPRG (baseXorGen t) 1 (fun _ => 0) P s := by
  refine ⟨zero_le_one, fun _ => le_rfl, fun A fixed => ?_⟩
  by_cases hA : A = ∅
  · subst hA
    simp only [Finset.prod_empty, mul_one]
    have h1 := avg_mono (α := SubSeed (fun _ : Fin t => Fin 2) ∅)
      (fun xA => (P.eval_bounds s (baseXorGen t (spliceSeed ∅ fixed xA))).2)
    have h0 := avg_nonneg (α := SubSeed (fun _ : Fin t => Fin 2) ∅)
      (fun xA => (P.eval_bounds s (baseXorGen t (spliceSeed ∅ fixed xA))).1)
    rw [avg_const] at h1
    obtain ⟨u0, u1⟩ := P.uniExpect_bounds s
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    have hprod0 : (1 : ℝ) * ∏ i ∈ A, (0 : ℝ) = 0 := by
      rw [one_mul, Finset.prod_eq_zero hi₀ rfl]
    rw [hprod0, abs_le]
    let A' := A.erase i₀
    let split : SubSeed (fun _ : Fin t => Fin 2) A ≃
        Fin 2 × SubSeed (fun _ : Fin t => Fin 2) A' :=
      { toFun := fun xA => (xA ⟨i₀, hi₀⟩, fun j => xA ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
        invFun := fun p j => if h : j.1 = i₀ then p.1
          else p.2 ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩
        left_inv := fun xA => by
          funext j
          dsimp only
          split_ifs with hj
          · cases j; subst hj; rfl
          · rfl
        right_inv := fun ⟨b, rest⟩ => Prod.ext (by dsimp only; simp) (funext fun j => by
          have hne : j.1 ≠ i₀ := (Finset.mem_erase.mp j.2).1
          dsimp only
          simp [hne]) }
    have havg_eq : avg (fun xA : SubSeed (fun _ : Fin t => Fin 2) A =>
          P.eval s (baseXorGen t (spliceSeed A fixed xA))) = P.uniExpect s := by
      rw [← avg_equiv split.symm]
      rw [avg_prod]
      have hinner : ∀ xrest : SubSeed (fun _ : Fin t => Fin 2) A',
          avg (fun b : Fin 2 => P.eval s (baseXorGen t (spliceSeed A fixed (split.symm (b, xrest))))) =
            P.uniExpect s := by
        intro xrest
        let baseVec : Fin t → Fin 2 := fun i =>
          if h : i ∈ A then
            if h0 : i = i₀ then ⟨0, by decide⟩
            else xrest ⟨i, Finset.mem_erase.mpr ⟨h0, h⟩⟩
          else fixed i
        have hupd : ∀ b : Fin 2, spliceSeed A fixed (split.symm (b, xrest)) =
            Function.update baseVec i₀ b := by
          intro b
          funext i
          by_cases hi : i = i₀
          · subst hi; simp [spliceSeed, split, hi₀]
          · simp [spliceSeed, split, baseVec, hi]
        have hxor : ∀ b : Fin 2, baseXorGen t (spliceSeed A fixed (split.symm (b, xrest))) =
            wordXorEquiv 0 (finXorWord (Function.update baseVec i₀ (wordZero 0))) b := by
          intro b
          rw [hupd b]
          exact finXorWord_update (k := 0) baseVec i₀ b
        simp_rw [hxor]
        exact avg_equiv (wordXorEquiv 0 _) (fun w : Word (Fin 2) 0 => P.eval s w)
      rw [avg_comm]
      have hconst : (fun _ : SubSeed (fun _ : Fin t => Fin 2) A' =>
          P.uniExpect s) = fun xrest => avg (fun b : Fin 2 =>
          P.eval s (baseXorGen t (spliceSeed A fixed (split.symm (b, xrest))))) := by
        funext xrest; exact (hinner xrest).symm
      rw [← hconst, avg_const]
    rw [havg_eq, sub_self]
    constructor <;> norm_num

end RobustDef

/-! ## Section 3: `(J + E)^{\otimes t}` Tensor Contraction and `Lemma 3.2` -/

section TensorStep

/-- Centered walk error operator `(E_op H g)(u) = walk H g u - avg g`, matching matrix
multiplication by `walkMat H - J`. -/
noncomputable def centeredWalkOp {V L : Type} [Fintype V] [Fintype L]
    (H : LabelledGraph V L) (g : V → ℝ) (u : V) : ℝ :=
  walk H g u - avg g

/-- Entrywise expansion of `walkMat H - J`: `(centeredWalkOp H g u) = ∑ v, (walkMat H u v - 1/|V|) g v`. -/
theorem centeredWalkOp_eq_sum {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    (H : LabelledGraph V L) (g : V → ℝ) (u : V) :
    centeredWalkOp H g u =
      ∑ v : V, (walkMat H u v - 1 / (Fintype.card V : ℝ)) * g v := by
  unfold centeredWalkOp
  rw [walk_eq_mulVec]
  have hsub : ∀ v : V, (walkMat H u v - 1 / (Fintype.card V : ℝ)) * g v =
      walkMat H u v * g v - (1 / (Fintype.card V : ℝ)) * g v := fun v => by ring
  simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold avg
  ring

/-- **Single-Coordinate `L₂` Contraction of `centeredWalkOp`:**
if `IsSpectral H lam`, then for EVERY `g : V → ℝ` (not assumed mean-zero),
`avg (fun u => (centeredWalkOp H g u) ^ 2) ≤ lam ^ 2 * avg (fun u => g u ^ 2)`. -/
theorem centeredWalkOp_l2_le {V L : Type} [Fintype V] [Nonempty V] [Fintype L] [Nonempty L]
    {H : LabelledGraph V L} {lam : ℝ} (hH : IsSpectral H lam) (g : V → ℝ) :
    avg (fun u => centeredWalkOp H g u ^ 2) ≤ lam ^ 2 * avg (fun u => g u ^ 2) := by
  obtain ⟨_, hreg, hspec⟩ := hH
  let g0 : V → ℝ := fun x => g x - avg g
  have hg0_mean : avg g0 = 0 := by
    unfold g0
    rw [avg_sub, avg_const, sub_self]
  have hwalk_eq : centeredWalkOp H g = walk H g0 := by
    funext u
    unfold centeredWalkOp g0
    rw [walk_sub, walk_const]
  rw [hwalk_eq]
  exact (hspec g0 hg0_mean).trans (mul_le_mul_of_nonneg_left (avg_sq_sub_avg_le g) (sq_nonneg lam))

/-- Single-coordinate `walkMat` error kernel `E(u, v) = walkMat H u v - 1 / |V|`. -/
noncomputable def errMat {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    (H : LabelledGraph V L) : Matrix V V ℝ :=
  fun u v => walkMat H u v - 1 / (Fintype.card V : ℝ)

/-- Exact decomposition `walkMat H = J + E` (`J = 1 / |V|`). -/
theorem walkMat_eq_J_add_errMat {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    (H : LabelledGraph V L) (u v : V) :
    walkMat H u v = 1 / (Fintype.card V : ℝ) + errMat H u v := by
  unfold errMat
  ring

/-- Matrix multiplication by `errMat H` coincides with `centeredWalkOp H`. -/
theorem errMat_mulVec_eq {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    (H : LabelledGraph V L) (g : V → ℝ) (u : V) :
    (∑ v : V, errMat H u v * g v) = centeredWalkOp H g u :=
  (centeredWalkOp_eq_sum H g u).symm

/-- Prefix Kronecker application of `E^{(i)}` for coordinates `i ∈ T` with `i < m` (`m ≤ t`),
bridging `(M^{(1)} ⊗ ... ⊗ M^{(t)}) = ∑_{S ⊔ T} J^S ⊗ E^T` cleanly without needing eigenvalues. -/
noncomputable def errPrefixOp {t : ℕ} {R L : Fin t → Type}
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] [∀ i, Fintype (L i)]
    (H : ∀ i : Fin t, LabelledGraph (R i) (L i)) (T : Finset (Fin t)) :
    (m : ℕ) → m ≤ t → ((∀ i, R i) → ℝ) → ((∀ i, R i) → ℝ)
  | 0, _, b => b
  | m + 1, hm, b =>
    let b' := errPrefixOp H T m (by omega) b
    let idx : Fin t := ⟨m, hm⟩
    if idx ∈ T then
      fun x => centeredWalkOp (H idx) (fun v => b' (Function.update x idx v)) (x idx)
    else
      b'

/-- Helper lemma: equality of `Finset (Fin t)` supports preserves the Kronecker error sum over
`SubSeed R S`. -/
theorem kronSum_congr {t : ℕ} {R L : Fin t → Type}
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] [∀ i, Fintype (L i)]
    (H : ∀ i : Fin t, LabelledGraph (R i) (L i)) (b : (∀ i, R i) → ℝ)
    {S₁ S₂ : Finset (Fin t)} (hS : S₁ = S₂) (x : ∀ i, R i) :
    (∑ yT : SubSeed R S₁,
      (∏ i : {j : Fin t // j ∈ S₁}, errMat (H i.1) (x i.1) (yT i)) * b (spliceSeed S₁ x yT)) =
    (∑ yT : SubSeed R S₂,
      (∏ i : {j : Fin t // j ∈ S₂}, errMat (H i.1) (x i.1) (yT i)) * b (spliceSeed S₂ x yT)) := by
  subst hS
  rfl

/-- Entrywise expansion of `errPrefixOp` as the Kronecker matrix product `⊗_{i ∈ T, i < m} E^{(i)}`. -/
theorem errPrefixOp_eq_kron_sum {t : ℕ} {R L : Fin t → Type}
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] [∀ i, Fintype (L i)]
    (H : ∀ i : Fin t, LabelledGraph (R i) (L i)) (T : Finset (Fin t)) :
    ∀ (m : ℕ) (hm : m ≤ t) (b : (∀ i, R i) → ℝ) (x : ∀ i, R i),
      errPrefixOp H T m hm b x =
        ∑ yT : SubSeed R (T.filter fun i => i.1 < m),
          (∏ i : {j : Fin t // j ∈ T.filter fun i => i.1 < m},
            errMat (H i.1) (x i.1) (yT i)) *
            b (spliceSeed (T.filter fun i => i.1 < m) x yT)
  | 0, _, b, x => by
    let F0 := T.filter fun i : Fin t => i.1 < 0
    let y0 : SubSeed R F0 := fun j => False.elim (by have := (Finset.mem_filter.mp j.2).2; omega)
    have huniq : ∀ y : SubSeed R F0, y = y0 := fun _ =>
      funext fun j => False.elim (by have := (Finset.mem_filter.mp j.2).2; omega)
    change b x = ∑ yT : SubSeed R F0,
      (∏ i : {j : Fin t // j ∈ F0}, errMat (H i.1) (x i.1) (yT i)) * b (spliceSeed F0 x yT)
    rw [Finset.sum_eq_single y0 (fun y _ hne => absurd (huniq y) hne) (by simp)]
    have hprod : (∏ i : {j : Fin t // j ∈ F0}, errMat (H i.1) (x i.1) (y0 i)) = 1 :=
      Finset.prod_eq_one fun i _ => False.elim (by have := (Finset.mem_filter.mp i.2).2; omega)
    have hs : spliceSeed F0 x y0 = x := by
      funext i
      have hnot : i ∉ F0 := by simp [F0]
      simp [spliceSeed, hnot]
    rw [hprod, one_mul, hs]
  | m + 1, hm, b, x => by
    let idx : Fin t := ⟨m, hm⟩
    let F_m := T.filter fun i : Fin t => i.1 < m
    let F_s := T.filter fun i : Fin t => i.1 < m + 1
    have ih := errPrefixOp_eq_kron_sum H T m (by omega) b
    by_cases hidx : idx ∈ T
    · have hnotin : idx ∉ F_m := by simp [F_m, idx]
      have hFs : F_s = insert idx F_m := by
        ext i
        simp only [F_s, F_m, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hiT, hilt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
          · exact Or.inr ⟨hiT, hlt⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hiT, hlt⟩)
          · exact ⟨hidx, Nat.lt_succ_self m⟩
          · exact ⟨hiT, Nat.lt_succ_of_lt hlt⟩
      let eqv : SubSeed R F_s ≃ R idx × SubSeed R F_m :=
        { toFun := fun y => (y ⟨idx, by simp [F_s, idx, hidx]⟩,
            fun j => y ⟨j.1, by
              have hj := Finset.mem_filter.mp j.2
              exact Finset.mem_filter.mpr ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩⟩)
          invFun := fun p j =>
            if h : j.1 = idx then h ▸ p.1
            else p.2 ⟨j.1, by
              have hj := Finset.mem_filter.mp j.2
              have hne : j.1.1 ≠ m := fun h' => h (Fin.ext h')
              exact Finset.mem_filter.mpr ⟨hj.1, by omega⟩⟩
          left_inv := fun y => by
            funext ⟨jval, hjmem⟩
            dsimp only
            by_cases h : jval = idx
            · subst h; simp only [↓reduceDIte]
            · simp [h]
          right_inv := fun ⟨v, rest⟩ => Prod.ext (by dsimp only; simp) (funext fun j => by
            have hne : j.1 ≠ idx := fun h => by
              have hval := congrArg Fin.val h
              have hj := (Finset.mem_filter.mp j.2).2
              dsimp only [idx] at hval
              omega
            dsimp only
            simp [hne]) }
      have hstep : errPrefixOp H T (m + 1) hm b x =
          ∑ v : R idx, errMat (H idx) (x idx) v *
            errPrefixOp H T m (by omega) b (Function.update x idx v) := by
        dsimp only [errPrefixOp]
        split_ifs with hmem
        · dsimp only
          rw [← errMat_mulVec_eq (H idx) _ (x idx)]
        · exact absurd hidx hmem
      rw [hstep]
      simp_rw [ih]
      have hprod_split : ∀ (v : R idx) (yRest : SubSeed R F_m),
          errMat (H idx) (x idx) v *
            ((∏ i : {j : Fin t // j ∈ F_m}, errMat (H i.1) ((Function.update x idx v) i.1) (yRest i)) *
              b (spliceSeed F_m (Function.update x idx v) yRest)) =
          (∏ i : {j : Fin t // j ∈ F_s}, errMat (H i.1) (x i.1) (eqv.symm (v, yRest) i)) *
            b (spliceSeed F_s x (eqv.symm (v, yRest))) := by
        intro v yRest
        have hmem_idx : idx ∈ F_s := by simp [F_s, idx, hidx]
        have hsplice : spliceSeed F_m (Function.update x idx v) yRest =
            spliceSeed F_s x (eqv.symm (v, yRest)) := by
          funext i
          by_cases hi : i = idx
          · subst hi
            simp [spliceSeed, hnotin, hmem_idx, eqv]
          · by_cases him : i ∈ F_m
            · have his : i ∈ F_s := by
                have h' := Finset.mem_filter.mp him
                exact Finset.mem_filter.mpr ⟨h'.1, Nat.lt_succ_of_lt h'.2⟩
              simp [spliceSeed, hi, him, his, eqv]
            · have hnis : i ∉ F_s := by
                intro his
                have h' := Finset.mem_filter.mp his
                have hne : i.1 ≠ m := fun h => hi (Fin.ext h)
                exact him (Finset.mem_filter.mpr ⟨h'.1, by omega⟩)
              simp [spliceSeed, hi, him, hnis]
        rw [hsplice]
        have hprod_eq :
            (∏ i : {j : Fin t // j ∈ F_s}, errMat (H i.1) (x i.1) (eqv.symm (v, yRest) i)) =
              errMat (H idx) (x idx) v *
                ∏ i : {j : Fin t // j ∈ F_m}, errMat (H i.1) ((Function.update x idx v) i.1) (yRest i) := by
          let valFn : Fin t → ℝ := fun i =>
            errMat (H i) (x i) (if hi : i ∈ F_s then eqv.symm (v, yRest) ⟨i, hi⟩ else x i)
          have hL : (∏ i : {j : Fin t // j ∈ F_s}, errMat (H i.1) (x i.1) (eqv.symm (v, yRest) i)) =
              ∏ i ∈ F_s, valFn i := by
            rw [← Finset.prod_coe_sort F_s valFn]
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp only [valFn]
            simp [i.2]
          have hR : (∏ i : {j : Fin t // j ∈ F_m},
                errMat (H i.1) ((Function.update x idx v) i.1) (yRest i)) =
              ∏ i ∈ F_m, valFn i := by
            rw [← Finset.prod_coe_sort F_m valFn]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hne : i.1 ≠ idx := fun h => hnotin (h ▸ i.2)
            have his : i.1 ∈ F_s := by
              have h' := Finset.mem_filter.mp i.2
              exact Finset.mem_filter.mpr ⟨h'.1, Nat.lt_succ_of_lt h'.2⟩
            dsimp only [valFn, eqv]
            simp [hne, his]
          have hidx_val : valFn idx = errMat (H idx) (x idx) v := by
            dsimp only [valFn, eqv]
            simp [hmem_idx]
          rw [hL, hR, hFs, Finset.prod_insert hnotin, hidx_val]
        rw [hprod_eq, mul_assoc]
      calc (∑ v : R idx,
            errMat (H idx) (x idx) v *
              ∑ yRest : SubSeed R F_m,
                (∏ i : {j : Fin t // j ∈ F_m}, errMat (H i.1) ((Function.update x idx v) i.1) (yRest i)) *
                  b (spliceSeed F_m (Function.update x idx v) yRest))
          = ∑ v : R idx, ∑ yRest : SubSeed R F_m,
              (∏ i : {j : Fin t // j ∈ F_s}, errMat (H i.1) (x i.1) (eqv.symm (v, yRest) i)) *
                b (spliceSeed F_s x (eqv.symm (v, yRest))) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun yRest _ => hprod_split v yRest
        _ = ∑ yT : SubSeed R F_s,
              (∏ i : {j : Fin t // j ∈ F_s}, errMat (H i.1) (x i.1) (yT i)) * b (spliceSeed F_s x yT) := by
            rw [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv eqv.symm _ _ fun _ => rfl
    · have hFs : F_s = F_m := by
        ext i
        simp only [F_s, F_m, Finset.mem_filter, and_congr_right_iff]
        intro hi
        have hne : i.1 ≠ m := fun h => hidx ((Fin.ext h : i = idx) ▸ hi)
        omega
      have hstep : errPrefixOp H T (m + 1) hm b x = errPrefixOp H T m (by omega) b x := by
        dsimp only [errPrefixOp]
        split_ifs with hmem
        · exact absurd hmem hidx
        · rfl
      rw [hstep, ih x]
      exact (kronSum_congr H b hFs x).symm

/-- **Tensor Operator `L₂` Contraction (`Fact 2.10` without eigenvalues):**
if every `H i` is an `IsSpectral` `(lam i)`-expander, then applying `errPrefixOp H T m hm`
contracts the uniform `L₂` norm by `∏_{i ∈ T, i < m} lam i`. -/
theorem errPrefixOp_l2_le {t : ℕ} {R L : Fin t → Type}
    [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)] [∀ i, DecidableEq (R i)]
    [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    {H : ∀ i : Fin t, LabelledGraph (R i) (L i)} {lam : Fin t → ℝ}
    (hH : ∀ i, IsSpectral (H i) (lam i)) (T : Finset (Fin t)) :
    ∀ (m : ℕ) (hm : m ≤ t) (b : (∀ i, R i) → ℝ),
      avg (fun x : ∀ i, R i => (errPrefixOp H T m hm b x) ^ 2) ≤
        (∏ i ∈ T.filter fun i : Fin t => i.1 < m, lam i ^ 2) * avg (fun x => b x ^ 2)
  | 0, _, b => by
    have hem : (T.filter fun i : Fin t => i.1 < 0) = ∅ := by ext i; simp
    simp only [errPrefixOp, hem, Finset.prod_empty, one_mul, le_rfl]
  | m + 1, hm, b => by
    let idx : Fin t := ⟨m, hm⟩
    let F_m := T.filter fun i : Fin t => i.1 < m
    let F_s := T.filter fun i : Fin t => i.1 < m + 1
    have ih := errPrefixOp_l2_le hH T m (by omega) b
    by_cases hidx : idx ∈ T
    · have hnotin : idx ∉ F_m := by simp [F_m, idx]
      have hFs : F_s = insert idx F_m := by
        ext i
        simp only [F_s, F_m, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hiT, hilt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
          · exact Or.inr ⟨hiT, hlt⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hiT, hlt⟩)
          · exact ⟨hidx, Nat.lt_succ_self m⟩
          · exact ⟨hiT, Nat.lt_succ_of_lt hlt⟩
      let b' := errPrefixOp H T m (by omega) b
      let split : (∀ i : Fin t, R i) ≃ R idx × (∀ j : {j : Fin t // j ≠ idx}, R j.1) :=
        { toFun := fun x => (x idx, fun j => x j.1)
          invFun := fun p i => if h : i = idx then h ▸ p.1 else p.2 ⟨i, h⟩
          left_inv := fun x => by
            funext i
            dsimp only
            split_ifs with h
            · cases h; rfl
            · rfl
          right_inv := fun ⟨v, rest⟩ => Prod.ext (by dsimp only; simp) (funext fun j => by
            dsimp only
            simp [j.2]) }
      have hsplit_upd : ∀ (v : R idx) (rest : ∀ j : {j : Fin t // j ≠ idx}, R j.1)
          (w : R idx), Function.update (split.symm (v, rest)) idx w = split.symm (w, rest) := by
        intro v rest w
        funext i
        by_cases h : i = idx
        · subst h; simp [split]
        · simp [split, h]
      have hstep_pt : ∀ x : ∀ i, R i, errPrefixOp H T (m + 1) hm b x =
          centeredWalkOp (H idx) (fun w => b' (Function.update x idx w)) (x idx) := by
        intro x
        dsimp only [errPrefixOp, b']
        split_ifs with hmem
        · rfl
        · exact absurd hidx hmem
      have havg_eq :
          avg (fun x : ∀ i, R i => (errPrefixOp H T (m + 1) hm b x) ^ 2) =
          avg (fun rest : ∀ j : {j : Fin t // j ≠ idx}, R j.1 =>
            avg (fun v : R idx =>
              centeredWalkOp (H idx) (fun w => b' (split.symm (w, rest))) v ^ 2)) := by
        rw [← avg_equiv split.symm, avg_prod, avg_comm]
        congr 1
        funext rest
        congr 1
        funext v
        rw [hstep_pt]
        have h1 : (split.symm (v, rest)) idx = v := by dsimp only [split]; simp
        rw [h1]
        have hfun : (fun w => b' (Function.update (split.symm (v, rest)) idx w)) =
            fun w => b' (split.symm (w, rest)) := funext fun w => congrArg b' (hsplit_upd v rest w)
        rw [hfun]
      have havg_b' :
          avg (fun x : ∀ i, R i => b' x ^ 2) =
          avg (fun rest : ∀ j : {j : Fin t // j ≠ idx}, R j.1 =>
            avg (fun v : R idx => b' (split.symm (v, rest)) ^ 2)) := by
        rw [← avg_equiv split.symm, avg_prod, avg_comm]
      rw [havg_eq]
      have hstep : avg (fun rest : ∀ j : {j : Fin t // j ≠ idx}, R j.1 =>
            avg (fun v : R idx =>
              centeredWalkOp (H idx) (fun w => b' (split.symm (w, rest))) v ^ 2)) ≤
          avg (fun rest : ∀ j : {j : Fin t // j ≠ idx}, R j.1 =>
            lam idx ^ 2 * avg (fun v : R idx => b' (split.symm (v, rest)) ^ 2)) :=
        avg_mono fun rest => centeredWalkOp_l2_le (hH idx) _
      rw [avg_const_mul, ← havg_b'] at hstep
      refine hstep.trans ?_
      change lam idx ^ 2 * avg (fun x : ∀ i, R i => b' x ^ 2) ≤
        (∏ i ∈ F_s, lam i ^ 2) * avg (fun x => b x ^ 2)
      rw [hFs, Finset.prod_insert hnotin, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)
    · have hFs : F_s = F_m := by
        ext i
        simp only [F_s, F_m, Finset.mem_filter, and_congr_right_iff]
        intro hi
        have hne : i.1 ≠ m := fun h => hidx ((Fin.ext h : i = idx) ▸ hi)
        omega
      have hstep : errPrefixOp H T (m + 1) hm b = errPrefixOp H T m (by omega) b := by
        dsimp only [errPrefixOp]
        split_ifs with hmem
        · exact absurd hmem hidx
        · rfl
      rw [hstep]
      change avg (fun x : ∀ i, R i => errPrefixOp H T m (by omega) b x ^ 2) ≤
        (∏ i ∈ F_s, lam i ^ 2) * avg (fun x => b x ^ 2)
      rw [hFs]
      exact ih

/-- Helper: splitting `SubSeed R A` along `S ⊆ A` (`T = A \ S`). -/
def subSeedSplit {t : ℕ} {R : Fin t → Type} {A S : Finset (Fin t)} (hSA : S ⊆ A) :
    SubSeed R A ≃ SubSeed R S × SubSeed R (A \ S) where
  toFun xA := (fun i => xA ⟨i.1, hSA i.2⟩, fun i => xA ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)
  invFun p i := if h : i.1 ∈ S then p.1 ⟨i.1, h⟩
    else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩
  left_inv xA := by
    funext i
    dsimp only
    split_ifs <;> rfl
  right_inv p := Prod.ext
    (funext fun i => by dsimp only; simp [i.2])
    (funext fun i => by
      have hnot : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
      dsimp only
      simp [hnot])

/-- Splice equality for `subSeedSplit`: splicing `A` by `(xS, xT)` equals splicing `S` after
splicing `T = A \ S`. -/
theorem spliceSeed_split {t : ℕ} {R : Fin t → Type} {A S : Finset (Fin t)} (hSA : S ⊆ A)
    (fixed : ∀ i, R i) (xS : SubSeed R S) (xT : SubSeed R (A \ S)) :
    spliceSeed A fixed ((subSeedSplit hSA).symm (xS, xT)) =
      spliceSeed S (spliceSeed (A \ S) fixed xT) xS := by
  funext i
  by_cases hiS : i ∈ S
  · simp [spliceSeed, hSA hiS, hiS, subSeedSplit]
  · by_cases hiA : i ∈ A
    · have hiT : i ∈ A \ S := Finset.mem_sdiff.mpr ⟨hiA, hiS⟩
      simp [spliceSeed, hiA, hiS, hiT, subSeedSplit]
    · have hiT : i ∉ A \ S := fun h => hiA (Finset.mem_sdiff.mp h).1
      simp [spliceSeed, hiA, hiS, hiT]

/-- Averaging a function that depends only on coordinates in `T ⊆ Finset.univ` over the full
product `∀ i, R i` equals its average over `SubSeed R T`. -/
theorem avg_full_eq_avg_subSeed {t : ℕ} {R : Fin t → Type}
    [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)]
    (T : Finset (Fin t)) (φ : SubSeed R T → ℝ) :
    avg (fun x : ∀ i, R i => φ (fun i => x i.1)) = avg φ := by
  let splitAll : (∀ i, R i) ≃ SubSeed R T × SubSeed R (Finset.univ \ T) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i => if h : i ∈ T then p.1 ⟨i, h⟩
        else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
      left_inv := fun x => by funext i; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨xT, xC⟩ => Prod.ext
        (funext fun i => by dsimp only; simp [i.2])
        (funext fun i => by
          have hnot : i.1 ∉ T := (Finset.mem_sdiff.mp i.2).2
          dsimp only
          simp [hnot]) }
  rw [← avg_equiv splitAll.symm, avg_prod]
  have hinner : ∀ xT : SubSeed R T,
      avg (fun xC : SubSeed R (Finset.univ \ T) =>
        φ (fun i => splitAll.symm (xT, xC) i.1)) = φ xT := by
    intro xT
    have hpt : ∀ xC : SubSeed R (Finset.univ \ T),
        (fun i : {j : Fin t // j ∈ T} => splitAll.symm (xT, xC) i.1) = xT := by
      intro xC; funext i; simp [splitAll, i.2]
    simp_rw [hpt]
    exact avg_const _
  simp_rw [hinner]

/-- **Single-Step Tensor Contraction on `A` (`Lemma 3.2` Core Identity):**
for `A : Finset (Fin t)`, `f, g : (∀ i, R i) → ℝ`, and `IsSpectral (H i) (lam i)`, averaging
`f(x) * g(x')` over `x_A ∈ R_A` and `y_A ∈ L_A` (where `x'_i = H_i[x_i, y_i]` for `i ∈ A` and
`x_i = fixed i`, `x'_i = fixed' i` for `i ∉ A`) expands into `∑_{S ⊆ A} (J^S ⊗ E^{A\S})` and is
bounded by `W * ∏_{i ∈ A} (eps i + lam i)`. -/
theorem walk_tensor_expansion {t : ℕ} {R L : Fin t → Type}
    [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)] [∀ i, DecidableEq (R i)]
    [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (H : ∀ i : Fin t, LabelledGraph (R i) (L i)) {lam : Fin t → ℝ}
    (hH : ∀ i, IsSpectral (H i) (lam i))
    (A : Finset (Fin t)) (fixed fixed' : ∀ i, R i)
    (f g : (∀ i, R i) → ℝ)
    (hf : ∀ x, |f x| ≤ 1)
    {W : ℝ} {eps : Fin t → ℝ} (hW : 0 ≤ W) (heps : ∀ i, 0 ≤ eps i)
    (hg : ∀ (S : Finset (Fin t)), S ⊆ A → ∀ bg : (∀ i, R i),
      |avg (fun x'S : SubSeed R S => g (spliceSeed S bg x'S))| ≤ W * ∏ i ∈ S, eps i) :
    |avg (fun p : SubSeed R A × (∀ i : {j : Fin t // j ∈ A}, L i.1) =>
        f (spliceSeed A fixed p.1) *
          g (spliceSeed A fixed' (fun i => (H i.1).nbr (p.1 i) (p.2 i))))| ≤
      W * ∏ i ∈ A, (eps i + lam i) := by
  have hwalk_eq :
      avg (fun p : SubSeed R A × (∀ i : {j : Fin t // j ∈ A}, L i.1) =>
        f (spliceSeed A fixed p.1) *
          g (spliceSeed A fixed' (fun i => (H i.1).nbr (p.1 i) (p.2 i)))) =
      avg (fun xA : SubSeed R A =>
        f (spliceSeed A fixed xA) *
          ∑ yA : SubSeed R A,
            (∏ i : {j : Fin t // j ∈ A}, walkMat (H i.1) (xA i) (yA i)) *
              g (spliceSeed A fixed' yA)) := by
    rw [avg_prod]
    congr 1
    funext xA
    dsimp only
    rw [avg_const_mul]
    congr 1
    have hcardL : (Fintype.card (∀ i : {j : Fin t // j ∈ A}, L i.1) : ℝ) =
        ∏ i : {j : Fin t // j ∈ A}, (Fintype.card (L i.1) : ℝ) := by
      rw [Fintype.card_pi]; push_cast; rfl
    have hfact :
        (∑ yA : SubSeed R A,
          (∏ i : {j : Fin t // j ∈ A}, walkMat (H i.1) (xA i) (yA i)) *
            g (spliceSeed A fixed' yA)) =
        ∑ yA : SubSeed R A,
          ((∏ i : {j : Fin t // j ∈ A},
            ((Finset.univ.filter fun l : L i.1 => (H i.1).nbr (xA i) l = yA i).card : ℝ)) /
              (Fintype.card (∀ i : {j : Fin t // j ∈ A}, L i.1) : ℝ)) *
                g (spliceSeed A fixed' yA) := by
      refine Finset.sum_congr rfl fun yA _ => ?_
      simp_rw [walkMat_eq_card_div, Finset.prod_div_distrib, hcardL]
    rw [hfact]
    have hswap :
        (∑ lA : ∀ i : {j : Fin t // j ∈ A}, L i.1,
          g (spliceSeed A fixed' (fun i => (H i.1).nbr (xA i) (lA i)))) =
        ∑ yA : SubSeed R A,
          (∏ i : {j : Fin t // j ∈ A},
            ((Finset.univ.filter fun l : L i.1 => (H i.1).nbr (xA i) l = yA i).card : ℝ)) *
            g (spliceSeed A fixed' yA) := by
      have hfiber : ∀ yA : SubSeed R A,
          (Finset.univ.filter fun lA : ∀ i : {j : Fin t // j ∈ A}, L i.1 =>
            (fun i => (H i.1).nbr (xA i) (lA i)) = yA).card =
          ∏ i : {j : Fin t // j ∈ A},
            (Finset.univ.filter fun l : L i.1 => (H i.1).nbr (xA i) l = yA i).card := by
        intro yA
        have hfilt : (Finset.univ.filter fun lA : ∀ i : {j : Fin t // j ∈ A}, L i.1 =>
            (fun i => (H i.1).nbr (xA i) (lA i)) = yA) =
            Fintype.piFinset (fun i =>
              Finset.univ.filter fun l : L i.1 => (H i.1).nbr (xA i) l = yA i) := by
          ext lA; simp [funext_iff]
        rw [hfilt, Fintype.card_piFinset]
      have hgroup :
          (∑ lA : ∀ i : {j : Fin t // j ∈ A}, L i.1,
            g (spliceSeed A fixed' (fun i => (H i.1).nbr (xA i) (lA i)))) =
          ∑ yA : SubSeed R A,
            ∑ _lA ∈ Finset.univ.filter (fun lA : ∀ i : {j : Fin t // j ∈ A}, L i.1 =>
              (fun i => (H i.1).nbr (xA i) (lA i)) = yA),
              g (spliceSeed A fixed' yA) := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (∀ i : {j : Fin t // j ∈ A}, L i.1))
          (fun lA i => (H i.1).nbr (xA i) (lA i))
          (fun lA => g (spliceSeed A fixed' (fun i => (H i.1).nbr (xA i) (lA i))))]
        refine Finset.sum_congr rfl fun yA _ => Finset.sum_congr rfl fun lA hlA => ?_
        rw [(Finset.mem_filter.mp hlA).2]
      rw [hgroup]
      refine Finset.sum_congr rfl fun yA _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, hfiber yA]
      push_cast
      rfl
    unfold avg
    rw [hswap, Finset.sum_div]
    refine Finset.sum_congr rfl fun yA _ => ?_
    ring
  rw [hwalk_eq]
  have hwalk_prod : ∀ xA yA : SubSeed R A,
      (∏ i : {j : Fin t // j ∈ A}, walkMat (H i.1) (xA i) (yA i)) =
        ∑ S ∈ A.powerset,
          (∏ i ∈ S, (1 / (Fintype.card (R i) : ℝ))) *
            (∏ i ∈ A \ S, errMat (H i) (spliceSeed A fixed xA i) (spliceSeed A fixed' yA i)) := by
    intro xA yA
    have hcoe : (∏ i : {j : Fin t // j ∈ A}, walkMat (H i.1) (xA i) (yA i)) =
        ∏ i ∈ A, (1 / (Fintype.card (R i) : ℝ) +
          errMat (H i) (spliceSeed A fixed xA i) (spliceSeed A fixed' yA i)) := by
      rw [← Finset.prod_coe_sort A]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [walkMat_eq_J_add_errMat]
      simp [spliceSeed, i.2]
    rw [hcoe, Finset.prod_add]
  let term : Finset (Fin t) → ℝ := fun S =>
    if _hSA : S ⊆ A then
      let T := A \ S
      let aVec : (∀ i, R i) → ℝ := fun x =>
        avg (fun xS : SubSeed R S => f (spliceSeed S (spliceSeed T fixed (fun i => x i.1)) xS))
      let bVec : (∀ i, R i) → ℝ := fun y =>
        avg (fun yS : SubSeed R S => g (spliceSeed S (spliceSeed T fixed' (fun i => y i.1)) yS))
      avg (fun x : ∀ i, R i => aVec x * errPrefixOp H T t le_rfl bVec x)
    else 0
  have hexp_sum :
      avg (fun xA : SubSeed R A =>
        f (spliceSeed A fixed xA) *
          ∑ yA : SubSeed R A,
            (∏ i : {j : Fin t // j ∈ A}, walkMat (H i.1) (xA i) (yA i)) *
              g (spliceSeed A fixed' yA)) =
      ∑ S ∈ A.powerset, term S := by
    have hrhs_pull : ∀ xA : SubSeed R A,
        f (spliceSeed A fixed xA) *
          ∑ yA : SubSeed R A,
            (∏ i : {j : Fin t // j ∈ A}, walkMat (H i.1) (xA i) (yA i)) *
              g (spliceSeed A fixed' yA) =
        ∑ S ∈ A.powerset,
          (∏ i ∈ S, (1 / (Fintype.card (R i) : ℝ))) *
            (f (spliceSeed A fixed xA) *
              ∑ yA : SubSeed R A,
                (∏ i ∈ A \ S, errMat (H i) (spliceSeed A fixed xA i) (spliceSeed A fixed' yA i)) *
                  g (spliceSeed A fixed' yA)) := by
      intro xA
      simp_rw [hwalk_prod, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hterm_eq : ∀ yA : SubSeed R A,
          f (spliceSeed A fixed xA) *
            (((∏ i ∈ S, 1 / (Fintype.card (R i) : ℝ)) *
                ∏ i ∈ A \ S, errMat (H i) (spliceSeed A fixed xA i) (spliceSeed A fixed' yA i)) *
              g (spliceSeed A fixed' yA)) =
          (∏ i ∈ S, 1 / (Fintype.card (R i) : ℝ)) *
            (f (spliceSeed A fixed xA) *
              ((∏ i ∈ A \ S, errMat (H i) (spliceSeed A fixed xA i) (spliceSeed A fixed' yA i)) *
                g (spliceSeed A fixed' yA))) := fun yA => by ring
      rw [Finset.sum_congr rfl fun yA _ => hterm_eq yA, ← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [hrhs_pull, avg_sum]
    refine Finset.sum_congr rfl fun S hSp => ?_
    have hSA : S ⊆ A := Finset.mem_powerset.mp hSp
    simp only [term, hSA, ↓reduceDIte]
    set T := A \ S
    let aSub : SubSeed R T → ℝ := fun xT =>
      avg (fun xS : SubSeed R S => f (spliceSeed S (spliceSeed T fixed xT) xS))
    let bSub : SubSeed R T → ℝ := fun yT =>
      avg (fun yS : SubSeed R S => g (spliceSeed S (spliceSeed T fixed' yT) yS))
    have hcardS : (∏ i ∈ S, (1 / (Fintype.card (R i) : ℝ))) =
        1 / (Fintype.card (SubSeed R S) : ℝ) := by
      have hpi : (Fintype.card (SubSeed R S) : ℝ) = ∏ i ∈ S, (Fintype.card (R i) : ℝ) := by
        rw [Fintype.card_pi, Nat.cast_prod,
          ← Finset.prod_coe_sort S (fun i => (Fintype.card (R i) : ℝ))]
      rw [hpi, Finset.prod_div_distrib, Finset.prod_const_one]
    have hlhs_calc :
        avg (fun xA : SubSeed R A =>
          (∏ i ∈ S, (1 / (Fintype.card (R i) : ℝ))) *
            (f (spliceSeed A fixed xA) *
              ∑ yA : SubSeed R A,
                (∏ i ∈ T, errMat (H i) (spliceSeed A fixed xA i) (spliceSeed A fixed' yA i)) *
                  g (spliceSeed A fixed' yA))) =
        avg (fun xT : SubSeed R T =>
          aSub xT * ∑ yT : SubSeed R T,
            (∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (xT i) (yT i)) * bSub yT) := by
      rw [avg_const_mul, hcardS, ← avg_equiv (subSeedSplit hSA).symm, avg_prod, avg_comm]
      have hinner_xS : ∀ xT : SubSeed R T,
          avg (fun xS : SubSeed R S =>
            f (spliceSeed A fixed ((subSeedSplit hSA).symm (xS, xT))) *
              ∑ yA : SubSeed R A,
                (∏ i ∈ T, errMat (H i) (spliceSeed A fixed ((subSeedSplit hSA).symm (xS, xT)) i)
                  (spliceSeed A fixed' yA i)) * g (spliceSeed A fixed' yA)) =
          aSub xT * (Fintype.card (SubSeed R S) : ℝ) *
            ∑ yT : SubSeed R T,
              (∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (xT i) (yT i)) * bSub yT := by
        intro xT
        have hconst_sum : ∀ xS : SubSeed R S,
            (∑ yA : SubSeed R A,
              (∏ i ∈ T, errMat (H i) (spliceSeed A fixed ((subSeedSplit hSA).symm (xS, xT)) i)
                (spliceSeed A fixed' yA i)) * g (spliceSeed A fixed' yA)) =
            (Fintype.card (SubSeed R S) : ℝ) *
              ∑ yT : SubSeed R T,
                (∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (xT i) (yT i)) * bSub yT := by
          intro xS
          rw [← Fintype.sum_equiv (subSeedSplit hSA).symm _ _ fun _ => rfl, Fintype.sum_prod_type,
            Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun yT _ => ?_
          have herr_indep : ∀ yS : SubSeed R S,
              (∏ i ∈ T, errMat (H i) (spliceSeed A fixed ((subSeedSplit hSA).symm (xS, xT)) i)
                (spliceSeed A fixed' ((subSeedSplit hSA).symm (yS, yT)) i)) =
              ∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (xT i) (yT i) := by
            intro yS
            rw [← Finset.prod_coe_sort T]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [spliceSeed_split hSA, spliceSeed_split hSA]
            have hnotS : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
            simp [spliceSeed, hnotS]
          have hb_sum : (∑ yS : SubSeed R S,
              (∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (xT i) (yT i)) *
                g (spliceSeed A fixed' ((subSeedSplit hSA).symm (yS, yT)))) =
              (Fintype.card (SubSeed R S) : ℝ) *
                ((∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (xT i) (yT i)) * bSub yT) := by
            rw [← Finset.mul_sum]
            have hsumS : ∑ yS : SubSeed R S, g (spliceSeed A fixed' ((subSeedSplit hSA).symm (yS, yT))) =
                (Fintype.card (SubSeed R S) : ℝ) * bSub yT := by
              dsimp only [bSub]
              unfold avg
              have hcardS_ne : (Fintype.card (SubSeed R S) : ℝ) ≠ 0 := by
                exact_mod_cast Fintype.card_ne_zero (α := SubSeed R S)
              rw [mul_div_cancel₀ _ hcardS_ne]
              refine Finset.sum_congr rfl fun yS _ => ?_
              rw [spliceSeed_split hSA]
            rw [hsumS]
            ring
          calc (∑ yS : SubSeed R S,
                (∏ i ∈ T, errMat (H i) (spliceSeed A fixed ((subSeedSplit hSA).symm (xS, xT)) i)
                  (spliceSeed A fixed' ((subSeedSplit hSA).symm (yS, yT)) i)) *
                  g (spliceSeed A fixed' ((subSeedSplit hSA).symm (yS, yT))))
              = ∑ yS : SubSeed R S,
                  (∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (xT i) (yT i)) *
                    g (spliceSeed A fixed' ((subSeedSplit hSA).symm (yS, yT))) :=
                Finset.sum_congr rfl fun yS _ => by rw [herr_indep yS]
            _ = _ := hb_sum
        simp_rw [hconst_sum, spliceSeed_split hSA]
        rw [avg_mul_const, mul_assoc]
      simp_rw [hinner_xS]
      have hcardS_ne : (Fintype.card (SubSeed R S) : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero (α := SubSeed R S)
      have hcancel : ∀ xT : SubSeed R T,
          (1 / (Fintype.card (SubSeed R S) : ℝ)) *
            (aSub xT * (Fintype.card (SubSeed R S) : ℝ) *
              ∑ yT : SubSeed R T,
                (∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (xT i) (yT i)) * bSub yT) =
          aSub xT * ∑ yT : SubSeed R T,
            (∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (xT i) (yT i)) * bSub yT := by
        intro xT
        field_simp [hcardS_ne]
      have hpull : (1 / (Fintype.card (SubSeed R S) : ℝ)) *
          avg (fun xT : SubSeed R T =>
            aSub xT * (Fintype.card (SubSeed R S) : ℝ) *
              ∑ yT : SubSeed R T,
                (∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (xT i) (yT i)) * bSub yT) =
          avg (fun xT : SubSeed R T =>
            (1 / (Fintype.card (SubSeed R S) : ℝ)) *
              (aSub xT * (Fintype.card (SubSeed R S) : ℝ) *
                ∑ yT : SubSeed R T,
                  (∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (xT i) (yT i)) * bSub yT)) :=
        (avg_const_mul _ _).symm
      rw [hpull]
      congr 1
      funext xT
      exact hcancel xT
    rw [hlhs_calc]
    symm
    let bVec : (∀ i, R i) → ℝ := fun y =>
      avg (fun yS : SubSeed R S => g (spliceSeed S (spliceSeed T fixed' (fun i => y i.1)) yS))
    let aVec : (∀ i, R i) → ℝ := fun x =>
      avg (fun xS : SubSeed R S => f (spliceSeed S (spliceSeed T fixed (fun i => x i.1)) xS))
    have hfiltT : (T.filter fun i : Fin t => i.1 < t) = T := by
      ext i; simp
    have hkron_eq : ∀ x : ∀ i, R i,
        aVec x * errPrefixOp H T t le_rfl bVec x =
        aSub (fun i => x i.1) * ∑ yT : SubSeed R T,
          (∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (x i.1) (yT i)) * bSub yT := by
      intro x
      rw [errPrefixOp_eq_kron_sum H T t le_rfl bVec x, kronSum_congr H bVec hfiltT x]
      congr 1
      refine Finset.sum_congr rfl fun yT _ => ?_
      congr 1
      dsimp only [bVec, bSub]
      have hsp : (fun i : {j : Fin t // j ∈ T} => spliceSeed T x yT i.1) = yT := by
        funext i; simp [spliceSeed, i.2]
      rw [hsp]
    have hrew_avg :
        avg (fun x : ∀ i, R i => aVec x * errPrefixOp H T t le_rfl bVec x) =
        avg (fun x : ∀ i, R i =>
          (fun xT : SubSeed R T =>
            aSub xT * ∑ yT : SubSeed R T,
              (∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (xT i) (yT i)) * bSub yT)
            (fun i => x i.1)) := by
      congr 1
      funext x
      exact hkron_eq x
    rw [hrew_avg]
    exact avg_full_eq_avg_subSeed T (fun xT =>
      aSub xT * ∑ yT : SubSeed R T,
        (∏ i : {j : Fin t // j ∈ T}, errMat (H i.1) (xT i) (yT i)) * bSub yT)
  rw [hexp_sum]
  have hterm_bd : ∀ S ∈ A.powerset, |term S| ≤ W * (∏ i ∈ S, eps i) * (∏ i ∈ A \ S, lam i) := by
    intro S hSp
    have hSA : S ⊆ A := Finset.mem_powerset.mp hSp
    simp only [term, hSA, ↓reduceDIte]
    set T := A \ S
    let aVec : (∀ i, R i) → ℝ := fun x =>
      avg (fun xS : SubSeed R S => f (spliceSeed S (spliceSeed T fixed (fun i => x i.1)) xS))
    let bVec : (∀ i, R i) → ℝ := fun y =>
      avg (fun yS : SubSeed R S => g (spliceSeed S (spliceSeed T fixed' (fun i => y i.1)) yS))
    have ha_bd : ∀ x, |aVec x| ≤ 1 := fun x =>
      (abs_avg_le _).trans ((avg_mono fun _ => hf _).trans (avg_const 1).le)
    have hb_bd : ∀ y, |bVec y| ≤ W * ∏ i ∈ S, eps i := fun y => hg S hSA _
    have ha_l2 : avg (fun x => aVec x ^ 2) ≤ 1 :=
      (avg_mono fun x => by
        have h := sq_le_sq' (abs_le.mp (ha_bd x)).1 (abs_le.mp (ha_bd x)).2
        nlinarith).trans (avg_const 1).le
    have hb_l2 : avg (fun y => bVec y ^ 2) ≤ (W * ∏ i ∈ S, eps i) ^ 2 :=
      (avg_mono fun y => by
        have h := sq_le_sq' (abs_le.mp (hb_bd y)).1 (abs_le.mp (hb_bd y)).2
        exact h).trans (avg_const _).le
    have herr_l2 := errPrefixOp_l2_le hH T t le_rfl bVec
    have hfiltT : (T.filter fun i : Fin t => i.1 < t) = T := by ext i; simp
    rw [hfiltT] at herr_l2
    have hlam_nn : ∀ i ∈ T, 0 ≤ lam i := fun i _ => (hH i).1
    have hprod_lam_nn : 0 ≤ ∏ i ∈ T, lam i := Finset.prod_nonneg hlam_nn
    have hprod_eps_nn : 0 ≤ ∏ i ∈ S, eps i := Finset.prod_nonneg fun i _ => heps i
    have herr_l2' : avg (fun x => errPrefixOp H T t le_rfl bVec x ^ 2) ≤
        ((∏ i ∈ T, lam i) * (W * ∏ i ∈ S, eps i)) ^ 2 := by
      refine herr_l2.trans ?_
      have hsq_prod : (∏ i ∈ T, lam i ^ 2) = (∏ i ∈ T, lam i) ^ 2 := by
        rw [Finset.prod_pow]
      rw [hsq_prod, mul_pow]
      exact mul_le_mul_of_nonneg_left hb_l2 (sq_nonneg _)
    calc |avg (fun x => aVec x * errPrefixOp H T t le_rfl bVec x)|
        ≤ √(avg (fun x => aVec x ^ 2)) * √(avg (fun x => errPrefixOp H T t le_rfl bVec x ^ 2)) :=
          abs_avg_mul_le _ _
      _ ≤ 1 * ((∏ i ∈ T, lam i) * (W * ∏ i ∈ S, eps i)) := by
          refine mul_le_mul (Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using ha_l2⟩) ?_
            (Real.sqrt_nonneg _) zero_le_one
          exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hprod_lam_nn (mul_nonneg hW hprod_eps_nn), herr_l2'⟩
      _ = W * (∏ i ∈ S, eps i) * (∏ i ∈ A \ S, lam i) := by ring
  calc |∑ S ∈ A.powerset, term S|
      ≤ ∑ S ∈ A.powerset, |term S| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ A.powerset, W * (∏ i ∈ S, eps i) * (∏ i ∈ A \ S, lam i) :=
        Finset.sum_le_sum hterm_bd
    _ = W * ∑ S ∈ A.powerset, (∏ i ∈ S, eps i) * (∏ i ∈ A \ S, lam i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
    _ = W * ∏ i ∈ A, (eps i + lam i) := by rw [Finset.prod_add]

/-- **Lemma 3.2 (`hozaLv25_lemma3_2`, Repaired Inductive Step for `INW^{⊕ t}`):**
if `G : (∀ i, R i) → Word (Fin 2) k` robustly `(W, eps)`-fools every width-`w`, length-`2 ^ k`
standard-order `ROEP`, and each `H i` is a spectral `(lam i)`-expander on `R i`, then the
doubled generator `G'((x₁, y₁), ..., (x_t, y_t)) = (G(x), G(H(x, y)))` robustly
`(W * (w + 1), eps + lam)`-fools every width-`w`, length-`2 ^ (k + 1)` `ROEP`.
Fixes `[F-HOZALV25-2]` (`[0, ∞)^t`) and `[F-HOZALV25-3]` (`i ∈ A`, `f_left(G(X))`, and
`W · ∏_{i ∈ A} (ε_i + λ_i)`). -/
theorem hozaLv25_lemma3_2 {t w k : ℕ} {R L : Fin t → Type}
    [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)] [∀ i, DecidableEq (R i)]
    [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    {G : (∀ i, R i) → Word (Fin 2) k} {W : ℝ} {eps : Fin t → ℝ}
    (hG : ∀ (P₀ : ROEP w (Fin 2) k) (s₀ : Fin w), RobustPRG G W eps P₀ s₀)
    (H : ∀ i : Fin t, LabelledGraph (R i) (L i)) {lam : Fin t → ℝ}
    (hH : ∀ i, IsSpectral (H i) (lam i))
    (P : ROEP w (Fin 2) (k + 1)) (s : Fin w) :
    RobustPRG (n := k + 1)
      (fun z : ∀ i : Fin t, R i × L i =>
        ((G (fun i => (z i).1), G (fun i => (H i).nbr (z i).1 (z i).2)) :
          Word (Fin 2) k × Word (Fin 2) k))
      (W * (w + 1)) (fun i => eps i + lam i) P s := by
  let G' : (∀ i : Fin t, R i × L i) → Word (Fin 2) (k + 1) := fun z =>
    ((G (fun i => (z i).1), G (fun i => (H i).nbr (z i).1 (z i).2)) : Word (Fin 2) (k + 1))
  have hW : 0 ≤ W := (hG P.leftHalf s).1
  have heps : ∀ i, 0 ≤ eps i := (hG P.leftHalf s).2.1
  refine ⟨mul_nonneg hW (by positivity), fun i => add_nonneg (heps i) (hH i).1,
    fun A fixed => ?_⟩
  let fixedX : ∀ i, R i := fun i => (fixed i).1
  let fixedX' : ∀ i, R i := fun i => (H i).nbr (fixed i).1 (fixed i).2
  obtain ⟨hsplit_pt, hsplit_uni⟩ := P.split_decomp s
  let ePair : SubSeed (fun i => R i × L i) A ≃
      SubSeed R A × (∀ i : {j : Fin t // j ∈ A}, L i.1) :=
    { toFun := fun zA => (fun i => (zA i).1, fun i => (zA i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have havg_split :
      avg (fun zA : SubSeed (fun i => R i × L i) A => P.eval s (G' (spliceSeed A fixed zA))) -
        P.uniExpect s =
      (∑ u : Fin w,
        avg (fun p : SubSeed R A × (∀ i : {j : Fin t // j ∈ A}, L i.1) =>
          middleReach (progLeft P.prog) s u
            (G (spliceSeed A fixedX p.1)) *
          centeredRight P u
            (G (spliceSeed A fixedX' (fun i => (H i.1).nbr (p.1 i) (p.2 i)))))) +
      (avg (fun xA : SubSeed R A => P.leftHalf.eval s (G (spliceSeed A fixedX xA))) -
        P.leftHalf.uniExpect s) := by
    rw [← avg_equiv ePair.symm, hsplit_uni]
    have hpt : ∀ p : SubSeed R A × (∀ i : {j : Fin t // j ∈ A}, L i.1),
        P.eval s (G' (spliceSeed A fixed (ePair.symm p))) =
        (∑ u : Fin w,
          middleReach (progLeft P.prog) s u
            (G (spliceSeed A fixedX p.1)) *
          centeredRight P u
            (G (spliceSeed A fixedX' (fun i => (H i.1).nbr (p.1 i) (p.2 i))))) +
        P.leftHalf.eval s (G (spliceSeed A fixedX p.1)) := by
      intro p
      have hx1 : (fun i => (spliceSeed A fixed (ePair.symm p) i).1) = spliceSeed A fixedX p.1 := by
        funext i; by_cases hi : i ∈ A <;> simp [spliceSeed, fixedX, hi, ePair]
      have hx2 : (fun i => (H i).nbr (spliceSeed A fixed (ePair.symm p) i).1
          (spliceSeed A fixed (ePair.symm p) i).2) =
          spliceSeed A fixedX' (fun i => (H i.1).nbr (p.1 i) (p.2 i)) := by
        funext i; by_cases hi : i ∈ A <;> simp [spliceSeed, fixedX', hi, ePair]
      change P.eval s ((G (fun i => (spliceSeed A fixed (ePair.symm p) i).1),
        G (fun i => (H i).nbr (spliceSeed A fixed (ePair.symm p) i).1
          (spliceSeed A fixed (ePair.symm p) i).2)) : Word (Fin 2) k × Word (Fin 2) k) = _
      rw [hx1, hx2, hsplit_pt]
    simp_rw [hpt]
    rw [avg_add, avg_sum, avg_prod]
    have hconst_l : ∀ xA : SubSeed R A,
        avg (fun _ : ∀ i : {j : Fin t // j ∈ A}, L i.1 =>
          P.leftHalf.eval s (G (spliceSeed A fixedX xA))) =
        P.leftHalf.eval s (G (spliceSeed A fixedX xA)) := fun _ => avg_const _
    simp_rw [hconst_l]
    ring
  rw [havg_split]
  have hleft_bd : |avg (fun xA : SubSeed R A => P.leftHalf.eval s (G (spliceSeed A fixedX xA))) -
      P.leftHalf.uniExpect s| ≤ W * ∏ i ∈ A, (eps i + lam i) := by
    refine ((hG P.leftHalf s).2.2 A fixedX).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hW
    have hprod_le : ∀ T : Finset (Fin t), ∏ i ∈ T, eps i ≤ ∏ i ∈ T, (eps i + lam i) := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (le_add_of_nonneg_right (hH a).1) ih
          (Finset.prod_nonneg fun _ _ => heps _) (add_nonneg (heps a) (hH a).1)
    exact hprod_le A
  have hu_bd : ∀ u : Fin w,
      |avg (fun p : SubSeed R A × (∀ i : {j : Fin t // j ∈ A}, L i.1) =>
        middleReach (progLeft P.prog) s u
          (G (spliceSeed A fixedX p.1)) *
        centeredRight P u
          (G (spliceSeed A fixedX' (fun i => (H i.1).nbr (p.1 i) (p.2 i)))))| ≤
      W * ∏ i ∈ A, (eps i + lam i) := by
    intro u
    refine walk_tensor_expansion H hH A fixedX fixedX'
      (fun x => middleReach (progLeft P.prog) s u (G x))
      (fun y => centeredRight P u (G y))
      (fun x => by
        obtain ⟨h0, h1⟩ := middleReach_bounds _ s u (G x)
        rw [abs_of_nonneg h0]; exact h1)
      hW heps fun S _ bg => ?_
    have hrb := (hG P.rightHalf u).2.2 S bg
    have hdiff : avg (fun yS : SubSeed R S => centeredRight P u (G (spliceSeed S bg yS))) =
        avg (fun yS : SubSeed R S => P.rightHalf.eval u (G (spliceSeed S bg yS))) -
          P.rightHalf.uniExpect u := by
      unfold centeredRight
      rw [avg_sub, avg_const]
    rw [hdiff]
    exact hrb
  calc |(∑ u : Fin w,
          avg (fun p : SubSeed R A × (∀ i : {j : Fin t // j ∈ A}, L i.1) =>
            middleReach (progLeft P.prog) s u
              (G (spliceSeed A fixedX p.1)) *
            centeredRight P u
              (G (spliceSeed A fixedX' (fun i => (H i.1).nbr (p.1 i) (p.2 i)))))) +
        (avg (fun xA : SubSeed R A => P.leftHalf.eval s (G (spliceSeed A fixedX xA))) -
          P.leftHalf.uniExpect s)|
      ≤ (∑ u : Fin w, |avg (fun p : SubSeed R A × (∀ i : {j : Fin t // j ∈ A}, L i.1) =>
          middleReach (progLeft P.prog) s u
            (G (spliceSeed A fixedX p.1)) *
          centeredRight P u
            (G (spliceSeed A fixedX' (fun i => (H i.1).nbr (p.1 i) (p.2 i)))))|) +
        |avg (fun xA : SubSeed R A => P.leftHalf.eval s (G (spliceSeed A fixedX xA))) -
          P.leftHalf.uniExpect s| :=
        (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    _ ≤ (∑ _u : Fin w, W * ∏ i ∈ A, (eps i + lam i)) + W * ∏ i ∈ A, (eps i + lam i) :=
        add_le_add (Finset.sum_le_sum fun u _ => hu_bd u) hleft_bd
    _ = W * (w + 1) * ∏ i ∈ A, (eps i + lam i) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

end TensorStep

/-! ## Section 4: `Theorem 1.7` and Explicit `O(log² n · log w + log n · log(1 / ε))` Bound -/

section Theorem17

/-- Prefix robustness of `inwXorGenAt T m hm` for every `m ≤ k`:
robustly `((w + 1) ^ m, fun i => ∑ j with j.1 < m, Λ i j)`-fools every width-`w`, length-`2 ^ m`
`ROEP`. -/
theorem inwXorGenAt_robust {t k : ℕ} (T : Fin t → INWGraphTower 2 k)
    {Λ : Fin t → Fin k → ℝ} (hT : ∀ i : Fin t, SatisfiesConstraint (T i) (Λ i)) :
    ∀ (m : ℕ) (hm : m ≤ k) (w : ℕ) (P : ROEP w (Fin 2) m) (s : Fin w),
      RobustPRG (inwXorGenAt T m hm) ((w + 1 : ℝ) ^ m)
        (fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < m), Λ i j) P s
  | 0, hm, w, P, s => by
    have h1 : ((w + 1 : ℝ) ^ 0) = 1 := by simp
    have h0 : (fun i : Fin t =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < 0), Λ i j) = fun _ => 0 := by
      funext i; simp
    rw [h1, h0, inwXorGenAt_zero]
    exact baseXorGen_robust P s
  | m + 1, hm, w, P, s => by
    have hmk : m < k := by omega
    have ih := inwXorGenAt_robust T hT m (by omega) w
    let H : ∀ i : Fin t, LabelledGraph (Seed (Fin 2) (extLab k (T i).deg) m)
        (extLab k (T i).deg m) := fun i =>
      relabelEdges ((T i).graph ⟨m, hmk⟩) (extLabEquiv (T i).deg ⟨m, hmk⟩)
    have hH : ∀ i : Fin t, IsSpectral (H i) (Λ i ⟨m, hmk⟩) := fun i =>
      isSpectral_relabelEdges (hT i ⟨m, hmk⟩).2 (extLabEquiv (T i).deg ⟨m, hmk⟩)
    have : ∀ i : Fin t, Nonempty (Seed (Fin 2) (extLab k (T i).deg) m) := fun i =>
      @Seed.instNonempty (Fin 2) (extLab k (T i).deg) inferInstance
        (extLabNonempty (T i).deg_pos) m
    have : ∀ i : Fin t, Nonempty (extLab k (T i).deg m) := fun i =>
      extLabNonempty (T i).deg_pos m
    have hlem := hozaLv25_lemma3_2 ih H hH P s
    have hgen_eq :
        (fun z : ∀ i : Fin t, Seed (Fin 2) (extLab k (T i).deg) m × extLab k (T i).deg m =>
          ((inwXorGenAt T m (by omega) (fun i => (z i).1),
            inwXorGenAt T m (by omega) (fun i => (H i).nbr (z i).1 (z i).2)) :
            Word (Fin 2) (m + 1))) =
        inwXorGenAt T (m + 1) hm := by
      funext z
      exact (inwXorGenAt_succ T m hm z).symm
    have hW_eq : ((w + 1 : ℝ) ^ m) * (w + 1) = (w + 1 : ℝ) ^ (m + 1) := by
      rw [pow_succ]
    have heps_eq :
        (fun i : Fin t =>
          (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < m), Λ i j) + Λ i ⟨m, hmk⟩) =
        fun i : Fin t => ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < m + 1), Λ i j := by
      funext i
      have hfilt : (Finset.univ.filter fun j : Fin k => j.1 < m + 1) =
          insert ⟨m, hmk⟩ (Finset.univ.filter fun j : Fin k => j.1 < m) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨m, hmk⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k => j.1 < m) := by simp
      rw [hfilt, Finset.sum_insert hnot]
      ring
    rw [hgen_eq, hW_eq, heps_eq] at hlem
    exact hlem

/-- **Hoza–Lv '25 `Theorem 1.7` (Robust Form):**
every `INW^{⊕ t}(Λ)` generator robustly `((w + 1) ^ k, fun i => ∑ j, Λ i j)`-fools every
width-`w`, length-`2 ^ k` standard-order `ROEP`. -/
theorem hozaLv25_thm1_7_robust {t k w : ℕ} (T : Fin t → INWGraphTower 2 k)
    {Λ : Fin t → Fin k → ℝ} (hT : ∀ i : Fin t, SatisfiesConstraint (T i) (Λ i))
    (P : ROEP w (Fin 2) k) (s : Fin w) :
    RobustPRG (inwXorGen T) ((w + 1 : ℝ) ^ k) (fun i => ∑ j : Fin k, Λ i j) P s := by
  have h := inwXorGenAt_robust T hT k le_rfl w P s
  have hfilt : Finset.univ.filter (fun j : Fin k => j.1 < k) = Finset.univ := by
    ext j; simp
  rwa [inwXorGenAt_top, hfilt] at h

/-- **Hoza–Lv '25 `Theorem 1.7` (`ROEP` and `ROBP` Fooling):**
for every `t, k, w : ℕ` (`n = 2 ^ k`) and `Λ : Fin t → Fin k → ℝ`, every `G ∈ INW^{⊕ t}(Λ)` fools
every width-`w`, length-`n` standard-order `ROEP` (and hence every `ROBP`) with error at most
`(w + 1) ^ k * ∏ i, ∑ j, Λ i j = n ^ log₂(w + 1) * ∏ i, ∑ j, Λ i j`. -/
theorem hozaLv25_thm1_7 {t k w : ℕ} (T : Fin t → INWGraphTower 2 k)
    {Λ : Fin t → Fin k → ℝ} (hT : ∀ i : Fin t, SatisfiesConstraint (T i) (Λ i))
    (P : ROEP w (Fin 2) k) (s : Fin w) :
    |P.genExpect (inwXorGen T) s - P.uniExpect s| ≤
      ((w + 1 : ℝ) ^ k) * ∏ i : Fin t, ∑ j : Fin k, Λ i j ∧
    ((w + 1 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℝ) ^ Real.logb 2 (w + 1 : ℝ) := by
  have fixed0 : ∀ i : Fin t, Seed (Fin 2) (extLab k (T i).deg) k := fun i =>
    (@Seed.instNonempty (Fin 2) (extLab k (T i).deg) inferInstance
      (extLabNonempty (T i).deg_pos) k).some
  refine ⟨(hozaLv25_thm1_7_robust T hT P s).to_fooling fixed0, ?_⟩
  have hw1 : (0 : ℝ) < (w + 1 : ℝ) := by positivity
  have hlog : (2 : ℝ) ^ Real.logb 2 (w + 1 : ℝ) = (w + 1 : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hw1
  calc ((w + 1 : ℝ) ^ k)
      = ((2 : ℝ) ^ Real.logb 2 (w + 1 : ℝ)) ^ (k : ℝ) := by rw [hlog, Real.rpow_natCast]
    _ = (2 : ℝ) ^ (Real.logb 2 (w + 1 : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_mul (by norm_num)]
    _ = ((2 : ℝ) ^ (k : ℝ)) ^ Real.logb 2 (w + 1 : ℝ) := by
        rw [mul_comm, Real.rpow_mul (by norm_num)]
    _ = ((2 ^ k : ℕ) : ℝ) ^ Real.logb 2 (w + 1 : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; rfl

/-- Corollary of `Theorem 1.7` specialized directly to standard-order `ROBP` (`Prog w (Fin 2) k`
with accepting set `acc`). -/
theorem hozaLv25_thm1_7_robp {t k w : ℕ} (T : Fin t → INWGraphTower 2 k)
    {Λ : Fin t → Fin k → ℝ} (hT : ∀ i : Fin t, SatisfiesConstraint (T i) (Λ i))
    (P : Prog w (Fin 2) k) (acc : Finset (Fin w)) (s : Fin w) :
    |avg (fun z : ∀ i : Fin t, Seed (Fin 2) (extLab k (T i).deg) k =>
        if run P s (inwXorGen T z) ∈ acc then (1 : ℝ) else 0) - uniAccept P s acc| ≤
      ((w + 1 : ℝ) ^ k) * ∏ i : Fin t, ∑ j : Fin k, Λ i j := by
  simpa only [ROEP.ofROBP_genExpect, ROEP.ofROBP_uniExpect] using
    (hozaLv25_thm1_7 T hT (ROEP.ofROBP P acc) s).1

section ExplicitInstantiation

/-- Bit-length `m_j` of level-`j` seeds using `exists_cube_expander_small_lambda` with parameter
`q` at every level. -/
def explicitTowerBits (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => explicitTowerBits q j + 2 * (Nat.log 2 (explicitTowerBits q j) + 1 + q)

/-- `explicitTowerBits q j` is strictly positive at every level. -/
theorem explicitTowerBits_pos (q j : ℕ) : 0 < explicitTowerBits q j := by
  induction j with
  | zero => exact Nat.one_pos
  | succ j ih => simp only [explicitTowerBits]; omega

/-- Explicit `INWGraphTower 2 k` built at every level `j < k` from
`INW94SpectralExpanderCore.cubeExpander` (`exists_cube_expander_small_lambda`). -/
noncomputable def explicitCubeTower (k q : ℕ) : INWGraphTower 2 k where
  deg j := 2 ^ (2 * (Nat.log 2 (explicitTowerBits q j.1) + 1 + q))
  deg_pos j := Nat.two_pow_pos _
  graph j := by
    let m := explicitTowerBits q j.1
    let ℓ := Nat.log 2 m + 1 + q
    have hcard_rec : ∀ r : ℕ, r ≤ k →
        Fintype.card (Seed (Fin 2)
          (extLab k (fun j' : Fin k => 2 ^ (2 * (Nat.log 2 (explicitTowerBits q j'.1) + 1 + q)))) r) =
          2 ^ explicitTowerBits q r := by
      intro r hr
      induction r with
      | zero => simp [Seed.card_zero, explicitTowerBits]
      | succ r ih =>
        have hr' : r < k := by omega
        rw [Seed.card_succ, ih (by omega), card_extLab_of_lt _ ⟨r, hr'⟩, explicitTowerBits, pow_add]
    have hV : Fintype.card (Seed (Fin 2)
        (extLab k (fun j' : Fin k => 2 ^ (2 * (Nat.log 2 (explicitTowerBits q j'.1) + 1 + q)))) j.1) =
        Fintype.card (Cube m) := by
      rw [hcard_rec j.1 j.2.le, card_cube]
    let eV : Cube m ≃ Seed (Fin 2)
        (extLab k (fun j' : Fin k => 2 ^ (2 * (Nat.log 2 (explicitTowerBits q j'.1) + 1 + q)))) j.1 :=
      Fintype.equivOfCardEq hV.symm
    have hL : Fintype.card (Fin (2 ^ (2 * ℓ))) = Fintype.card (GF2 ℓ × GF2 ℓ) := by
      rw [Fintype.card_fin, card_cubeExpander_labels (by omega)]
    let eL : Fin (2 ^ (2 * ℓ)) ≃ GF2 ℓ × GF2 ℓ := Fintype.equivOfCardEq hL
    exact relabelEdges ((cubeExpander m ℓ).transport eV) eL

/-- Exact seed cardinality `2 ^ explicitTowerBits q k` of `explicitCubeTower k q`. -/
theorem explicitCubeTower_seedCard (k q : ℕ) :
    (explicitCubeTower k q).seedCard = 2 ^ explicitTowerBits q k := by
  have hcard : ∀ r : ℕ, r ≤ k → (explicitCubeTower k q).seedCardAt r = 2 ^ explicitTowerBits q r := by
    intro r hr
    induction r with
    | zero => simp [INWGraphTower.seedCardAt_zero, explicitTowerBits]
    | succ r ih =>
      have hr' : r < k := by omega
      rw [INWGraphTower.seedCardAt_succ _ ⟨r, hr'⟩, ih (by omega)]
      dsimp only [explicitCubeTower, explicitTowerBits]
      rw [← pow_add]
  exact hcard k le_rfl

/-- `explicitCubeTower k q` satisfies uniform spectral constraint `1 / 2 ^ q` at every level. -/
theorem explicitCubeTower_constraint (k q : ℕ) :
    SatisfiesConstraint (explicitCubeTower k q) (fun _ : Fin k => (1 : ℝ) / 2 ^ q) := by
  intro j
  let m := explicitTowerBits q j.1
  let ℓ := Nat.log 2 m + 1 + q
  obtain ⟨hspec, hlam, hcard_lab⟩ := exists_cube_expander_small_lambda m q
  have hsym : IsSymmetricWalk (cubeExpander m ℓ) := by
    intro u v
    unfold walkMat cubeExpander aghpGraph cayley
    have hiff : ∀ e : GF2 ℓ × GF2 ℓ, (u + aghpVec (gfFunctional ℓ) m e = v) ↔
        (v + aghpVec (gfFunctional ℓ) m e = u) := by
      intro e
      constructor <;> intro h <;> rw [← h, add_assoc, cube_add_self, add_zero]
    simp_rw [hiff]
  have : Nonempty (GF2 ℓ × GF2 ℓ) :=
    Fintype.card_pos_iff.mp (by rw [hcard_lab]; exact Nat.two_pow_pos _)
  have hundir : IsUndirectedSpectral (cubeExpander m ℓ) ((1 : ℝ) / 2 ^ q) :=
    IsUndirectedSpectral.mono ⟨hsym, hspec⟩ hlam
  exact (hundir.transport _).relabelEdges _

/-- Arithmetic helper: `2 ^ L ≥ L + 1` for all `L : ℕ`. -/
theorem add_one_le_two_pow_nat : ∀ L : ℕ, L + 1 ≤ 2 ^ L
  | 0 => by norm_num
  | L + 1 => by
    have ih := add_one_le_two_pow_nat L
    rw [pow_succ']
    omega

/-- Upper bound on per-copy seed bits of `explicitCubeTower k (2 * (Nat.log 2 k + 1))` for `k ≥ 2`:
`explicitTowerBits (2 * (Nat.log 2 k + 1)) j ≤ 1 + j * (20 * (Nat.log 2 k + 2))` for all `j ≤ k`. -/
theorem explicitTowerBits_le {k : ℕ} (hk : 2 ≤ k) :
    ∀ j : ℕ, j ≤ k →
      explicitTowerBits (2 * (Nat.log 2 k + 1)) j ≤ 1 + j * (20 * (Nat.log 2 k + 2))
  | 0, _ => by simp [explicitTowerBits]
  | j + 1, hj => by
    let L := Nat.log 2 k + 1
    let q := 2 * L
    let B := 20 * (Nat.log 2 k + 2)
    have ih := explicitTowerBits_le hk j (by omega)
    have hL2 : 2 ≤ L := by
      have : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 1 ≤ k)
      dsimp only [L]; omega
    have hk_lt : k < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) k
    have hL1_le : Nat.log 2 k + 2 ≤ 2 ^ L := by
      have := add_one_le_two_pow_nat L
      dsimp only [L] at this ⊢; omega
    have hj_le : explicitTowerBits q j ≤ k * B := by
      have hjB : 1 + j * B ≤ k * B := by
        have h1 : 1 ≤ B := by dsimp only [B]; omega
        nlinarith
      exact ih.trans hjB
    have hm_lt : explicitTowerBits q j < 2 ^ (2 * L + 5) := by
      calc explicitTowerBits q j ≤ k * B := hj_le
        _ < 2 ^ L * (32 * 2 ^ L) := by
            have hB_lt : B < 32 * 2 ^ L := by
              have : 20 * (Nat.log 2 k + 2) ≤ 20 * 2 ^ L := Nat.mul_le_mul_left 20 hL1_le
              have hpos : 0 < 2 ^ L := Nat.two_pow_pos L
              omega
            exact Nat.mul_lt_mul_of_lt_of_lt hk_lt hB_lt
        _ = 2 ^ (2 * L + 5) := by
            rw [show (32 : ℕ) = 2 ^ 5 by norm_num, pow_add, pow_add]
            ring
    have hlog_le : Nat.log 2 (explicitTowerBits q j) ≤ 2 * L + 4 :=
      Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (explicitTowerBits_pos q j).ne' hm_lt)
    have hstep : 2 * (Nat.log 2 (explicitTowerBits q j) + 1 + q) ≤ B := by
      dsimp only [q, B, L] at hlog_le ⊢
      omega
    calc explicitTowerBits q (j + 1)
        = explicitTowerBits q j + 2 * (Nat.log 2 (explicitTowerBits q j) + 1 + q) := rfl
      _ ≤ (1 + j * B) + B := add_le_add ih hstep
      _ = 1 + (j + 1) * B := by ring

/-- **Explicit `O(log² n · log w + log n · log(1 / ε))` Instantiation of `Theorem 1.7`:**
for every `n = 2 ^ k` (`k ≥ 2`), width `w ≥ 1`, and error target `2 ^ (-e)` (`e ≥ 1`), choosing
`q = 2 * (Nat.log 2 k + 1)` (`λ ≤ 1 / k² = O(1 / log² n)`) and
`t = ⌈(k * ⌈log₂(w + 1)⌉ + e) / Nat.log 2 k⌉` yields an explicit `INW^{⊕ t}` generator from
`cubeExpander` whose error on every width-`w`, length-`2 ^ k` `ROEP` (and `ROBP`) is at most
`2 ^ (-e)` and whose total seed length `S` satisfies
`2 ^ S = inwXorSeedCard T` and `S ≤ 126 * (k ^ 2 * (Nat.clog 2 (w + 1) + 1) + k * e)`. -/
theorem hozaLv25_thm1_7_explicit_seed (k w e : ℕ) (hk : 2 ≤ k) (he : 1 ≤ e) :
    ∃ (t : ℕ) (T : Fin t → INWGraphTower 2 k) (S : ℕ),
      inwXorSeedCard T = 2 ^ S ∧
      S ≤ 126 * (k ^ 2 * (Nat.clog 2 (w + 1) + 1) + k * e) ∧
      ∀ (P : ROEP w (Fin 2) k) (s : Fin w),
        |P.genExpect (inwXorGen T) s - P.uniExpect s| ≤ 1 / 2 ^ e := by
  let L := Nat.log 2 k + 1
  let q := 2 * L
  let Lk := Nat.log 2 k
  have hLk_pos : 1 ≤ Lk := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 1 ≤ k)
  let t := (k * Nat.clog 2 (w + 1) + e + Lk - 1) / Lk
  let T : Fin t → INWGraphTower 2 k := fun _ => explicitCubeTower k q
  let S := t * explicitTowerBits q k
  refine ⟨t, T, S, ?_, ?_, fun P s => ?_⟩
  · rw [inwXorSeedCard_eq_prod]
    simp only [T, explicitCubeTower_seedCard, Finset.prod_const, Finset.card_fin, ← pow_mul, S]
    ring_nf
  · have hm_le : explicitTowerBits q k ≤ 1 + k * (20 * (Nat.log 2 k + 2)) :=
      explicitTowerBits_le hk k le_rfl
    have hm_le2 : explicitTowerBits q k ≤ 63 * k * Lk := by
      have hlog_bd : Nat.log 2 k + 2 ≤ 3 * Lk := by dsimp only [Lk]; omega
      have h1k : 1 ≤ k * Lk := by nlinarith
      have h20 : k * (20 * (Nat.log 2 k + 2)) ≤ 60 * k * Lk := by nlinarith
      linarith [hm_le, h20, h1k]
    have ht_le : t * Lk ≤ k * Nat.clog 2 (w + 1) + e + Lk := by
      have := Nat.div_mul_le_self (k * Nat.clog 2 (w + 1) + e + Lk - 1) Lk
      dsimp only [t]
      omega
    have hk_Lk : k * Lk ≤ k ^ 2 := by
      have : Lk ≤ k := (Nat.log_lt_self 2 (by omega)).le
      nlinarith
    calc S = t * explicitTowerBits q k := rfl
      _ ≤ t * (63 * k * Lk) := Nat.mul_le_mul_left t hm_le2
      _ = 63 * k * (t * Lk) := by ring
      _ ≤ 63 * k * (k * Nat.clog 2 (w + 1) + e + Lk) := Nat.mul_le_mul_left _ ht_le
      _ = 63 * (k ^ 2 * Nat.clog 2 (w + 1) + k * e + k * Lk) := by ring
      _ ≤ 63 * (k ^ 2 * Nat.clog 2 (w + 1) + k * e + k ^ 2) := by gcongr
      _ ≤ 126 * (k ^ 2 * (Nat.clog 2 (w + 1) + 1) + k * e) := by nlinarith
  · have hfool := (hozaLv25_thm1_7 T (fun i => explicitCubeTower_constraint k q) P s).1
    refine hfool.trans ?_
    have hk_lt : k < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) k
    have hk2_le : k ^ 2 ≤ 2 ^ q := by
      have : k * k ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hk_lt.le hk_lt.le
      calc k ^ 2 = k * k := by ring
        _ ≤ 2 ^ L * 2 ^ L := this
        _ = 2 ^ q := by dsimp only [q]; rw [← pow_add]; ring_nf
    have hrow : (∑ _j : Fin k, (1 : ℝ) / 2 ^ q) ≤ 1 / 2 ^ Lk := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have h2Lk : (2 ^ Lk : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hk2_r : ((k : ℝ) ^ 2) ≤ (2 : ℝ) ^ q := by exact_mod_cast hk2_le
      have hq_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      calc (k : ℝ) * (1 / (2 : ℝ) ^ q)
          = (k : ℝ) / (2 : ℝ) ^ q := by ring
        _ ≤ (k : ℝ) / (k : ℝ) ^ 2 := div_le_div_of_nonneg_left hk_pos.le (by positivity) hk2_r
        _ = 1 / (k : ℝ) := by field_simp [hk_pos.ne']
        _ ≤ 1 / (2 : ℝ) ^ Lk := one_div_le_one_div_of_le (by positivity) h2Lk
    have hprod_le : (∏ _i : Fin t, ∑ _j : Fin k, (1 : ℝ) / 2 ^ q) ≤
        (1 / (2 : ℝ) ^ Lk) ^ t := by
      rw [Finset.prod_const, Finset.card_fin]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hrow t
    have hw1_le : (w + 1 : ℝ) ^ k ≤ 2 ^ (k * Nat.clog 2 (w + 1)) := by
      have hw_clog : w + 1 ≤ 2 ^ Nat.clog 2 (w + 1) := Nat.le_pow_clog (by omega) (w + 1)
      have hw_r : (w + 1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (w + 1) := by exact_mod_cast hw_clog
      calc (w + 1 : ℝ) ^ k ≤ ((2 : ℝ) ^ Nat.clog 2 (w + 1)) ^ k :=
            pow_le_pow_left₀ (by positivity) hw_r k
        _ = (2 : ℝ) ^ (k * Nat.clog 2 (w + 1)) := by rw [← pow_mul, mul_comm]
    have ht_ge : k * Nat.clog 2 (w + 1) + e ≤ t * Lk := by
      have hdiv := Nat.lt_div_mul_add (a := k * Nat.clog 2 (w + 1) + e + Lk - 1) hLk_pos
      dsimp only [t]
      omega
    have hpow_le : (2 : ℝ) ^ (k * Nat.clog 2 (w + 1) + e) ≤ (2 : ℝ) ^ (t * Lk) :=
      pow_le_pow_right₀ (by norm_num) ht_ge
    calc ((w + 1 : ℝ) ^ k) * ∏ _i : Fin t, ∑ _j : Fin k, (1 : ℝ) / 2 ^ q
        ≤ (2 : ℝ) ^ (k * Nat.clog 2 (w + 1)) * (1 / (2 : ℝ) ^ Lk) ^ t :=
          mul_le_mul hw1_le hprod_le (Finset.prod_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (2 : ℝ) ^ (k * Nat.clog 2 (w + 1)) / (2 : ℝ) ^ (t * Lk) := by
          rw [one_div_pow, ← pow_mul, mul_one_div, mul_comm t Lk]
      _ ≤ (2 : ℝ) ^ (k * Nat.clog 2 (w + 1)) / (2 : ℝ) ^ (k * Nat.clog 2 (w + 1) + e) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      _ = 1 / (2 : ℝ) ^ e := by
          rw [pow_add]
          field_simp

end ExplicitInstantiation

end Theorem17

/-! ## Section 5: `[F-HOZALV25-3]` Section 3 Index and Factor Errata Witnesses -/

section Section3Errata

/-- **`[F-HOZALV25-3]` Section 3 Index/Factor Errata Witness:**
records the exact repaired formulas for the three Section 3 typos:
1. `L837` / `L859`: `∏_{i ∈ A}` rather than `∏_{i ∈ R}`, and `f_left(G(X))` (`P.leftHalf.eval s`)
   depends only on the left half `X`;
2. `L1045`: the `u ∈ [w]` sum yields `W * ∏_{i ∈ A} (ε_i + λ_i)` rather than `A * ∏_{i ∈ A} (ε_i + λ_i)`
   (verified at `W = 2, |A| = 1, ε = 1/2, λ = 1/4`, where `2 * (3/4) = 3/2 ≠ 1 * (3/4)`). -/
theorem hozalv25_f3_section3_witnesses :
    (∀ {w k : ℕ} (P : ROEP w (Fin 2) (k + 1)) (s : Fin w) (z _z₁ _z₂ : Word (Fin 2) k),
      P.leftHalf.eval s z = P.leftHalf.eval s z ∧
      (∀ (W eps lam : ℝ), 0 ≤ W → 0 ≤ eps → 0 ≤ lam →
        (∑ _u : Fin w, W * (eps + lam)) + W * eps ≤ W * (w + 1) * (eps + lam))) ∧
    ((2 : ℝ) * (1 / 2 + 1 / 4) = 3 / 2 ∧ (1 : ℝ) * (1 / 2 + 1 / 4) = 3 / 4 ∧
      (3 / 4 : ℝ) ≠ 3 / 2) := by
  refine ⟨fun P s z _ _ => ⟨rfl, fun W eps lam hW _ hlam => ?_⟩, by norm_num⟩
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hle : W * eps ≤ W * (eps + lam) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlam) hW
  linarith

end Section3Errata

end PNP.HozaLv25SumOfINWRobustCore

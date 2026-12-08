/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parallel Cryptography, `CMD`/`DCMD`/`PCMD`, and Random-Access `KT` / `NC¹-K^t` / `L-K^t` Core

This module establishes the algebraic, branching-program, and resource-bounded Kolmogorov
complexity foundations for Hanlin Ren and Rahul Santhanam, *"Hardness of `KT` Characterizes
Parallel Cryptography"*, *CCC 2021*, LIPIcs 200, pp. 35:1–35:58,
`doi:10.4230/LIPIcs.CCC.2021.35`, building on the randomized encoding framework of Applebaum,
Ishai, and Kushilevitz (*SIAM J. Comput.* **36**(4):845–888, 2006,
`doi:10.1137/S0097539705446950`):

1. **Connected Matrix Determinant (`CMD`), Decomposed `DCMD`, and `PCMD` Bijection (Section 1):**
   - Formalizes `ellCMD n = n * (n + 1) / 2`, `ellDCMD n = n ^ 2 * ellCMD n`, `cmdMatrix`
     (Hessenberg matrices over `ZMod 2` with `1`s on the subdiagonal and `0`s below), `cmdEval`,
     and `dcmdEval` (Ren–Santhanam `CCC '21`, Definition 27).
   - Constructs the exact `GF(2)` unit upper-triangular / last-column randomization `cmdRandomize`,
     proving form preservation, determinant invariance, injectivity, exact fiber bijectivity, and
     exact balancedness of `CMD` (`cmd_balanced`).
   - Constructs the optimal `(k - 1)`-coin parity resampler (`parityResample`, Example 11) and the
     explicit `5`-local `NC⁰` / `DLOGTIME` preimage sampler `pcmdEval`, proving exact uniformity
     (`pcmd_uniform_preimage_bijection`, Theorem 28), constant `≤ 5` input-bit locality
     (`pcmd_five_local`), and exact balancedness of `DCMD` (`dcmd_balanced`, Corollary 29), along
     with concrete `n = 2` and `n = 3` (`32 / 64`) cardinality witnesses.
2. **Parity Branching Programs & `CMD` `⊕L`-Completeness under Projections (Section 2):**
   - Formalizes strictly upper-triangular `GF(2)` parity DAGs (`ParityDAG`), proves nilpotency
     `A ^ n = 0`, and proves the exact adjugate / determinant identity
     `parityDAG_pathCount_eq_cmdEval` (Theorem 30 & Remark 31): mod-`2` `0 → (n - 1)` path parity
     equals `cmdEval (n - 1)` of a single-bit projection of the DAG adjacency matrix, with a
     clocked layered `ClockedParityBP` construction guaranteeing `DLOGTIME`-uniformity.
3. **Random-Access `KT`, `K`, Levin `Kt`, `K^t`, `NC¹-K^t`, and `L-K^t` (Section 3):**
   - Defines deterministic random-access description machines (`RAMUniversalMachine`,
     Definitions 14–15), proves the trivial upper bound `KT(x) ≤ |x| + c₁ * bitWidth |x| + c₀`
     (Fact 18), exact Shannon/Kolmogorov counting lower bounds (`k_counting_bound`, Fact 19),
     typical-input time upper bounds (`kt_typical_time_bound`, Claim 34), and the exponential
     separation between linear-time `KT` and logarithmic-time Levin `Kt`.

## Prior-Art & Scope Note

Sequential time-bounded Kolmogorov complexity `K^t` and `MKtP ∈ E` have been studied in external
formalizations (such as `cslib-frontier`'s `OneWay/{LiuPass,CondEPPRG,MCSP}` and `MKtP` modules),
and circuit-class parallel Kolmogorov complexity `KP_C` appears in
`PNP.ParallelKtAndWeakProofBarrier`. This module treats the distinct random-access `KT` measure,
`GF(2)` Hessenberg `CMD`/`DCMD`/`PCMD` randomized encodings, and `NC¹-K^t` / `L-K^t` complexity.
-/

set_option autoImplicit false

namespace PNP.ParallelCryptoAndKTComplexityCore

open scoped BigOperators

/-! ## Section 1: `CMD`, `DCMD`, `cmdRandomize`, `parityResample`, and Exact `PCMD` Bijection -/

/-- Upper-triangular matrix indices `(i, j)` with `i ≤ j`, parameterizing `CMD_n` inputs. -/
abbrev UpperIdx (n : Nat) := {p : Fin n × Fin n // p.1.val ≤ p.2.val}

/-- Strictly upper-triangular matrix indices `(i, j)` with `i < j`, parameterizing unit
upper-triangular left-randomization matrices `L`. -/
abbrev StrictUpperIdx (n : Nat) := {p : Fin n × Fin n // p.1.val < p.2.val}

/-- Input length `ℓ_CMD(n) = n (n + 1) / 2` of an `n × n` `CMD` instance
(Ren–Santhanam `CCC '21`, Section 3.7). -/
def ellCMD (n : Nat) : Nat := n * (n + 1) / 2

/-- Input length `ℓ_DCMD(n) = n^2 · ℓ_CMD(n) = n^3 (n + 1) / 2` of a decomposed `DCMD` instance
(Ren–Santhanam `CCC '21`, Definition 27). -/
def ellDCMD (n : Nat) : Nat := n ^ 2 * ellCMD n

/-- Closed-form arithmetic identity `2 * ellCMD n = n * (n + 1)`. -/
theorem two_mul_ellCMD (n : Nat) : 2 * ellCMD n = n * (n + 1) := by
  unfold ellCMD
  have heven : 2 ∣ n * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Nat.mul_div_cancel' heven

/-- Exact recurrence `ellCMD (n + 1) = ellCMD n + (n + 1)`. -/
theorem ellCMD_succ (n : Nat) : ellCMD (n + 1) = ellCMD n + (n + 1) := by
  have h1 := two_mul_ellCMD n
  have h2 := two_mul_ellCMD (n + 1)
  have h3 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

/-- Exact identity `ellDCMD n = n ^ 3 * (n + 1) / 2`. -/
theorem ellDCMD_eq_cube (n : Nat) : ellDCMD n = n ^ 3 * (n + 1) / 2 := by
  unfold ellDCMD
  have h := two_mul_ellCMD n
  have hmul : 2 * (n ^ 2 * ellCMD n) = n ^ 3 * (n + 1) := by
    calc 2 * (n ^ 2 * ellCMD n) = n ^ 2 * (2 * ellCMD n) := by ring
      _ = n ^ 2 * (n * (n + 1)) := by rw [h]
      _ = n ^ 3 * (n + 1) := by ring
  omega

/-- Exact cardinality `|UpperIdx n| = ellCMD n`. -/
theorem card_upperIdx (n : Nat) : Fintype.card (UpperIdx n) = ellCMD n := by
  induction n with
  | zero =>
      simp [ellCMD]
  | succ n ih =>
      rw [ellCMD_succ, ← ih]
      let e : UpperIdx (n + 1) ≃ UpperIdx n ⊕ Fin (n + 1) :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
            if hj : j.val < n then
              Sum.inl ⟨⟨⟨i.val, Nat.lt_of_le_of_lt hij hj⟩, ⟨j.val, hj⟩⟩, hij⟩
            else
              Sum.inr i
          invFun := fun s =>
            match s with
            | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨⟨i.castSucc, j.castSucc⟩, hij⟩
            | Sum.inr i => ⟨⟨i, Fin.last n⟩, Nat.le_of_lt_succ i.isLt⟩
          left_inv := by
            rintro ⟨⟨i, j⟩, hij⟩
            by_cases hj : j.val < n
            · simp [hj]
            · have hj_lt : j.val < n + 1 := j.isLt
              have hjeq : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
              subst hjeq
              simp
          right_inv := by
            rintro (⟨⟨i, j⟩, hij⟩ | i)
            · simp [j.isLt]
            · simp }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]

/-- Exact cardinality `|StrictUpperIdx n| = n * (n - 1) / 2`. -/
theorem card_strictUpperIdx (n : Nat) : Fintype.card (StrictUpperIdx n) = n * (n - 1) / 2 := by
  cases n with
  | zero => simp
  | succ n =>
      let e : StrictUpperIdx (n + 1) ≃ UpperIdx n :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
            have hlt : i.val < j.val := hij
            have hj_lt : j.val < n + 1 := j.isLt
            ⟨⟨⟨i.val, by omega⟩, ⟨j.val - 1, by omega⟩⟩, by dsimp; omega⟩
          invFun := fun ⟨⟨i, j⟩, hij⟩ =>
            have hle : i.val ≤ j.val := hij
            ⟨⟨i.castSucc, j.succ⟩, by dsimp; omega⟩
          left_inv := by
            rintro ⟨⟨i, j⟩, hij⟩
            have hlt : i.val < j.val := hij
            apply Subtype.ext
            apply Prod.ext
            · exact Fin.ext rfl
            · exact Fin.ext (by dsimp; omega)
          right_inv := by
            rintro ⟨⟨i, j⟩, hij⟩
            apply Subtype.ext
            apply Prod.ext
            · exact Fin.ext rfl
            · exact Fin.ext (by simp) }
      rw [Fintype.card_congr e, card_upperIdx]
      unfold ellCMD
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_comm]

/-- For `n ≥ 1`, the `(L, v)` randomization coin count equals `ellCMD n - 1` exactly. -/
theorem card_strictUpperIdx_add_pred (n : Nat) (hn : 1 ≤ n) :
    Fintype.card (StrictUpperIdx n) + (n - 1) = ellCMD n - 1 := by
  cases n with
  | zero => omega
  | succ m =>
      rw [card_strictUpperIdx, ellCMD_succ]
      have h1 := two_mul_ellCMD m
      simp only [Nat.add_sub_cancel]
      have h2 : (m + 1) * m / 2 = ellCMD m := by
        unfold ellCMD
        rw [Nat.mul_comm]
      rw [h2]
      omega

/-- The `n × n` Hessenberg-subdiagonal-`1` matrix over `ZMod 2` associated to `x : UpperIdx n → ZMod 2`
(Ren–Santhanam `CCC '21`, Definition 27): `M(x)_{i,j} = x_{i,j}` for `i ≤ j`, `1` for `i = j + 1`,
and `0` for `i > j + 1`. -/
def cmdMatrix (n : Nat) (x : UpperIdx n → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j =>
    if h : i.val ≤ j.val then x ⟨(i, j), h⟩
    else if i.val = j.val + 1 then 1
    else 0

/-- Extract the upper-triangular `CMD` coordinates from any `n × n` matrix over `ZMod 2`. -/
def upperCoords (n : Nat) (M : Matrix (Fin n) (Fin n) (ZMod 2)) : UpperIdx n → ZMod 2 :=
  fun p => M p.1.1 p.1.2

/-- A matrix `M` is in canonical `CMD` Hessenberg form iff its subdiagonal is `1` and all entries
strictly below the subdiagonal are `0`. -/
def IsCMDForm (n : Nat) (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  (∀ i j : Fin n, i.val = j.val + 1 → M i j = 1) ∧
  (∀ i j : Fin n, j.val + 1 < i.val → M i j = 0)

/-- Every `cmdMatrix n x` is in canonical `CMD` form. -/
theorem cmdMatrix_isCMDForm (n : Nat) (x : UpperIdx n → ZMod 2) :
    IsCMDForm n (cmdMatrix n x) := by
  constructor
  · intro i j hij
    simp [cmdMatrix, hij]
  · intro i j hij
    have hnot1 : ¬ i.val ≤ j.val := by omega
    have hnot2 : ¬ i.val = j.val + 1 := by omega
    simp [cmdMatrix, hnot1, hnot2]

/-- `upperCoords` recovers `x` from `cmdMatrix n x`. -/
@[simp] theorem upperCoords_cmdMatrix (n : Nat) (x : UpperIdx n → ZMod 2) :
    upperCoords n (cmdMatrix n x) = x := by
  funext ⟨⟨i, j⟩, hij⟩
  simp [upperCoords, cmdMatrix, hij]

/-- Rebuilding `cmdMatrix` from `upperCoords` is the identity on any `IsCMDForm` matrix. -/
theorem cmdMatrix_upperCoords {n : Nat} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hM : IsCMDForm n M) : cmdMatrix n (upperCoords n M) = M := by
  ext i j
  by_cases hij : i.val ≤ j.val
  · simp [cmdMatrix, upperCoords, hij]
  · by_cases hsub : i.val = j.val + 1
    · simp [cmdMatrix, hsub, hM.1 i j hsub]
    · have hgt : j.val + 1 < i.val := by omega
      simp [cmdMatrix, hij, hsub, hM.2 i j hgt]

/-- Connected Matrix Determinant `CMD_n(x) := det(cmdMatrix n x) ∈ ZMod 2`
(Ren–Santhanam `CCC '21`, Definition 27). -/
def cmdEval (n : Nat) (x : UpperIdx n → ZMod 2) : ZMod 2 :=
  (cmdMatrix n x).det

/-- Decomposed Connected Matrix Determinant `DCMD_n(y)` (Ren–Santhanam `CCC '21`, Definition 27):
takes `ellCMD n` blocks of `n ^ 2` bits each, computes the mod-`2` parity of each block, and
evaluates `CMD_n` on the resulting upper-triangular entries. -/
def dcmdEval (n : Nat) (y : UpperIdx n → Fin (n ^ 2) → ZMod 2) : ZMod 2 :=
  cmdEval n (fun p => ∑ b : Fin (n ^ 2), y p b)

/-- Unit upper-triangular `n × n` matrix over `ZMod 2` specified by `L : StrictUpperIdx n → ZMod 2`. -/
def unitUpperMatrix (n : Nat) (L : StrictUpperIdx n → ZMod 2) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j =>
    if i = j then 1
    else if h : i.val < j.val then L ⟨(i, j), h⟩
    else 0

/-- Last-column unit upper-triangular `n × n` matrix `R(v) = I + v · e_{n-1}^T` over `ZMod 2`,
specified by `v : Fin (n - 1) → ZMod 2`. -/
def lastColUnitMatrix (n : Nat) (v : Fin (n - 1) → ZMod 2) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j =>
    if i = j then 1
    else if h : i.val < n - 1 ∧ j.val = n - 1 then v ⟨i.val, h.1⟩
    else 0

/-- Every unit upper-triangular matrix over `ZMod 2` is upper triangular (`BlockTriangular id`). -/
theorem unitUpperMatrix_upperTriangular (n : Nat) (L : StrictUpperIdx n → ZMod 2) :
    (unitUpperMatrix n L).BlockTriangular id := by
  intro i j hij
  have hne : i ≠ j := ne_of_gt hij
  have hnot : ¬ i.val < j.val := not_lt.mpr (le_of_lt hij)
  simp [unitUpperMatrix, hne, hnot]

/-- Every `lastColUnitMatrix` is upper triangular (`BlockTriangular id`). -/
theorem lastColUnitMatrix_upperTriangular (n : Nat) (v : Fin (n - 1) → ZMod 2) :
    (lastColUnitMatrix n v).BlockTriangular id := by
  intro i j hij
  have hne : i ≠ j := ne_of_gt hij
  have hnot : ¬ (i.val < n - 1 ∧ j.val = n - 1) := by
    intro h
    have hi : i.val < n := i.isLt
    have hlt : j.val < i.val := hij
    omega
  simp [lastColUnitMatrix, hne, hnot]

/-- Determinant of any `unitUpperMatrix` is `1`. -/
theorem unitUpperMatrix_det (n : Nat) (L : StrictUpperIdx n → ZMod 2) :
    (unitUpperMatrix n L).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (unitUpperMatrix_upperTriangular n L)]
  simp [unitUpperMatrix]

/-- Determinant of any `lastColUnitMatrix` is `1`. -/
theorem lastColUnitMatrix_det (n : Nat) (v : Fin (n - 1) → ZMod 2) :
    (lastColUnitMatrix n v).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (lastColUnitMatrix_upperTriangular n v)]
  simp [lastColUnitMatrix]

/-- Left multiplication by any upper-triangular matrix with `1`s on the diagonal preserves
`IsCMDForm`. -/
theorem unitUpper_mul_isCMDForm {n : Nat} {U M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hU_tri : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i = 1)
    (hM : IsCMDForm n M) : IsCMDForm n (U * M) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · rw [hU_diag i, hM.1 i j hij, mul_one]
    · intro k _ hki
      by_cases hlt : k.val < i.val
      · rw [hU_tri i k hlt, zero_mul]
      · have hgt : j.val + 1 < k.val := by
          have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
          omega
        rw [hM.2 k j hgt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hlt : k.val < i.val
    · rw [hU_tri i k hlt, zero_mul]
    · have hgt : j.val + 1 < k.val := by omega
      rw [hM.2 k j hgt, mul_zero]

/-- Right multiplication by any upper-triangular matrix with `1`s on the diagonal preserves
`IsCMDForm`. -/
theorem isCMDForm_mul_unitUpper {n : Nat} {M U : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hM : IsCMDForm n M)
    (hU_tri : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i = 1) : IsCMDForm n (M * U) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · rw [hM.1 i j hij, hU_diag j, mul_one]
    · intro k _ hkj
      by_cases hlt : j.val < k.val
      · rw [hU_tri k j hlt, mul_zero]
      · have hgt : k.val + 1 < i.val := by
          have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          omega
        rw [hM.2 i k hgt, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hlt : j.val < k.val
    · rw [hU_tri k j hlt, mul_zero]
    · have hgt : k.val + 1 < i.val := by omega
      rw [hM.2 i k hgt, zero_mul]

/-- Randomizing `CMD` matrix `M(x)` via `L * M(x) * R(v)` (AIK '06 / Ren–Santhanam `CCC '21`
Theorem 28), using `ellCMD n - 1` coins `(L, v)`. -/
def cmdRandomizeMatrix (n : Nat) (x : UpperIdx n → ZMod 2)
    (L : StrictUpperIdx n → ZMod 2) (v : Fin (n - 1) → ZMod 2) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  unitUpperMatrix n L * cmdMatrix n x * lastColUnitMatrix n v

/-- Upper-triangular coordinate view of `cmdRandomizeMatrix`. -/
def cmdRandomize (n : Nat) (x : UpperIdx n → ZMod 2)
    (r : (StrictUpperIdx n → ZMod 2) × (Fin (n - 1) → ZMod 2)) :
    UpperIdx n → ZMod 2 :=
  upperCoords n (cmdRandomizeMatrix n x r.1 r.2)

/-- `cmdRandomizeMatrix` stays in canonical `CMD` Hessenberg form. -/
theorem cmdRandomizeMatrix_isCMDForm (n : Nat) (x : UpperIdx n → ZMod 2)
    (L : StrictUpperIdx n → ZMod 2) (v : Fin (n - 1) → ZMod 2) :
    IsCMDForm n (cmdRandomizeMatrix n x L v) := by
  unfold cmdRandomizeMatrix
  have h1 : IsCMDForm n (unitUpperMatrix n L * cmdMatrix n x) :=
    unitUpper_mul_isCMDForm
      (fun i j hij => unitUpperMatrix_upperTriangular n L hij)
      (fun i => by simp [unitUpperMatrix])
      (cmdMatrix_isCMDForm n x)
  exact isCMDForm_mul_unitUpper h1
    (fun i j hij => lastColUnitMatrix_upperTriangular n v hij)
    (fun i => by simp [lastColUnitMatrix])

/-- `cmdRandomize` preserves `CMD` determinant exactly: `cmdEval n (cmdRandomize n x r) = cmdEval n x`. -/
theorem cmdRandomize_det (n : Nat) (x : UpperIdx n → ZMod 2)
    (r : (StrictUpperIdx n → ZMod 2) × (Fin (n - 1) → ZMod 2)) :
    cmdEval n (cmdRandomize n x r) = cmdEval n x := by
  unfold cmdEval cmdRandomize
  rw [cmdMatrix_upperCoords (cmdRandomizeMatrix_isCMDForm n x r.1 r.2)]
  unfold cmdRandomizeMatrix
  rw [Matrix.det_mul, Matrix.det_mul, unitUpperMatrix_det, lastColUnitMatrix_det, one_mul, mul_one]

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Product of two `lastColUnitMatrix` matrices over `ZMod 2` adds their column vectors. -/
theorem lastColUnitMatrix_mul (n : Nat) (v₁ v₂ : Fin (n - 1) → ZMod 2) :
    lastColUnitMatrix n v₁ * lastColUnitMatrix n v₂ = lastColUnitMatrix n (v₁ + v₂) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp [lastColUnitMatrix]
    · intro k _ hki
      by_cases hk : k = i
      · exact absurd hk hki
      · simp only [lastColUnitMatrix, hk, Ne.symm hki, ↓reduceIte]
        by_cases h1 : i.val < n - 1 ∧ k.val = n - 1
        · simp [h1]
        · simp [h1]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · by_cases hlast : i.val < n - 1 ∧ j.val = n - 1
    · have hsum : (∑ k : Fin n, lastColUnitMatrix n v₁ i k * lastColUnitMatrix n v₂ k j) =
          lastColUnitMatrix n v₁ i i * lastColUnitMatrix n v₂ i j +
          lastColUnitMatrix n v₁ i j * lastColUnitMatrix n v₂ j j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj_mem]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
            lastColUnitMatrix n v₁ i k * lastColUnitMatrix n v₂ k j = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hik : i ≠ k := Ne.symm hki
          have hnot : ¬ (i.val < n - 1 ∧ k.val = n - 1) := by
            intro h
            exact hkj (Fin.ext (by omega))
          simp [lastColUnitMatrix, hik, hnot]
        rw [hrest, add_zero]
      rw [hsum]
      simp [lastColUnitMatrix, hij, hlast, add_comm]
    · simp only [lastColUnitMatrix, hij, hlast, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : i = k
      · subst hik
        simp [hij, hlast]
      · by_cases hkj : k = j
        · subst hkj
          simp [hij, hlast]
        · by_cases h1 : i.val < n - 1 ∧ k.val = n - 1
          · simp [hik, hkj, h1]
          · simp [hik, h1]

/-- Every `lastColUnitMatrix` over `ZMod 2` is an involution (`R(v) * R(v) = 1`). -/
theorem lastColUnitMatrix_mul_self (n : Nat) (v : Fin (n - 1) → ZMod 2) :
    lastColUnitMatrix n v * lastColUnitMatrix n v = 1 := by
  rw [lastColUnitMatrix_mul]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [lastColUnitMatrix]
  · simp only [lastColUnitMatrix, hij, ↓reduceIte, Matrix.one_apply]
    split_ifs with h
    · exact zmod2_add_self (v ⟨i.val, h.1⟩)
    · rfl

/-- Core injectivity lemma for `CMD` randomization: if `A` is unit upper-triangular, `M` is in
`CMD` form, and `A * M = M * R(w)`, then `A = 1` and `w = 0`. -/
theorem unitUpper_cmd_intertwine_eq_one {n : Nat}
    {A M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA_tri : ∀ i j : Fin n, j.val < i.val → A i j = 0)
    (hA_diag : ∀ i : Fin n, A i i = 1)
    (hM : IsCMDForm n M)
    (w : Fin (n - 1) → ZMod 2)
    (hEq : A * M = M * lastColUnitMatrix n w) :
    A = 1 ∧ w = 0 := by
  -- Step 1: On columns `j < n - 1`, `R(w)` acts as the identity, so `(A - 1) * M` vanishes there.
  have hCol : ∀ (i : Fin n) (j : Fin n), j.val < n - 1 →
      ∑ k : Fin n, (A - 1) i k * M k j = 0 := by
    intro i j hj
    have hmul : (A * M) i j = (M * lastColUnitMatrix n w) i j := congrArg (fun X => X i j) hEq
    have hR : (M * lastColUnitMatrix n w) i j = M i j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [lastColUnitMatrix]
      · intro k _ hkj
        have hnot : ¬ (k.val < n - 1 ∧ j.val = n - 1) := by omega
        simp [lastColUnitMatrix, hkj, hnot]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hAM : (A * M) i j = M i j := hmul.trans hR
    have hsub : ((A - 1) * M) i j = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, hAM, sub_self]
    simpa [Matrix.mul_apply] using hsub
  -- Step 2: By strong induction on `k`, `(A - 1) i k = 0` for all `i, k : Fin n`.
  have hA1 : ∀ (k : Nat) (hk : k < n) (i : Fin n), (A - 1) i ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro hk i
        cases k with
        | zero =>
            by_cases hi : i.val = 0
            · have hi0 : i = ⟨0, hk⟩ := Fin.ext hi
              subst hi0
              simp [Matrix.sub_apply, hA_diag]
            · have hlt : (0 : Nat) < i.val := by omega
              have hne : i ≠ ⟨0, hk⟩ := fun h => hi (congrArg Fin.val h)
              simp [Matrix.sub_apply, hne, hA_tri i ⟨0, hk⟩ hlt]
        | succ j =>
            have hj_lt : j < n - 1 := by omega
            have h0 := hCol i ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hk⟩ hj_lt
            rw [Finset.sum_eq_single ⟨j + 1, hk⟩] at h0
            · have hsub : M ⟨j + 1, hk⟩ ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hk⟩ = 1 :=
                hM.1 _ _ rfl
              rw [hsub, mul_one] at h0
              exact h0
            · intro t _ ht
              by_cases hlt : t.val < j + 1
              · rw [ih t.val hlt t.isLt i, zero_mul]
              · have hgt : j + 1 < t.val := by
                  have hne : t.val ≠ j + 1 := fun h => ht (Fin.ext h)
                  omega
                rw [hM.2 t ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hk⟩ hgt, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
  have hAeq : A = 1 := by
    ext i k
    have h0 := hA1 k.val k.isLt i
    rw [Matrix.sub_apply] at h0
    exact sub_eq_zero.mp h0
  -- Step 3: Substitute `A = 1`, giving `M * (R(w) - 1) = 0`, and induct downward on `w`.
  subst hAeq
  rw [Matrix.one_mul] at hEq
  have hw : ∀ d : Nat, ∀ (t : Fin (n - 1)), n - 1 - t.val ≤ d → w t = 0 := by
    intro d
    induction d with
    | zero =>
        intro t ht; omega
    | succ d ih =>
        intro t ht
        have htlt : t.val < n - 1 := t.isLt
        have hn_pos : 1 ≤ n := by omega
        have hi_lt : t.val + 1 < n := by omega
        have hlast_lt : n - 1 < n := by omega
        have hrow := congrArg (fun X => X ⟨t.val + 1, hi_lt⟩ ⟨n - 1, hlast_lt⟩) hEq
        have hsub : (M * (lastColUnitMatrix n w - 1)) ⟨t.val + 1, hi_lt⟩ ⟨n - 1, hlast_lt⟩ = 0 := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, ← hrow, sub_self]
        rw [Matrix.mul_apply] at hsub
        rw [Finset.sum_eq_single ⟨t.val, by omega⟩] at hsub
        · have hm1 : M ⟨t.val + 1, hi_lt⟩ ⟨t.val, by omega⟩ = 1 := hM.1 _ _ rfl
          have hne : (⟨t.val, by omega⟩ : Fin n) ≠ ⟨n - 1, hlast_lt⟩ := by
            intro h; have hval := congrArg Fin.val h; dsimp at hval; omega
          have hcond : t.val < n - 1 ∧ n - 1 = n - 1 := ⟨t.isLt, rfl⟩
          simp only [Matrix.sub_apply, lastColUnitMatrix, hne, ↓reduceIte, hcond,
            Matrix.one_apply, sub_zero, hm1, one_mul] at hsub
          exact hsub
        · intro k _ hk
          have hk_lt : k.val < n := k.isLt
          by_cases hklast : k.val = n - 1
          · have hkeq : k = ⟨n - 1, hlast_lt⟩ := Fin.ext hklast
            subst hkeq
            simp [Matrix.sub_apply, lastColUnitMatrix]
          · by_cases hklt : k.val < t.val
            · have hgt : k.val + 1 < t.val + 1 := by omega
              rw [hM.2 _ k hgt, zero_mul]
            · have hkgt : t.val < k.val := by
                have hne : k.val ≠ t.val := fun h => hk (Fin.ext h)
                omega
              have hkne : k ≠ ⟨n - 1, hlast_lt⟩ := fun h => by
                have hval := congrArg Fin.val h; dsimp at hval; omega
              have hkpred : k.val < n - 1 := by omega
              have hcond : k.val < n - 1 ∧ n - 1 = n - 1 := ⟨hkpred, rfl⟩
              have hwk : w ⟨k.val, hkpred⟩ = 0 := ih ⟨k.val, hkpred⟩ (by dsimp; omega)
              simp [Matrix.sub_apply, lastColUnitMatrix, hkne, hcond, hwk]
        · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨rfl, ?_⟩
  funext t
  exact hw (n - 1) t (by omega)

/-- Exact injectivity of `cmdRandomize n x` on all `(L, v)` coin pairs. -/
theorem cmdRandomize_injective (n : Nat) (x : UpperIdx n → ZMod 2) :
    Function.Injective (cmdRandomize n x) := by
  intro r₁ r₂ hEq
  have hMat : cmdRandomizeMatrix n x r₁.1 r₁.2 = cmdRandomizeMatrix n x r₂.1 r₂.2 := by
    have h1 := cmdMatrix_upperCoords (cmdRandomizeMatrix_isCMDForm n x r₁.1 r₁.2)
    have h2 := cmdMatrix_upperCoords (cmdRandomizeMatrix_isCMDForm n x r₂.1 r₂.2)
    rw [← h1, ← h2]
    exact congrArg (cmdMatrix n) hEq
  unfold cmdRandomizeMatrix at hMat
  -- Invert `unitUpperMatrix n r₂.1` (determinant `1`) and `lastColUnitMatrix n r₂.2` (involution).
  have hU2_unit : IsUnit (unitUpperMatrix n r₂.1).det := by
    rw [unitUpperMatrix_det]; exact isUnit_one
  let U2inv := (unitUpperMatrix n r₂.1)⁻¹
  have hU2_mul : U2inv * unitUpperMatrix n r₂.1 = 1 := Matrix.nonsing_inv_mul _ hU2_unit
  have hA_tri_U2inv : ∀ i j : Fin n, j.val < i.val → U2inv i j = 0 := by
    have hrec : ∀ (k : Nat) (hk : k < n) (i : Fin n), k < i.val → U2inv i ⟨k, hk⟩ = 0 := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
          intro hk i hki
          have hne : i ≠ ⟨k, hk⟩ := fun h => by
            have hval := congrArg Fin.val h; dsimp at hval; omega
          have h0 := congrArg (fun X => X i ⟨k, hk⟩) hU2_mul
          rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at h0
          rw [Finset.sum_eq_single ⟨k, hk⟩] at h0
          · simpa [unitUpperMatrix] using h0
          · intro t _ ht
            by_cases hlt : t.val < k
            · rw [ih t.val hlt t.isLt i (Nat.lt_trans hlt hki), zero_mul]
            · have hgt : (⟨k, hk⟩ : Fin n) < t := by
                have hne' : t.val ≠ k := fun h => ht (Fin.ext h)
                exact Fin.mk_lt_mk.mpr (by omega)
              rw [unitUpperMatrix_upperTriangular n r₂.1 hgt, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
    intro i j hij
    exact hrec j.val j.isLt i hij
  have hU2inv_diag : ∀ i : Fin n, U2inv i i = 1 := by
    intro i
    have h1 := congrArg (fun X => X i i) hU2_mul
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_single i] at h1
    · simpa [unitUpperMatrix] using h1
    · intro k _ hki
      by_cases hlt : k.val < i.val
      · rw [hA_tri_U2inv i k hlt, zero_mul]
      · have hgt : i < k := by
          have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
          exact Fin.lt_def.mpr (by omega)
        rw [unitUpperMatrix_upperTriangular n r₂.1 hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  let A := U2inv * unitUpperMatrix n r₁.1
  have hA_tri : ∀ i j : Fin n, j.val < i.val → A i j = 0 := by
    intro i j hij
    show (U2inv * unitUpperMatrix n r₁.1) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hlt : k.val < i.val
    · rw [hA_tri_U2inv i k hlt, zero_mul]
    · have hgt : j < k := Fin.lt_def.mpr (by omega)
      rw [unitUpperMatrix_upperTriangular n r₁.1 hgt, mul_zero]
  have hA_diag : ∀ i : Fin n, A i i = 1 := by
    intro i
    show (U2inv * unitUpperMatrix n r₁.1) i i = 1
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [hU2inv_diag i, unitUpperMatrix]
    · intro k _ hki
      by_cases hlt : k.val < i.val
      · rw [hA_tri_U2inv i k hlt, zero_mul]
      · have hgt : i < k := by
          have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
          exact Fin.lt_def.mpr (by omega)
        rw [unitUpperMatrix_upperTriangular n r₁.1 hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hInter : A * cmdMatrix n x = cmdMatrix n x * lastColUnitMatrix n (r₁.2 + r₂.2) := by
    calc A * cmdMatrix n x
        = U2inv * (unitUpperMatrix n r₁.1 * cmdMatrix n x * lastColUnitMatrix n r₁.2) *
            lastColUnitMatrix n r₁.2 := by
              simp only [A, Matrix.mul_assoc, lastColUnitMatrix_mul_self, Matrix.mul_one]
      _ = U2inv * (unitUpperMatrix n r₂.1 * cmdMatrix n x * lastColUnitMatrix n r₂.2) *
            lastColUnitMatrix n r₁.2 := by rw [hMat]
      _ = (U2inv * unitUpperMatrix n r₂.1) * cmdMatrix n x *
            (lastColUnitMatrix n r₂.2 * lastColUnitMatrix n r₁.2) := by
              simp only [Matrix.mul_assoc]
      _ = cmdMatrix n x * lastColUnitMatrix n (r₁.2 + r₂.2) := by
            rw [hU2_mul, Matrix.one_mul, lastColUnitMatrix_mul, add_comm]
  obtain ⟨hAeq, hweq⟩ := unitUpper_cmd_intertwine_eq_one
    hA_tri hA_diag (cmdMatrix_isCMDForm n x) (r₁.2 + r₂.2) hInter
  have hL_mat : unitUpperMatrix n r₁.1 = unitUpperMatrix n r₂.1 := by
    calc unitUpperMatrix n r₁.1
        = (unitUpperMatrix n r₂.1 * U2inv) * unitUpperMatrix n r₁.1 := by
            rw [Matrix.mul_nonsing_inv _ hU2_unit, Matrix.one_mul]
      _ = unitUpperMatrix n r₂.1 * A := by simp only [A, Matrix.mul_assoc]
      _ = unitUpperMatrix n r₂.1 := by rw [hAeq, Matrix.mul_one]
  have hr1 : r₁.1 = r₂.1 := by
    funext ⟨⟨i, j⟩, hij⟩
    have hne : i ≠ j := Fin.ne_of_lt hij
    have h := congrArg (fun X => X i j) hL_mat
    simpa [unitUpperMatrix, hne, hij] using h
  have hr2 : r₁.2 = r₂.2 := by
    funext t
    have h0 : r₁.2 t + r₂.2 t = 0 := congrFun hweq t
    calc r₁.2 t = r₁.2 t + (r₂.2 t + r₂.2 t) := by rw [zmod2_add_self, add_zero]
      _ = (r₁.2 t + r₂.2 t) + r₂.2 t := by ring
      _ = r₂.2 t := by rw [h0, zero_add]
  exact Prod.ext hr1 hr2

/-- Exact witness of a `CMD_n` instance with determinant `0` (all upper-triangular entries `0`,
for `n ≥ 1`). -/
def cmdZeroWitness (n : Nat) : UpperIdx n → ZMod 2 := fun _ => 0

/-- Exact witness of a `CMD_n` instance with determinant `1` (`1` in top-right corner `(0, n-1)`,
`0` elsewhere, for `n ≥ 1`). -/
def cmdOneWitness (n : Nat) : UpperIdx n → ZMod 2 :=
  fun p => if p.1.1.val = 0 ∧ p.1.2.val = n - 1 then 1 else 0

/-- For `n ≥ 1`, `cmdEval n (cmdZeroWitness n) = 0`. -/
theorem cmdEval_cmdZeroWitness (n : Nat) (hn : 1 ≤ n) :
    cmdEval n (cmdZeroWitness n) = 0 := by
  unfold cmdEval
  have hrow0 : ∀ j : Fin n, cmdMatrix n (cmdZeroWitness n) ⟨0, hn⟩ j = 0 := by
    intro j
    have hle : (0 : Nat) ≤ j.val := Nat.zero_le _
    simp [cmdMatrix, cmdZeroWitness, hle]
  exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn⟩ hrow0

/-- For `n ≥ 1`, `cmdEval n (cmdOneWitness n) = 1`. -/
theorem cmdEval_cmdOneWitness (n : Nat) (hn : 1 ≤ n) :
    cmdEval n (cmdOneWitness n) = 1 := by
  unfold cmdEval
  cases n with
  | zero => omega
  | succ m =>
      rw [Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single (Fin.last m)]
      · have hentry : cmdMatrix (m + 1) (cmdOneWitness (m + 1)) 0 (Fin.last m) = 1 := by
          simp [cmdMatrix, cmdOneWitness]
        have htri : ((cmdMatrix (m + 1) (cmdOneWitness (m + 1))).submatrix
            Fin.succ (Fin.last m).succAbove).BlockTriangular id := by
          intro i j hij
          have hlt : j.val < i.val := hij
          have hnot1 : ¬ i < j := not_lt.mpr (le_of_lt hij)
          have hnot2 : i.val ≠ j.val := by omega
          simp [Matrix.submatrix, Fin.succAbove_last, cmdMatrix, hnot1, hnot2]
        have hdiag : ∀ i : Fin m,
            ((cmdMatrix (m + 1) (cmdOneWitness (m + 1))).submatrix
              Fin.succ (Fin.last m).succAbove) i i = 1 := by
          intro i
          simp [Matrix.submatrix, Fin.succAbove_last, cmdMatrix]
        have hdet : ((cmdMatrix (m + 1) (cmdOneWitness (m + 1))).submatrix
            Fin.succ (Fin.last m).succAbove).det = 1 := by
          rw [Matrix.det_of_isUpperTriangular htri]
          exact Finset.prod_eq_one (fun i _ => hdiag i)
        have hsign : (-1 : ZMod 2) ^ (Fin.last m : Nat) = 1 := by
          have : (-1 : ZMod 2) = 1 := by decide
          rw [this, one_pow]
        rw [hentry, hdet, hsign, mul_one, mul_one]
      · intro j _ hj
        have hne : j.val ≠ m := fun h => hj (Fin.ext h)
        have h0 : cmdMatrix (m + 1) (cmdOneWitness (m + 1)) 0 j = 0 := by
          simp [cmdMatrix, cmdOneWitness, hne]
        rw [h0, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact Balancedness of `CMD` (`cmd_balanced`, Ren–Santhanam `CCC '21`, Corollary 29 core):**
for every `n ≥ 1` and every `b : ZMod 2`, exactly `2 ^ (ellCMD n - 1)` inputs of length `ellCMD n`
have `cmdEval n x = b`. -/
theorem cmd_balanced (n : Nat) (hn : 1 ≤ n) (b : ZMod 2) :
    (Finset.univ.filter (fun x : UpperIdx n → ZMod 2 => cmdEval n x = b)).card =
      2 ^ (ellCMD n - 1) := by
  have hcard_coins :
      Fintype.card ((StrictUpperIdx n → ZMod 2) × (Fin (n - 1) → ZMod 2)) =
        2 ^ (ellCMD n - 1) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← pow_add, card_strictUpperIdx_add_pred n hn]
  have hge : ∀ c : ZMod 2, 2 ^ (ellCMD n - 1) ≤
      (Finset.univ.filter (fun x : UpperIdx n → ZMod 2 => cmdEval n x = c)).card := by
    intro c
    have hex : ∃ x₀ : UpperIdx n → ZMod 2, cmdEval n x₀ = c := by
      fin_cases c
      · exact ⟨cmdZeroWitness n, cmdEval_cmdZeroWitness n hn⟩
      · exact ⟨cmdOneWitness n, cmdEval_cmdOneWitness n hn⟩
    rcases hex with ⟨x₀, hx₀⟩
    rw [← hcard_coins]
    have hsub : Finset.univ.image (cmdRandomize n x₀) ⊆
        Finset.univ.filter (fun x => cmdEval n x = c) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [cmdRandomize_det, hx₀]⟩
    calc Fintype.card ((StrictUpperIdx n → ZMod 2) × (Fin (n - 1) → ZMod 2))
        = (Finset.univ.image (cmdRandomize n x₀)).card := by
            rw [Finset.card_image_of_injective _ (cmdRandomize_injective n x₀), Finset.card_univ]
      _ ≤ (Finset.univ.filter (fun x => cmdEval n x = c)).card := Finset.card_le_card hsub
  have htot :
      (Finset.univ.filter (fun x : UpperIdx n → ZMod 2 => cmdEval n x = 0)).card +
      (Finset.univ.filter (fun x : UpperIdx n → ZMod 2 => cmdEval n x = 1)).card =
        2 ^ ellCMD n := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun x : UpperIdx n → ZMod 2 => cmdEval n x = 0))
        (Finset.univ.filter (fun x : UpperIdx n → ZMod 2 => cmdEval n x = 1)) := by
      rw [Finset.disjoint_filter]
      intro x _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (Finset.univ.filter (fun x : UpperIdx n → ZMod 2 => cmdEval n x = 0)) ∪
        (Finset.univ.filter (fun x : UpperIdx n → ZMod 2 => cmdEval n x = 1)) =
          Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      generalize cmdEval n x = v
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [hunion, Finset.card_univ, Fintype.card_fun, ZMod.card, card_upperIdx]
  have hell_pos : 1 ≤ ellCMD n := by
    have := two_mul_ellCMD n
    have : 2 ≤ n * (n + 1) := by nlinarith
    omega
  have hpow : 2 ^ ellCMD n = 2 ^ (ellCMD n - 1) + 2 ^ (ellCMD n - 1) := by
    have heq : ellCMD n = (ellCMD n - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ]
    ring
  have hge0 := hge 0
  have hge1 := hge 1
  fin_cases b
  · change (Finset.univ.filter (fun x : UpperIdx n → ZMod 2 => cmdEval n x = 0)).card = _
    omega
  · change (Finset.univ.filter (fun x : UpperIdx n → ZMod 2 => cmdEval n x = 1)).card = _
    omega

/-- Exact surjectivity (hence bijectivity) of `cmdRandomize n x` onto the fiber
`{x' : UpperIdx n → ZMod 2 | cmdEval n x' = cmdEval n x}`. -/
theorem cmdRandomize_bijective_fiber (n : Nat) (hn : 1 ≤ n) (x : UpperIdx n → ZMod 2) :
    Function.Bijective (fun r =>
      (⟨cmdRandomize n x r, cmdRandomize_det n x r⟩ :
        {x' : UpperIdx n → ZMod 2 // cmdEval n x' = cmdEval n x})) := by
  have hinj : Function.Injective (fun r =>
      (⟨cmdRandomize n x r, cmdRandomize_det n x r⟩ :
        {x' : UpperIdx n → ZMod 2 // cmdEval n x' = cmdEval n x})) := by
    intro r₁ r₂ h
    exact cmdRandomize_injective n x (congrArg Subtype.val h)
  have hcard :
      Fintype.card ((StrictUpperIdx n → ZMod 2) × (Fin (n - 1) → ZMod 2)) =
      Fintype.card {x' : UpperIdx n → ZMod 2 // cmdEval n x' = cmdEval n x} := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← pow_add, card_strictUpperIdx_add_pred n hn, Fintype.card_subtype,
      cmd_balanced n hn (cmdEval n x)]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Optimal `(k - 1)`-coin parity resampler (Ren–Santhanam `CCC '21`, Example 11):
given `s : Fin k → ZMod 2` and `z : Fin (k - 1) → ZMod 2`, outputs `w : Fin k → ZMod 2` where
`w_i = s_i + z_{i-1} + z_i` (with boundary `z_{-1} = z_{k-1} = 0`). -/
def parityResample (k : Nat) (s : Fin k → ZMod 2) (z : Fin (k - 1) → ZMod 2) :
    Fin k → ZMod 2 :=
  fun i =>
    s i +
    (if h1 : 0 < i.val then z ⟨i.val - 1, by omega⟩ else 0) +
    (if h2 : i.val < k - 1 then z ⟨i.val, h2⟩ else 0)

/-- `parityResample` preserves exact mod-`2` parity (`∑ w_i = ∑ s_i`). -/
theorem parityResample_sum (k : Nat) (s : Fin k → ZMod 2) (z : Fin (k - 1) → ZMod 2) :
    ∑ i : Fin k, parityResample k s z i = ∑ i : Fin k, s i := by
  unfold parityResample
  simp only [Finset.sum_add_distrib]
  have hcancel :
      (∑ i : Fin k, if h1 : 0 < i.val then z ⟨i.val - 1, by omega⟩ else 0) +
      (∑ i : Fin k, if h2 : i.val < k - 1 then z ⟨i.val, h2⟩ else 0) = 0 := by
    cases k with
    | zero => simp
    | succ m =>
        have hleft :
            (∑ i : Fin (m + 1), if h1 : 0 < i.val then z ⟨i.val - 1, by omega⟩ else 0) =
              ∑ j : Fin m, z j := by
          rw [Fin.sum_univ_succ]
          simp
        have hright :
            (∑ i : Fin (m + 1), if h2 : i.val < m + 1 - 1 then z ⟨i.val, h2⟩ else 0) =
              ∑ j : Fin m, z j := by
          rw [Fin.sum_univ_castSucc]
          simp
        rw [hleft, hright, zmod2_add_self]
  rw [add_assoc, hcancel, add_zero]

/-- `parityResample k s` is injective in the `(k - 1)`-bit mask `z`. -/
theorem parityResample_injective (k : Nat) (s : Fin k → ZMod 2) :
    Function.Injective (parityResample k s) := by
  intro z₁ z₂ hEq
  have hind : ∀ m : Nat, ∀ (hm : m < k - 1), z₁ ⟨m, hm⟩ = z₂ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
        intro hm
        have h0 := congrFun hEq ⟨0, by omega⟩
        simp only [parityResample, lt_irrefl, ↓reduceDIte, add_zero, hm] at h0
        exact add_left_cancel h0
    | succ m ih =>
        intro hm
        have hm' : m < k - 1 := by omega
        have hprev : z₁ ⟨m, hm'⟩ = z₂ ⟨m, hm'⟩ := ih hm'
        have hstep := congrFun hEq ⟨m + 1, by omega⟩
        simp only [parityResample, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hm, hprev] at hstep
        exact add_left_cancel hstep
  funext j
  exact hind j.val j.isLt

/-- Exact cardinality of the parity fiber `{w : Fin k → ZMod 2 | ∑ w = b}` is `2 ^ (k - 1)` for
`k ≥ 1`. -/
theorem card_parity_fiber (k : Nat) (hk : 1 ≤ k) (b : ZMod 2) :
    Fintype.card {w : Fin k → ZMod 2 // ∑ i, w i = b} = 2 ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
      let e : {w : Fin (m + 1) → ZMod 2 // ∑ i, w i = b} ≃ (Fin m → ZMod 2) :=
        { toFun := fun w i => w.1 i.castSucc
          invFun := fun u =>
            ⟨Fin.snoc u (b + ∑ i : Fin m, u i), by
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              rw [add_comm, add_assoc, zmod2_add_self, add_zero]⟩
          left_inv := by
            rintro ⟨w, hw⟩
            apply Subtype.ext
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp only [Fin.snoc_last]
              rw [Fin.sum_univ_castSucc] at hw
              calc b + ∑ j : Fin m, w j.castSucc
                  = (∑ j : Fin m, w j.castSucc + w (Fin.last m)) + ∑ j : Fin m, w j.castSucc := by
                      rw [hw]
                _ = (∑ j : Fin m, w j.castSucc + ∑ j : Fin m, w j.castSucc) + w (Fin.last m) := by
                      ring
                _ = w (Fin.last m) := by rw [zmod2_add_self, zero_add]
            · intro j; simp [Fin.snoc_castSucc]
          right_inv := by
            intro u; funext i; simp [Fin.snoc_castSucc] }
      rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      simp

/-- `parityResample k s` is an exact bijection onto `{w : Fin k → ZMod 2 | ∑ w = ∑ s}` for `k ≥ 1`. -/
theorem parityResample_bijective_fiber (k : Nat) (hk : 1 ≤ k) (s : Fin k → ZMod 2) :
    Function.Bijective (fun z =>
      (⟨parityResample k s z, parityResample_sum k s z⟩ :
        {w : Fin k → ZMod 2 // ∑ i, w i = ∑ i, s i})) := by
  have hinj : Function.Injective (fun z =>
      (⟨parityResample k s z, parityResample_sum k s z⟩ :
        {w : Fin k → ZMod 2 // ∑ i, w i = ∑ i, s i})) :=
    fun z₁ z₂ h => parityResample_injective k s (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin (k - 1) → ZMod 2) =
      Fintype.card {w : Fin k → ZMod 2 // ∑ i, w i = ∑ i, s i} := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, card_parity_fiber k hk]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Randomness space for `PCMD_n`: unit upper-triangular `L`, last column `v`, and one
`(n^2 - 1)`-bit parity mask `z p` per upper-triangular entry `p : UpperIdx n`. -/
abbrev PCMDRand (n : Nat) :=
  ((StrictUpperIdx n → ZMod 2) × (Fin (n - 1) → ZMod 2)) ×
    (UpperIdx n → Fin (n ^ 2 - 1) → ZMod 2)

/-- Exact coin bit-length of `PCMDRand n` is `ellDCMD n - 1` (optimal, matching Theorem 28). -/
theorem card_pcmdRand (n : Nat) (hn : 1 ≤ n) :
    Fintype.card (PCMDRand n) = 2 ^ (ellDCMD n - 1) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, card_upperIdx]
  rw [← pow_add, card_strictUpperIdx_add_pred n hn, ← pow_mul, ← pow_add]
  congr 1
  unfold ellDCMD
  have h1 : 1 ≤ ellCMD n := by
    have := two_mul_ellCMD n
    have : 2 ≤ n * (n + 1) := by nlinarith
    omega
  have h2 : 1 ≤ n ^ 2 := by nlinarith
  have h3 : (n ^ 2 - 1) * ellCMD n + ellCMD n = n ^ 2 * ellCMD n := by
    calc (n ^ 2 - 1) * ellCMD n + ellCMD n
        = (n ^ 2 - 1 + 1) * ellCMD n := by ring
      _ = n ^ 2 * ellCMD n := by rw [Nat.sub_add_cancel h2]
  omega

/-- Index equivalence `Fin (n ^ 2) ≃ Fin n × Fin n` for decomposing each matrix-product entry into
`n ^ 2` degree-`≤ 3` summands. -/
def finSqEquiv (n : Nat) : Fin (n ^ 2) ≃ Fin n × Fin n :=
  (finCongr (sq n)).trans finProdFinEquiv.symm

/-- Single degree-`≤ 3` summand `L_{i,k} * M(x)_{k,t} * R(v)_{t,j}` of `(L * M(x) * R(v))_{i,j}`. -/
def pcmdSummand (n : Nat) (x : UpperIdx n → ZMod 2)
    (L : StrictUpperIdx n → ZMod 2) (v : Fin (n - 1) → ZMod 2)
    (p : UpperIdx n) (m : Fin (n ^ 2)) : ZMod 2 :=
  let kt := finSqEquiv n m
  unitUpperMatrix n L p.1.1 kt.1 * cmdMatrix n x kt.1 kt.2 * lastColUnitMatrix n v kt.2 p.1.2

/-- Summing `pcmdSummand` over `m : Fin (n ^ 2)` recovers `(L * M(x) * R(v))_{p.1, p.2}` exactly. -/
theorem sum_pcmdSummand_eq (n : Nat) (x : UpperIdx n → ZMod 2)
    (L : StrictUpperIdx n → ZMod 2) (v : Fin (n - 1) → ZMod 2) (p : UpperIdx n) :
    ∑ m : Fin (n ^ 2), pcmdSummand n x L v p m = cmdRandomize n x (L, v) p := by
  unfold pcmdSummand cmdRandomize upperCoords cmdRandomizeMatrix
  rw [Equiv.sum_comp (finSqEquiv n) (fun kt =>
    unitUpperMatrix n L p.1.1 kt.1 * cmdMatrix n x kt.1 kt.2 * lastColUnitMatrix n v kt.2 p.1.2)]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **Explicit `PCMD` Randomized Encoding / Preimage Sampler (Ren–Santhanam `CCC '21`, Theorem 28):**
maps `(x, (L, v), z)` to `ellCMD n` blocks of `n ^ 2` bits by applying the optimal parity resampler
to the `n ^ 2` degree-`≤ 3` summands of each entry of `L * M(x) * R(v)`. -/
def pcmdEval (n : Nat) (x : UpperIdx n → ZMod 2) (r : PCMDRand n) :
    UpperIdx n → Fin (n ^ 2) → ZMod 2 :=
  fun p => parityResample (n ^ 2) (pcmdSummand n x r.1.1 r.1.2 p) (r.2 p)

/-- Correctness of `PCMD`: `DCMD(PCMD(x, r)) = CMD(x)` for all `x` and all coins `r`. -/
theorem pcmd_correct (n : Nat) (x : UpperIdx n → ZMod 2) (r : PCMDRand n) :
    dcmdEval n (pcmdEval n x r) = cmdEval n x := by
  unfold dcmdEval pcmdEval
  have hfun : (fun p => ∑ b : Fin (n ^ 2),
      parityResample (n ^ 2) (pcmdSummand n x r.1.1 r.1.2 p) (r.2 p) b) =
      cmdRandomize n x r.1 := by
    funext p
    rw [parityResample_sum, sum_pcmdSummand_eq]
  rw [hfun, cmdRandomize_det]

/-- **Exact `5`-Bit Locality (`NC⁰` / `DLOGTIME`) of `PCMD`:** every output bit `(p, m)` of
`pcmdEval n x ((L, v), z)` depends on at most `1` bit of `x`, `1` bit of `L`, `1` bit of `v`,
and `2` bits of `z` (hence at most `5` total input bits, independent of `n`). -/
theorem pcmd_five_local (n : Nat) (p : UpperIdx n) (m : Fin (n ^ 2)) :
    let kt := finSqEquiv n m
    ∀ (x₁ x₂ : UpperIdx n → ZMod 2) (r₁ r₂ : PCMDRand n),
      (∀ h : kt.1.val ≤ kt.2.val, x₁ ⟨kt, h⟩ = x₂ ⟨kt, h⟩) →
      (∀ h : p.1.1.val < kt.1.val, r₁.1.1 ⟨(p.1.1, kt.1), h⟩ = r₂.1.1 ⟨(p.1.1, kt.1), h⟩) →
      (∀ h : kt.2.val < n - 1, r₁.1.2 ⟨kt.2.val, h⟩ = r₂.1.2 ⟨kt.2.val, h⟩) →
      (∀ h : 0 < m.val, r₁.2 p ⟨m.val - 1, by omega⟩ = r₂.2 p ⟨m.val - 1, by omega⟩) →
      (∀ h : m.val < n ^ 2 - 1, r₁.2 p ⟨m.val, h⟩ = r₂.2 p ⟨m.val, h⟩) →
      pcmdEval n x₁ r₁ p m = pcmdEval n x₂ r₂ p m := by
  intro kt x₁ x₂ r₁ r₂ hx hL hv hz1 hz2
  dsimp only [pcmdEval, parityResample, pcmdSummand]
  have hU : unitUpperMatrix n r₁.1.1 p.1.1 kt.1 = unitUpperMatrix n r₂.1.1 p.1.1 kt.1 := by
    unfold unitUpperMatrix
    split_ifs with h1 h2
    · rfl
    · exact hL h2
    · rfl
  have hM : cmdMatrix n x₁ kt.1 kt.2 = cmdMatrix n x₂ kt.1 kt.2 := by
    unfold cmdMatrix
    split_ifs with h1 h2
    · exact hx h1
    · rfl
    · rfl
  have hR : lastColUnitMatrix n r₁.1.2 kt.2 p.1.2 = lastColUnitMatrix n r₂.1.2 kt.2 p.1.2 := by
    unfold lastColUnitMatrix
    split_ifs with h1 h2
    · rfl
    · exact hv h2.1
    · rfl
  have hZ1 : (if h1 : 0 < m.val then r₁.2 p ⟨m.val - 1, by omega⟩ else 0) =
      (if h1 : 0 < m.val then r₂.2 p ⟨m.val - 1, by omega⟩ else 0) := by
    split_ifs with h1
    · exact hz1 h1
    · rfl
  have hZ2 : (if h2 : m.val < n ^ 2 - 1 then r₁.2 p ⟨m.val, h2⟩ else 0) =
      (if h2 : m.val < n ^ 2 - 1 then r₂.2 p ⟨m.val, h2⟩ else 0) := by
    split_ifs with h2
    · exact hz2 h2
    · rfl
  dsimp only [kt] at hU hM hR
  rw [hU, hM, hR, hZ1, hZ2]

/-- **Theorem 28 (Ren–Santhanam `CCC '21` / AIK '06):** For every `n ≥ 1` and every `CMD` input
`x`, `pcmdEval n x` is an **exact bijection** from `PCMDRand n` (`ellDCMD n - 1` uniform bits) onto
the preimage `{y | dcmdEval n y = cmdEval n x}`. Hence `pcmdEval n x (U)` is **exact uniform**
over `DCMD^{-1}(CMD(x))`. -/
theorem pcmd_uniform_preimage_bijection (n : Nat) (hn : 1 ≤ n) (x : UpperIdx n → ZMod 2) :
    Function.Bijective (fun r : PCMDRand n =>
      (⟨pcmdEval n x r, pcmd_correct n x r⟩ :
        {y : UpperIdx n → Fin (n ^ 2) → ZMod 2 // dcmdEval n y = cmdEval n x})) := by
  have hnsq : 1 ≤ n ^ 2 := by nlinarith
  constructor
  · intro r₁ r₂ hEq
    have hy : pcmdEval n x r₁ = pcmdEval n x r₂ := congrArg Subtype.val hEq
    have hrand : cmdRandomize n x r₁.1 = cmdRandomize n x r₂.1 := by
      funext p
      calc cmdRandomize n x r₁.1 p
          = ∑ m : Fin (n ^ 2), pcmdSummand n x r₁.1.1 r₁.1.2 p m := (sum_pcmdSummand_eq ..).symm
        _ = ∑ m : Fin (n ^ 2), pcmdEval n x r₁ p m := (parityResample_sum ..).symm
        _ = ∑ m : Fin (n ^ 2), pcmdEval n x r₂ p m := congrArg (fun f => ∑ m, f p m) hy
        _ = ∑ m : Fin (n ^ 2), pcmdSummand n x r₂.1.1 r₂.1.2 p m := parityResample_sum ..
        _ = cmdRandomize n x r₂.1 p := sum_pcmdSummand_eq ..
    have hr1 : r₁.1 = r₂.1 := cmdRandomize_injective n x hrand
    have hr2 : r₁.2 = r₂.2 := by
      funext p
      have hp : pcmdEval n x r₁ p = pcmdEval n x r₂ p := congrFun hy p
      unfold pcmdEval at hp
      rw [hr1] at hp
      exact parityResample_injective (n ^ 2) (pcmdSummand n x r₂.1.1 r₂.1.2 p) hp
    exact Prod.ext hr1 hr2
  · rintro ⟨y, hy⟩
    let x' : UpperIdx n → ZMod 2 := fun p => ∑ b : Fin (n ^ 2), y p b
    have hx' : cmdEval n x' = cmdEval n x := hy
    obtain ⟨lv, hlv⟩ := (cmdRandomize_bijective_fiber n hn x).2 ⟨x', hx'⟩
    have hlv_eq : cmdRandomize n x lv = x' := congrArg Subtype.val hlv
    have hchoose : ∀ p : UpperIdx n, ∃ zp : Fin (n ^ 2 - 1) → ZMod 2,
        parityResample (n ^ 2) (pcmdSummand n x lv.1 lv.2 p) zp = y p := by
      intro p
      have hsum : ∑ b : Fin (n ^ 2), y p b = ∑ b : Fin (n ^ 2), pcmdSummand n x lv.1 lv.2 p b := by
        rw [sum_pcmdSummand_eq, hlv_eq]
      obtain ⟨zp, hzp⟩ :=
        (parityResample_bijective_fiber (n ^ 2) hnsq (pcmdSummand n x lv.1 lv.2 p)).2 ⟨y p, hsum⟩
      exact ⟨zp, congrArg Subtype.val hzp⟩
    choose z hz using hchoose
    refine ⟨(lv, z), Subtype.ext ?_⟩
    funext p
    exact hz p

/-- **Corollary 29 (Ren–Santhanam `CCC '21`):** `DCMD_n` is **exact balanced** for every `n ≥ 1`:
the Yes-fiber and No-fiber each have cardinality `2 ^ (ellDCMD n - 1)`. -/
theorem dcmd_balanced (n : Nat) (hn : 1 ≤ n) (b : ZMod 2) :
    (Finset.univ.filter (fun y : UpperIdx n → Fin (n ^ 2) → ZMod 2 => dcmdEval n y = b)).card =
      2 ^ (ellDCMD n - 1) := by
  have hex : ∃ x₀ : UpperIdx n → ZMod 2, cmdEval n x₀ = b := by
    fin_cases b
    · exact ⟨cmdZeroWitness n, cmdEval_cmdZeroWitness n hn⟩
    · exact ⟨cmdOneWitness n, cmdEval_cmdOneWitness n hn⟩
  rcases hex with ⟨x₀, hx₀⟩
  have hbij := pcmd_uniform_preimage_bijection n hn x₀
  have hcard : Fintype.card (PCMDRand n) =
      Fintype.card {y : UpperIdx n → Fin (n ^ 2) → ZMod 2 // dcmdEval n y = cmdEval n x₀} :=
    Fintype.card_of_bijective hbij
  rw [card_pcmdRand n hn, hx₀, Fintype.card_subtype] at hcard
  exact hcard.symm

/-- Concrete `n = 2` balancedness check: `CMD_2` has `4` Yes and `4` No instances out of `8`,
and `DCMD_2` has `2048` Yes and `2048` No instances out of `4096`. -/
theorem cmd_dcmd_concrete_n2 :
    (Finset.univ.filter (fun x : UpperIdx 2 → ZMod 2 => cmdEval 2 x = 1)).card = 4 ∧
    (Finset.univ.filter (fun y : UpperIdx 2 → Fin (2 ^ 2) → ZMod 2 => dcmdEval 2 y = 1)).card =
      2048 := by
  refine ⟨?_, ?_⟩
  · simpa [ellCMD] using cmd_balanced 2 (by decide) 1
  · simpa [ellDCMD, ellCMD] using dcmd_balanced 2 (by decide) 1

/-- Concrete `n = 3` balancedness check: `CMD_3` has `32` Yes and `32` No instances out of `64`. -/
theorem cmd_concrete_n3 :
    (Finset.univ.filter (fun x : UpperIdx 3 → ZMod 2 => cmdEval 3 x = 1)).card = 32 ∧
    (Finset.univ.filter (fun x : UpperIdx 3 → ZMod 2 => cmdEval 3 x = 0)).card = 32 := by
  refine ⟨?_, ?_⟩
  · simpa [ellCMD] using cmd_balanced 3 (by decide) 1
  · simpa [ellCMD] using cmd_balanced 3 (by decide) 0

/-! ## Section 2: Parity DAGs & `CMD` `⊕L`-Completeness under Uniform Projections -/

/-- A strictly upper-triangular `n × n` adjacency matrix over `ZMod 2` represents a topologically
ordered parity DAG: every edge `(i, j)` satisfies `i < j`. -/
def IsStrictlyUpper (n : Nat) (A : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ i j : Fin n, j.val ≤ i.val → A i j = 0

/-- Paths of length `k` in a strictly upper-triangular DAG strictly advance indices by at least `k`:
`(A ^ k) i j = 0` whenever `j < i + k`. -/
theorem strictlyUpper_pow_zero_of_gap {n : Nat} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : IsStrictlyUpper n A) :
    ∀ (k : Nat) (i j : Fin n), j.val < i.val + k → (A ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
      intro i j hij
      have hne : i ≠ j := fun h => by subst h; omega
      simp [Matrix.one_apply_ne hne]
  | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro t _
      by_cases hlt : t.val < i.val + k
      · rw [ih i t hlt, zero_mul]
      · have hle : j.val ≤ t.val := by omega
        rw [hA t j hle, mul_zero]

/-- Nilpotency of strictly upper-triangular `n × n` matrices: `A ^ n = 0`. -/
theorem strictlyUpper_pow_eq_zero {n : Nat} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : IsStrictlyUpper n A) : A ^ n = 0 := by
  ext i j
  exact strictlyUpper_pow_zero_of_gap hA n i j (by omega)

/-- Total mod-`2` path-count matrix `∑_{k < n} A ^ k` in a topologically ordered `n`-vertex DAG. -/
def dagPathCountMatrix (n : Nat) (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  ∑ k ∈ Finset.range n, A ^ k

/-- Exact inverse identity `(1 + A) * dagPathCountMatrix n A = 1` over `ZMod 2`. -/
theorem one_add_mul_dagPathCountMatrix {n : Nat} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : IsStrictlyUpper n A) :
    (1 + A) * dagPathCountMatrix n A = 1 := by
  cases n with
  | zero =>
      ext i j; exact Fin.elim0 i
  | succ m =>
      unfold dagPathCountMatrix
      rw [add_mul, one_mul, Finset.mul_sum]
      have hshift :
          ∑ k ∈ Finset.range (m + 1), A * A ^ k =
            ∑ k ∈ Finset.range (m + 1), A ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ']
      rw [hshift]
      have h1 :
          ∑ k ∈ Finset.range (m + 1), A ^ k =
            1 + ∑ k ∈ Finset.range m, A ^ (k + 1) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have h2 :
          ∑ k ∈ Finset.range (m + 1), A ^ (k + 1) =
            (∑ k ∈ Finset.range m, A ^ (k + 1)) + A ^ (m + 1) := by
        rw [Finset.sum_range_succ]
      rw [h1, h2, strictlyUpper_pow_eq_zero hA, add_zero, add_assoc]
      have hself : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2), M + M = 0 := by
        intro M; ext i j; exact zmod2_add_self (M i j)
      rw [hself, add_zero]

/-- Commutative counterpart `dagPathCountMatrix n A * (1 + A) = 1` over `ZMod 2`. -/
theorem dagPathCountMatrix_mul_one_add {n : Nat} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : IsStrictlyUpper n A) :
    dagPathCountMatrix n A * (1 + A) = 1 := by
  have hcomm : A * dagPathCountMatrix n A = dagPathCountMatrix n A * A := by
    unfold dagPathCountMatrix
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_succ', ← pow_succ]
  have hl := one_add_mul_dagPathCountMatrix hA
  calc dagPathCountMatrix n A * (1 + A)
      = dagPathCountMatrix n A + dagPathCountMatrix n A * A := by rw [mul_add, mul_one]
    _ = dagPathCountMatrix n A + A * dagPathCountMatrix n A := by rw [hcomm]
    _ = (1 + A) * dagPathCountMatrix n A := by rw [add_mul, one_mul]
    _ = 1 := hl

/-- Determinant of `1 + A` is `1` for every strictly upper-triangular matrix `A`. -/
theorem one_add_strictlyUpper_det {n : Nat} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : IsStrictlyUpper n A) : (1 + A).det = 1 := by
  have htri : (1 + A).BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp [Matrix.one_apply_ne hne, hA i j (le_of_lt hij)]
  rw [Matrix.det_of_isUpperTriangular htri]
  apply Finset.prod_eq_one
  intro i _
  simp [hA i i (le_refl _)]

/-- Exact adjugate identity: `Matrix.adjugate (1 + A) = dagPathCountMatrix n A`. -/
theorem adjugate_one_add_eq_dagPathCountMatrix {n : Nat} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : IsStrictlyUpper n A) :
    Matrix.adjugate (1 + A) = dagPathCountMatrix n A := by
  have hmul : (1 + A) * Matrix.adjugate (1 + A) = 1 := by
    rw [Matrix.mul_adjugate, one_add_strictlyUpper_det hA, one_smul]
  calc Matrix.adjugate (1 + A)
      = 1 * Matrix.adjugate (1 + A) := (Matrix.one_mul _).symm
    _ = (dagPathCountMatrix n A * (1 + A)) * Matrix.adjugate (1 + A) := by
          rw [dagPathCountMatrix_mul_one_add hA]
    _ = dagPathCountMatrix n A * ((1 + A) * Matrix.adjugate (1 + A)) := by
          rw [Matrix.mul_assoc]
    _ = dagPathCountMatrix n A := by rw [hmul, Matrix.mul_one]

/-- Single-bit projection mapping an `(m + 1) × (m + 1)` strictly upper-triangular adjacency matrix
`A` into a `CMD_m` input vector: entry `(i, j)` (`i ≤ j`) is simply `A i.castSucc j.succ`. -/
def dagProjCMD (m : Nat) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)) :
    UpperIdx m → ZMod 2 :=
  fun p => A p.1.1.castSucc p.1.2.succ

/-- Deleting row `Fin.last m` and column `0` from `1 + A` produces `cmdMatrix m (dagProjCMD m A)`
exactly. -/
theorem submatrix_one_add_eq_cmdMatrix {m : Nat}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)} (hA : IsStrictlyUpper (m + 1) A) :
    (1 + A).submatrix (Fin.last m).succAbove (0 : Fin (m + 1)).succAbove =
      cmdMatrix m (dagProjCMD m A) := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, Matrix.add_apply]
  by_cases hij : i.val ≤ j.val
  · have hne : i.castSucc ≠ j.succ := fun h => by
      have hval := congrArg Fin.val h; dsimp at hval; omega
    simp [cmdMatrix, dagProjCMD, hij, Matrix.one_apply_ne hne]
  · by_cases hsub : i.val = j.val + 1
    · have heq : i.castSucc = j.succ := Fin.ext (by dsimp; omega)
      rw [heq]
      simp [cmdMatrix, hsub, hA j.succ j.succ (le_refl _)]
    · have hgt : j.val + 1 < i.val := by omega
      have hne : i.castSucc ≠ j.succ := fun h => by
        have hval := congrArg Fin.val h; dsimp at hval; omega
      have hle : j.succ.val ≤ i.castSucc.val := by dsimp; omega
      simp [cmdMatrix, hij, hsub, Matrix.one_apply_ne hne, hA i.castSucc j.succ hle]

/-- **Theorem 30 (Ren–Santhanam `CCC '21`):** `CMD` is `⊕L`-complete under projections. For every
strictly upper-triangular `(m + 1) × (m + 1)` parity DAG `A`, the mod-`2` count of directed paths
from vertex `0` to vertex `Fin.last m` equals `cmdEval m (dagProjCMD m A)` exactly. -/
theorem parityDAG_pathCount_eq_cmdEval {m : Nat}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)} (hA : IsStrictlyUpper (m + 1) A) :
    dagPathCountMatrix (m + 1) A 0 (Fin.last m) = cmdEval m (dagProjCMD m A) := by
  rw [← adjugate_one_add_eq_dagPathCountMatrix hA, Matrix.adjugate_apply]
  rw [Matrix.det_succ_row _ (Fin.last m)]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · have hsub_eq :
        ((1 + A).updateRow (Fin.last m) (Pi.single 0 1)).submatrix
          (Fin.last m).succAbove (0 : Fin (m + 1)).succAbove =
        (1 + A).submatrix (Fin.last m).succAbove (0 : Fin (m + 1)).succAbove := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.updateRow_apply]
    have hneg : (-1 : ZMod 2) = 1 := by decide
    rw [hsub_eq, submatrix_one_add_eq_cmdMatrix hA]
    simp [cmdEval, Matrix.updateRow_self, hneg]
  · intro j _ hj
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Single-bit projection gate: constant `0`, constant `1`, input bit `x_i`, or negated input bit
`1 + x_i` (Ren–Santhanam `CCC '21`, Footnote 14). -/
inductive ProjGate (n : Nat) where
  | const0 : ProjGate n
  | const1 : ProjGate n
  | var : Fin n → ProjGate n
  | negVar : Fin n → ProjGate n
  deriving DecidableEq

/-- Evaluate a `ProjGate n` on an `n`-bit input over `ZMod 2`. -/
def evalProjGate {n : Nat} (g : ProjGate n) (x : Fin n → ZMod 2) : ZMod 2 :=
  match g with
  | .const0 => 0
  | .const1 => 1
  | .var i => x i
  | .negVar i => 1 + x i

/-- Clocked layered parity branching program (Ren–Santhanam `CCC '21`, Remark 31): width `W ≥ 1`,
`T ≥ 1` clock layers, with vertices `(t, v) ∈ Fin (T + 1) × Fin W` in canonical topological order
`t * W + v`, ensuring `DLOGTIME`-uniformity of the projection to `CMD`. -/
structure ClockedParityBP (n W T : Nat) where
  edge : Fin T → Fin W → Fin W → ProjGate n

/-- Strictly upper-triangular adjacency matrix of a `ClockedParityBP n W T` on `(T + 1) * W`
vertices, evaluated on input `x : Fin n → ZMod 2`. -/
def clockedBPAdj {n W T : Nat} (bp : ClockedParityBP n W T) (x : Fin n → ZMod 2) :
    Matrix (Fin ((T + 1) * W)) (Fin ((T + 1) * W)) (ZMod 2) :=
  fun u v =>
    if hW : 0 < W then
      let tu := u.val / W
      let su := u.val % W
      let tv := v.val / W
      let sv := v.val % W
      if hstep : tu < T ∧ tv = tu + 1 then
        evalProjGate (bp.edge ⟨tu, hstep.1⟩ ⟨su, Nat.mod_lt _ hW⟩ ⟨sv, Nat.mod_lt _ hW⟩) x
      else 0
    else 0

/-- Every `ClockedParityBP` adjacency matrix is strictly upper-triangular in topological clock
order `(t, s) ↦ t * W + s` (Remark 31). -/
theorem clockedBPAdj_isStrictlyUpper {n W T : Nat} (bp : ClockedParityBP n W T)
    (x : Fin n → ZMod 2) : IsStrictlyUpper ((T + 1) * W) (clockedBPAdj bp x) := by
  intro u v huv
  dsimp only [clockedBPAdj]
  split_ifs with hW hstep
  · exfalso
    have hdiv : v.val / W ≤ u.val / W := Nat.div_le_div_right huv
    omega
  · rfl
  · rfl

/-- Acceptance predicate of a `ClockedParityBP n W T` (assuming `1 ≤ (T + 1) * W`): mod-`2` count
of directed paths from start vertex `(0, 0)` to sink vertex `(T, W - 1)`. -/
def evalClockedBP {n W T : Nat} (hpos : 1 ≤ (T + 1) * W)
    (bp : ClockedParityBP n W T) (x : Fin n → ZMod 2) : ZMod 2 :=
  dagPathCountMatrix ((T + 1) * W) (clockedBPAdj bp x) ⟨0, hpos⟩ ⟨(T + 1) * W - 1, by omega⟩

/-- **Uniform Projection Completeness for Clocked Parity Branching Programs (Remark 31):**
evaluating any `ClockedParityBP n W T` on `x` equals `cmdEval ((T + 1) * W - 1)` of a fixed
`ProjGate`-projection of `x` (each entry of the `CMD` matrix depends on at most one bit of `x`). -/
theorem clockedParityBP_eq_cmdEval {n W T : Nat} (hpos : 1 ≤ (T + 1) * W)
    (bp : ClockedParityBP n W T) :
    ∃ proj : UpperIdx ((T + 1) * W - 1) → ProjGate n,
      ∀ x : Fin n → ZMod 2,
        evalClockedBP hpos bp x = cmdEval ((T + 1) * W - 1) (fun p => evalProjGate (proj p) x) := by
  let m := (T + 1) * W - 1
  have hm : m + 1 = (T + 1) * W := Nat.sub_add_cancel hpos
  let proj : UpperIdx m → ProjGate n := fun p =>
    if hW : 0 < W then
      let u := p.1.1.val
      let v := p.1.2.val + 1
      let tu := u / W
      let su := u % W
      let tv := v / W
      let sv := v % W
      if hstep : tu < T ∧ tv = tu + 1 then
        bp.edge ⟨tu, hstep.1⟩ ⟨su, Nat.mod_lt _ hW⟩ ⟨sv, Nat.mod_lt _ hW⟩
      else .const0
    else .const0
  refine ⟨proj, fun x => ?_⟩
  let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2) :=
    (clockedBPAdj bp x).submatrix (finCongr hm) (finCongr hm)
  have hA' : IsStrictlyUpper (m + 1) A' := by
    intro i j hij
    exact clockedBPAdj_isStrictlyUpper bp x (finCongr hm i) (finCongr hm j) hij
  have hsub_pow : ∀ k : Nat, A' ^ k =
      ((clockedBPAdj bp x) ^ k).submatrix (finCongr hm) (finCongr hm) := by
    intro k
    induction k with
    | zero =>
        ext i j
        simp [Matrix.submatrix, Matrix.one_apply]
    | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        ext i j
        simp only [Matrix.mul_apply, Matrix.submatrix, A']
        exact Equiv.sum_comp (finCongr hm)
          (fun t => ((clockedBPAdj bp x) ^ k) (finCongr hm i) t *
            clockedBPAdj bp x t (finCongr hm j))
  have hpath : evalClockedBP hpos bp x = dagPathCountMatrix (m + 1) A' 0 (Fin.last m) := by
    unfold evalClockedBP dagPathCountMatrix
    simp only [Matrix.sum_apply]
    refine Finset.sum_congr (congrArg Finset.range hm.symm) fun k _ => ?_
    rw [hsub_pow k]
    simp only [Matrix.submatrix_apply]
    congr 1
  rw [hpath, parityDAG_pathCount_eq_cmdEval hA']
  congr 1
  funext p
  simp only [dagProjCMD, A', Matrix.submatrix_apply, clockedBPAdj, proj,
    finCongr_apply, Fin.val_cast, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> rfl

/-! ## Section 3: Random-Access `KT`, `K`, Levin `Kt`, `K^t`, `NC¹-K^t`, and `L-K^t` -/

/-- Canonical binary word type (`List Bool`). -/
abbrev Word := List Bool

/-- Binary bit-width `⌈log₂(n + 1)⌉ = Nat.log2 n + 1` (satisfies `n < 2 ^ bitWidth n`). -/
def bitWidth (n : Nat) : Nat := Nat.log2 n + 1

/-- Every natural number `n` is strictly bounded by `2 ^ bitWidth n`. -/
theorem lt_two_pow_bitWidth (n : Nat) : n < 2 ^ bitWidth n := by
  unfold bitWidth
  induction n using Nat.strongRecOn with
  | ind n ih =>
      match n with
      | 0 => decide
      | 1 => decide
      | n + 2 =>
          rw [Nat.log2_def]
          have hge : 2 ≤ n + 2 := by omega
          simp only [hge, ↓reduceIte, pow_succ]
          have h1 := ih ((n + 2) / 2) (by omega)
          omega

/-- If `n < 2 ^ (k + 1)`, then `Nat.log2 n ≤ k`. -/
theorem log2_le_of_lt_two_pow (n : Nat) : ∀ k : Nat, n < 2 ^ (k + 1) → Nat.log2 n ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro k hlt
      match n, k with
      | 0, _ => exact Nat.zero_le _
      | 1, _ =>
          rw [show Nat.log2 1 = 0 from rfl]
          exact Nat.zero_le _
      | n + 2, 0 => omega
      | n + 2, k + 1 =>
          rw [Nat.log2_def]
          have hge : 2 ≤ n + 2 := by omega
          simp only [hge, ↓reduceIte]
          have hhalf : (n + 2) / 2 < 2 ^ (k + 1) := by rw [pow_succ] at hlt; omega
          have h1 := ih ((n + 2) / 2) (by omega) k hhalf
          omega

/-- Monotonicity of `bitWidth`. -/
theorem bitWidth_mono {a b : Nat} (h : a ≤ b) : bitWidth a ≤ bitWidth b := by
  unfold bitWidth
  have hlt : a < 2 ^ (Nat.log2 b + 1) := lt_of_le_of_lt h (lt_two_pow_bitWidth b)
  have hlog : Nat.log2 a ≤ Nat.log2 b := log2_le_of_lt_two_pow a (Nat.log2 b) hlt
  omega

/-- Lower bound `2 ^ Nat.log2 n ≤ n` for `1 ≤ n`. -/
theorem two_pow_log2_le {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n :=
  Nat.log2_self_le (by omega)

/-- Random-access universal description machine `U` (Ren–Santhanam `CCC '21`, Definition 14):
on description `d`, bit index `i`, and step budget `t`, returns `some (some b)` for `x[i] = b`,
`some none` for end-of-string marker `⋆` (`i = |x|`), or `none` if the computation has not halted
within `t` steps. -/
structure RAMUniversalMachine where
  evalBit : Word → Nat → Nat → Option (Option Bool)
  evalBit_mono : ∀ d i t₁ t₂ r, t₁ ≤ t₂ → evalBit d i t₁ = some r → evalBit d i t₂ = some r

/-- Description `(d, t)` validly witnesses string `x` under random-access machine `U` iff every bit
`i < |x|` evaluates to `x[i]` in `≤ t` steps and index `|x|` evaluates to end-of-string `⋆`
(`none`) in `≤ t` steps (Definition 14). -/
def DescribesInTime (U : RAMUniversalMachine) (d : Word) (t : Nat) (x : Word) : Prop :=
  (∀ (i : Nat) (hi : i < x.length), U.evalBit d i t = some (some x[i])) ∧
  U.evalBit d x.length t = some none

/-- Monotonicity of `DescribesInTime` in the time budget `t`. -/
theorem describesInTime_mono {U : RAMUniversalMachine} {d x : Word} {t₁ t₂ : Nat}
    (ht : t₁ ≤ t₂) (h : DescribesInTime U d t₁ x) : DescribesInTime U d t₂ x :=
  ⟨fun i hi => U.evalBit_mono d i t₁ t₂ (some x[i]) ht (h.1 i hi),
   U.evalBit_mono d x.length t₁ t₂ none ht h.2⟩

/-- **Uniqueness of Described String:** a fixed description `d` describes at most one binary string
`x` (across ALL time bounds `t₁, t₂`) under any monotone `RAMUniversalMachine`. -/
theorem describesInTime_unique {U : RAMUniversalMachine} {d x y : Word} {t₁ t₂ : Nat}
    (hx : DescribesInTime U d t₁ x) (hy : DescribesInTime U d t₂ y) : x = y := by
  let t := max t₁ t₂
  have hx' := describesInTime_mono (le_max_left t₁ t₂) hx
  have hy' := describesInTime_mono (le_max_right t₁ t₂) hy
  have hlen : x.length = y.length := by
    rcases Nat.lt_trichotomy x.length y.length with hlt | heq | hgt
    · have h1 := hx'.2
      have h2 := hy'.1 x.length hlt
      rw [h1] at h2; cases h2
    · exact heq
    · have h1 := hy'.2
      have h2 := hx'.1 y.length hgt
      rw [h1] at h2; cases h2
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have h1 := hx'.1 i hi₁
  have h2 := hy'.1 i hi₂
  rw [h1] at h2
  injection h2 with h3
  injection h3

/-- Plain Kolmogorov complexity bound `K_U(x) ≤ k` (Definition 14). -/
def HasKBound (U : RAMUniversalMachine) (x : Word) (k : Nat) : Prop :=
  ∃ (d : Word) (t : Nat), d.length ≤ k ∧ DescribesInTime U d t x

/-- Random-access `KT` complexity bound `KT_U(x) ≤ k` (Allender '01 / Ren–Santhanam `CCC '21`,
Definition 14): `∃ d t, |d| + t ≤ k ∧ DescribesInTime U d t x`. -/
def HasKTBound (U : RAMUniversalMachine) (x : Word) (k : Nat) : Prop :=
  ∃ (d : Word) (t : Nat), d.length + t ≤ k ∧ DescribesInTime U d t x

/-- Levin's `Kt` complexity bound `Kt_U(x) ≤ k` (Definition 14):
`∃ d t, |d| + Nat.log2 (t + 1) ≤ k ∧ DescribesInTime U d t x`. -/
def HasLevinKtBound (U : RAMUniversalMachine) (x : Word) (k : Nat) : Prop :=
  ∃ (d : Word) (t : Nat), d.length + Nat.log2 (t + 1) ≤ k ∧ DescribesInTime U d t x

/-- Time-bounded Kolmogorov complexity bound `K^t_U(x) ≤ k` (Definition 14):
`∃ d, |d| ≤ k ∧ DescribesInTime U d (tBound |x|) x`. -/
def HasTimeKtBound (U : RAMUniversalMachine) (tBound : Nat → Nat) (x : Word) (k : Nat) : Prop :=
  ∃ d : Word, d.length ≤ k ∧ DescribesInTime U d (tBound x.length) x

/-- `NC¹-K^t` complexity bound (Ren–Santhanam `CCC '21`, Definition 15): alternating-time
description machine `Ua` describing `x` in alternating time `≤ bitWidth (tBound |x|)`. -/
def HasNC1KtBound (Ua : RAMUniversalMachine) (tBound : Nat → Nat) (x : Word) (k : Nat) : Prop :=
  ∃ d : Word, d.length ≤ k ∧ DescribesInTime Ua d (bitWidth (tBound x.length)) x

/-- `L-K^t` complexity bound (Ren–Santhanam `CCC '21`, Definition 15): log-space description machine
`Us` describing `x` in work-tape space `≤ bitWidth (tBound |x|)`. -/
def HasLogSpaceKtBound (Us : RAMUniversalMachine) (tBound : Nat → Nat) (x : Word) (k : Nat) :
    Prop :=
  ∃ d : Word, d.length ≤ k ∧ DescribesInTime Us d (bitWidth (tBound x.length)) x

/-- Every `HasKTBound U x k` implies `HasKBound U x k`. -/
theorem hasKTBound_imp_hasKBound {U : RAMUniversalMachine} {x : Word} {k : Nat}
    (h : HasKTBound U x k) : HasKBound U x k := by
  rcases h with ⟨d, t, hdt, hdesc⟩
  exact ⟨d, t, by omega, hdesc⟩

/-- Every `HasKTBound U x k` implies `HasLevinKtBound U x k` (since `Nat.log2 (t + 1) ≤ t`). -/
theorem hasKTBound_imp_hasLevinKtBound {U : RAMUniversalMachine} {x : Word} {k : Nat}
    (h : HasKTBound U x k) : HasLevinKtBound U x k := by
  rcases h with ⟨d, t, hdt, hdesc⟩
  have hlog : Nat.log2 (t + 1) ≤ t := log2_le_of_lt_two_pow (t + 1) t Nat.lt_two_pow_self
  exact ⟨d, t, by omega, hdesc⟩

/-- Every `HasTimeKtBound U tBound x k` implies `HasKTBound U x (k + tBound x.length)`. -/
theorem hasTimeKtBound_imp_hasKTBound {U : RAMUniversalMachine} {tBound : Nat → Nat}
    {x : Word} {k : Nat} (h : HasTimeKtBound U tBound x k) :
    HasKTBound U x (k + tBound x.length) := by
  rcases h with ⟨d, hd, hdesc⟩
  exact ⟨d, tBound x.length, by omega, hdesc⟩

/-- Concrete universal random-access machine supporting direct lookup (`false :: x` reads bit `i`
in `bitWidth |x| + 1` steps) as well as a tagged slow-generator mode (`true :: rest` for
separating `KT` from Levin `Kt`). -/
def canonicalRAMMachine : RAMUniversalMachine where
  evalBit d i t :=
    match d with
    | [] => none
    | false :: payload =>
        if bitWidth payload.length + 1 ≤ t then
          if hi : i < payload.length then some (some payload[i])
          else if i = payload.length then some none
          else none
        else none
    | true :: payload =>
        -- Delayed constant-zero generator of length `m` requiring `2 ^ m` steps to output.
        let m := payload.length
        if 2 ^ m ≤ t then
          if i < m then some (some false)
          else if i = m then some none
          else none
        else none
  evalBit_mono := by
    intro d i t₁ t₂ r ht heq
    cases d with
    | nil => cases heq
    | cons b payload =>
        cases b
        · dsimp only at heq ⊢
          by_cases h1 : bitWidth payload.length + 1 ≤ t₁
          · have h2 : bitWidth payload.length + 1 ≤ t₂ := le_trans h1 ht
            simp only [h1, h2, ↓reduceIte] at heq ⊢
            exact heq
          · simp [h1] at heq
        · dsimp only at heq ⊢
          by_cases h1 : 2 ^ payload.length ≤ t₁
          · have h2 : 2 ^ payload.length ≤ t₂ := le_trans h1 ht
            simp only [h1, h2, ↓reduceIte] at heq ⊢
            exact heq
          · simp [h1] at heq

/-- Structure certifying that a `RAMUniversalMachine` satisfies Allender's trivial `KT` upper
bound (`Fact 18`: `KT_U(x) ≤ |x| + c₁ * bitWidth |x| + c₀`). -/
structure SupportsTrivialKTUpperBound (U : RAMUniversalMachine) where
  c1 : Nat
  c0 : Nat
  trivial_bound : ∀ x : Word, HasKTBound U x (x.length + c1 * bitWidth x.length + c0)

/-- **Fact 18 (Ren–Santhanam `CCC '21` / Allender et al.):** `canonicalRAMMachine` constructively
witnesses `KT(x) ≤ |x| + bitWidth |x| + 2` for EVERY binary string `x`. -/
def canonicalRAM_supportsTrivialKT : SupportsTrivialKTUpperBound canonicalRAMMachine where
  c1 := 1
  c0 := 2
  trivial_bound := by
    intro x
    refine ⟨false :: x, bitWidth x.length + 1, ?_, ?_, ?_⟩
    · simp; omega
    · intro i hi
      simp [canonicalRAMMachine, hi]
    · simp [canonicalRAMMachine]

/-- Exact sum of powers of two `∑ k < s + 1, 2 ^ k = 2 ^ (s + 1) - 1`. -/
theorem sum_two_pow_range (s : Nat) :
    ∑ k ∈ Finset.range (s + 1), 2 ^ k = 2 ^ (s + 1) - 1 := by
  induction s with
  | zero => decide
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      omega

section ClassicalKT

open scoped Classical

/-- **Fact 19 (Ren–Santhanam `CCC '21`):** Exact counting bound for Kolmogorov complexity:
for every `RAMUniversalMachine U`, every length `n`, and every threshold `s`, strictly fewer than
`2 ^ (s + 1)` strings `x ∈ {0, 1}^n` satisfy `HasKBound U x s`. -/
theorem k_counting_bound (U : RAMUniversalMachine) (n s : Nat) :
    (Finset.univ.filter (fun x : Fin n → Bool => HasKBound U (List.ofFn x) s)).card <
      2 ^ (s + 1) := by
  let S := Finset.univ.filter (fun x : Fin n → Bool => HasKBound U (List.ofFn x) s)
  -- Assign to each `x ∈ S` a canonical witness description `(len, bits)` of length `≤ s`.
  have hchoose : ∀ x : {x : Fin n → Bool // x ∈ S},
      ∃ p : Σ k : Fin (s + 1), Fin k.val → Bool,
        ∃ t : Nat, DescribesInTime U (List.ofFn p.2) t (List.ofFn x.1) := by
    rintro ⟨x, hx⟩
    have hK : HasKBound U (List.ofFn x) s := (Finset.mem_filter.mp hx).2
    rcases hK with ⟨d, t, hd, hdesc⟩
    refine ⟨⟨⟨d.length, Nat.lt_succ_of_le hd⟩, fun i => d[i.val]⟩, t, ?_⟩
    have hlist : List.ofFn (fun i : Fin d.length => d[i.val]) = d := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp
    simpa [hlist] using hdesc
  choose witness hdesc using hchoose
  have hinj : Function.Injective witness := by
    intro x₁ x₂ hEq
    rcases hdesc x₁ with ⟨t₁, h₁⟩
    rcases hdesc x₂ with ⟨t₂, h₂⟩
    rw [hEq] at h₁
    have hlist := describesInTime_unique h₁ h₂
    apply Subtype.ext
    funext i
    have hget := congrArg (fun l : List Bool => l[i.val]?) hlist
    simpa using hget
  have hle : S.card ≤ Fintype.card (Σ k : Fin (s + 1), Fin k.val → Bool) := by
    have h1 := Fintype.card_le_of_injective witness hinj
    simpa [Fintype.card_coe] using h1
  have hcard : Fintype.card (Σ k : Fin (s + 1), Fin k.val → Bool) = 2 ^ (s + 1) - 1 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) (s + 1), sum_two_pow_range]
  have hpos : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
  change S.card < 2 ^ (s + 1)
  omega

/-- Corollary of Fact 19 for `KT`: strictly fewer than `2 ^ (s + 1)` strings of length `n` have
`HasKTBound U x s`. -/
theorem kt_counting_bound (U : RAMUniversalMachine) (n s : Nat) :
    (Finset.univ.filter (fun x : Fin n → Bool => HasKTBound U (List.ofFn x) s)).card <
      2 ^ (s + 1) := by
  have hsub :
      Finset.univ.filter (fun x : Fin n → Bool => HasKTBound U (List.ofFn x) s) ⊆
      Finset.univ.filter (fun x : Fin n → Bool => HasKBound U (List.ofFn x) s) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hasKTBound_imp_hasKBound (Finset.mem_filter.mp hx).2⟩
  exact Nat.lt_of_le_of_lt (Finset.card_le_card hsub) (k_counting_bound U n s)

/-- Exact minimum `KT` value `ktVal U hU x` (`Nat.find` of `HasKTBound U x k`). -/
noncomputable def ktVal (U : RAMUniversalMachine) (hU : SupportsTrivialKTUpperBound U)
    (x : Word) : Nat :=
  Nat.find (⟨x.length + hU.c1 * bitWidth x.length + hU.c0, hU.trivial_bound x⟩ :
    ∃ k, HasKTBound U x k)

/-- `ktVal U hU x` is achieved by a witnessing `(d, t)` pair. -/
theorem ktVal_spec (U : RAMUniversalMachine) (hU : SupportsTrivialKTUpperBound U) (x : Word) :
    HasKTBound U x (ktVal U hU x) :=
  Nat.find_spec (⟨x.length + hU.c1 * bitWidth x.length + hU.c0, hU.trivial_bound x⟩ :
    ∃ k, HasKTBound U x k)

/-- `ktVal U hU x` is bounded above by the trivial upper bound (`Fact 18`). -/
theorem ktVal_le_trivial (U : RAMUniversalMachine) (hU : SupportsTrivialKTUpperBound U)
    (x : Word) : ktVal U hU x ≤ x.length + hU.c1 * bitWidth x.length + hU.c0 :=
  Nat.find_min' _ (hU.trivial_bound x)

/-- Any `(d, t)` describing `x` has `|d| + t ≥ ktVal U hU x`. -/
theorem ktVal_le_of_describes (U : RAMUniversalMachine) (hU : SupportsTrivialKTUpperBound U)
    {x d : Word} {t : Nat} (h : DescribesInTime U d t x) :
    ktVal U hU x ≤ d.length + t :=
  Nat.find_min' (⟨x.length + hU.c1 * bitWidth x.length + hU.c0, hU.trivial_bound x⟩ :
    ∃ k, HasKTBound U x k) ⟨d, t, le_refl _, h⟩

/-- Every witness `(d, t)` with `|d| + t = ktVal U hU x` has `t ≤ ktVal U hU x - K_U(x)`:
if `¬ HasKBound U x (n - s)`, then every optimal `KT` witness `(d, t)` for `x` satisfies
`t ≤ s + hU.c1 * bitWidth n + hU.c0`. -/
theorem optimal_kt_time_le_of_high_k (U : RAMUniversalMachine)
    (hU : SupportsTrivialKTUpperBound U) {x d : Word} {t s : Nat}
    (hhigh : ¬ HasKBound U x (x.length - s))
    (hopt : d.length + t = ktVal U hU x) (hdesc : DescribesInTime U d t x) :
    t ≤ s + hU.c1 * bitWidth x.length + hU.c0 := by
  have hd_gt : x.length - s < d.length := by
    by_contra hle
    exact hhigh ⟨d, t, Nat.le_of_not_lt hle, hdesc⟩
  have htriv := ktVal_le_trivial U hU x
  omega

/-- **Claim 34 (Ren–Santhanam `CCC '21`):** Typical-input optimal `KT` time bound.
For any `n, c` with `(c + 1) * bitWidth n + 1 ≤ n`, strictly fewer than
`2 ^ (n - (c + 1) * bitWidth n)` strings `x : Fin n → Bool` (a `< 1 / n ^ (c + 1)` fraction of
`{0, 1}^n`) can possess ANY optimal `KT` witness `(d, t)` with
`t > (c + hU.c1 + 1) * bitWidth n + hU.c0 + 1`. -/
theorem kt_typical_time_bound (U : RAMUniversalMachine)
    (hU : SupportsTrivialKTUpperBound U) (n c : Nat)
    (hn : (c + 1) * bitWidth n + 1 ≤ n) :
    (Finset.univ.filter (fun x : Fin n → Bool =>
      ∃ (d : Word) (t : Nat), d.length + t = ktVal U hU (List.ofFn x) ∧
        DescribesInTime U d t (List.ofFn x) ∧
        (c + hU.c1 + 1) * bitWidth n + hU.c0 + 1 < t)).card <
      2 ^ (n - (c + 1) * bitWidth n) := by
  let s := (c + 1) * bitWidth n + 1
  have hsub :
      Finset.univ.filter (fun x : Fin n → Bool =>
        ∃ (d : Word) (t : Nat), d.length + t = ktVal U hU (List.ofFn x) ∧
          DescribesInTime U d t (List.ofFn x) ∧
          (c + hU.c1 + 1) * bitWidth n + hU.c0 + 1 < t) ⊆
      Finset.univ.filter (fun x : Fin n → Bool => HasKBound U (List.ofFn x) (n - s)) := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨d, t, hopt, hdesc, htgt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hhigh
    have hlen : (List.ofFn x).length = n := List.length_ofFn
    have hbound := optimal_kt_time_le_of_high_k U hU (s := s) (by rwa [hlen]) hopt hdesc
    rw [hlen] at hbound
    have hs_eq : s + hU.c1 * bitWidth n + hU.c0 =
        (c + hU.c1 + 1) * bitWidth n + hU.c0 + 1 := by
      dsimp only [s]; ring
    omega
  have hcnt := k_counting_bound U n (n - s)
  have hexp : n - s + 1 = n - (c + 1) * bitWidth n := by
    dsimp only [s]; omega
  rw [hexp] at hcnt
  exact Nat.lt_of_le_of_lt (Finset.card_le_card hsub) hcnt

end ClassicalKT

/-- **Exponential Separation Between `KT` and Levin `Kt` (`kt_vs_levin_kt_exponential_gap`):**
under `canonicalRAMMachine`, for every `m`, the `m`-bit all-zero string has a delayed witness
with Levin `Kt`-cost `≤ 2 * m + 2` (description `true :: 0^m`, time `2 ^ m`), whereas the same
witness incurs linear `KT`-cost `m + 1 + 2 ^ m`, yielding an exponential time-penalty gap
`2 ^ m` vs `m`. -/
theorem kt_vs_levin_kt_exponential_gap (m : Nat) :
    DescribesInTime canonicalRAMMachine (true :: List.replicate m false) (2 ^ m)
      (List.replicate m false) ∧
    (true :: List.replicate m false).length + Nat.log2 (2 ^ m + 1) ≤ 2 * m + 2 ∧
    (true :: List.replicate m false).length + 2 ^ m = m + 1 + 2 ^ m := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    have him : i < m := by simpa using hi
    simp [canonicalRAMMachine, him]
  · simp [canonicalRAMMachine]
  · have hlog : Nat.log2 (2 ^ m + 1) ≤ m + 1 := by
      have h1 : 2 ^ m + 1 < 2 ^ (m + 1 + 1) := by
        rw [pow_succ, pow_succ]
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      exact log2_le_of_lt_two_pow (2 ^ m + 1) (m + 1) h1
    simp only [List.length_cons, List.length_replicate]
    omega
  · simp

end PNP.ParallelCryptoAndKTComplexityCore

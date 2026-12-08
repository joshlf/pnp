/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bicubic Hermite Interpolation, `EitherSolution(EndOfLine, Iter)`, and `2D-KKT` Hardness

This module formalizes the geometric, algebraic, and discrete-embedding core of
Fearnley, Goldberg, Hollender, and Savani (*J. ACM* **70**(1):7:1–7:74, 2023,
`doi:10.1145/3568163`; preliminary version *STOC* '21, `doi:10.1145/3406325.3451052`)
for proving `PPAD ∩ PLS`-hardness of computing an `ε`-KKT point on `[0, 1]²`:

1. **Discrete `TFNP` Foundations (`EndOfLine`, `Iter`, `EitherSolution`):**
   - Syntactic raw and preprocessed `EndOfLine` and `Iter` instances, discrete preprocessing
     soundness, totality (`PreprocEoLInstance.total`, `PreprocIterInstance.total`), and
     `EitherSolution(EndOfLine, Iter)` reductions.
2. **Polytopes, Well-Behaved Arithmetic Circuits, and `ε`-KKT Points:**
   - Syntactic arithmetic expressions and circuits with true-multiplication depth tracking
     (`ArithExpr.IsWellBehaved`), Euclidean norms (`sqNorm`, `l2Norm`, `linfNorm`, Cauchy–Schwarz,
     triangle inequality), `ε`-KKT points under `ℓ₂` and `ℓ∞` norms, Taylor gradient violations,
     the exact `[0, N]²` boundary characterization (`box2D_epsKKT_linf_iff`), and domain rescaling.
3. **Bicubic Hermite `4×4` Interpolation and `C¹` Continuity (`§4.2`, Lemma 4.2):**
   - Exact matrix/tensor-product bicubic Hermite interpolant (`bicubicEval`), corner exactness
     for `f, ∂ₓf, ∂ᵧf, ∂ₓᵧf`, calculus derivatives (`HasDerivAt`), vertical and horizontal `C¹`
     seam agreement across adjacent squares, piecewise grid extension, global `L = 2^18 * N`
     Lipschitz continuity, and global `(L / 2)` Taylor descent (`0` violations).
4. **Bicubic Symmetries and Algebraic Non-KKT Verification (`§4.3`, Lemma 4.3):**
   - Exact commutation of bicubic interpolation under `y ↦ 1 - y`, `(x, y) ↦ (y, x)`, and sign
     negation, together with direct algebraic non-KKT proofs (`ε = 1 / 100`) for Symmetry Groups
     1–4 and Boundary Cases (i)–(iii).
5. **Value Regimes, `PLS-Labyrinth`, and `EitherSolution(EndOfLine, Iter) ≤ 2D-KKT`:**
   - The five ordered grid value regimes (`Red > Orange > Black > Green > Blue`), verified local
     gadget tiles (`G3`, `G4`, `G7`, `S`, `O3`, `O4`, `O7`, `LA1`–`LA7`, `LAX1`, `LAX2`,
     `LB1`–`LB7`, `LBX1`, `LBX2`), and the end-to-end promise `2D-KKT` reduction on `[0, 1]²`.

**Deduplication and Attribution Note:** Purely discrete query `SOPL`/`EOPL` collapses and the
separating `PureCircuit` machinery belong to existing open formalizations
(`https://github.com/cslib-community/complexitylib`, `SOPLCollapse.lean`,
`PotentialLineCollapse.lean`, `PotentialLineNormalization.lean`, `PolyhedralKKT.lean`
[elementary Farkas], `Bregman.lean` [Brégman permanent bound], `OnlineMirrorDescent.lean`
[online regret], and `https://github.com/stegra05/TfnpLean`, `PureCircuit*`).
All continuous bicubic `C¹` geometry, symmetry proofs, and `2D-KKT` hardness theorems here are
self-contained and carry zero custom axioms.
-/

namespace PNP.FGHSBicubic2DKKTHardnessCore

/-! ## Section 1: Discrete `EndOfLine`, `Iter`, and `EitherSolution(EndOfLine, Iter)` -/

/-- A raw `EndOfLine` instance on `N` vertices (`0 < N`), with vertex `0` acting as the
distinguished starting vertex. -/
structure RawEoLInstance (N : Nat) where
  pos : 0 < N -- Non-emptiness certificate `0 < N`.
  succ : Fin N → Fin N -- Purported successor circuit `Fin N → Fin N`.
  pred : Fin N → Fin N -- Purported predecessor circuit `Fin N → Fin N`.
/-- Outgoing edge indicator in a raw `EndOfLine` instance. -/
def RawEoLInstance.hasOut {N : Nat} (e : RawEoLInstance N) (v : Fin N) : Prop := e.succ v ≠ v ∧ e.pred (e.succ v) = v
/-- Incoming edge indicator in a raw `EndOfLine` instance. -/
def RawEoLInstance.hasIn {N : Nat} (e : RawEoLInstance N) (v : Fin N) : Prop := e.pred v ≠ v ∧ e.succ (e.pred v) = v

/-- A solution vertex `v` of a raw `EndOfLine` instance: either `v = 0` violates the
standard source condition (`¬ (hasOut 0 ∧ ¬ hasIn 0)`), or `v ≠ 0` is a non-trivial source
or sink (`¬ (hasOut v ↔ hasIn v)`). -/
def RawEoLInstance.IsSolution {N : Nat} (e : RawEoLInstance N) (v : Fin N) : Prop :=
  if v.val = 0 then ¬ (e.hasOut v ∧ ¬ e.hasIn v) else ¬ (e.hasOut v ↔ e.hasIn v)

/-- A preprocessed `EndOfLine` instance satisfying mutual edge consistency on all vertices, as
in Section 4.1.1(1) of Fearnley–Goldberg–Hollender–Savani. -/
structure PreprocEoLInstance (N : Nat) where
  pos : 0 < N -- Non-emptiness certificate `0 < N`.
  succ : Fin N → Fin N -- Preprocessed successor map `S`.
  pred : Fin N → Fin N -- Preprocessed predecessor map `P`.
  mutual_succ : ∀ v : Fin N, succ v ≠ v → pred (succ v) = v -- Mutual consistency `S v ≠ v → P (S v) = v`.
  mutual_pred : ∀ v : Fin N, pred v ≠ v → succ (pred v) = v -- Mutual consistency `P v ≠ v → S (P v) = v`.
/-- Preprocess a raw `EndOfLine` instance in one local check per vertex so `S` and `P`
mutually agree on every non-self-loop edge. -/
def RawEoLInstance.preprocess {N : Nat} (e : RawEoLInstance N) : PreprocEoLInstance N where
  pos := e.pos; succ v := if e.succ v ≠ v ∧ e.pred (e.succ v) = v then e.succ v else v
  pred v := if e.pred v ≠ v ∧ e.succ (e.pred v) = v then e.pred v else v
  mutual_succ v hv := by
    by_cases h : e.succ v ≠ v ∧ e.pred (e.succ v) = v <;> [simp [h.1, h.2, Ne.symm h.1]; simp [h] at hv]
  mutual_pred v hv := by
    by_cases h : e.pred v ≠ v ∧ e.succ (e.pred v) = v <;> [simp [h.1, h.2, Ne.symm h.1]; simp [h] at hv]
/-- A solution of a preprocessed `EndOfLine` instance. -/
def PreprocEoLInstance.IsSolution {N : Nat} (e : PreprocEoLInstance N) (v : Fin N) : Prop :=
  if v.val = 0 then ¬ (e.succ v ≠ v ∧ e.pred v = v) else (e.succ v ≠ v ∧ e.pred v = v) ∨ (e.pred v ≠ v ∧ e.succ v = v)
/-- Preprocessing preserves exact solutions: every vertex is a solution of `e.preprocess`
if and only if it is a solution of `e`. -/
theorem RawEoLInstance.preprocess_solution_iff {N : Nat} (e : RawEoLInstance N) (v : Fin N) :
    e.preprocess.IsSolution v ↔ e.IsSolution v := by
  have hout : e.preprocess.succ v ≠ v ↔ e.hasOut v := by
    dsimp [RawEoLInstance.preprocess, RawEoLInstance.hasOut]
    split_ifs with h <;> [exact iff_of_true h.1 h; exact iff_of_false (fun hne => hne rfl) h]
  have hin : e.preprocess.pred v ≠ v ↔ e.hasIn v := by
    dsimp [RawEoLInstance.preprocess, RawEoLInstance.hasIn]
    split_ifs with h <;> [exact iff_of_true h.1 h; exact iff_of_false (fun hne => hne rfl) h]
  dsimp only [PreprocEoLInstance.IsSolution, RawEoLInstance.IsSolution]; split_ifs with hv0
  · have hpi : ¬ e.hasIn v ↔ e.preprocess.pred v = v := (by rw [← hin, not_not]); simp only [hout, hpi]
  · rw [← hout, ← hin]
    by_cases hs : e.preprocess.succ v = v <;> by_cases hp : e.preprocess.pred v = v <;> simp [hs, hp]
/-- Every preprocessed `EndOfLine` instance admits a solution vertex. -/
theorem PreprocEoLInstance.total {N : Nat} (e : PreprocEoLInstance N) : ∃ v : Fin N, e.IsSolution v := by
  by_contra hnone; push Not at hnone; let z : Fin N := ⟨0, e.pos⟩; have hz_sol : e.succ z ≠ z ∧ e.pred z = z := by
    have := hnone z; simpa only [PreprocEoLInstance.IsSolution, show z.val = 0 from rfl, ↓reduceIte, not_not] using this
  have hall : ∀ v : Fin N, v ≠ z → (e.succ v ≠ v ↔ e.pred v ≠ v) := fun v hv => by
    have hv_val : v.val ≠ 0 := fun hval => hv (Fin.ext hval)
    have hns := hnone v; simp only [PreprocEoLInstance.IsSolution, hv_val, ↓reduceIte, not_or] at hns
    exact ⟨fun hs hp => hns.1 ⟨hs, hp⟩, fun hp hs => hns.2 ⟨hp, hs⟩⟩
  let outSet := Finset.univ.filter (fun v => decide (e.succ v ≠ v))
  let inSet := Finset.univ.filter (fun v => decide (e.pred v ≠ v))
  have hsub : inSet ⊂ outSet := Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, inSet, outSet] at hv ⊢
    by_cases hvz : v = z
    · subst hvz; exact absurd hz_sol.2 hv
    · exact (hall v hvz).mpr hv,
    fun heq => by
      have hzin : z ∈ inSet := by rw [heq]; simp [outSet, hz_sol.1]
      simp [inSet, hz_sol.2] at hzin⟩
  have hcard_le : outSet.card ≤ inSet.card := Finset.card_le_card_of_injOn e.succ
    (fun v hv => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, outSet, inSet] at hv ⊢
      intro heq; rw [e.mutual_succ v hv] at heq; exact hv heq.symm)
    (fun u hu v hv heq => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, outSet] at hu hv
      rw [← e.mutual_succ u hu, heq, e.mutual_succ v hv])
  have := Finset.card_lt_card hsub; omega
/-- Every raw `EndOfLine` instance admits a solution vertex. -/
theorem RawEoLInstance.total {N : Nat} (e : RawEoLInstance N) : ∃ v : Fin N, e.IsSolution v := by
  obtain ⟨v, hv⟩ := e.preprocess.total; exact ⟨v, (e.preprocess_solution_iff v).mp hv⟩

/-- A raw `Iter` instance on `M` vertices (`0 < M`) given by a purported jump circuit
`step : Fin M → Fin M`. -/
structure RawIterInstance (M : Nat) where
  pos : 0 < M -- Non-emptiness certificate `0 < M`.
  step : Fin M → Fin M -- Purported monotone jump circuit `Fin M → Fin M`.
/-- A solution of a raw `Iter` instance: either vertex `0` fails to advance strictly
(`(step 0).val ≤ 0`), or some vertex `u` satisfies `u < step u` and `step (step u) ≤ step u`. -/
def RawIterInstance.IsSolution {M : Nat} (I : RawIterInstance M) (u : Fin M) : Prop :=
  (u.val = 0 ∧ (I.step u).val ≤ u.val) ∨ (u.val < (I.step u).val ∧ (I.step (I.step u)).val ≤ (I.step u).val)

/-- A preprocessed `Iter` instance satisfying pointwise monotonicity `u.val ≤ (step u).val`,
as in Section 4.1.1(2) of Fearnley–Goldberg–Hollender–Savani. -/
structure PreprocIterInstance (M : Nat) where
  pos : 0 < M -- Non-emptiness certificate `0 < M`.
  step : Fin M → Fin M -- Monotone jump map `C : Fin M → Fin M`.
  mono : ∀ u : Fin M, u.val ≤ (step u).val -- Pointwise monotonicity `u.val ≤ (step u).val`.
/-- Preprocess a raw `Iter` instance by clamping decreasing jumps `step u < u` back to `u`. -/
def RawIterInstance.preprocess {M : Nat} (I : RawIterInstance M) : PreprocIterInstance M where
  pos := I.pos; step u := if u.val < (I.step u).val then I.step u else u
  mono u := by split_ifs with h; exact Nat.le_of_lt h; exact le_rfl
/-- A solution of a preprocessed `Iter` instance: either `step 0 = 0`, or `u < step u` with
`step (step u) = step u`. -/
def PreprocIterInstance.IsSolution {M : Nat} (I : PreprocIterInstance M) (u : Fin M) : Prop :=
  (u.val = 0 ∧ I.step u = u) ∨ (u.val < (I.step u).val ∧ I.step (I.step u) = I.step u)
/-- Preprocessing preserves `Iter` solutions faithfully. -/
theorem RawIterInstance.preprocess_solution_iff {M : Nat} (I : RawIterInstance M) (u : Fin M) :
    I.preprocess.IsSolution u ↔ I.IsSolution u := by
  dsimp only [PreprocIterInstance.IsSolution, RawIterInstance.IsSolution, RawIterInstance.preprocess]; constructor
  · rintro (⟨h0, hs⟩ | ⟨hlt, hs⟩)
    · refine Or.inl ⟨h0, ?_⟩; by_cases h : u.val < (I.step u).val
      · simp only [h, ↓reduceIte] at hs; exact Nat.le_of_eq (congrArg Fin.val hs)
      · exact Nat.le_of_not_lt h
    · have hgt : u.val < (I.step u).val := by by_contra h; simp only [h, ↓reduceIte] at hlt; omega
      refine Or.inr ⟨hgt, ?_⟩; simp only [hgt, ↓reduceIte] at hs; by_cases h2 : (I.step u).val < (I.step (I.step u)).val
      · simp only [h2, ↓reduceIte] at hs; have := congrArg Fin.val hs; omega
      · exact Nat.le_of_not_lt h2
  · rintro (⟨h0, hs⟩ | ⟨hlt, hs⟩)
    · exact Or.inl ⟨h0, by simp [Nat.not_lt.mpr hs]⟩
    · have h1 : (if u.val < (I.step u).val then I.step u else u) = I.step u := by split_ifs; rfl
      have h2 : (if (I.step u).val < (I.step (I.step u)).val then I.step (I.step u) else I.step u) =
          I.step u := by simp [Nat.not_lt.mpr hs]
      exact Or.inr ⟨by rwa [h1], by rw [h1, h2]⟩
/-- Every preprocessed `Iter` instance admits a solution vertex. -/
theorem PreprocIterInstance.total {M : Nat} (I : PreprocIterInstance M) : ∃ u : Fin M, I.IsSolution u := by
  let z : Fin M := ⟨0, I.pos⟩; by_cases hz : I.step z = z
  · exact ⟨z, Or.inl ⟨rfl, hz⟩⟩
  · have haux : ∀ k (u : Fin M), u.val < (I.step u).val → M - (I.step u).val ≤ k →
        ∃ w : Fin M, I.IsSolution w := fun k => by
      induction k with
      | zero => intro u _ hk; have := (I.step u).isLt; omega
      | succ k ih =>
        intro u hlt hk; by_cases hfix : I.step (I.step u) = I.step u
        · exact ⟨u, Or.inr ⟨hlt, hfix⟩⟩
        · have hle := I.mono (I.step u); have := (I.step (I.step u)).isLt
          exact ih (I.step u) (Nat.lt_of_le_of_ne hle (Ne.symm fun heq => hfix (Fin.ext heq))) (by omega)
    exact haux M z (Nat.lt_of_le_of_ne (I.mono z) (Ne.symm fun heq => hz (Fin.ext heq))) (Nat.sub_le _ _)
/-- Every raw `Iter` instance admits a solution vertex. -/
theorem RawIterInstance.total {M : Nat} (I : RawIterInstance M) : ∃ u : Fin M, I.IsSolution u := by
  obtain ⟨u, hu⟩ := I.preprocess.total; exact ⟨u, (I.preprocess_solution_iff u).mp hu⟩
/-- A solution to `EitherSolution(eol, iter)` is either an `EndOfLine` solution for `eol` or
an `Iter` solution for `iter` (FGHS Section 3.1.2). -/
def EitherSolution {N M : Nat} (eol : PreprocEoLInstance N) (iter : PreprocIterInstance M) (w : Fin N ⊕ Fin M) : Prop :=
  match w with | Sum.inl v => eol.IsSolution v | Sum.inr u => iter.IsSolution u
/-- `EitherSolution(EndOfLine, Iter)` is total for every pair of preprocessed instances. -/
theorem eitherSolution_total {N M : Nat} (eol : PreprocEoLInstance N)
    (iter : PreprocIterInstance M) : ∃ w : Fin N ⊕ Fin M, EitherSolution eol iter w := by
  obtain ⟨v, hv⟩ := eol.total; exact ⟨Sum.inl v, hv⟩
/-- Any `EitherSolution eol iter` problem reduces immediately to `eol : EndOfLine` (membership
in `PPAD`) and to `iter : Iter` (membership in `PLS`). -/
theorem eitherSolution_to_eol_or_iter {N M : Nat} (eol : PreprocEoLInstance N)
    (iter : PreprocIterInstance M) {w : Fin N ⊕ Fin M} (hw : EitherSolution eol iter w) :
    (∃ v : Fin N, eol.IsSolution v) ∨ (∃ u : Fin M, iter.IsSolution u) := by
  cases w with | inl v => exact Or.inl ⟨v, hw⟩ | inr u => exact Or.inr ⟨u, hw⟩
/-- Combining a `PPAD` reduction and a `PLS` reduction for any search property `P ∈ PPAD ∩ PLS`
yields a single reduction into `EitherSolution(eol, iter)` (Daskalakis–Papadimitriou Prop. 3.1). -/
theorem ppad_inter_pls_pair_to_either {N M : Nat} (P : Prop) (eol : PreprocEoLInstance N) (iter : PreprocIterInstance M)
    (h1 : (∃ v, eol.IsSolution v) → P) (h2 : (∃ u, iter.IsSolution u) → P)
    {w : Fin N ⊕ Fin M} (hw : EitherSolution eol iter w) : P := by
  cases w with | inl v => exact h1 ⟨v, hw⟩ | inr u => exact h2 ⟨u, hw⟩

/-! ## Section 2: Polytopes, Well-Behaved Arithmetic Circuits, and `ε`-KKT Points -/

/-- Coordinate vector in `ℝ^n`. -/
abbrev Vec (n : Nat) := Fin n → ℝ
/-- Euclidean inner product on `ℝ^n`. -/
def dot {n : Nat} (x y : Vec n) : ℝ := ∑ i : Fin n, x i * y i
/-- Squared Euclidean norm on `ℝ^n`. -/
def sqNorm {n : Nat} (x : Vec n) : ℝ := ∑ i : Fin n, (x i) ^ 2
/-- Euclidean `ℓ₂`-norm on `ℝ^n`. -/
noncomputable def l2Norm {n : Nat} (x : Vec n) : ℝ := Real.sqrt (sqNorm x)
/-- Euclidean `ℓ₂`-distance on `ℝ^n`. -/
noncomputable def l2Dist {n : Nat} (x y : Vec n) : ℝ := l2Norm (fun i => x i - y i)
/-- `ℓ∞`-norm boundedness predicate `‖x‖_∞ ≤ r`. -/
def LinfBound {n : Nat} (x : Vec n) (r : ℝ) : Prop := ∀ i : Fin n, |x i| ≤ r
/-- Non-negativity of `sqNorm`. -/
theorem sqNorm_nonneg {n : Nat} (x : Vec n) : 0 ≤ sqNorm x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
/-- Non-negativity of `l2Norm`. -/
theorem l2Norm_nonneg {n : Nat} (x : Vec n) : 0 ≤ l2Norm x := Real.sqrt_nonneg _
/-- Non-negativity of `l2Dist`. -/
theorem l2Dist_nonneg {n : Nat} (x y : Vec n) : 0 ≤ l2Dist x y := l2Norm_nonneg _
/-- Squaring `l2Norm` recovers `sqNorm`. -/
theorem l2Norm_sq {n : Nat} (x : Vec n) : (l2Norm x) ^ 2 = sqNorm x := Real.sq_sqrt (sqNorm_nonneg x)
/-- Quadratic expansion of `sqNorm (x + t • y)`. -/
theorem sqNorm_add_smul {n : Nat} (x y : Vec n) (t : ℝ) :
    sqNorm (fun i => x i + t * y i) = sqNorm x + 2 * t * dot x y + t ^ 2 * sqNorm y := by
  simp only [sqNorm, dot]
  simp_rw [fun i : Fin n => show (x i + t * y i) ^ 2 = x i ^ 2 + 2 * t * (x i * y i) + t ^ 2 * y i ^ 2 by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum]
/-- Cauchy–Schwarz inequality in squared form. -/
theorem sq_dot_le_sqNorm_mul {n : Nat} (x y : Vec n) : (dot x y) ^ 2 ≤ sqNorm x * sqNorm y := by
  by_cases hy : sqNorm y = 0
  · have hy0 : ∀ i : Fin n, y i = 0 := fun i => sq_eq_zero_iff.mp <| le_antisymm
      (le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)) hy.le) (sq_nonneg _)
    have hd0 : dot x y = 0 := (Finset.sum_eq_zero fun i _ => by simp [hy0 i]); rw [hd0, hy]; norm_num
  · have hy_pos : 0 < sqNorm y := lt_of_le_of_ne (sqNorm_nonneg y) (Ne.symm hy)
    have hdisc : 0 ≤ sqNorm (fun i => x i + (-dot x y / sqNorm y) * y i) := sqNorm_nonneg _
    rw [sqNorm_add_smul, show sqNorm x + 2 * (-dot x y / sqNorm y) * dot x y + (-dot x y / sqNorm y) ^ 2 * sqNorm y =
      (sqNorm x * sqNorm y - (dot x y) ^ 2) / sqNorm y by field_simp [ne_of_gt hy_pos]; ring, div_nonneg_iff] at hdisc
    rcases hdisc with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
/-- Euclidean Cauchy–Schwarz inequality: `dot x y ≤ l2Norm x * l2Norm y`. -/
theorem dot_le_l2Norm_mul {n : Nat} (x y : Vec n) : dot x y ≤ l2Norm x * l2Norm y := by
  have hsq : (dot x y) ^ 2 ≤ (l2Norm x * l2Norm y) ^ 2 := by
    rw [mul_pow, l2Norm_sq, l2Norm_sq]; exact sq_dot_le_sqNorm_mul x y
  have hb : 0 ≤ l2Norm x * l2Norm y := mul_nonneg (l2Norm_nonneg x) (l2Norm_nonneg y); nlinarith
/-- Absolute Euclidean Cauchy–Schwarz inequality: `|dot x y| ≤ l2Norm x * l2Norm y`. -/
theorem abs_dot_le_l2Norm_mul {n : Nat} (x y : Vec n) : |dot x y| ≤ l2Norm x * l2Norm y := by
  refine abs_le.mpr ⟨?_, dot_le_l2Norm_mul x y⟩; have h := dot_le_l2Norm_mul (fun i => -x i) y
  rw [show dot (fun i => -x i) y = -dot x y by simp [dot, Finset.sum_neg_distrib],
      show l2Norm (fun i => -x i) = l2Norm x by simp [l2Norm, sqNorm]] at h; linarith
/-- Euclidean triangle inequality: `l2Norm (x + y) ≤ l2Norm x + l2Norm y`. -/
theorem l2Norm_add_le {n : Nat} (x y : Vec n) : l2Norm (fun i => x i + y i) ≤ l2Norm x + l2Norm y := by
  have hsq : (l2Norm (fun i => x i + y i)) ^ 2 ≤ (l2Norm x + l2Norm y) ^ 2 := by
    have hexp := sqNorm_add_smul x y 1; simp only [one_mul, mul_one, one_pow] at hexp
    rw [l2Norm_sq, hexp, add_sq, l2Norm_sq, l2Norm_sq]; linarith [dot_le_l2Norm_mul x y]
  nlinarith [l2Norm_nonneg (fun i => x i + y i), l2Norm_nonneg x, l2Norm_nonneg y]
/-- Coordinatewise `ℓ∞`-norm bound from `ℓ₂`-norm: `|x i| ≤ l2Norm x`. -/
theorem abs_coord_le_l2Norm {n : Nat} (x : Vec n) (i : Fin n) : |x i| ≤ l2Norm x := by
  have hsq : (x i) ^ 2 ≤ (l2Norm x) ^ 2 := by
    rw [l2Norm_sq]; exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  rw [abs_le]; constructor <;> nlinarith [l2Norm_nonneg x]
/-- Hence `l2Norm x ≤ ε` implies `LinfBound x ε`. -/
theorem l2Norm_le_imp_linfBound {n : Nat} {x : Vec n} {ε : ℝ} (h : l2Norm x ≤ ε) : LinfBound x ε :=
  fun i => le_trans (abs_coord_le_l2Norm x i) h
/-- Symmetry of `l2Dist`. -/
theorem l2Dist_symm {n : Nat} (x y : Vec n) : l2Dist x y = l2Dist y x := by
  simp only [l2Dist, l2Norm, sqNorm]; congr 1; refine Finset.sum_congr rfl (fun i _ => by ring)
/-- Triangle inequality for `l2Dist`. -/
theorem l2Dist_triangle {n : Nat} (x y z : Vec n) : l2Dist x z ≤ l2Dist x y + l2Dist y z := by
  have hsub : (fun i => x i - z i) = (fun i => (x i - y i) + (y i - z i)) := (by funext i; ring); rw [l2Dist, hsub]
  exact l2Norm_add_le _ _

/-- Syntactic arithmetic circuit expression over `n` real/rational inputs (FGHS §3.1.1). -/
inductive ArithExpr (n : Nat) : Type where
  | const (q : ℚ) : ArithExpr n -- Rational constant gate.
  | input (i : Fin n) : ArithExpr n -- Input coordinate `i`.
  | add (a b : ArithExpr n) : ArithExpr n -- Addition gate.
  | sub (a b : ArithExpr n) : ArithExpr n -- Subtraction gate.
  | scale (q : ℚ) (a : ArithExpr n) : ArithExpr n -- Scalar multiplication by rational constant `q`.
  | mul (a b : ArithExpr n) : ArithExpr n -- True multiplication gate `a * b`.
  | max (a b : ArithExpr n) : ArithExpr n -- Maximum gate `max a b`.
  | min (a b : ArithExpr n) : ArithExpr n -- Minimum gate `min a b`.
  | cmpLt (a b : ArithExpr n) : ArithExpr n -- Step comparison gate returning `1` if `a < b` else `0`.
  deriving Repr
/-- Semantics of an `ArithExpr` on `Vec n`. -/
noncomputable def ArithExpr.eval {n : Nat} (e : ArithExpr n) (x : Vec n) : ℝ :=
  match e with
  | .const q => (q : ℝ) | .input i => x i | .add a b => a.eval x + b.eval x | .sub a b => a.eval x - b.eval x
  | .scale q a => (q : ℝ) * a.eval x | .mul a b => a.eval x * b.eval x
  | .max a b => Max.max (a.eval x) (b.eval x) | .min a b => Min.min (a.eval x) (b.eval x)
  | .cmpLt a b => if a.eval x < b.eval x then 1 else 0
/-- Gate count (syntactic circuit size) of an `ArithExpr`. -/
def ArithExpr.size {n : Nat} : ArithExpr n → Nat
  | .const _ | .input _ => 1 | .scale _ a => 1 + a.size
  | .add a b | .sub a b | .mul a b | .max a b | .min a b | .cmpLt a b => 1 + a.size + b.size
/-- Maximum number of true multiplication gates on any root-to-leaf path (FGHS §3.1.1). -/
def ArithExpr.trueMulDepth {n : Nat} : ArithExpr n → Nat
  | .const _ | .input _ => 0 | .scale _ a => a.trueMulDepth | .mul a b => 1 + Nat.max a.trueMulDepth b.trueMulDepth
  | .add a b | .sub a b | .max a b | .min a b | .cmpLt a b => Nat.max a.trueMulDepth b.trueMulDepth
/-- Well-behavedness condition (FGHS §3.1.1 / Remark 2): true multiplication depth along any
path is bounded by `k * (log₂ size + 1)`. -/
def ArithExpr.IsWellBehaved {n : Nat} (k : Nat) (e : ArithExpr n) : Prop := e.trueMulDepth ≤ k * (Nat.log 2 e.size + 1)

/-- Multi-output well-behaved arithmetic circuit `ℝ^n → ℝ^m`. -/
structure ArithCircuit (n m : Nat) where
  outs : Fin m → ArithExpr n -- Output expressions `Fin m → ArithExpr n`.
  depthFactor : Nat -- Path depth parameter `k`.
  wellBehaved : ∀ j : Fin m, (outs j).IsWellBehaved depthFactor -- Well-behavedness proof on every output gate.
/-- Evaluation of a multi-output `ArithCircuit` on `Vec n`. -/
noncomputable def ArithCircuit.eval {n m : Nat} (C : ArithCircuit n m) (x : Vec n) : Vec m := fun j => (C.outs j).eval x

/-- Bounded convex polytope domain `D = {x ∈ ℝ^n : A x ≤ b}` with explicit witness and radius. -/
structure PolytopeDomain (m n : Nat) where
  A : Fin m → Vec n -- Constraint matrix `A ∈ ℝ^{m×n}`.
  b : Fin m → ℝ -- Constraint RHS `b ∈ ℝ^m`.
  witness : Vec n -- Non-emptiness witness `x0 ∈ D`.
  witness_mem : ∀ i : Fin m, dot (A i) witness ≤ b i -- Feasibility of `witness`.
  radius : ℝ -- Boundedness radius `R ≥ 0` so `∀ x ∈ D, l2Norm x ≤ radius`.
  radius_nonneg : 0 ≤ radius -- Proof that `0 ≤ radius`.
  bounded : ∀ x : Vec n, (∀ i : Fin m, dot (A i) x ≤ b i) → l2Norm x ≤ radius -- Boundedness certificate.
/-- Membership predicate `x ∈ D` for a `PolytopeDomain`. -/
def PolytopeDomain.mem {m n : Nat} (D : PolytopeDomain m n) (x : Vec n) : Prop := ∀ i : Fin m, dot (D.A i) x ≤ D.b i
/-- Matrix-transpose-vector product `(Aᵀ μ) j = ∑ i, A i j * μ i`. -/
def transposeMul {m n : Nat} (A : Fin m → Vec n) (μ : Vec m) : Vec n := fun j => ∑ i : Fin m, A i j * μ i
/-- Adjointness identity `dot (transposeMul A μ) v = ∑ i, μ i * dot (A i) v`. -/
theorem dot_transposeMul {m n : Nat} (A : Fin m → Vec n) (μ : Vec m) (v : Vec n) :
    dot (transposeMul A μ) v = ∑ i : Fin m, μ i * dot (A i) v := by
  simp only [dot, transposeMul]
  calc
    ∑ j : Fin n, (∑ i : Fin m, A i j * μ i) * v j
        = ∑ j : Fin n, ∑ i : Fin m, μ i * (A i j * v j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_); rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i : Fin m, ∑ j : Fin n, μ i * (A i j * v j) := Finset.sum_comm
    _ = ∑ i : Fin m, μ i * ∑ j : Fin n, A i j * v j := by
          refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
/-- An `ε`-KKT point wrt `ℓ₂` on a `PolytopeDomain` (FGHS Definition 6). -/
def IsEpsKKTL2 {m n : Nat} (D : PolytopeDomain m n) (gradF : Vec n → Vec n) (ε : ℝ) (x : Vec n) : Prop :=
  D.mem x ∧ ∃ μ : Vec m, (∀ i : Fin m, 0 ≤ μ i) ∧
    (∀ i : Fin m, μ i * (dot (D.A i) x - D.b i) = 0) ∧ l2Norm (fun j => gradF x j + transposeMul D.A μ j) ≤ ε
/-- An `ε`-KKT point wrt `ℓ∞` on a `PolytopeDomain`. -/
def IsEpsKKTLinf {m n : Nat} (D : PolytopeDomain m n) (gradF : Vec n → Vec n) (ε : ℝ) (x : Vec n) : Prop :=
  D.mem x ∧ ∃ μ : Vec m, (∀ i : Fin m, 0 ≤ μ i) ∧
    (∀ i : Fin m, μ i * (dot (D.A i) x - D.b i) = 0) ∧ LinfBound (fun j => gradF x j + transposeMul D.A μ j) ε
/-- Every `ℓ₂` `ε`-KKT point is also an `ℓ∞` `ε`-KKT point (FGHS §4.3). -/
theorem epsKKT_l2_to_linf {m n : Nat} {D : PolytopeDomain m n} {gradF : Vec n → Vec n}
    {ε : ℝ} {x : Vec n} (hx : IsEpsKKTL2 D gradF ε x) : IsEpsKKTLinf D gradF ε x := by
  rcases hx with ⟨hxD, μ, hμ0, hslack, hnorm⟩; exact ⟨hxD, μ, hμ0, hslack, l2Norm_le_imp_linfBound hnorm⟩
/-- Box domain `[0, N]^2` packaged as a `PolytopeDomain 4 2` for `0 ≤ N`. -/
noncomputable def box2DDomain (N : ℝ) (hN : 0 ≤ N) : PolytopeDomain 4 2 where
  A i j := match i, j with
    | 0, 0 => -1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 | 2, 0 => 1  | 2, 1 => 0 | 3, 0 => 0 | 3, 1 => 1
  b i := match i with | 0 => 0 | 1 => 0 | 2 => N | 3 => N
  witness _ := 0; witness_mem i := by fin_cases i <;> simp [dot, hN]
  radius := 2 * N; radius_nonneg := by linarith
  bounded x hx := by
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; simp only [dot, Fin.sum_univ_two] at h0 h1 h2 h3
    rw [l2Norm, Real.sqrt_le_left (by linarith)]; simp only [sqNorm, Fin.sum_univ_two]; nlinarith
/-- Membership in `box2DDomain N hN` is equivalent to `0 ≤ x 0 ≤ N ∧ 0 ≤ x 1 ≤ N`. -/
theorem box2DDomain_mem_iff {N : ℝ} {hN : 0 ≤ N} {x : Vec 2} :
    (box2DDomain N hN).mem x ↔ (0 ≤ x 0 ∧ x 0 ≤ N ∧ 0 ≤ x 1 ∧ x 1 ≤ N) := by
  constructor
  · intro hx; have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [box2DDomain, dot, Fin.sum_univ_two] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hx0N, hx1, hx1N⟩ i; fin_cases i <;> simp [box2DDomain, dot, Fin.sum_univ_two] <;> linarith
private theorem box2D_coord_multiplier_bound (g ε : ℝ) (lo hi : Prop) [Decidable lo] [Decidable hi]
    (hε : 0 ≤ ε) (hlo : ¬ lo → g ≤ ε) (hhi : ¬ hi → -g ≤ ε) (hdisj : ¬ (lo ∧ hi)) :
    |g - (if lo then Max.max g 0 else 0) + (if hi then Max.max (-g) 0 else 0)| ≤ ε := by
  by_cases hl : lo <;> by_cases hh : hi
  · exact False.elim (hdisj ⟨hl, hh⟩)
  · simp only [hl, hh, ↓reduceIte, add_zero, abs_le]; have := hhi hh
    by_cases hg : 0 ≤ g <;> [rw [max_eq_left hg]; rw [max_eq_right (le_of_not_ge hg)]] <;> constructor <;> linarith
  · simp only [hl, hh, ↓reduceIte, sub_zero, abs_le]; have := hlo hl
    by_cases hg : 0 ≤ -g <;> [rw [max_eq_left hg]; rw [max_eq_right (le_of_not_ge hg)]] <;> constructor <;> linarith
  · simp only [hl, hh, ↓reduceIte, sub_zero, add_zero, abs_le]; exact ⟨by linarith [hhi hh], hlo hl⟩

/-- Explicit boundary characterization of `ℓ∞` `ε`-KKT points on `[0, N]²` (`0 < N`, `0 ≤ ε`):
`x ∈ [0, N]²` is `ε`-KKT wrt `ℓ∞` iff at interior coordinates `|gradF x i| ≤ ε` and at boundary
coordinates `-∇f` cannot point strictly outward by more than `ε` (FGHS §4.3). -/
theorem box2D_epsKKT_linf_iff {N : ℝ} (hN : 0 < N) {gradF : Vec 2 → Vec 2} {ε : ℝ} (hε : 0 ≤ ε) {x : Vec 2} :
    IsEpsKKTLinf (box2DDomain N (le_of_lt hN)) gradF ε x ↔
      (0 ≤ x 0 ∧ x 0 ≤ N ∧ 0 ≤ x 1 ∧ x 1 ≤ N) ∧ (x 0 ≠ 0 → gradF x 0 ≤ ε) ∧
      (x 0 ≠ N → -gradF x 0 ≤ ε) ∧ (x 1 ≠ 0 → gradF x 1 ≤ ε) ∧ (x 1 ≠ N → -gradF x 1 ≤ ε) := by
  have hzero : ∀ (μ : Vec 4) (hs : ∀ i : Fin 4, μ i * (dot ((box2DDomain N (le_of_lt hN)).A i) x -
      (box2DDomain N (le_of_lt hN)).b i) = 0),
      (x 0 ≠ 0 → μ 0 = 0) ∧ (x 0 ≠ N → μ 2 = 0) ∧ (x 1 ≠ 0 → μ 1 = 0) ∧ (x 1 ≠ N → μ 3 = 0) := fun μ hs =>
    let mk (i : Fin 4) (u v : ℝ) (h : μ i * (u - v) = 0) (hne : u ≠ v) :=
      (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
    ⟨fun h => mk 0 _ _ (by simpa [box2DDomain, dot, Fin.sum_univ_two] using hs 0) h,
     fun h => mk 2 _ _ (by simpa [box2DDomain, dot, Fin.sum_univ_two] using hs 2) h,
     fun h => mk 1 _ _ (by simpa [box2DDomain, dot, Fin.sum_univ_two] using hs 1) h,
     fun h => mk 3 _ _ (by simpa [box2DDomain, dot, Fin.sum_univ_two] using hs 3) h⟩
  constructor
  · rintro ⟨hxmem, μ, hμ0, hslack, hlinf⟩; rw [box2DDomain_mem_iff] at hxmem
    obtain ⟨hz0, hz2, hz1, hz3⟩ := hzero μ hslack; have hb0 := abs_le.mp (hlinf 0); have hb1 := abs_le.mp (hlinf 1)
    simp only [transposeMul, box2DDomain, Fin.sum_univ_four] at hb0 hb1
    exact ⟨hxmem, fun h => by have := hz0 h; linarith [hμ0 2], fun h => by have := hz2 h; linarith [hμ0 0],
      fun h => by have := hz1 h; linarith [hμ0 3], fun h => by have := hz3 h; linarith [hμ0 1]⟩
  · rintro ⟨hxmem, hgx0, hgxN, hgy0, hgyN⟩; classical
    let μ : Vec 4 := fun i => match i with
      | 0 => if x 0 = 0 then Max.max (gradF x 0) 0 else 0 | 1 => if x 1 = 0 then Max.max (gradF x 1) 0 else 0
      | 2 => if x 0 = N then Max.max (-gradF x 0) 0 else 0 | 3 => if x 1 = N then Max.max (-gradF x 1) 0 else 0
    refine ⟨box2DDomain_mem_iff.mpr hxmem, μ, ?_, ?_, fun j => ?_⟩
    · intro i; fin_cases i <;> dsimp [μ] <;> split_ifs <;> simp
    · intro i; fin_cases i <;> dsimp [μ] <;> split_ifs with hc <;> simp [box2DDomain, dot, Fin.sum_univ_two, hc]
    · rcases j with ⟨jv, hj⟩; match jv with
      | 0 =>
        dsimp only; rw [show gradF x ⟨0, hj⟩ + transposeMul (box2DDomain N (le_of_lt hN)).A μ ⟨0, hj⟩ =
          gradF x 0 - μ 0 + μ 2 by
          simp only [transposeMul, box2DDomain, Fin.sum_univ_four]; change gradF x 0 + _ = _; ring]
        exact box2D_coord_multiplier_bound (gradF x 0) ε (x 0 = 0) (x 0 = N) hε hgx0 hgxN (fun ⟨h0, hN0⟩ => by linarith)
      | 1 =>
        dsimp only; rw [show gradF x ⟨1, hj⟩ + transposeMul (box2DDomain N (le_of_lt hN)).A μ ⟨1, hj⟩ =
          gradF x 1 - μ 1 + μ 3 by
          simp only [transposeMul, box2DDomain, Fin.sum_univ_four]; change gradF x 1 + _ = _; ring]
        exact box2D_coord_multiplier_bound (gradF x 1) ε (x 1 = 0) (x 1 = N) hε hgy0 hgyN (fun ⟨h1, hN1⟩ => by linarith)
/-- Standard `KKT` violation witnesses (FGHS Definition 6): non-Lipschitzness of `f` or
`gradF`, or a violation of the `(L/2)` Taylor gradient bound. -/
def IsKKTViolation {m n : Nat} (D : PolytopeDomain m n) (f : Vec n → ℝ)
    (gradF : Vec n → Vec n) (L : ℝ) (x y : Vec n) : Prop :=
  D.mem x ∧ D.mem y ∧
    (|f x - f y| > L * l2Dist x y ∨
      l2Dist (gradF x) (gradF y) > L * l2Dist x y ∨
      f y - f x - dot (gradF x) (fun i => y i - x i) > (L / 2) * sqNorm (fun i => y i - x i))

/-- Syntactic `KKT` search problem instance (FGHS Definition 6). -/
structure KKTInstance (m n : Nat) where
  eps : ℝ -- Precision parameter `ε > 0`.
  eps_pos : 0 < eps -- Proof that `0 < eps`.
  lip : ℝ -- Purported Lipschitz bound `L > 0`.
  lip_pos : 0 < lip -- Proof that `0 < lip`.
  domain : PolytopeDomain m n -- Bounded polytope domain `D`.
  f : Vec n → ℝ -- Objective function `f`.
  gradF : Vec n → Vec n -- Purported gradient `∇f`.
/-- Total solution predicate for `KKT`: either an `ε`-KKT point `x ∈ D` or a violation pair
`(x, y) ∈ D²` witnessing non-Lipschitzness or gradient mismatch. -/
def KKTInstance.IsSolution {m n : Nat} (I : KKTInstance m n) (w : Vec n ⊕ (Vec n × Vec n)) : Prop :=
  match w with
  | Sum.inl x => IsEpsKKTL2 I.domain I.gradF I.eps x | Sum.inr ⟨x, y⟩ => IsKKTViolation I.domain I.f I.gradF I.lip x y
/-- A promise-valid `KKTInstance` admits zero violation solutions: `f` and `gradF` are
globally `L`-Lipschitz and satisfy the `(L/2)` Taylor inequality on `D`. -/
def KKTInstance.SatisfiesPromise {m n : Nat} (I : KKTInstance m n) : Prop :=
  ∀ x y : Vec n, I.domain.mem x → I.domain.mem y →
    |I.f x - I.f y| ≤ I.lip * l2Dist x y ∧
    l2Dist (I.gradF x) (I.gradF y) ≤ I.lip * l2Dist x y ∧
    I.f y - I.f x - dot (I.gradF x) (fun i => y i - x i) ≤ (I.lip / 2) * sqNorm (fun i => y i - x i)
/-- Under `SatisfiesPromise`, no pair `(x, y)` is a violation, so every `KKT` solution is a
genuine `ε`-KKT point (FGHS Section 4.4 / Theorem 4.1 promise preservation). -/
theorem KKTInstance.promise_no_violation {m n : Nat} {I : KKTInstance m n} (hp : I.SatisfiesPromise) {x y : Vec n} :
    ¬ IsKKTViolation I.domain I.f I.gradF I.lip x y := by
  rintro ⟨hx, hy, h | h | h⟩
  · exact absurd h (not_lt.mpr (hp x y hx hy).1)
  · exact absurd h (not_lt.mpr (hp x y hx hy).2.1)
  · exact absurd h (not_lt.mpr (hp x y hx hy).2.2)
/-- Domain rescaling `f̂(x) = (1/N) * f(N * x)` and `∇f̂(x) = ∇f(N * x)` maps `[0, 1]²`
`ε`-KKT points back to `[0, N]²` `ε`-KKT points (FGHS §4.4). -/
theorem rescale_box2D_epsKKT_L2 {N : ℝ} (hN : 0 < N) {gradF : Vec 2 → Vec 2} {ε : ℝ} {x : Vec 2}
    (hx : IsEpsKKTL2 (box2DDomain 1 (by norm_num)) (fun u => gradF (fun i => N * u i)) ε x) :
    IsEpsKKTL2 (box2DDomain N (le_of_lt hN)) gradF ε (fun i => N * x i) := by
  rcases hx with ⟨hx1, μ, hμ0, hslack, hnorm⟩; rw [box2DDomain_mem_iff] at hx1
  refine ⟨box2DDomain_mem_iff.mpr ⟨mul_nonneg (le_of_lt hN) hx1.1, by nlinarith,
    mul_nonneg (le_of_lt hN) hx1.2.2.1, by nlinarith⟩, μ, hμ0, fun i => ?_, hnorm⟩
  have hsub : dot ((box2DDomain N (le_of_lt hN)).A i) (fun j => N * x j) -
      (box2DDomain N (le_of_lt hN)).b i =
      N * (dot ((box2DDomain 1 (by norm_num)).A i) x - (box2DDomain 1 (by norm_num)).b i) := by
    fin_cases i <;> simp [box2DDomain, dot, Fin.sum_univ_two] <;> ring
  rw [hsub, ← mul_assoc, mul_comm (μ i) N, mul_assoc, hslack i, mul_zero]
/-- For `1 ≤ N`, rescaling `f̂(x) = (1/N) * f(N * x)` preserves `SatisfiesPromise` with Lipschitz
constant `N * L` on `[0, 1]²` (FGHS §4.4). -/
theorem rescale_box2D_promise {N L : ℝ} (hN1 : 1 ≤ N) (hL : 0 ≤ L) {f : Vec 2 → ℝ} {gradF : Vec 2 → Vec 2} (hprom :
      ∀ u v : Vec 2, (box2DDomain N (by linarith)).mem u → (box2DDomain N (by linarith)).mem v →
        |f u - f v| ≤ L * l2Dist u v ∧
        l2Dist (gradF u) (gradF v) ≤ L * l2Dist u v ∧
        f v - f u - dot (gradF u) (fun i => v i - u i) ≤ (L / 2) * sqNorm (fun i => v i - u i)) :
    ∀ x y : Vec 2, (box2DDomain 1 (by norm_num)).mem x → (box2DDomain 1 (by norm_num)).mem y →
      |(1 / N) * f (fun i => N * x i) - (1 / N) * f (fun i => N * y i)| ≤ (N * L) * l2Dist x y ∧
      l2Dist (gradF (fun i => N * x i)) (gradF (fun i => N * y i)) ≤ (N * L) * l2Dist x y ∧
      (1 / N) * f (fun i => N * y i) - (1 / N) * f (fun i => N * x i) -
        dot (gradF (fun i => N * x i)) (fun i => y i - x i) ≤
        ((N * L) / 2) * sqNorm (fun i => y i - x i) := by
  have hN : 0 < N := (by linarith); intro x y hx hy; rw [box2DDomain_mem_iff] at hx hy
  let xN : Vec 2 := fun i => N * x i; let yN : Vec 2 := fun i => N * y i
  have hxN : (box2DDomain N (by linarith)).mem xN := box2DDomain_mem_iff.mpr
    ⟨mul_nonneg (by linarith) hx.1, by nlinarith, mul_nonneg (by linarith) hx.2.2.1, by nlinarith⟩
  have hyN : (box2DDomain N (by linarith)).mem yN := box2DDomain_mem_iff.mpr
    ⟨mul_nonneg (by linarith) hy.1, by nlinarith, mul_nonneg (by linarith) hy.2.2.1, by nlinarith⟩
  obtain ⟨hf, hg, ht⟩ := hprom xN yN hxN hyN
  have hsq : sqNorm (fun i => xN i - yN i) = N ^ 2 * sqNorm (fun i => x i - y i) := by
    simp only [sqNorm, xN, yN, Fin.sum_univ_two]; ring
  have hsq2 : sqNorm (fun i => yN i - xN i) = N ^ 2 * sqNorm (fun i => y i - x i) := by
    simp only [sqNorm, xN, yN, Fin.sum_univ_two]; ring
  have hdist : l2Dist xN yN = N * l2Dist x y := by
    simp only [l2Dist, l2Norm, hsq]; rw [Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq (le_of_lt hN)]
  have hdot : dot (gradF xN) (fun i => yN i - xN i) = N * dot (gradF xN) (fun i => y i - x i) := by
    simp only [dot, xN, yN, Fin.sum_univ_two]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hN)]
    have hinv := mul_le_mul_of_nonneg_left (by rwa [← hdist] : |f xN - f yN| ≤ L * (N * l2Dist x y))
      (one_div_nonneg.mpr (le_of_lt hN))
    rw [show (1 / N) * (L * (N * l2Dist x y)) = L * l2Dist x y by field_simp [ne_of_gt hN]] at hinv
    have hLd : 0 ≤ L * l2Dist x y := mul_nonneg hL (l2Dist_nonneg x y); nlinarith
  · rw [hdist] at hg; linarith [show L * (N * l2Dist x y) = (N * L) * l2Dist x y by ring]
  · rw [hsq2, hdot] at ht; have hsc := mul_le_mul_of_nonneg_left ht (one_div_nonneg.mpr (le_of_lt hN))
    rw [show (1 / N) * (f yN - f xN - N * dot (gradF xN) (fun i => y i - x i)) =
          (1 / N) * f yN - (1 / N) * f xN - dot (gradF xN) (fun i => y i - x i) by field_simp [ne_of_gt hN],
        show (1 / N) * ((L / 2) * (N ^ 2 * sqNorm (fun i => y i - x i))) =
          ((N * L) / 2) * sqNorm (fun i => y i - x i) by field_simp [ne_of_gt hN]] at hsc; exact hsc

/-! ## Section 3: Bicubic Hermite Interpolation, `C¹` Seam Glue, and `L = 2^18 * N` Bound -/

/-- Corner value and partial-derivative data on `[0, 1]²` for bicubic Hermite interpolation
(FGHS §4.2, Eq. (4)). -/
structure CornerData where
  f00 : ℝ -- Function value `f(0, 0)`.
  f01 : ℝ -- Function value `f(0, 1)`.
  f10 : ℝ -- Function value `f(1, 0)`.
  f11 : ℝ -- Function value `f(1, 1)`.
  fy00 : ℝ -- Partial derivative `fᵧ(0, 0)`.
  fy01 : ℝ -- Partial derivative `fᵧ(0, 1)`.
  fy10 : ℝ -- Partial derivative `fᵧ(1, 0)`.
  fy11 : ℝ -- Partial derivative `fᵧ(1, 1)`.
  fx00 : ℝ -- Partial derivative `fₓ(0, 0)`.
  fx01 : ℝ -- Partial derivative `fₓ(0, 1)`.
  fx10 : ℝ -- Partial derivative `fₓ(1, 0)`.
  fx11 : ℝ -- Partial derivative `fₓ(1, 1)`.
  fxy00 : ℝ -- Mixed derivative `fₓᵧ(0, 0)`.
  fxy01 : ℝ -- Mixed derivative `fₓᵧ(0, 1)`.
  fxy10 : ℝ -- Mixed derivative `fₓᵧ(1, 0)`.
  fxy11 : ℝ -- Mixed derivative `fₓᵧ(1, 1)`.
/-- Cubic Hermite blending polynomial `h₁(t) = t²(3 - 2t)` mapping `[0, 1]` onto `[0, 1]`. -/
def hermiteH (t : ℝ) : ℝ := t ^ 2 * (3 - 2 * t)
/-- Cubic Hermite basis `h00(t) = 1 - 3t² + 2t³`. -/
def h00 (t : ℝ) : ℝ := 1 - 3 * t ^ 2 + 2 * t ^ 3
/-- Cubic Hermite basis `h01(t) = 3t² - 2t³ = hermiteH t`. -/
def h01 (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3
/-- Cubic Hermite basis `h10(t) = t - 2t² + t³`. -/
def h10 (t : ℝ) : ℝ := t - 2 * t ^ 2 + t ^ 3
/-- Cubic Hermite basis `h11(t) = -t² + t³`. -/
def h11 (t : ℝ) : ℝ := -t ^ 2 + t ^ 3
/-- Derivative of `h00`: `-6 t (1 - t)`. -/
def dh00 (t : ℝ) : ℝ := -6 * t * (1 - t)
/-- Derivative of `h01`: `6 t (1 - t)`. -/
def dh01 (t : ℝ) : ℝ := 6 * t * (1 - t)
/-- Derivative of `h10`: `(1 - t)(1 - 3t)`. -/
def dh10 (t : ℝ) : ℝ := (1 - t) * (1 - 3 * t)
/-- Derivative of `h11`: `-t (2 - 3t)`. -/
def dh11 (t : ℝ) : ℝ := -t * (2 - 3 * t)
/-- Identity connecting `h01` and `hermiteH`. -/
theorem h01_eq_hermiteH (t : ℝ) : h01 t = hermiteH t := by simp only [h01, hermiteH]; ring
/-- Identity connecting `h00` and `1 - hermiteH`. -/
theorem h00_eq_one_sub_hermiteH (t : ℝ) : h00 t = 1 - hermiteH t := by simp only [h00, hermiteH]; ring
/-- Elementary bounds `hermiteH t ∈ [0, 1]` for `t ∈ [0, 1]`. -/
theorem hermiteH_mem_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ hermiteH t ∧ hermiteH t ≤ 1 := by
  simp only [hermiteH]; exact ⟨mul_nonneg (sq_nonneg t) (by linarith),
    by nlinarith [mul_nonneg (sq_nonneg (1 - t)) (by linarith : 0 ≤ 1 + 2 * t)]⟩
/-- Lower bound `hermiteH t ≥ 2 / 3` for `t ∈ [2 / 3, 1]`. -/
theorem hermiteH_ge_two_thirds {t : ℝ} (ht0 : 2 / 3 ≤ t) (ht1 : t ≤ 1) : 2 / 3 ≤ hermiteH t := by
  simp only [hermiteH]; have : t ^ 2 * (3 - 2 * t) = 1 - (1 - t) ^ 2 * (1 + 2 * t) := by ring
  nlinarith [show (1 - t) ^ 2 ≤ (1 / 3) ^ 2 by nlinarith]
/-- Lower bound `hermiteH t ≥ 1 / 2` for `t ∈ [1 / 2, 1]`. -/
theorem hermiteH_ge_half {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) : 1 / 2 ≤ hermiteH t := by
  simp only [hermiteH]; nlinarith [show 0 ≤ 2 * t * (1 - t) + 1 by nlinarith]
/-- Upper bound `hermiteH t ≤ 1 / 3` for `t ∈ [0, 1 / 3]`. -/
theorem hermiteH_le_one_third {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) : hermiteH t ≤ 1 / 3 := by
  simp only [hermiteH]; nlinarith [show t ^ 2 ≤ (1 / 3) ^ 2 by nlinarith]
/-- Upper bound `1 - hermiteH t ≤ 3 / 4` for `t ∈ [1 / 2, 1]`. -/
theorem one_sub_hermiteH_le_three_quarters {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    1 - hermiteH t ≤ 3 / 4 := by linarith [hermiteH_ge_half ht0 ht1]
/-- Derivative of `h00`. -/
theorem hasDerivAt_h00 (t : ℝ) : HasDerivAt h00 (dh00 t) t := by
  unfold h00 dh00; convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 3)).add
    ((hasDerivAt_pow 3 t).const_mul 2)) using 1; ring
/-- Derivative of `h01`. -/
theorem hasDerivAt_h01 (t : ℝ) : HasDerivAt h01 (dh01 t) t := by
  unfold h01 dh01; convert (((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)) using 1; ring
/-- Derivative of `h10`. -/
theorem hasDerivAt_h10 (t : ℝ) : HasDerivAt h10 (dh10 t) t := by
  unfold h10 dh10; convert (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).const_mul 2)).add (hasDerivAt_pow 3 t)) using 1
  funext s; simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring
/-- Derivative of `h11`. -/
theorem hasDerivAt_h11 (t : ℝ) : HasDerivAt h11 (dh11 t) t := by
  unfold h11 dh11; convert (((hasDerivAt_pow 2 t).neg).add (hasDerivAt_pow 3 t)) using 1; ring
/-- Hermite `4×4` transformation matrix `M` from FGHS Eq. (4). -/
def hermiteM : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0 | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 0
  | 2, 0 => -3 | 2, 1 => 3 | 2, 2 => -2 | 2, 3 => -1 | 3, 0 => 2 | 3, 1 => -2 | 3, 2 => 1 | 3, 3 => 1
/-- Corner matrix `F(c)` from FGHS Eq. (4). -/
def cornerMatrix (c : CornerData) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => c.f00 | 0, 1 => c.f01 | 0, 2 => c.fy00 | 0, 3 => c.fy01
  | 1, 0 => c.f10 | 1, 1 => c.f11 | 1, 2 => c.fy10 | 1, 3 => c.fy11
  | 2, 0 => c.fx00 | 2, 1 => c.fx01 | 2, 2 => c.fxy00 | 2, 3 => c.fxy01
  | 3, 0 => c.fx10 | 3, 1 => c.fx11 | 3, 2 => c.fxy10 | 3, 3 => c.fxy11
/-- Bicubic polynomial coefficient matrix `A = M · F · Mᵀ` (FGHS Eq. (4)). -/
def bicubicCoeff (c : CornerData) (i j : Fin 4) : ℝ :=
  ∑ k : Fin 4, ∑ l : Fin 4, hermiteM i k * cornerMatrix c k l * hermiteM j l
/-- Bicubic polynomial evaluation `∑ i j, a_{ij} x^i y^j` (FGHS Eq. (3)). -/
def bicubicEval (c : CornerData) (x y : ℝ) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, bicubicCoeff c i j * x ^ i.val * y ^ j.val
/-- Partial `x`-derivative of `bicubicEval` (FGHS Eq. (5)). -/
def bicubicDx (c : CornerData) (x y : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i.val = 0 then 0 else (i.val : ℝ) * bicubicCoeff c i j * x ^ (i.val - 1) * y ^ j.val
/-- Partial `y`-derivative of `bicubicEval` (FGHS Eq. (5)). -/
def bicubicDy (c : CornerData) (x y : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, if j.val = 0 then 0 else (j.val : ℝ) * bicubicCoeff c i j * x ^ i.val * y ^ (j.val - 1)
/-- Mixed partial derivative `∂ₓ∂ᵧ bicubicEval` for corner verification. -/
def bicubicDxy (c : CornerData) (x y : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    if i.val = 0 ∨ j.val = 0 then 0
    else (i.val : ℝ) * (j.val : ℝ) * bicubicCoeff c i j * x ^ (i.val - 1) * y ^ (j.val - 1)
private theorem fin4_val_two : (2 : Fin 4).val = 2 := rfl
private theorem fin4_val_three : (3 : Fin 4).val = 3 := rfl
/-- Separable Hermite tensor-product expansion of `bicubicEval`. -/
theorem bicubicEval_eq_hermite (c : CornerData) (x y : ℝ) : bicubicEval c x y =
      h00 x * (h00 y * c.f00 + h01 y * c.f01 + h10 y * c.fy00 + h11 y * c.fy01) +
      h01 x * (h00 y * c.f10 + h01 y * c.f11 + h10 y * c.fy10 + h11 y * c.fy11) +
      h10 x * (h00 y * c.fx00 + h01 y * c.fx01 + h10 y * c.fxy00 + h11 y * c.fxy01) +
      h11 x * (h00 y * c.fx10 + h01 y * c.fx11 + h10 y * c.fxy10 + h11 y * c.fxy11) := by
  simp only [bicubicEval, bicubicCoeff, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
    fin4_val_two, fin4_val_three, pow_zero, pow_one, hermiteM, cornerMatrix, h00, h01, h10, h11]; ring
/-- Separable Hermite tensor-product expansion of `bicubicDx`. -/
theorem bicubicDx_eq_hermite (c : CornerData) (x y : ℝ) : bicubicDx c x y =
      dh00 x * (h00 y * c.f00 + h01 y * c.f01 + h10 y * c.fy00 + h11 y * c.fy01) +
      dh01 x * (h00 y * c.f10 + h01 y * c.f11 + h10 y * c.fy10 + h11 y * c.fy11) +
      dh10 x * (h00 y * c.fx00 + h01 y * c.fx01 + h10 y * c.fxy00 + h11 y * c.fxy01) +
      dh11 x * (h00 y * c.fx10 + h01 y * c.fx11 + h10 y * c.fxy10 + h11 y * c.fxy11) := by
  simp only [bicubicDx, bicubicCoeff, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
    fin4_val_two, fin4_val_three, hermiteM, cornerMatrix, dh00, dh01, dh10, dh11, h00, h01, h10, h11]
  norm_num; ring
/-- Separable Hermite tensor-product expansion of `bicubicDy`. -/
theorem bicubicDy_eq_hermite (c : CornerData) (x y : ℝ) : bicubicDy c x y =
      h00 x * (dh00 y * c.f00 + dh01 y * c.f01 + dh10 y * c.fy00 + dh11 y * c.fy01) +
      h01 x * (dh00 y * c.f10 + dh01 y * c.f11 + dh10 y * c.fy10 + dh11 y * c.fy11) +
      h10 x * (dh00 y * c.fx00 + dh01 y * c.fx01 + dh10 y * c.fxy00 + dh11 y * c.fxy01) +
      h11 x * (dh00 y * c.fx10 + dh01 y * c.fx11 + dh10 y * c.fxy10 + dh11 y * c.fxy11) := by
  simp only [bicubicDy, bicubicCoeff, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
    fin4_val_two, fin4_val_three, hermiteM, cornerMatrix, dh00, dh01, dh10, dh11, h00, h01, h10, h11]
  norm_num; ring
/-- Separable Hermite tensor-product expansion of `bicubicDxy`. -/
theorem bicubicDxy_eq_hermite (c : CornerData) (x y : ℝ) : bicubicDxy c x y =
      dh00 x * (dh00 y * c.f00 + dh01 y * c.f01 + dh10 y * c.fy00 + dh11 y * c.fy01) +
      dh01 x * (dh00 y * c.f10 + dh01 y * c.f11 + dh10 y * c.fy10 + dh11 y * c.fy11) +
      dh10 x * (dh00 y * c.fx00 + dh01 y * c.fx01 + dh10 y * c.fxy00 + dh11 y * c.fxy01) +
      dh11 x * (dh00 y * c.fx10 + dh01 y * c.fx11 + dh10 y * c.fxy10 + dh11 y * c.fxy11) := by
  simp only [bicubicDxy, bicubicCoeff, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
    fin4_val_two, fin4_val_three, hermiteM, cornerMatrix, dh00, dh01, dh10, dh11]
  norm_num; ring
/-- `bicubicDx` is the exact Mathlib calculus derivative wrt `x`. -/
theorem bicubic_hasDerivAt_x (c : CornerData) (x y : ℝ) :
    HasDerivAt (fun t => bicubicEval c t y) (bicubicDx c x y) x := by
  have heq : (fun t => bicubicEval c t y) = (fun t =>
      h00 t * (h00 y * c.f00 + h01 y * c.f01 + h10 y * c.fy00 + h11 y * c.fy01) +
      h01 t * (h00 y * c.f10 + h01 y * c.f11 + h10 y * c.fy10 + h11 y * c.fy11) +
      h10 t * (h00 y * c.fx00 + h01 y * c.fx01 + h10 y * c.fxy00 + h11 y * c.fxy01) +
      h11 t * (h00 y * c.fx10 + h01 y * c.fx11 + h10 y * c.fxy10 + h11 y * c.fxy11)) :=
    funext (fun t => bicubicEval_eq_hermite c t y)
  rw [heq, bicubicDx_eq_hermite]; exact (((((hasDerivAt_h00 x).mul_const _).add ((hasDerivAt_h01 x).mul_const _)).add
    ((hasDerivAt_h10 x).mul_const _)).add ((hasDerivAt_h11 x).mul_const _))
/-- `bicubicDy` is the exact Mathlib calculus derivative wrt `y`. -/
theorem bicubic_hasDerivAt_y (c : CornerData) (x y : ℝ) :
    HasDerivAt (fun t => bicubicEval c x t) (bicubicDy c x y) y := by
  have heq : (fun t => bicubicEval c x t) = (fun t =>
      h00 x * (h00 t * c.f00 + h01 t * c.f01 + h10 t * c.fy00 + h11 t * c.fy01) +
      h01 x * (h00 t * c.f10 + h01 t * c.f11 + h10 t * c.fy10 + h11 t * c.fy11) +
      h10 x * (h00 t * c.fx00 + h01 t * c.fx01 + h10 t * c.fxy00 + h11 t * c.fxy01) +
      h11 x * (h00 t * c.fx10 + h01 t * c.fx11 + h10 t * c.fxy10 + h11 t * c.fxy11)) :=
    funext (fun t => bicubicEval_eq_hermite c x t)
  rw [heq, bicubicDy_eq_hermite]
  have hd : ∀ a b d e : ℝ, HasDerivAt
      (fun t => h00 t * a + h01 t * b + h10 t * d + h11 t * e)
      (dh00 y * a + dh01 y * b + dh10 y * d + dh11 y * e) y :=
    fun a b d e =>
      (((hasDerivAt_h00 y).mul_const a).add ((hasDerivAt_h01 y).mul_const b)).add
        ((hasDerivAt_h10 y).mul_const d) |>.add ((hasDerivAt_h11 y).mul_const e)
  exact ((((hd _ _ _ _).const_mul (h00 x)).add ((hd _ _ _ _).const_mul (h01 x))).add
    ((hd _ _ _ _).const_mul (h10 x))).add ((hd _ _ _ _).const_mul (h11 x))
/-- Directional derivative along any affine line `t ↦ (x₀ + t*dx, y₀ + t*dy)` inside a
bicubic polynomial square equals `bicubicDx * dx + bicubicDy * dy`. -/
theorem bicubic_line_hasDerivAt (c : CornerData) (x₀ dx y₀ dy t : ℝ) :
    HasDerivAt (fun s => bicubicEval c (x₀ + s * dx) (y₀ + s * dy))
      (bicubicDx c (x₀ + t * dx) (y₀ + t * dy) * dx +
       bicubicDy c (x₀ + t * dx) (y₀ + t * dy) * dy) t := by
  have heq : (fun s => bicubicEval c (x₀ + s * dx) (y₀ + s * dy)) = (fun s =>
      let px := x₀ + s * dx; let py := y₀ + s * dy
      h00 px * (h00 py * c.f00 + h01 py * c.f01 + h10 py * c.fy00 + h11 py * c.fy01) +
      h01 px * (h00 py * c.f10 + h01 py * c.f11 + h10 py * c.fy10 + h11 py * c.fy11) +
      h10 px * (h00 py * c.fx00 + h01 py * c.fx01 + h10 py * c.fxy00 + h11 py * c.fxy01) +
      h11 px * (h00 py * c.fx10 + h01 py * c.fx11 + h10 py * c.fxy10 + h11 py * c.fxy11)) :=
    funext fun s => bicubicEval_eq_hermite c (x₀ + s * dx) (y₀ + s * dy)
  rw [heq, bicubicDx_eq_hermite, bicubicDy_eq_hermite]; have hx : HasDerivAt (fun s => x₀ + s * dx) dx t := by
    have h0 := (hasDerivAt_const t x₀).add ((hasDerivAt_id t).mul_const dx); rwa [zero_add, one_mul] at h0
  have hy : HasDerivAt (fun s => y₀ + s * dy) dy t := by
    have h0 := (hasDerivAt_const t y₀).add ((hasDerivAt_id t).mul_const dy); rwa [zero_add, one_mul] at h0
  have hrow : ∀ a b d e : ℝ, HasDerivAt
      (fun s => h00 (y₀ + s * dy) * a + h01 (y₀ + s * dy) * b + h10 (y₀ + s * dy) * d + h11 (y₀ + s * dy) * e)
      ((dh00 (y₀ + t * dy) * a + dh01 (y₀ + t * dy) * b +
        dh10 (y₀ + t * dy) * d + dh11 (y₀ + t * dy) * e) * dy) t := fun a b d e =>
    (((((hasDerivAt_h00 _).comp t hy).mul_const a).add (((hasDerivAt_h01 _).comp t hy).mul_const b)).add
      (((hasDerivAt_h10 _).comp t hy).mul_const d)).add (((hasDerivAt_h11 _).comp t hy).mul_const e)
      |>.congr_deriv (by ring)
  exact ((((((hasDerivAt_h00 _).comp t hx).mul (hrow c.f00 c.f01 c.fy00 c.fy01)).add
    (((hasDerivAt_h01 _).comp t hx).mul (hrow c.f10 c.f11 c.fy10 c.fy11))).add
    (((hasDerivAt_h10 _).comp t hx).mul (hrow c.fx00 c.fx01 c.fxy00 c.fxy01))).add
    (((hasDerivAt_h11 _).comp t hx).mul (hrow c.fx10 c.fx11 c.fxy10 c.fxy11))).congr_deriv
      (by dsimp only [Function.comp_apply]; ring)
/-- Exact corner interpolation for `f`, `fₓ`, `fᵧ`, and `fₓᵧ` at all four corners of `[0, 1]²`. -/
theorem bicubic_corners_exact (c : CornerData) : (bicubicEval c 0 0 = c.f00 ∧ bicubicEval c 0 1 = c.f01 ∧
     bicubicEval c 1 0 = c.f10 ∧ bicubicEval c 1 1 = c.f11) ∧
    (bicubicDx c 0 0 = c.fx00 ∧ bicubicDx c 0 1 = c.fx01 ∧ bicubicDx c 1 0 = c.fx10 ∧ bicubicDx c 1 1 = c.fx11) ∧
    (bicubicDy c 0 0 = c.fy00 ∧ bicubicDy c 0 1 = c.fy01 ∧ bicubicDy c 1 0 = c.fy10 ∧ bicubicDy c 1 1 = c.fy11) ∧
    (bicubicDxy c 0 0 = c.fxy00 ∧ bicubicDxy c 0 1 = c.fxy01 ∧
     bicubicDxy c 1 0 = c.fxy10 ∧ bicubicDxy c 1 1 = c.fxy11) := by
  simp only [bicubicEval_eq_hermite, bicubicDx_eq_hermite, bicubicDy_eq_hermite, bicubicDxy_eq_hermite,
    h00, h01, h10, h11, dh00, dh01, dh10, dh11]
  refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩,
    ⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩
/-- Exact vertical `C¹` seam agreement along `x = 1` vs `x = 0` for all `y : ℝ` whenever two
adjacent squares share `(f, fx, fy, fxy)` along the shared vertical edge. -/
theorem bicubic_seam_vertical_C1 (cL cR : CornerData) (hf0 : cL.f10 = cR.f00) (hf1 : cL.f11 = cR.f01)
    (hfx0 : cL.fx10 = cR.fx00) (hfx1 : cL.fx11 = cR.fx01) (hfy0 : cL.fy10 = cR.fy00) (hfy1 : cL.fy11 = cR.fy01)
    (hfxy0 : cL.fxy10 = cR.fxy00) (hfxy1 : cL.fxy11 = cR.fxy01) (y : ℝ) :
    bicubicEval cL 1 y = bicubicEval cR 0 y ∧
    bicubicDx cL 1 y = bicubicDx cR 0 y ∧ bicubicDy cL 1 y = bicubicDy cR 0 y := by
  simp only [bicubicEval_eq_hermite, bicubicDx_eq_hermite, bicubicDy_eq_hermite,
    h00, h01, h10, h11, dh00, dh01, dh10, dh11]
  rw [hf0, hf1, hfx0, hfx1, hfy0, hfy1, hfxy0, hfxy1]; refine ⟨by ring, by ring, by ring⟩
/-- Exact horizontal `C¹` seam agreement along `y = 1` vs `y = 0` for all `x : ℝ` whenever two
adjacent squares share `(f, fx, fy, fxy)` along the shared horizontal edge. -/
theorem bicubic_seam_horizontal_C1 (cB cT : CornerData) (hf0 : cB.f01 = cT.f00) (hf1 : cB.f11 = cT.f10)
    (hfx0 : cB.fx01 = cT.fx00) (hfx1 : cB.fx11 = cT.fx10) (hfy0 : cB.fy01 = cT.fy00) (hfy1 : cB.fy11 = cT.fy10)
    (hfxy0 : cB.fxy01 = cT.fxy00) (hfxy1 : cB.fxy11 = cT.fxy10) (x : ℝ) :
    bicubicEval cB x 1 = bicubicEval cT x 0 ∧
    bicubicDx cB x 1 = bicubicDx cT x 0 ∧ bicubicDy cB x 1 = bicubicDy cT x 0 := by
  simp only [bicubicEval_eq_hermite, bicubicDx_eq_hermite, bicubicDy_eq_hermite,
    h00, h01, h10, h11, dh00, dh01, dh10, dh11]
  rw [hf0, hf1, hfx0, hfx1, hfy0, hfy1, hfxy0, hfxy1]; refine ⟨by ring, by ring, by ring⟩

/-- Four cardinal directions for `-∇f` at grid corners (FGHS §4.1.2). -/
inductive CardinalDir : Type where
  | R : CardinalDir -- Negative gradient points right (`+e₁`, so `fₓ = -1/2, fᵧ = 0`).
  | L : CardinalDir -- Negative gradient points left (`-e₁`, so `fₓ = +1/2, fᵧ = 0`).
  | U : CardinalDir -- Negative gradient points up (`+e₂`, so `fₓ = 0, fᵧ = -1/2`).
  | D : CardinalDir -- Negative gradient points down (`-e₂`, so `fₓ = 0, fᵧ = +1/2`).
  deriving DecidableEq, Repr
/-- Partial derivative `fₓ` assigned to a corner with direction `d` (`δ = 1 / 2`). -/
noncomputable def dirFx : CardinalDir → ℝ | .R => -(1 / 2) | .L => 1 / 2 | .U => 0 | .D => 0
/-- Partial derivative `fᵧ` assigned to a corner with direction `d` (`δ = 1 / 2`). -/
noncomputable def dirFy : CardinalDir → ℝ | .R => 0 | .L => 0 | .U => -(1 / 2) | .D => 1 / 2
/-- Magnitude bound `|dirFx d| ≤ 1/2` and `|dirFy d| ≤ 1/2`. -/
theorem abs_dir_le_half (d : CardinalDir) : |dirFx d| ≤ 1 / 2 ∧ |dirFy d| ≤ 1 / 2 := by
  cases d <;> norm_num [dirFx, dirFy]

/-- Grid specification on `{0, ..., N}²` (`1 ≤ N`): associates each grid vertex `(i, j)` with a
corner value and cardinal descent direction, uniformly bounded by `|val| ≤ 8 * N`. -/
structure GridSpec (N : Nat) where
  pos : 1 ≤ N -- Positive grid resolution `1 ≤ N`.
  val : Nat → Nat → ℝ -- Value at grid vertex `(i, j)`.
  dir : Nat → Nat → CardinalDir -- Steepest-descent direction at grid vertex `(i, j)`.
  val_bound : ∀ i j : Nat, i ≤ N → j ≤ N → |val i j| ≤ 8 * (N : ℝ) -- Uniform bound `|val i j| ≤ 8 * N`.
/-- Cell `CornerData` for small square `[ix, ix + 1] × [iy, iy + 1]` in a `GridSpec`, setting
all mixed partial derivatives `fₓᵧ = 0` (FGHS §4.2). -/
noncomputable def GridSpec.cell {N : Nat} (G : GridSpec N) (ix iy : Nat) : CornerData where
  f00 := G.val ix iy; f01 := G.val ix (iy + 1); f10 := G.val (ix + 1) iy; f11 := G.val (ix + 1) (iy + 1)
  fy00 := dirFy (G.dir ix iy); fy01 := dirFy (G.dir ix (iy + 1))
  fy10 := dirFy (G.dir (ix + 1) iy); fy11 := dirFy (G.dir (ix + 1) (iy + 1))
  fx00 := dirFx (G.dir ix iy); fx01 := dirFx (G.dir ix (iy + 1))
  fx10 := dirFx (G.dir (ix + 1) iy); fx11 := dirFx (G.dir (ix + 1) (iy + 1))
  fxy00 := 0; fxy01 := 0; fxy10 := 0; fxy11 := 0
/-- Vertical `C¹` seam agreement between adjacent cells `G.cell ix iy` and `G.cell (ix + 1) iy`. -/
theorem GridSpec.seam_x {N : Nat} (G : GridSpec N) (ix iy : Nat) (y : ℝ) :
    bicubicEval (G.cell ix iy) 1 y = bicubicEval (G.cell (ix + 1) iy) 0 y ∧
    bicubicDx (G.cell ix iy) 1 y = bicubicDx (G.cell (ix + 1) iy) 0 y ∧
    bicubicDy (G.cell ix iy) 1 y = bicubicDy (G.cell (ix + 1) iy) 0 y :=
  bicubic_seam_vertical_C1 (G.cell ix iy) (G.cell (ix + 1) iy) rfl rfl rfl rfl rfl rfl rfl rfl y
/-- Horizontal `C¹` seam agreement between adjacent cells `G.cell ix iy` and `G.cell ix (iy + 1)`. -/
theorem GridSpec.seam_y {N : Nat} (G : GridSpec N) (ix iy : Nat) (x : ℝ) :
    bicubicEval (G.cell ix iy) x 1 = bicubicEval (G.cell ix (iy + 1)) x 0 ∧
    bicubicDx (G.cell ix iy) x 1 = bicubicDx (G.cell ix (iy + 1)) x 0 ∧
    bicubicDy (G.cell ix iy) x 1 = bicubicDy (G.cell ix (iy + 1)) x 0 :=
  bicubic_seam_horizontal_C1 (G.cell ix iy) (G.cell ix (iy + 1)) rfl rfl rfl rfl rfl rfl rfl rfl x
/-- Clamp real coordinate `u ∈ ℝ` to canonical lower integer corner index `ix ∈ {0, ..., N - 1}`
for a grid of size `N ≥ 1`. -/
noncomputable def clampCellIdx (N : Nat) (u : ℝ) : Nat :=
  if u ≤ 0 then 0 else if (N : ℝ) ≤ u then N - 1 else min (Int.toNat (Int.floor u)) (N - 1)
/-- For any `0 ≤ u ≤ N` (`1 ≤ N`), `clampCellIdx N u` places `u` inside `[ix, ix + 1]` and
`ix ≤ N - 1`. -/
theorem clampCellIdx_spec {N : Nat} (hN : 1 ≤ N) {u : ℝ} (hu0 : 0 ≤ u) (huN : u ≤ N) :
    let ix := clampCellIdx N u; ix ≤ N - 1 ∧ (ix : ℝ) ≤ u ∧ u ≤ (ix : ℝ) + 1 := by
  dsimp only [clampCellIdx]; split_ifs with h1 h2
  · have hu0eq : u = 0 := le_antisymm h1 hu0; subst hu0eq; exact ⟨Nat.zero_le _, by simp, by simp⟩
  · have huNeq : u = N := le_antisymm huN h2; subst huNeq
    exact ⟨le_rfl, by rw [Nat.cast_sub hN]; norm_num, by rw [Nat.cast_sub hN]; norm_num⟩
  · push Not at h1 h2; have hfl_nn : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
    have hnat_lt : Int.toNat (Int.floor u) < N := by
      have : Int.floor u < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h2); omega
    rw [min_eq_left (by omega)]; have hcast : ((Int.toNat (Int.floor u) : Nat) : ℝ) = (Int.floor u : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl_nn
    exact ⟨by omega, by linarith [Int.floor_le u], by linarith [Int.lt_floor_add_one u]⟩
/-- Global piecewise bicubic objective on `ℝ²` associated with `G : GridSpec N`. -/
noncomputable def GridSpec.eval {N : Nat} (G : GridSpec N) (z : Vec 2) : ℝ :=
  let ix := clampCellIdx N (z 0); let iy := clampCellIdx N (z 1)
  bicubicEval (G.cell ix iy) (z 0 - (ix : ℝ)) (z 1 - (iy : ℝ))
/-- Global piecewise bicubic gradient on `ℝ²` associated with `G : GridSpec N`. -/
noncomputable def GridSpec.grad {N : Nat} (G : GridSpec N) (z : Vec 2) : Vec 2 :=
  let ix := clampCellIdx N (z 0); let iy := clampCellIdx N (z 1)
  fun | 0 => bicubicDx (G.cell ix iy) (z 0 - ix) (z 1 - iy) | 1 => bicubicDy (G.cell ix iy) (z 0 - ix) (z 1 - iy)
private theorem cell_idx_trichotomy (a b : Nat) (x : ℝ)
    (ha0 : (a : ℝ) ≤ x) (ha1 : x ≤ (a : ℝ) + 1) (hb0 : (b : ℝ) ≤ x) (hb1 : x ≤ (b : ℝ) + 1) :
    b = a ∨ (b = a + 1 ∧ x = (a : ℝ) + 1) ∨ (a = b + 1 ∧ x = (b : ℝ) + 1) := by
  have hab : a ≤ b + 1 := by exact_mod_cast (by linarith : (a : ℝ) ≤ (b : ℝ) + 1)
  have hba : b ≤ a + 1 := by exact_mod_cast (by linarith : (b : ℝ) ≤ (a : ℝ) + 1)
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have hb_eq : b = a + 1 := (by omega); have hR : (b : ℝ) = (a : ℝ) + 1 := by exact_mod_cast hb_eq
    exact Or.inr <| Or.inl ⟨hb_eq, by linarith⟩
  · exact Or.inl heq.symm
  · have ha_eq : a = b + 1 := (by omega); have hR : (a : ℝ) = (b : ℝ) + 1 := by exact_mod_cast ha_eq
    exact Or.inr <| Or.inr ⟨ha_eq, by linarith⟩
/-- Inside ANY valid cell `[ix, ix+1] × [iy, iy+1]` (`ix + 1 ≤ N, iy + 1 ≤ N`), `G.eval` and
`G.grad` agree identically with `G.cell ix iy` (including across shared seams). -/
theorem GridSpec.cell_agreement {N : Nat} (G : GridSpec N) {ix iy : Nat} (hix : ix + 1 ≤ N) (hiy : iy + 1 ≤ N) {x y : ℝ}
    (hx0 : (ix : ℝ) ≤ x) (hx1 : x ≤ (ix : ℝ) + 1) (hy0 : (iy : ℝ) ≤ y) (hy1 : y ≤ (iy : ℝ) + 1) :
    let z : Vec 2 := fun j => if j = 0 then x else y
    G.eval z = bicubicEval (G.cell ix iy) (x - ix) (y - iy) ∧ G.grad z 0 = bicubicDx (G.cell ix iy) (x - ix) (y - iy) ∧
    G.grad z 1 = bicubicDy (G.cell ix iy) (x - ix) (y - iy) := by
  intro z; obtain ⟨_, hcx0, hcx1⟩ :=
    clampCellIdx_spec G.pos (le_trans (Nat.cast_nonneg _) hx0) (le_trans hx1 (by exact_mod_cast hix))
  obtain ⟨_, hcy0, hcy1⟩ :=
    clampCellIdx_spec G.pos (le_trans (Nat.cast_nonneg _) hy0) (le_trans hy1 (by exact_mod_cast hiy))
  let ix' := clampCellIdx N x; let iy' := clampCellIdx N y; have hstepX : ∀ k : Nat, ∀ yy : ℝ,
      bicubicEval (G.cell ix' k) (x - ix') yy = bicubicEval (G.cell ix k) (x - ix) yy ∧
      bicubicDx (G.cell ix' k) (x - ix') yy = bicubicDx (G.cell ix k) (x - ix) yy ∧
      bicubicDy (G.cell ix' k) (x - ix') yy = bicubicDy (G.cell ix k) (x - ix) yy := fun k yy => by
    rcases cell_idx_trichotomy ix ix' x hx0 hx1 hcx0 hcx1 with rfl | ⟨hb, hxb⟩ | ⟨ha, hxa⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rw [hb, hxb]; simp only [Nat.cast_add, Nat.cast_one, show (ix : ℝ) + 1 - ((ix : ℝ) + 1) = 0 by ring,
        show (ix : ℝ) + 1 - ix = 1 by ring]
      obtain ⟨e1, e2, e3⟩ := G.seam_x ix k yy; exact ⟨e1.symm, e2.symm, e3.symm⟩
    · rw [ha, hxa]; simp only [Nat.cast_add, Nat.cast_one, show (ix' : ℝ) + 1 - ix' = 1 by ring,
        show (ix' : ℝ) + 1 - ((ix' : ℝ) + 1) = 0 by ring]
      exact G.seam_x ix' k yy
  have hstepY : ∀ k : Nat,
      bicubicEval (G.cell k iy') (x - k) (y - iy') = bicubicEval (G.cell k iy) (x - k) (y - iy) ∧
      bicubicDx (G.cell k iy') (x - k) (y - iy') = bicubicDx (G.cell k iy) (x - k) (y - iy) ∧
      bicubicDy (G.cell k iy') (x - k) (y - iy') = bicubicDy (G.cell k iy) (x - k) (y - iy) := fun k => by
    rcases cell_idx_trichotomy iy iy' y hy0 hy1 hcy0 hcy1 with rfl | ⟨hb, hyb⟩ | ⟨ha, hya⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rw [hb, hyb]; simp only [Nat.cast_add, Nat.cast_one, show (iy : ℝ) + 1 - ((iy : ℝ) + 1) = 0 by ring,
        show (iy : ℝ) + 1 - iy = 1 by ring]
      obtain ⟨e1, e2, e3⟩ := G.seam_y k iy (x - k); exact ⟨e1.symm, e2.symm, e3.symm⟩
    · rw [ha, hya]; simp only [Nat.cast_add, Nat.cast_one, show (iy' : ℝ) + 1 - iy' = 1 by ring,
        show (iy' : ℝ) + 1 - ((iy' : ℝ) + 1) = 0 by ring]
      exact G.seam_y k iy' (x - k)
  obtain ⟨hxE, hxDx, hxDy⟩ := hstepX iy' (y - iy'); obtain ⟨hyE, hyDx, hyDy⟩ := hstepY ix
  exact ⟨hxE.trans hyE, hxDx.trans hyDx, hxDy.trans hyDy⟩
/-- Coefficient bound inside any valid grid cell `G.cell ix iy`: `|bicubicCoeff| ≤ 2^8 * N`. -/
theorem GridSpec.cell_coeff_bound {N : Nat} (G : GridSpec N) {ix iy : Nat}
    (hix : ix + 1 ≤ N) (hiy : iy + 1 ≤ N) (i j : Fin 4) :
    |bicubicCoeff (G.cell ix iy) i j| ≤ 2 ^ 10 * (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast G.pos
  have hC : ∀ k l : Fin 4, |cornerMatrix (G.cell ix iy) k l| ≤ 8 * (N : ℝ) := fun k l => by
    fin_cases k <;> fin_cases l <;> dsimp [cornerMatrix, GridSpec.cell] <;> first
    | exact G.val_bound _ _ (by omega) (by omega)
    | exact le_trans (abs_dir_le_half _).1 (by linarith) | exact le_trans (abs_dir_le_half _).2 (by linarith)
    | (rw [abs_zero]; positivity)
  have hsum : |bicubicCoeff (G.cell ix iy) i j| ≤
      ∑ k : Fin 4, ∑ l : Fin 4, |hermiteM i k| * |cornerMatrix (G.cell ix iy) k l| * |hermiteM j l| := by
    unfold bicubicCoeff; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => by rw [abs_mul, abs_mul]))
  have hrow : ∀ r : Fin 4, ∑ c : Fin 4, |hermiteM r c| ≤ 9 := fun r => by
    fin_cases r <;> norm_num [Fin.sum_univ_four, hermiteM]
  have h1 : (∑ k : Fin 4, ∑ l : Fin 4, |hermiteM i k| * |cornerMatrix (G.cell ix iy) k l| * |hermiteM j l|) ≤
      ∑ k : Fin 4, ∑ l : Fin 4, |hermiteM i k| * (8 * (N : ℝ)) * |hermiteM j l| :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC k l) (abs_nonneg _)) (abs_nonneg _)
  have h2 : (∑ k : Fin 4, ∑ l : Fin 4, |hermiteM i k| * (8 * (N : ℝ)) * |hermiteM j l|) =
      (8 * (N : ℝ)) * (∑ k : Fin 4, |hermiteM i k|) * (∑ l : Fin 4, |hermiteM j l|) := by
    simp only [Fin.sum_univ_four]; ring
  have hbound : (8 * (N : ℝ)) * (∑ k : Fin 4, |hermiteM i k|) * (∑ l : Fin 4, |hermiteM j l|) ≤ 8 * (N : ℝ) * 9 * 9 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (hrow i) (by linarith : 0 ≤ 8 * (N : ℝ))) (hrow j)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)).trans_eq (by ring)
  linarith [hsum, h1, h2, hbound]
private theorem monomial_diff_bound (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (k : Fin 4) :
    |a ^ k.val - b ^ k.val| ≤ 3 * |a - b| := by
  fin_cases k
  · simp
  · simp; nlinarith [abs_nonneg (a - b)]
  · change |a ^ 2 - b ^ 2| ≤ 3 * |a - b|; rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  · change |a ^ 3 - b ^ 3| ≤ 3 * |a - b|; rw [show a ^ 3 - b ^ 3 = (a ^ 2 + a * b + b ^ 2) * (a - b) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (abs_nonneg _)
private def CornerData.transpose (c : CornerData) : CornerData where
  f00 := c.f00; f01 := c.f10; f10 := c.f01; f11 := c.f11; fy00 := c.fx00; fy01 := c.fx10; fy10 := c.fx01; fy11 := c.fx11
  fx00 := c.fy00; fx01 := c.fy10; fx10 := c.fy01; fx11 := c.fy11
  fxy00 := c.fxy00; fxy01 := c.fxy10; fxy10 := c.fxy01; fxy11 := c.fxy11
private theorem bicubicDy_eq_transpose_dx (c : CornerData) (x y : ℝ) : bicubicDy c x y = bicubicDx c.transpose y x := by
  simp only [bicubicDy_eq_hermite, bicubicDx_eq_hermite, CornerData.transpose]; ring
private theorem bicubicCoeff_transpose (c : CornerData) (i j : Fin 4) :
    bicubicCoeff c.transpose i j = bicubicCoeff c j i := by
  simp only [bicubicCoeff, Fin.sum_univ_four, hermiteM, cornerMatrix, CornerData.transpose]; ring
private theorem bicubicDx_bound_and_diff (c : CornerData) (N : Nat)
    (hC : ∀ i j : Fin 4, |bicubicCoeff c i j| ≤ 2 ^ 10 * (N : ℝ))
    {x₁ y₁ x₂ y₂ : ℝ} (hx10 : 0 ≤ x₁) (hx11 : x₁ ≤ 1) (hy10 : 0 ≤ y₁) (hy11 : y₁ ≤ 1)
    (hx20 : 0 ≤ x₂) (hx21 : x₂ ≤ 1) (hy20 : 0 ≤ y₂) (hy21 : y₂ ≤ 1) :
    |bicubicDx c x₁ y₁| ≤ 48 * 2 ^ 10 * (N : ℝ) ∧
    |bicubicDx c x₁ y₁ - bicubicDx c x₂ y₂| ≤ 144 * 2 ^ 10 * (N : ℝ) * (|x₁ - x₂| + |y₁ - y₂|) := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hpow1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ k : Nat, |t ^ k| ≤ 1 := fun t ht0 ht1 _ => by
    rw [abs_of_nonneg (pow_nonneg ht0 _)]; exact pow_le_one₀ ht0 ht1
  have hi3_of : ∀ i : Fin 4, |(i.val : ℝ)| ≤ 3 := fun i => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.le_of_lt_succ i.isLt
  refine ⟨?_, ?_⟩
  · unfold bicubicDx; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hi : ∀ i : Fin 4, |∑ j : Fin 4, if i.val = 0 then 0 else
        (i.val : ℝ) * bicubicCoeff c i j * x₁ ^ (i.val - 1) * y₁ ^ j.val| ≤ 12 * 2 ^ 10 * (N : ℝ) := fun i => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hs := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin 4) (_ : j ∈ Finset.univ) => by
        show |(if i.val = 0 then 0 else (i.val : ℝ) * bicubicCoeff c i j * x₁ ^ (i.val - 1) * y₁ ^ j.val)| ≤
          3 * 2 ^ 10 * (N : ℝ)
        split_ifs
        · rw [abs_zero]; positivity
        · rw [abs_mul, abs_mul, abs_mul]; have h1 := mul_le_mul (hi3_of i) (hC i j) (abs_nonneg _) (by norm_num)
          have h2 := mul_le_mul h1 (hpow1 x₁ hx10 hx11 (i.val - 1)) (abs_nonneg _) (by positivity)
          exact (mul_le_mul h2 (hpow1 y₁ hy10 hy11 j.val) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs; linarith
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs; linarith
  · unfold bicubicDx; rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hi : ∀ i : Fin 4,
        |(∑ j : Fin 4, if i.val = 0 then 0 else
            (i.val : ℝ) * bicubicCoeff c i j * x₁ ^ (i.val - 1) * y₁ ^ j.val) -
          (∑ j : Fin 4, if i.val = 0 then 0 else (i.val : ℝ) * bicubicCoeff c i j * x₂ ^ (i.val - 1) * y₂ ^ j.val)| ≤
        36 * 2 ^ 10 * (N : ℝ) * (|x₁ - x₂| + |y₁ - y₂|) := fun i => by
      rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hj : ∀ j : Fin 4,
          |(if i.val = 0 then 0 else (i.val : ℝ) * bicubicCoeff c i j * x₁ ^ (i.val - 1) * y₁ ^ j.val) -
            (if i.val = 0 then 0 else (i.val : ℝ) * bicubicCoeff c i j * x₂ ^ (i.val - 1) * y₂ ^ j.val)| ≤
          9 * 2 ^ 10 * (N : ℝ) * (|x₁ - x₂| + |y₁ - y₂|) := fun j => by
        split_ifs
        · simp; positivity
        · have hfact : (i.val : ℝ) * bicubicCoeff c i j * x₁ ^ (i.val - 1) * y₁ ^ j.val -
              (i.val : ℝ) * bicubicCoeff c i j * x₂ ^ (i.val - 1) * y₂ ^ j.val =
              (i.val : ℝ) * bicubicCoeff c i j * ((x₁ ^ (i.val - 1) - x₂ ^ (i.val - 1)) * y₁ ^ j.val +
                x₂ ^ (i.val - 1) * (y₁ ^ j.val - y₂ ^ j.val)) := by ring
          rw [hfact, abs_mul, abs_mul]; have hc3 : |(i.val : ℝ)| * |bicubicCoeff c i j| ≤ 3 * 2 ^ 10 * (N : ℝ) := by
            nlinarith [hi3_of i, hC i j, abs_nonneg (i.val : ℝ), abs_nonneg (bicubicCoeff c i j)]
          have hxm := monomial_diff_bound x₁ x₂ hx10 hx11 hx20 hx21 ⟨i.val - 1, by omega⟩
          have hym := monomial_diff_bound y₁ y₂ hy10 hy11 hy20 hy21 j
          have hp1 := hpow1 y₁ hy10 hy11 j.val; have hp2 := hpow1 x₂ hx20 hx21 (i.val - 1)
          have hinner : |(x₁ ^ (i.val - 1) - x₂ ^ (i.val - 1)) * y₁ ^ j.val +
              x₂ ^ (i.val - 1) * (y₁ ^ j.val - y₂ ^ j.val)| ≤ 3 * (|x₁ - x₂| + |y₁ - y₂|) := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
            nlinarith [abs_nonneg (x₁ ^ (i.val - 1) - x₂ ^ (i.val - 1)), abs_nonneg (y₁ ^ j.val - y₂ ^ j.val),
              abs_nonneg (y₁ ^ j.val), abs_nonneg (x₂ ^ (i.val - 1))]
          nlinarith [abs_nonneg (|(i.val : ℝ)| * |bicubicCoeff c i j|),
            abs_nonneg ((x₁ ^ (i.val - 1) - x₂ ^ (i.val - 1)) * y₁ ^ j.val +
              x₂ ^ (i.val - 1) * (y₁ ^ j.val - y₂ ^ j.val))]
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs; linarith
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs; linarith
/-- Every bicubic partial derivative `bicubicDx` and `bicubicDy` and `bicubicEval` inside any
unit square `[0, 1]²` with `|coeff| ≤ 2^10 * N` is bounded / `2^20 * N`-Lipschitz (FGHS Lemma 4.2). -/
theorem GridSpec.cell_gradient_and_lipschitz {N : Nat} (G : GridSpec N) {ix iy : Nat}
    (hix : ix + 1 ≤ N) (hiy : iy + 1 ≤ N) {x₁ y₁ x₂ y₂ : ℝ}
    (hx10 : 0 ≤ x₁) (hx11 : x₁ ≤ 1) (hy10 : 0 ≤ y₁) (hy11 : y₁ ≤ 1)
    (hx20 : 0 ≤ x₂) (hx21 : x₂ ≤ 1) (hy20 : 0 ≤ y₂) (hy21 : y₂ ≤ 1) :
    l2Norm (fun j : Fin 2 => if j = 0 then bicubicDx (G.cell ix iy) x₁ y₁ else
        bicubicDy (G.cell ix iy) x₁ y₁) ≤ 2 ^ 20 * (N : ℝ) ∧
    l2Dist (fun j : Fin 2 => if j = 0 then bicubicDx (G.cell ix iy) x₁ y₁ else
        bicubicDy (G.cell ix iy) x₁ y₁)
      (fun j : Fin 2 => if j = 0 then bicubicDx (G.cell ix iy) x₂ y₂ else bicubicDy (G.cell ix iy) x₂ y₂) ≤
      (2 ^ 20 * (N : ℝ)) * l2Dist (fun j : Fin 2 => if j = 0 then x₁ else y₁)
        (fun j : Fin 2 => if j = 0 then x₂ else y₂) := by
  let z₁ : Vec 2 := fun j => if j = 0 then x₁ else y₁; let z₂ : Vec 2 := fun j => if j = 0 then x₂ else y₂
  let L : ℝ := 2 ^ 20 * (N : ℝ); have hN1 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hC := G.cell_coeff_bound hix hiy
  have hCT : ∀ i j : Fin 4, |bicubicCoeff (G.cell ix iy).transpose i j| ≤ 2 ^ 10 * (N : ℝ) :=
    fun i j => by rw [bicubicCoeff_transpose]; exact hC j i
  obtain ⟨hdx_b, hdx_diff⟩ := bicubicDx_bound_and_diff (G.cell ix iy) N hC hx10 hx11 hy10 hy11 hx20 hx21 hy20 hy21
  obtain ⟨hdy_b0, hdy_d0⟩ :=
    bicubicDx_bound_and_diff (G.cell ix iy).transpose N hCT hy10 hy11 hx10 hx11 hy20 hy21 hx20 hx21
  have hdy_b : |bicubicDy (G.cell ix iy) x₁ y₁| ≤ 48 * 2 ^ 10 * (N : ℝ) := by rwa [bicubicDy_eq_transpose_dx]
  have hdy_diff : |bicubicDy (G.cell ix iy) x₁ y₁ - bicubicDy (G.cell ix iy) x₂ y₂| ≤
      144 * 2 ^ 10 * (N : ℝ) * (|x₁ - x₂| + |y₁ - y₂|) := by
    rw [bicubicDy_eq_transpose_dx, bicubicDy_eq_transpose_dx]; nlinarith [hdy_d0]
  refine ⟨?_, ?_⟩
  · have ha : (bicubicDx (G.cell ix iy) x₁ y₁) ^ 2 ≤ (48 * 2 ^ 10 * (N : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx_b 2
    have hb : (bicubicDy (G.cell ix iy) x₁ y₁) ^ 2 ≤ (48 * 2 ^ 10 * (N : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy_b 2
    rw [l2Norm, Real.sqrt_le_left (by positivity)]
    simp only [sqNorm, Fin.sum_univ_two, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]; nlinarith [sq_nonneg (N : ℝ)]
  · have hd_le : |x₁ - x₂| + |y₁ - y₂| ≤ 2 * l2Dist z₁ z₂ := by
      have h0 : |x₁ - x₂| ≤ l2Dist z₁ z₂ := by simpa [l2Dist, z₁, z₂] using abs_coord_le_l2Norm (fun j => z₁ j - z₂ j) 0
      have h1 : |y₁ - y₂| ≤ l2Dist z₁ z₂ := by simpa [l2Dist, z₁, z₂] using abs_coord_le_l2Norm (fun j => z₁ j - z₂ j) 1
      linarith
    have hdx_l2 : |bicubicDx (G.cell ix iy) x₁ y₁ - bicubicDx (G.cell ix iy) x₂ y₂| ≤
        288 * 2 ^ 10 * (N : ℝ) * l2Dist z₁ z₂ :=
      (hdx_diff.trans (mul_le_mul_of_nonneg_left hd_le (by positivity : 0 ≤ 144 * 2 ^ 10 * (N : ℝ)))).trans_eq (by ring)
    have hdy_l2 : |bicubicDy (G.cell ix iy) x₁ y₁ - bicubicDy (G.cell ix iy) x₂ y₂| ≤
        288 * 2 ^ 10 * (N : ℝ) * l2Dist z₁ z₂ :=
      (hdy_diff.trans (mul_le_mul_of_nonneg_left hd_le (by positivity : 0 ≤ 144 * 2 ^ 10 * (N : ℝ)))).trans_eq (by ring)
    have ha : (bicubicDx (G.cell ix iy) x₁ y₁ - bicubicDx (G.cell ix iy) x₂ y₂) ^ 2 ≤
        (288 * 2 ^ 10 * (N : ℝ) * l2Dist z₁ z₂) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx_l2 2
    have hb : (bicubicDy (G.cell ix iy) x₁ y₁ - bicubicDy (G.cell ix iy) x₂ y₂) ^ 2 ≤
        (288 * 2 ^ 10 * (N : ℝ) * l2Dist z₁ z₂) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy_l2 2
    rw [l2Dist, l2Norm, Real.sqrt_le_left (mul_nonneg (by positivity) (l2Dist_nonneg _ _))]
    simp only [sqNorm, Fin.sum_univ_two, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
    nlinarith [sq_nonneg ((N : ℝ) * l2Dist z₁ z₂)]
/-- Global segment Lipschitz & `(L/2)`-Taylor Descent across `[0, N]²` for any `G : GridSpec N`
with `L = 2^20 * N` (FGHS Lemma 4.2, guaranteeing `0` violations). -/
theorem bicubic_cell_segment_bounds {N : Nat} (G : GridSpec N) {ix iy : Nat}
    (hix : ix + 1 ≤ N) (hiy : iy + 1 ≤ N) (z₀ d : Vec 2) {a b : ℝ} (hab : a ≤ b)
    (hx_in : ∀ t, a ≤ t → t ≤ b → (ix : ℝ) ≤ z₀ 0 + t * d 0 ∧ z₀ 0 + t * d 0 ≤ (ix : ℝ) + 1)
    (hy_in : ∀ t, a ≤ t → t ≤ b → (iy : ℝ) ≤ z₀ 1 + t * d 1 ∧ z₀ 1 + t * d 1 ≤ (iy : ℝ) + 1) :
    let L : ℝ := 2 ^ 20 * (N : ℝ); let c := G.cell ix iy; let x₀ := z₀ 0 - ix; let y₀ := z₀ 1 - iy
    let g := fun t : ℝ => bicubicEval c (x₀ + t * d 0) (y₀ + t * d 1)
    |g b - g a| ≤ L * (b - a) * l2Norm d ∧
    ∀ grad0 : Vec 2,
      (∀ t, a ≤ t → t ≤ b →
        l2Dist (fun j : Fin 2 => if j = 0 then bicubicDx c (x₀ + t * d 0) (y₀ + t * d 1) else
            bicubicDy c (x₀ + t * d 0) (y₀ + t * d 1)) grad0 ≤ L * t * l2Norm d) →
      g b - b * dot grad0 d - (L / 2) * sqNorm d * b ^ 2 ≤
        g a - a * dot grad0 d - (L / 2) * sqNorm d * a ^ 2 := by
  intro L c x₀ y₀ g
  let g' : ℝ → ℝ := fun t =>
    bicubicDx c (x₀ + t * d 0) (y₀ + t * d 1) * d 0 + bicubicDy c (x₀ + t * d 0) (y₀ + t * d 1) * d 1
  have hd_g : ∀ t, HasDerivAt g (g' t) t := fun t => bicubic_line_hasDerivAt c x₀ (d 0) y₀ (d 1) t
  have hg'_bound : ∀ t, a ≤ t → t ≤ b → |g' t| ≤ L * l2Norm d := fun t hta htb => by
    have hxin := hx_in t hta htb; have hyin := hy_in t hta htb
    have hcell := G.cell_gradient_and_lipschitz hix hiy (x₁ := x₀ + t * d 0) (y₁ := y₀ + t * d 1)
      (x₂ := x₀ + t * d 0) (y₂ := y₀ + t * d 1) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [show g' t = dot (fun j : Fin 2 => if j = 0 then bicubicDx c (x₀ + t * d 0) (y₀ + t * d 1)
        else bicubicDy c (x₀ + t * d 0) (y₀ + t * d 1)) d by
      simp only [g', dot, Fin.sum_univ_two, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]]
    exact (abs_dot_le_l2Norm_mul _ d).trans (mul_le_mul_of_nonneg_right hcell.1 (l2Norm_nonneg d))
  refine ⟨?_, fun grad0 hgrad_lip => ?_⟩
  · by_cases heq : a = b
    · subst heq; simp [abs_zero]
    · have hlt : a < b := lt_of_le_of_ne hab heq
      obtain ⟨θ, hθmem, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
        (fun t _ => (hd_g t).continuousAt.continuousWithinAt) (fun t _ => hd_g t)
      rw [((eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))).mp hslope).symm, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (mul_le_mul_of_nonneg_right (hg'_bound θ (le_of_lt hθmem.1) (le_of_lt hθmem.2))
        (sub_nonneg.mpr hab)).trans_eq (by ring)
  · by_cases heq : a = b
    · subst heq; exact le_rfl
    · have hlt : a < b := lt_of_le_of_ne hab heq
      let φ : ℝ → ℝ := fun t => g t - t * dot grad0 d - (L / 2) * sqNorm d * t ^ 2
      let φ' : ℝ → ℝ := fun t => g' t - dot grad0 d - L * sqNorm d * t
      have hd_φ : ∀ t, HasDerivAt φ (φ' t) t := fun t =>
        ((hd_g t).sub (by simpa using (hasDerivAt_id t).mul_const (dot grad0 d))).sub
          (by convert (hasDerivAt_pow 2 t).const_mul ((L / 2) * sqNorm d) using 1; ring)
      obtain ⟨θ, hθmem, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
        (fun t _ => (hd_φ t).continuousAt.continuousWithinAt) (fun t _ => hd_φ t)
      have hdif : φ' θ ≤ 0 := by
        have hg_t : g' θ - dot grad0 d = dot (fun j : Fin 2 =>
            (if j = 0 then bicubicDx c (x₀ + θ * d 0) (y₀ + θ * d 1) else
              bicubicDy c (x₀ + θ * d 0) (y₀ + θ * d 1)) - grad0 j) d := by
          simp only [g', dot, Fin.sum_univ_two, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]; ring
        rw [show φ' θ = (g' θ - dot grad0 d) - L * sqNorm d * θ from rfl, hg_t]
        have hcs := dot_le_l2Norm_mul (fun j : Fin 2 => (if j = 0 then bicubicDx c (x₀ + θ * d 0) (y₀ + θ * d 1)
            else bicubicDy c (x₀ + θ * d 0) (y₀ + θ * d 1)) - grad0 j) d
        have hmul := mul_le_mul_of_nonneg_right (hgrad_lip θ (le_of_lt hθmem.1) (le_of_lt hθmem.2)) (l2Norm_nonneg d)
        dsimp only [l2Dist] at hmul
        have hsq : L * θ * l2Norm d * l2Norm d = L * sqNorm d * θ := by rw [mul_assoc, ← sq, l2Norm_sq]; ring
        linarith
      have hle0 : φ b - φ a ≤ 0 := ((eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))).mp hslope).symm ▸
        mul_nonpos_of_nonpos_of_nonneg hdif (sub_nonneg.mpr hab)
      dsimp only [φ] at hle0; linarith
private theorem seg_cross_low {t tc mid sgn val_t val_mid target : ℝ}
    (hne : sgn ≠ 0) (ht : val_t < target) (hmid : target ≤ val_mid)
    (hid1 : (tc - t) * sgn = target - val_t) (hid2 : (mid - tc) * sgn = val_mid - target) :
    (t < tc ∧ tc ≤ mid) ∨ (mid ≤ tc ∧ tc < t) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · right; constructor
    · by_contra hc; push Not at hc; linarith [mul_neg_of_pos_of_neg (by linarith : 0 < mid - tc) hneg]
    · by_contra hc; push Not at hc; linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ tc - t) (le_of_lt hneg)]
  · left; constructor
    · by_contra hc; push Not at hc; linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : tc - t ≤ 0) (le_of_lt hpos)]
    · by_contra hc; push Not at hc; linarith [mul_neg_of_neg_of_pos (by linarith : mid - tc < 0) hpos]
private theorem seg_cross_high {t tc mid sgn val_t val_mid target : ℝ}
    (hne : sgn ≠ 0) (ht : target < val_t) (hmid : val_mid ≤ target)
    (hid1 : (tc - t) * sgn = target - val_t) (hid2 : (mid - tc) * sgn = val_mid - target) :
    (t < tc ∧ tc ≤ mid) ∨ (mid ≤ tc ∧ tc < t) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · left; constructor
    · by_contra hc; push Not at hc; linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : tc - t ≤ 0) (le_of_lt hneg)]
    · by_contra hc; push Not at hc; linarith [mul_pos_of_neg_of_neg (by linarith : mid - tc < 0) hneg]
  · right; constructor
    · by_contra hc; push Not at hc; linarith [mul_pos (by linarith : 0 < mid - tc) hpos]
    · by_contra hc; push Not at hc; linarith [mul_nonneg (by linarith : 0 ≤ tc - t) (le_of_lt hpos)]

/-- Partitioning `[0, 1]` along integer coordinate crossings of an affine segment inside
`[0, N]²`: between any consecutive endpoints `a ≤ b`, the segment stays inside a single valid
grid cell `(ix, iy)`. -/
theorem exists_cell_partition {N : Nat} (hN : 1 ≤ N) (x₁ x₂ : Vec 2) (hx1 : 0 ≤ x₁ 0 ∧ x₁ 0 ≤ N ∧ 0 ≤ x₁ 1 ∧ x₁ 1 ≤ N)
    (hx2 : 0 ≤ x₂ 0 ∧ x₂ 0 ≤ N ∧ 0 ≤ x₂ 1 ∧ x₂ 1 ≤ N) :
    ∃ ts : List ℝ, 0 < ts.length ∧ ts[0]! = 0 ∧ ts[ts.length - 1]! = 1 ∧ ts.Pairwise (· < ·) ∧
      ∀ k, k + 1 < ts.length → ∃ ix iy : Nat, ix + 1 ≤ N ∧ iy + 1 ≤ N ∧ ∀ t, ts[k]! ≤ t → t ≤ ts[k + 1]! →
        ((ix : ℝ) ≤ x₁ 0 + t * (x₂ 0 - x₁ 0) ∧ x₁ 0 + t * (x₂ 0 - x₁ 0) ≤ (ix : ℝ) + 1) ∧
        ((iy : ℝ) ≤ x₁ 1 + t * (x₂ 1 - x₁ 1) ∧ x₁ 1 + t * (x₂ 1 - x₁ 1) ≤ (iy : ℝ) + 1) := by
  classical
  let cross : ℝ → ℝ → Finset ℝ := fun u v =>
    if u = v then ∅ else ((Finset.range (N + 1)).image (fun m : Nat => ((m : ℝ) - u) / (v - u))).filter
      (fun t => 0 < t ∧ t < 1)
  let S : Finset ℝ := {0, 1} ∪ (cross (x₁ 0) (x₂ 0) ∪ cross (x₁ 1) (x₂ 1)); let ts : List ℝ := S.sort (· ≤ ·)
  have hts_mem : ∀ z, z ∈ ts ↔ z ∈ S := fun z => Finset.mem_sort _
  have hcross_bd : ∀ u v z, z ∈ cross u v → (0 : ℝ) ≤ z ∧ z ≤ 1 := fun u v z hz => by
    dsimp only [cross] at hz; split_ifs at hz <;> simp_all only [Finset.mem_filter, Finset.notMem_empty]
    exact ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩
  have hts_bd : ∀ z ∈ ts, (0 : ℝ) ≤ z ∧ z ≤ 1 := fun z hz => by
    rw [hts_mem] at hz; simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl) | (hc0 | hc1)
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
    · exact hcross_bd _ _ _ hc0
    · exact hcross_bd _ _ _ hc1
  have hlen : 0 < ts.length := List.length_pos_of_mem ((hts_mem 0).mpr (by simp [S]))
  have hpair : ts.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
    lt_of_le_of_ne ((List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·))) i j hi hj hij)
      ((List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup S (· ≤ ·)))) i j hi hj hij)
  have hhead : ts[0]! = 0 := by
    rw [getElem!_pos ts 0 hlen]; obtain ⟨j, hjlt, hj⟩ := List.mem_iff_getElem.mp ((hts_mem 0).mpr (by simp [S]))
    refine le_antisymm ?_ (hts_bd _ (List.getElem_mem _)).1; rw [← hj]; cases j with
    | zero => exact le_rfl
    | succ j' => exact le_of_lt ((List.pairwise_iff_getElem.mp hpair) 0 (j' + 1) hlen hjlt (Nat.zero_lt_succ j'))
  have hlast : ts[ts.length - 1]! = 1 := by
    have hlt : ts.length - 1 < ts.length := Nat.sub_lt hlen Nat.one_pos; rw [getElem!_pos ts (ts.length - 1) hlt]
    obtain ⟨j, hjlt, hj⟩ := List.mem_iff_getElem.mp ((hts_mem 1).mpr (by simp [S]))
    refine le_antisymm (hts_bd _ (List.getElem_mem _)).2 ?_; rw [← hj]; by_cases heq : j = ts.length - 1
    · subst heq; exact le_rfl
    · exact le_of_lt ((List.pairwise_iff_getElem.mp hpair) j (ts.length - 1) hjlt hlt (by omega))
  refine ⟨ts, hlen, hhead, hlast, hpair, fun k hk => ?_⟩; have hk_lt : k < ts.length := by omega
  have ha_eq : ts[k]! = ts[k] := getElem!_pos ts k hk_lt
  have hb_eq : ts[k + 1]! = ts[k + 1] := getElem!_pos ts (k + 1) hk
  have ha_bd := hts_bd ts[k]! (by rw [ha_eq]; exact List.getElem_mem _)
  have hb_bd := hts_bd ts[k + 1]! (by rw [hb_eq]; exact List.getElem_mem _); let mid : ℝ := (ts[k]! + ts[k + 1]!) / 2
  have hab : ts[k]! < ts[k + 1]! :=
    by rw [ha_eq, hb_eq]; exact (List.pairwise_iff_getElem.mp hpair) k (k + 1) hk_lt hk (Nat.lt_succ_self k)
  have hmid0 : 0 ≤ mid := by dsimp [mid]; linarith [ha_bd.1]
  have hmid1 : mid ≤ 1 := by dsimp [mid]; linarith [hb_bd.2]
  have hbd_mid : ∀ u v : ℝ, 0 ≤ u → u ≤ N → 0 ≤ v → v ≤ N →
      0 ≤ u + mid * (v - u) ∧ u + mid * (v - u) ≤ N := fun u v hu0 huN hv0 hvN => by
    rw [show u + mid * (v - u) = (1 - mid) * u + mid * v by ring]; exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hmix0, hmix1⟩ := hbd_mid _ _ hx1.1 hx1.2.1 hx2.1 hx2.2.1
  obtain ⟨hmiy0, hmiy1⟩ := hbd_mid _ _ hx1.2.2.1 hx1.2.2.2 hx2.2.2.1 hx2.2.2.2
  obtain ⟨hix_le, hcx0, hcx1⟩ := clampCellIdx_spec hN hmix0 hmix1
  obtain ⟨hiy_le, hcy0, hcy1⟩ := clampCellIdx_spec hN hmiy0 hmiy1
  have hno_straddle : ∀ z ∈ S, ¬ (ts[k]! < z ∧ z < ts[k + 1]!) := fun z hz ⟨hz1, hz2⟩ => by
    obtain ⟨j, hjlt, hj⟩ := List.mem_iff_getElem.mp ((hts_mem z).mpr hz); by_cases hjk : j ≤ k
    · have : ts[j] ≤ ts[k] := (eq_or_lt_of_le hjk).elim (fun h => h ▸ le_rfl)
        (fun h => le_of_lt ((List.pairwise_iff_getElem.mp hpair) j k hjlt hk_lt h))
      linarith [ha_eq]
    · have : ts[k + 1] ≤ ts[j] := (eq_or_lt_of_le (by omega : k + 1 ≤ j)).elim (fun h => h ▸ le_rfl)
        (fun h => le_of_lt ((List.pairwise_iff_getElem.mp hpair) (k + 1) j hk hjlt h))
      linarith [hb_eq]
  have hmem_cross : ∀ u v (m : Nat), m ≤ N → u ≠ v →
      0 < ((m : ℝ) - u) / (v - u) → ((m : ℝ) - u) / (v - u) < 1 → ((m : ℝ) - u) / (v - u) ∈ cross u v :=
    fun u v m hm hne h0 h1 => by
      simp only [cross, hne, ↓reduceIte, Finset.mem_filter]
      exact ⟨Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩, h0, h1⟩
  have hcoord : ∀ (u v : ℝ) (ic : Nat) (hic : ic + 1 ≤ N)
      (hcm : ∀ m : Nat, m ≤ N → u ≠ v → 0 < ((m : ℝ) - u) / (v - u) → ((m : ℝ) - u) / (v - u) < 1 →
        ((m : ℝ) - u) / (v - u) ∈ S)
      (hmid_in : (ic : ℝ) ≤ u + mid * (v - u) ∧ u + mid * (v - u) ≤ (ic : ℝ) + 1),
      ∀ t, ts[k]! ≤ t → t ≤ ts[k + 1]! → (ic : ℝ) ≤ u + t * (v - u) ∧ u + t * (v - u) ≤ (ic : ℝ) + 1 := by
    intro u v ic hic hcm hmid_in t hta htb; by_cases heqv : u = v
    · rw [heqv, sub_self, mul_zero, add_zero] at hmid_in ⊢; exact hmid_in
    · have hne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm heqv); constructor
      · by_contra hbad; push Not at hbad; let tc := ((ic : ℝ) - u) / (v - u)
        have hbet := seg_cross_low (t := t) (tc := tc) (mid := mid) hne hbad hmid_in.1
          (by dsimp [tc]; field_simp [hne]; ring) (by dsimp [tc]; field_simp [hne]; ring)
        have hs : ts[k]! < tc ∧ tc < ts[k + 1]! := hbet.elim
          (fun ⟨_, _⟩ => by dsimp [mid] at *; exact ⟨by linarith, by linarith⟩)
          (fun ⟨_, _⟩ => by dsimp [mid] at *; exact ⟨by linarith, by linarith⟩)
        exact hno_straddle tc (hcm ic (by omega) heqv (lt_of_le_of_lt ha_bd.1 hs.1) (lt_of_lt_of_le hs.2 hb_bd.2)) hs
      · by_contra hbad; push Not at hbad; let target : ℝ := ((ic + 1 : Nat) : ℝ); let tc := (target - u) / (v - u)
        have hbad' : target < u + t * (v - u) := by dsimp only [target]; push_cast; linarith
        have hmid' : u + mid * (v - u) ≤ target := by dsimp only [target]; push_cast; exact hmid_in.2
        have hbet := seg_cross_high (t := t) (tc := tc) (mid := mid) hne hbad' hmid'
          (by dsimp [tc]; field_simp [hne]; ring) (by dsimp [tc]; field_simp [hne]; ring)
        have hs : ts[k]! < tc ∧ tc < ts[k + 1]! := hbet.elim
          (fun ⟨_, _⟩ => by dsimp [mid] at *; exact ⟨by linarith, by linarith⟩)
          (fun ⟨_, _⟩ => by dsimp [mid] at *; exact ⟨by linarith, by linarith⟩)
        exact hno_straddle tc (hcm (ic + 1) hic heqv (lt_of_le_of_lt ha_bd.1 hs.1) (lt_of_lt_of_le hs.2 hb_bd.2)) hs
  exact ⟨_, _, by omega, by omega, fun t hta htb =>
    ⟨hcoord (x₁ 0) (x₂ 0) _ (by omega)
      (fun m hm hne h0 h1 => by simp only [S, Finset.mem_union]; right; left; exact hmem_cross _ _ m hm hne h0 h1)
      ⟨hcx0, hcx1⟩ t hta htb,
     hcoord (x₁ 1) (x₂ 1) _ (by omega)
      (fun m hm hne h0 h1 => by simp only [S, Finset.mem_union]; right; right; exact hmem_cross _ _ m hm hne h0 h1)
      ⟨hcy0, hcy1⟩ t hta htb⟩⟩

/-- Global `2^20 * N`-Lipschitz and `(L/2)`-Taylor Descent bounds across `[0, N]²` for any
`G : GridSpec N`, proving `G.eval` and `G.grad` satisfy the `KKT` promise (`0` violations,
FGHS Lemma 4.2). -/
theorem GridSpec.promise_bounds {N : Nat} (G : GridSpec N) :
    let L : ℝ := 2 ^ 20 * (N : ℝ); ∀ x₁ x₂ : Vec 2,
      (box2DDomain N (Nat.cast_nonneg N)).mem x₁ → (box2DDomain N (Nat.cast_nonneg N)).mem x₂ →
      |G.eval x₁ - G.eval x₂| ≤ L * l2Dist x₁ x₂ ∧
      l2Dist (G.grad x₁) (G.grad x₂) ≤ L * l2Dist x₁ x₂ ∧
      G.eval x₂ - G.eval x₁ - dot (G.grad x₁) (fun i => x₂ i - x₁ i) ≤
        (L / 2) * sqNorm (fun i => x₂ i - x₁ i) := by
  intro L x₁ x₂ hx1 hx2; rw [box2DDomain_mem_iff] at hx1 hx2
  obtain ⟨ts, hlen, hhead, hlast, hpair, hpart⟩ := exists_cell_partition G.pos x₁ x₂ hx1 hx2
  let d : Vec 2 := fun i => x₂ i - x₁ i; let pt : ℝ → Vec 2 := fun t i => x₁ i + t * d i
  have hpt0 : pt 0 = x₁ := (by funext i; simp [pt]); have hpt1 : pt 1 = x₂ := by funext i; simp [pt, d]
  have ht_nonneg : ∀ k, k < ts.length → 0 ≤ ts[k]! := fun k hk => by
    rw [getElem!_pos ts k hk, ← hhead, getElem!_pos ts 0 hlen]
    exact (eq_or_lt_of_le (Nat.zero_le k)).elim (fun h => h ▸ le_rfl)
      (fun h => le_of_lt ((List.pairwise_iff_getElem.mp hpair) 0 k hlen hk h))
  have hstep : ∀ k, k < ts.length →
      |G.eval (pt (ts[k]!)) - G.eval x₁| ≤ L * ts[k]! * l2Norm d ∧
      l2Dist (G.grad (pt (ts[k]!))) (G.grad x₁) ≤ L * ts[k]! * l2Norm d ∧
      G.eval (pt (ts[k]!)) - ts[k]! * dot (G.grad x₁) d - (L / 2) * sqNorm d * (ts[k]!) ^ 2 ≤ G.eval x₁ := by
    intro k; induction k with
    | zero => intro _; rw [hhead, hpt0]; simp [l2Dist, l2Norm, sqNorm, Finset.sum_eq_zero]
    | succ k ih =>
      intro hk_succ; have hk : k < ts.length := Nat.lt_of_succ_lt hk_succ
      obtain ⟨ihVal, ihGrad, ihTay⟩ := ih hk; obtain ⟨ix, iy, hix, hiy, hcell_in⟩ := hpart k hk_succ
      let a := ts[k]!; let b := ts[k + 1]!; have hab : a ≤ b := by
        dsimp only [a, b]; rw [getElem!_pos ts k hk, getElem!_pos ts (k + 1) hk_succ]
        exact le_of_lt ((List.pairwise_iff_getElem.mp hpair) k (k + 1) hk hk_succ (Nat.lt_succ_self k))
      let c := G.cell ix iy; let x₀ := x₁ 0 - ix; let y₀ := x₁ 1 - iy
      have hagree : ∀ t, a ≤ t → t ≤ b → G.eval (pt t) = bicubicEval c (x₀ + t * d 0) (y₀ + t * d 1) ∧
          G.grad (pt t) 0 = bicubicDx c (x₀ + t * d 0) (y₀ + t * d 1) ∧
          G.grad (pt t) 1 = bicubicDy c (x₀ + t * d 0) (y₀ + t * d 1) := fun t hta htb => by
        have hin := hcell_in t hta htb; have hca := G.cell_agreement hix hiy hin.1.1 hin.1.2 hin.2.1 hin.2.2
        have hpt_eq : (fun j : Fin 2 => if j = 0 then x₁ 0 + t * d 0 else x₁ 1 + t * d 1) = pt t := by
          funext j; fin_cases j <;> rfl
        rw [hpt_eq, show x₁ 0 + t * d 0 - ix = x₀ + t * d 0 by ring,
          show x₁ 1 + t * d 1 - iy = y₀ + t * d 1 by ring] at hca
        exact hca
      obtain ⟨hval_ab, htay_ab⟩ := bicubic_cell_segment_bounds G hix hiy x₁ d hab
        (fun t hta htb => (hcell_in t hta htb).1) (fun t hta htb => (hcell_in t hta htb).2)
      have ha_ag := hagree a le_rfl hab; have hb_ag := hagree b hab le_rfl
      have hgrad_lip_t : ∀ t, a ≤ t → t ≤ b →
          l2Dist (fun j : Fin 2 => if j = 0 then bicubicDx c (x₀ + t * d 0) (y₀ + t * d 1) else
              bicubicDy c (x₀ + t * d 0) (y₀ + t * d 1)) (G.grad x₁) ≤ L * t * l2Norm d := fun t hta htb => by
        have hin := hcell_in t hta htb; have hina := hcell_in a le_rfl hab
        have hcg := (G.cell_gradient_and_lipschitz hix hiy (x₁ := x₀ + t * d 0) (y₁ := y₀ + t * d 1)
          (x₂ := x₀ + a * d 0) (y₂ := y₀ + a * d 1) (by linarith [hin.1.1]) (by linarith [hin.1.2])
          (by linarith [hin.2.1]) (by linarith [hin.2.2]) (by linarith [hina.1.1]) (by linarith [hina.1.2])
          (by linarith [hina.2.1]) (by linarith [hina.2.2])).2
        have hga_eq : (fun j : Fin 2 => if j = 0 then bicubicDx c (x₀ + a * d 0) (y₀ + a * d 1)
            else bicubicDy c (x₀ + a * d 0) (y₀ + a * d 1)) = G.grad (pt a) := by
          funext j; fin_cases j <;> simp [ha_ag]
        have hzd : l2Dist (fun j : Fin 2 => if j = 0 then x₀ + t * d 0 else y₀ + t * d 1)
            (fun j : Fin 2 => if j = 0 then x₀ + a * d 0 else y₀ + a * d 1) = (t - a) * l2Norm d := by
          simp only [l2Dist, l2Norm, sqNorm, Fin.sum_univ_two, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
          rw [show ((x₀ + t * d 0) - (x₀ + a * d 0)) ^ 2 + ((y₀ + t * d 1) - (y₀ + a * d 1)) ^ 2 =
              (t - a) ^ 2 * ((d 0) ^ 2 + (d 1) ^ 2) by ring,
            Real.sqrt_mul (sq_nonneg (t - a)), Real.sqrt_sq (sub_nonneg.mpr hta)]
        rw [hga_eq, hzd] at hcg
        have htri := l2Dist_triangle (fun j : Fin 2 => if j = 0 then
            bicubicDx c (x₀ + t * d 0) (y₀ + t * d 1) else bicubicDy c (x₀ + t * d 0) (y₀ + t * d 1))
          (G.grad (pt a)) (G.grad x₁)
        linarith [show L * ((t - a) * l2Norm d) = L * t * l2Norm d - L * a * l2Norm d by ring]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [c, x₀, y₀] at hval_ab; rw [← hb_ag.1, ← ha_ag.1] at hval_ab
        have htri : |G.eval (pt b) - G.eval x₁| ≤ |G.eval (pt b) - G.eval (pt a)| + |G.eval (pt a) - G.eval x₁| :=
          by simpa using abs_add_le (G.eval (pt b) - G.eval (pt a)) (G.eval (pt a) - G.eval x₁)
        linarith [show L * (b - a) * l2Norm d + L * a * l2Norm d = L * b * l2Norm d by ring]
      · rw [show G.grad (pt b) = (fun j : Fin 2 => if j = 0 then
            bicubicDx c (x₀ + b * d 0) (y₀ + b * d 1) else bicubicDy c (x₀ + b * d 0) (y₀ + b * d 1))
          by funext j; fin_cases j <;> simp [hb_ag]]
        exact hgrad_lip_t b hab le_rfl
      · have htb := htay_ab (G.grad x₁) hgrad_lip_t; dsimp only [c, x₀, y₀] at hb_ag ha_ag htb
        rw [← hb_ag.1, ← ha_ag.1] at htb; linarith
  obtain ⟨hv, hg, ht⟩ := hstep (ts.length - 1) (Nat.sub_lt hlen Nat.one_pos)
  rw [hlast, hpt1] at hv hg ht; have hd_norm : l2Norm d = l2Dist x₁ x₂ := by rw [l2Dist_symm]; rfl
  rw [hd_norm, mul_one] at hv hg; simp only [one_mul, one_pow, mul_one] at ht
  exact ⟨by rwa [abs_sub_comm] at hv, by rwa [l2Dist_symm] at hg,
    by linarith [show G.eval x₂ - G.eval x₁ - dot (G.grad x₁) (fun i => x₂ i - x₁ i) =
      G.eval x₂ - dot (G.grad x₁) d - (0 + G.eval x₁) by ring]⟩

/-! ## Section 4: Bicubic Symmetries and Algebraic Non-KKT Verification (Lemma 4.3) -/

/-- Corner square scheme bundling four corner values `(c = f00, a = f01, d = f10, b = f11)`
with four cardinal descent directions (`d00, d01, d10, d11`). -/
structure CornerScheme where
  c : ℝ -- Corner `(0, 0)` value `c`.
  a : ℝ -- Corner `(0, 1)` value `a`.
  d : ℝ -- Corner `(1, 0)` value `d`.
  b : ℝ -- Corner `(1, 1)` value `b`.
  d00 : CardinalDir -- Steepest-descent direction at `(0, 0)`.
  d01 : CardinalDir -- Steepest-descent direction at `(0, 1)`.
  d10 : CardinalDir -- Steepest-descent direction at `(1, 0)`.
  d11 : CardinalDir -- Steepest-descent direction at `(1, 1)`.
/-- Realize a `CornerScheme` as bicubic `CornerData` with `δ = 1 / 2` and `fₓᵧ = 0`. -/
noncomputable def CornerScheme.toCornerData (s : CornerScheme) : CornerData where
  f00 := s.c; f01 := s.a; f10 := s.d; f11 := s.b
  fy00 := dirFy s.d00; fy01 := dirFy s.d01; fy10 := dirFy s.d10; fy11 := dirFy s.d11
  fx00 := dirFx s.d00; fx01 := dirFx s.d01; fx10 := dirFx s.d10; fx11 := dirFx s.d11
  fxy00 := 0; fxy01 := 0; fxy10 := 0; fxy11 := 0
/-- Flip the vertical component of a `CardinalDir` (`U ↔ D`). -/
def CardinalDir.flipY : CardinalDir → CardinalDir | .R => .R | .L => .L | .U => .D | .D => .U
/-- Swap `x` and `y` components of a `CardinalDir` (`R ↔ U, L ↔ D`). -/
def CardinalDir.swapXY : CardinalDir → CardinalDir | .R => .U | .U => .R | .L => .D | .D => .L
/-- Reverse a `CardinalDir` (`R ↔ L, U ↔ D`). -/
def CardinalDir.neg : CardinalDir → CardinalDir | .R => .L | .L => .R | .U => .D | .D => .U
/-- Vertical reflection `y ↦ 1 - y` on a `CornerScheme` (FGHS §4.3 Transformation 1). -/
def CornerScheme.reflectY (s : CornerScheme) : CornerScheme where
  c := s.a; a := s.c; d := s.b; b := s.d; d00 := s.d01.flipY; d01 := s.d00.flipY; d10 := s.d11.flipY; d11 := s.d10.flipY
/-- Diagonal reflection `(x, y) ↦ (y, x)` on a `CornerScheme` (FGHS §4.3 Transformation 2). -/
def CornerScheme.swapXY (s : CornerScheme) : CornerScheme where
  c := s.c; a := s.d; d := s.a; b := s.b
  d00 := s.d00.swapXY; d01 := s.d10.swapXY; d10 := s.d01.swapXY; d11 := s.d11.swapXY
/-- Negation `f ↦ -f` on a `CornerScheme` (FGHS §4.3 Transformation 3). -/
def CornerScheme.negate (s : CornerScheme) : CornerScheme where
  c := -s.c; a := -s.a; d := -s.d; b := -s.b; d00 := s.d00.neg; d01 := s.d01.neg; d10 := s.d10.neg; d11 := s.d11.neg
/-- Exact commutation of bicubic interpolation and partial derivatives with `reflectY`. -/
theorem bicubic_reflectY (s : CornerScheme) (x y : ℝ) :
    bicubicEval s.reflectY.toCornerData x y = bicubicEval s.toCornerData x (1 - y) ∧
    bicubicDx s.reflectY.toCornerData x y = bicubicDx s.toCornerData x (1 - y) ∧
    bicubicDy s.reflectY.toCornerData x y = -bicubicDy s.toCornerData x (1 - y) := by
  have hfy : ∀ d : CardinalDir, dirFy d.flipY = -dirFy d ∧ dirFx d.flipY = dirFx d :=
    fun d => by cases d <;> simp [CardinalDir.flipY, dirFx, dirFy]
  simp only [bicubicEval_eq_hermite, bicubicDx_eq_hermite, bicubicDy_eq_hermite,
    CornerScheme.toCornerData, CornerScheme.reflectY, hfy, h00, h01, h10, h11, dh00, dh01, dh10, dh11]
  refine ⟨by ring, by ring, by ring⟩
/-- Exact commutation of bicubic interpolation and partial derivatives with `swapXY`. -/
theorem bicubic_swapXY (s : CornerScheme) (x y : ℝ) :
    bicubicEval s.swapXY.toCornerData x y = bicubicEval s.toCornerData y x ∧
    bicubicDx s.swapXY.toCornerData x y = bicubicDy s.toCornerData y x ∧
    bicubicDy s.swapXY.toCornerData x y = bicubicDx s.toCornerData y x := by
  have hsw : ∀ d : CardinalDir, dirFx d.swapXY = dirFy d ∧ dirFy d.swapXY = dirFx d :=
    fun d => by cases d <;> simp [CardinalDir.swapXY, dirFx, dirFy]
  simp only [bicubicEval_eq_hermite, bicubicDx_eq_hermite, bicubicDy_eq_hermite,
    CornerScheme.toCornerData, CornerScheme.swapXY, hsw, h00, h01, h10, h11, dh00, dh01, dh10, dh11]
  refine ⟨by ring, by ring, by ring⟩
/-- Exact commutation of bicubic interpolation and partial derivatives with `negate`. -/
theorem bicubic_negate (s : CornerScheme) (x y : ℝ) :
    bicubicEval s.negate.toCornerData x y = -bicubicEval s.toCornerData x y ∧
    bicubicDx s.negate.toCornerData x y = -bicubicDx s.toCornerData x y ∧
    bicubicDy s.negate.toCornerData x y = -bicubicDy s.toCornerData x y := by
  have hng : ∀ d : CardinalDir, dirFx d.neg = -dirFx d ∧ dirFy d.neg = -dirFy d :=
    fun d => by cases d <;> simp [CardinalDir.neg, dirFx, dirFy]
  simp only [bicubicEval_eq_hermite, bicubicDx_eq_hermite, bicubicDy_eq_hermite,
    CornerScheme.toCornerData, CornerScheme.negate, hng]
  refine ⟨by ring, by ring, by ring⟩
/-- Universal non-stationarity property: for every `(x, y) ∈ [0, 1]²`, either `|∂ₓf| > ε` or
`|∂ᵧf| > ε`, preventing ANY `ε`-KKT point inside an interior small square. -/
def NoInteriorEpsKKT (c : CornerData) (ε : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → ε < |bicubicDx c x y| ∨ ε < |bicubicDy c x y|
/-- Symmetries `reflectY`, `swapXY`, and `negate` all preserve `NoInteriorEpsKKT`. -/
theorem noInteriorEpsKKT_reflectY {s : CornerScheme} {ε : ℝ}
    (h : NoInteriorEpsKKT s.reflectY.toCornerData ε) : NoInteriorEpsKKT s.toCornerData ε := by
  intro x y hx0 hx1 hy0 hy1; rcases h x (1 - y) hx0 hx1 (by linarith) (by linarith) with h1 | h2
  · left; obtain ⟨_, hdx, _⟩ := bicubic_reflectY s x (1 - y)
    rw [show (1 - (1 - y)) = y by ring] at hdx; rwa [hdx] at h1
  · right; obtain ⟨_, _, hdy⟩ := bicubic_reflectY s x (1 - y)
    rw [show (1 - (1 - y)) = y by ring] at hdy; rw [hdy, abs_neg] at h2; exact h2
/-- Symmetry `swapXY` preserves `NoInteriorEpsKKT`. -/
theorem noInteriorEpsKKT_swapXY {s : CornerScheme} {ε : ℝ}
    (h : NoInteriorEpsKKT s.swapXY.toCornerData ε) : NoInteriorEpsKKT s.toCornerData ε := by
  intro x y hx0 hx1 hy0 hy1; rcases h y x hy0 hy1 hx0 hx1 with h1 | h2
  · right; obtain ⟨_, hdx, _⟩ := bicubic_swapXY s y x; rwa [hdx] at h1
  · left; obtain ⟨_, _, hdy⟩ := bicubic_swapXY s y x; rwa [hdy] at h2
/-- Symmetry `negate` preserves `NoInteriorEpsKKT`. -/
theorem noInteriorEpsKKT_negate {s : CornerScheme} {ε : ℝ}
    (h : NoInteriorEpsKKT s.negate.toCornerData ε) : NoInteriorEpsKKT s.toCornerData ε := by
  intro x y hx0 hx1 hy0 hy1; rcases h x y hx0 hx1 hy0 hy1 with h1 | h2
  · left; obtain ⟨_, hdx, _⟩ := bicubic_negate s x y; rw [hdx, abs_neg] at h1; exact h1
  · right; obtain ⟨_, _, hdy⟩ := bicubic_negate s x y; rw [hdy, abs_neg] at h2; exact h2
/-- **FGHS Lemma 4.3, Group 1:** Squares with `(R, R, R, R)` and `a ≥ b + 1, c ≥ d + 1` satisfy
`∂ₓf ≤ -1 / 2 < -1 / 100` throughout `[0, 1]²`. -/
theorem fghs_group1_bound (c a d b : ℝ) (hab : a ≥ b + 1) (hcd : c ≥ d + 1)
    (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let s : CornerScheme := ⟨c, a, d, b, .R, .R, .R, .R⟩
    bicubicDx s.toCornerData x y ≤ -(1 / 2) ∧
    (1 / 100 : ℝ) < |bicubicDx s.toCornerData x y| := by
  intro s
  have hid : bicubicDx s.toCornerData x y = -(1 / 2) - 3 * x * (1 - x) *
      (1 + 2 * (1 - hermiteH y) * (c - d - 1) + 2 * hermiteH y * (a - b - 1)) := by
    simp only [bicubicDx_eq_hermite, s, CornerScheme.toCornerData, dirFx, dirFy,
      dh00, dh01, dh10, dh11, h00, h01, h10, h11, hermiteH]; ring
  obtain ⟨hh0, hh1⟩ := hermiteH_mem_unit hy0 hy1
  have hinner : 0 ≤ 1 + 2 * (1 - hermiteH y) * (c - d - 1) + 2 * hermiteH y * (a - b - 1) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - hermiteH y) (by linarith : 0 ≤ c - d - 1),
      mul_nonneg hh0 (by linarith : 0 ≤ a - b - 1)]
  have hmul : 0 ≤ 3 * x * (1 - x) *
      (1 + 2 * (1 - hermiteH y) * (c - d - 1) + 2 * hermiteH y * (a - b - 1)) :=
    mul_nonneg (by nlinarith) hinner
  have hle : bicubicDx s.toCornerData x y ≤ -(1 / 2) := by linarith
  refine ⟨hle, ?_⟩; rw [abs_of_neg (by linarith)]; linarith

/-- **FGHS Lemma 4.3, Group 2:** Squares with `(U, R, U, R)` and `a ≥ b + 1, c ≥ a + 1,
d ≥ b + 1, c ≥ d - 1` avoid `(1/100)`-KKT points everywhere on `[0, 1]²`: `∂ᵧf ≤ -1/6` when
`y ≤ 2/3` and `∂ₓf ≤ -1/3` when `2/3 ≤ y`. -/
theorem fghs_group2_bound (c a d b : ℝ) (hab : a ≥ b + 1) (hca : c ≥ a + 1) (hdb : d ≥ b + 1) (hcd : c ≥ d - 1)
    (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let s : CornerScheme := ⟨c, a, d, b, .U, .R, .U, .R⟩
    (y ≤ 2 / 3 → bicubicDy s.toCornerData x y ≤ -(1 / 6)) ∧ (2 / 3 ≤ y → bicubicDx s.toCornerData x y ≤ -(1 / 3)) ∧
    ((1 / 100 : ℝ) < |bicubicDx s.toCornerData x y| ∨ (1 / 100 : ℝ) < |bicubicDy s.toCornerData x y|) := by
  intro s
  have hidY : bicubicDy s.toCornerData x y = -(1 / 2) * (1 - y) *
      (1 + 3 * y * (1 + 2 * x + 4 * (c - a - 1 / 2) * (1 - hermiteH x) + 4 * (d - b - 1) * hermiteH x)) := by
    simp only [bicubicDy_eq_hermite, s, CornerScheme.toCornerData, dirFx, dirFy,
      dh00, dh01, dh10, dh11, h00, h01, h10, h11, hermiteH]; ring
  have hidX : bicubicDx s.toCornerData x y = -(1 / 2) * hermiteH y - 3 * x * (1 - x) *
      (3 * hermiteH y - 2 + 2 * (a - b - 1) * hermiteH y + 2 * (c - d + 1) * (1 - hermiteH y)) := by
    simp only [bicubicDx_eq_hermite, s, CornerScheme.toCornerData, dirFx, dirFy,
      dh00, dh01, dh10, dh11, h00, h01, h10, h11, hermiteH]; ring
  have hY : y ≤ 2 / 3 → bicubicDy s.toCornerData x y ≤ -(1 / 6) := fun hy23 => by
    clear hidX; obtain ⟨hhx0, hhx1⟩ := hermiteH_mem_unit hx0 hx1
    have hbr : 1 ≤ 1 + 3 * y * (1 + 2 * x + 4 * (c - a - 1 / 2) * (1 - hermiteH x) +
        4 * (d - b - 1) * hermiteH x) := by
      have t1 : 0 ≤ 4 * (c - a - 1 / 2) * (1 - hermiteH x) := mul_nonneg (by linarith) (by linarith)
      have t2 : 0 ≤ 4 * (d - b - 1) * hermiteH x := mul_nonneg (by linarith) hhx0; nlinarith
    linarith [hidY, le_mul_of_one_le_right (by linarith : 0 ≤ 1 - y) hbr]
  have hX : 2 / 3 ≤ y → bicubicDx s.toCornerData x y ≤ -(1 / 3) := fun hy23 => by
    clear hidY; have hHy := hermiteH_ge_two_thirds hy23 hy1; obtain ⟨_, hHy1⟩ := hermiteH_mem_unit hy0 hy1
    have hbr : 0 ≤ 3 * hermiteH y - 2 + 2 * (a - b - 1) * hermiteH y + 2 * (c - d + 1) * (1 - hermiteH y) := by
      linarith [mul_nonneg (by linarith : 0 ≤ 2 * (a - b - 1)) (by linarith : 0 ≤ hermiteH y),
        mul_nonneg (by linarith : 0 ≤ 2 * (c - d + 1)) (by linarith : 0 ≤ 1 - hermiteH y)]
    linarith [hidX, hHy, mul_nonneg (mul_nonneg (by linarith : 0 ≤ 3 * x) (by linarith : 0 ≤ 1 - x)) hbr]
  refine ⟨hY, hX, ?_⟩; rcases le_or_gt y (2 / 3) with hy | hy
  · right; have := hY hy; rw [abs_of_neg (by linarith)]; linarith
  · left; have := hX (le_of_lt hy); rw [abs_of_neg (by linarith)]; linarith

/-- **FGHS Lemma 4.3, Group 3:** Squares with `(U, R, U, U)` and `a ≥ b + 1, c ≥ a + 1,
d ≥ b + 1, c ≥ d - 1` satisfy `∂ₓf ≤ -1/6` on `[0, 1/2] × [2/3, 1]` and `∂ᵧf ≤ -1/8` outside
`[0, 1/2] × [2/3, 1]`. -/
theorem fghs_group3_bound (c a d b : ℝ) (hab : a ≥ b + 1) (hca : c ≥ a + 1) (hdb : d ≥ b + 1) (hcd : c ≥ d - 1)
    (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let s : CornerScheme := ⟨c, a, d, b, .U, .R, .U, .U⟩
    ((x ≤ 1 / 2 ∧ 2 / 3 ≤ y) → bicubicDx s.toCornerData x y ≤ -(1 / 6)) ∧
    (¬ (x ≤ 1 / 2 ∧ 2 / 3 ≤ y) → bicubicDy s.toCornerData x y ≤ -(1 / 8)) ∧
    ((1 / 100 : ℝ) < |bicubicDx s.toCornerData x y| ∨ (1 / 100 : ℝ) < |bicubicDy s.toCornerData x y|) := by
  intro s
  have hidX : bicubicDx s.toCornerData x y = -(1 / 2) * (1 - x) *
      (hermiteH y + x * (21 * hermiteH y - 12 - 6 * y ^ 2 * (1 - y)) +
        12 * x * ((1 - hermiteH y) * (c - d + 1) + hermiteH y * (a - b - 1))) := by
    simp only [bicubicDx_eq_hermite, s, CornerScheme.toCornerData, dirFx, dirFy,
      dh00, dh01, dh10, dh11, h00, h01, h10, h11, hermiteH]; ring
  have hidY : bicubicDy s.toCornerData x y = -(1 / 2) + 1 / 2 * y ^ 2 * (1 - hermiteH x) -
      1 / 2 * y * (1 - y) * (8 + 3 * x * (2 - x) - 5 * hermiteH x +
        12 * (d - b - 1) * hermiteH x + 12 * (c - a - 1) * (1 - hermiteH x)) := by
    simp only [bicubicDy_eq_hermite, s, CornerScheme.toCornerData, dirFx, dirFy,
      dh00, dh01, dh10, dh11, h00, h01, h10, h11, hermiteH]; ring
  have hX : (x ≤ 1 / 2 ∧ 2 / 3 ≤ y) → bicubicDx s.toCornerData x y ≤ -(1 / 6) := by
    rintro ⟨hx12, hy23⟩; clear hidY
    have hHy := hermiteH_ge_two_thirds hy23 hy1; obtain ⟨_, hHy1⟩ := hermiteH_mem_unit hy0 hy1
    have h6y : 6 * y ^ 2 * (1 - y) ≤ 2 :=
      (mul_le_mul (by nlinarith : 6 * y ^ 2 ≤ 6) (by linarith : 1 - y ≤ 1 / 3)
        (by linarith) (by norm_num)).trans (by norm_num)
    have hbr : 2 / 3 ≤ hermiteH y + x * (21 * hermiteH y - 12 - 6 * y ^ 2 * (1 - y)) +
        12 * x * ((1 - hermiteH y) * (c - d + 1) + hermiteH y * (a - b - 1)) := by
      have ha : 0 ≤ x * (21 * hermiteH y - 12 - 6 * y ^ 2 * (1 - y)) := mul_nonneg hx0 (by linarith)
      have hb : 0 ≤ 12 * x * ((1 - hermiteH y) * (c - d + 1) + hermiteH y * (a - b - 1)) :=
        mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith)))
      linarith
    linarith [hidX, mul_le_mul (by linarith : 1 / 2 ≤ 1 - x) hbr (by norm_num) (by linarith)]
  have hY : ¬ (x ≤ 1 / 2 ∧ 2 / 3 ≤ y) → bicubicDy s.toCornerData x y ≤ -(1 / 8) := fun hnot => by
    clear hidX; obtain ⟨hhx0, hhx1⟩ := hermiteH_mem_unit hx0 hx1
    have hdrop : 0 ≤ 1 / 2 * y * (1 - y) * (8 + 3 * x * (2 - x) - 5 * hermiteH x +
        12 * (d - b - 1) * hermiteH x + 12 * (c - a - 1) * (1 - hermiteH x)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (by nlinarith [mul_nonneg (by linarith : 0 ≤ 12 * (d - b - 1)) hhx0,
          mul_nonneg (by linarith : 0 ≤ 12 * (c - a - 1)) (by linarith : 0 ≤ 1 - hermiteH x)])
    have htop : 1 / 2 * y ^ 2 * (1 - hermiteH x) ≤ 3 / 8 := by
      rcases lt_or_ge (1 / 2 : ℝ) x with hx_gt | hx_le
      · exact (mul_le_mul (by nlinarith : 1 / 2 * y ^ 2 ≤ 1 / 2)
          (one_sub_hermiteH_le_three_quarters (le_of_lt hx_gt) hx1) (by linarith) (by norm_num)).trans (by norm_num)
      · have : y < 2 / 3 := by by_contra hge; exact hnot ⟨hx_le, le_of_not_gt hge⟩
        exact (mul_le_mul (by nlinarith : 1 / 2 * y ^ 2 ≤ 2 / 9) (by linarith : 1 - hermiteH x ≤ 1)
          (by linarith) (by norm_num)).trans (by norm_num)
    linarith [hidY, hdrop, htop]
  refine ⟨hX, hY, ?_⟩; by_cases hreg : x ≤ 1 / 2 ∧ 2 / 3 ≤ y
  · left; have := hX hreg; rw [abs_of_neg (by linarith)]; linarith
  · right; have := hY hreg; rw [abs_of_neg (by linarith)]; linarith

/-- **FGHS Lemma 4.3, Group 4:** Squares with `(R, U, U, U)` and `c ≥ a + 1, d ≥ b + 1,
c ≥ d + 1, a ≥ b - 1` satisfy `∂ₓf ≤ -1/6` on `[0, 1/2] × [0, 1/3]` and `∂ᵧf ≤ -1/8` outside
`[0, 1/2] × [0, 1/3]`. -/
theorem fghs_group4_bound (c a d b : ℝ) (hca : c ≥ a + 1) (hdb : d ≥ b + 1) (hcd : c ≥ d + 1) (hab : a ≥ b - 1)
    (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let s : CornerScheme := ⟨c, a, d, b, .R, .U, .U, .U⟩
    ((x ≤ 1 / 2 ∧ y ≤ 1 / 3) → bicubicDx s.toCornerData x y ≤ -(1 / 6)) ∧
    (¬ (x ≤ 1 / 2 ∧ y ≤ 1 / 3) → bicubicDy s.toCornerData x y ≤ -(1 / 8)) ∧
    ((1 / 100 : ℝ) < |bicubicDx s.toCornerData x y| ∨ (1 / 100 : ℝ) < |bicubicDy s.toCornerData x y|) := by
  intro s
  have hidX : bicubicDx s.toCornerData x y = -(1 / 2) * (1 - x) *
      ((1 - hermiteH y) + x * (9 - 21 * hermiteH y + 6 * y * (1 - y) ^ 2) +
        12 * x * ((1 - hermiteH y) * (c - d - 1) + hermiteH y * (a - b + 1))) := by
    simp only [bicubicDx_eq_hermite, s, CornerScheme.toCornerData, dirFx, dirFy,
      dh00, dh01, dh10, dh11, h00, h01, h10, h11, hermiteH]; ring
  have hidY : bicubicDy s.toCornerData x y = -(1 / 2) + 1 / 2 * (1 - y) * (1 - hermiteH x) -
      3 / 2 * y * (1 - y) * (3 - x * (2 - x) + 4 * (d - b - 1) * hermiteH x +
        4 * (c - a - 1) * (1 - hermiteH x)) := by
    simp only [bicubicDy_eq_hermite, s, CornerScheme.toCornerData, dirFx, dirFy,
      dh00, dh01, dh10, dh11, h00, h01, h10, h11, hermiteH]; ring
  have hX : (x ≤ 1 / 2 ∧ y ≤ 1 / 3) → bicubicDx s.toCornerData x y ≤ -(1 / 6) := by
    rintro ⟨hx12, hy13⟩; clear hidY
    have hHy := hermiteH_le_one_third hy0 hy13; obtain ⟨hHy0, _⟩ := hermiteH_mem_unit hy0 hy1
    have hbr : 2 / 3 ≤ (1 - hermiteH y) + x * (9 - 21 * hermiteH y + 6 * y * (1 - y) ^ 2) +
        12 * x * ((1 - hermiteH y) * (c - d - 1) + hermiteH y * (a - b + 1)) := by
      have ha : 0 ≤ x * (9 - 21 * hermiteH y + 6 * y * (1 - y) ^ 2) :=
        mul_nonneg hx0 (by nlinarith [mul_nonneg (by linarith : 0 ≤ 6 * y) (sq_nonneg (1 - y))])
      have hb : 0 ≤ 12 * x * ((1 - hermiteH y) * (c - d - 1) + hermiteH y * (a - b + 1)) :=
        mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - hermiteH y)
          (by linarith : 0 ≤ c - d - 1)) (mul_nonneg hHy0 (by linarith)))
      linarith
    linarith [hidX, mul_le_mul (by linarith : 1 / 2 ≤ 1 - x) hbr (by norm_num) (by linarith)]
  have hY : ¬ (x ≤ 1 / 2 ∧ y ≤ 1 / 3) → bicubicDy s.toCornerData x y ≤ -(1 / 8) := fun hnot => by
    clear hidX; obtain ⟨hhx0, hhx1⟩ := hermiteH_mem_unit hx0 hx1
    have hdrop : 0 ≤ 3 / 2 * y * (1 - y) * (3 - x * (2 - x) + 4 * (d - b - 1) * hermiteH x +
        4 * (c - a - 1) * (1 - hermiteH x)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (by nlinarith [sq_nonneg (1 - x), mul_nonneg (by linarith : 0 ≤ 4 * (d - b - 1)) hhx0,
          mul_nonneg (by linarith : 0 ≤ 4 * (c - a - 1)) (by linarith : 0 ≤ 1 - hermiteH x)])
    have htop : 1 / 2 * (1 - y) * (1 - hermiteH x) ≤ 3 / 8 := by
      rcases lt_or_ge (1 / 2 : ℝ) x with hx_gt | hx_le
      · exact (mul_le_mul (by linarith : 1 / 2 * (1 - y) ≤ 1 / 2)
          (one_sub_hermiteH_le_three_quarters (le_of_lt hx_gt) hx1) (by linarith) (by norm_num)).trans (by norm_num)
      · have : 1 / 3 < y := by by_contra hle; exact hnot ⟨hx_le, le_of_not_gt hle⟩
        exact (mul_le_mul (by linarith : 1 / 2 * (1 - y) ≤ 1 / 3) (by linarith : 1 - hermiteH x ≤ 1)
          (by linarith) (by norm_num)).trans (by norm_num)
    linarith [hidY, hdrop, htop]
  refine ⟨hX, hY, ?_⟩; by_cases hreg : x ≤ 1 / 2 ∧ y ≤ 1 / 3
  · left; have := hX hreg; rw [abs_of_neg (by linarith)]; linarith
  · right; have := hY hreg; rw [abs_of_neg (by linarith)]; linarith

/-- **FGHS Lemma 4.3, Boundary Cases (i)–(iii) on left edge `x = 0, y ∈ [0, 1]`:**
Every boundary left edge `(R, R)`, `(U, U)`/`(D, D)` with edge difference `≥ 1`, or `(U, R)`
with `c ≥ a + 1` avoids `(1/100)`-KKT points along `x = 0`! -/
theorem fghs_boundary_left_cases (c a d b : ℝ) (d10 d11 : CardinalDir) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (bicubicDx (CornerScheme.mk c a d b .R .R d10 d11).toCornerData 0 y = -(1 / 2)) ∧
    (c ≥ a + 1 → bicubicDy (CornerScheme.mk c a d b .U .U d10 d11).toCornerData 0 y ≤ -(1 / 2)) ∧
    (a ≥ c + 1 → 1 / 2 ≤ bicubicDy (CornerScheme.mk c a d b .D .D d10 d11).toCornerData 0 y) ∧
    (c ≥ a + 1 →
      ((1 / 2 ≤ y → bicubicDx (CornerScheme.mk c a d b .U .R d10 d11).toCornerData 0 y ≤ -(1 / 4)) ∧
       (y ≤ 1 / 2 → bicubicDy (CornerScheme.mk c a d b .U .R d10 d11).toCornerData 0 y ≤ -(1 / 4)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [bicubicDx_eq_hermite, CornerScheme.toCornerData, dirFx, dirFy,
      dh00, dh01, dh10, dh11, h00, h01, h10, h11]; ring
  · intro hca
    have hid : bicubicDy (CornerScheme.mk c a d b .U .U d10 d11).toCornerData 0 y =
        -(1 / 2) - 3 * (2 * c - 2 * a - 1) * (1 - y) * y := by
      simp only [bicubicDy_eq_hermite, CornerScheme.toCornerData, dirFx, dirFy,
        dh00, dh01, dh10, dh11, h00, h01, h10, h11]; ring
    linarith [hid, mul_nonneg (mul_nonneg (by linarith : 0 ≤ 3 * (2 * c - 2 * a - 1)) (by linarith : 0 ≤ 1 - y)) hy0]
  · intro hac
    have hid : bicubicDy (CornerScheme.mk c a d b .D .D d10 d11).toCornerData 0 y =
        1 / 2 + 3 * (2 * a - 2 * c - 1) * (1 - y) * y := by
      simp only [bicubicDy_eq_hermite, CornerScheme.toCornerData, dirFx, dirFy,
        dh00, dh01, dh10, dh11, h00, h01, h10, h11]; ring
    linarith [hid, mul_nonneg (mul_nonneg (by linarith : 0 ≤ 3 * (2 * a - 2 * c - 1)) (by linarith : 0 ≤ 1 - y)) hy0]
  · intro hca
    have hidX : bicubicDx (CornerScheme.mk c a d b .U .R d10 d11).toCornerData 0 y = -(1 / 2) * hermiteH y := by
      simp only [bicubicDx_eq_hermite, CornerScheme.toCornerData, dirFx, dirFy,
        dh00, dh01, dh10, dh11, h00, h01, h10, h11, hermiteH]; ring
    have hidY : bicubicDy (CornerScheme.mk c a d b .U .R d10 d11).toCornerData 0 y =
        -(1 / 2) * (1 - y) * (1 + 3 * (4 * c - 4 * a - 1) * y) := by
      simp only [bicubicDy_eq_hermite, CornerScheme.toCornerData, dirFx, dirFy,
        dh00, dh01, dh10, dh11, h00, h01, h10, h11]; ring
    refine ⟨fun hy => by linarith [hermiteH_ge_half hy hy1], fun hy => ?_⟩
    linarith [hidY, mul_le_mul (by linarith : 1 / 2 ≤ 1 - y)
      (by linarith [mul_nonneg (by linarith : 0 ≤ 3 * (4 * c - 4 * a - 1)) hy0] : 1 ≤ 1 + 3 * (4 * c - 4 * a - 1) * y)
      (by norm_num) (by linarith)]

/-! ## Section 5: Value Regimes, Verified Tile Bank, and `Either(EoL, Iter) → 2D-KKT` -/

/-- Five FGHS value-regime colors ordered `B < G < K < O < R` (Section 4.1.2). -/
inductive RegimeColor : Type where
  | B : RegimeColor -- Blue regime: `x - y - 2N - 20`.
  | G : RegimeColor -- Green regime: `-x - y - 10`.
  | K : RegimeColor -- Black environment regime: `x + y`.
  | O : RegimeColor -- Orange regime: `-x - y + 4N + 10`.
  | R : RegimeColor -- Red regime: `x - y + 4N + 20`.
  deriving DecidableEq, Repr
/-- Monotone integer rank of a `RegimeColor` (`B=0, G=1, K=2, O=3, R=4`). -/
def RegimeColor.rank : RegimeColor → Nat | .B => 0 | .G => 1 | .K => 2 | .O => 3 | .R => 4
/-- Case-B `180°` color involution `{B ↔ R, G ↔ O, K ↔ K}` (FGHS Section 4.1.4). -/
def RegimeColor.swap : RegimeColor → RegimeColor | .B => .R | .G => .O | .K => .K | .O => .G | .R => .B
/-- Vertex color-direction pair `(col, dir)` at a grid corner. -/
abbrev ColorCorner := RegimeColor × CardinalDir
/-- Exact FGHS Section 4.1.2 potential height at integer grid coordinates `(x, y)` on
`{0, ..., N}²`. -/
noncomputable def regimeVal (N : Nat) (c : RegimeColor) (x y : Nat) : ℝ :=
  match c with
  | .R => (x : ℝ) - (y : ℝ) + 4 * (N : ℝ) + 20 | .O => -(x : ℝ) - (y : ℝ) + 4 * (N : ℝ) + 10
  | .K => (x : ℝ) + (y : ℝ) | .G => -(x : ℝ) - (y : ℝ) - 10 | .B => (x : ℝ) - (y : ℝ) - 2 * (N : ℝ) - 20
/-- Uniform `|val| ≤ 8 * N` height bound across `{0, ..., N}²` for `10 ≤ N`. -/
theorem regimeVal_abs_le {N x y : Nat} (hN : 10 ≤ N) (hx : x ≤ N) (hy : y ≤ N)
    (c : RegimeColor) : |regimeVal N c x y| ≤ 8 * (N : ℝ) := by
  have hNR : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hxR : (0 : ℝ) ≤ x ∧ (x : ℝ) ≤ N := ⟨Nat.cast_nonneg x, by exact_mod_cast hx⟩
  have hyR : (0 : ℝ) ≤ y ∧ (y : ℝ) ≤ N := ⟨Nat.cast_nonneg y, by exact_mod_cast hy⟩
  cases c <;> simp only [regimeVal] <;> rw [abs_le] <;> constructor <;> linarith
/-- Exact integer difference `(val c x₁ y₁ - val c x₂ y₂)` for same-color corners separated by
`Δx = x₂ - x₁, Δy = y₂ - y₁`. -/
def sameColorSlopeDiff (c : RegimeColor) (dx dy : Int) : Int :=
  match c with | .K => -(dx + dy) | .G | .O => dx + dy | .B | .R => -dx + dy
/-- Decidable universal lower-bound check for `(-1)^neg * (val₁ - val₂) ≥ rhs` across all
unit-adjacent pairs `(x₁, y₁), (x₂, y₂) ∈ {0, ..., N}²` (`10 ≤ N`, `rhs ≤ 8`). -/
def colorDiffGeBool (neg : Bool) (rhs : Int) (c₁ : RegimeColor) (dx₁ dy₁ : Int)
    (c₂ : RegimeColor) (dx₂ dy₂ : Int) : Bool :=
  if neg then
    if c₁.rank < c₂.rank then decide (rhs ≤ 8) else if c₂.rank < c₁.rank then false
    else decide (rhs ≤ sameColorSlopeDiff c₂ (dx₁ - dx₂) (dy₁ - dy₂))
  else
    if c₂.rank < c₁.rank then decide (rhs ≤ 8) else if c₁.rank < c₂.rank then false
    else decide (rhs ≤ sameColorSlopeDiff c₁ (dx₂ - dx₁) (dy₂ - dy₁))
private def boolInt : Bool → Int | false => 0 | true => 1
private def boolNat : Bool → Nat | false => 0 | true => 1
private theorem colorDiffGePos_sound {N x₁ y₁ x₂ y₂ : Nat} (hN : 10 ≤ N)
    (hx₁ : x₁ ≤ N) (hy₁ : y₁ ≤ N) (hx₂ : x₂ ≤ N) (hy₂ : y₂ ≤ N)
    {dx₁ dy₁ dx₂ dy₂ rhs : Int} (hrhs : rhs ≤ 8)
    (hdx : (x₂ : Int) - x₁ = dx₂ - dx₁) (hdy : (y₂ : Int) - y₁ = dy₂ - dy₁)
    (hxa : |(x₁ : ℝ) - x₂| ≤ 1) (hya : |(y₁ : ℝ) - y₂| ≤ 1)
    {c₁ c₂ : RegimeColor} (hchk : colorDiffGeBool false rhs c₁ dx₁ dy₁ c₂ dx₂ dy₂ = true) :
    (rhs : ℝ) ≤ regimeVal N c₁ x₁ y₁ - regimeVal N c₂ x₂ y₂ := by
  have hNR : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx₁R : (0 : ℝ) ≤ x₁ ∧ (x₁ : ℝ) ≤ N := ⟨Nat.cast_nonneg _, by exact_mod_cast hx₁⟩
  have hy₁R : (0 : ℝ) ≤ y₁ ∧ (y₁ : ℝ) ≤ N := ⟨Nat.cast_nonneg _, by exact_mod_cast hy₁⟩
  have hx₂R : (0 : ℝ) ≤ x₂ ∧ (x₂ : ℝ) ≤ N := ⟨Nat.cast_nonneg _, by exact_mod_cast hx₂⟩
  have hy₂R : (0 : ℝ) ≤ y₂ ∧ (y₂ : ℝ) ≤ N := ⟨Nat.cast_nonneg _, by exact_mod_cast hy₂⟩
  have hx_bd : -(1 : ℝ) ≤ (x₁ : ℝ) - x₂ ∧ (x₁ : ℝ) - x₂ ≤ 1 := abs_le.mp hxa
  have hy_bd : -(1 : ℝ) ≤ (y₁ : ℝ) - y₂ ∧ (y₁ : ℝ) - y₂ ≤ 1 := abs_le.mp hya
  have hrhsR : (rhs : ℝ) ≤ 8 := by exact_mod_cast hrhs
  have hdxR : (x₂ : ℝ) - x₁ = (dx₂ : ℝ) - dx₁ := by exact_mod_cast hdx
  have hdyR : (y₂ : ℝ) - y₁ = (dy₂ : ℝ) - dy₁ := by exact_mod_cast hdy
  have hsame : ∀ c : RegimeColor,
      (rhs : ℝ) ≤ ((sameColorSlopeDiff c (dx₂ - dx₁) (dy₂ - dy₁) : Int) : ℝ) →
      (rhs : ℝ) ≤ regimeVal N c x₁ y₁ - regimeVal N c x₂ y₂ := fun c hc => by
    cases c <;> simp only [sameColorSlopeDiff] at hc <;> push_cast at hc <;> simp only [regimeVal] <;> linarith
  cases c₁ <;> cases c₂ <;> simp only [colorDiffGeBool, RegimeColor.rank,
    Bool.false_eq_true, ↓reduceIte] at hchk <;> first
    | exact absurd hchk Bool.false_ne_true
    | (simp only [regimeVal]; linarith)
    | exact hsame _ (by exact_mod_cast of_decide_eq_true hchk)
private theorem colorDiffGeBool_sound {N ix iy : Nat} (hN : 10 ≤ N) (hix : ix + 1 ≤ N) (hiy : iy + 1 ≤ N)
    (neg ox₁ oy₁ ox₂ oy₂ : Bool) {rhs : Int} (hrhs : rhs ≤ 8) {c₁ c₂ : RegimeColor}
    (hchk : colorDiffGeBool neg rhs c₁ (boolInt ox₁) (boolInt oy₁) c₂ (boolInt ox₂) (boolInt oy₂) = true) :
    (rhs : ℝ) ≤ (if neg then -1 else 1) *
      (regimeVal N c₁ (ix + boolNat ox₁) (iy + boolNat oy₁) -
       regimeVal N c₂ (ix + boolNat ox₂) (iy + boolNat oy₂)) := by
  have hx₁ : ix + boolNat ox₁ ≤ N := by cases ox₁ <;> simp [boolNat] <;> omega
  have hy₁ : iy + boolNat oy₁ ≤ N := by cases oy₁ <;> simp [boolNat] <;> omega
  have hx₂ : ix + boolNat ox₂ ≤ N := by cases ox₂ <;> simp [boolNat] <;> omega
  have hy₂ : iy + boolNat oy₂ ≤ N := by cases oy₂ <;> simp [boolNat] <;> omega
  have hdiff : ∀ (base : Nat) (a b : Bool),
      ((base + boolNat b : Nat) : Int) - (base + boolNat a : Nat) = boolInt b - boolInt a ∧
      |((base + boolNat a : Nat) : ℝ) - (base + boolNat b : Nat)| ≤ 1 := fun base a b =>
    ⟨by cases a <;> cases b <;> simp only [boolNat, boolInt] <;> omega,
     by cases a <;> cases b <;>
          simp only [boolNat, Nat.add_zero, Nat.cast_add, Nat.cast_one] <;>
          rw [abs_le] <;> constructor <;> linarith⟩
  cases neg
  · obtain ⟨hdx, hxa⟩ := hdiff ix ox₁ ox₂; obtain ⟨hdy, hya⟩ := hdiff iy oy₁ oy₂
    simpa using colorDiffGePos_sound hN hx₁ hy₁ hx₂ hy₂ hrhs hdx hdy hxa hya hchk
  · obtain ⟨hd2, hxa2⟩ := hdiff ix ox₂ ox₁; obtain ⟨hy2, hya2⟩ := hdiff iy oy₂ oy₁
    have hpos := colorDiffGePos_sound hN hx₂ hy₂ hx₁ hy₁ hrhs hd2 hy2 hxa2 hya2 hchk; simp only [↓reduceIte]; linarith

/-- Symbolic corner inside a transformed unit square tracking original local coordinates
`(ox, oy) ∈ {false, true}²`, color, and transformed cardinal direction. -/
structure SymCorner where
  col : RegimeColor -- Underlying color regime.
  ox : Bool -- Original local `x ∈ {0, 1}` coordinate flag.
  oy : Bool -- Original local `y ∈ {0, 1}` coordinate flag.
  dir : CardinalDir -- Cardinal direction after applying dihedral/negation symmetries.
  deriving DecidableEq, Repr

/-- Symbolic unit square carrying four transformed corners `(c, a, d, b)` and sign flag. -/
structure SymSquare where
  c : SymCorner -- Corner `(0, 0)` data.
  a : SymCorner -- Corner `(0, 1)` data.
  d : SymCorner -- Corner `(1, 0)` data.
  b : SymCorner -- Corner `(1, 1)` data.
  neg : Bool -- Whether objective values were negated (`true` for `-1`).
  deriving DecidableEq, Repr

/-- Elementary symmetry generator (`Y` vertical reflection, `S` diagonal swap, `N` negation). -/
inductive SymStep : Type where
  | Y : SymStep -- Vertical reflection `y ↦ 1 - y`.
  | S : SymStep -- Diagonal reflection `(x, y) ↦ (y, x)`.
  | N : SymStep -- Objective negation `f ↦ -f`.
  deriving DecidableEq, Repr
/-- Apply a single symmetry step to a `SymSquare`. -/
def SymSquare.applyStep (s : SymSquare) : SymStep → SymSquare
  | .Y =>
    { c := { s.a with dir := s.a.dir.flipY }, a := { s.c with dir := s.c.dir.flipY }
      d := { s.b with dir := s.b.dir.flipY }, b := { s.d with dir := s.d.dir.flipY }, neg := s.neg }
  | .S =>
    { c := { s.c with dir := s.c.dir.swapXY }, a := { s.d with dir := s.d.dir.swapXY }
      d := { s.a with dir := s.a.dir.swapXY }, b := { s.b with dir := s.b.dir.swapXY }, neg := s.neg }
  | .N =>
    { c := { s.c with dir := s.c.dir.neg }, a := { s.a with dir := s.a.dir.neg }
      d := { s.d with dir := s.d.dir.neg }, b := { s.b with dir := s.b.dir.neg }, neg := !s.neg }
/-- Apply a list of symmetry generators from left to right. -/
def SymSquare.applyOps (s : SymSquare) : List SymStep → SymSquare
  | [] => s | op :: rest => (s.applyStep op).applyOps rest
/-- Realize a `SymSquare` at grid cell `(ix, iy)` inside resolution `N`. -/
noncomputable def SymSquare.eval (s : SymSquare) (N ix iy : Nat) : CornerScheme where
  c := (if s.neg then -1 else 1) * regimeVal N s.c.col (ix + boolNat s.c.ox) (iy + boolNat s.c.oy)
  a := (if s.neg then -1 else 1) * regimeVal N s.a.col (ix + boolNat s.a.ox) (iy + boolNat s.a.oy)
  d := (if s.neg then -1 else 1) * regimeVal N s.d.col (ix + boolNat s.d.ox) (iy + boolNat s.d.oy)
  b := (if s.neg then -1 else 1) * regimeVal N s.b.col (ix + boolNat s.b.ox) (iy + boolNat s.b.oy)
  d00 := s.c.dir; d01 := s.a.dir; d10 := s.d.dir; d11 := s.b.dir
private theorem sym_applyStep_noInterior {s : SymSquare} (op : SymStep) {N ix iy : Nat}
    (h : NoInteriorEpsKKT ((s.applyStep op).eval N ix iy).toCornerData (1 / 100)) :
    NoInteriorEpsKKT (s.eval N ix iy).toCornerData (1 / 100) := by
  cases op
  · exact noInteriorEpsKKT_reflectY h
  · exact noInteriorEpsKKT_swapXY h
  · refine noInteriorEpsKKT_negate ?_; have heq : (s.eval N ix iy).negate = (s.applyStep .N).eval N ix iy := by
      cases hn : s.neg <;> simp [SymSquare.eval, SymSquare.applyStep, CornerScheme.negate, hn]
    rwa [heq]
private theorem sym_applyOps_noInterior {ops : List SymStep} {s : SymSquare} {N ix iy : Nat}
    (h : NoInteriorEpsKKT ((s.applyOps ops).eval N ix iy).toCornerData (1 / 100)) :
    NoInteriorEpsKKT (s.eval N ix iy).toCornerData (1 / 100) := by
  induction ops generalizing s with
  | nil => exact h | cons op rest ih => exact sym_applyStep_noInterior op (ih h)
private def symGe (neg : Bool) (rhs : Int) (p q : SymCorner) : Bool :=
  colorDiffGeBool neg rhs p.col (boolInt p.ox) (boolInt p.oy) q.col (boolInt q.ox) (boolInt q.oy)
/-- Check whether `s : SymSquare` directly satisfies FGHS Group 1, 2, 3, or 4. -/
def SymSquare.matchesGroup1234 (s : SymSquare) : Bool :=
  match s.c.dir, s.a.dir, s.d.dir, s.b.dir with
  | .R, .R, .R, .R => symGe s.neg 1 s.a s.b && symGe s.neg 1 s.c s.d
  | .U, .R, .U, .R =>
      symGe s.neg 1 s.a s.b && symGe s.neg 1 s.c s.a &&
      symGe s.neg 1 s.d s.b && symGe s.neg (-1) s.c s.d
  | .U, .R, .U, .U =>
      symGe s.neg 1 s.a s.b && symGe s.neg 1 s.c s.a &&
      symGe s.neg 1 s.d s.b && symGe s.neg (-1) s.c s.d
  | .R, .U, .U, .U =>
      symGe s.neg 1 s.c s.a && symGe s.neg 1 s.d s.b &&
      symGe s.neg 1 s.c s.d && symGe s.neg (-1) s.a s.b
  | _, _, _, _ => false
/-- Deterministic O(1) symmetry selector mapping raw corner directions into FGHS Groups 1–4. -/
def selectSymOps : CardinalDir → CardinalDir → CardinalDir → CardinalDir → List SymStep
  | .R, .R, .R, .U => [.Y, .S, .Y, .N] | .R, .R, .R, .D => [.Y, .S] | .R, .R, .U, .R => [.S]
  | .R, .R, .U, .U => [.S]             | .R, .R, .D, .R => [.S, .Y, .N] | .R, .R, .D, .D => [.Y, .S]
  | .R, .U, .R, .R => [.Y, .S, .Y, .N] | .R, .U, .R, .U => [.S, .Y, .S, .Y, .N]
  | .R, .D, .R, .R => [.Y, .S]         | .R, .D, .R, .D => [.Y]     | .R, .D, .D, .D => [.Y]
  | .L, .L, .L, .L => [.S, .Y, .S]     | .L, .L, .L, .U => [.Y, .S, .N] | .L, .L, .L, .D => [.Y, .S, .Y]
  | .L, .L, .U, .L => [.S, .Y]         | .L, .L, .U, .U => [.Y, .S, .N] | .L, .L, .D, .L => [.S, .N]
  | .L, .L, .D, .D => [.S, .N]         | .L, .U, .L, .L => [.Y, .S, .N] | .L, .U, .L, .U => [.Y, .N]
  | .L, .U, .U, .U => [.Y, .N]         | .L, .D, .L, .L => [.Y, .S, .Y] | .L, .D, .L, .D => [.S, .Y, .S, .Y]
  | .L, .D, .D, .D => [.N]             | .U, .R, .R, .R => [.S]     | .U, .L, .L, .L => [.S, .Y]
  | .U, .L, .U, .L => [.S, .Y, .S]     | .U, .L, .U, .U => [.Y, .N] | .U, .U, .R, .R => [.Y, .S, .Y, .N]
  | .U, .U, .R, .U => [.S, .Y, .S, .Y, .N] | .U, .U, .L, .L => [.S, .Y] | .U, .U, .L, .U => [.S, .Y, .S]
  | .U, .U, .U, .R => [.S, .Y, .S, .Y, .N] | .U, .U, .U, .L => [.S, .Y, .S] | .U, .U, .U, .U => [.S]
  | .D, .R, .R, .R => [.S, .Y, .N]     | .D, .R, .D, .R => [.S, .Y, .S, .N] | .D, .R, .D, .D => [.Y]
  | .D, .L, .L, .L => [.S, .N]         | .D, .L, .D, .L => [.N]     | .D, .L, .D, .D => [.N]
  | .D, .D, .R, .R => [.S, .Y, .N]     | .D, .D, .R, .D => [.S, .Y, .S, .N] | .D, .D, .L, .L => [.Y, .S, .Y]
  | .D, .D, .L, .D => [.S, .Y, .S, .Y] | .D, .D, .D, .R => [.S, .Y, .S, .N] | .D, .D, .D, .L => [.S, .Y, .S, .Y]
  | .D, .D, .D, .D => [.Y, .S]         | _, _, _, _ => []
/-- Build an initial untransformed `SymSquare` from four `ColorCorner`s `(0,0),(0,1),(1,0),(1,1)`. -/
def SymSquare.ofRaw (c00 c01 c10 c11 : ColorCorner) : SymSquare where
  c := ⟨c00.1, false, false, c00.2⟩; a := ⟨c01.1, false, true, c01.2⟩
  d := ⟨c10.1, true, false, c10.2⟩; b := ⟨c11.1, true, true, c11.2⟩; neg := false
/-- Decidable check that a small square `(c00, c01, c10, c11)` has zero interior `(1/100)`-KKT
points under FGHS Symmetries + Groups 1–4. -/
def colorSquareValid (c00 c01 c10 c11 : ColorCorner) : Bool :=
  ((SymSquare.ofRaw c00 c01 c10 c11).applyOps (selectSymOps c00.2 c01.2 c10.2 c11.2)).matchesGroup1234
/-- Soundness of `colorSquareValid`: any square passing `colorSquareValid` satisfies
`NoInteriorEpsKKT` everywhere on `[0, 1]²` whenever `10 ≤ N` and `ix + 1 ≤ N, iy + 1 ≤ N`. -/
theorem colorSquareValid_sound {c00 c01 c10 c11 : ColorCorner}
    (hv : colorSquareValid c00 c01 c10 c11 = true) {N ix iy : Nat}
    (hN : 10 ≤ N) (hix : ix + 1 ≤ N) (hiy : iy + 1 ≤ N) :
    NoInteriorEpsKKT ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix iy).toCornerData (1 / 100) := by
  let ops := selectSymOps c00.2 c01.2 c10.2 c11.2
  refine sym_applyOps_noInterior (ops := ops) ?_; set t := (SymSquare.ofRaw c00 c01 c10 c11).applyOps ops
  have hm : t.matchesGroup1234 = true := hv
  have hge : ∀ {rhs : Int} (hrhs : rhs ≤ 8) (p q : SymCorner), symGe t.neg rhs p q = true →
      (if t.neg then -1 else 1) * regimeVal N q.col (ix + boolNat q.ox) (iy + boolNat q.oy) + (rhs : ℝ) ≤
      (if t.neg then -1 else 1) * regimeVal N p.col (ix + boolNat p.ox) (iy + boolNat p.oy) :=
    fun hrhs p q hpq => by linarith [colorDiffGeBool_sound hN hix hiy t.neg p.ox p.oy q.ox q.oy hrhs hpq]
  rcases h1 : t.c.dir <;> rcases h2 : t.a.dir <;> rcases h3 : t.d.dir <;> rcases h4 : t.b.dir <;>
    simp only [SymSquare.matchesGroup1234, h1, h2, h3, h4, Bool.and_eq_true] at hm
  all_goals try exact absurd hm Bool.false_ne_true
  · obtain ⟨hab, hcd⟩ := hm; intro x y hx0 hx1 hy0 hy1; left
    simpa [SymSquare.eval, h1, h2, h3, h4] using (fghs_group1_bound _ _ _ _
      (by simpa using hge (by decide : (1 : Int) ≤ 8) t.a t.b hab)
      (by simpa using hge (by decide : (1 : Int) ≤ 8) t.c t.d hcd) x y hx0 hx1 hy0 hy1).2
  · obtain ⟨⟨⟨hca, hdb⟩, hcd⟩, hab⟩ := hm; intro x y hx0 hx1 hy0 hy1
    simpa [SymSquare.eval, h1, h2, h3, h4] using (fghs_group4_bound _ _ _ _
      (by simpa using hge (by decide : (1 : Int) ≤ 8) t.c t.a hca)
      (by simpa using hge (by decide : (1 : Int) ≤ 8) t.d t.b hdb)
      (by simpa using hge (by decide : (1 : Int) ≤ 8) t.c t.d hcd)
      (by simpa using hge (by decide : (-1 : Int) ≤ 8) t.a t.b hab) x y hx0 hx1 hy0 hy1).2.2
  · obtain ⟨⟨⟨hab, hca⟩, hdb⟩, hcd⟩ := hm; intro x y hx0 hx1 hy0 hy1
    simpa [SymSquare.eval, h1, h2, h3, h4] using (fghs_group2_bound _ _ _ _
      (by simpa using hge (by decide : (1 : Int) ≤ 8) t.a t.b hab)
      (by simpa using hge (by decide : (1 : Int) ≤ 8) t.c t.a hca)
      (by simpa using hge (by decide : (1 : Int) ≤ 8) t.d t.b hdb)
      (by simpa using hge (by decide : (-1 : Int) ≤ 8) t.c t.d hcd) x y hx0 hx1 hy0 hy1).2.2
  · obtain ⟨⟨⟨hab, hca⟩, hdb⟩, hcd⟩ := hm; intro x y hx0 hx1 hy0 hy1
    simpa [SymSquare.eval, h1, h2, h3, h4] using (fghs_group3_bound _ _ _ _
      (by simpa using hge (by decide : (1 : Int) ≤ 8) t.a t.b hab)
      (by simpa using hge (by decide : (1 : Int) ≤ 8) t.c t.a hca)
      (by simpa using hge (by decide : (1 : Int) ≤ 8) t.d t.b hdb)
      (by simpa using hge (by decide : (-1 : Int) ≤ 8) t.c t.d hcd) x y hx0 hx1 hy0 hy1).2.2
private theorem left_edge_cases_generic (sc : CornerScheme) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hcond : (sc.d00 = .R ∧ sc.d01 = .R) ∨ (sc.d00 = .U ∧ sc.d01 = .U ∧ sc.c ≥ sc.a + 1) ∨
      (sc.d00 = .D ∧ sc.d01 = .D ∧ sc.a ≥ sc.c + 1) ∨ (sc.d00 = .U ∧ sc.d01 = .R ∧ sc.c ≥ sc.a + 1) ∨
      (sc.d00 = .R ∧ sc.d01 = .D ∧ sc.a ≥ sc.c + 1)) :
    bicubicDx sc.toCornerData 0 y < -(1 / 100) ∨ (1 / 100 : ℝ) < |bicubicDy sc.toCornerData 0 y| := by
  have hL := fghs_boundary_left_cases sc.c sc.a sc.d sc.b sc.d10 sc.d11 y hy0 hy1
  rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2, hca⟩ | ⟨h1, h2, hac⟩ | ⟨h1, h2, hca⟩ | ⟨h1, h2, hac⟩
  · left; have : bicubicDx sc.toCornerData 0 y = -(1 / 2) := by simpa [CornerScheme.toCornerData, h1, h2] using hL.1
    linarith
  · right; have hdy : bicubicDy sc.toCornerData 0 y ≤ -(1 / 2) := by
      simpa [CornerScheme.toCornerData, h1, h2] using hL.2.1 hca
    rw [abs_of_neg (by linarith)]; linarith
  · right; have hdy : 1 / 2 ≤ bicubicDy sc.toCornerData 0 y := by
      simpa [CornerScheme.toCornerData, h1, h2] using hL.2.2.1 hac
    rw [abs_of_nonneg (by linarith)]; linarith
  · have hb := hL.2.2.2 hca; rcases le_or_gt (1 / 2 : ℝ) y with hyh | hyh
    · left; have : bicubicDx sc.toCornerData 0 y ≤ -(1 / 4) := by
        simpa [CornerScheme.toCornerData, h1, h2] using hb.1 hyh
      linarith
    · right; have : bicubicDy sc.toCornerData 0 y ≤ -(1 / 4) := by
        simpa [CornerScheme.toCornerData, h1, h2] using hb.2 (le_of_lt hyh)
      rw [abs_of_neg (by linarith)]; linarith
  · let s0 : CornerScheme := ⟨sc.c, sc.a, sc.d, sc.b, .R, .D, sc.d10, sc.d11⟩; let sRef := s0.reflectY
    have hbd := (fghs_boundary_left_cases sRef.c sRef.a sRef.d sRef.b sRef.d10 sRef.d11 (1 - y)
      (by linarith) (by linarith)).2.2.2 (by simpa [sRef, s0, CornerScheme.reflectY] using hac)
    have hrf := bicubic_reflectY s0 0 (1 - y)
    have hs0 : sc.toCornerData = s0.toCornerData := by simp [CornerScheme.toCornerData, s0, h1, h2]
    have hdx_eq : bicubicDx sc.toCornerData 0 y = bicubicDx sRef.toCornerData 0 (1 - y) := by
      rw [hs0]; simpa [sRef, show 1 - (1 - y) = y by ring] using hrf.2.1.symm
    have hdy_eq : bicubicDy sc.toCornerData 0 y = -bicubicDy sRef.toCornerData 0 (1 - y) := by
      rw [hs0]; have := hrf.2.2; rw [show 1 - (1 - y) = y by ring] at this; linarith
    simp only [sRef, s0, CornerScheme.reflectY, CardinalDir.flipY] at hbd; rcases le_or_gt (1 / 2 : ℝ) y with hyh | hyh
    · right; have hdy : bicubicDy sRef.toCornerData 0 (1 - y) ≤ -(1 / 4) := hbd.2 (by linarith)
      rw [hdy_eq, abs_neg, abs_of_neg (by linarith)]; linarith
    · left; have hdx : bicubicDx sRef.toCornerData 0 (1 - y) ≤ -(1 / 4) := hbd.1 (by linarith); linarith
/-- Boundary checker for left edge `x = 0` (`p` at `(0, iy)`, `q` at `(0, iy + 1)`). -/
def leftEdgeSafeBool (p q : ColorCorner) : Bool :=
  (p.2 == .R && q.2 == .R) || (p.2 == .U && q.2 == .U && colorDiffGeBool false 1 p.1 0 0 q.1 0 1) ||
  (p.2 == .D && q.2 == .D && colorDiffGeBool false 1 q.1 0 1 p.1 0 0) ||
  (p.2 == .U && q.2 == .R && colorDiffGeBool false 1 p.1 0 0 q.1 0 1) ||
  (p.2 == .R && q.2 == .D && colorDiffGeBool false 1 q.1 0 1 p.1 0 0)
/-- Boundary checker for bottom edge `y = 0` (`p` at `(ix, 0)`, `q` at `(ix + 1, 0)`). -/
def bottomEdgeSafeBool (p q : ColorCorner) : Bool :=
  let ps := p.2.swapXY; let qs := q.2.swapXY
  (ps == .R && qs == .R) || (ps == .U && qs == .U && colorDiffGeBool false 1 p.1 0 0 q.1 1 0) ||
  (ps == .D && qs == .D && colorDiffGeBool false 1 q.1 1 0 p.1 0 0) ||
  (ps == .U && qs == .R && colorDiffGeBool false 1 p.1 0 0 q.1 1 0) ||
  (ps == .R && qs == .D && colorDiffGeBool false 1 q.1 1 0 p.1 0 0)
/-- Soundness of `leftEdgeSafeBool` along `x = 0, y ∈ [0, 1]`. -/
theorem leftEdgeSafeBool_sound {p q c10 c11 : ColorCorner}
    (hsafe : leftEdgeSafeBool p q = true) {N iy : Nat} (hN : 10 ≤ N) (hiy : iy + 1 ≤ N)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let sc : CornerScheme := ⟨regimeVal N p.1 0 iy, regimeVal N q.1 0 (iy + 1),
      regimeVal N c10.1 1 iy, regimeVal N c11.1 1 (iy + 1), p.2, q.2, c10.2, c11.2⟩
    bicubicDx sc.toCornerData 0 y < -(1 / 100) ∨ (1 / 100 : ℝ) < |bicubicDy sc.toCornerData 0 y| := by
  intro sc; apply left_edge_cases_generic sc hy0 hy1
  simp only [leftEdgeSafeBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsafe
  have hdn : ∀ (oy1 oy2 : Bool) {a b : RegimeColor},
      colorDiffGeBool false 1 a 0 (boolInt oy1) b 0 (boolInt oy2) = true →
      (1 : ℝ) ≤ regimeVal N a 0 (iy + boolNat oy1) - regimeVal N b 0 (iy + boolNat oy2) :=
    fun oy1 oy2 {_ _} hc => by
      have h := colorDiffGeBool_sound (ix := 0) (iy := iy) hN (by omega) hiy false false oy1 false oy2
        (by decide : (1 : Int) ≤ 8) hc
      simpa [boolNat] using h
  dsimp only [sc]; rcases hsafe with (((⟨h1, h2⟩ | ⟨⟨h1, h2⟩, hc⟩) | ⟨⟨h1, h2⟩, hc⟩) | ⟨⟨h1, h2⟩, hc⟩) | ⟨⟨h1, h2⟩, hc⟩
  · exact Or.inl ⟨h1, h2⟩
  · have h := hdn false true hc; simp only [boolNat, Nat.add_zero] at h; exact Or.inr <| Or.inl ⟨h1, h2, by linarith⟩
  · have h := hdn true false hc; simp only [boolNat, Nat.add_zero] at h
    exact Or.inr <| Or.inr <| Or.inl ⟨h1, h2, by linarith⟩
  · have h := hdn false true hc; simp only [boolNat, Nat.add_zero] at h
    exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h1, h2, by linarith⟩
  · have h := hdn true false hc; simp only [boolNat, Nat.add_zero] at h
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨h1, h2, by linarith⟩
/-- Soundness of `bottomEdgeSafeBool` along `y = 0, x ∈ [0, 1]`. -/
theorem bottomEdgeSafeBool_sound {p c01 q c11 : ColorCorner}
    (hsafe : bottomEdgeSafeBool p q = true) {N ix : Nat} (hN : 10 ≤ N) (hix : ix + 1 ≤ N)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let sc : CornerScheme := ⟨regimeVal N p.1 ix 0, regimeVal N c01.1 ix 1,
      regimeVal N q.1 (ix + 1) 0, regimeVal N c11.1 (ix + 1) 1, p.2, c01.2, q.2, c11.2⟩
    bicubicDy sc.toCornerData x 0 < -(1 / 100) ∨ (1 / 100 : ℝ) < |bicubicDx sc.toCornerData x 0| := by
  intro sc; have hsw := bicubic_swapXY sc 0 x
  suffices hgen : bicubicDx sc.swapXY.toCornerData 0 x < -(1 / 100) ∨
      (1 / 100 : ℝ) < |bicubicDy sc.swapXY.toCornerData 0 x| from
    hgen.imp (fun h1 => hsw.2.1 ▸ h1) (fun h2 => hsw.2.2 ▸ h2)
  apply left_edge_cases_generic sc.swapXY hx0 hx1
  simp only [bottomEdgeSafeBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsafe
  have hdn : ∀ (ox1 ox2 : Bool) {a b : RegimeColor},
      colorDiffGeBool false 1 a (boolInt ox1) 0 b (boolInt ox2) 0 = true →
      (1 : ℝ) ≤ regimeVal N a (ix + boolNat ox1) 0 - regimeVal N b (ix + boolNat ox2) 0 :=
    fun ox1 ox2 {_ _} hc => by
      have h := colorDiffGeBool_sound (ix := ix) (iy := 0) hN hix (by omega) false ox1 false ox2 false
        (by decide : (1 : Int) ≤ 8) hc
      simpa [boolNat] using h
  dsimp only [CornerScheme.swapXY, sc]
  rcases hsafe with (((⟨h1, h2⟩ | ⟨⟨h1, h2⟩, hc⟩) | ⟨⟨h1, h2⟩, hc⟩) | ⟨⟨h1, h2⟩, hc⟩) | ⟨⟨h1, h2⟩, hc⟩
  · exact Or.inl ⟨h1, h2⟩
  · have h := hdn false true hc; simp only [boolNat, Nat.add_zero] at h; exact Or.inr <| Or.inl ⟨h1, h2, by linarith⟩
  · have h := hdn true false hc; simp only [boolNat, Nat.add_zero] at h
    exact Or.inr <| Or.inr <| Or.inl ⟨h1, h2, by linarith⟩
  · have h := hdn false true hc; simp only [boolNat, Nat.add_zero] at h
    exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h1, h2, by linarith⟩
  · have h := hdn true false hc; simp only [boolNat, Nat.add_zero] at h
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨h1, h2, by linarith⟩
private theorem right_top_edge_bounds (c : CornerScheme) :
    ((c.d10 = .L ∧ c.d11 = .L) → ∀ y : ℝ, bicubicDx c.toCornerData 1 y = 1 / 2) ∧
    ((c.d01 = .L ∧ c.d11 = .L ∧ c.b ≥ c.a + 1) → ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 / 2 ≤ bicubicDx c.toCornerData x 1) ∧
    ((c.d01 = .D ∧ c.d11 = .L ∧ c.b = c.a + 1) → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (x ≤ 1 / 3 → 1 / 3 ≤ bicubicDy c.toCornerData x 1) ∧ (1 / 3 ≤ x → 1 / 6 ≤ bicubicDx c.toCornerData x 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩ y; simp only [bicubicDx_eq_hermite, CornerScheme.toCornerData, dirFx, dirFy, h1, h2,
      dh00, dh01, dh10, dh11, h00, h01, h10, h11]; ring
  · rintro ⟨h1, h2, hba⟩ x hx0 hx1
    have hid : bicubicDx c.toCornerData x 1 = 1 / 2 + 3 * x * (1 - x) * (2 * (c.b - c.a) - 1) := by
      simp only [bicubicDx_eq_hermite, CornerScheme.toCornerData, dirFx, dirFy, h1, h2,
        dh00, dh01, dh10, dh11, h00, h01, h10, h11]; ring
    have hmul : 0 ≤ 3 * x * (1 - x) * (2 * (c.b - c.a) - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · rintro ⟨h1, h2, hba⟩ x hx0 hx1; have hidY : bicubicDy c.toCornerData x 1 = 1 / 2 * (1 - hermiteH x) := by
      simp only [bicubicDy_eq_hermite, CornerScheme.toCornerData, dirFx, dirFy, h1, h2,
        dh00, dh01, dh10, dh11, h00, h01, h10, h11, hermiteH]; ring
    have hidX : bicubicDx c.toCornerData x 1 = x * (5 - 9 / 2 * x) := by
      simp only [bicubicDx_eq_hermite, CornerScheme.toCornerData, dirFx, dirFy, h1, h2,
        dh00, dh01, dh10, dh11, h00, h01, h10, h11]; rw [hba]; ring
    refine ⟨fun hx => by linarith [hermiteH_le_one_third hx0 hx], fun hx => ?_⟩
    have hmul := mul_le_mul hx (by linarith : 1 / 2 ≤ 5 - 9 / 2 * x) (by norm_num) (by linarith); linarith

/-- Boundary strip patterns along the sides of `9×9` tiles. -/
inductive StripKind : Type where
  | E -- Environment black-left strip.
  | gh -- Horizontal green path `[3:GU, 4:GR, 5:KD]`.
  | gv -- Vertical green path `[3:KD, 4:GR, 5:GU]`.
  | oh -- Horizontal orange path `[3:KD, 4:OR, 5:OU]`.
  | ov -- Vertical orange path `[3:OU, 4:OR, 5:KD]`.
  | ob_v -- Vertical orange-blue path `[4:OU, 5:BU, 6:BU]`.
  | bl_h -- Horizontal blue path `[3:BL, 4:BL, 5:BL]`.
  | e2_left -- Left-domain wall `KD`.
  | e2_top -- Top edge of `E2` `[0:KD, 1..8:KL]`.
  | s_left -- Left wall of origin tile `S` `[0:GR, 1..8:KD]`.
  | s_bot -- Bottom wall of origin tile `S` `[0..3:GR, 4:GU, 5..8:KL]`.
  | or_v -- Symmetric swap-color vertical orange-red path (`180°` of `ob_v`).
  | rd_h -- Symmetric swap-color horizontal red path (`180°` of `bl_h`).
  deriving DecidableEq, Repr
private abbrev cKL : ColorCorner := (.K, .L)
private abbrev cKD : ColorCorner := (.K, .D)
private abbrev cGR : ColorCorner := (.G, .R)
private abbrev cGU : ColorCorner := (.G, .U)
private abbrev cOR : ColorCorner := (.O, .R)
private abbrev cOU : ColorCorner := (.O, .U)
private abbrev cBL : ColorCorner := (.B, .L)
private abbrev cBU : ColorCorner := (.B, .U)
/-- Case-B color swap on a `ColorCorner`. -/
def ColorCorner.swap (p : ColorCorner) : ColorCorner := (p.1.swap, p.2)
/-- Swap a `StripKind` under `180°` rotation and `{O ↔ G, B ↔ R}`. -/
def StripKind.rot180Swap : StripKind → StripKind
  | .E => .E | .gh => .oh | .oh => .gh | .gv => .ov | .ov => .gv
  | .ob_v => .or_v | .or_v => .ob_v | .bl_h => .rd_h | .rd_h => .bl_h | s => s
private def revFin9 : Fin 9 → Fin 9 | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | 6 => 2 | 7 => 1 | 8 => 0
/-- Corner `(col, dir)` at index `i : Fin 9` of strip `s : StripKind`. -/
def stripCorner (s : StripKind) (i : Fin 9) : ColorCorner :=
  let j := (revFin9 i).val
  match s with
  | .E => cKL | .gh => if i.val = 3 then cGU else if i.val = 4 then cGR else if i.val = 5 then cKD else cKL
  | .gv => if i.val = 3 then cKD else if i.val = 4 then cGR else if i.val = 5 then cGU else cKL
  | .oh => if i.val = 3 then cKD else if i.val = 4 then cOR else if i.val = 5 then cOU else cKL
  | .ov => if i.val = 3 then cOU else if i.val = 4 then cOR else if i.val = 5 then cKD else cKL
  | .ob_v => if i.val = 4 then cOU else if i.val = 5 ∨ i.val = 6 then cBU else cKL
  | .bl_h => if 3 ≤ i.val ∧ i.val ≤ 5 then cBL else cKL | .e2_left => cKD
  | .e2_top => if i.val = 0 then cKD else cKL | .s_left => if i.val = 0 then cGR else cKD
  | .s_bot => if i.val ≤ 3 then cGR else if i.val = 4 then cGU else cKL
  | .or_v => (if j = 4 then cOU else if j = 5 ∨ j = 6 then cBU else cKL).swap
  | .rd_h => (if 3 ≤ j ∧ j ≤ 5 then cBL else cKL).swap

/-- Complete 31-tile FGHS `8×8`-cell (`9×9`-vertex) gadget library. -/
inductive TileKind : Type where
  | E1 -- Blank black environment.
  | E2 -- Left-domain wall `x = 0`.
  | S_tile -- Origin corner `B(0, 0)`.
  | G1 | G2 | G3 | G4 -- Green tiles `G1`..`G4`.
  | O1 | O2 | O3 | O4 -- Orange reversed tiles `O1`..`O4`.
  | LA1 | LA2 | LA3 | LA4 | LA5 | LA6 | LAX1 | LAX2 -- Labyrinth A tiles.
  | LB1 | LB2 | LB3 | LB4 | LB5 | LB6 | LBX1 | LBX2 -- Labyrinth B `180°`-rotated tiles.
  | G5_cap | G6_cap | O5_cap | O6_cap -- Solution boundary caps (`EoL` source/sink only).
  deriving DecidableEq, Repr
private abbrev TileRow := Fin 9 → ColorCorner
private def mkRow (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ColorCorner) : TileRow
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8
private def mkTile (r0 r1 r2 r3 r4 r5 r6 r7 r8 : TileRow) : Fin 9 → Fin 9 → ColorCorner
  | x, 0 => r0 x | x, 1 => r1 x | x, 2 => r2 x | x, 3 => r3 x | x, 4 => r4 x
  | x, 5 => r5 x | x, 6 => r6 x | x, 7 => r7 x | x, 8 => r8 x
private def rot180SwapGrid (g : Fin 9 → Fin 9 → ColorCorner) (x y : Fin 9) : ColorCorner :=
  (g (revFin9 x) (revFin9 y)).swap
private def tStile : Fin 9 → Fin 9 → ColorCorner :=
  let rE2 := stripCorner .e2_top; mkTile (mkRow cGR cGR cGR cGR cGU cKL cKL cKL cKL)
    (mkRow cKD cKD cKD cGR cGU cKL cKL cKL cKL) (mkRow cKD cKL cKD cGR cGU cKL cKL cKL cKL)
    (mkRow cKD cKL cKD cGR cGU cGU cGU cGU cGU) (mkRow cKD cKL cKD cGR cGR cGR cGR cGR cGR)
    (mkRow cKD cKL cKD cKD cKD cKD cKD cKD cKD) rE2 rE2 rE2
private def tG3 : Fin 9 → Fin 9 → ColorCorner :=
  let rE := stripCorner .E; let rGV := stripCorner .gv; mkTile rE rE rE (mkRow cGU cGU cGU cGU cGU cGU cKL cKL cKL)
    (mkRow cGR cGR cGR cGR cGR cGU cKL cKL cKL) (mkRow cKD cKD cKD cKD cGR cGU cKL cKL cKL) rGV rGV rGV
private def tG4 : Fin 9 → Fin 9 → ColorCorner :=
  let rE := stripCorner .E; let rGV := stripCorner .gv; mkTile rGV rGV rGV (mkRow cKL cKL cKL cKD cGR cGU cGU cGU cGU)
    (mkRow cKL cKL cKL cKD cGR cGR cGR cGR cGR) (mkRow cKL cKL cKL cKD cKD cKD cKD cKD cKD) rE rE rE
private def tLA4 : Fin 9 → Fin 9 → ColorCorner :=
  let rE := stripCorner .E; let rOB := stripCorner .ob_v; mkTile rOB rOB rOB (mkRow cBL cBL cBL cKL cOU cBU cBU cKL cKL)
    (mkRow cBL cBL cBL cBU cBU cBU cBU cKL cKL) (mkRow cBL cBL cBL cBL cBL cBL cBL cKL cKL) rE rE rE
private def tLA5 : Fin 9 → Fin 9 → ColorCorner :=
  let rOB := stripCorner .ob_v; mkTile rOB rOB rOB (mkRow cKL cKL cKL cKL cOU cBU cBU cBL cBL)
    (mkRow cKL cKL cKL cKL cOU cBU cBU cBL cBL) (mkRow cKL cKL cKL cKL cOU cBU cBL cBL cBL)
    (mkRow cKL cKL cKL cKL cOU cBU cBL cKL cKL) rOB rOB
private def tLA6 : Fin 9 → Fin 9 → ColorCorner :=
  let rE := stripCorner .E; let r3 := mkRow cBL cBL cBL cKL cKL cKL cKL cKL cKL; mkTile rE rE rE r3 r3 r3 rE rE rE
private def tLAX1 : Fin 9 → Fin 9 → ColorCorner :=
  let rE := stripCorner .E; let rOB := stripCorner .ob_v
  mkTile rE rE rE (fun _ => cKD) (fun _ => cOR) (mkRow cOU cOU cOU cOU cOR cOR cOU cOU cOU)
    (mkRow cKL cKL cKL cOU cOU cOR cBU cKL cKL) rOB rOB
private def tLAX2 : Fin 9 → Fin 9 → ColorCorner :=
  let rGV := stripCorner .gv; let rOB := stripCorner .ob_v
  mkTile rGV rGV rGV (mkRow cKD cKD cKD cKD cGR cGU cGU cKL cKL)
    (mkRow cOR cOR cOR cOR cGR cGR cGU cKL cKL) (mkRow cOU cOU cOU cOR cOR cGR cGU cKL cKL)
    (mkRow cKL cKL cOU cOU cOU cGR cGU cKL cKL) rOB rOB
/-- Corner assignment `(x, y) ∈ Fin 9 × Fin 9 → ColorCorner` for every `TileKind`. -/
def tileCorner : TileKind → Fin 9 → Fin 9 → ColorCorner
  | .E1 => fun _ _ => cKL | .E2 => fun x _ => if x.val = 0 then cKD else cKL | .S_tile => tStile
  | .G1 => fun _ y => stripCorner .gh y | .G2 => fun x _ => stripCorner .gv x | .G3 => tG3 | .G4 => tG4
  | .O1 => rot180SwapGrid (fun _ y => stripCorner .gh y) | .O2 => rot180SwapGrid (fun x _ => stripCorner .gv x)
  | .O3 => rot180SwapGrid tG3 | .O4 => rot180SwapGrid tG4 | .LA1 => fun x _ => stripCorner .ob_v x
  | .LA2 => fun x y => if y.val ≤ 4 then stripCorner .ob_v x else cKL | .LA3 => fun _ y => stripCorner .bl_h y
  | .LA4 => tLA4 | .LA5 => tLA5 | .LA6 => tLA6 | .LAX1 => tLAX1 | .LAX2 => tLAX2
  | .LB1 => rot180SwapGrid (fun x _ => stripCorner .ob_v x)
  | .LB2 => rot180SwapGrid (fun x y => if y.val ≤ 4 then stripCorner .ob_v x else cKL)
  | .LB3 => rot180SwapGrid (fun _ y => stripCorner .bl_h y) | .LB4 => rot180SwapGrid tLA4 | .LB5 => rot180SwapGrid tLA5
  | .LB6 => rot180SwapGrid tLA6 | .LBX1 => rot180SwapGrid tLAX1 | .LBX2 => rot180SwapGrid tLAX2
  | .G5_cap => fun x y => if x.val = 8 then stripCorner .gh y else cKL
  | .G6_cap => fun x y => if y.val = 0 then stripCorner .gv x else cKL
  | .O5_cap => fun x y => if x.val = 0 then stripCorner .oh y else cKL
  | .O6_cap => fun x y => if y.val = 8 then stripCorner .ov x else cKL
/-- Outer edge `StripKind` descriptors `(L, R, B, T)` of each `TileKind`. -/
def TileKind.edges : TileKind → StripKind × StripKind × StripKind × StripKind
  | .E1 => (.E, .E, .E, .E) | .E2 => (.e2_left, .E, .e2_top, .e2_top) | .S_tile => (.s_left, .gh, .s_bot, .e2_top)
  | .G1 => (.gh, .gh, .E, .E) | .G2 => (.E, .E, .gv, .gv) | .G3 => (.gh, .E, .E, .gv) | .G4 => (.E, .gh, .gv, .E)
  | .O1 => (.oh, .oh, .E, .E) | .O2 => (.E, .E, .ov, .ov) | .O3 => (.E, .oh, .ov, .E) | .O4 => (.oh, .E, .E, .ov)
  | .LA1 => (.E, .E, .ob_v, .ob_v) | .LA2 => (.E, .E, .ob_v, .E) | .LA3 => (.bl_h, .bl_h, .E, .E)
  | .LA4 => (.bl_h, .E, .ob_v, .E) | .LA5 => (.E, .bl_h, .ob_v, .ob_v) | .LA6 => (.bl_h, .E, .E, .E)
  | .LAX1 => (.oh, .oh, .E, .ob_v) | .LAX2 => (.oh, .E, .gv, .ob_v) | .LB1 => (.E, .E, .or_v, .or_v)
  | .LB2 => (.E, .E, .E, .or_v) | .LB3 => (.rd_h, .rd_h, .E, .E) | .LB4 => (.E, .rd_h, .E, .or_v)
  | .LB5 => (.rd_h, .E, .or_v, .or_v) | .LB6 => (.E, .rd_h, .E, .E) | .LBX1 => (.gh, .gh, .or_v, .E)
  | .LBX2 => (.E, .gh, .or_v, .ov) | .G5_cap => (.E, .gh, .E, .E) | .G6_cap => (.E, .E, .gv, .E)
  | .O5_cap => (.oh, .E, .E, .E) | .O6_cap => (.E, .E, .E, .ov)
/-- Exact edge-strip agreement across every `TileKind` (`0` mismatches). -/
theorem tileCorner_edges (T : TileKind) (i : Fin 9) : tileCorner T ⟨0, by decide⟩ i = stripCorner T.edges.1 i ∧
    tileCorner T ⟨8, by decide⟩ i = stripCorner T.edges.2.1 i ∧
    tileCorner T i ⟨0, by decide⟩ = stripCorner T.edges.2.2.1 i ∧
    tileCorner T i ⟨8, by decide⟩ = stripCorner T.edges.2.2.2 i := by cases T <;> revert i <;> decide
/-- Boolean predicate identifying the 25 non-solution interior-safe `TileKind`s. -/
def TileKind.IsSafe : TileKind → Bool | .LA2 | .LB2 | .G5_cap | .G6_cap | .O5_cap | .O6_cap => false | _ => true
/-- Check all 64 small squares inside a `9×9` tile for `colorSquareValid`. -/
def tileValidBool (T : TileKind) : Bool :=
  (List.finRange 8).all fun ix => (List.finRange 8).all fun iy =>
    colorSquareValid (tileCorner T ix.castSucc iy.castSucc) (tileCorner T ix.castSucc iy.succ)
      (tileCorner T ix.succ iy.castSucc) (tileCorner T ix.succ iy.succ)
private theorem safeTiles_g1 : [TileKind.E1, .E2, .S_tile, .G1, .G2, .G3, .G4].all tileValidBool = true := by decide
private theorem safeTiles_g2 : [TileKind.O1, .O2, .O3, .O4, .LA1, .LA3, .LA4].all tileValidBool = true := by decide
private theorem safeTiles_g3 : [TileKind.LA5, .LA6, .LAX1, .LAX2, .LB1, .LB3].all tileValidBool = true := by decide
private theorem safeTiles_g4 : [TileKind.LB4, .LB5, .LB6, .LBX1, .LBX2].all tileValidBool = true := by decide
/-- Every safe `TileKind` passes `tileValidBool = true` (FGHS Lemma 4.3, 1,600 small squares). -/
theorem safeTiles_valid (T : TileKind) (hs : T.IsSafe = true) : tileValidBool T = true := by
  cases T <;> simp only [TileKind.IsSafe] at hs <;> first
  | exact absurd hs Bool.false_ne_true
  | exact List.all_eq_true.mp safeTiles_g1 _ (by decide) | exact List.all_eq_true.mp safeTiles_g2 _ (by decide)
  | exact List.all_eq_true.mp safeTiles_g3 _ (by decide) | exact List.all_eq_true.mp safeTiles_g4 _ (by decide)

/-! ### Part 4: FGHS Big-Square + `PLS-Labyrinth` Grid and `2D-KKT` Promise Hardness -/

private theorem safeTile_noInteriorKKT (T : TileKind) (hs : T.IsSafe = true)
    (ix iy N : Nat) (hN : 10 ≤ N) (hix : ix + 1 ≤ N) (hiy : iy + 1 ≤ N) (lx ly : Fin 8) :
    NoInteriorEpsKKT ((SymSquare.ofRaw
        (tileCorner T lx.castSucc ly.castSucc) (tileCorner T lx.castSucc ly.succ)
        (tileCorner T lx.succ ly.castSucc) (tileCorner T lx.succ ly.succ)).eval N ix iy).toCornerData (1 / 100) := by
  have htv := safeTiles_valid T hs; simp only [tileValidBool, List.all_eq_true] at htv
  exact colorSquareValid_sound ((htv lx (List.mem_finRange lx)) ly (List.mem_finRange ly)) hN hix hiy
private def StripKind.swapSym : StripKind → StripKind
  | .E => .E | .gh => .oh | .oh => .gh | .gv => .ov | .ov => .gv
  | .ob_v => .or_v | .or_v => .ob_v | .bl_h => .rd_h | .rd_h => .bl_h | _ => .E
private def TileKind.laToLb : TileKind → TileKind
  | .E1 => .E1 | .G1 => .O1 | .O1 => .G1 | .G2 => .O2 | .O2 => .G2 | .G3 => .O3 | .O3 => .G3 | .G4 => .O4 | .O4 => .G4
  | .LA1 => .LB1 | .LA2 => .LB2 | .LA3 => .LB3 | .LA4 => .LB4
  | .LA5 => .LB5 | .LA6 => .LB6 | .LAX1 => .LBX1 | .LAX2 => .LBX2 | T => T
private def TileKind.IsLABase : TileKind → Bool
  | .E1 | .G1 | .G2 | .O1 | .LA1 | .LA2 | .LA3 | .LA4 | .LA5 | .LA6 | .LAX1 | .LAX2 => true | _ => false
private theorem laToLb_edges {T : TileKind} (h : T.IsLABase = true) : T.laToLb.edges =
      (T.edges.2.1.swapSym, T.edges.1.swapSym, T.edges.2.2.2.swapSym, T.edges.2.2.1.swapSym) ∧
    (∀ x y : Fin 9, tileCorner T.laToLb x y = (tileCorner T (revFin9 x) (revFin9 y)).swap) := by
  cases T <;> simp only [TileKind.IsLABase] at h <;> try exact absurd h Bool.false_ne_true
  all_goals exact ⟨by decide, by decide⟩
private def fghsK (iterN : Nat) : Nat := 4 * iterN + 5
private def fghsHalf (iterN : Nat) : Nat := 2 * iterN + 2
private def laHasVert {iterN : Nat} (iter : PreprocIterInstance iterN) (u : Nat) : Bool :=
  if hu : u < iterN then u == 0 || decide (u < (iter.step ⟨u, hu⟩).val) else false
private def laHasBridge {iterN : Nat} (iter : PreprocIterInstance iterN) (w : Nat) : Bool :=
  if hw : w < iterN then
    let s := iter.step ⟨w, hw⟩; decide (w < s.val) && decide (s.val < (iter.step s).val)
  else false
private def laStepVal {iterN : Nat} (iter : PreprocIterInstance iterN) (w : Nat) : Nat :=
  if hw : w < iterN then (iter.step ⟨w, hw⟩).val else 0
private def laTile {iterN : Nat} (iter : PreprocIterInstance iterN) (cx cy : Nat) : TileKind :=
  let VX := fghsHalf iterN; let HY := fghsHalf iterN
  if cy < HY then if cx = VX then .G2 else .E1
  else if cy = HY then
    if VX < cx then .E1 else if cx = VX then .LAX2
    else if (VX - cx) % 2 = 0 then
      let u := (VX - cx) / 2
      if hu : u < iterN then if u < (iter.step ⟨u, hu⟩).val then .LAX1 else .O1 else .O1
    else .O1
  else if VX < cx then .E1
  else
    let w := cy - (HY + 1)
    if (VX - cx) % 2 = 0 then
      let u := (VX - cx) / 2
      if !(laHasVert iter u) then
        if w < u ∧ laHasBridge iter w = true ∧ u < laStepVal iter w then .LA3 else .E1
      else if w < u then
        if laHasBridge iter w = true ∧ u ≤ laStepVal iter w then .LA5 else .LA1
      else if w = u then if laHasBridge iter u = true then .LA4 else .LA2 else .E1
    else
      let t := (VX - cx - 1) / 2
      if w ≤ t ∧ laHasBridge iter w = true ∧ t + 1 ≤ laStepVal iter w then
        if w < t ∧ laHasVert iter t = true then .LA6 else .LA3
      else .E1
private theorem laTile_isLABase {iterN : Nat} (iter : PreprocIterInstance iterN) (cx cy : Nat) :
    (laTile iter cx cy).IsLABase = true := by
  dsimp only [laTile]; by_cases h1 : cy < fghsHalf iterN <;> simp only [h1, ↓reduceIte]
  · split_ifs <;> rfl
  · by_cases h2 : cy = fghsHalf iterN <;> simp only [h2, ↓reduceIte] <;> split_ifs <;> rfl
private theorem laTile_isSafe_iff {iterN : Nat} (iter : PreprocIterInstance iterN) (cx cy : Nat) :
    (laTile iter cx cy).IsSafe = false → laTile iter cx cy = .LA2 ∧ (fghsHalf iterN - cx) % 2 = 0 ∧
      ∃ hu : (fghsHalf iterN - cx) / 2 < iterN,
        cy = fghsHalf iterN + 1 + (fghsHalf iterN - cx) / 2 ∧ iter.IsSolution ⟨(fghsHalf iterN - cx) / 2, hu⟩ := by
  intro hns; unfold laTile at hns
  have hcy1 : ¬ cy < fghsHalf iterN := fun h => by
    have h' := hns; simp only [h, ↓reduceIte] at h'; split_ifs at h' <;> cases h'
  simp only [hcy1, ↓reduceIte] at hns
  have hcy2 : cy ≠ fghsHalf iterN := fun h => by
    have h' := hns; simp only [h, ↓reduceIte] at h'; split_ifs at h' <;> cases h'
  simp only [hcy2, ↓reduceIte] at hns
  have hcx3 : ¬ fghsHalf iterN < cx := fun h => by have h' := hns; simp only [h, ↓reduceIte] at h'; cases h'
  simp only [hcx3, ↓reduceIte] at hns; have hev : (fghsHalf iterN - cx) % 2 = 0 := by
    by_contra h; have h' := hns; simp only [h, ↓reduceIte] at h'; split_ifs at h' <;> cases h'
  simp only [hev, ↓reduceIte] at hns; have hv : laHasVert iter ((fghsHalf iterN - cx) / 2) = true := by
    by_contra h; have hf := Bool.eq_false_iff.mpr h
    have h' := hns; simp only [hf, Bool.not_false, ↓reduceIte] at h'; split_ifs at h' <;> cases h'
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hns
  have hwu1 : ¬ cy - (fghsHalf iterN + 1) < (fghsHalf iterN - cx) / 2 := fun h => by
    have h' := hns; simp only [h, ↓reduceIte] at h'; split_ifs at h' <;> cases h'
  simp only [hwu1, ↓reduceIte] at hns; have hwu2 : cy - (fghsHalf iterN + 1) = (fghsHalf iterN - cx) / 2 := by
    by_contra h; have h' := hns; simp only [h, ↓reduceIte] at h'; cases h'
  simp only [hwu2, ↓reduceIte] at hns; have hbr : laHasBridge iter ((fghsHalf iterN - cx) / 2) = false := by
    by_contra h; have ht := Bool.eq_true_of_not_eq_false h; have h' := hns; simp only [ht, ↓reduceIte] at h'; cases h'
  have heq2 : laTile iter cx cy = .LA2 := by
    unfold laTile; simp only [hcy1, ↓reduceIte]; simp only [hcy2, ↓reduceIte]; simp only [hcx3, ↓reduceIte]
    simp only [hev, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [hwu1, ↓reduceIte]; simp only [hwu2, hbr, Bool.false_eq_true, ↓reduceIte]
  dsimp only [laHasVert] at hv; split_ifs at hv with hu
  refine ⟨heq2, hev, hu, by omega, ?_⟩
  by_cases hlt : (fghsHalf iterN - cx) / 2 < (iter.step ⟨(fghsHalf iterN - cx) / 2, hu⟩).val
  · right; refine ⟨hlt, Fin.ext ?_⟩; have hbr' : ¬ laHasBridge iter ((fghsHalf iterN - cx) / 2) = true := by simp [hbr]
    dsimp only [laHasBridge] at hbr'; simp only [hu, dite_true, decide_eq_true_eq, Bool.and_eq_true] at hbr'
    have hm2 := iter.mono (iter.step ⟨(fghsHalf iterN - cx) / 2, hu⟩)
    have hns2 : ¬ (iter.step ⟨(fghsHalf iterN - cx) / 2, hu⟩).val <
        (iter.step (iter.step ⟨(fghsHalf iterN - cx) / 2, hu⟩)).val := fun hs => hbr' ⟨hlt, hs⟩
    omega
  · have h0 : (fghsHalf iterN - cx) / 2 = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hlt, or_false] at hv; exact hv
    have hm0 := iter.mono ⟨(fghsHalf iterN - cx) / 2, hu⟩; left; exact ⟨h0, Fin.ext (by omega)⟩
private theorem laStepVal_lt {iterN : Nat} (iter : PreprocIterInstance iterN) (w : Nat) : laStepVal iter w < iterN := by
  dsimp only [laStepVal]; split_ifs with hw
  · exact (iter.step ⟨w, hw⟩).isLt
  · exact iter.pos
private theorem laBridge_imp_vert {iterN : Nat} (iter : PreprocIterInstance iterN) {w u : Nat}
    (hb : laHasBridge iter w = true) :
    laHasVert iter w = true ∧ (u < iterN → laStepVal iter w = u → laHasVert iter u = true) := by
  dsimp only [laHasBridge, laHasVert, laStepVal] at *; split_ifs at hb with hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨by simp only [hw, dite_true, Bool.or_eq_true, decide_eq_true_eq]; right; exact hb.1,
    fun hu hst => by
      simp only [hw, dite_true] at hst; subst hst
      simp only [hu, dite_true, Bool.or_eq_true, decide_eq_true_eq]; right; exact hb.2⟩
private def laHSeam {iterN : Nat} (iter : PreprocIterInstance iterN) (cx cy : Nat) : StripKind :=
  let VX := fghsHalf iterN; let HY := fghsHalf iterN
  if cy < HY then .E else if cy = HY then if cx < VX then .oh else .E else if VX ≤ cx then .E
  else let w := cy - (HY + 1); let u := (VX - cx) / 2
    if (VX - cx) % 2 = 0 then if w < u ∧ laHasBridge iter w = true ∧ u ≤ laStepVal iter w then .bl_h else .E
    else let t := (VX - cx - 1) / 2
      if w ≤ t ∧ laHasBridge iter w = true ∧ t + 1 ≤ laStepVal iter w ∧
        !(w < t ∧ laHasVert iter t = true) then .bl_h else .E
private def laVSeam {iterN : Nat} (iter : PreprocIterInstance iterN) (cx cy : Nat) : StripKind :=
  let VX := fghsHalf iterN; let HY := fghsHalf iterN
  if cx = VX then if cy < HY then .gv else if cy = HY then .ob_v else .E
  else if cx < VX ∧ cy ≥ HY ∧ (VX - cx) % 2 = 0 then
    let u := (VX - cx) / 2
    if hu : u < iterN then
      if (if cy = HY then u < (iter.step ⟨u, hu⟩).val
          else cy - (HY + 1) < u ∧ laHasVert iter u = true) then .ob_v else .E
    else .E
  else .E
private theorem laTile_seam_h {iterN : Nat} (iter : PreprocIterInstance iterN) (cx cy : Nat) :
    (laTile iter cx cy).edges.2.1 = laHSeam iter cx cy ∧ (laTile iter (cx + 1) cy).edges.1 = laHSeam iter cx cy := by
  have hlt := laStepVal_lt iter (cy - (fghsHalf iterN + 1)); by_cases h1 : cy < fghsHalf iterN
  · simp only [laTile, laHSeam, h1, ↓reduceIte]; refine ⟨?_, ?_⟩ <;> split_ifs <;> rfl
  · by_cases h2 : cy = fghsHalf iterN
    · simp only [laTile, laHSeam, h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
      refine ⟨?_, ?_⟩ <;> split_ifs <;> first | rfl | (exfalso; omega)
    · by_cases h3 : fghsHalf iterN ≤ cx
      · have hgt : fghsHalf iterN < cx + 1 := by omega
        refine ⟨?_, by simp only [laTile, laHSeam, h1, ↓reduceIte]; simp only [h2, hgt, h3, ↓reduceIte]; rfl⟩
        simp only [laTile, laHSeam, h1, ↓reduceIte]; simp only [h2, h3, ↓reduceIte]
        split_ifs <;> simp only [TileKind.edges] <;> first | rfl | (exfalso; omega)
      · have hcx1 : ¬ fghsHalf iterN < cx := (by omega); have hcx2 : ¬ fghsHalf iterN < cx + 1 := by omega
        by_cases hev : (fghsHalf iterN - cx) % 2 = 0
        · refine ⟨?_, ?_⟩
          · simp only [laTile, laHSeam, h1, ↓reduceIte]; simp only [h2, h3, hcx1, hev, ↓reduceIte]
            by_cases hv : laHasVert iter ((fghsHalf iterN - cx) / 2) = true
            · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> simp only [TileKind.edges] <;> first | rfl | tauto
            · have hf := Bool.eq_false_iff.mpr hv; simp only [hf, Bool.not_false, ↓reduceIte]
              by_cases hw : cy - (fghsHalf iterN + 1) < (fghsHalf iterN - cx) / 2 ∧
                  laHasBridge iter (cy - (fghsHalf iterN + 1)) = true
              · simp only [hw.1, hw.2, true_and]
                by_cases hlt1 : (fghsHalf iterN - cx) / 2 < laStepVal iter (cy - (fghsHalf iterN + 1))
                · simp only [hlt1, (by omega : (fghsHalf iterN - cx) / 2 ≤ laStepVal iter (cy - (fghsHalf iterN + 1))),
                    ↓reduceIte, TileKind.edges]
                · have hne : ¬ (fghsHalf iterN - cx) / 2 ≤ laStepVal iter (cy - (fghsHalf iterN + 1)) := fun hle => by
                    have heqv : laStepVal iter (cy - (fghsHalf iterN + 1)) = (fghsHalf iterN - cx) / 2 := by omega
                    exact absurd ((laBridge_imp_vert iter hw.2).2 (by rw [← heqv]; exact hlt) heqv) (by simp [hv])
                  simp only [hlt1, hne, ↓reduceIte, TileKind.edges]
              · have hf1 : ¬ (cy - (fghsHalf iterN + 1) < (fghsHalf iterN - cx) / 2 ∧
                    laHasBridge iter (cy - (fghsHalf iterN + 1)) = true ∧
                    (fghsHalf iterN - cx) / 2 < laStepVal iter (cy - (fghsHalf iterN + 1))) := fun h => hw ⟨h.1, h.2.1⟩
                have hf2 : ¬ (cy - (fghsHalf iterN + 1) < (fghsHalf iterN - cx) / 2 ∧
                    laHasBridge iter (cy - (fghsHalf iterN + 1)) = true ∧
                    (fghsHalf iterN - cx) / 2 ≤ laStepVal iter (cy - (fghsHalf iterN + 1))) := fun h => hw ⟨h.1, h.2.1⟩
                simp only [hf1, hf2, ↓reduceIte, TileKind.edges]
          · have hodd : (fghsHalf iterN - (cx + 1)) % 2 ≠ 0 := by omega
            simp only [laTile, laHSeam, h1, ↓reduceIte]; simp only [h2, h3, hcx2, hev, hodd, ↓reduceIte]
            by_cases hA : cy - (fghsHalf iterN + 1) ≤ (fghsHalf iterN - (cx + 1) - 1) / 2 ∧
                laHasBridge iter (cy - (fghsHalf iterN + 1)) = true ∧
                (fghsHalf iterN - (cx + 1) - 1) / 2 + 1 ≤ laStepVal iter (cy - (fghsHalf iterN + 1))
            · have hB : cy - (fghsHalf iterN + 1) < (fghsHalf iterN - cx) / 2 ∧
                  laHasBridge iter (cy - (fghsHalf iterN + 1)) = true ∧
                  (fghsHalf iterN - cx) / 2 ≤ laStepVal iter (cy - (fghsHalf iterN + 1)) := ⟨by omega, hA.2.1, by omega⟩
              simp only [hA.1, hA.2.1, hA.2.2, hB.1, hB.2.2, and_self, ↓reduceIte]; split_ifs <;> rfl
            · have hB : ¬ (cy - (fghsHalf iterN + 1) < (fghsHalf iterN - cx) / 2 ∧
                  laHasBridge iter (cy - (fghsHalf iterN + 1)) = true ∧
                  (fghsHalf iterN - cx) / 2 ≤ laStepVal iter (cy - (fghsHalf iterN + 1))) :=
                fun h => hA ⟨by omega, h.2.1, by omega⟩
              simp only [hA, hB, ↓reduceIte, TileKind.edges]
        · refine ⟨?_, ?_⟩
          · simp only [laTile, laHSeam, h1, ↓reduceIte]; simp only [h2, h3, hcx1, hev, ↓reduceIte]
            by_cases hA : cy - (fghsHalf iterN + 1) ≤ (fghsHalf iterN - cx - 1) / 2 ∧
                laHasBridge iter (cy - (fghsHalf iterN + 1)) = true ∧
                (fghsHalf iterN - cx - 1) / 2 + 1 ≤ laStepVal iter (cy - (fghsHalf iterN + 1))
            · simp only [hA.1, hA.2.1, hA.2.2, and_self, ↓reduceIte]
              by_cases hB : cy - (fghsHalf iterN + 1) < (fghsHalf iterN - cx - 1) / 2 ∧
                  laHasVert iter ((fghsHalf iterN - cx - 1) / 2) = true
              · simp [hB, TileKind.edges]
              · simp [hB, TileKind.edges]
            · have hnh : ¬ (cy - (fghsHalf iterN + 1) ≤ (fghsHalf iterN - cx - 1) / 2 ∧
                  laHasBridge iter (cy - (fghsHalf iterN + 1)) = true ∧
                  (fghsHalf iterN - cx - 1) / 2 + 1 ≤ laStepVal iter (cy - (fghsHalf iterN + 1)) ∧
                  (!(cy - (fghsHalf iterN + 1) < (fghsHalf iterN - cx - 1) / 2 ∧
                    laHasVert iter ((fghsHalf iterN - cx - 1) / 2) = true)) = true) :=
                fun h => hA ⟨h.1, h.2.1, h.2.2.1⟩
              simp only [hA, hnh, ↓reduceIte]; rfl
          · have hev2 : (fghsHalf iterN - (cx + 1)) % 2 = 0 := by omega
            simp only [laTile, laHSeam, h1, ↓reduceIte]; simp only [h2, h3, hcx2, hev, hev2, ↓reduceIte]
            rw [show (fghsHalf iterN - (cx + 1)) / 2 = (fghsHalf iterN - cx - 1) / 2 by omega]
            by_cases hv : laHasVert iter ((fghsHalf iterN - cx - 1) / 2) = true
            · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hltw : cy - (fghsHalf iterN + 1) < (fghsHalf iterN - cx - 1) / 2
              · simp only [hltw, decide_true, and_self, Bool.not_true, Bool.false_eq_true,
                  and_false, ↓reduceIte]; split_ifs <;> rfl
              · by_cases heqw : cy - (fghsHalf iterN + 1) = (fghsHalf iterN - cx - 1) / 2
                · rw [heqw]
                  have hltf : ¬ (fghsHalf iterN - cx - 1) / 2 < (fghsHalf iterN - cx - 1) / 2 := Nat.lt_irrefl _
                  by_cases hb : laHasBridge iter ((fghsHalf iterN - cx - 1) / 2) = true
                  · have hstep : (fghsHalf iterN - cx - 1) / 2 + 1 ≤
                        laStepVal iter ((fghsHalf iterN - cx - 1) / 2) := by
                      dsimp only [laHasBridge, laStepVal] at hb ⊢; split_ifs at hb ⊢ with hu; simp at hb; exact hb.1
                    simp only [hltf, hb, hstep, le_refl, decide_false, Bool.not_false,
                      and_true, ↓reduceIte]; rfl
                  · simp only [hltf, hb, Bool.false_eq_true, le_refl, false_and, and_false, ↓reduceIte]; rfl
                · have hnle : ¬ cy - (fghsHalf iterN + 1) ≤ (fghsHalf iterN - cx - 1) / 2 := by omega
                  simp only [hltw, heqw, hnle, false_and, ↓reduceIte]; rfl
            · have hf := Bool.eq_false_iff.mpr hv; simp only [hf, Bool.not_false, ↓reduceIte]
              by_cases hA : cy - (fghsHalf iterN + 1) < (fghsHalf iterN - cx - 1) / 2 ∧
                  laHasBridge iter (cy - (fghsHalf iterN + 1)) = true
              · by_cases hlt2 : (fghsHalf iterN - cx - 1) / 2 < laStepVal iter (cy - (fghsHalf iterN + 1))
                · simp only [hA.1, hA.2, hlt2, (by omega : cy - (fghsHalf iterN + 1) ≤ (fghsHalf iterN - cx - 1) / 2),
                    (by omega : (fghsHalf iterN - cx - 1) / 2 + 1 ≤ laStepVal iter (cy - (fghsHalf iterN + 1))),
                    Bool.false_eq_true, and_false, decide_false, Bool.not_false, and_self, ↓reduceIte]; rfl
                · have hne2 : ¬ (fghsHalf iterN - cx - 1) / 2 + 1 ≤
                      laStepVal iter (cy - (fghsHalf iterN + 1)) := fun hle => by
                    have heqv : laStepVal iter (cy - (fghsHalf iterN + 1)) = (fghsHalf iterN - cx - 1) / 2 := by omega
                    exact absurd ((laBridge_imp_vert iter hA.2).2 (by rw [← heqv]; exact hlt) heqv) (by simp [hv])
                  simp only [hA.1, hA.2, hlt2, hne2, false_and, and_false, ↓reduceIte]; rfl
              · by_cases heqw : cy - (fghsHalf iterN + 1) = (fghsHalf iterN - cx - 1) / 2
                · have hbF : ¬ laHasBridge iter ((fghsHalf iterN - cx - 1) / 2) = true := fun h =>
                    hv (laBridge_imp_vert iter (u := 0) h).1
                  rw [heqw]; simp [hbF, TileKind.edges]
                · by_cases hb : laHasBridge iter (cy - (fghsHalf iterN + 1)) = true
                  · have hnlt : ¬ cy - (fghsHalf iterN + 1) < (fghsHalf iterN - cx - 1) / 2 := fun h => hA ⟨h, hb⟩
                    have hnle : ¬ cy - (fghsHalf iterN + 1) ≤ (fghsHalf iterN - cx - 1) / 2 := by omega
                    simp only [hnlt, hnle, false_and, ↓reduceIte]; rfl
                  · simp only [hb, Bool.false_eq_true, false_and, and_false, ↓reduceIte]; rfl
private theorem laTile_seam_v {iterN : Nat} (iter : PreprocIterInstance iterN) (cx cy : Nat) :
    (laTile iter cx cy).edges.2.2.2 = laVSeam iter cx cy ∧
    (laTile iter cx (cy + 1)).edges.2.2.1 = laVSeam iter cx cy := by
  by_cases h1 : cy + 1 < fghsHalf iterN
  · have hcy : cy < fghsHalf iterN := by omega
    simp only [laTile, laVSeam, h1, hcy, ↓reduceIte]; refine ⟨?_, ?_⟩ <;> split_ifs <;> first | rfl | (exfalso; omega)
  · by_cases h2 : cy + 1 = fghsHalf iterN
    · have hcy : cy < fghsHalf iterN := by omega
      simp only [laTile, laVSeam, hcy, h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
      refine ⟨?_, ?_⟩ <;> split_ifs <;> simp only [TileKind.edges] <;> first | rfl | tauto | (exfalso; omega)
    · by_cases h3 : cy = fghsHalf iterN
      · have hcy : ¬ cy < fghsHalf iterN := (by omega); have hc1 : ¬ cy + 1 < fghsHalf iterN := by omega
        have hc2 : cy + 1 ≠ fghsHalf iterN := (by omega); have hw0 : cy + 1 - (fghsHalf iterN + 1) = 0 := by omega
        simp only [laTile, laVSeam, hcy, hc1, hc2, ↓reduceIte]; rw [hw0]; simp only [h3, ↓reduceIte]
        by_cases hgt : fghsHalf iterN < cx
        · have hne : cx ≠ fghsHalf iterN := (by omega); have hnlt : ¬ cx < fghsHalf iterN := by omega
          simp only [hgt, hne, hnlt, false_and, ↓reduceIte]; refine ⟨rfl, rfl⟩
        · by_cases hcx : cx = fghsHalf iterN
          · have hv0 : laHasVert iter 0 = true := by simp [laHasVert, iter.pos]
            simp only [hcx, Nat.lt_irrefl, Nat.sub_self, Nat.zero_div, Nat.zero_mod, hv0,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine ⟨rfl, ?_⟩; split_ifs <;> rfl
          · have hlt : cx < fghsHalf iterN := by omega
            simp only [hgt, hcx, hlt, ge_iff_le, le_refl, true_and, ↓reduceIte]
            by_cases hev : (fghsHalf iterN - cx) % 2 = 0
            · have hu0 : 0 < (fghsHalf iterN - cx) / 2 := by omega
              have hne0 : (fghsHalf iterN - cx) / 2 ≠ 0 := by omega
              simp only [hev, ↓reduceIte]; by_cases hu : (fghsHalf iterN - cx) / 2 < iterN
              · have hv : laHasVert iter ((fghsHalf iterN - cx) / 2) =
                    decide ((fghsHalf iterN - cx) / 2 < (iter.step ⟨_, hu⟩).val) := by
                  simp [laHasVert, hu, hne0]
                simp only [hu, hv, dite_true]; by_cases hst : (fghsHalf iterN - cx) / 2 < (iter.step ⟨_, hu⟩).val
                · simp only [hst, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨rfl, ?_⟩; split_ifs <;> rfl
                · simp only [hst, decide_false, Bool.not_false, ↓reduceIte]; refine ⟨rfl, ?_⟩; split_ifs <;> rfl
              · have hv : laHasVert iter ((fghsHalf iterN - cx) / 2) = false := by simp [laHasVert, hu]
                simp only [hu, hv, dite_false, Bool.not_false, ↓reduceIte]; refine ⟨rfl, ?_⟩; split_ifs <;> rfl
            · simp only [hev, ↓reduceIte]; refine ⟨rfl, ?_⟩; split_ifs <;> rfl
      · have hcy : ¬ cy < fghsHalf iterN := by omega
        have hw1 : cy + 1 - (fghsHalf iterN + 1) = cy - (fghsHalf iterN + 1) + 1 := by omega
        have hle : fghsHalf iterN ≤ cy := by omega
        simp only [laTile, laVSeam, hcy, h1, ↓reduceIte]; simp only [h3, h2, ↓reduceIte]
        by_cases hgt : fghsHalf iterN < cx
        · have hne : cx ≠ fghsHalf iterN := (by omega); have hnlt : ¬ cx < fghsHalf iterN := by omega
          simp only [hgt, hne, hnlt, false_and, ↓reduceIte]; refine ⟨rfl, rfl⟩
        · by_cases hcx : cx = fghsHalf iterN
          · have hv0 : laHasVert iter 0 = true := by simp [laHasVert, iter.pos]
            simp only [hcx, Nat.lt_irrefl, Nat.sub_self, Nat.zero_div, Nat.zero_mod, hv0, hw1,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, ?_⟩ <;> split_ifs <;> first | rfl | (exfalso; omega)
          · have hlt : cx < fghsHalf iterN := by omega
            simp only [hgt, hcx, hlt, ge_iff_le, hle, true_and, hw1, ↓reduceIte]
            by_cases hev : (fghsHalf iterN - cx) % 2 = 0
            · simp only [hev, ↓reduceIte]; by_cases hv : laHasVert iter ((fghsHalf iterN - cx) / 2) = true
              · have hu : (fghsHalf iterN - cx) / 2 < iterN := by
                  dsimp only [laHasVert] at hv; by_cases hu' : (fghsHalf iterN - cx) / 2 < iterN
                  · exact hu'
                  · simp [hu'] at hv
                simp only [hv, Bool.not_true, Bool.false_eq_true, hu, dite_true, ↓reduceIte]
                by_cases hw : cy - (fghsHalf iterN + 1) < (fghsHalf iterN - cx) / 2
                · by_cases hw' : cy - (fghsHalf iterN + 1) + 1 < (fghsHalf iterN - cx) / 2
                  · simp only [hw, hw', and_true, ↓reduceIte]; refine ⟨?_, ?_⟩ <;> split_ifs <;> rfl
                  · have hwe : cy - (fghsHalf iterN + 1) + 1 = (fghsHalf iterN - cx) / 2 := by omega
                    rw [hwe]; simp only [hw, Nat.lt_irrefl, and_true, ↓reduceIte]; refine ⟨?_, ?_⟩ <;> split_ifs <;> rfl
                · have hnw1 : ¬ cy - (fghsHalf iterN + 1) + 1 < (fghsHalf iterN - cx) / 2 := by omega
                  have hnw2 : cy - (fghsHalf iterN + 1) + 1 ≠ (fghsHalf iterN - cx) / 2 := by omega
                  simp only [hw, hnw1, hnw2, false_and, ↓reduceIte]; refine ⟨?_, rfl⟩; split_ifs <;> rfl
              · have hf := Bool.eq_false_iff.mpr hv
                simp only [hf, Bool.not_false, Bool.false_eq_true, and_false, ↓reduceIte]
                refine ⟨?_, ?_⟩ <;> split_ifs <;> rfl
            · simp only [hev, ↓reduceIte]; refine ⟨?_, ?_⟩ <;> split_ifs <;> rfl
private def lbTile {iterN : Nat} (iter : PreprocIterInstance iterN) (cx cy : Nat) : TileKind :=
  (laTile iter (fghsK iterN - 1 - cx) (fghsK iterN - 1 - cy)).laToLb
private theorem lbTile_seam_h {iterN : Nat} (iter : PreprocIterInstance iterN)
    {cx cy : Nat} (hcx : cx + 1 < fghsK iterN) (_hcy : cy < fghsK iterN) :
    (lbTile iter cx cy).edges.2.1 = (lbTile iter (cx + 1) cy).edges.1 := by
  dsimp only [lbTile]; rw [(laToLb_edges (laTile_isLABase iter _ _)).1, (laToLb_edges (laTile_isLABase iter _ _)).1]
  have hs := laTile_seam_h iter (fghsK iterN - 1 - (cx + 1)) (fghsK iterN - 1 - cy)
  rw [show fghsK iterN - 1 - cx = fghsK iterN - 1 - (cx + 1) + 1 by omega]
  exact congrArg StripKind.swapSym (hs.2.trans hs.1.symm)
private theorem lbTile_seam_v {iterN : Nat} (iter : PreprocIterInstance iterN)
    {cx cy : Nat} (_hcx : cx < fghsK iterN) (hcy : cy + 1 < fghsK iterN) :
    (lbTile iter cx cy).edges.2.2.2 = (lbTile iter cx (cy + 1)).edges.2.2.1 := by
  dsimp only [lbTile]; rw [(laToLb_edges (laTile_isLABase iter _ _)).1, (laToLb_edges (laTile_isLABase iter _ _)).1]
  have hs := laTile_seam_v iter (fghsK iterN - 1 - cx) (fghsK iterN - 1 - (cy + 1))
  rw [show fghsK iterN - 1 - cy = fghsK iterN - 1 - (cy + 1) + 1 by omega]
  exact congrArg StripKind.swapSym (hs.2.trans hs.1.symm)
private theorem lbTile_isSafe_iff {iterN : Nat} (iter : PreprocIterInstance iterN) (cx cy : Nat) :
    (lbTile iter cx cy).IsSafe = false → ∃ u : Fin iterN, iter.IsSolution u := by
  intro hns; have hsub : (laTile iter (fghsK iterN - 1 - cx) (fghsK iterN - 1 - cy)).IsSafe = false := by
    dsimp only [lbTile] at hns; have hb := laTile_isLABase iter (fghsK iterN - 1 - cx) (fghsK iterN - 1 - cy)
    cases hT : laTile iter (fghsK iterN - 1 - cx) (fghsK iterN - 1 - cy) <;>
      simp [hT, TileKind.IsLABase, TileKind.laToLb, TileKind.IsSafe] at hns hb ⊢
  obtain ⟨_, _, hu, _, hsol⟩ := laTile_isSafe_iff iter _ _ hsub; exact ⟨⟨_, hu⟩, hsol⟩
private def g7Rel5 (V x : Nat) : Fin 5 :=
  if x < V - 1 then 0 else if x = V - 1 then 1 else if x = V then 2 else if x = V + 1 then 3 else 4
private def g7Tile5 : Fin 5 → Fin 5 → TileKind
  | 1, 2 => .G3 | 1, 3 => .G4 | 2, 3 => .G3 | 2, 1 => .G4 | 3, 1 => .G3 | 3, 2 => .G4
  | 2, 0 => .G2 | 2, 4 => .G2 | 0, 2 => .G1 | 4, 2 => .G1 | _, _ => .E1
private def g7Tile (iterN cx cy : Nat) : TileKind := g7Tile5 (g7Rel5 (fghsHalf iterN) cx) (g7Rel5 (fghsHalf iterN) cy)
private def o7Tile (iterN cx cy : Nat) : TileKind := (g7Tile iterN (fghsK iterN - 1 - cx) (fghsK iterN - 1 - cy)).laToLb
private theorem g7Tile_safe (iterN cx cy : Nat) : (g7Tile iterN cx cy).IsSafe = true := by
  have h : (List.finRange 5).all (fun r1 =>
      (List.finRange 5).all fun r2 => (g7Tile5 r1 r2).IsSafe) = true := by decide
  exact List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_finRange _)) _ (List.mem_finRange _)
private theorem o7Tile_safe (iterN cx cy : Nat) : (o7Tile iterN cx cy).IsSafe = true := by
  have h : (List.finRange 5).all (fun r1 =>
      (List.finRange 5).all fun r2 => (g7Tile5 r1 r2).laToLb.IsSafe) = true := by decide
  exact List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_finRange _)) _ (List.mem_finRange _)
private def g7Step5 : Fin 5 → Fin 5 → Bool | 0, 0 | 0, 1 | 1, 2 | 2, 3 | 3, 4 | 4, 4 => true | _, _ => false
private theorem g7Rel5_bounds {V : Nat} (hV : 2 ≤ V) :
    g7Rel5 V 0 = 0 ∧ (∀ x, V + 1 < x → g7Rel5 V x = 4) ∧ (∀ x, g7Rel5 V x = 2 ↔ x = V) ∧
    (∀ a, g7Step5 (g7Rel5 V a) (g7Rel5 V (a + 1)) = true) := by
  refine ⟨by simp [g7Rel5]; omega, fun x hx => by dsimp only [g7Rel5]; split_ifs <;> first | rfl | omega,
    fun x => by dsimp only [g7Rel5]; split_ifs <;> simp [Fin.ext_iff] <;> omega, fun a => ?_⟩
  dsimp only [g7Rel5]; split_ifs <;> simp [g7Step5] <;> omega
private theorem g7Tile5_seams_ok : ((List.finRange 5).all fun r1 => (List.finRange 5).all fun r2 =>
    !g7Step5 r1 r2 || ((List.finRange 5).all fun rk =>
      (g7Tile5 r1 rk).edges.2.1 == (g7Tile5 r2 rk).edges.1 &&
      (g7Tile5 r2 rk).laToLb.edges.2.1 == (g7Tile5 r1 rk).laToLb.edges.1 &&
      (g7Tile5 rk r1).edges.2.2.2 == (g7Tile5 rk r2).edges.2.2.1 &&
      (g7Tile5 rk r2).laToLb.edges.2.2.2 == (g7Tile5 rk r1).laToLb.edges.2.2.1)) = true := by decide
private theorem g7_o7_seams {iterN : Nat} (_hiter : 1 ≤ iterN) (cx cy : Nat) :
    (g7Tile iterN cx cy).edges.2.1 = (g7Tile iterN (cx + 1) cy).edges.1 ∧
    (g7Tile iterN cx cy).edges.2.2.2 = (g7Tile iterN cx (cy + 1)).edges.2.2.1 ∧
    (cx + 1 < fghsK iterN → (o7Tile iterN cx cy).edges.2.1 = (o7Tile iterN (cx + 1) cy).edges.1) ∧
    (cy + 1 < fghsK iterN → (o7Tile iterN cx cy).edges.2.2.2 = (o7Tile iterN cx (cy + 1)).edges.2.2.1) := by
  have hst := (g7Rel5_bounds (V := fghsHalf iterN) (by simp [fghsHalf])).2.2.2
  have hCk : ∀ {r1 r2 : Fin 5} (rk : Fin 5), g7Step5 r1 r2 = true →
      (g7Tile5 r1 rk).edges.2.1 = (g7Tile5 r2 rk).edges.1 ∧
      (g7Tile5 r2 rk).laToLb.edges.2.1 = (g7Tile5 r1 rk).laToLb.edges.1 ∧
      (g7Tile5 rk r1).edges.2.2.2 = (g7Tile5 rk r2).edges.2.2.1 ∧
      (g7Tile5 rk r2).laToLb.edges.2.2.2 = (g7Tile5 rk r1).laToLb.edges.2.2.1 := fun {r1 r2} rk h => by
    have h0 := List.all_eq_true.mp g7Tile5_seams_ok r1 (List.mem_finRange _)
    have h1 := List.all_eq_true.mp h0 r2 (List.mem_finRange _)
    simp only [h, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    have hk := h1 rk (List.mem_finRange _); exact ⟨hk.1.1.1, hk.1.1.2, hk.1.2, hk.2⟩
  refine ⟨(hCk _ (hst cx)).1, (hCk _ (hst cy)).2.2.1, fun hcx => ?_, fun hcy => ?_⟩
  · dsimp only [o7Tile, g7Tile]
    rw [show fghsK iterN - 1 - cx = fghsK iterN - 1 - (cx + 1) + 1 by omega]; exact (hCk _ (hst _)).2.1
  · dsimp only [o7Tile, g7Tile]
    rw [show fghsK iterN - 1 - cy = fghsK iterN - 1 - (cy + 1) + 1 by omega]; exact (hCk _ (hst _)).2.2.2
private inductive BigPort : Type where
  | E | gh | gv | oh | ov | botGh | e2L | e2T | sL | sB
  deriving DecidableEq
private def BigPort.strip (iterN i : Nat) : BigPort → StripKind
  | .E => .E | .gh => if i = fghsHalf iterN then .gh else .E | .gv => if i = fghsHalf iterN then .gv else .E
  | .oh => if i = fghsHalf iterN then .oh else .E | .ov => if i = fghsHalf iterN then .ov else .E
  | .botGh => if i = 0 then .gh else .E | .e2L => .e2_left | .e2T => if i = 0 then .e2_top else .E
  | .sL => if i = 0 then .s_left else .e2_left | .sB => if i = 0 then .s_bot else .E
private inductive BigKind : Type where
  | bS | bE2 | bE1 | bBotG1 | bBotG3 | bG1 | bG2 | bG3 | bG4 | bG5 | bG6 | bG7
  | bO1 | bO2 | bO3 | bO4 | bO5 | bO6 | bO7 | bLA | bLB
  deriving DecidableEq
private def BigKind.ports : BigKind → BigPort × BigPort × BigPort × BigPort
  | .bS => (.sL, .botGh, .sB, .e2T) | .bE2 => (.e2L, .E, .e2T, .e2T) | .bE1 => (.E, .E, .E, .E)
  | .bBotG1 => (.botGh, .botGh, .E, .E) | .bBotG3 => (.botGh, .E, .E, .gv)
  | .bG1 => (.gh, .gh, .E, .E) | .bG2 => (.E, .E, .gv, .gv) | .bG3 => (.gh, .E, .E, .gv)
  | .bG4 => (.E, .gh, .gv, .E) | .bG5 => (.E, .gh, .E, .E) | .bG6 => (.E, .E, .gv, .E)
  | .bG7 => (.gh, .gh, .gv, .gv) | .bO1 => (.oh, .oh, .E, .E) | .bO2 => (.E, .E, .ov, .ov)
  | .bO3 => (.E, .oh, .ov, .E) | .bO4 => (.oh, .E, .E, .ov) | .bO5 => (.oh, .E, .E, .E)
  | .bO6 => (.E, .E, .E, .ov) | .bO7 => (.oh, .oh, .ov, .ov) | .bLA => (.oh, .E, .gv, .E) | .bLB => (.E, .gh, .E, .ov)
private def seg4 (V x : Nat) : Fin 4 := if x = 0 then 0 else if x < V then 1 else if x = V then 2 else 3
private def step4 : Fin 4 → Fin 4 → Bool | 0, 1 | 1, 1 | 1, 2 | 2, 3 | 3, 3 => true | _, _ => false
private def bigPortStrip4 (p : BigPort) (r : Fin 4) : StripKind :=
  match p with
  | .E => .E | .gh => if r = 2 then .gh else .E | .gv => if r = 2 then .gv else .E
  | .oh => if r = 2 then .oh else .E | .ov => if r = 2 then .ov else .E
  | .botGh => if r = 0 then .gh else .E | .e2L => .e2_left | .e2T => if r = 0 then .e2_top else .E
  | .sL => if r = 0 then .s_left else .e2_left | .sB => if r = 0 then .s_bot else .E
private def bigTile4 (B : BigKind) (rx ry : Fin 4) : TileKind :=
  match B with
  | .bS => match rx, ry with | 0, 0 => .S_tile | _, 0 => .G1 | 0, _ => .E2 | _, _ => .E1
  | .bE2 => if rx = 0 then .E2 else .E1 | .bBotG1 => if ry = 0 then .G1 else .E1
  | .bBotG3 => match rx, ry with | 0, 0 | 1, 0 => .G1 | 2, 0 => .G3 | 2, _ => .G2 | _, _ => .E1
  | .bG1 => if ry = 2 then .G1 else .E1 | .bG2 => if rx = 2 then .G2 else .E1
  | .bG3 => match rx, ry with | 0, 2 | 1, 2 => .G1 | 2, 2 => .G3 | 2, 3 => .G2 | _, _ => .E1
  | .bG4 => match rx, ry with | 2, 0 | 2, 1 => .G2 | 2, 2 => .G4 | 3, 2 => .G1 | _, _ => .E1
  | .bG5 => match rx, ry with | 2, 2 => .G5_cap | 3, 2 => .G1 | _, _ => .E1
  | .bG6 => match rx, ry with | 2, 0 | 2, 1 => .G2 | 2, 2 => .G6_cap | _, _ => .E1
  | .bO1 => if ry = 2 then .O1 else .E1 | .bO2 => if rx = 2 then .O2 else .E1
  | .bO3 => match rx, ry with | 3, 2 => .O1 | 2, 2 => .O3 | 2, 0 | 2, 1 => .O2 | _, _ => .E1
  | .bO4 => match rx, ry with | 2, 3 => .O2 | 2, 2 => .O4 | 0, 2 | 1, 2 => .O1 | _, _ => .E1
  | .bO5 => match rx, ry with | 2, 2 => .O5_cap | 0, 2 | 1, 2 => .O1 | _, _ => .E1
  | .bO6 => match rx, ry with | 2, 3 => .O2 | 2, 2 => .O6_cap | _, _ => .E1
  | _ => .E1
private def BigKind.isSimple : BigKind → Bool | .bG7 | .bO7 | .bLA | .bLB => false | _ => true
private def simpleBigKinds : List BigKind :=
  [.bS, .bE2, .bE1, .bBotG1, .bBotG3, .bG1, .bG2, .bG3, .bG4, .bG5, .bG6, .bO1, .bO2, .bO3, .bO4, .bO5, .bO6]
private theorem bigTile4_ok : (simpleBigKinds.all fun B => ((List.finRange 4).all fun r1 =>
      (bigTile4 B 0 r1).edges.1 == bigPortStrip4 B.ports.1 r1 &&
      (bigTile4 B 3 r1).edges.2.1 == bigPortStrip4 B.ports.2.1 r1 &&
      (bigTile4 B r1 0).edges.2.2.1 == bigPortStrip4 B.ports.2.2.1 r1 &&
      (bigTile4 B r1 3).edges.2.2.2 == bigPortStrip4 B.ports.2.2.2 r1 &&
      (List.finRange 4).all fun r2 => !step4 r1 r2 || (List.finRange 4).all fun rk =>
        (bigTile4 B r1 rk).edges.2.1 == (bigTile4 B r2 rk).edges.1 &&
        (bigTile4 B rk r1).edges.2.2.2 == (bigTile4 B rk r2).edges.2.2.1)) = true := by decide
private theorem bigTile4_safe : (([BigKind.bS, .bE2, .bE1, .bBotG1, .bBotG3, .bG1, .bG2, .bG3, .bG4,
    .bO1, .bO2, .bO3, .bO4].all fun B => (List.finRange 4).all fun rx => (List.finRange 4).all fun ry =>
      (bigTile4 B rx ry).IsSafe) = true) := by decide
private theorem simpleBigKind_in (B : BigKind) (h : B.isSimple = true) : B ∈ simpleBigKinds := by
  cases B <;> simp only [BigKind.isSimple] at h <;> first | exact absurd h Bool.false_ne_true | decide
private theorem seg4_props {V : Nat} (hV : 2 ≤ V) :
    seg4 V 0 = 0 ∧ (∀ x, V < x → seg4 V x = 3) ∧ (∀ x, step4 (seg4 V x) (seg4 V (x + 1)) = true) :=
  ⟨by dsimp only [seg4]; simp only [↓reduceIte],
   fun x hx => by dsimp only [seg4]; split_ifs <;> first | rfl | omega,
   fun x => by dsimp only [seg4]; split_ifs <;> simp [step4] <;> omega⟩
private theorem seg4_val {V i : Nat} (hV : 2 ≤ V) :
    seg4 V 0 = 0 ∧ seg4 V V = 2 ∧ (0 < i → i < V → seg4 V i = 1) ∧ (V < i → seg4 V i = 3) := by
  dsimp only [seg4]; exact ⟨by simp, by simp [Nat.ne_of_gt (by omega : 0 < V)],
    fun h0 hlt => by simp [Nat.ne_of_gt h0, hlt],
    fun hgt => by simp [Nat.ne_of_gt (by omega : 0 < i), Nat.ne_of_gt hgt, Nat.not_lt_of_gt hgt]⟩
private theorem bigPort_strip_eq (iterN i : Nat) (p : BigPort) :
    p.strip iterN i = bigPortStrip4 p (seg4 (fghsHalf iterN) i) := by
  have hV : 2 ≤ fghsHalf iterN := (by simp [fghsHalf]); have h0V : (0 : Nat) ≠ fghsHalf iterN := by omega
  have hsv := seg4_val (i := i) hV; by_cases hi0 : i = 0
  · subst hi0; rw [hsv.1]; cases p <;> simp [BigPort.strip, bigPortStrip4, h0V]
  · by_cases hiV : i = fghsHalf iterN
    · rw [hiV, hsv.2.1]; cases p <;> simp [BigPort.strip, bigPortStrip4, h0V.symm]
    · by_cases hlt : i < fghsHalf iterN
      · rw [hsv.2.2.1 (Nat.pos_of_ne_zero hi0) hlt]; cases p <;> simp [BigPort.strip, bigPortStrip4, hi0, hiV]
      · rw [hsv.2.2.2 (by omega)]; cases p <;> simp [BigPort.strip, bigPortStrip4, hi0, hiV]
private def bigKindTile {iterN : Nat} (iter : PreprocIterInstance iterN) (B : BigKind) (cx cy : Nat) : TileKind :=
  match B with
  | .bG7 => g7Tile iterN cx cy | .bO7 => o7Tile iterN cx cy | .bLA => laTile iter cx cy | .bLB => lbTile iter cx cy
  | B => bigTile4 B (seg4 (fghsHalf iterN) cx) (seg4 (fghsHalf iterN) cy)
private theorem bigTile4_seams (B : BigKind) {r1 r2 : Fin 4} (hst : step4 r1 r2 = true) (rk : Fin 4)
    (hB : B.isSimple = true) :
    (bigTile4 B r1 rk).edges.2.1 = (bigTile4 B r2 rk).edges.1 ∧
    (bigTile4 B rk r1).edges.2.2.2 = (bigTile4 B rk r2).edges.2.2.1 := by
  have h0 := List.all_eq_true.mp bigTile4_ok B (simpleBigKind_in B hB)
  have h1 := List.all_eq_true.mp h0 r1 (List.mem_finRange _); simp only [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.2 r2 (List.mem_finRange _)
  simp only [hst, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  exact h2 rk (List.mem_finRange _)
private theorem bigTile4_borders_eq (B : BigKind) (r1 : Fin 4) (hB : B.isSimple = true) :
    (bigTile4 B 0 r1).edges.1 = bigPortStrip4 B.ports.1 r1 ∧
    (bigTile4 B 3 r1).edges.2.1 = bigPortStrip4 B.ports.2.1 r1 ∧
    (bigTile4 B r1 0).edges.2.2.1 = bigPortStrip4 B.ports.2.2.1 r1 ∧
    (bigTile4 B r1 3).edges.2.2.2 = bigPortStrip4 B.ports.2.2.2 r1 := by
  have h0 := List.all_eq_true.mp bigTile4_ok B (simpleBigKind_in B hB)
  have h1 := List.all_eq_true.mp h0 r1 (List.mem_finRange _); simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2⟩
private theorem bigKindTile_inner_h {iterN : Nat} (iter : PreprocIterInstance iterN) (B : BigKind)
    {cx cy : Nat} (hcx : cx + 1 < fghsK iterN) (hcy : cy < fghsK iterN) :
    (bigKindTile iter B cx cy).edges.2.1 = (bigKindTile iter B (cx + 1) cy).edges.1 := by
  cases B
  case bG7 => exact (g7_o7_seams iter.pos cx cy).1
  case bO7 => exact (g7_o7_seams iter.pos cx cy).2.2.1 hcx
  case bLA => exact (laTile_seam_h iter cx cy).1.trans (laTile_seam_h iter cx cy).2.symm
  case bLB => exact lbTile_seam_h iter hcx hcy
  all_goals dsimp only [bigKindTile]
  all_goals exact (bigTile4_seams _ ((seg4_props (V := fghsHalf iterN) (by simp [fghsHalf])).2.2 cx) _ rfl).1
private theorem bigKindTile_inner_v {iterN : Nat} (iter : PreprocIterInstance iterN) (B : BigKind)
    {cx cy : Nat} (hcx : cx < fghsK iterN) (hcy : cy + 1 < fghsK iterN) :
    (bigKindTile iter B cx cy).edges.2.2.2 = (bigKindTile iter B cx (cy + 1)).edges.2.2.1 := by
  cases B
  case bG7 => exact (g7_o7_seams iter.pos cx cy).2.1
  case bO7 => exact (g7_o7_seams iter.pos cx cy).2.2.2 hcy
  case bLA => exact (laTile_seam_v iter cx cy).1.trans (laTile_seam_v iter cx cy).2.symm
  case bLB => exact lbTile_seam_v iter hcx hcy
  all_goals dsimp only [bigKindTile]
  all_goals exact (bigTile4_seams _ ((seg4_props (V := fghsHalf iterN) (by simp [fghsHalf])).2.2 cy) _ rfl).2
private theorem laTile_borders {iterN : Nat} (iter : PreprocIterInstance iterN) (i : Nat) (_hi : i < fghsK iterN) :
    (laTile iter 0 i).edges.1 = BigPort.oh.strip iterN i ∧
    (laTile iter (fghsK iterN - 1) i).edges.2.1 = BigPort.E.strip iterN i ∧
    (laTile iter i 0).edges.2.2.1 = BigPort.gv.strip iterN i ∧
    (laTile iter i (fghsK iterN - 1)).edges.2.2.2 = BigPort.E.strip iterN i := by
  have _hk := iter.pos; have hV0 : 0 < fghsHalf iterN := by simp [fghsHalf]
  have hVK : fghsHalf iterN < fghsK iterN - 1 := by simp [fghsHalf, fghsK]; omega
  have hneV : fghsK iterN - 1 ≠ fghsHalf iterN := (by omega); have hn0 : ¬ fghsHalf iterN < 0 := by omega
  have h0ne : (0 : Nat) ≠ fghsHalf iterN := (by omega); refine ⟨?_, ?_, ?_, ?_⟩
  · have hu : (fghsHalf iterN - 0) / 2 = iterN + 1 := by simp [fghsHalf]
    have hev : (fghsHalf iterN - 0) % 2 = 0 := by simp [fghsHalf]
    have hnu : ¬ (fghsHalf iterN - 0) / 2 < iterN := by omega
    have hv : laHasVert iter ((fghsHalf iterN - 0) / 2) = false := by simp only [laHasVert, hnu, dite_false]
    have hlt := laStepVal_lt iter (i - (fghsHalf iterN + 1)); dsimp only [laTile, BigPort.strip]
    by_cases h1 : i < fghsHalf iterN
    · have hne1 : i ≠ fghsHalf iterN := (by omega); simp only [h1, h0ne, hne1, ↓reduceIte]; rfl
    · by_cases h2 : i = fghsHalf iterN
      · simp only [h2, Nat.lt_irrefl, hn0, h0ne, hev, hnu, dite_false, ↓reduceIte]; rfl
      · have hns : ¬ ((fghsHalf iterN - 0) / 2 < laStepVal iter (i - (fghsHalf iterN + 1))) := by omega
        simp only [h1, h2, hn0, hev, hv, Bool.not_false, hns, and_false, ↓reduceIte]; rfl
  · dsimp only [laTile, BigPort.strip]; by_cases h1 : i < fghsHalf iterN
    · simp only [h1, hneV, ↓reduceIte]; rfl
    · by_cases h2 : i = fghsHalf iterN
      · rw [h2]; simp only [Nat.lt_irrefl, hVK, ↓reduceIte]; rfl
      · simp only [h1, h2, hVK, ↓reduceIte]; rfl
  · dsimp only [laTile, BigPort.strip]; simp only [hV0, ↓reduceIte]; split_ifs <;> rfl
  · have hn1 : ¬ fghsK iterN - 1 < fghsHalf iterN := (by omega); have hn2 : fghsK iterN - 1 ≠ fghsHalf iterN := by omega
    dsimp only [laTile, BigPort.strip]; simp only [hn1, hn2, ↓reduceIte]; by_cases hgt : fghsHalf iterN < i
    · simp only [hgt, ↓reduceIte]; rfl
    · have hw1 : ¬ fghsK iterN - 1 - (fghsHalf iterN + 1) < (fghsHalf iterN - i) / 2 := by
        simp [fghsK, fghsHalf] at *; omega
      have hw2 : fghsK iterN - 1 - (fghsHalf iterN + 1) ≠ (fghsHalf iterN - i) / 2 := by
        simp [fghsK, fghsHalf] at *; omega
      have hw3 : ¬ fghsK iterN - 1 - (fghsHalf iterN + 1) ≤ (fghsHalf iterN - i - 1) / 2 := by
        simp [fghsK, fghsHalf] at *; omega
      simp only [hgt, hw1, hw2, hw3, false_and, ↓reduceIte]; split_ifs <;> rfl
private theorem bigKindTile_borders {iterN : Nat} (iter : PreprocIterInstance iterN) (B : BigKind)
    (i : Nat) (hi : i < fghsK iterN) :
    (bigKindTile iter B 0 i).edges.1 = B.ports.1.strip iterN i ∧
    (bigKindTile iter B (fghsK iterN - 1) i).edges.2.1 = B.ports.2.1.strip iterN i ∧
    (bigKindTile iter B i 0).edges.2.2.1 = B.ports.2.2.1.strip iterN i ∧
    (bigKindTile iter B i (fghsK iterN - 1)).edges.2.2.2 = B.ports.2.2.2.strip iterN i := by
  cases B
  case bG7 =>
    have h2 : fghsHalf iterN + 1 < fghsK iterN - 1 := by simp [fghsHalf, fghsK]; omega
    have hrb := g7Rel5_bounds (V := fghsHalf iterN) (by simp [fghsHalf])
    dsimp only [bigKindTile, g7Tile, BigKind.ports, BigPort.strip]; rw [hrb.1, hrb.2.1 _ h2]
    generalize hr : g7Rel5 (fghsHalf iterN) i = r; have h2i : i = fghsHalf iterN ↔ r = 2 := by rw [← hr, hrb.2.2.1]
    fin_cases r <;> simp [h2i, g7Tile5, TileKind.edges]
  case bO7 =>
    have h2 : fghsHalf iterN + 1 < fghsK iterN - 1 := by simp [fghsHalf, fghsK]; omega
    have hrb := g7Rel5_bounds (V := fghsHalf iterN) (by simp [fghsHalf])
    dsimp only [bigKindTile, o7Tile, g7Tile, BigKind.ports, BigPort.strip]
    rw [Nat.sub_zero, Nat.sub_self, hrb.1, hrb.2.1 _ h2]
    generalize hr : g7Rel5 (fghsHalf iterN) (fghsK iterN - 1 - i) = r
    have h2i : i = fghsHalf iterN ↔ r = 2 := by rw [← hr, hrb.2.2.1]; simp [fghsK, fghsHalf]; omega
    fin_cases r <;> simp [h2i, g7Tile5, TileKind.laToLb, TileKind.edges]
  case bLA => exact laTile_borders iter i hi
  case bLB =>
    have hi' : fghsK iterN - 1 - i < fghsK iterN := by omega
    obtain ⟨hLA0, hLAR, hLAB, hLAT⟩ := laTile_borders iter (fghsK iterN - 1 - i) hi'
    have hsub : fghsK iterN - 1 - (fghsK iterN - 1) = 0 := Nat.sub_self _
    have hsw : ∀ {cx cy : Nat} (T : TileKind), T = laTile iter cx cy →
        (T.laToLb.edges.1 = T.edges.2.1.swapSym ∧ T.laToLb.edges.2.1 = T.edges.1.swapSym ∧
         T.laToLb.edges.2.2.1 = T.edges.2.2.2.swapSym ∧ T.laToLb.edges.2.2.2 = T.edges.2.2.1.swapSym) :=
      fun {cx cy} T hT => by rw [(laToLb_edges (hT ▸ laTile_isLABase iter cx cy)).1]; exact ⟨rfl, rfl, rfl, rfl⟩
    have hHalf : fghsK iterN - 1 - i = fghsHalf iterN ↔ i = fghsHalf iterN := by simp [fghsK, fghsHalf]; omega
    dsimp only [bigKindTile, lbTile, BigKind.ports]; rw [Nat.sub_zero, hsub]
    refine ⟨(hsw _ rfl).1.trans (by rw [hLAR]; rfl), ?_, (hsw _ rfl).2.2.1.trans (by rw [hLAT]; rfl), ?_⟩
    · rw [(hsw _ rfl).2.1, hLA0]; dsimp only [BigPort.strip]; simp only [hHalf]; split_ifs <;> rfl
    · rw [(hsw _ rfl).2.2.2, hLAB]; dsimp only [BigPort.strip]; simp only [hHalf]; split_ifs <;> rfl
  all_goals
    have hsp := seg4_props (V := fghsHalf iterN) (by simp [fghsHalf]); dsimp only [bigKindTile]
    rw [hsp.1, hsp.2.1 (fghsK iterN - 1) (by simp [fghsHalf, fghsK]; omega),
      bigPort_strip_eq, bigPort_strip_eq, bigPort_strip_eq, bigPort_strip_eq]
    exact bigTile4_borders_eq _ _ rfl
private def fghsCleanEoL {eolN : Nat} (heol : 2 ≤ eolN) (eol : PreprocEoLInstance eolN) : PreprocEoLInstance eolN :=
  if _ : eol.succ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ ∧ eol.pred ⟨0, by omega⟩ = ⟨0, by omega⟩ then eol
  else
    { pos := eol.pos
      succ := fun v => if v.val = 0 then ⟨1, by omega⟩ else v
      pred := fun v => if v.val = 1 then ⟨0, by omega⟩ else v
      mutual_succ := fun v hv => by
        by_cases h0 : v.val = 0
        · simp [h0] at hv ⊢; exact Fin.ext h0.symm
        · simp [h0] at hv
      mutual_pred := fun v hv => by
        by_cases h1 : v.val = 1
        · simp [h1] at hv ⊢; exact Fin.ext h1.symm
        · simp [h1] at hv }
private def fghsBigKind {eolN : Nat} (e' : PreprocEoLInstance eolN) (bx byy : Nat) : BigKind :=
  if hbx : bx < eolN then if hby : byy < eolN then
    let vx : Fin eolN := ⟨bx, hbx⟩; let vy : Fin eolN := ⟨byy, hby⟩
    if bx = 0 then if byy = 0 then .bS else .bE2
    else if byy = 0 then
      let s0 := (e'.succ ⟨0, e'.pos⟩).val
      if bx < s0 then .bBotG1 else if bx = s0 then .bBotG3 else .bE1
    else if bx = byy then
      let s := e'.succ vx; let p := e'.pred vx; let ig := p ≠ vx ∧ p.val < bx; let io := p ≠ vx ∧ bx < p.val
      let og := s ≠ vx ∧ bx < s.val; let oo := s ≠ vx ∧ s.val < bx
      if ig ∧ oo then .bLA else if io ∧ og then .bLB else if ig ∧ og then .bG4 else if io ∧ oo then .bO4
      else if og then .bG5 else if ig then .bG6 else if oo then .bO5 else if io then .bO6 else .bE1
    else if byy < bx then
      let s := e'.succ vy; let p := e'.pred vx
      if s ≠ vy ∧ byy < s.val ∧ bx = s.val then .bG3
      else let gh := s ≠ vy ∧ byy < s.val ∧ bx < s.val; let gv := p ≠ vx ∧ p.val < byy
        if gh ∧ gv then .bG7 else if gh then .bG1 else if gv then .bG2 else .bE1
    else
      let s := e'.succ vy; let p := e'.pred vx
      if s ≠ vy ∧ s.val < byy ∧ s.val = bx then .bO3
      else let oh := s ≠ vy ∧ s.val < byy ∧ s.val < bx; let ov := p ≠ vx ∧ byy < p.val
        if oh ∧ ov then .bO7 else if oh then .bO1 else if ov then .bO2 else .bE1
  else .bE1 else .bE1
private theorem diagBigKind_ports (ig io og oo : Bool)
    (h1 : ¬ (ig = true ∧ io = true)) (h2 : ¬ (og = true ∧ oo = true)) :
    (if ig = true ∧ oo = true then BigKind.bLA else if io = true ∧ og = true then .bLB
      else if ig = true ∧ og = true then .bG4 else if io = true ∧ oo = true then .bO4
      else if og = true then .bG5 else if ig = true then .bG6
      else if oo = true then .bO5 else if io = true then .bO6 else .bE1).ports =
      (if oo = true then BigPort.oh else .E, if og = true then .gh else .E,
       if ig = true then .gv else .E, if io = true then .ov else .E) := by
  cases ig <;> cases io <;> cases og <;> cases oo <;> first
    | exact absurd ⟨rfl, rfl⟩ h1 | exact absurd ⟨rfl, rfl⟩ h2 | decide
private theorem lowerBigKind_ports (c gh gv : Bool) (h1 : ¬ (c = true ∧ gh = true)) (h2 : ¬ (c = true ∧ gv = true)) :
    (if c = true then BigKind.bG3 else if gh = true ∧ gv = true then .bG7
      else if gh = true then .bG1 else if gv = true then .bG2 else .bE1).ports =
      (if c = true ∨ gh = true then .gh else .E, if gh = true then .gh else .E,
       if gv = true then .gv else .E, if c = true ∨ gv = true then .gv else .E) := by
  cases c <;> cases gh <;> cases gv <;> first
    | exact absurd ⟨rfl, rfl⟩ h1 | exact absurd ⟨rfl, rfl⟩ h2 | decide
private theorem upperBigKind_ports (c oh ov : Bool) (h1 : ¬ (c = true ∧ oh = true)) (h2 : ¬ (c = true ∧ ov = true)) :
    (if c = true then BigKind.bO3 else if oh = true ∧ ov = true then .bO7
      else if oh = true then .bO1 else if ov = true then .bO2 else .bE1).ports =
      (if oh = true then .oh else .E, if c = true ∨ oh = true then .oh else .E,
       if c = true ∨ ov = true then .ov else .E, if ov = true then .ov else .E) := by
  cases c <;> cases oh <;> cases ov <;> first
    | exact absurd ⟨rfl, rfl⟩ h1 | exact absurd ⟨rfl, rfl⟩ h2 | decide
private theorem fghsBigKind_ports_char {eolN : Nat} (e' : PreprocEoLInstance eolN)
    {bx byy : Nat} (hbx : bx < eolN) (hby : byy < eolN) :
    (bx = 0 → byy = 0 → (fghsBigKind e' bx byy).ports = (.sL, .botGh, .sB, .e2T)) ∧
    (bx = 0 → byy ≠ 0 → (fghsBigKind e' bx byy).ports = (.e2L, .E, .e2T, .e2T)) ∧
    (bx ≠ 0 → byy = 0 → let s0 := (e'.succ ⟨0, e'.pos⟩).val
      (fghsBigKind e' bx byy).ports =
        (if bx ≤ s0 then .botGh else .E, if bx < s0 then .botGh else .E, .E, if bx = s0 then .gv else .E)) ∧
    (bx ≠ 0 → byy ≠ 0 → bx = byy →
      let vx : Fin eolN := ⟨bx, hbx⟩; let s := e'.succ vx; let p := e'.pred vx
      (fghsBigKind e' bx byy).ports =
        (if s ≠ vx ∧ s.val < bx then .oh else .E, if s ≠ vx ∧ bx < s.val then .gh else .E,
         if p ≠ vx ∧ p.val < bx then .gv else .E, if p ≠ vx ∧ bx < p.val then .ov else .E)) ∧
    (bx ≠ 0 → byy ≠ 0 → byy < bx →
      let vx : Fin eolN := ⟨bx, hbx⟩; let vy : Fin eolN := ⟨byy, hby⟩; let s := e'.succ vy; let p := e'.pred vx
      (fghsBigKind e' bx byy).ports =
        (if s ≠ vy ∧ byy < s.val ∧ bx ≤ s.val then .gh else .E,
         if s ≠ vy ∧ byy < s.val ∧ bx < s.val then .gh else .E,
         if p ≠ vx ∧ p.val < byy then .gv else .E,
         if (s ≠ vy ∧ byy < s.val ∧ bx = s.val) ∨ (p ≠ vx ∧ p.val < byy) then .gv else .E)) ∧
    (bx ≠ 0 → byy ≠ 0 → bx < byy →
      let vx : Fin eolN := ⟨bx, hbx⟩; let vy : Fin eolN := ⟨byy, hby⟩; let s := e'.succ vy; let p := e'.pred vx
      (fghsBigKind e' bx byy).ports =
        (if s ≠ vy ∧ s.val < byy ∧ s.val < bx then .oh else .E,
         if s ≠ vy ∧ s.val < byy ∧ s.val ≤ bx then .oh else .E,
         if (s ≠ vy ∧ s.val < byy ∧ s.val = bx) ∨ (p ≠ vx ∧ byy < p.val) then .ov else .E,
         if p ≠ vx ∧ byy < p.val then .ov else .E)) := by
  refine ⟨fun hb0 hy0 => ?_, fun hb0 hy0 => ?_, fun hb0 hy0 => ?_,
    fun hb0 hy0 heq => ?_, fun hb0 hy0 hlt => ?_, fun hb0 hy0 hlt => ?_⟩
  · dsimp only [fghsBigKind]; simp only [hbx, hby, dite_true, eq_true hb0, eq_true hy0, ↓reduceIte]; rfl
  · dsimp only [fghsBigKind]; simp only [hbx, hby, dite_true, eq_true hb0, eq_false hy0, ↓reduceIte]; rfl
  · dsimp only [fghsBigKind]; simp only [hbx, hby, dite_true, eq_false hb0, eq_true hy0, ↓reduceIte]
    by_cases h1 : bx < (e'.succ ⟨0, e'.pos⟩).val
    · simp only [eq_true h1, eq_true (by omega : bx ≤ (e'.succ ⟨0, e'.pos⟩).val),
        eq_false (by omega : bx ≠ (e'.succ ⟨0, e'.pos⟩).val), ↓reduceIte]; rfl
    · by_cases h2 : bx = (e'.succ ⟨0, e'.pos⟩).val
      · simp only [eq_false h1, eq_true h2, eq_true (by omega : bx ≤ (e'.succ ⟨0, e'.pos⟩).val), ↓reduceIte]; rfl
      · simp only [eq_false h1, eq_false h2, eq_false (by omega : ¬ bx ≤ (e'.succ ⟨0, e'.pos⟩).val), ↓reduceIte]; rfl
  · dsimp only [fghsBigKind]; simp only [hbx, hby, dite_true, eq_false hb0, eq_false hy0, eq_true heq, ↓reduceIte]
    have D := diagBigKind_ports
      (decide (e'.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ (e'.pred ⟨bx, hbx⟩).val < bx))
      (decide (e'.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ bx < (e'.pred ⟨bx, hbx⟩).val))
      (decide (e'.succ ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ bx < (e'.succ ⟨bx, hbx⟩).val))
      (decide (e'.succ ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ (e'.succ ⟨bx, hbx⟩).val < bx))
      (by simp only [decide_eq_true_eq]; omega) (by simp only [decide_eq_true_eq]; omega)
    simpa only [decide_eq_true_eq] using D
  · dsimp only [fghsBigKind]
    simp only [hbx, hby, dite_true, eq_false hb0, eq_false hy0, eq_false (Nat.ne_of_gt hlt), eq_true hlt, ↓reduceIte]
    have hcgv : ¬ ((e'.succ ⟨byy, hby⟩ ≠ ⟨byy, hby⟩ ∧ byy < (e'.succ ⟨byy, hby⟩).val ∧
        bx = (e'.succ ⟨byy, hby⟩).val) ∧ (e'.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ (e'.pred ⟨bx, hbx⟩).val < byy)) := by
      rintro ⟨hc, hgv⟩; have hsx : e'.succ ⟨byy, hby⟩ = ⟨bx, hbx⟩ := Fin.ext hc.2.2.symm
      have hpv : e'.pred ⟨bx, hbx⟩ = ⟨byy, hby⟩ := by rw [← hsx]; exact e'.mutual_succ ⟨byy, hby⟩ hc.1
      rw [hpv] at hgv; exact Nat.lt_irrefl _ hgv.2
    have D := lowerBigKind_ports
      (decide (e'.succ ⟨byy, hby⟩ ≠ ⟨byy, hby⟩ ∧ byy < (e'.succ ⟨byy, hby⟩).val ∧ bx = (e'.succ ⟨byy, hby⟩).val))
      (decide (e'.succ ⟨byy, hby⟩ ≠ ⟨byy, hby⟩ ∧ byy < (e'.succ ⟨byy, hby⟩).val ∧ bx < (e'.succ ⟨byy, hby⟩).val))
      (decide (e'.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ (e'.pred ⟨bx, hbx⟩).val < byy))
      (by simp only [decide_eq_true_eq]; omega) (by simpa only [decide_eq_true_eq] using hcgv)
    simp only [decide_eq_true_eq] at D; have hEq : ((e'.succ ⟨byy, hby⟩ ≠ ⟨byy, hby⟩ ∧ byy < (e'.succ ⟨byy, hby⟩).val ∧
          bx = (e'.succ ⟨byy, hby⟩).val) ∨
        (e'.succ ⟨byy, hby⟩ ≠ ⟨byy, hby⟩ ∧ byy < (e'.succ ⟨byy, hby⟩).val ∧ bx < (e'.succ ⟨byy, hby⟩).val)) ↔
        (e'.succ ⟨byy, hby⟩ ≠ ⟨byy, hby⟩ ∧ byy < (e'.succ ⟨byy, hby⟩).val ∧
          bx ≤ (e'.succ ⟨byy, hby⟩).val) := by
      constructor
      · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩) <;> exact ⟨a, b, by omega⟩
      · rintro ⟨a, b, c⟩; rcases Nat.eq_or_lt_of_le c with h | h
        · exact Or.inl ⟨a, b, h⟩
        · exact Or.inr ⟨a, b, h⟩
    simpa only [hEq] using D
  · dsimp only [fghsBigKind]; simp only [hbx, hby, dite_true, eq_false hb0, eq_false hy0,
      eq_false (Nat.ne_of_lt hlt), eq_false (Nat.not_lt_of_gt hlt), ↓reduceIte]
    have hcov : ¬ ((e'.succ ⟨byy, hby⟩ ≠ ⟨byy, hby⟩ ∧ (e'.succ ⟨byy, hby⟩).val < byy ∧
        (e'.succ ⟨byy, hby⟩).val = bx) ∧ (e'.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ byy < (e'.pred ⟨bx, hbx⟩).val)) := by
      rintro ⟨hc, hov⟩; have hsx : e'.succ ⟨byy, hby⟩ = ⟨bx, hbx⟩ := Fin.ext hc.2.2
      have hpv : e'.pred ⟨bx, hbx⟩ = ⟨byy, hby⟩ := by rw [← hsx]; exact e'.mutual_succ ⟨byy, hby⟩ hc.1
      rw [hpv] at hov; exact Nat.lt_irrefl _ hov.2
    have D := upperBigKind_ports
      (decide (e'.succ ⟨byy, hby⟩ ≠ ⟨byy, hby⟩ ∧ (e'.succ ⟨byy, hby⟩).val < byy ∧ (e'.succ ⟨byy, hby⟩).val = bx))
      (decide (e'.succ ⟨byy, hby⟩ ≠ ⟨byy, hby⟩ ∧ (e'.succ ⟨byy, hby⟩).val < byy ∧ (e'.succ ⟨byy, hby⟩).val < bx))
      (decide (e'.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ byy < (e'.pred ⟨bx, hbx⟩).val))
      (by simp only [decide_eq_true_eq]; omega) (by simpa only [decide_eq_true_eq] using hcov)
    simp only [decide_eq_true_eq] at D; have hEq : ((e'.succ ⟨byy, hby⟩ ≠ ⟨byy, hby⟩ ∧ (e'.succ ⟨byy, hby⟩).val < byy ∧
          (e'.succ ⟨byy, hby⟩).val = bx) ∨
        (e'.succ ⟨byy, hby⟩ ≠ ⟨byy, hby⟩ ∧ (e'.succ ⟨byy, hby⟩).val < byy ∧ (e'.succ ⟨byy, hby⟩).val < bx)) ↔
        (e'.succ ⟨byy, hby⟩ ≠ ⟨byy, hby⟩ ∧ (e'.succ ⟨byy, hby⟩).val < byy ∧
          (e'.succ ⟨byy, hby⟩).val ≤ bx) := by
      constructor
      · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩) <;> exact ⟨a, b, by omega⟩
      · rintro ⟨a, b, c⟩; rcases Nat.eq_or_lt_of_le c with h | h
        · exact Or.inl ⟨a, b, h⟩
        · exact Or.inr ⟨a, b, h⟩
    simpa only [hEq] using D
private theorem fghsBigKind_seams {eolN : Nat} (e' : PreprocEoLInstance eolN)
    (hs0 : e'.succ ⟨0, e'.pos⟩ ≠ ⟨0, e'.pos⟩ ∧ e'.pred ⟨0, e'.pos⟩ = ⟨0, e'.pos⟩) (bx byy : Nat) :
    (bx + 1 < eolN → byy < eolN → (fghsBigKind e' bx byy).ports.2.1 = (fghsBigKind e' (bx + 1) byy).ports.1) ∧
    (bx < eolN → byy + 1 < eolN → (fghsBigKind e' bx byy).ports.2.2.2 = (fghsBigKind e' bx (byy + 1)).ports.2.2.1) := by
  have hS0pos : 0 < (e'.succ ⟨0, e'.pos⟩).val := Nat.pos_of_ne_zero fun hz => hs0.1 (Fin.ext hz)
  have hNoSucc0 : ∀ (v : Fin eolN), v.val ≠ 0 → e'.succ v ≠ ⟨0, e'.pos⟩ := fun v hv hs =>
    hv (by have hm := e'.mutual_succ v (fun h => hv (by rw [h] at hs; exact congrArg Fin.val hs))
           rw [hs, hs0.2] at hm; exact congrArg Fin.val hm.symm)
  have hPredSucc : ∀ (u v : Fin eolN), u ≠ v → (e'.succ u = v ↔ e'.pred v = u) := fun u v huv =>
    ⟨fun h => by rw [← h]; exact e'.mutual_succ u (fun hEq => huv (hEq ▸ h)),
     fun h => by rw [← h]; exact e'.mutual_pred v (fun hEq => huv.symm (hEq ▸ h))⟩
  have hKill : ∀ {a b : Nat} (ha : a < eolN) (hb : b < eolN) (hne : a ≠ b),
      e'.succ ⟨a, ha⟩ = ⟨b, hb⟩ → e'.pred ⟨b, hb⟩ = ⟨a, ha⟩ := fun {a b} ha hb hne h =>
    (hPredSucc ⟨a, ha⟩ ⟨b, hb⟩ (fun hx => hne (congrArg Fin.val hx))).mp h
  have hKillR : ∀ {a b : Nat} (ha : a < eolN) (hb : b < eolN) (hne : a ≠ b),
      e'.pred ⟨b, hb⟩ = ⟨a, ha⟩ → e'.succ ⟨a, ha⟩ = ⟨b, hb⟩ := fun {a b} ha hb hne h =>
    (hPredSucc ⟨a, ha⟩ ⟨b, hb⟩ (fun hx => hne (congrArg Fin.val hx))).mpr h
  refine ⟨fun hbx hby => ?_, fun hbx hby => ?_⟩
  · have hbx' : bx < eolN := by omega
    have P := fghsBigKind_ports_char e' hbx' hby; have Q := fghsBigKind_ports_char e' hbx hby
    by_cases hby0 : byy = 0
    · by_cases hbx0 : bx = 0
      · rw [P.1 hbx0 hby0, Q.2.2.1 (by omega) hby0]
        simp only [(by omega : bx + 1 ≤ (e'.succ ⟨0, e'.pos⟩).val), ↓reduceIte]
      · rw [P.2.2.1 hbx0 hby0, Q.2.2.1 (by omega) hby0]
        simp only [show (bx < (e'.succ ⟨0, e'.pos⟩).val) ↔ (bx + 1 ≤ (e'.succ ⟨0, e'.pos⟩).val) by omega]
    · by_cases hbx0 : bx = 0
      · rw [P.2.1 hbx0 hby0]; by_cases hby1 : byy = 1
        · rw [Q.2.2.2.1 (by omega) hby0 (by omega)]; have hs1 : (e'.succ ⟨bx + 1, hbx⟩).val ≠ 0 :=
            fun hz => hNoSucc0 ⟨bx + 1, hbx⟩ (Nat.succ_ne_zero bx) (Fin.ext hz)
          have hnlt1 : ¬ (e'.succ ⟨bx + 1, hbx⟩).val < bx + 1 := fun hlt => hs1 (by omega)
          simp only [eq_false hnlt1, and_false, ↓reduceIte]
        · rw [Q.2.2.2.2.2 (by omega) hby0 (by omega)]
          have hsB : (e'.succ ⟨byy, hby⟩).val ≠ 0 := fun hz => hNoSucc0 _ hby0 (Fin.ext hz)
          have hnltB : ¬ (e'.succ ⟨byy, hby⟩).val < bx + 1 := fun hlt => hsB (by omega)
          simp only [eq_false hnltB, and_false, ↓reduceIte]
      · by_cases h1 : bx = byy
        · rw [P.2.2.2.1 hbx0 hby0 h1, Q.2.2.2.2.1 (by omega) hby0 (by omega)]
          have hv : (⟨bx, hbx'⟩ : Fin eolN) = ⟨byy, hby⟩ := Fin.ext h1; rw [hv]
          simp only [show (bx < (e'.succ ⟨byy, hby⟩).val) ↔
              (byy < (e'.succ ⟨byy, hby⟩).val ∧ bx + 1 ≤ (e'.succ ⟨byy, hby⟩).val) by omega]
        · by_cases h2 : byy < bx
          · rw [P.2.2.2.2.1 hbx0 hby0 h2, Q.2.2.2.2.1 (by omega) hby0 (by omega)]
            simp only [show (bx < (e'.succ ⟨byy, hby⟩).val) ↔ (bx + 1 ≤ (e'.succ ⟨byy, hby⟩).val) by omega]
          · by_cases h3 : bx + 1 = byy
            · rw [P.2.2.2.2.2 hbx0 hby0 (by omega), Q.2.2.2.1 (by omega) hby0 h3]
              have hv : (⟨bx + 1, hbx⟩ : Fin eolN) = ⟨byy, hby⟩ := Fin.ext h3; rw [hv]
              simp only [show ((e'.succ ⟨byy, hby⟩).val < byy ∧ (e'.succ ⟨byy, hby⟩).val ≤ bx) ↔
                  ((e'.succ ⟨byy, hby⟩).val < bx + 1) by omega]
            · rw [P.2.2.2.2.2 hbx0 hby0 (by omega), Q.2.2.2.2.2 (by omega) hby0 (by omega)]
              simp only [show ((e'.succ ⟨byy, hby⟩).val ≤ bx) ↔ ((e'.succ ⟨byy, hby⟩).val < bx + 1) by omega]
  · have hby' : byy < eolN := by omega
    have P := fghsBigKind_ports_char e' hbx hby'; have Q := fghsBigKind_ports_char e' hbx hby
    by_cases hbx0 : bx = 0
    · by_cases hby0 : byy = 0
      · rw [P.1 hbx0 hby0, Q.2.1 hbx0 (by omega)]
      · rw [P.2.1 hbx0 hby0, Q.2.1 hbx0 (by omega)]
    · by_cases hby0 : byy = 0
      · have hEq : (bx = (e'.succ ⟨0, e'.pos⟩).val) ↔
            (e'.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ (e'.pred ⟨bx, hbx⟩).val < byy + 1) := by
          constructor
          · intro h; have hp := hKill e'.pos hbx (by omega) (Fin.ext h.symm)
            rw [hp]; dsimp only; exact ⟨fun hx => hbx0 (congrArg Fin.val hx).symm, Nat.zero_lt_succ byy⟩
          · rintro ⟨hne, hlt⟩; have hp0 : (e'.pred ⟨bx, hbx⟩).val = 0 := by
              rw [hby0] at hlt; exact Nat.lt_one_iff.mp hlt
            have hs := hKillR e'.pos hbx (by omega) (Fin.ext hp0); exact congrArg Fin.val hs.symm
        by_cases hbx1 : bx = 1
        · rw [P.2.2.1 hbx0 hby0, Q.2.2.2.1 (by omega) (by omega) (by omega)]
          simp only [hEq, show byy + 1 = bx by omega]
        · rw [P.2.2.1 hbx0 hby0, Q.2.2.2.2.1 (by omega) (by omega) (by omega)]; simp only [hEq]
      · by_cases h1 : bx = byy
        · rw [P.2.2.2.1 hbx0 hby0 h1, Q.2.2.2.2.2 (by omega) (by omega) (by omega)]
          have hEq : (e'.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ bx < (e'.pred ⟨bx, hbx⟩).val) ↔
              ((e'.succ ⟨byy + 1, hby⟩ ≠ ⟨byy + 1, hby⟩ ∧ (e'.succ ⟨byy + 1, hby⟩).val < byy + 1 ∧
                (e'.succ ⟨byy + 1, hby⟩).val = bx) ∨
               (e'.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ byy + 1 < (e'.pred ⟨bx, hbx⟩).val)) := by
            constructor
            · rintro ⟨hne, hlt⟩; by_cases hp1 : (e'.pred ⟨bx, hbx⟩).val = byy + 1
              · left; have hs := hKillR hby hbx (by omega) (Fin.ext hp1); rw [hs]; dsimp only
                exact ⟨fun hx => by have hv := congrArg Fin.val hx; dsimp at hv; omega, by omega, rfl⟩
              · right; exact ⟨hne, by omega⟩
            · rintro (⟨hne, _, heq⟩ | ⟨hne, hlt⟩)
              · have hp := hKill hby hbx (by omega) (Fin.ext heq); rw [hp]; dsimp only
                exact ⟨fun hx => by have hv := congrArg Fin.val hx; dsimp at hv; omega, by omega⟩
              · exact ⟨hne, by omega⟩
          simp only [hEq]
        · by_cases h2 : byy < bx
          · have hEq : ((e'.succ ⟨byy, hby'⟩ ≠ ⟨byy, hby'⟩ ∧ byy < (e'.succ ⟨byy, hby'⟩).val ∧
                  bx = (e'.succ ⟨byy, hby'⟩).val) ∨
                (e'.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ (e'.pred ⟨bx, hbx⟩).val < byy)) ↔
                (e'.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ (e'.pred ⟨bx, hbx⟩).val < byy + 1) := by
              constructor
              · rintro (⟨hne, _, heq⟩ | ⟨hne, hlt⟩)
                · have hp := hKill hby' hbx (by omega) (Fin.ext heq.symm); rw [hp]; dsimp only
                  exact ⟨fun hx => by have hv := congrArg Fin.val hx; dsimp at hv; omega, by omega⟩
                · exact ⟨hne, by omega⟩
              · rintro ⟨hne, hlt⟩; by_cases hpb : (e'.pred ⟨bx, hbx⟩).val = byy
                · left; have hs := hKillR hby' hbx (by omega) (Fin.ext hpb); rw [hs]; dsimp only
                  exact ⟨fun hx => by have hv := congrArg Fin.val hx; dsimp at hv; omega, h2, rfl⟩
                · right; exact ⟨hne, by omega⟩
            by_cases h3 : bx = byy + 1
            · rw [P.2.2.2.2.1 hbx0 hby0 h2, Q.2.2.2.1 (by omega) (by omega) h3]; simp only [hEq, ← h3]
            · rw [P.2.2.2.2.1 hbx0 hby0 h2, Q.2.2.2.2.1 (by omega) (by omega) (by omega)]; simp only [hEq]
          · rw [P.2.2.2.2.2 hbx0 hby0 (by omega), Q.2.2.2.2.2 (by omega) (by omega) (by omega)]
            have hEq : (e'.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ byy < (e'.pred ⟨bx, hbx⟩).val) ↔
                ((e'.succ ⟨byy + 1, hby⟩ ≠ ⟨byy + 1, hby⟩ ∧ (e'.succ ⟨byy + 1, hby⟩).val < byy + 1 ∧
                  (e'.succ ⟨byy + 1, hby⟩).val = bx) ∨
                 (e'.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ byy + 1 < (e'.pred ⟨bx, hbx⟩).val)) := by
              constructor
              · rintro ⟨hne, hlt⟩; by_cases hp1 : (e'.pred ⟨bx, hbx⟩).val = byy + 1
                · left; have hs := hKillR hby hbx (by omega) (Fin.ext hp1); rw [hs]; dsimp only
                  exact ⟨fun hx => by have hv := congrArg Fin.val hx; dsimp at hv; omega, by omega, rfl⟩
                · right; exact ⟨hne, by omega⟩
              · rintro (⟨_, _, heq⟩ | ⟨hne, hlt⟩)
                · have hp := hKill hby hbx (by omega) (Fin.ext heq); rw [hp]; dsimp only
                  exact ⟨fun hx => by have hv := congrArg Fin.val hx; dsimp at hv; omega, by omega⟩
                · exact ⟨hne, by omega⟩
            simp only [hEq]
private def fghsTileAt {eolN iterN : Nat} (e' : PreprocEoLInstance eolN)
    (iter : PreprocIterInstance iterN) (tx ty : Nat) : TileKind :=
  bigKindTile iter (fghsBigKind e' (tx / fghsK iterN) (ty / fghsK iterN)) (tx % fghsK iterN) (ty % fghsK iterN)
private theorem nat_step_div_mod (K a b : Nat) (hK : 1 < K) (_hab : a < b * K) :
    (a % K + 1 < K → (a + 1) / K = a / K ∧ (a + 1) % K = a % K + 1) ∧
    (¬ a % K + 1 < K → (a + 1) / K = a / K + 1 ∧ (a + 1) % K = 0 ∧ a % K = K - 1 ∧
      (a / K + 1 < b ↔ a + 1 < b * K)) := by
  have hK0 : 0 < K := by omega
  have hlt := Nat.mod_lt a hK0; have hdiv := Nat.div_add_mod a K; rw [mul_comm K (a / K)] at hdiv; constructor
  · intro hm; refine ⟨?_, ?_⟩
    · have hlt2 : a + 1 < (a / K + 1) * K := by rw [Nat.add_mul, one_mul]; omega
      have hge2 : (a / K) * K ≤ a + 1 := by omega
      exact le_antisymm (Nat.div_lt_iff_lt_mul hK0 |>.mpr hlt2 |> Nat.lt_succ_iff.mp)
        (Nat.le_div_iff_mul_le hK0 |>.mpr hge2)
    · rw [Nat.add_mod, Nat.mod_eq_of_lt hK, Nat.mod_eq_of_lt hm]
  · intro hnm; have hm : a % K = K - 1 := by omega
    have ha1 : a + 1 = (a / K + 1) * K := by rw [Nat.add_mul, one_mul]; omega
    exact ⟨by rw [ha1, Nat.mul_div_left _ hK0], by rw [ha1, Nat.mul_mod_left], hm,
      by rw [ha1]; constructor <;> intro h <;> [exact Nat.mul_lt_mul_of_pos_right h hK0;
        exact Nat.lt_of_mul_lt_mul_right h]⟩
private theorem fghsTileAt_seams {eolN iterN : Nat} (e' : PreprocEoLInstance eolN)
    (hs0 : e'.succ ⟨0, e'.pos⟩ ≠ ⟨0, e'.pos⟩ ∧ e'.pred ⟨0, e'.pos⟩ = ⟨0, e'.pos⟩)
    (iter : PreprocIterInstance iterN) (tx ty : Nat) :
    (tx + 1 < eolN * fghsK iterN → ty < eolN * fghsK iterN →
      (fghsTileAt e' iter tx ty).edges.2.1 = (fghsTileAt e' iter (tx + 1) ty).edges.1) ∧
    (tx < eolN * fghsK iterN → ty + 1 < eolN * fghsK iterN →
      (fghsTileAt e' iter tx ty).edges.2.2.2 = (fghsTileAt e' iter tx (ty + 1)).edges.2.2.1) := by
  have hK : 0 < fghsK iterN := (by simp [fghsK]); have hK1 : 1 < fghsK iterN := by simp [fghsK]
  refine ⟨fun htx hty => ?_, fun htx hty => ?_⟩
  · dsimp only [fghsTileAt]; have hs := nat_step_div_mod (fghsK iterN) tx eolN hK1 (by omega)
    by_cases hm : tx % fghsK iterN + 1 < fghsK iterN
    · obtain ⟨hd, hr⟩ := hs.1 hm; rw [hd, hr]; exact bigKindTile_inner_h iter _ hm (Nat.mod_lt _ hK)
    · obtain ⟨hd, hr, hmod, hlt⟩ := hs.2 hm; rw [hd, hr, hmod]
      have hby : ty / fghsK iterN < eolN := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      rw [(bigKindTile_borders iter _ _ (Nat.mod_lt _ hK)).2.1, (bigKindTile_borders iter _ _ (Nat.mod_lt _ hK)).1]
      exact congrArg (BigPort.strip iterN (ty % fghsK iterN))
        ((fghsBigKind_seams e' hs0 (tx / fghsK iterN) (ty / fghsK iterN)).1 (hlt.mpr htx) hby)
  · dsimp only [fghsTileAt]; have hs := nat_step_div_mod (fghsK iterN) ty eolN hK1 (by omega)
    by_cases hm : ty % fghsK iterN + 1 < fghsK iterN
    · obtain ⟨hd, hr⟩ := hs.1 hm; rw [hd, hr]; exact bigKindTile_inner_v iter _ (Nat.mod_lt _ hK) hm
    · obtain ⟨hd, hr, hmod, hlt⟩ := hs.2 hm; rw [hd, hr, hmod]
      have hbx : tx / fghsK iterN < eolN := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      rw [(bigKindTile_borders iter _ _ (Nat.mod_lt _ hK)).2.2.2,
          (bigKindTile_borders iter _ _ (Nat.mod_lt _ hK)).2.2.1]
      exact congrArg (BigPort.strip iterN (tx % fghsK iterN))
        ((fghsBigKind_seams e' hs0 (tx / fghsK iterN) (ty / fghsK iterN)).2 hbx (hlt.mpr hty))
private def fghsCornerAt {eolN iterN : Nat} (e' : PreprocEoLInstance eolN)
    (iter : PreprocIterInstance iterN) (gx gy tx ty : Nat) : ColorCorner :=
  if h : gx - 8 * tx < 9 ∧ gy - 8 * ty < 9 then
    tileCorner (fghsTileAt e' iter tx ty) ⟨gx - 8 * tx, h.1⟩ ⟨gy - 8 * ty, h.2⟩
  else cKL
private def fghsCorner {eolN iterN : Nat} (e' : PreprocEoLInstance eolN)
    (iter : PreprocIterInstance iterN) (gx gy : Nat) : ColorCorner :=
  let TK := eolN * fghsK iterN; let N := TK * 8
  fghsCornerAt e' iter gx gy (if gx < N then gx / 8 else TK - 1) (if gy < N then gy / 8 else TK - 1)
private theorem fghsCorner_agree {eolN iterN : Nat} (e' : PreprocEoLInstance eolN)
    (hs0 : e'.succ ⟨0, e'.pos⟩ ≠ ⟨0, e'.pos⟩ ∧ e'.pred ⟨0, e'.pos⟩ = ⟨0, e'.pos⟩)
    (iter : PreprocIterInstance iterN) {tx ty dx dy : Nat}
    (htx : tx < eolN * fghsK iterN) (hty : ty < eolN * fghsK iterN) (hdx : dx ≤ 8) (hdy : dy ≤ 8) :
    fghsCorner e' iter (8 * tx + dx) (8 * ty + dy) =
      tileCorner (fghsTileAt e' iter tx ty) ⟨dx, by omega⟩ ⟨dy, by omega⟩ := by
  let TK := eolN * fghsK iterN; have hsx : (if 8 * tx + dx < TK * 8 then (8 * tx + dx) / 8 else TK - 1) =
      if dx = 8 ∧ tx + 1 < TK then tx + 1 else tx := by split_ifs <;> omega
  have hsy : (if 8 * ty + dy < TK * 8 then (8 * ty + dy) / 8 else TK - 1) =
      if dy = 8 ∧ ty + 1 < TK then ty + 1 else ty := by split_ifs <;> omega
  dsimp only [TK] at hsx hsy; dsimp only [fghsCorner]; rw [hsx, hsy]; dsimp only [fghsCornerAt]
  by_cases hx : dx = 8 ∧ tx + 1 < eolN * fghsK iterN <;> by_cases hy : dy = 8 ∧ ty + 1 < eolN * fghsK iterN
  · simp only [eq_true hx, eq_true hy, ↓reduceIte]; split_ifs with hbd
    · have h1 := (tileCorner_edges (fghsTileAt e' iter (tx + 1) (ty + 1)) ⟨0, by decide⟩).1
      have h2 := (fghsTileAt_seams e' hs0 iter tx (ty + 1)).1 hx.2 hy.2
      have h3 := (tileCorner_edges (fghsTileAt e' iter tx (ty + 1)) ⟨0, by decide⟩).2.1
      have h4 := (tileCorner_edges (fghsTileAt e' iter tx (ty + 1)) ⟨8, by decide⟩).2.2.1
      have h5 := (fghsTileAt_seams e' hs0 iter tx ty).2 htx hy.2
      have h6 := (tileCorner_edges (fghsTileAt e' iter tx ty) ⟨8, by decide⟩).2.2.2
      have hx0 : (⟨8 * tx + dx - 8 * (tx + 1), hbd.1⟩ : Fin 9) = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
      have hy0 : (⟨8 * ty + dy - 8 * (ty + 1), hbd.2⟩ : Fin 9) = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
      rw [hx0, hy0, (Fin.ext hx.1 : (⟨dx, by omega⟩ : Fin 9) = ⟨8, by decide⟩),
        (Fin.ext hy.1 : (⟨dy, by omega⟩ : Fin 9) = ⟨8, by decide⟩)]
      exact h1.trans (by rw [← h2, ← h3, h4, ← h5, ← h6])
    · exfalso; exact hbd ⟨by omega, by omega⟩
  · simp only [eq_true hx, eq_false hy, ↓reduceIte]; split_ifs with hbd
    · have h1 := (tileCorner_edges (fghsTileAt e' iter (tx + 1) ty) ⟨dy, by omega⟩).1
      have h2 := (fghsTileAt_seams e' hs0 iter tx ty).1 hx.2 hty
      have h3 := (tileCorner_edges (fghsTileAt e' iter tx ty) ⟨dy, by omega⟩).2.1
      have hx0 : (⟨8 * tx + dx - 8 * (tx + 1), hbd.1⟩ : Fin 9) = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
      have hy0 : (⟨8 * ty + dy - 8 * ty, hbd.2⟩ : Fin 9) = ⟨dy, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hx0, hy0, (Fin.ext hx.1 : (⟨dx, by omega⟩ : Fin 9) = ⟨8, by decide⟩)]; exact h1.trans (by rw [← h2, ← h3])
    · exfalso; exact hbd ⟨by omega, by omega⟩
  · simp only [eq_false hx, eq_true hy, ↓reduceIte]; split_ifs with hbd
    · have h1 := (tileCorner_edges (fghsTileAt e' iter tx (ty + 1)) ⟨dx, by omega⟩).2.2.1
      have h2 := (fghsTileAt_seams e' hs0 iter tx ty).2 htx hy.2
      have h3 := (tileCorner_edges (fghsTileAt e' iter tx ty) ⟨dx, by omega⟩).2.2.2
      have hx0 : (⟨8 * tx + dx - 8 * tx, hbd.1⟩ : Fin 9) = ⟨dx, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hy0 : (⟨8 * ty + dy - 8 * (ty + 1), hbd.2⟩ : Fin 9) = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
      rw [hx0, hy0, (Fin.ext hy.1 : (⟨dy, by omega⟩ : Fin 9) = ⟨8, by decide⟩)]; exact h1.trans (by rw [← h2, ← h3])
    · exfalso; exact hbd ⟨by omega, by omega⟩
  · simp only [eq_false hx, eq_false hy, ↓reduceIte]; split_ifs with hbd
    · congr 1 <;> exact Fin.ext (by dsimp only; omega)
    · exfalso; exact hbd ⟨by omega, by omega⟩
private noncomputable def fghsGrid {eolN iterN : Nat} (e' : PreprocEoLInstance eolN)
    (iter : PreprocIterInstance iterN) : GridSpec (eolN * fghsK iterN * 8) where
  pos := by have := e'.pos; have := iter.pos; simp [fghsK]; nlinarith
  val gx gy := regimeVal (eolN * fghsK iterN * 8) (fghsCorner e' iter gx gy).1 gx gy
  dir gx gy := (fghsCorner e' iter gx gy).2
  val_bound gx gy hgx hgy := regimeVal_abs_le (by have := e'.pos; have := iter.pos; simp [fghsK]; nlinarith) hgx hgy _
private theorem diagBigKind_cap_impl (ig io og oo : Bool)
    (h1 : ¬ (ig = true ∧ io = true)) (h2 : ¬ (og = true ∧ oo = true))
    (hmem : (if ig = true ∧ oo = true then BigKind.bLA else if io = true ∧ og = true then .bLB
      else if ig = true ∧ og = true then .bG4 else if io = true ∧ oo = true then .bO4
      else if og = true then .bG5 else if ig = true then .bG6
      else if oo = true then .bO5 else if io = true then .bO6 else .bE1) ∈ [.bG5, .bG6, .bO5, .bO6]) :
    ((og = true ∨ oo = true) ∧ ¬ (ig = true ∨ io = true)) ∨
    ((ig = true ∨ io = true) ∧ ¬ (og = true ∨ oo = true)) := by
  cases ig <;> cases io <;> cases og <;> cases oo <;> first
    | exact absurd ⟨rfl, rfl⟩ h1 | exact absurd ⟨rfl, rfl⟩ h2
    | (simp at hmem; done) | decide
private theorem fghsBigKind_cap_sol {eolN : Nat} (eol : PreprocEoLInstance eolN) {bx byy : Nat}
    (hbx : bx < eolN) (hby : byy < eolN)
    (hcap : fghsBigKind eol bx byy = .bG5 ∨ fghsBigKind eol bx byy = .bG6 ∨
      fghsBigKind eol bx byy = .bO5 ∨ fghsBigKind eol bx byy = .bO6) :
    eol.IsSolution ⟨bx, hbx⟩ := by
  have hmem : fghsBigKind eol bx byy ∈ [.bG5, .bG6, .bO5, .bO6] := by rcases hcap with h | h | h | h <;> simp [h]
  dsimp only [fghsBigKind] at hmem; simp only [hbx, hby, dite_true] at hmem; by_cases hb0 : bx = 0
  · simp only [eq_true hb0, ↓reduceIte] at hmem; split_ifs at hmem <;> simp at hmem
  · simp only [eq_false hb0, ↓reduceIte] at hmem; by_cases hy0 : byy = 0
    · simp only [eq_true hy0, ↓reduceIte] at hmem; split_ifs at hmem <;> simp at hmem
    · simp only [eq_false hy0, ↓reduceIte] at hmem; by_cases hdiag : bx = byy
      · simp only [eq_true hdiag, ↓reduceIte] at hmem
        have hin : (eol.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩) ↔
            ((eol.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ (eol.pred ⟨bx, hbx⟩).val < bx) ∨
             (eol.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ bx < (eol.pred ⟨bx, hbx⟩).val)) := by
          constructor
          · intro h; rcases lt_or_gt_of_ne (fun he => h (Fin.ext he)) with hlt | hgt <;>
              [exact Or.inl ⟨h, hlt⟩; exact Or.inr ⟨h, hgt⟩]
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hout : (eol.succ ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩) ↔
            ((eol.succ ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ bx < (eol.succ ⟨bx, hbx⟩).val) ∨
             (eol.succ ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ (eol.succ ⟨bx, hbx⟩).val < bx)) := by
          constructor
          · intro h; rcases lt_or_gt_of_ne (fun he => h (Fin.ext he)) with hlt | hgt <;>
              [exact Or.inr ⟨h, hlt⟩; exact Or.inl ⟨h, hgt⟩]
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hsol := diagBigKind_cap_impl
          (decide (eol.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ (eol.pred ⟨bx, hbx⟩).val < bx))
          (decide (eol.pred ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ bx < (eol.pred ⟨bx, hbx⟩).val))
          (decide (eol.succ ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ bx < (eol.succ ⟨bx, hbx⟩).val))
          (decide (eol.succ ⟨bx, hbx⟩ ≠ ⟨bx, hbx⟩ ∧ (eol.succ ⟨bx, hbx⟩).val < bx))
          (by simp only [decide_eq_true_eq]; omega) (by simp only [decide_eq_true_eq]; omega)
          (by simpa only [decide_eq_true_eq] using hmem)
        simp only [decide_eq_true_eq] at hsol; simp only [PreprocEoLInstance.IsSolution, eq_false hb0, ↓reduceIte]
        rcases hsol with ⟨ho, hi⟩ | ⟨hi, ho⟩
        · exact Or.inl ⟨hout.mpr ho, if h : eol.pred ⟨bx, hbx⟩ = ⟨bx, hbx⟩ then h else absurd (hin.mp h) hi⟩
        · exact Or.inr ⟨hin.mpr hi, if h : eol.succ ⟨bx, hbx⟩ = ⟨bx, hbx⟩ then h else absurd (hout.mp h) ho⟩
      · simp only [eq_false hdiag, ↓reduceIte] at hmem; split_ifs at hmem <;> simp at hmem
private theorem bigTile4_isSafe_simple (B : BigKind)
    (hmem : B ∈ [BigKind.bS, .bE2, .bE1, .bBotG1, .bBotG3, .bG1, .bG2, .bG3, .bG4,
      .bO1, .bO2, .bO3, .bO4]) (r1 r2 : Fin 4) : (bigTile4 B r1 r2).IsSafe = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp bigTile4_safe B hmem)
    r1 (List.mem_finRange _)) r2 (List.mem_finRange _)
private theorem fghsTile_unsafe_to_either {eolN iterN : Nat} (_heol : 2 ≤ eolN)
    (eol : PreprocEoLInstance eolN) (_h0 : eol.succ ⟨0, eol.pos⟩ ≠ ⟨0, eol.pos⟩ ∧ eol.pred ⟨0, eol.pos⟩ = ⟨0, eol.pos⟩)
    (iter : PreprocIterInstance iterN) {tx ty : Nat} (htx : tx < eolN * fghsK iterN) (hty : ty < eolN * fghsK iterN)
    (hns : (fghsTileAt eol iter tx ty).IsSafe = false) :
    ∃ s : Fin eolN ⊕ Fin iterN, EitherSolution eol iter s := by
  have hK : 0 < fghsK iterN := (by simp [fghsK]); let bx := tx / fghsK iterN; let byy := ty / fghsK iterN
  have hbx : bx < eolN := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hby : byy < eolN := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  change (bigKindTile iter (fghsBigKind eol bx byy) (tx % fghsK iterN) (ty % fghsK iterN)).IsSafe = false at hns
  cases hB : fghsBigKind eol bx byy
  case bG7 => rw [hB, bigKindTile, g7Tile_safe] at hns; cases hns
  case bO7 => rw [hB, bigKindTile, o7Tile_safe] at hns; cases hns
  case bLA => rw [hB, bigKindTile] at hns; obtain ⟨_, _, hu, _, hsol⟩ := laTile_isSafe_iff iter _ _ hns
              exact ⟨Sum.inr ⟨_, hu⟩, hsol⟩
  case bLB => rw [hB, bigKindTile] at hns; obtain ⟨u, hsol⟩ := lbTile_isSafe_iff iter _ _ hns; exact ⟨Sum.inr u, hsol⟩
  case bG5 => exact ⟨Sum.inl ⟨bx, hbx⟩, fghsBigKind_cap_sol eol hbx hby (Or.inl hB)⟩
  case bG6 => exact ⟨Sum.inl ⟨bx, hbx⟩, fghsBigKind_cap_sol eol hbx hby (Or.inr (Or.inl hB))⟩
  case bO5 => exact ⟨Sum.inl ⟨bx, hbx⟩, fghsBigKind_cap_sol eol hbx hby (Or.inr (Or.inr (Or.inl hB)))⟩
  case bO6 => exact ⟨Sum.inl ⟨bx, hbx⟩, fghsBigKind_cap_sol eol hbx hby (Or.inr (Or.inr (Or.inr hB)))⟩
  all_goals
    have hsf := bigTile4_isSafe_simple (fghsBigKind eol bx byy) (by rw [hB]; decide)
      (seg4 (fghsHalf iterN) (tx % fghsK iterN)) (seg4 (fghsHalf iterN) (ty % fghsK iterN))
    rw [hB] at hns hsf; dsimp only [bigKindTile] at hns; rw [hsf] at hns; cases hns
private theorem left_strips_safe (j : Fin 8) :
    leftEdgeSafeBool (stripCorner .s_left j.castSucc) (stripCorner .s_left j.succ) = true ∧
    leftEdgeSafeBool (stripCorner .e2_left j.castSucc) (stripCorner .e2_left j.succ) = true := by revert j; decide
private theorem bottom_strips_safe (j : Fin 8) :
    bottomEdgeSafeBool (stripCorner .s_bot j.castSucc) (stripCorner .s_bot j.succ) = true ∧
    bottomEdgeSafeBool (stripCorner .E j.castSucc) (stripCorner .E j.succ) = true := by revert j; decide
private theorem fghs_right_border_E {eolN : Nat} (heol : 2 ≤ eolN) (e' : PreprocEoLInstance eolN)
    {byy : Nat} (hby : byy < eolN) : (fghsBigKind e' (eolN - 1) byy).ports.2.1 = .E := by
  have hbx : eolN - 1 < eolN := (by omega); have hne : eolN - 1 ≠ 0 := by omega
  have P := fghsBigKind_ports_char e' hbx hby
  by_cases hy0 : byy = 0
  · rw [P.2.2.1 hne hy0]
    simp only [eq_false (by have := (e'.succ ⟨0, e'.pos⟩).isLt; omega : ¬ eolN - 1 < (e'.succ ⟨0, e'.pos⟩).val),
      ↓reduceIte]
  · by_cases hdiag : eolN - 1 = byy
    · rw [P.2.2.2.1 hne hy0 hdiag]; simp only [eq_false (by have := (e'.succ ⟨eolN - 1, hbx⟩).isLt; omega :
        ¬ eolN - 1 < (e'.succ ⟨eolN - 1, hbx⟩).val), and_false, ↓reduceIte]
    · rw [P.2.2.2.2.1 hne hy0 (by omega)]
      simp only [eq_false (by have := (e'.succ ⟨byy, hby⟩).isLt; omega : ¬ eolN - 1 < (e'.succ ⟨byy, hby⟩).val),
        and_false, ↓reduceIte]
private theorem fghs_top_border_port {eolN : Nat} (heol : 2 ≤ eolN)
    (e' : PreprocEoLInstance eolN) {bx : Nat} (hbx0 : 0 < bx) (hbx : bx < eolN) :
    (fghsBigKind e' bx (eolN - 1)).ports.2.2.2 = .E := by
  have hby : eolN - 1 < eolN := by omega
  have P := fghsBigKind_ports_char e' hbx hby
  by_cases hdiag : bx = eolN - 1
  · rw [P.2.2.2.1 (by omega) (by omega) hdiag]
    simp only [eq_false (by have := (e'.pred ⟨bx, hbx⟩).isLt; omega : ¬ bx < (e'.pred ⟨bx, hbx⟩).val),
      and_false, ↓reduceIte]
  · rw [P.2.2.2.2.2 (by omega) (by omega) (by omega)]
    simp only [eq_false (by have := (e'.pred ⟨bx, hbx⟩).isLt; omega : ¬ eolN - 1 < (e'.pred ⟨bx, hbx⟩).val),
      and_false, ↓reduceIte]
private theorem fghs_bot_border_port {eolN : Nat} (e' : PreprocEoLInstance eolN) {bx : Nat} (hbx : bx < eolN) :
    (fghsBigKind e' bx 0).ports.2.2.1 = .sB ∨ (fghsBigKind e' bx 0).ports.2.2.1 = .E := by
  have P := fghsBigKind_ports_char e' hbx e'.pos; by_cases hx0 : bx = 0
  · left; rw [P.1 hx0 rfl]
  · right; rw [P.2.2.1 hx0 rfl]
private theorem fghsBigKind_top_left {eolN : Nat} (heol : 2 ≤ eolN) (e' : PreprocEoLInstance eolN) :
    fghsBigKind e' 0 (eolN - 1) = .bE2 := by
  dsimp only [fghsBigKind]; simp only [e'.pos, (by omega : eolN - 1 < eolN), dite_true]
  split_ifs <;> first | (exfalso; omega) | rfl
private theorem nat_edge_block_idx {eolN iterN : Nat} (heol : 1 ≤ eolN) (hK : 0 < fghsK iterN) :
    let N := eolN * fghsK iterN * 8
    (N - 1) % 8 = 7 ∧ ((N - 1) / 8) / fghsK iterN = eolN - 1 ∧ ((N - 1) / 8) % fghsK iterN = fghsK iterN - 1 := by
  intro N; have hpos : 1 ≤ eolN * fghsK iterN := Nat.mul_pos heol hK
  have hdiv : (N - 1) / 8 = eolN * fghsK iterN - 1 := by simp [N]; omega
  have hmod : (N - 1) % 8 = 7 := by rw [show N = (eolN * fghsK iterN) * 8 from rfl]; omega
  have hdecomp : eolN * fghsK iterN - 1 = (eolN - 1) * fghsK iterN + (fghsK iterN - 1) := by
    cases eolN with | zero => omega | succ n => simp [Nat.add_mul, Nat.add_sub_assoc hK]
  refine ⟨hmod, ?_, ?_⟩
  · rw [hdiv, hdecomp, mul_comm (eolN - 1) _, Nat.mul_add_div hK,
      Nat.div_eq_of_lt (by omega : fghsK iterN - 1 < fghsK iterN), add_zero]
  · rw [hdiv, hdecomp, mul_comm (eolN - 1) _, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : fghsK iterN - 1 < fghsK iterN)]
private theorem clampCellIdx_at_zero {N : Nat} (hN : 1 ≤ N) : clampCellIdx N 0 = 0 := by
  obtain ⟨_, h0, _⟩ := clampCellIdx_spec hN (le_refl 0) (by positivity)
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast h0)
private theorem clampCellIdx_at_N {N : Nat} (hN : 1 ≤ N) : clampCellIdx N (N : ℝ) = N - 1 := by
  obtain ⟨hle, _, h1⟩ := clampCellIdx_spec hN (by positivity) (le_refl (N : ℝ))
  have : (N : ℝ) ≤ ((clampCellIdx N (N : ℝ) + 1 : Nat) : ℝ) := by push_cast; linarith
  have := Nat.cast_le.mp this; omega
private theorem fghsGrid_boundary_impossible {eolN iterN : Nat} (heol : 2 ≤ eolN) (e' : PreprocEoLInstance eolN)
    (hs0 : e'.succ ⟨0, e'.pos⟩ ≠ ⟨0, e'.pos⟩ ∧ e'.pred ⟨0, e'.pos⟩ = ⟨0, e'.pos⟩) (iter : PreprocIterInstance iterN) :
    let G := fghsGrid e' iter; let N := eolN * fghsK iterN * 8; ∀ x : Vec 2, (0 ≤ x 0 ∧ x 0 ≤ N ∧ 0 ≤ x 1 ∧ x 1 ≤ N) →
      (x 0 ≠ 0 → G.grad x 0 ≤ 1 / 100) → (x 0 ≠ N → -G.grad x 0 ≤ 1 / 100) →
      (x 1 ≠ 0 → G.grad x 1 ≤ 1 / 100) → (x 1 ≠ N → -G.grad x 1 ≤ 1 / 100) →
      (fghsTileAt e' iter (clampCellIdx N (x 0) / 8) (clampCellIdx N (x 1) / 8)).IsSafe = true → False := by
  intro G N x hx hgx0 hgxN hgy0 hgyN hsafe
  have hN10 : 10 ≤ N := by have := e'.pos; have := iter.pos; simp [N, fghsK]; nlinarith
  have hNpos : 1 ≤ N := (by omega); have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
  have hK : 0 < fghsK iterN := (by simp [fghsK]); let ix := clampCellIdx N (x 0); let iy := clampCellIdx N (x 1)
  obtain ⟨hix, hix0, hix1⟩ := clampCellIdx_spec hNpos hx.1 hx.2.1
  obtain ⟨hiy, hiy0, hiy1⟩ := clampCellIdx_spec hNpos hx.2.2.1 hx.2.2.2
  let tx := ix / 8; let lx := ix % 8; let ty := iy / 8; let ly := iy % 8; have htx : tx < eolN * fghsK iterN := by omega
  have hty : ty < eolN * fghsK iterN := (by omega); let T := fghsTileAt e' iter tx ty
  let c00 := tileCorner T ⟨lx, by omega⟩ ⟨ly, by omega⟩; let c01 := tileCorner T ⟨lx, by omega⟩ ⟨ly + 1, by omega⟩
  let c10 := tileCorner T ⟨lx + 1, by omega⟩ ⟨ly, by omega⟩
  let c11 := tileCorner T ⟨lx + 1, by omega⟩ ⟨ly + 1, by omega⟩
  have hce : G.cell ix iy = ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix iy).toCornerData := by
    let hc_ag (dx dy : Nat) (hdx : dx ≤ 1) (hdy : dy ≤ 1) :
        fghsCorner e' iter (ix + dx) (iy + dy) = tileCorner T ⟨lx + dx, by omega⟩ ⟨ly + dy, by omega⟩ := by
      have h := fghsCorner_agree e' hs0 iter htx hty (dx := lx + dx) (dy := ly + dy) (by omega) (by omega)
      dsimp only [tx, lx, ty, ly] at h; rwa [show 8 * (ix / 8) + (ix % 8 + dx) = ix + dx by omega,
        show 8 * (iy / 8) + (iy % 8 + dy) = iy + dy by omega] at h
    have ha := hc_ag 0 0 (by omega) (by omega); have hb := hc_ag 0 1 (by omega) (by omega)
    have hc := hc_ag 1 0 (by omega) (by omega); have hd := hc_ag 1 1 (by omega) (by omega)
    simp only [Nat.add_zero] at ha hb hc
    simp only [GridSpec.cell, fghsGrid, SymSquare.eval, SymSquare.ofRaw, boolNat, Bool.false_eq_true,
      ↓reduceIte, one_mul, Nat.add_zero, CornerScheme.toCornerData, G]
    rw [ha, hb, hc, hd]
  have hca := G.cell_agreement (ix := ix) (iy := iy) (by omega) (by omega) hix0 hix1 hiy0 hiy1
  rw [show (fun j : Fin 2 => if j = 0 then x 0 else x 1) = x by funext j; fin_cases j <;> rfl] at hca
  have hno : NoInteriorEpsKKT ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix iy).toCornerData (1 / 100) := by
    dsimp only [c00, c01, c10, c11]
    exact safeTile_noInteriorKKT T hsafe ix iy N hN10 (by omega) (by omega) ⟨lx, by omega⟩ ⟨ly, by omega⟩
  have hnok := hno (x 0 - ix) (x 1 - iy) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [← hce, ← hca.2.1, ← hca.2.2] at hnok; obtain ⟨hedM, hedD, hedR⟩ := nat_edge_block_idx (by omega : 1 ≤ eolN) hK
  by_cases hx0z : x 0 = 0
  · have hix0z : ix = 0 := (by dsimp only [ix]; rw [hx0z]; exact clampCellIdx_at_zero hNpos); by_cases hy0z : x 1 = 0
    · have hiy0z : iy = 0 := by dsimp only [iy]; rw [hy0z]; exact clampCellIdx_at_zero hNpos
      have hS : fghsTileAt e' iter 0 0 = .S_tile := by
        simp only [fghsTileAt, Nat.zero_div, Nat.zero_mod, fghsBigKind, e'.pos, dite_true, ↓reduceIte,
          bigKindTile, bigTile4, seg4]
      have hc00 : c00 = cGR := by
        dsimp only [c00, T]; rw [show tx = 0 by simp [tx, hix0z], show ty = 0 by simp [ty, hiy0z], hS,
          (Fin.ext (by simp [lx, hix0z]) : (⟨lx, by omega⟩ : Fin 9) = 0),
          (Fin.ext (by simp [ly, hiy0z]) : (⟨ly, by omega⟩ : Fin 9) = 0)]; decide
      have hdx : (G.cell ix iy).fx00 = -(1 / 2) := by
        rw [hce]; simp [SymSquare.eval, SymSquare.ofRaw, CornerScheme.toCornerData, hc00, cGR, dirFx]
      have hg0 : G.grad x 0 = -(1 / 2) := by
        rw [hca.2.1, hx0z, hy0z, show (0 : ℝ) - (ix : ℝ) = 0 by simp [hix0z],
          show (0 : ℝ) - (iy : ℝ) = 0 by simp [hiy0z], (bicubic_corners_exact (G.cell ix iy)).2.1.1, hdx]
      linarith [hgxN (by linarith : x 0 ≠ N)]
    · by_cases hyNz : x 1 = N
      · have hiyN : iy = N - 1 := by dsimp only [iy]; rw [hyNz]; exact clampCellIdx_at_N hNpos
        have hbyL : ty / fghsK iterN = eolN - 1 := by dsimp only [ty]; rw [hiyN]; exact hedD
        have hly7 : ly = 7 := (by dsimp only [ly]; rw [hiyN]; exact hedM); have hE2 : T = .E2 := by
          dsimp only [T, fghsTileAt]
          rw [show tx / fghsK iterN = 0 by simp [tx, hix0z], hbyL, fghsBigKind_top_left heol e']
          dsimp only [bigKindTile, bigTile4]
          rw [show seg4 (fghsHalf iterN) (tx % fghsK iterN) = 0 by simp [seg4, tx, hix0z]]; decide
        have hc01 : c01 = cKD := by
          dsimp only [c01]; rw [hE2, (Fin.ext (by simp [lx, hix0z]) : (⟨lx, by omega⟩ : Fin 9) = 0),
            (Fin.ext (by omega : ly + 1 = 8) : (⟨ly + 1, by omega⟩ : Fin 9) = ⟨8, by decide⟩)]; decide
        have hdy : (G.cell ix iy).fy01 = 1 / 2 := by
          rw [hce]; simp [SymSquare.eval, SymSquare.ofRaw, CornerScheme.toCornerData, hc01, cKD, dirFy]
        have hg1 : G.grad x 1 = 1 / 2 := by
          rw [hca.2.2, hx0z, show (0 : ℝ) - (ix : ℝ) = 0 by simp [hix0z],
            hyNz, show (N : ℝ) - (iy : ℝ) = 1 by rw [hiyN]; push_cast [hNpos]; ring,
            (bicubic_corners_exact (G.cell ix iy)).2.2.1.2.1, hdy]
        linarith [hgy0 hy0z]
      · have hb := (bigKindTile_borders iter (fghsBigKind e' 0 (ty / fghsK iterN))
            (ty % fghsK iterN) (Nat.mod_lt _ hK)).1
        have hstrip : T.edges.1 = .s_left ∨ T.edges.1 = .e2_left := by
          dsimp only [T, fghsTileAt]; rw [show tx / fghsK iterN = 0 by simp [tx, hix0z],
            show tx % fghsK iterN = 0 by simp [tx, hix0z], hb]
          have P := fghsBigKind_ports_char e' e'.pos
            (Nat.div_lt_of_lt_mul (by rwa [mul_comm] : ty < fghsK iterN * eolN))
          by_cases hty0 : ty / fghsK iterN = 0
          · rw [P.1 rfl hty0]; dsimp only [BigPort.strip]; split_ifs <;> simp
          · rw [P.2.1 rfl hty0]; dsimp only [BigPort.strip]; simp
        have hT := tileCorner_edges T ⟨ly, by omega⟩; have hT1 := tileCorner_edges T ⟨ly + 1, by omega⟩
        have hL : leftEdgeSafeBool c00 c01 = true := by
          dsimp only [c00, c01]
          rw [(Fin.ext (by simp [lx, hix0z]) : (⟨lx, by omega⟩ : Fin 9) = ⟨0, by decide⟩), hT.1, hT1.1]
          rcases hstrip with hs | hs <;> rw [hs]
          · exact (left_strips_safe ⟨ly, by omega⟩).1
          · exact (left_strips_safe ⟨ly, by omega⟩).2
        have hsnd := leftEdgeSafeBool_sound (c10 := c10) (c11 := c11) (iy := iy) hL hN10 (by omega)
          (by linarith : 0 ≤ x 1 - iy) (by linarith : x 1 - iy ≤ 1)
        have hsc : (SymSquare.ofRaw c00 c01 c10 c11).eval N 0 iy = ⟨regimeVal N c00.1 0 iy,
            regimeVal N c01.1 0 (iy + 1), regimeVal N c10.1 1 iy, regimeVal N c11.1 1 (iy + 1),
            c00.2, c01.2, c10.2, c11.2⟩ := by simp [SymSquare.eval, SymSquare.ofRaw, boolNat]
        have hg0 : bicubicDx ((SymSquare.ofRaw c00 c01 c10 c11).eval N 0 iy).toCornerData 0 (x 1 - iy) =
            G.grad x 0 := by rw [hca.2.1, hce, hix0z, hx0z]; simp only [Nat.cast_zero, sub_self]
        have hg1 : bicubicDy ((SymSquare.ofRaw c00 c01 c10 c11).eval N 0 iy).toCornerData 0 (x 1 - iy) =
            G.grad x 1 := by rw [hca.2.2, hce, hix0z, hx0z]; simp only [Nat.cast_zero, sub_self]
        dsimp only at hsnd; rw [← hsc, hg0, hg1] at hsnd; rcases hsnd with hdx | hdy
        · linarith [hgxN (by linarith : x 0 ≠ N)]
        · have h1 := hgy0 hy0z; have h2 := hgyN hyNz; rcases lt_abs.mp hdy with h | h <;> linarith
  · by_cases hxNz : x 0 = N
    · have hixN : ix = N - 1 := by dsimp only [ix]; rw [hxNz]; exact clampCellIdx_at_N hNpos
      have hlx7 : lx = 7 := by dsimp only [lx]; rw [hixN]; exact hedM
      have hbxL : tx / fghsK iterN = eolN - 1 := by dsimp only [tx]; rw [hixN]; exact hedD
      have hcxL : tx % fghsK iterN = fghsK iterN - 1 := by dsimp only [tx]; rw [hixN]; exact hedR
      have hRE : T.edges.2.1 = .E := by
        dsimp only [T, fghsTileAt]; rw [hbxL, hcxL, (bigKindTile_borders iter _ _ (Nat.mod_lt _ hK)).2.1,
          fghs_right_border_E heol e' (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))]; rfl
      have hT := tileCorner_edges T ⟨ly, by omega⟩; have hT1 := tileCorner_edges T ⟨ly + 1, by omega⟩
      have hd10 : c10.2 = .L := by
        dsimp only [c10]
        rw [(Fin.ext (by omega : lx + 1 = 8) : (⟨lx + 1, by omega⟩ : Fin 9) = ⟨8, by decide⟩), hT.2.1, hRE]; rfl
      have hd11 : c11.2 = .L := by
        dsimp only [c11]
        rw [(Fin.ext (by omega : lx + 1 = 8) : (⟨lx + 1, by omega⟩ : Fin 9) = ⟨8, by decide⟩), hT1.2.1, hRE]; rfl
      have hsc := (right_top_edge_bounds ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix iy)).1 ⟨hd10, hd11⟩ (x 1 - iy)
      have hx1 : x 0 - ↑ix = 1 := by rw [hxNz, hixN]; push_cast [hNpos]; ring
      have hg0 : G.grad x 0 = 1 / 2 := (by rw [hca.2.1, hx1, hce]; exact hsc); linarith [hgx0 hx0z]
    · by_cases hyNz : x 1 = N
      · have hiyN : iy = N - 1 := by dsimp only [iy]; rw [hyNz]; exact clampCellIdx_at_N hNpos
        have hly7 : ly = 7 := by dsimp only [ly]; rw [hiyN]; exact hedM
        have hbyL : ty / fghsK iterN = eolN - 1 := by dsimp only [ty]; rw [hiyN]; exact hedD
        have hcyL : ty % fghsK iterN = fghsK iterN - 1 := by dsimp only [ty]; rw [hiyN]; exact hedR
        have htop : T.edges.2.2.2 = .e2_top ∨ T.edges.2.2.2 = .E := by
          dsimp only [T, fghsTileAt]; rw [hbyL, hcyL, (bigKindTile_borders iter _ _ (Nat.mod_lt _ hK)).2.2.2]
          by_cases hbx0 : tx / fghsK iterN = 0
          · rw [hbx0, fghsBigKind_top_left heol e', BigKind.ports, BigPort.strip]; split_ifs <;> simp
          · rw [fghs_top_border_port heol e' (Nat.pos_of_ne_zero hbx0) (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))]
            exact Or.inr rfl
        have hT := tileCorner_edges T ⟨lx, by omega⟩; have hT1 := tileCorner_edges T ⟨lx + 1, by omega⟩
        have h1y : x 1 - iy = 1 := (by rw [hyNz, hiyN]; push_cast [hNpos]; ring); have hd11 : c11 = cKL := by
          dsimp only [c11]
          rw [(Fin.ext (by omega : ly + 1 = 8) : (⟨ly + 1, by omega⟩ : Fin 9) = ⟨8, by decide⟩), hT1.2.2.2]
          rcases htop with hst | hst <;> rw [hst] <;> simp [stripCorner]
        by_cases hix0 : ix = 0
        · have htx0 : tx = 0 := (by simp [tx, hix0]); have hlx0 : lx = 0 := by simp [lx, hix0]
          have hE2 : T = .E2 := by
            dsimp only [T, fghsTileAt]
            rw [show tx / fghsK iterN = 0 by simp [tx, hix0], hbyL, fghsBigKind_top_left heol e']
            dsimp only [bigKindTile, bigTile4]
            rw [show seg4 (fghsHalf iterN) (tx % fghsK iterN) = 0 by simp [seg4, tx, hix0]]; decide
          have hc01 : c01 = cKD := by
            dsimp only [c01]; rw [hE2, (Fin.ext hlx0 : (⟨lx, by omega⟩ : Fin 9) = 0),
              (Fin.ext (by omega : ly + 1 = 8) : (⟨ly + 1, by omega⟩ : Fin 9) = ⟨8, by decide⟩)]; decide
          have hba : ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix iy).b =
              ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix iy).a + 1 := by
            simp only [SymSquare.eval, SymSquare.ofRaw, boolNat, hc01, hd11, cKD, cKL, Bool.false_eq_true,
              ↓reduceIte, one_mul, Nat.add_zero, regimeVal]; push_cast; ring
          have hrt := (right_top_edge_bounds ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix iy)).2.2
            ⟨by simp [SymSquare.eval, SymSquare.ofRaw, hc01, cKD],
             by simp [SymSquare.eval, SymSquare.ofRaw, hd11, cKL], hba⟩ (x 0 - ix) (by linarith) (by linarith)
          have hg1 : G.grad x 1 =
              bicubicDy ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix iy).toCornerData (x 0 - ix) 1 := by
            rw [hca.2.2, hce, h1y]
          have hg0 : G.grad x 0 =
              bicubicDx ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix iy).toCornerData (x 0 - ix) 1 := by
            rw [hca.2.1, hce, h1y]
          rcases le_or_gt (x 0 - ix) (1 / 3) with hx13 | hx13
          · have := hg1.symm ▸ hrt.1 hx13; linarith [hgy0 (by linarith : x 1 ≠ 0)]
          · have := hg0.symm ▸ hrt.2 (le_of_lt hx13); linarith [hgx0 hx0z]
        · have hc01 : c01 = cKL := by
            rcases htop with hst | hst
            · have hE2 : T.edges.2.2.2 = .e2_top := hst; have htx0 : tx = 0 := by
                dsimp only [T, fghsTileAt] at hst
                rw [hbyL, hcyL, (bigKindTile_borders iter _ _ (Nat.mod_lt _ hK)).2.2.2] at hst
                by_cases hbx0 : tx / fghsK iterN = 0
                · rw [hbx0, fghsBigKind_top_left heol e', BigKind.ports, BigPort.strip] at hst
                  split_ifs at hst with hc; exact (Nat.div_add_mod tx (fghsK iterN)).symm.trans (by simp [hbx0, hc])
                · rw [fghs_top_border_port heol e' (Nat.pos_of_ne_zero hbx0)
                    (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))] at hst; cases hst
              have hlxne : lx ≠ 0 := fun hz => hix0 (by rw [← Nat.div_add_mod ix 8]; simp [tx, htx0, lx, hz])
              dsimp only [c01]
              rw [(Fin.ext (by omega : ly + 1 = 8) : (⟨ly + 1, by omega⟩ : Fin 9) = ⟨8, by decide⟩), hT.2.2.2, hE2]
              simp [stripCorner, hlxne]
            · dsimp only [c01]
              rw [(Fin.ext (by omega : ly + 1 = 8) : (⟨ly + 1, by omega⟩ : Fin 9) = ⟨8, by decide⟩), hT.2.2.2, hst]; rfl
          have hba : ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix iy).b ≥
              ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix iy).a + 1 := by
            simp only [SymSquare.eval, SymSquare.ofRaw, boolNat, hc01, hd11, cKL, Bool.false_eq_true,
              ↓reduceIte, one_mul, Nat.add_zero, regimeVal]; push_cast; ring_nf; linarith
          have hrt := (right_top_edge_bounds ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix iy)).2.1
            ⟨by simp [SymSquare.eval, SymSquare.ofRaw, hc01, cKL],
             by simp [SymSquare.eval, SymSquare.ofRaw, hd11, cKL], hba⟩ (x 0 - ix) (by linarith) (by linarith)
          have hg0 : G.grad x 0 =
              bicubicDx ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix iy).toCornerData (x 0 - ix) 1 := by
            rw [hca.2.1, hce, h1y]
          have := hg0.symm ▸ hrt; linarith [hgx0 hx0z]
      · by_cases hy0z : x 1 = 0
        · have hiy0z : iy = 0 := by dsimp only [iy]; rw [hy0z]; exact clampCellIdx_at_zero hNpos
          have hbot : T.edges.2.2.1 = .s_bot ∨ T.edges.2.2.1 = .E := by
            dsimp only [T, fghsTileAt]
            rw [show ty / fghsK iterN = 0 by simp [ty, hiy0z], show ty % fghsK iterN = 0 by simp [ty, hiy0z],
                (bigKindTile_borders iter _ _ (Nat.mod_lt _ hK)).2.2.1]
            rcases fghs_bot_border_port e' (bx := tx / fghsK iterN)
                (Nat.div_lt_of_lt_mul (by rwa [mul_comm] : tx < fghsK iterN * eolN)) with hp | hp <;> rw [hp]
            · dsimp [BigPort.strip]; split_ifs <;> simp
            · exact Or.inr rfl
          have hT := tileCorner_edges T ⟨lx, by omega⟩; have hT1 := tileCorner_edges T ⟨lx + 1, by omega⟩
          have hB : bottomEdgeSafeBool c00 c10 = true := by
            dsimp only [c00, c10]
            rw [(Fin.ext (by simp [ly, hiy0z]) : (⟨ly, by omega⟩ : Fin 9) = ⟨0, by decide⟩), hT.2.2.1, hT1.2.2.1]
            rcases hbot with hs | hs <;> rw [hs]
            · exact (bottom_strips_safe ⟨lx, by omega⟩).1
            · exact (bottom_strips_safe ⟨lx, by omega⟩).2
          have hsnd := bottomEdgeSafeBool_sound (c01 := c01) (c11 := c11) (ix := ix) hB hN10 (by omega)
            (by linarith : 0 ≤ x 0 - ix) (by linarith : x 0 - ix ≤ 1)
          have hsc : (SymSquare.ofRaw c00 c01 c10 c11).eval N ix 0 = ⟨regimeVal N c00.1 ix 0,
              regimeVal N c01.1 ix 1, regimeVal N c10.1 (ix + 1) 0, regimeVal N c11.1 (ix + 1) 1,
              c00.2, c01.2, c10.2, c11.2⟩ := by simp [SymSquare.eval, SymSquare.ofRaw, boolNat]
          have hg0 : bicubicDx ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix 0).toCornerData (x 0 - ix) 0 =
              G.grad x 0 := by rw [hca.2.1, hce, hiy0z, hy0z]; simp only [Nat.cast_zero, sub_self]
          have hg1 : bicubicDy ((SymSquare.ofRaw c00 c01 c10 c11).eval N ix 0).toCornerData (x 0 - ix) 0 =
              G.grad x 1 := by rw [hca.2.2, hce, hiy0z, hy0z]; simp only [Nat.cast_zero, sub_self]
          dsimp only at hsnd; rw [← hsc, hg0, hg1] at hsnd; rcases hsnd with hdy | hdx
          · linarith [hgyN hyNz]
          · have h1 := hgx0 hx0z; have h2 := hgxN hxNz; rcases lt_abs.mp hdx with h | h <;> linarith
        · have hxabs : |G.grad x 0| ≤ 1 / 100 := abs_le.mpr ⟨by linarith [hgxN hxNz], hgx0 hx0z⟩
          have hyabs : |G.grad x 1| ≤ 1 / 100 := abs_le.mpr ⟨by linarith [hgyN hyNz], hgy0 hy0z⟩
          rcases hnok with h | h <;> linarith
/-- Constructive `[0, 1]²` `2D-KKT` instance embedding `(eol, iter)` via FGHS Section 4. -/
noncomputable def fghsKKTInstance {eolN iterN : Nat} (heol : 2 ≤ eolN)
    (eol : PreprocEoLInstance eolN) (iter : PreprocIterInstance iterN) : KKTInstance 4 2 :=
  let G := fghsGrid (fghsCleanEoL heol eol) iter; let N : ℝ := ((eolN * fghsK iterN * 8 : Nat) : ℝ)
  { eps := 1 / 100, eps_pos := by norm_num, lip := N * (2 ^ 20 * N)
    lip_pos := by have : (1 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast G.pos
                  positivity
    domain := box2DDomain 1 zero_le_one
    f := fun u => (1 / N) * G.eval (fun j => N * u j), gradF := fun u => G.grad (fun j => N * u j) }
/-- `fghsKKTInstance` satisfies `SatisfiesPromise` (`0` Lipschitz or Taylor violations). -/
theorem fghsKKTInstance_promise {eolN iterN : Nat} (heol : 2 ≤ eolN)
    (eol : PreprocEoLInstance eolN) (iter : PreprocIterInstance iterN) :
    (fghsKKTInstance heol eol iter).SatisfiesPromise := by
  let G := fghsGrid (fghsCleanEoL heol eol) iter
  exact rescale_box2D_promise (by exact_mod_cast G.pos) (by positivity) (G.promise_bounds)
private theorem fghsCleanEoL_eq {eolN : Nat} (heol : 2 ≤ eolN) (eol : PreprocEoLInstance eolN)
    (h0 : eol.succ ⟨0, eol.pos⟩ ≠ ⟨0, eol.pos⟩ ∧ eol.pred ⟨0, eol.pos⟩ = ⟨0, eol.pos⟩) :
    fghsCleanEoL heol eol = eol := by
  dsimp only [fghsCleanEoL]; split_ifs with h; rfl; exact absurd h0 h

/-- **FGHS Theorem 4.1 (`fghs_either_solution_to_2d_kkt_promise`):**
Any solution to the promise-valid `[0, 1]²` `2D-KKT` instance `fghsKKTInstance heol eol iter`
maps directly to an explicit solution of `EitherSolution eol iter`. -/
theorem fghs_either_solution_to_2d_kkt_promise {eolN iterN : Nat} (heol : 2 ≤ eolN)
    (eol : PreprocEoLInstance eolN) (iter : PreprocIterInstance iterN)
    {w : Vec 2 ⊕ (Vec 2 × Vec 2)} (hw : (fghsKKTInstance heol eol iter).IsSolution w) :
    ∃ s : Fin eolN ⊕ Fin iterN, EitherSolution eol iter s := by
  rcases w with u | ⟨x, y⟩
  · by_cases h0 : eol.succ ⟨0, eol.pos⟩ ≠ ⟨0, eol.pos⟩ ∧ eol.pred ⟨0, eol.pos⟩ = ⟨0, eol.pos⟩
    · let N : ℝ := ((eolN * fghsK iterN * 8 : Nat) : ℝ)
      have hNpos : 1 ≤ eolN * fghsK iterN * 8 := (fghsGrid eol iter).pos; have heq := fghsCleanEoL_eq heol eol h0
      have hw' : IsEpsKKTL2 (box2DDomain 1 zero_le_one)
          (fun v => (fghsGrid eol iter).grad (fun j => N * v j)) (1 / 100) u := by
        dsimp only [KKTInstance.IsSolution, fghsKKTInstance] at hw; rwa [heq] at hw
      have hN0 : (0 : ℝ) < ((eolN * fghsK iterN * 8 : Nat) : ℝ) := by exact_mod_cast hNpos
      have hx := (box2D_epsKKT_linf_iff hN0 (by norm_num)).mp (epsKKT_l2_to_linf (rescale_box2D_epsKKT_L2 hN0 hw'))
      by_cases hsf : (fghsTileAt eol iter (clampCellIdx (eolN * fghsK iterN * 8) (N * u 0) / 8)
          (clampCellIdx (eolN * fghsK iterN * 8) (N * u 1) / 8)).IsSafe = true
      · exact False.elim (fghsGrid_boundary_impossible heol eol h0 iter (fun j => N * u j)
          hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2 hsf)
      · have hcx := (clampCellIdx_spec hNpos hx.1.1 hx.1.2.1).1
        have hcy := (clampCellIdx_spec hNpos hx.1.2.2.1 hx.1.2.2.2).1
        dsimp only [N] at *
        exact fghsTile_unsafe_to_either heol eol h0 iter (Nat.div_lt_of_lt_mul (by omega))
          (Nat.div_lt_of_lt_mul (by omega)) (Bool.eq_false_iff.mpr hsf)
    · exact ⟨Sum.inl ⟨0, eol.pos⟩, by
        dsimp only [EitherSolution, PreprocEoLInstance.IsSolution]
        split_ifs with hz; exact h0; exact absurd rfl hz⟩
  · exact absurd hw (KKTInstance.promise_no_violation (fghsKKTInstance_promise heol eol iter))

end PNP.FGHSBicubic2DKKTHardnessCore


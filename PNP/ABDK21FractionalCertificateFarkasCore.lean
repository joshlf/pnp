/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import PNP.ABDK21ConstantGadgetLiftingCore
import PNP.ADOYPauliDegreeAndAncillaLowerBoundCore
import PNP.BBCMWBlockSensitivityDegreeCore
import PNP.BBCMWQuantumQueryPolyCore
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.CriticalBlockSensitivityCore
import PNP.SpectralSensitivityAdv1EquivCore

/-!
# ABDK21 §6: Fractional Certificates, Farkas Duality, `CAdv ↔ cfbs`, `Lemma 28`, & `Theorems 29–30`

This module formalizes Section 6 of Anurag Anshu, Shalev Ben-David, and Srijita Kundu,
*"On Query-To-Communication Lifting for Adversary Bounds"*, 36th Computational Complexity
Conference (*CCC 2021*), LIPIcs Vol. 200, Art. 30, pp. 30:1–30:39,
`https://doi.org/10.4230/LIPIcs.CCC.2021.30` (preprint `https://arxiv.org/abs/2012.03415`):

1. **Fractional Block Sensitivity & Fractional Certificate Duality (`Section 1`):**
   - Defines `SensitiveBlock`, `fbsAt`, `fbsPartial`, `fcAt`, `fcPartial`, and `cfbsPartial`, and
     proves strong LP duality `fbsAt f x = fcAt f x` via
     `ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy`.
2. **`CAdv ↔ cfbs` Tight Equivalence (`Section 2`, `Lemmas 26–27`):**
   - Proves `abdk21_lemma26` (`cfbsPartial f ≤ 2 * CAdvPartial f`) and `abdk21_lemma27`
     (`CAdvPartial f ≤ cfbsPartial f`, Krišjānis Prūsis's coordinate-splitting proof).
3. **`[ABDK21-E3]` Multilinearization Guard (`Section 3`):**
   - Defines the canonical multilinear extension `mlEval c : (Fin n → ℝ) → ℝ`, proves that
     `[0, 1]`-boundedness on `{0, 1}^n` extends to all of `[0, 1]^n` via multilinear convex
     combination (`mlEval_mem_Icc_of_bool_mem_Icc`), and exhibits the non-multilinear
     counterexample `badPoly x₀ = 10 * x₀ * (1 - x₀)`.
4. **Chebyshev `PrOR_k` Lower Bound (`Section 4`, `Lemma 28`):**
   - Constructs the exact Chebyshev representation `chebPrORPoly` of `PrOR_k`, packs `⌊k * w_B⌋`
     disjoint unit-bit blocks inside `Fin n × Fin k`, applies `abs_sum_block_diff_le`, and
     deduces `abdk21_lemma28` (`(2 / π) * √((1 - 2 * ε) * fbsPartial f) ≤ d`).
5. **Completion-Shifted Degree (`Theorem 29`), Quantum Adversary (`Theorem 30`), & `MM₁` (`Section 5`):**
   - Proves `abdk21_theorem29` (`(1 / π) * √((1 - 2 * ε) * cfbsPartial f) ≤ d` and `CAdvPartial`),
     `abdk21_theorem30` (`AdvPartial f ≤ CAdvPartial f ≤ 2 * (AdvPartial f)^2`), and the total
     single-bit bridge `mm1_le_advPartial`.
-/

namespace PNP.ABDK21FractionalCertificateFarkasCore

open scoped BigOperators
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.ABDK21ConstantGadgetLiftingCore (PartialBoolFn partialToRel DisjointSatPair
  CAdvFeasibleRel CAdvRel CAdvPartial disjointSatPair_partialToRel_iff cadvRel_le_of_scheme
  cadvRel_nonneg)
open PNP.ConicalJuntaAndNonnegRankCore (InCone vecDot farkas_cone_dichotomy)
open PNP.ADOYPauliDegreeAndAncillaLowerBoundCore (chebPoly chebPoly_natDegree_le
  chebPoly_eval_cos chebPoly_abs_eval_le_one)
open PNP.BBCMWQuantumQueryPolyCore (bitVal mono DegLe DegLe.congr DegLe.mono_deg DegLe.add
  DegLe.const_mul DegLe.neg DegLe.sub DegLe.sum DegLe.mul DegLe.prod DegLe.comp
  degLe_const degLe_zero_fun degLe_bit degLe_not_bit)
open PNP.BBCMWBlockSensitivityDegreeCore (abs_sum_block_diff_le)
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_empty flipBlock_of_not_mem
  flipBlock_of_mem BlocksDisjoint)
open PNP.SpectralSensitivityAdv1EquivCore (flipBit IsFeasibleMM1 mm1Obj mm1)

/-! ## Section 1: Fractional Block Sensitivity, Fractional Certificates, & Farkas LP Duality -/

section FractionalBlockAndCertificate

/-- A block `B ⊆ Fin n` is sensitive for partial Boolean function `f` at `x` when `x, x^B ∈ f.Dom`
and `f.val (x^B) ≠ f.val x`. -/
def SensitiveBlock {n : Nat} (f : PartialBoolFn n) (x : Assignment n)
    (B : Finset (Fin n)) : Prop :=
  f.Dom x ∧ f.Dom (flipBlock x B) ∧ f.val (flipBlock x B) ≠ f.val x

/-- Sensitive blocks are always nonempty. -/
theorem sensitiveBlock_nonempty {n : Nat} {f : PartialBoolFn n} {x : Assignment n}
    {B : Finset (Fin n)} (hB : SensitiveBlock f x B) : B.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  simp only [SensitiveBlock, flipBlock_empty, ne_eq, not_true_eq_false] at hB
  exact hB.2.2

/-- Primal feasibility of weights `w : Finset (Fin n) → ℝ` for fractional block sensitivity
`fbs(f, x)`: `w B ≥ 0`, `w B = 0` outside sensitive blocks, and per-bit sum `≤ 1`. -/
def IsFbsFeasible {n : Nat} (f : PartialBoolFn n) (x : Assignment n)
    (w : Finset (Fin n) → ℝ) : Prop :=
  (∀ B, 0 ≤ w B) ∧
  (∀ B, ¬ SensitiveBlock f x B → w B = 0) ∧
  (∀ i : Fin n, (∑ B : Finset (Fin n), if i ∈ B then w B else 0) ≤ 1)

/-- Dual feasibility of coordinate weights `q : Fin n → ℝ` for fractional certificate complexity
`fc(f, x)`: `q i ≥ 0` and `∑_{i ∈ B} q i ≥ 1` on every sensitive block `B`. -/
def IsFcFeasible {n : Nat} (f : PartialBoolFn n) (x : Assignment n) (q : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧
  (∀ B : Finset (Fin n), SensitiveBlock f x B → 1 ≤ ∑ i ∈ B, q i)

/-- Fractional block sensitivity `fbs(f, x)` at a single input `x`. -/
noncomputable def fbsAt {n : Nat} (f : PartialBoolFn n) (x : Assignment n) : ℝ :=
  sSup { M : ℝ | ∃ w : Finset (Fin n) → ℝ,
    IsFbsFeasible f x w ∧ M = ∑ B : Finset (Fin n), w B }

/-- Fractional certificate complexity `fc(f, x)` at a single input `x`. -/
noncomputable def fcAt {n : Nat} (f : PartialBoolFn n) (x : Assignment n) : ℝ :=
  sInf { M : ℝ | ∃ q : Fin n → ℝ, IsFcFeasible f x q ∧ M = ∑ i : Fin n, q i }

/-- Maximum fractional block sensitivity `fbs(f) = max_{x ∈ Dom(f)} fbs(f, x)`. -/
noncomputable def fbsPartial {n : Nat} (f : PartialBoolFn n) : ℝ :=
  sSup { M : ℝ | ∃ x : Assignment n, f.Dom x ∧ M = fbsAt f x }

/-- Maximum fractional certificate complexity `fc(f) = max_{x ∈ Dom(f)} fc(f, x)`. -/
noncomputable def fcPartial {n : Nat} (f : PartialBoolFn n) : ℝ :=
  sSup { M : ℝ | ∃ x : Assignment n, f.Dom x ∧ M = fcAt f x }

/-- Total Boolean function `f' : Assignment n → Bool` packaged as a `PartialBoolFn n`. -/
def totalPartial {n : Nat} (f' : Assignment n → Bool) : PartialBoolFn n where
  Dom := fun _ => True
  val := f'

/-- `f' : Assignment n → Bool` is a total completion of `f : PartialBoolFn n` if it agrees with
`f.val` everywhere on `f.Dom`. -/
def IsTotalCompletion {n : Nat} (f : PartialBoolFn n) (f' : Assignment n → Bool) : Prop :=
  ∀ x : Assignment n, f.Dom x → f' x = f.val x

/-- Completion fractional block sensitivity `cfbs(f) = min_{f' ⊇ f} max_{x ∈ Dom(f)} fbs(f', x)`
(restricted to `0 ≤ M` so the infimum over empty-domain functions equals `0`). -/
noncomputable def cfbsPartial {n : Nat} (f : PartialBoolFn n) : ℝ :=
  sInf { M : ℝ | 0 ≤ M ∧ ∃ f' : Assignment n → Bool,
    IsTotalCompletion f f' ∧ ∀ x : Assignment n, f.Dom x → fbsAt (totalPartial f') x ≤ M }

/-- Zero weights are always primal feasible for `fbsAt f x`. -/
theorem isFbsFeasible_zero {n : Nat} (f : PartialBoolFn n) (x : Assignment n) :
    IsFbsFeasible f x (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩

/-- All-ones weights are always dual feasible for `fcAt f x`. -/
theorem isFcFeasible_one {n : Nat} (f : PartialBoolFn n) (x : Assignment n) :
    IsFcFeasible f x (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun B hB => ?_⟩
  have hne := sensitiveBlock_nonempty hB
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.succ_le_of_lt hne.card_pos

/-- Upper bound on any primal `fbsAt` feasible solution: `∑ B, w B ≤ n`. -/
theorem fbs_sum_le_n {n : Nat} {f : PartialBoolFn n} {x : Assignment n}
    {w : Finset (Fin n) → ℝ} (hw : IsFbsFeasible f x w) :
    (∑ B : Finset (Fin n), w B) ≤ (n : ℝ) := by
  have hterm : ∀ B : Finset (Fin n),
      w B ≤ ∑ i : Fin n, if i ∈ B then w B else 0 := fun B => by
    by_cases hS : SensitiveBlock f x B
    · obtain ⟨i₀, hi₀⟩ := sensitiveBlock_nonempty hS
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ if i ∈ B then w B else 0 :=
        fun i _ => by split_ifs <;> [exact hw.1 B; exact le_rfl]
      calc w B = if i₀ ∈ B then w B else 0 := by simp [hi₀]
        _ ≤ ∑ i : Fin n, if i ∈ B then w B else 0 := Finset.single_le_sum hnn (Finset.mem_univ i₀)
    · rw [hw.2.1 B hS]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> exact le_rfl
  calc ∑ B : Finset (Fin n), w B
      ≤ ∑ B : Finset (Fin n), ∑ i : Fin n, if i ∈ B then w B else 0 :=
        Finset.sum_le_sum fun B _ => hterm B
    _ = ∑ i : Fin n, ∑ B : Finset (Fin n), if i ∈ B then w B else 0 := Finset.sum_comm
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hw.2.2 i
    _ = (n : ℝ) := by simp

/-- Primal nonnegativity: `0 ≤ fbsAt f x`. -/
theorem fbsAt_nonneg {n : Nat} (f : PartialBoolFn n) (x : Assignment n) : 0 ≤ fbsAt f x := by
  have hbdd : BddAbove { M : ℝ | ∃ w, IsFbsFeasible f x w ∧ M = ∑ B, w B } := by
    refine ⟨(n : ℝ), ?_⟩
    rintro M ⟨w, hw, rfl⟩
    exact fbs_sum_le_n hw
  exact le_csSup hbdd ⟨fun _ => 0, isFbsFeasible_zero f x, by simp⟩

/-- Primal upper bound `fbsAt f x ≤ n`. -/
theorem fbsAt_le_n {n : Nat} (f : PartialBoolFn n) (x : Assignment n) : fbsAt f x ≤ (n : ℝ) := by
  have hne : ({ M : ℝ | ∃ w, IsFbsFeasible f x w ∧ M = ∑ B, w B }).Nonempty :=
    ⟨0, fun _ => 0, isFbsFeasible_zero f x, by simp⟩
  refine csSup_le hne ?_
  rintro M ⟨w, hw, rfl⟩
  exact fbs_sum_le_n hw

/-- Every primal feasible `w` certifies `∑ B, w B ≤ fbsAt f x`. -/
theorem le_fbsAt_of_feasible {n : Nat} {f : PartialBoolFn n} {x : Assignment n}
    {w : Finset (Fin n) → ℝ} (hw : IsFbsFeasible f x w) :
    (∑ B : Finset (Fin n), w B) ≤ fbsAt f x := by
  have hbdd : BddAbove { M : ℝ | ∃ w', IsFbsFeasible f x w' ∧ M = ∑ B, w' B } := by
    refine ⟨(n : ℝ), ?_⟩
    rintro M ⟨w', hw', rfl⟩
    exact fbs_sum_le_n hw'
  exact le_csSup hbdd ⟨w, hw, rfl⟩

/-- Dual nonnegativity `0 ≤ fcAt f x`. -/
theorem fcAt_nonneg {n : Nat} (f : PartialBoolFn n) (x : Assignment n) : 0 ≤ fcAt f x := by
  have hne : ({ M : ℝ | ∃ q, IsFcFeasible f x q ∧ M = ∑ i, q i }).Nonempty :=
    ⟨(n : ℝ), fun _ => 1, isFcFeasible_one f x, by simp⟩
  refine le_csInf hne ?_
  rintro M ⟨q, hq, rfl⟩
  exact Finset.sum_nonneg fun i _ => hq.1 i

/-- Every dual feasible `q` certifies `fcAt f x ≤ ∑ i, q i`. -/
theorem fcAt_le_of_feasible {n : Nat} {f : PartialBoolFn n} {x : Assignment n}
    {q : Fin n → ℝ} (hq : IsFcFeasible f x q) :
    fcAt f x ≤ ∑ i : Fin n, q i := by
  have hbdd : BddBelow { M : ℝ | ∃ q', IsFcFeasible f x q' ∧ M = ∑ i, q' i } := by
    refine ⟨0, ?_⟩
    rintro M ⟨q', hq', rfl⟩
    exact Finset.sum_nonneg fun i _ => hq'.1 i
  exact csInf_le hbdd ⟨q, hq, rfl⟩

/-- Weak LP duality: `fbsAt f x ≤ fcAt f x`. -/
theorem fbsAt_le_fcAt {n : Nat} (f : PartialBoolFn n) (x : Assignment n) :
    fbsAt f x ≤ fcAt f x := by
  have hpr : ∀ (w : Finset (Fin n) → ℝ) (q : Fin n → ℝ),
      IsFbsFeasible f x w → IsFcFeasible f x q →
      (∑ B : Finset (Fin n), w B) ≤ ∑ i : Fin n, q i := by
    intro w q hw hq
    have hstep1 : (∑ B : Finset (Fin n), w B) ≤
        ∑ B : Finset (Fin n), w B * ∑ i ∈ B, q i := by
      refine Finset.sum_le_sum fun B _ => ?_
      by_cases hS : SensitiveBlock f x B
      · exact le_mul_of_one_le_right (hw.1 B) (hq.2 B hS)
      · simp [hw.2.1 B hS]
    have hstep2 : (∑ B : Finset (Fin n), w B * ∑ i ∈ B, q i) =
        ∑ i : Fin n, q i * ∑ B : Finset (Fin n), (if i ∈ B then w B else 0) := by
      calc ∑ B : Finset (Fin n), w B * ∑ i ∈ B, q i
          = ∑ B : Finset (Fin n), ∑ i ∈ B, w B * q i :=
            Finset.sum_congr rfl fun B _ => Finset.mul_sum B (fun i => q i) (w B)
        _ = ∑ B : Finset (Fin n), ∑ i : Fin n, if i ∈ B then w B * q i else 0 :=
            Finset.sum_congr rfl fun B _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i : Fin n, ∑ B : Finset (Fin n), if i ∈ B then w B * q i else 0 :=
            Finset.sum_comm
        _ = ∑ i : Fin n, q i * ∑ B : Finset (Fin n), if i ∈ B then w B else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
    have hstep3 : (∑ i : Fin n, q i * ∑ B : Finset (Fin n), if i ∈ B then w B else 0) ≤
        ∑ i : Fin n, q i := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_of_le_one_right (hq.1 i) (hw.2.2 i)
    exact hstep1.trans (hstep2 ▸ hstep3)
  have hne_pr : ({ M : ℝ | ∃ w, IsFbsFeasible f x w ∧ M = ∑ B, w B }).Nonempty :=
    ⟨0, fun _ => 0, isFbsFeasible_zero f x, by simp⟩
  have hne_du : ({ M : ℝ | ∃ q, IsFcFeasible f x q ∧ M = ∑ i, q i }).Nonempty :=
    ⟨(n : ℝ), fun _ => 1, isFcFeasible_one f x, by simp⟩
  refine csSup_le hne_pr ?_
  rintro M₁ ⟨w, hw, rfl⟩
  refine le_csInf hne_du ?_
  rintro M₂ ⟨q, hq, rfl⟩
  exact hpr w q hw hq

-- Generator vector for sensitive block `B` in `Fin (n + 1) → ℝ`.
private def blkVec {n : Nat} (B : Finset (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun i : Fin n => if i ∈ B then 1 else 0) 1

-- Coordinate slack generator `e_i` in `Fin (n + 1) → ℝ`.
private def coordVec {n : Nat} (i : Fin n) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun j : Fin n => if j = i then 1 else 0) 0

-- Last-coordinate negative slack generator `-e_n` in `Fin (n + 1) → ℝ`.
private def lastNegVec (n : Nat) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun _ : Fin n => 0) (-1)

-- Primal LP target vector `(1, ..., 1, M)` in `Fin (n + 1) → ℝ`.
private def targetVec (n : Nat) (M : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun _ : Fin n => 1) M

-- `vecDot` evaluated against `Fin.snoc u a`.
private theorem vecDot_snoc {n : Nat} (u : Fin n → ℝ) (a : ℝ) (ψ : Fin (n + 1) → ℝ) :
    vecDot (Fin.snoc u a) ψ = (∑ i : Fin n, u i * ψ (Fin.castSucc i)) + a * ψ (Fin.last n) := by
  dsimp only [vecDot]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- **Strong LP Duality for `fbsAt` (`fbsAt_eq_fcAt`):**
By `ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy`, `fbsAt f x = fcAt f x` for every
partial Boolean function `f` and input `x`. -/
theorem fbsAt_eq_fcAt {n : Nat} (f : PartialBoolFn n) (x : Assignment n) :
    fbsAt f x = fcAt f x := by
  classical
  apply le_antisymm (fbsAt_le_fcAt f x)
  let sensBlks : List (Finset (Fin n)) :=
    (Finset.univ.filter fun B : Finset (Fin n) => SensitiveBlock f x B).toList
  let W : List (Fin (n + 1) → ℝ) :=
    (sensBlks.map blkVec) ++ ((List.finRange n).map coordVec) ++ [lastNegVec n]
  have hcone_imp : ∀ M : ℝ, InCone ℝ W (targetVec n M) → M ≤ fbsAt f x := by
    intro M hcone
    let Rep (v : Fin (n + 1) → ℝ) : Prop :=
      ∃ (w : Finset (Fin n) → ℝ) (s : Fin n → ℝ) (t : ℝ),
        (∀ B, 0 ≤ w B) ∧ (∀ B, ¬ SensitiveBlock f x B → w B = 0) ∧
        (∀ i, 0 ≤ s i) ∧ 0 ≤ t ∧
        (∀ i : Fin n, v (Fin.castSucc i) =
          (∑ B : Finset (Fin n), if i ∈ B then w B else 0) + s i) ∧
        v (Fin.last n) = (∑ B : Finset (Fin n), w B) - t
    have hrep : ∀ {v : Fin (n + 1) → ℝ}, InCone ℝ W v → Rep v := by
      intro v hv
      induction hv with
      | zero =>
          refine ⟨fun _ => 0, fun _ => 0, 0, fun _ => le_rfl, fun _ _ => rfl,
            fun _ => le_rfl, le_rfl, fun _ => by simp, by simp⟩
      | add _ _ ihx ihy =>
          obtain ⟨wx, sx, tx, hwx, hwx0, hsx, htx, hxi, hxn⟩ := ihx
          obtain ⟨wy, sy, ty, hwy, hwy0, hsy, hty, hyi, hyn⟩ := ihy
          refine ⟨fun B => wx B + wy B, fun i => sx i + sy i, tx + ty,
            fun B => add_nonneg (hwx B) (hwy B),
            fun B hB => by simp [hwx0 B hB, hwy0 B hB],
            fun i => add_nonneg (hsx i) (hsy i), add_nonneg htx hty, ?_, ?_⟩
          · intro i
            simp only [Pi.add_apply, hxi i, hyi i]
            have hsum : (∑ B : Finset (Fin n), if i ∈ B then wx B + wy B else 0) =
                (∑ B, if i ∈ B then wx B else 0) + ∑ B, if i ∈ B then wy B else 0 := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
            rw [hsum]
            ring
          · simp only [Pi.add_apply, hxn, hyn, Finset.sum_add_distrib]
            ring
      | @smul_mem c u hc hu =>
          rcases List.mem_append.mp hu with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp h1
              have hS₀ : SensitiveBlock f x B₀ :=
                (Finset.mem_filter.mp (Finset.mem_toList.mp hB₀)).2
              refine ⟨fun B => if B = B₀ then c else 0, fun _ => 0, 0,
                fun B => by dsimp only; split_ifs <;> [exact hc; exact le_rfl],
                fun B hB => by
                  dsimp only
                  split_ifs with hEq
                  · exact absurd (hEq ▸ hS₀) hB
                  · rfl,
                fun _ => le_rfl, le_rfl, ?_, ?_⟩
              · intro i
                simp only [Pi.smul_apply, smul_eq_mul, blkVec, Fin.snoc_castSucc, add_zero]
                rw [Finset.sum_eq_single B₀]
                · by_cases hi : i ∈ B₀ <;> simp [hi]
                · intro B _ hne; simp [hne]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · simp only [Pi.smul_apply, smul_eq_mul, blkVec, Fin.snoc_last, mul_one, sub_zero]
                symm
                rw [Finset.sum_eq_single B₀]
                · simp
                · intro B _ hne; simp [hne]
                · intro hm; exact absurd (Finset.mem_univ _) hm
            · obtain ⟨i₀, _, rfl⟩ := List.mem_map.mp h2
              refine ⟨fun _ => 0, fun i => if i = i₀ then c else 0, 0,
                fun _ => le_rfl, fun _ _ => rfl,
                fun i => by dsimp only; split_ifs <;> [exact hc; exact le_rfl], le_rfl, ?_, ?_⟩
              · intro i
                simp only [Pi.smul_apply, smul_eq_mul, coordVec, Fin.snoc_castSucc]
                by_cases hi : i = i₀ <;> simp [hi]
              · simp [coordVec]
          · rcases List.mem_singleton.mp h3 with rfl
            refine ⟨fun _ => 0, fun _ => 0, c, fun _ => le_rfl, fun _ _ => rfl,
              fun _ => le_rfl, hc, fun i => by simp [lastNegVec], by simp [lastNegVec]⟩
    obtain ⟨w, s, t, hw0, hwS, hs0, ht0, hvi, hvn⟩ := hrep hcone
    have hw_feas : IsFbsFeasible f x w := by
      refine ⟨hw0, hwS, fun i => ?_⟩
      have hi := hvi i
      simp only [targetVec, Fin.snoc_castSucc] at hi
      linarith [hs0 i]
    have hM_le : M ≤ ∑ B : Finset (Fin n), w B := by
      simp only [targetVec, Fin.snoc_last] at hvn
      linarith
    exact le_trans hM_le (le_fbsAt_of_feasible hw_feas)
  by_contra hlt
  push Not at hlt
  let M : ℝ := (fbsAt f x + fcAt f x) / 2
  have hM_gt : fbsAt f x < M := by dsimp only [M]; linarith
  have hM_lt : M < fcAt f x := by dsimp only [M]; linarith
  have hnoCone : ¬ InCone ℝ W (targetVec n M) := fun hc => not_lt_of_ge (hcone_imp M hc) hM_gt
  obtain ⟨ψ, hWψ, hpos⟩ := (farkas_cone_dichotomy W (targetVec n M)).not_left.mp hnoCone
  have hψi : ∀ i : Fin n, ψ (Fin.castSucc i) ≤ 0 := fun i => by
    have hmem : coordVec i ∈ W := List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    have hd := hWψ (coordVec i) hmem
    dsimp only [coordVec] at hd
    rw [vecDot_snoc] at hd
    simpa using hd
  have hψn_nn : 0 ≤ ψ (Fin.last n) := by
    have hmem : lastNegVec n ∈ W := List.mem_append_right _ List.mem_cons_self
    have hd := hWψ (lastNegVec n) hmem
    dsimp only [lastNegVec] at hd
    rw [vecDot_snoc] at hd
    simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, one_mul] at hd
    linarith
  have hpos' : 0 < (∑ i : Fin n, ψ (Fin.castSucc i)) + M * ψ (Fin.last n) := by
    dsimp only [targetVec] at hpos
    rw [vecDot_snoc] at hpos
    simpa only [one_mul] using hpos
  have hψn_pos : 0 < ψ (Fin.last n) := by
    by_contra hle
    have hzero : ψ (Fin.last n) = 0 := le_antisymm (not_lt.mp hle) hψn_nn
    have hsum_le : ∑ i : Fin n, ψ (Fin.castSucc i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => hψi i
    rw [hzero, mul_zero, add_zero] at hpos'
    linarith
  let q : Fin n → ℝ := fun i => (- ψ (Fin.castSucc i)) / ψ (Fin.last n)
  have hq_feas : IsFcFeasible f x q := by
    refine ⟨fun i => div_nonneg (neg_nonneg.mpr (hψi i)) hψn_pos.le, fun B hB => ?_⟩
    have hBmem : B ∈ sensBlks :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
    have hmem : blkVec B ∈ W :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨B, hBmem, rfl⟩))
    have hd := hWψ (blkVec B) hmem
    dsimp only [blkVec] at hd
    rw [vecDot_snoc] at hd
    have hsumB : (∑ i : Fin n, (if i ∈ B then (1 : ℝ) else 0) * ψ (Fin.castSucc i)) =
        ∑ i ∈ B, ψ (Fin.castSucc i) := by
      have hmul_ite : ∀ i : Fin n,
          (if i ∈ B then (1 : ℝ) else 0) * ψ (Fin.castSucc i) =
            if i ∈ B then ψ (Fin.castSucc i) else 0 := fun i => by split_ifs <;> ring
      simp_rw [hmul_ite]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsumB, one_mul] at hd
    have hsum_q : (∑ i ∈ B, q i) = (- ∑ i ∈ B, ψ (Fin.castSucc i)) / ψ (Fin.last n) := by
      simp only [q, ← Finset.sum_div, Finset.sum_neg_distrib]
    rw [hsum_q, le_div_iff₀ hψn_pos]
    linarith
  have hsum_lt : (∑ i : Fin n, q i) < M := by
    have hsum_q : (∑ i : Fin n, q i) = (- ∑ i : Fin n, ψ (Fin.castSucc i)) / ψ (Fin.last n) := by
      simp only [q, ← Finset.sum_div, Finset.sum_neg_distrib]
    rw [hsum_q, div_lt_iff₀ hψn_pos]
    linarith
  exact not_lt_of_ge (fcAt_le_of_feasible hq_feas) (hsum_lt.trans hM_lt)

/-- Equivalence of partial fractional block sensitivity and certificate complexity:
`fbsPartial f = fcPartial f`. -/
theorem fbsPartial_eq_fcPartial {n : Nat} (f : PartialBoolFn n) :
    fbsPartial f = fcPartial f := by
  unfold fbsPartial fcPartial
  congr 1
  ext M
  simp [fbsAt_eq_fcAt]

/-- Nonnegativity `0 ≤ fbsPartial f`. -/
theorem fbsPartial_nonneg {n : Nat} (f : PartialBoolFn n) : 0 ≤ fbsPartial f := by
  classical
  unfold fbsPartial
  by_cases hne : ({ M : ℝ | ∃ x : Assignment n, f.Dom x ∧ M = fbsAt f x }).Nonempty
  · obtain ⟨M, x, hx, rfl⟩ := hne
    have hbdd : BddAbove { M : ℝ | ∃ x : Assignment n, f.Dom x ∧ M = fbsAt f x } := by
      refine ⟨(n : ℝ), ?_⟩
      rintro M' ⟨y, _, rfl⟩
      exact fbsAt_le_n f y
    exact le_trans (fbsAt_nonneg f x) (le_csSup hbdd ⟨x, hx, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Nonnegativity `0 ≤ cfbsPartial f`. -/
theorem cfbsPartial_nonneg {n : Nat} (f : PartialBoolFn n) : 0 ≤ cfbsPartial f := by
  unfold cfbsPartial
  have hne : ({ M : ℝ | 0 ≤ M ∧ ∃ f' : Assignment n → Bool,
      IsTotalCompletion f f' ∧ ∀ x : Assignment n, f.Dom x → fbsAt (totalPartial f') x ≤ M }).Nonempty :=
    ⟨(n : ℝ), Nat.cast_nonneg n, f.val, fun _ _ => rfl, fun x _ => fbsAt_le_n _ x⟩
  refine le_csInf hne ?_
  rintro M ⟨hM0, _⟩
  exact hM0

/-- Any total completion `f'` of `f` satisfying `fbs(f', x) ≤ M` on `f.Dom` (with `0 ≤ M`)
certifies `cfbsPartial f ≤ M`. -/
theorem cfbsPartial_le_of_completion {n : Nat} (f : PartialBoolFn n)
    (f' : Assignment n → Bool) (hf' : IsTotalCompletion f f') {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : Assignment n, f.Dom x → fbsAt (totalPartial f') x ≤ M) :
    cfbsPartial f ≤ M := by
  have hbdd : BddBelow { M' : ℝ | 0 ≤ M' ∧ ∃ g : Assignment n → Bool,
      IsTotalCompletion f g ∧ ∀ x : Assignment n, f.Dom x → fbsAt (totalPartial g) x ≤ M' } :=
    ⟨0, fun _ h => h.1⟩
  exact csInf_le hbdd ⟨hM0, f', hf', hM⟩

end FractionalBlockAndCertificate

/-! ## Section 2: `CAdv ↔ cfbs` Tight Equivalence (`Lemmas 26–27`) -/

section CAdvCfbsEquiv

/-- **ABDK21 `Lemma 26` (`abdk21_lemma26`):**
For every partial Boolean function `f : PartialBoolFn n`, `cfbsPartial f ≤ 2 * CAdvPartial f`. -/
theorem abdk21_lemma26 {n : Nat} (f : PartialBoolFn n) :
    cfbsPartial f ≤ 2 * CAdvPartial f := by
  classical
  have hne_adv : ({ M : ℝ | ∃ q : Assignment n → Fin n → ℝ,
      CAdvFeasibleRel (partialToRel f) q ∧ ∀ z : Assignment n, ∑ i : Fin n, q z i ≤ M }).Nonempty := by
    refine ⟨(n : ℝ), fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun z w hdisj => ?_⟩, fun _ => by simp⟩
    obtain ⟨_, _, hne⟩ := (disjointSatPair_partialToRel_iff f z w).mp hdisj
    have hzw : z ≠ w := fun heq => hne (by subst heq; rfl)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, z i₀ ≠ w i₀ := by
      by_contra h
      push Not at h
      exact hzw (funext h)
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ if z i ≠ w i then min (1 : ℝ) 1 else 0 :=
      fun i _ => by split_ifs <;> norm_num
    calc (1 : ℝ) = if z i₀ ≠ w i₀ then min (1 : ℝ) 1 else 0 := by simp [hi₀]
      _ ≤ ∑ i : Fin n, if z i ≠ w i then min (1 : ℝ) 1 else 0 :=
          Finset.single_le_sum hnn (Finset.mem_univ i₀)
  suffices hdiv : cfbsPartial f / 2 ≤ CAdvPartial f by linarith
  refine le_csInf hne_adv ?_
  rintro M ⟨q, hq, hM⟩
  have hM0 : 0 ≤ M := le_trans (Finset.sum_nonneg fun i _ => hq.1 (fun _ => false) i) (hM _)
  suffices hcf : cfbsPartial f ≤ 2 * M by linarith
  by_cases hdom : ∃ x₀ : Assignment n, f.Dom x₀
  · let Dfin : Finset (Assignment n) := Finset.univ.filter f.Dom
    have hDne : Dfin.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hdom
      exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
    let distQ (z z' : Assignment n) : ℝ := ∑ i : Fin n, if z' i ≠ z i then q z' i else 0
    have hex_min : ∀ z : Assignment n, ∃ z' ∈ Dfin, ∀ w ∈ Dfin, distQ z z' ≤ distQ z w :=
      fun z => Finset.exists_min_image Dfin (distQ z) hDne
    choose zPick hzPick_mem hzPick_min using hex_min
    let f' : Assignment n → Bool := fun z => f.val (zPick z)
    have hf'_comp : IsTotalCompletion f f' := by
      intro z hz
      have hzD : z ∈ Dfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
      have hzpD : f.Dom (zPick z) := (Finset.mem_filter.mp (hzPick_mem z)).2
      have hle0 : distQ z (zPick z) ≤ 0 := by
        have hmin := hzPick_min z z hzD
        have hz0 : distQ z z = 0 := by simp [distQ]
        linarith
      by_contra hne
      have hdisj : DisjointSatPair (partialToRel f) z (zPick z) :=
        (disjointSatPair_partialToRel_iff f z (zPick z)).mpr ⟨hz, hzpD, Ne.symm hne⟩
      have hmin_ge : 1 ≤ ∑ i : Fin n, if z i ≠ zPick z i then min (q z i) (q (zPick z) i) else 0 :=
        hq.2 z (zPick z) hdisj
      have hle_dist :
          (∑ i : Fin n, if z i ≠ zPick z i then min (q z i) (q (zPick z) i) else 0) ≤
            distQ z (zPick z) := by
        dsimp only [distQ]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h1 h2 h3
        · exact min_le_right _ _
        · exact absurd h1.symm h2
        · exact absurd h3.symm h1
        · exact le_rfl
      linarith
    refine cfbsPartial_le_of_completion f f' hf'_comp (by linarith) fun x hx => ?_
    have hfeas_fc : IsFcFeasible (totalPartial f') x (fun i => 2 * q x i) := by
      refine ⟨fun i => mul_nonneg (by norm_num) (hq.1 x i), fun B hB => ?_⟩
      let z := flipBlock x B
      have hfz : f' z ≠ f' x := hB.2.2
      have hfx : f' x = f.val x := hf'_comp x hx
      let z' := zPick z
      have hz'D : f.Dom z' := (Finset.mem_filter.mp (hzPick_mem z)).2
      have hval_ne : f.val x ≠ f.val z' := by
        intro heq
        apply hfz
        dsimp only [f']
        rw [heq] at hfx
        exact hfx.symm
      have hdisj : DisjointSatPair (partialToRel f) x z' :=
        (disjointSatPair_partialToRel_iff f x z').mpr ⟨hx, hz'D, hval_ne⟩
      have h1 : 1 ≤ ∑ i : Fin n, if x i ≠ z' i then min (q x i) (q z' i) else 0 :=
        hq.2 x z' hdisj
      have hsplit : ∀ i : Fin n,
          (if x i ≠ z' i then min (q x i) (q z' i) else 0) ≤
            (if x i ≠ z i then q x i else 0) + (if z' i ≠ z i then q z' i else 0) := fun i => by
        have hqx0 : 0 ≤ q x i := hq.1 x i
        have hqz0 : 0 ≤ q z' i := hq.1 z' i
        split_ifs with hxz' hxz hz'z hz'z2
        · linarith [min_le_left (q x i) (q z' i)]
        · linarith [min_le_left (q x i) (q z' i)]
        · linarith [min_le_right (q x i) (q z' i)]
        · exact absurd ((not_ne_iff.mp hxz).trans (not_ne_iff.mp hz'z2).symm) hxz'
        all_goals linarith
      have hxD : x ∈ Dfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      have hmin_z' : distQ z z' ≤ distQ z x := hzPick_min z x hxD
      have hsum_le : 1 ≤ (∑ i : Fin n, if x i ≠ z i then q x i else 0) +
          (∑ i : Fin n, if z' i ≠ z i then q z' i else 0) := by
        calc (1 : ℝ) ≤ ∑ i : Fin n, if x i ≠ z' i then min (q x i) (q z' i) else 0 := h1
          _ ≤ ∑ i : Fin n,
                ((if x i ≠ z i then q x i else 0) + (if z' i ≠ z i then q z' i else 0)) :=
              Finset.sum_le_sum fun i _ => hsplit i
          _ = _ := Finset.sum_add_distrib
      have hdist_x : distQ z x = ∑ i : Fin n, if x i ≠ z i then q x i else 0 := rfl
      have hsum_xz : (∑ i : Fin n, if x i ≠ z i then q x i else 0) = ∑ i ∈ B, q x i := by
        calc (∑ i : Fin n, if x i ≠ z i then q x i else 0)
            = ∑ i : Fin n, if i ∈ B then q x i else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i ∈ B
              · have hne : x i ≠ z i := by
                  simp only [z, flipBlock_of_mem hi]; cases x i <;> decide
                rw [ite_eq_left_iff.mpr (fun h => absurd hne h),
                  ite_eq_left_iff.mpr (fun h => absurd hi h)]
              · have heq : x i = z i := by simp [z, flipBlock_of_not_mem hi]
                rw [ite_eq_right_iff.mpr (fun h => absurd heq h),
                  ite_eq_right_iff.mpr (fun h => absurd h hi)]
          _ = ∑ i ∈ B, q x i := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      have hsum2 : (∑ i ∈ B, 2 * q x i) = 2 * ∑ i ∈ B, q x i := (Finset.mul_sum B _ 2).symm
      rw [hsum2]
      dsimp only [distQ] at hmin_z'
      linarith
    have hsum_bound : (∑ i : Fin n, 2 * q x i) ≤ 2 * M := by
      rw [← Finset.mul_sum]
      linarith [hM x]
    exact le_trans (fbsAt_le_fcAt (totalPartial f') x)
      (le_trans (fcAt_le_of_feasible hfeas_fc) hsum_bound)
  · push Not at hdom
    exact cfbsPartial_le_of_completion f f.val (fun x hx => absurd hx (hdom x))
      (by linarith) (fun x hx => absurd hx (hdom x))

/-- **ABDK21 `Lemma 27` (`abdk21_lemma27`, Krišjānis Prūsis):**
For every partial Boolean function `f : PartialBoolFn n`, `CAdvPartial f ≤ cfbsPartial f`. -/
theorem abdk21_lemma27 {n : Nat} (f : PartialBoolFn n) :
    CAdvPartial f ≤ cfbsPartial f := by
  classical
  have hne_cfbs : ({ M : ℝ | 0 ≤ M ∧ ∃ f' : Assignment n → Bool,
      IsTotalCompletion f f' ∧ ∀ x : Assignment n, f.Dom x → fbsAt (totalPartial f') x ≤ M }).Nonempty :=
    ⟨(n : ℝ), Nat.cast_nonneg n, f.val, fun _ _ => rfl, fun x _ => fbsAt_le_n _ x⟩
  refine le_csInf hne_cfbs ?_
  rintro M ⟨_, f', hf', hM⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hchoose : ∀ x : Assignment n, f.Dom x →
      ∃ qx : Fin n → ℝ, IsFcFeasible (totalPartial f') x qx ∧ ∑ i : Fin n, qx i ≤ M + δ := by
    intro x hx
    have hlt : fcAt (totalPartial f') x < M + δ := by
      rw [← fbsAt_eq_fcAt]
      linarith [hM x hx]
    by_contra hno
    push Not at hno
    have hne_fc : ({ R : ℝ | ∃ qx, IsFcFeasible (totalPartial f') x qx ∧ R = ∑ i, qx i }).Nonempty :=
      ⟨(n : ℝ), fun _ => 1, isFcFeasible_one _ _, by simp⟩
    have hle : M + δ ≤ fcAt (totalPartial f') x := by
      refine le_csInf hne_fc ?_
      rintro R ⟨qx, hqx, rfl⟩
      exact le_of_lt (hno qx hqx)
    linarith
  let q : Assignment n → Fin n → ℝ := fun x =>
    if hx : f.Dom x then Classical.choose (hchoose x hx) else fun _ => 0
  have hq_feas : CAdvFeasibleRel (partialToRel f) q := by
    refine ⟨fun x i => ?_, fun x y hdisj => ?_⟩
    · by_cases hx : f.Dom x
      · simp only [q, hx, ↓reduceDIte]
        exact (Classical.choose_spec (hchoose x hx)).1.1 i
      · simp [q, hx]
    · obtain ⟨hx, hy, hxy_ne⟩ := (disjointSatPair_partialToRel_iff f x y).mp hdisj
      let z : Assignment n := fun i =>
        if x i = y i then x i else if q y i ≤ q x i then x i else y i
      have hdecomp : (∑ i : Fin n, if x i ≠ y i then min (q x i) (q y i) else 0) =
          (∑ i : Fin n, if x i ≠ z i then q x i else 0) +
          (∑ i : Fin n, if y i ≠ z i then q y i else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hxy : x i = y i
        · have hxz : x i = z i := by simp [z, hxy]
          have hyz : y i = z i := by rw [← hxy, hxz]
          split_ifs <;> first | contradiction | norm_num
        · by_cases hq : q y i ≤ q x i
          · have hxz : x i = z i := by simp [z, hxy, hq]
            have hyz : y i ≠ z i := by rw [← hxz]; exact fun h => hxy h.symm
            split_ifs <;> first | contradiction | (rw [min_eq_right hq]; ring)
          · have hqlt : q x i < q y i := lt_of_not_ge hq
            have hyz : y i = z i := by simp [z, hxy, hq]
            have hxz : x i ≠ z i := by rw [← hyz]; exact hxy
            split_ifs <;> first | contradiction | (rw [min_eq_left hqlt.le]; ring)
      rw [hdecomp]
      let Bx : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ z i
      let By : Finset (Fin n) := Finset.univ.filter fun i => y i ≠ z i
      have hz_flipx : flipBlock x Bx = z := funext fun i => by
        by_cases h : x i ≠ z i
        · have hm : i ∈ Bx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [flipBlock_of_mem hm]
          cases hxi : x i <;> cases hzi : z i <;> simp_all
        · have hm : i ∉ Bx := by simp [Bx, h]
          rw [flipBlock_of_not_mem hm]
          exact not_ne_iff.mp h
      have hz_flipy : flipBlock y By = z := funext fun i => by
        by_cases h : y i ≠ z i
        · have hm : i ∈ By := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [flipBlock_of_mem hm]
          cases hyi : y i <;> cases hzi : z i <;> simp_all
        · have hm : i ∉ By := by simp [By, h]
          rw [flipBlock_of_not_mem hm]
          exact not_ne_iff.mp h
      have hsumx : (∑ i : Fin n, if x i ≠ z i then q x i else 0) = ∑ i ∈ Bx, q x i := by
        have hcong : ∀ i : Fin n, (if x i ≠ z i then q x i else 0) = if i ∈ Bx then q x i else 0 :=
          fun i => by simp [Bx]
        simp_rw [hcong]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      have hsumy : (∑ i : Fin n, if y i ≠ z i then q y i else 0) = ∑ i ∈ By, q y i := by
        have hcong : ∀ i : Fin n, (if y i ≠ z i then q y i else 0) = if i ∈ By then q y i else 0 :=
          fun i => by simp [By]
        simp_rw [hcong]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      have hnnx : 0 ≤ ∑ i : Fin n, if x i ≠ z i then q x i else 0 :=
        Finset.sum_nonneg fun i _ => by
          split_ifs
          · simp only [q, hx, ↓reduceDIte]
            exact (Classical.choose_spec (hchoose x hx)).1.1 i
          · exact le_rfl
      have hnny : 0 ≤ ∑ i : Fin n, if y i ≠ z i then q y i else 0 :=
        Finset.sum_nonneg fun i _ => by
          split_ifs
          · simp only [q, hy, ↓reduceDIte]
            exact (Classical.choose_spec (hchoose y hy)).1.1 i
          · exact le_rfl
      have hfx : f' x = f.val x := hf' x hx
      have hfy : f' y = f.val y := hf' y hy
      by_cases hzx : f' z ≠ f' x
      · have hSx : SensitiveBlock (totalPartial f') x Bx :=
          ⟨trivial, trivial, by simpa [totalPartial, hz_flipx] using hzx⟩
        have hqx : 1 ≤ ∑ i ∈ Bx, q x i := by
          simpa [q, hx] using (Classical.choose_spec (hchoose x hx)).1.2 Bx hSx
        linarith [hsumx]
      · have hzx_eq : f' z = f' x := not_ne_iff.mp hzx
        have hzy : f' z ≠ f' y := by rw [hzx_eq, hfx, hfy]; exact hxy_ne
        have hSy : SensitiveBlock (totalPartial f') y By :=
          ⟨trivial, trivial, by simpa [totalPartial, hz_flipy] using hzy⟩
        have hqy : 1 ≤ ∑ i ∈ By, q y i := by
          simpa [q, hy] using (Classical.choose_spec (hchoose y hy)).1.2 By hSy
        linarith [hsumy]
  refine cadvRel_le_of_scheme (partialToRel f) q hq_feas fun x => ?_
  by_cases hx : f.Dom x
  · simp only [q, hx, ↓reduceDIte]
    exact (Classical.choose_spec (hchoose x hx)).2
  · simp only [q, hx, ↓reduceDIte, Finset.sum_const_zero]
    linarith [cfbsPartial_nonneg f,
      show 0 ≤ M from (by
        have h0 : 0 ≤ M := by linarith
        exact h0)]

end CAdvCfbsEquiv

/-! ## Section 3: `[ABDK21-E3]` Multilinearization Guard on `[0, 1]^n` -/

section MultilinearGuard

/-- Canonical multilinear polynomial evaluation on ℝⁿ with monomial coefficients
`c : Finset (Fin n) → ℝ`. -/
def mlEval {n : Nat} (c : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), c S * ∏ i ∈ S, x i

/-- On Boolean inputs `x : Assignment n`, `mlEval c (fun i => bitVal ℝ (x i))` coincides with
`∑ S, c S * mono ℝ S x`. -/
theorem mlEval_bitVal {n : Nat} (c : Finset (Fin n) → ℝ) (x : Assignment n) :
    mlEval c (fun i => bitVal ℝ (x i)) = ∑ S : Finset (Fin n), c S * mono ℝ S x :=
  rfl

/-- Convex combination representation of a single multilinear monomial over `{0, 1}^n`. -/
private theorem mono_eq_convex_bool {n : Nat} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    (∏ i ∈ S, x i) =
      ∑ z : Assignment n,
        (∏ i : Fin n, if z i then x i else 1 - x i) * mono ℝ S z := by
  have hprod_z : ∀ z : Assignment n,
      (∏ i : Fin n, if z i then x i else 1 - x i) * mono ℝ S z =
        ∏ i : Fin n, (if z i then x i else 1 - x i) * (if i ∈ S then bitVal ℝ (z i) else 1) :=
    fun z => by
      have hmono_ite : mono ℝ S z = ∏ i : Fin n, if i ∈ S then bitVal ℝ (z i) else 1 := by
        dsimp only [mono]
        symm
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      rw [hmono_ite, ← Finset.prod_mul_distrib]
  simp_rw [hprod_z]
  rw [← Fintype.prod_sum (fun i b =>
    (if b then x i else 1 - x i) * (if i ∈ S then bitVal ℝ b else 1))]
  have hcoord : ∀ i : Fin n,
      (∑ b : Bool, (if b then x i else 1 - x i) * (if i ∈ S then bitVal ℝ b else 1)) =
        if i ∈ S then x i else 1 := fun i => by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hcoord, Finset.prod_ite_mem, Finset.univ_inter]

/-- Exact multilinear convex-combination identity on `ℝ^n`:
every multilinear function equals the Bernoulli-product expectation over its values on `{0, 1}^n`. -/
theorem mlEval_eq_convex_bool {n : Nat} (c : Finset (Fin n) → ℝ) (x : Fin n → ℝ) :
    mlEval c x =
      ∑ z : Assignment n, (∏ i : Fin n, if z i then x i else 1 - x i) *
        mlEval c (fun i => bitVal ℝ (z i)) := by
  calc mlEval c x
      = ∑ S : Finset (Fin n), c S *
          ∑ z : Assignment n, (∏ i : Fin n, if z i then x i else 1 - x i) * mono ℝ S z := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [mono_eq_convex_bool S x]
    _ = ∑ S : Finset (Fin n), ∑ z : Assignment n,
          (∏ i : Fin n, if z i then x i else 1 - x i) * (c S * mono ℝ S z) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ z : Assignment n, ∑ S : Finset (Fin n),
          (∏ i : Fin n, if z i then x i else 1 - x i) * (c S * mono ℝ S z) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.mul_sum]
        rfl

/-- **`[ABDK21-E3]` Hypercube Boundedness Extension (`mlEval_mem_Icc_of_bool_mem_Icc`):**
if a multilinear polynomial `mlEval c` lies in `[0, 1]` on every Boolean vertex `{0, 1}^n`, then
it automatically lies in `[0, 1]` on the entire solid cube `[0, 1]^n`. -/
theorem mlEval_mem_Icc_of_bool_mem_Icc {n : Nat} (c : Finset (Fin n) → ℝ)
    (hbool : ∀ z : Assignment n,
      0 ≤ mlEval c (fun i => bitVal ℝ (z i)) ∧ mlEval c (fun i => bitVal ℝ (z i)) ≤ 1)
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) :
    0 ≤ mlEval c x ∧ mlEval c x ≤ 1 := by
  rw [mlEval_eq_convex_bool c x]
  have hw_nn : ∀ z : Assignment n, 0 ≤ ∏ i : Fin n, if z i then x i else 1 - x i := fun z =>
    Finset.prod_nonneg fun i _ => by
      cases z i
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hx i).2]
      · simp only [↓reduceIte]; exact (hx i).1
  have hw_sum : (∑ z : Assignment n, ∏ i : Fin n, if z i then x i else 1 - x i) = 1 := by
    have h0 := mono_eq_convex_bool (∅ : Finset (Fin n)) x
    simp only [Finset.prod_empty, mono, mul_one] at h0
    exact h0.symm
  refine ⟨Finset.sum_nonneg fun z _ => mul_nonneg (hw_nn z) (hbool z).1, ?_⟩
  calc ∑ z : Assignment n, (∏ i : Fin n, if z i then x i else 1 - x i) *
        mlEval c (fun i => bitVal ℝ (z i))
      ≤ ∑ z : Assignment n, (∏ i : Fin n, if z i then x i else 1 - x i) * 1 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hbool z).2 (hw_nn z)
    _ = 1 := by simpa only [mul_one] using hw_sum

/-- Non-multilinear single-variable witness `badPoly x₀ = 10 * x₀ * (1 - x₀)` illustrating why
`[ABDK21-E3]` requires multilinearization on `{0, 1}^n` before evaluating on `[0, 1]^n`. -/
def badPoly (x₀ : ℝ) : ℝ := 10 * x₀ * (1 - x₀)

/-- **`[ABDK21-E3]` Counterexample Witness (`abdk21_e3_non_multilinear_counterexample`):**
`badPoly x₀ = 10 * x₀ * (1 - x₀)` vanishes identically on `{0, 1}` yet exceeds `1` on `[0, 1]`
(`badPoly (1 / 2) = 5 / 2 > 1`). -/
theorem abdk21_e3_non_multilinear_counterexample :
    (∀ b : Bool, badPoly (bitVal ℝ b) = 0) ∧
    (0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1) ∧ 1 < badPoly (1 / 2) := by
  refine ⟨fun b => by cases b <;> simp [badPoly], ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num [badPoly]

end MultilinearGuard

/-! ## Section 4: Chebyshev `PrOR_k` Degree Bound (`Lemma 28`) -/

section ChebyshevLemma28

/-- ABDK21 bounded-range approximate polynomial degree predicate on `PartialBoolFn n`:
`p` has Boolean multilinear degree `≤ d`, satisfies `0 ≤ p z ≤ 1` everywhere on `{0, 1}^n`, and
approximates `f` to error `≤ ε` on `f.Dom`. -/
def ApproxDegLePartial {n : Nat} (f : PartialBoolFn n) (ε : ℝ) (d : Nat) : Prop :=
  ∃ p : Assignment n → ℝ, DegLe ℝ p d ∧
    (∀ z : Assignment n, 0 ≤ p z ∧ p z ≤ 1) ∧
    (∀ x : Assignment n, f.Dom x → |p x - bitVal ℝ (f.val x)| ≤ ε)

-- Powers of degree-`≤ d` functions on `{0, 1}^m` have degree `≤ k * d`.
private theorem degLe_pow {m : Nat} {q : Assignment m → ℝ} {d : Nat} (hq : DegLe ℝ q d) :
    ∀ r : Nat, DegLe ℝ (fun y => (q y) ^ r) (r * d)
  | 0 => ((degLe_const (1 : ℝ)).congr (fun y => (pow_zero (q y)).symm)).mono_deg (Nat.zero_le _)
  | r + 1 =>
      ((degLe_pow hq r).mul hq).congr (fun y => by simp [pow_succ]) |>.mono_deg
        (by rw [Nat.succ_mul])

-- Any univariate polynomial `P` of `natDegree ≤ D` composed with a degree-`≤ d` function has
-- multilinear degree `≤ D * d` on `{0, 1}^m`.
private theorem degLe_eval_poly {m : Nat} (P : Polynomial ℝ) {D : Nat} (hD : P.natDegree ≤ D)
    {q : Assignment m → ℝ} {d : Nat} (hq : DegLe ℝ q d) :
    DegLe ℝ (fun y => P.eval (q y)) (D * d) := by
  have hrepr : ∀ y : Assignment m,
      P.eval (q y) = ∑ j ∈ Finset.range (D + 1), P.coeff j * (q y) ^ j := fun y => by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  have hterm : ∀ j ∈ Finset.range (D + 1), DegLe ℝ (fun y => P.coeff j * (q y) ^ j) (D * d) := by
    intro j hj
    have hj_le : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ((degLe_pow hq j).const_mul (P.coeff j)).mono_deg (Nat.mul_le_mul_right d hj_le)
  exact (DegLe.sum (Finset.range (D + 1)) hterm).congr hrepr

-- Trigonometric elementary lower bound `1 - θ^2 / 2 ≤ Real.cos θ` for all `θ : ℝ`.
private theorem one_sub_sq_div_two_le_cos (θ : ℝ) : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
  have hcos2 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
    have hadd := Real.cos_add (θ / 2) (θ / 2)
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    have heq : θ / 2 + θ / 2 = θ := by ring
    rw [heq] at hadd
    linarith
  have hsin_le : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
    have h1 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have h2 : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa only [sq_abs] using h2
  rw [hcos2]
  linarith

-- `1 - cos (π / d) = 2 * sin (π / (2 * d))^2 ≤ π^2 / (2 * d^2)` for `0 < d`.
private theorem one_sub_cos_pi_div_bounds {d : Nat} (hd : 0 < d) :
    0 < 1 - Real.cos (Real.pi / (d : ℝ)) ∧
    1 - Real.cos (Real.pi / (d : ℝ)) ≤ Real.pi ^ 2 / (2 * (d : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_pos : 0 < Real.pi / (2 * (d : ℝ)) := by positivity
  have ha_lt_pi : Real.pi / (2 * (d : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (d : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt_pi
  have hcos2 : Real.cos (Real.pi / (d : ℝ)) = 1 - 2 * (Real.sin (Real.pi / (2 * (d : ℝ)))) ^ 2 := by
    have hadd := Real.cos_add (Real.pi / (2 * (d : ℝ))) (Real.pi / (2 * (d : ℝ)))
    have hsq := Real.sin_sq_add_cos_sq (Real.pi / (2 * (d : ℝ)))
    have heq : Real.pi / (2 * (d : ℝ)) + Real.pi / (2 * (d : ℝ)) = Real.pi / (d : ℝ) := by
      field_simp; ring
    rw [heq] at hadd
    linarith
  refine ⟨by linarith [sq_pos_of_pos hsin_pos], ?_⟩
  have hle := one_sub_sq_div_two_le_cos (Real.pi / (d : ℝ))
  have hpow : (Real.pi / (d : ℝ)) ^ 2 / 2 = Real.pi ^ 2 / (2 * (d : ℝ) ^ 2) := by ring
  linarith

/-- Univariate Chebyshev `PrOR` step polynomial
`chebPrORPoly d t = (1 - T_d(1 - (1 - cos(π / d)) * t)) / 2`. -/
noncomputable def chebPrORPoly (d : Nat) : Polynomial ℝ :=
  (1 / 2 : ℝ) • (1 - (chebPoly d).comp
    (Polynomial.C 1 - Polynomial.C (1 - Real.cos (Real.pi / (d : ℝ))) * Polynomial.X))

/-- Degree bound for `chebPrORPoly d`: `(chebPrORPoly d).natDegree ≤ d`. -/
theorem chebPrORPoly_natDegree_le (d : Nat) : (chebPrORPoly d).natDegree ≤ d := by
  unfold chebPrORPoly
  refine (Polynomial.natDegree_smul_le (1 / 2 : ℝ) _).trans ?_
  have h1 : (1 : Polynomial ℝ).natDegree ≤ d := by simp
  have hlin : (Polynomial.C 1 - Polynomial.C (1 - Real.cos (Real.pi / (d : ℝ))) * Polynomial.X).natDegree
      ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hcomp : ((chebPoly d).comp
      (Polynomial.C 1 - Polynomial.C (1 - Real.cos (Real.pi / (d : ℝ))) * Polynomial.X)).natDegree
      ≤ d := by
    calc _ ≤ (chebPoly d).natDegree *
          (Polynomial.C 1 - Polynomial.C (1 - Real.cos (Real.pi / (d : ℝ))) * Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ d * 1 := Nat.mul_le_mul (chebPoly_natDegree_le d) hlin
      _ = d := Nat.mul_one d
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 hcomp)

/-- Exact evaluation and `[0, 1]` range of `chebPrORPoly d` for `0 < d`:
`r(0) = 0`, `r(1) = 1`, and `0 ≤ r(t) ≤ 1` for all `0 ≤ t ≤ 4 d^2 / π^2`. -/
theorem chebPrORPoly_spec {d : Nat} (hd : 0 < d) :
    (chebPrORPoly d).eval 0 = 0 ∧
    (chebPrORPoly d).eval 1 = 1 ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 4 * (d : ℝ) ^ 2 / Real.pi ^ 2 →
      0 ≤ (chebPrORPoly d).eval t ∧ (chebPrORPoly d).eval t ≤ 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hev : ∀ t : ℝ, (chebPrORPoly d).eval t =
      (1 - (chebPoly d).eval (1 - (1 - Real.cos (Real.pi / (d : ℝ))) * t)) / 2 := fun t => by
    simp only [chebPrORPoly, Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hev 0]
    simp only [mul_zero, sub_zero]
    have hc0 : (1 : ℝ) = Real.cos 0 := Real.cos_zero.symm
    rw [hc0, chebPoly_eval_cos]
    simp
  · rw [hev 1]
    simp only [mul_one, sub_sub_cancel]
    rw [chebPoly_eval_cos]
    have hmul : (d : ℝ) * (Real.pi / (d : ℝ)) = Real.pi := by field_simp
    rw [hmul, Real.cos_pi]
    norm_num
  · intro t ht0 htk
    rw [hev t]
    obtain ⟨hc_pos, hc_le⟩ := one_sub_cos_pi_div_bounds hd
    have hu1 : 1 - (1 - Real.cos (Real.pi / (d : ℝ))) * t ≤ 1 := by
      have hmul : 0 ≤ (1 - Real.cos (Real.pi / (d : ℝ))) * t := mul_nonneg hc_pos.le ht0
      linarith
    have hu_lo : -1 ≤ 1 - (1 - Real.cos (Real.pi / (d : ℝ))) * t := by
      have hmul : (1 - Real.cos (Real.pi / (d : ℝ))) * t ≤
          (Real.pi ^ 2 / (2 * (d : ℝ) ^ 2)) * (4 * (d : ℝ) ^ 2 / Real.pi ^ 2) :=
        mul_le_mul hc_le htk ht0 (by positivity)
      have htwo : (Real.pi ^ 2 / (2 * (d : ℝ) ^ 2)) * (4 * (d : ℝ) ^ 2 / Real.pi ^ 2) = 2 := by
        have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp
        norm_num
      linarith
    have hbnd := abs_le.mp (chebPoly_abs_eval_le_one d hu_lo hu1)
    constructor <;> linarith

-- Helper to flip `x₀` coordinates (`x₀ ⊕ z`).
private def shiftInput {n : Nat} (x₀ z : Assignment n) : Assignment n :=
  fun i => if x₀ i then !z i else z i

private theorem shiftInput_zero {n : Nat} (x₀ : Assignment n) :
    shiftInput x₀ (fun _ => false) = x₀ := funext fun i => by
  cases hx : x₀ i <;> simp [shiftInput, hx]

private theorem shiftInput_flipBlock {n : Nat} (x₀ : Assignment n) (B : Finset (Fin n)) :
    shiftInput x₀ (flipBlock (fun _ => false) B) = flipBlock x₀ B := funext fun i => by
  by_cases hi : i ∈ B
  · cases x₀ i <;> simp [shiftInput, flipBlock, hi]
  · cases x₀ i <;> simp [shiftInput, flipBlock, hi]

-- Zero-degree bounded approximator forces zero fractional block sensitivity.
private theorem fbsPartial_eq_zero_of_approxDegLe_zero {n : Nat} {f : PartialBoolFn n}
    {ε : ℝ} (_hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (h0 : ApproxDegLePartial f ε 0) :
    fbsPartial f = 0 := by
  obtain ⟨p, hp, _, hpf⟩ := h0
  obtain ⟨c, hc_deg, hrep⟩ := hp
  have hp_const : ∀ x y : Assignment n, p x = p y := fun x y => by
    have hsingle : ∀ z : Assignment n, p z = c ∅ := fun z => by
      calc p z = ∑ S : Finset (Fin n), c S * mono ℝ S z := hrep z
        _ = c ∅ * mono ℝ ∅ z := by
          refine Finset.sum_eq_single (∅ : Finset (Fin n)) (fun S _ hne => ?_)
            (fun hm => absurd (Finset.mem_univ _) hm)
          have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
          simp [hc_deg S hpos]
        _ = c ∅ := by simp [mono]
    rw [hsingle x, hsingle y]
  have hconst_dom : ∀ x y : Assignment n, f.Dom x → f.Dom y → f.val x = f.val y := by
    intro x y hx hy
    by_contra hne
    have hpx := abs_le.mp (hpf x hx)
    have hpy := abs_le.mp (hpf y hy)
    have hpeq := hp_const x y
    cases hfx : f.val x <;> cases hfy : f.val y <;> simp_all <;> linarith
  have hno_sens : ∀ x B, ¬ SensitiveBlock f x B := fun x B hS =>
    hS.2.2 (hconst_dom _ _ hS.2.1 hS.1)
  have hfbs0 : ∀ x, fbsAt f x = 0 := fun x => by
    refine le_antisymm ?_ (fbsAt_nonneg f x)
    have hne : ({ M : ℝ | ∃ w, IsFbsFeasible f x w ∧ M = ∑ B, w B }).Nonempty :=
      ⟨0, fun _ => 0, isFbsFeasible_zero f x, by simp⟩
    refine csSup_le hne ?_
    rintro M ⟨w, hw, rfl⟩
    have hz : ∑ B : Finset (Fin n), w B = 0 := Finset.sum_eq_zero fun B _ => hw.2.1 B (hno_sens x B)
    linarith
  unfold fbsPartial
  by_cases hne : ({ M : ℝ | ∃ x, f.Dom x ∧ M = fbsAt f x }).Nonempty
  · refine le_antisymm (csSup_le hne ?_) ?_
    · rintro M ⟨x, _, rfl⟩; linarith [hfbs0 x]
    · obtain ⟨M, x, hx, rfl⟩ := hne
      rw [← hfbs0 x]
      exact le_csSup ⟨0, by rintro M' ⟨y, _, rfl⟩; exact (hfbs0 y).le⟩ ⟨x, hx, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

private theorem toList_map_sum {β γ : Type*} [AddCommMonoid γ] (t : Finset β) (f : β → γ) :
    (t.toList.map f).sum = ∑ i ∈ t, f i := by
  have h1 : ∑ i ∈ t, f i = (t.val.map f).sum := rfl
  have h2 : (t.toList.map f).sum = (Multiset.ofList (t.toList.map f)).sum := by simp
  rw [h1, h2]
  congr 1
  rw [← Multiset.map_coe, Finset.coe_toList]

private theorem idxOf_cons_ne' {α : Type*} [BEq α] [LawfulBEq α] (l : List α) {a b : α}
    (h : a ≠ b) : (a :: l).idxOf b = l.idxOf b + 1 := by
  rw [List.idxOf_cons]
  have hbeq : ¬ ((a == b) = true) := fun hb => h (beq_iff_eq.mp hb)
  simp [hbeq]

-- Prefix sum of integer block multiplicities strictly before block `B` in `blks` on bit `i`.
private def blkPrefix {n : Nat} (mBlk : Finset (Fin n) → Nat) (i : Fin n)
    (B : Finset (Fin n)) : List (Finset (Fin n)) → Nat
  | [] => 0
  | B' :: rest =>
      if B' = B then 0
      else (if i ∈ B' then mBlk B' else 0) + blkPrefix mBlk i B rest

private theorem blkPrefix_add_le {n : Nat} (mBlk : Finset (Fin n) → Nat) (i : Fin n)
    (B : Finset (Fin n)) :
    ∀ L : List (Finset (Fin n)), L.Nodup → B ∈ L → i ∈ B →
      blkPrefix mBlk i B L + mBlk B ≤ (L.map fun B' => if i ∈ B' then mBlk B' else 0).sum
  | [], _, hmem, _ => by cases hmem
  | B' :: rest, hnd, hmem, hi => by
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hB'_nmem : B' ∉ rest := (List.nodup_cons.mp hnd).1
      simp only [blkPrefix, List.map_cons, List.sum_cons]
      by_cases hEq : B' = B
      · subst hEq
        simp only [↓reduceIte, hi, zero_add]
        omega
      · simp only [hEq, ↓reduceIte]
        have hB_rest : B ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hEq)
        have ih := blkPrefix_add_le mBlk i B rest hnd_rest hB_rest hi
        omega

private theorem blkPrefix_lt_of_before {n : Nat} (mBlk : Finset (Fin n) → Nat) (i : Fin n)
    (B₁ B₂ : Finset (Fin n)) :
    ∀ L : List (Finset (Fin n)), L.Nodup → B₁ ∈ L → B₂ ∈ L → B₁ ≠ B₂ → i ∈ B₁ →
      L.idxOf B₁ < L.idxOf B₂ →
      blkPrefix mBlk i B₁ L + mBlk B₁ ≤ blkPrefix mBlk i B₂ L
  | [], _, h1, _, _, _, _ => by cases h1
  | B' :: rest, hnd, h1, h2, hne, hi1, hidx => by
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      simp only [blkPrefix]
      by_cases hB1 : B' = B₁
      · subst hB1
        have hB2_ne : B' ≠ B₂ := hne
        simp only [↓reduceIte, hB2_ne, hi1, zero_add]
        omega
      · have hB1_rest : B₁ ∈ rest := (List.mem_cons.mp h1).resolve_left (Ne.symm hB1)
        by_cases hB2 : B' = B₂
        · subst hB2
          simp only [List.idxOf_cons_self] at hidx
          have hidx1 : rest.idxOf B₁ < rest.length := List.idxOf_lt_length_iff.mpr hB1_rest
          rw [idxOf_cons_ne' rest hB1] at hidx
          omega
        · have hB2_rest : B₂ ∈ rest := (List.mem_cons.mp h2).resolve_left (Ne.symm hB2)
          simp only [hB1, ↓reduceIte, hB2]
          rw [idxOf_cons_ne' rest hB1, idxOf_cons_ne' rest hB2] at hidx
          have ih := blkPrefix_lt_of_before mBlk i B₁ B₂ rest hnd_rest hB1_rest hB2_rest hne hi1
            (by omega)
          omega

-- Core quantitative bound on `k = m^2` copies for any fixed sensitive weight scheme `w`.
private theorem lemma28_fixed_scheme {n d : Nat} {f : PartialBoolFn n} {ε : ℝ}
    (_hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (hd : 0 < d) (hap : ApproxDegLePartial f ε d)
    {x₀ : Assignment n} (hx₀ : f.Dom x₀)
    {w : Finset (Fin n) → ℝ} (hw : IsFbsFeasible f x₀ w) :
    (2 / Real.pi) * Real.sqrt ((1 - 2 * ε) * ∑ B : Finset (Fin n), w B) ≤ (d : ℝ) := by
  classical
  -- Step 1: Normalize to `g` with `g.Dom 0^n` and `g.val 0^n = false`.
  let g : PartialBoolFn n :=
    { Dom := fun z => f.Dom (shiftInput x₀ z)
      val := fun z => if f.val x₀ then !(f.val (shiftInput x₀ z)) else f.val (shiftInput x₀ z) }
  have hg_dom0 : g.Dom (fun _ => false) := by simpa [g, shiftInput_zero] using hx₀
  have hg_val0 : g.val (fun _ => false) = false := by
    simp only [g, shiftInput_zero]
    cases f.val x₀ <;> rfl
  obtain ⟨p, hp_deg, hp_bnd, hpf⟩ := hap
  let pNorm : Assignment n → ℝ := fun z =>
    if f.val x₀ then 1 - p (shiftInput x₀ z) else p (shiftInput x₀ z)
  have hpNorm_deg : DegLe ℝ pNorm d := by
    have hshift : DegLe ℝ (fun z => p (shiftInput x₀ z)) d := by
      refine hp_deg.comp (shiftInput x₀) fun j => ?_
      cases hx₀j : x₀ j
      · exact (degLe_bit j).congr (fun z => by simp [shiftInput, hx₀j])
      · exact (degLe_not_bit j).congr (fun z => by simp [shiftInput, hx₀j])
    cases hfx₀ : f.val x₀
    · exact hshift.congr (fun z => by simp [pNorm, hfx₀])
    · exact (((degLe_const (1 : ℝ)).mono_deg (Nat.zero_le d)).sub hshift).congr
        (fun z => by simp [pNorm, hfx₀])
  have hpNorm_bnd : ∀ z : Assignment n, 0 ≤ pNorm z ∧ pNorm z ≤ 1 := fun z => by
    have hz := hp_bnd (shiftInput x₀ z)
    cases hfx₀ : f.val x₀
    · simpa [pNorm, hfx₀] using hz
    · simp only [pNorm, hfx₀, ↓reduceIte]; constructor <;> linarith
  have hpNorm_err : ∀ z : Assignment n, g.Dom z → |pNorm z - bitVal ℝ (g.val z)| ≤ ε := by
    intro z hz
    have hperr := hpf (shiftInput x₀ z) hz
    cases hfx₀ : f.val x₀
    · simpa [pNorm, g, hfx₀] using hperr
    · cases hfz : f.val (shiftInput x₀ z)
      · simp only [pNorm, g, hfx₀, hfz, ↓reduceIte, Bool.not_false, bitVal] at hperr ⊢
        rw [abs_sub_comm] at hperr
        simpa [sub_sub_cancel] using hperr
      · simp only [pNorm, g, hfx₀, hfz, ↓reduceIte, Bool.not_true, bitVal] at hperr ⊢
        rw [abs_sub_comm] at hperr
        simpa using hperr
  obtain ⟨c, hc_deg, hcrep⟩ := hpNorm_deg
  have hml_bool : ∀ z : Assignment n,
      0 ≤ mlEval c (fun i => bitVal ℝ (z i)) ∧ mlEval c (fun i => bitVal ℝ (z i)) ≤ 1 := fun z => by
    rw [mlEval_bitVal, ← hcrep z]
    exact hpNorm_bnd z
  -- Step 2: Contradictory polynomial bound over `k = m^2` (`m ≥ 1`).
  by_contra hgt
  push Not at hgt
  let W : ℝ := ∑ B : Finset (Fin n), w B
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun B _ => hw.1 B
  have h12ε : 0 < 1 - 2 * ε := by linarith
  have hA_pos : 0 < (1 - 2 * ε) * W - (d : ℝ) ^ 2 * Real.pi ^ 2 / 4 := by
    have hsq : ((d : ℝ)) ^ 2 < ((2 / Real.pi) * Real.sqrt ((1 - 2 * ε) * W)) ^ 2 :=
      pow_lt_pow_left₀ hgt (Nat.cast_nonneg d) (by norm_num)
    have hsq_eval : ((2 / Real.pi) * Real.sqrt ((1 - 2 * ε) * W)) ^ 2 =
        (4 / Real.pi ^ 2) * ((1 - 2 * ε) * W) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg h12ε.le hW0)]
      ring
    rw [hsq_eval] at hsq
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hmul := mul_lt_mul_of_pos_right hsq hpi2
    have hcancel : (4 / Real.pi ^ 2) * ((1 - 2 * ε) * W) * Real.pi ^ 2 =
        4 * ((1 - 2 * ε) * W) := by field_simp
    rw [hcancel] at hmul
    linarith
  let A : ℝ := (1 - 2 * ε) * W - (d : ℝ) ^ 2 * Real.pi ^ 2 / 4
  let B_coef : ℝ := 2 * (d : ℝ) ^ 2 * Real.pi
  let C_coef : ℝ := 4 * (d : ℝ) ^ 2 + (1 - 2 * ε) * ((2 ^ n : Nat) : ℝ)
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((B_coef + C_coef) / A + 1)
  have hm_ge1 : 1 ≤ m := by
    have hBC0 : 0 ≤ B_coef + C_coef := by positivity
    have hpos_rhs : (1 : ℝ) ≤ (B_coef + C_coef) / A + 1 :=
      le_add_of_nonneg_left (div_nonneg hBC0 hA_pos.le)
    have hpos_m : (0 : ℝ) < m := by linarith
    exact Nat.pos_of_ne_zero fun hm0 => by subst hm0; simp at hpos_m
  let k : Nat := m ^ 2
  have hk_pos : 0 < k := Nat.pow_pos hm_ge1
  have hk_cast : (k : ℝ) = (m : ℝ) ^ 2 := by simp [k]
  have hsqrt_k : Real.sqrt (k : ℝ) = (m : ℝ) := by
    rw [hk_cast, Real.sqrt_sq (Nat.cast_nonneg m)]
  -- Step 3: Build integer block counts `mBlk B = ⌊k * w B⌋` and pack into `Fin n × Fin k`.
  let mBlk : Finset (Fin n) → Nat := fun B => Nat.floor ((k : ℝ) * w B)
  let allBlks : List (Finset (Fin n)) := (Finset.univ : Finset (Finset (Fin n))).toList
  have hall_nd : allBlks.Nodup := Finset.nodup_toList _
  have hmBlk_zero : ∀ B, ¬ SensitiveBlock f x₀ B → mBlk B = 0 := fun B hB => by
    simp [mBlk, hw.2.1 B hB]
  have hmBlk_sum_le : ∀ i : Fin n,
      (allBlks.map fun B' => if i ∈ B' then mBlk B' else 0).sum ≤ k := fun i => by
    have hreal : ((allBlks.map fun B' => if i ∈ B' then mBlk B' else 0).sum : ℝ) ≤ (k : ℝ) := by
      calc ((allBlks.map fun B' => if i ∈ B' then mBlk B' else 0).sum : ℝ)
          = ∑ B' : Finset (Fin n), if i ∈ B' then (mBlk B' : ℝ) else 0 := by
            rw [toList_map_sum, Nat.cast_sum]
            refine Finset.sum_congr rfl fun B' _ => ?_
            split_ifs <;> simp
        _ ≤ ∑ B' : Finset (Fin n), if i ∈ B' then (k : ℝ) * w B' else 0 := by
            refine Finset.sum_le_sum fun B' _ => ?_
            split_ifs
            · exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (hw.1 B'))
            · exact le_rfl
        _ = (k : ℝ) * ∑ B' : Finset (Fin n), if i ∈ B' then w B' else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B' _ => by split_ifs <;> ring
        _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left (hw.2.2 i) (Nat.cast_nonneg k)
        _ = (k : ℝ) := mul_one _
    exact_mod_cast hreal
  -- Total number of packed disjoint blocks `N = ∑ B, mBlk B`.
  let packItems : List (Finset (Fin n) × Nat) :=
    allBlks.flatMap fun B => (List.range (mBlk B)).map fun t => (B, t)
  have hpack_nd : packItems.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun B _ => ?_, ?_⟩
    · exact List.nodup_range.map (fun _ _ h => (Prod.mk.injEq ..).mp h |>.2)
    · exact hall_nd.imp fun {B₁ B₂} hne => by
        intro x hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
        obtain ⟨_, _, hEq⟩ := List.mem_map.mp hx₂
        exact hne ((Prod.mk.injEq ..).mp hEq).1.symm
  let N : Nat := packItems.length
  let U : Fin N → Finset (Fin (n * k)) := fun idx =>
    let item := packItems[idx.1]
    Finset.univ.filter fun p : Fin (n * k) =>
      let ik := finProdFinEquiv.symm p
      ik.1 ∈ item.1 ∧ ik.2.1 = blkPrefix mBlk ik.1 item.1 allBlks + item.2
  have hU_disj : BlocksDisjoint U := by
    intro a b hab
    refine Finset.disjoint_left.mpr fun p hpa hpb => ?_
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hpa hpb
    let ik := finProdFinEquiv.symm p
    have ha_mem : packItems[a.1] ∈ packItems := List.getElem_mem a.isLt
    have hb_mem : packItems[b.1] ∈ packItems := List.getElem_mem b.isLt
    obtain ⟨B₁, hB1_mem, ha_r⟩ := List.mem_flatMap.mp ha_mem
    obtain ⟨t₁, ht1, hEq1⟩ := List.mem_map.mp ha_r
    obtain ⟨B₂, hB2_mem, hb_r⟩ := List.mem_flatMap.mp hb_mem
    obtain ⟨t₂, ht2, hEq2⟩ := List.mem_map.mp hb_r
    have ht1' : t₁ < mBlk B₁ := List.mem_range.mp ht1
    have ht2' : t₂ < mBlk B₂ := List.mem_range.mp ht2
    have h1' : packItems[a.1] = (B₁, t₁) := hEq1.symm
    have h2' : packItems[b.1] = (B₂, t₂) := hEq2.symm
    have heq_pos : blkPrefix mBlk ik.1 B₁ allBlks + t₁ =
        blkPrefix mBlk ik.1 B₂ allBlks + t₂ := by
      have h := hpa.2.symm.trans hpb.2
      rw [h1', h2'] at h
      exact h
    have hpa1 : ik.1 ∈ B₁ := by
      have h := hpa.1; rw [h1'] at h; exact h
    have hpb1 : ik.1 ∈ B₂ := by
      have h := hpb.1; rw [h2'] at h; exact h
    have hB_eq : B₁ = B₂ := by
      rcases lt_trichotomy (allBlks.idxOf B₁) (allBlks.idxOf B₂) with hlt | heq | hgt'
      · have hne : B₁ ≠ B₂ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
        have hltp := blkPrefix_lt_of_before mBlk ik.1 B₁ B₂ allBlks hall_nd hB1_mem hB2_mem
          hne hpa1 hlt
        omega
      · have hi1 : allBlks.idxOf B₁ < allBlks.length := List.idxOf_lt_length_iff.mpr hB1_mem
        have hi2 : allBlks.idxOf B₂ < allBlks.length := List.idxOf_lt_length_iff.mpr hB2_mem
        have hg1 : allBlks[allBlks.idxOf B₁] = B₁ := List.getElem_idxOf hi1
        have hg2 : allBlks[allBlks.idxOf B₂] = B₂ := List.getElem_idxOf hi2
        have hs1 : allBlks[allBlks.idxOf B₁]? = some B₁ := by simp [List.getElem?_eq_getElem hi1, hg1]
        have hs2 : allBlks[allBlks.idxOf B₂]? = some B₂ := by simp [List.getElem?_eq_getElem hi2, hg2]
        rw [heq, hs2] at hs1
        exact (Option.some.inj hs1).symm
      · have hne : B₂ ≠ B₁ := fun h => by subst h; exact Nat.lt_irrefl _ hgt'
        have hltp := blkPrefix_lt_of_before mBlk ik.1 B₂ B₁ allBlks hall_nd hB2_mem hB1_mem
          hne hpb1 hgt'
        omega
    subst hB_eq
    have ht_eq : t₁ = t₂ := by omega
    have hitem_eq : packItems[a.1] = packItems[b.1] := by rw [h1', h2', ht_eq]
    have hab_nat : a.1 = b.1 := (List.Nodup.getElem_inj_iff hpack_nd).mp hitem_eq
    exact hab (Fin.ext hab_nat)
  -- Step 4: Compose `mlEval c` with `chebPrORPoly d_q` over `k` copies per coordinate.
  let d_q : Nat := Nat.ceil (Real.pi * Real.sqrt (k : ℝ) / 2) + 1
  have hdq_pos : 0 < d_q := Nat.succ_pos _
  have hdq_sq : (k : ℝ) ≤ 4 * (d_q : ℝ) ^ 2 / Real.pi ^ 2 := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hle_ceil : Real.pi * Real.sqrt (k : ℝ) / 2 ≤ (d_q : ℝ) := by
      have hc := Nat.le_ceil (Real.pi * Real.sqrt (k : ℝ) / 2)
      have h1 : (Nat.ceil (Real.pi * Real.sqrt (k : ℝ) / 2) : ℝ) ≤ (d_q : ℝ) := by
        exact_mod_cast Nat.le_succ _
      exact hc.trans h1
    have hmul : Real.pi * Real.sqrt (k : ℝ) ≤ 2 * (d_q : ℝ) := by linarith
    have hsq : (Real.pi * Real.sqrt (k : ℝ)) ^ 2 ≤ (2 * (d_q : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hpi_pos.le (Real.sqrt_nonneg _)) hmul 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)] at hsq
    rw [le_div_iff₀ (sq_pos_of_pos hpi_pos)]
    linarith
  obtain ⟨hr0, hr1, hrbnd⟩ := chebPrORPoly_spec hdq_pos
  let qCopy : Assignment k → ℝ := fun v =>
    (chebPrORPoly d_q).eval (∑ j : Fin k, bitVal ℝ (v j))
  have hqCopy_bnd : ∀ v : Assignment k, 0 ≤ qCopy v ∧ qCopy v ≤ 1 := fun v => by
    refine hrbnd _ (Finset.sum_nonneg fun j _ => by cases v j <;> simp) ?_
    calc (∑ j : Fin k, bitVal ℝ (v j))
        ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => by cases v j <;> simp
      _ = (k : ℝ) := by simp
      _ ≤ 4 * (d_q : ℝ) ^ 2 / Real.pi ^ 2 := hdq_sq
  have hqCopy_deg : DegLe ℝ qCopy d_q := by
    have hlin : DegLe ℝ (fun v : Assignment k => ∑ j : Fin k, bitVal ℝ (v j)) 1 :=
      DegLe.sum Finset.univ fun j _ => degLe_bit j
    simpa [qCopy, mul_one] using degLe_eval_poly (chebPrORPoly d_q) (chebPrORPoly_natDegree_le d_q) hlin
  let P : Assignment (n * k) → ℝ := fun y =>
    mlEval c fun i : Fin n => qCopy (fun j : Fin k => y (finProdFinEquiv (i, j)))
  have hP_deg : DegLe ℝ P (d * d_q) := by
    have hterm : ∀ S : Finset (Fin n),
        DegLe ℝ (fun y : Assignment (n * k) =>
          c S * ∏ i ∈ S, qCopy (fun j : Fin k => y (finProdFinEquiv (i, j)))) (d * d_q) := by
      intro S
      by_cases hS : d < S.card
      · exact (degLe_zero_fun (d * d_q)).congr (fun y => by simp [hc_deg S hS])
      have hS_le : S.card ≤ d := Nat.le_of_not_lt hS
      have hcoord : ∀ i ∈ S,
          DegLe ℝ (fun y : Assignment (n * k) =>
            qCopy (fun j : Fin k => y (finProdFinEquiv (i, j)))) d_q := by
        intro i _
        obtain ⟨cq, hcq_deg, hcq_rep⟩ := hqCopy_deg
        have hm_deg : ∀ T : Finset (Fin k),
            DegLe ℝ (fun y : Assignment (n * k) =>
              cq T * mono ℝ T (fun j => y (finProdFinEquiv (i, j)))) d_q := by
          intro T
          by_cases hT : d_q < T.card
          · exact (degLe_zero_fun d_q).congr (fun y => by simp [hcq_deg T hT])
          have hT_le : T.card ≤ d_q := Nat.le_of_not_lt hT
          have hmon : DegLe ℝ (fun y : Assignment (n * k) =>
              mono ℝ T (fun j => y (finProdFinEquiv (i, j)))) (∑ _j ∈ T, 1) :=
            DegLe.prod T fun j _ => degLe_bit (finProdFinEquiv (i, j))
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at hmon
          exact (hmon.const_mul (cq T)).mono_deg hT_le
        exact (DegLe.sum Finset.univ fun T _ => hm_deg T).congr (fun y => hcq_rep _)
      have hprod := DegLe.prod S hcoord
      simp only [Finset.sum_const, smul_eq_mul] at hprod
      exact (hprod.const_mul (c S)).mono_deg (Nat.mul_le_mul_right d_q hS_le)
    exact (DegLe.sum Finset.univ fun S _ => hterm S).congr (fun y => rfl)
  have hP_bnd : ∀ y : Assignment (n * k), 0 ≤ P y ∧ P y ≤ 1 := fun y =>
    mlEval_mem_Icc_of_bool_mem_Icc c hml_bool fun i => hqCopy_bnd _
  -- Step 5: Evaluate `P` at `0` and at every packed block `flipBlock 0 (U idx)`.
  let z0 : Assignment (n * k) := fun _ => false
  have hP0 : P z0 ≤ ε := by
    have hq0 : qCopy (fun _ : Fin k => false) = 0 := by
      simp only [qCopy, bitVal, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, hr0]
    have hpeq : P z0 = pNorm (fun _ => false) := by
      have harg : (fun i : Fin n => qCopy (fun j : Fin k => z0 (finProdFinEquiv (i, j)))) =
          fun _ => bitVal ℝ false := funext fun _ => by simpa [z0] using hq0
      dsimp only [P]
      rw [harg, mlEval_bitVal, ← hcrep (fun _ => false)]
    have h0err := hpNorm_err (fun _ => false) hg_dom0
    rw [hg_val0, bitVal] at h0err
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h0err
    rw [hpeq]
    linarith [(abs_le.mp h0err).2]
  have hPU : ∀ idx : Fin N, 1 - ε ≤ P (flipBlock z0 (U idx)) := by
    intro idx
    have hidx_mem : packItems[idx.1] ∈ packItems := List.getElem_mem idx.isLt
    obtain ⟨B, hB_mem, hBr⟩ := List.mem_flatMap.mp hidx_mem
    obtain ⟨t, ht, hEq⟩ := List.mem_map.mp hBr
    have ht_lt : t < mBlk B := List.mem_range.mp ht
    have hm_pos : 0 < mBlk B := Nat.zero_lt_of_lt ht_lt
    have hSB : SensitiveBlock f x₀ B := by
      by_contra hns
      have hm0 := hmBlk_zero B hns
      omega
    have hsum_copy : ∀ i : Fin n,
        (∑ j : Fin k, bitVal ℝ (flipBlock z0 (U idx) (finProdFinEquiv (i, j)))) =
          if i ∈ B then 1 else 0 := fun i => by
      by_cases hi : i ∈ B
      · have hslot_lt : blkPrefix mBlk i B allBlks + t < k := by
          have hle := blkPrefix_add_le mBlk i B allBlks hall_nd hB_mem hi
          have hsum := hmBlk_sum_le i
          omega
        let j₀ : Fin k := ⟨blkPrefix mBlk i B allBlks + t, hslot_lt⟩
        simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single j₀]
        · have hj₀_in : finProdFinEquiv (i, j₀) ∈ U idx := by
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
              ← hEq]
            exact ⟨hi, rfl⟩
          simp [flipBlock_of_mem hj₀_in, z0]
        · intro j _ hne
          have hj_notin : finProdFinEquiv (i, j) ∉ U idx := by
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
              ← hEq, not_and]
            intro _ hval
            exact hne (Fin.ext (by simpa [j₀] using hval))
          simp [flipBlock_of_not_mem hj_notin, z0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj_notin : finProdFinEquiv (i, j) ∉ U idx := by
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
            ← hEq, not_and]
          intro hin
          exact absurd hin hi
        simp [flipBlock_of_not_mem hj_notin, z0]
    have hq_val : ∀ i : Fin n,
        qCopy (fun j : Fin k => flipBlock z0 (U idx) (finProdFinEquiv (i, j))) =
          bitVal ℝ (flipBlock (fun _ => false) B i) := fun i => by
      dsimp only [qCopy]
      rw [hsum_copy i]
      by_cases hi : i ∈ B
      · simp [hi, hr1, flipBlock_of_mem hi]
      · simp [hi, hr0, flipBlock_of_not_mem hi]
    have hP_eq : P (flipBlock z0 (U idx)) = pNorm (flipBlock (fun _ => false) B) := by
      dsimp only [P]
      simp_rw [hq_val]
      rw [hcrep (flipBlock (fun _ => false) B)]
      rfl
    have hg_domB : g.Dom (flipBlock (fun _ => false) B) := by
      simpa only [g, shiftInput_flipBlock] using hSB.2.1
    have hg_valB : g.val (flipBlock (fun _ => false) B) = true := by
      simp only [g, shiftInput_flipBlock]
      cases hx : f.val x₀ <;> cases hB : f.val (flipBlock x₀ B) <;>
        have hne := hSB.2.2 <;> simp_all
    have hBerr := hpNorm_err (flipBlock (fun _ => false) B) hg_domB
    rw [hg_valB, bitVal] at hBerr
    simp only [↓reduceIte] at hBerr
    rw [hP_eq]
    linarith [(abs_le.mp hBerr).1]
  -- Step 6: Apply Block Markov (`abs_sum_block_diff_le`) and close the quadratic contradiction.
  have hMarkov := abs_sum_block_diff_le hP_deg (by norm_num : (0 : ℝ) < 1) hP_bnd z0 hU_disj
  have hsum_diff : (N : ℝ) * (1 - 2 * ε) ≤ ∑ idx : Fin N, (P (flipBlock z0 (U idx)) - P z0) := by
    calc (N : ℝ) * (1 - 2 * ε)
        = ∑ _idx : Fin N, (1 - 2 * ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ idx : Fin N, (P (flipBlock z0 (U idx)) - P z0) := by
          refine Finset.sum_le_sum fun idx _ => ?_
          linarith [hPU idx, hP0]
  have hN_le_deg : (N : ℝ) * (1 - 2 * ε) ≤ ((d : ℝ) * (d_q : ℝ)) ^ 2 := by
    have h1 := hsum_diff.trans (le_abs_self _)
    have h2 : (∑ idx : Fin N, (P (flipBlock z0 (U idx)) - P z0)) ≤
        |∑ idx : Fin N, (P (flipBlock z0 (U idx)) - P z0)| := le_abs_self _
    have h3 : (N : ℝ) * (1 - 2 * ε) ≤ ((d * d_q : Nat) : ℝ) ^ 2 * (1 - 0) :=
      hsum_diff.trans (h2.trans hMarkov)
    simpa [Nat.cast_mul] using h3
  have hN_ge : (k : ℝ) * W - ((2 ^ n : Nat) : ℝ) ≤ (N : ℝ) := by
    have hlen : N = ∑ B : Finset (Fin n), mBlk B := by
      dsimp only [N, packItems]
      rw [List.length_flatMap]
      have hmap_len : (allBlks.map fun B => ((List.range (mBlk B)).map fun t => (B, t)).length) =
          allBlks.map mBlk := by
        simp [List.length_map, List.length_range]
      rw [hmap_len]
      exact toList_map_sum (Finset.univ : Finset (Finset (Fin n))) mBlk
    rw [hlen, Nat.cast_sum]
    have hfloor : ∀ B : Finset (Fin n), (k : ℝ) * w B - 1 < (mBlk B : ℝ) := fun B => by
      simpa [mBlk] using Nat.sub_one_lt_floor ((k : ℝ) * w B)
    have hsum_fl : (∑ B : Finset (Fin n), ((k : ℝ) * w B - 1)) ≤ ∑ B : Finset (Fin n), (mBlk B : ℝ) :=
      Finset.sum_le_sum fun B _ => (hfloor B).le
    have hcard : (∑ _B : Finset (Fin n), (1 : ℝ)) = ((2 ^ n : Nat) : ℝ) := by
      simp [Fintype.card_fin]
    have hmulW : (∑ B : Finset (Fin n), (k : ℝ) * w B) = (k : ℝ) * W := by
      rw [← Finset.mul_sum]
    rw [Finset.sum_sub_distrib, hmulW, hcard] at hsum_fl
    exact hsum_fl
  have hdq_ub : (d_q : ℝ) ≤ Real.pi * Real.sqrt (k : ℝ) / 2 + 2 := by
    have hceil : (Nat.ceil (Real.pi * Real.sqrt (k : ℝ) / 2) : ℝ) <
        Real.pi * Real.sqrt (k : ℝ) / 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdqc : (d_q : ℝ) = (Nat.ceil (Real.pi * Real.sqrt (k : ℝ) / 2) : ℝ) + 1 := by
      simp [d_q]
    linarith
  have hd_pos : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hprod_le : (d : ℝ) * (d_q : ℝ) ≤ (d : ℝ) * (Real.pi / 2) * (m : ℝ) + 2 * (d : ℝ) := by
    calc (d : ℝ) * (d_q : ℝ)
        ≤ (d : ℝ) * (Real.pi * Real.sqrt (k : ℝ) / 2 + 2) :=
          mul_le_mul_of_nonneg_left hdq_ub hd_pos
      _ = (d : ℝ) * (Real.pi / 2) * (m : ℝ) + 2 * (d : ℝ) := by rw [hsqrt_k]; ring
  have hsq_rhs : ((d : ℝ) * (d_q : ℝ)) ^ 2 ≤
      ((d : ℝ) * (Real.pi / 2) * (m : ℝ) + 2 * (d : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hd_pos (Nat.cast_nonneg _)) hprod_le 2
  have hquad : A * (m : ℝ) ^ 2 ≤ B_coef * (m : ℝ) + C_coef := by
    have h1 : ((k : ℝ) * W - ((2 ^ n : Nat) : ℝ)) * (1 - 2 * ε) ≤ (N : ℝ) * (1 - 2 * ε) :=
      mul_le_mul_of_nonneg_right hN_ge h12ε.le
    have h2 : ((k : ℝ) * W - ((2 ^ n : Nat) : ℝ)) * (1 - 2 * ε) ≤
        ((d : ℝ) * (Real.pi / 2) * (m : ℝ) + 2 * (d : ℝ)) ^ 2 :=
      h1.trans (hN_le_deg.trans hsq_rhs)
    rw [hk_cast] at h2
    dsimp only [A, B_coef, C_coef]
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
  have hBC_lin : B_coef * (m : ℝ) + C_coef ≤ (B_coef + C_coef) * (m : ℝ) := by
    have hC0 : 0 ≤ C_coef := by positivity
    nlinarith
  have hAm_le : A * (m : ℝ) ≤ B_coef + C_coef := by
    have hmul := hquad.trans hBC_lin
    have heq : A * (m : ℝ) ^ 2 = (A * (m : ℝ)) * (m : ℝ) := by ring
    rw [heq] at hmul
    exact le_of_mul_le_mul_right hmul hm_pos
  have hm_lt : (m : ℝ) ≤ (B_coef + C_coef) / A :=
    (le_div_iff₀ hA_pos).mpr (by dsimp only [A] at hAm_le; linarith)
  linarith

/-- **ABDK21 `Lemma 28` (`abdk21_lemma28`):**
For every partial Boolean function `f : PartialBoolFn n` and error `0 ≤ ε < 1/2`, if
`ApproxDegLePartial f ε d`, then `(2 / π) * √((1 - 2 * ε) * fbsPartial f) ≤ d`. -/
theorem abdk21_lemma28 {n d : Nat} (f : PartialBoolFn n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (hap : ApproxDegLePartial f ε d) :
    (2 / Real.pi) * Real.sqrt ((1 - 2 * ε) * fbsPartial f) ≤ (d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [fbsPartial_eq_zero_of_approxDegLe_zero hε0 hε hap]
    simp
  · by_cases hdom : ∃ x : Assignment n, f.Dom x
    · have h12ε : 0 < 1 - 2 * ε := by linarith
      have hne_fbs : ({ M : ℝ | ∃ x : Assignment n, f.Dom x ∧ M = fbsAt f x }).Nonempty := by
        obtain ⟨x, hx⟩ := hdom
        exact ⟨fbsAt f x, x, hx, rfl⟩
      have hbound_dom : ∀ x : Assignment n, f.Dom x →
          (2 / Real.pi) * Real.sqrt ((1 - 2 * ε) * fbsAt f x) ≤ (d : ℝ) := by
        intro x hx
        by_contra hgt
        push Not at hgt
        have hsq : (d : ℝ) ^ 2 <
            (4 / Real.pi ^ 2) * ((1 - 2 * ε) * fbsAt f x) := by
          have hs := pow_lt_pow_left₀ hgt (Nat.cast_nonneg d) (Nat.succ_ne_zero 1)
          have heq : ((2 / Real.pi) * Real.sqrt ((1 - 2 * ε) * fbsAt f x)) ^ 2 =
              (4 / Real.pi ^ 2) * ((1 - 2 * ε) * fbsAt f x) := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg h12ε.le (fbsAt_nonneg f x))]
            ring
          rwa [heq] at hs
        let target : ℝ := (Real.pi ^ 2 * (d : ℝ) ^ 2) / (4 * (1 - 2 * ε))
        have hlt_fbs : target < fbsAt f x := by
          rw [div_lt_iff₀ (by positivity)]
          have hmul := mul_lt_mul_of_pos_right hsq (sq_pos_of_pos Real.pi_pos)
          have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
          have hcancel : (4 / Real.pi ^ 2) * ((1 - 2 * ε) * fbsAt f x) * Real.pi ^ 2 =
              4 * ((1 - 2 * ε) * fbsAt f x) := by field_simp
          rw [hcancel] at hmul
          linarith
        have hne_w : ({ M : ℝ | ∃ w, IsFbsFeasible f x w ∧ M = ∑ B, w B }).Nonempty :=
          ⟨0, fun _ => 0, isFbsFeasible_zero f x, by simp⟩
        obtain ⟨M, ⟨w, hw, rfl⟩, hM_gt⟩ := exists_lt_of_lt_csSup hne_w hlt_fbs
        have hfix := lemma28_fixed_scheme hε0 hε hd hap hx hw
        have hsq_fix : (4 / Real.pi ^ 2) * ((1 - 2 * ε) * ∑ B, w B) ≤ (d : ℝ) ^ 2 := by
          have hs := pow_le_pow_left₀ (by positivity) hfix 2
          have heq : ((2 / Real.pi) * Real.sqrt ((1 - 2 * ε) * ∑ B, w B)) ^ 2 =
              (4 / Real.pi ^ 2) * ((1 - 2 * ε) * ∑ B, w B) := by
            have hsum0 : 0 ≤ ∑ B : Finset (Fin n), w B := Finset.sum_nonneg fun B _ => hw.1 B
            rw [mul_pow, Real.sq_sqrt (mul_nonneg h12ε.le hsum0)]
            ring
          rwa [heq] at hs
        have htarget_ge : (∑ B, w B) ≤ target := by
          rw [le_div_iff₀ (by positivity)]
          have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
          have hmul := mul_le_mul_of_nonneg_right hsq_fix (sq_nonneg Real.pi)
          have hcancel : (4 / Real.pi ^ 2) * ((1 - 2 * ε) * ∑ B, w B) * Real.pi ^ 2 =
              4 * ((1 - 2 * ε) * ∑ B, w B) := by field_simp
          rw [hcancel] at hmul
          linarith
        linarith
      by_contra hgt
      push Not at hgt
      have hsq : (d : ℝ) ^ 2 < (4 / Real.pi ^ 2) * ((1 - 2 * ε) * fbsPartial f) := by
        have hs := pow_lt_pow_left₀ hgt (Nat.cast_nonneg d) (Nat.succ_ne_zero 1)
        have heq : ((2 / Real.pi) * Real.sqrt ((1 - 2 * ε) * fbsPartial f)) ^ 2 =
            (4 / Real.pi ^ 2) * ((1 - 2 * ε) * fbsPartial f) := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg h12ε.le (fbsPartial_nonneg f))]
          ring
        rwa [heq] at hs
      let target : ℝ := (Real.pi ^ 2 * (d : ℝ) ^ 2) / (4 * (1 - 2 * ε))
      have hlt_part : target < fbsPartial f := by
        rw [div_lt_iff₀ (by positivity)]
        have hmul := mul_lt_mul_of_pos_right hsq (sq_pos_of_pos Real.pi_pos)
        have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hcancel : (4 / Real.pi ^ 2) * ((1 - 2 * ε) * fbsPartial f) * Real.pi ^ 2 =
            4 * ((1 - 2 * ε) * fbsPartial f) := by field_simp
        rw [hcancel] at hmul
        linarith
      obtain ⟨M, ⟨x, hx, rfl⟩, hM_gt⟩ := exists_lt_of_lt_csSup hne_fbs hlt_part
      have hx_bnd := hbound_dom x hx
      have hsq_x : (4 / Real.pi ^ 2) * ((1 - 2 * ε) * fbsAt f x) ≤ (d : ℝ) ^ 2 := by
        have hs := pow_le_pow_left₀ (by positivity) hx_bnd 2
        have heq : ((2 / Real.pi) * Real.sqrt ((1 - 2 * ε) * fbsAt f x)) ^ 2 =
            (4 / Real.pi ^ 2) * ((1 - 2 * ε) * fbsAt f x) := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg h12ε.le (fbsAt_nonneg f x))]
          ring
        rwa [heq] at hs
      have htarget_ge : fbsAt f x ≤ target := by
        rw [le_div_iff₀ (by positivity)]
        have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hmul := mul_le_mul_of_nonneg_right hsq_x (sq_nonneg Real.pi)
        have hcancel : (4 / Real.pi ^ 2) * ((1 - 2 * ε) * fbsAt f x) * Real.pi ^ 2 =
            4 * ((1 - 2 * ε) * fbsAt f x) := by field_simp
        rw [hcancel] at hmul
        linarith
      linarith
    · push Not at hdom
      have hf0 : fbsPartial f = 0 := by
        have hempty : ({ M : ℝ | ∃ x : Assignment n, f.Dom x ∧ M = fbsAt f x }) = ∅ := by
          ext M; simp [hdom]
        rw [fbsPartial, hempty, Real.sSup_empty]
      rw [hf0]
      simp

end ChebyshevLemma28

/-! ## Section 5: `Theorem 29`, `Theorem 30` (`CAdv ≤ 2 Adv²`), & Total `MM₁ ≤ Adv` Bridge -/

section Theorems29And30

/-- **ABDK21 `Theorem 29` (`abdk21_theorem29`):**
For every partial Boolean function `f : PartialBoolFn n` and error `0 ≤ ε < 1/2`, if
`ApproxDegLePartial f ε d`, then `(1 / π) * √((1 - 2 * ε) * cfbsPartial f) ≤ d`, and hence also
`(1 / π) * √((1 - 2 * ε) * CAdvPartial f) ≤ d`. -/
theorem abdk21_theorem29 {n d : Nat} (f : PartialBoolFn n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (hap : ApproxDegLePartial f ε d) :
    (1 / Real.pi) * Real.sqrt ((1 - 2 * ε) * cfbsPartial f) ≤ (d : ℝ) ∧
    (1 / Real.pi) * Real.sqrt ((1 - 2 * ε) * CAdvPartial f) ≤ (d : ℝ) := by
  classical
  have hcfbs_bnd : (1 / Real.pi) * Real.sqrt ((1 - 2 * ε) * cfbsPartial f) ≤ (d : ℝ) := by
    by_cases hdom : ∃ x : Assignment n, f.Dom x
    · obtain ⟨p, hp_deg, hp_bnd, hpf⟩ := hap
      let f' : Assignment n → Bool := fun z => decide (1 / 2 ≤ p z)
      have hf'_comp : IsTotalCompletion f f' := by
        intro x hx
        have herr := abs_le.mp (hpf x hx)
        cases hfx : f.val x
        · simp only [hfx, bitVal, Bool.false_eq_true, ↓reduceIte, sub_zero] at herr
          have hlt : p x < 1 / 2 := by linarith
          dsimp only [f']
          rw [decide_eq_false_iff_not, not_le]
          exact hlt
        · simp only [hfx, bitVal, ↓reduceIte] at herr
          have hge : 1 / 2 ≤ p x := by linarith
          dsimp only [f']
          rw [decide_eq_true_eq]
          exact hge
      let Dfin : Finset (Assignment n) := Finset.univ.filter f.Dom
      have hDne : Dfin.Nonempty := by
        obtain ⟨x, hx⟩ := hdom
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
        Finset.exists_mem_eq_sup' hDne (fun x => fbsAt (totalPartial f') x)
      have hx₀_dom : f.Dom x₀ := (Finset.mem_filter.mp hx₀_mem).2
      let Mmax : ℝ := Dfin.sup' hDne (fun x => fbsAt (totalPartial f') x)
      have hcfbs_le : cfbsPartial f ≤ fbsAt (totalPartial f') x₀ := by
        have hM_le : cfbsPartial f ≤ Mmax :=
          cfbsPartial_le_of_completion f f' hf'_comp (fbsAt_nonneg (totalPartial f') x₀ |>.trans
            (hx₀_max ▸ le_rfl)) fun x hx =>
              Finset.le_sup' (fun y => fbsAt (totalPartial f') y)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        simpa [Mmax, hx₀_max] using hM_le
      -- Normalize `f'` so `(if f' x₀ then !f' z else f' z)` is `false` at `x₀`.
      let flipOut : Bool := f' x₀
      let g' : Assignment n → Bool := fun z => if flipOut then !(f' z) else f' z
      let pS : Assignment n → ℝ := fun z => if flipOut then 1 - p z else p z
      have hpS_deg : DegLe ℝ pS d := by
        cases hfo : flipOut
        · exact hp_deg.congr (fun z => by simp [pS, hfo])
        · exact (((degLe_const (1 : ℝ)).mono_deg (Nat.zero_le d)).sub hp_deg).congr
            (fun z => by simp [pS, hfo])
      have hpS_bnd : ∀ z : Assignment n, 0 ≤ pS z ∧ pS z ≤ 1 := fun z => by
        cases hfo : flipOut
        · simpa [pS, hfo] using hp_bnd z
        · simp only [pS, hfo, ↓reduceIte]; constructor <;> linarith [hp_bnd z]
      have hg'_at_x0 : g' x₀ = false := by
        by_cases hfx : f' x₀ = true <;> simp [g', flipOut, hfx]
      have hpS_at_x0 : pS x₀ ≤ ε := by
        have herr := abs_le.mp (hpf x₀ hx₀_dom)
        have hfeq : f' x₀ = f.val x₀ := hf'_comp x₀ hx₀_dom
        cases hfx : f.val x₀
        · have hfo : flipOut = false := hfeq.trans hfx
          simp only [hfx, bitVal, Bool.false_eq_true, ↓reduceIte, sub_zero] at herr
          simpa [pS, hfo] using herr.2
        · have hfo : flipOut = true := hfeq.trans hfx
          simp only [hfx, bitVal, ↓reduceIte] at herr
          simp only [pS, hfo, ↓reduceIte]; linarith
      have hpS_half : ∀ z : Assignment n, g' z = true → 1 / 2 ≤ pS z := fun z hgz => by
        cases hfo : flipOut
        · have hfz : f' z = true := by simpa [g', hfo] using hgz
          have hge : 1 / 2 ≤ p z := of_decide_eq_true (by simpa [f'] using hfz)
          simpa [pS, hfo] using hge
        · have hfz : f' z = false := by simpa [g', hfo] using hgz
          have hlt : p z < 1 / 2 := by
            by_contra hge
            have hft : f' z = true := decide_eq_true (not_lt.mp hge)
            rw [hfz] at hft; cases hft
          simp only [pS, hfo, ↓reduceIte]; linarith
      let ε' : ℝ := 1 / (3 - 2 * ε)
      have h32ε : 2 < 3 - 2 * ε := by linarith
      have hε'_pos : 0 ≤ ε' := by positivity
      have hε'_lt : ε' < 1 / 2 := by
        dsimp only [ε']
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      let q : Assignment n → ℝ := fun z => (2 * pS z + 1 - 2 * ε) / (3 - 2 * ε)
      have hq_deg : DegLe ℝ q d := by
        have hnum : DegLe ℝ (fun z => 2 * pS z + (1 - 2 * ε)) d :=
          (hpS_deg.const_mul 2).add ((degLe_const (1 - 2 * ε)).mono_deg (Nat.zero_le d))
        exact (hnum.const_mul (3 - 2 * ε)⁻¹).congr (fun z => by
          dsimp only [q]; ring)
      have hq_bnd : ∀ z : Assignment n, 0 ≤ q z ∧ q z ≤ 1 := fun z => by
        obtain ⟨h0, h1⟩ := hpS_bnd z
        constructor
        · refine div_nonneg ?_ (by linarith)
          linarith
        · rw [div_le_one (by linarith)]
          linarith
      let fRest : PartialBoolFn n :=
        { Dom := fun z => z = x₀ ∨ g' z ≠ g' x₀
          val := g' }
      have hq_err : ∀ z : Assignment n, fRest.Dom z → |q z - bitVal ℝ (fRest.val z)| ≤ ε' := by
        intro z hz
        rcases hz with hz_eq | hne
        · rw [hz_eq]
          simp only [fRest, hg'_at_x0, bitVal, Bool.false_eq_true, ↓reduceIte, sub_zero]
          have hq0 : 0 ≤ q x₀ := (hq_bnd x₀).1
          have hqle : q x₀ ≤ ε' := by
            dsimp only [q, ε']
            exact div_le_div_of_nonneg_right (by linarith [hpS_at_x0]) (by linarith)
          rw [abs_of_nonneg hq0]
          exact hqle
        · have hgt1 : g' z = true := by
            cases hgz : g' z
            · exact absurd (hgz.trans hg'_at_x0.symm) hne
            · rfl
          simp only [fRest, hgt1, bitVal, ↓reduceIte]
          have hq1 : q z ≤ 1 := (hq_bnd z).2
          have hqlb : 1 - ε' ≤ q z := by
            have hps := hpS_half z hgt1
            have h32ne : 3 - 2 * ε ≠ 0 := by linarith
            calc 1 - ε' = (2 - 2 * ε) / (3 - 2 * ε) := by
                  dsimp only [ε']; field_simp; ring
              _ ≤ (2 * pS z + 1 - 2 * ε) / (3 - 2 * ε) :=
                  div_le_div_of_nonneg_right (by linarith) (by linarith)
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
      have hlem := abdk21_lemma28 fRest hε'_pos hε'_lt ⟨q, hq_deg, hq_bnd, hq_err⟩
      have hfbs_rel : fbsAt (totalPartial f') x₀ ≤ fbsPartial fRest := by
        have hsub : fbsAt (totalPartial f') x₀ ≤ fbsAt fRest x₀ := by
          have hne_w : ({ M : ℝ | ∃ w, IsFbsFeasible (totalPartial f') x₀ w ∧ M = ∑ B, w B }).Nonempty :=
            ⟨0, fun _ => 0, isFbsFeasible_zero _ _, by simp⟩
          refine csSup_le hne_w ?_
          rintro M ⟨w, hw, rfl⟩
          have hw_rest : IsFbsFeasible fRest x₀ w := by
            refine ⟨hw.1, fun B hns => hw.2.1 B fun hsf' => hns ?_, hw.2.2⟩
            have hne' : f' (flipBlock x₀ B) ≠ f' x₀ := hsf'.2.2
            refine ⟨Or.inl rfl, Or.inr ?_, ?_⟩ <;>
              · intro heq; apply hne'
                dsimp only [fRest, g'] at heq
                cases hfo : flipOut <;> cases h1 : f' (flipBlock x₀ B) <;>
                  cases h2 : f' x₀ <;> simp_all
          exact le_fbsAt_of_feasible hw_rest
        have hbdd : BddAbove { M : ℝ | ∃ y : Assignment n, fRest.Dom y ∧ M = fbsAt fRest y } := by
          refine ⟨(n : ℝ), ?_⟩
          rintro M ⟨y, _, rfl⟩
          exact fbsAt_le_n fRest y
        exact hsub.trans (le_csSup hbdd ⟨x₀, Or.inl rfl, rfl⟩)
      have h12ε'_lb : (1 - 2 * ε) / 3 ≤ 1 - 2 * ε' := by
        have h1eq : 1 - 2 * ε' = (1 - 2 * ε) / (3 - 2 * ε) := by
          have hne : 3 - 2 * ε ≠ 0 := by linarith
          dsimp only [ε']; field_simp; ring
        rw [h1eq]
        exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      have hmul_lb : (1 - 2 * ε) * cfbsPartial f ≤ 4 * ((1 - 2 * ε') * fbsPartial fRest) := by
        have h34 : (1 - 2 * ε) * cfbsPartial f ≤ 3 * ((1 - 2 * ε') * cfbsPartial f) := by
          have h3eq : (1 - 2 * ε) = 3 * ((1 - 2 * ε) / 3) := by ring
          calc (1 - 2 * ε) * cfbsPartial f
              = 3 * (((1 - 2 * ε) / 3) * cfbsPartial f) := by ring
            _ ≤ 3 * ((1 - 2 * ε') * cfbsPartial f) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h12ε'_lb (cfbsPartial_nonneg f)) (by norm_num)
        have hstep2 : 3 * ((1 - 2 * ε') * cfbsPartial f) ≤
            4 * ((1 - 2 * ε') * fbsPartial fRest) := by
          have h41 : (1 - 2 * ε') * cfbsPartial f ≤ (1 - 2 * ε') * fbsPartial fRest :=
            mul_le_mul_of_nonneg_left (hcfbs_le.trans hfbs_rel) (by linarith)
          have hnn : 0 ≤ (1 - 2 * ε') * fbsPartial fRest :=
            mul_nonneg (by linarith) (fbsPartial_nonneg fRest)
          nlinarith
        exact h34.trans hstep2
      have hsqrt_le : Real.sqrt ((1 - 2 * ε) * cfbsPartial f) ≤
          2 * Real.sqrt ((1 - 2 * ε') * fbsPartial fRest) := by
        calc Real.sqrt ((1 - 2 * ε) * cfbsPartial f)
            ≤ Real.sqrt (4 * ((1 - 2 * ε') * fbsPartial fRest)) := Real.sqrt_le_sqrt hmul_lb
          _ = Real.sqrt (2 ^ 2 * ((1 - 2 * ε') * fbsPartial fRest)) := by norm_num
          _ = 2 * Real.sqrt ((1 - 2 * ε') * fbsPartial fRest) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have hdiv_le : (1 / Real.pi) * Real.sqrt ((1 - 2 * ε) * cfbsPartial f) ≤
          (2 / Real.pi) * Real.sqrt ((1 - 2 * ε') * fbsPartial fRest) := by
        calc (1 / Real.pi) * Real.sqrt ((1 - 2 * ε) * cfbsPartial f)
            ≤ (1 / Real.pi) * (2 * Real.sqrt ((1 - 2 * ε') * fbsPartial fRest)) :=
              mul_le_mul_of_nonneg_left hsqrt_le (one_div_nonneg.mpr Real.pi_pos.le)
          _ = (2 / Real.pi) * Real.sqrt ((1 - 2 * ε') * fbsPartial fRest) := by ring
      exact hdiv_le.trans hlem
    · push Not at hdom
      have hc0 : cfbsPartial f = 0 := by
        refine le_antisymm ?_ (cfbsPartial_nonneg f)
        exact cfbsPartial_le_of_completion f f.val (fun x hx => absurd hx (hdom x))
          le_rfl (fun x hx => absurd hx (hdom x))
      rw [hc0]
      simp
  refine ⟨hcfbs_bnd, le_trans ?_ hcfbs_bnd⟩
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (one_div_nonneg.mpr Real.pi_pos.le)
  exact mul_le_mul_of_nonneg_left (abdk21_lemma27 f) (by linarith)

/-- Positive-weight quantum adversary feasibility for `PartialBoolFn n`:
`q x i ≥ 0` and `∑_{i : x i ≠ y i} √(q x i * q y i) ≥ 1` for every `x, y ∈ f.Dom` with
`f.val x ≠ f.val y`. -/
def AdvFeasiblePartial {n : Nat} (f : PartialBoolFn n)
    (q : Assignment n → Fin n → ℝ) : Prop :=
  (∀ x i, 0 ≤ q x i) ∧
  (∀ x y : Assignment n, f.Dom x → f.Dom y → f.val x ≠ f.val y →
    1 ≤ ∑ i : Fin n, if x i ≠ y i then Real.sqrt (q x i * q y i) else 0)

/-- Positive-weight adversary bound `Adv(f)` for a partial Boolean function `f : PartialBoolFn n`. -/
noncomputable def AdvPartial {n : Nat} (f : PartialBoolFn n) : ℝ :=
  sInf { M : ℝ | ∃ q : Assignment n → Fin n → ℝ,
    AdvFeasiblePartial f q ∧ ∀ x : Assignment n, ∑ i : Fin n, q x i ≤ M }

/-- `0 ≤ AdvPartial f`. -/
theorem advPartial_nonneg {n : Nat} (f : PartialBoolFn n) : 0 ≤ AdvPartial f := by
  classical
  have hne : ({ M : ℝ | ∃ q, AdvFeasiblePartial f q ∧ ∀ x, ∑ i, q x i ≤ M }).Nonempty := by
    refine ⟨(n : ℝ), fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun x y _ _ hxy => ?_⟩, fun _ => by simp⟩
    have hxne : x ≠ y := fun h => hxy (by subst h; rfl)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ y i₀ := by
      by_contra h; push Not at h; exact hxne (funext h)
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ if x i ≠ y i then Real.sqrt (1 * 1) else 0 := fun i _ => by split_ifs <;> positivity
    calc (1 : ℝ) = if x i₀ ≠ y i₀ then Real.sqrt (1 * 1) else 0 := by simp [hi₀]
      _ ≤ ∑ i : Fin n, if x i ≠ y i then Real.sqrt (1 * 1) else 0 :=
          Finset.single_le_sum hnn (Finset.mem_univ i₀)
  refine le_csInf hne ?_
  rintro M ⟨q, hq, hM⟩
  exact le_trans (Finset.sum_nonneg fun i _ => hq.1 (fun _ => false) i) (hM _)

/-- Basic ordering `Adv(f) ≤ CAdv(f)` (`min a b ≤ √(a * b)`). -/
theorem advPartial_le_cadvPartial {n : Nat} (f : PartialBoolFn n) :
    AdvPartial f ≤ CAdvPartial f := by
  classical
  have hne_c : ({ M : ℝ | ∃ q, CAdvFeasibleRel (partialToRel f) q ∧ ∀ x, ∑ i, q x i ≤ M }).Nonempty := by
    refine ⟨(n : ℝ), fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun x y hdisj => ?_⟩, fun _ => by simp⟩
    obtain ⟨_, _, hxy⟩ := (disjointSatPair_partialToRel_iff f x y).mp hdisj
    have hxne : x ≠ y := fun h => hxy (by subst h; rfl)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ y i₀ := by
      by_contra h; push Not at h; exact hxne (funext h)
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ if x i ≠ y i then min (1 : ℝ) 1 else 0 := fun i _ => by split_ifs <;> norm_num
    calc (1 : ℝ) = if x i₀ ≠ y i₀ then min (1 : ℝ) 1 else 0 := by simp [hi₀]
      _ ≤ ∑ i : Fin n, if x i ≠ y i then min (1 : ℝ) 1 else 0 :=
          Finset.single_le_sum hnn (Finset.mem_univ i₀)
  refine le_csInf hne_c ?_
  rintro M ⟨q, hq, hM⟩
  have hq_adv : AdvFeasiblePartial f q := by
    refine ⟨hq.1, fun x y hx hy hxy => ?_⟩
    have hdisj : DisjointSatPair (partialToRel f) x y :=
      (disjointSatPair_partialToRel_iff f x y).mpr ⟨hx, hy, hxy⟩
    have hmin := hq.2 x y hdisj
    refine hmin.trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · have ha : 0 ≤ q x i := hq.1 x i
      have hb : 0 ≤ q y i := hq.1 y i
      exact Real.le_sqrt_of_sq_le (by
        have h1 : min (q x i) (q y i) ≤ q x i := min_le_left _ _
        have h2 : min (q x i) (q y i) ≤ q y i := min_le_right _ _
        have hnn : 0 ≤ min (q x i) (q y i) := le_min ha hb
        calc min (q x i) (q y i) ^ 2 = min (q x i) (q y i) * min (q x i) (q y i) := sq _
          _ ≤ q x i * q y i := mul_le_mul h1 h2 hnn ha)
    · exact le_rfl
  have hbdd : BddBelow { M' : ℝ | ∃ q', AdvFeasiblePartial f q' ∧ ∀ x, ∑ i, q' x i ≤ M' } :=
    ⟨0, fun M' ⟨q', hq', hM'⟩ =>
      le_trans (Finset.sum_nonneg fun i _ => hq'.1 (fun _ => false) i) (hM' _)⟩
  exact csInf_le hbdd ⟨q, hq_adv, hM⟩

-- Finite-sum Cauchy–Schwarz inequality proved cleanly from `∑ i ∑ j (u_i v_j - u_j v_i)^2 ≥ 0`.
private theorem sum_mul_sq_le_sq_mul_sq_fin {n : Nat} (u v : Fin n → ℝ) :
    (∑ i : Fin n, u i * v i) ^ 2 ≤ (∑ i : Fin n, u i ^ 2) * (∑ i : Fin n, v i ^ 2) := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2) =
      2 * (∑ i : Fin n, u i ^ 2) * (∑ j : Fin n, v j ^ 2) - 2 * (∑ i : Fin n, u i * v i) ^ 2 := by
    have hterm : ∀ i j : Fin n, (u i * v j - u j * v i) ^ 2 =
        (u i ^ 2) * (v j ^ 2) + (u j ^ 2) * (v i ^ 2) - 2 * ((u i * v i) * (u j * v j)) :=
      fun i j => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, u i ^ 2 * v j ^ 2) =
        (∑ i : Fin n, u i ^ 2) * ∑ j : Fin n, v j ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : (∑ i : Fin n, ∑ j : Fin n, u j ^ 2 * v i ^ 2) =
        (∑ i : Fin n, u i ^ 2) * ∑ j : Fin n, v j ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : (∑ i : Fin n, ∑ j : Fin n, 2 * (u i * v i * (u j * v j))) =
        2 * (∑ i : Fin n, u i * v i) ^ 2 := by
      calc (∑ i : Fin n, ∑ j : Fin n, 2 * (u i * v i * (u j * v j)))
          = ∑ i : Fin n, 2 * ((u i * v i) * ∑ j : Fin n, u j * v j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [mul_assoc, ← Finset.mul_sum]
        _ = 2 * ((∑ i : Fin n, u i * v i) * ∑ j : Fin n, u j * v j) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = 2 * (∑ i : Fin n, u i * v i) ^ 2 := by rw [sq]
    rw [h1, h2, h3]
    ring
  linarith

/-- **ABDK21 `Theorem 30` (`abdk21_theorem30`):**
For every partial Boolean function `f : PartialBoolFn n`,
`AdvPartial f ≤ CAdvPartial f ≤ 2 * (AdvPartial f) ^ 2`. -/
theorem abdk21_theorem30 {n : Nat} (f : PartialBoolFn n) :
    AdvPartial f ≤ CAdvPartial f ∧ CAdvPartial f ≤ 2 * (AdvPartial f) ^ 2 := by
  classical
  refine ⟨advPartial_le_cadvPartial f, ?_⟩
  have hne_adv : ({ M : ℝ | ∃ q, AdvFeasiblePartial f q ∧ ∀ x, ∑ i, q x i ≤ M }).Nonempty := by
    refine ⟨(n : ℝ), fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun x y _ _ hxy => ?_⟩, fun _ => by simp⟩
    have hxne : x ≠ y := fun h => hxy (by subst h; rfl)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ y i₀ := by
      by_contra h; push Not at h; exact hxne (funext h)
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ if x i ≠ y i then Real.sqrt (1 * 1) else 0 := fun i _ => by split_ifs <;> positivity
    calc (1 : ℝ) = if x i₀ ≠ y i₀ then Real.sqrt (1 * 1) else 0 := by simp [hi₀]
      _ ≤ ∑ i : Fin n, if x i ≠ y i then Real.sqrt (1 * 1) else 0 :=
          Finset.single_le_sum hnn (Finset.mem_univ i₀)
  suffices hsqrt_le : Real.sqrt (CAdvPartial f / 2) ≤ AdvPartial f by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have hC0 : 0 ≤ CAdvPartial f := cadvRel_nonneg _
    rw [Real.sq_sqrt (div_nonneg hC0 (by norm_num))] at hsq
    linarith
  refine le_csInf hne_adv ?_
  rintro M ⟨q, hq, hM⟩
  have hM0 : 0 ≤ M := le_trans (Finset.sum_nonneg fun i _ => hq.1 (fun _ => false) i) (hM _)
  suffices hC_le : CAdvPartial f ≤ 2 * M ^ 2 by
    have hdiv : CAdvPartial f / 2 ≤ M ^ 2 := by linarith
    calc Real.sqrt (CAdvPartial f / 2) ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = M := Real.sqrt_sq hM0
  rcases eq_or_lt_of_le hM0 with rfl | hM_pos
  · have hno_disj : ∀ x y : Assignment n, ¬ DisjointSatPair (partialToRel f) x y := by
      intro x y hdisj
      obtain ⟨hx, hy, hxy⟩ := (disjointSatPair_partialToRel_iff f x y).mp hdisj
      have h1 := hq.2 x y hx hy hxy
      have hqx0 : ∀ i, q x i = 0 := fun i => by
        have hs0 : (∑ j : Fin n, q x j) ≤ 0 := hM x
        have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ q x j := fun j _ => hq.1 x j
        exact le_antisymm
          ((Finset.single_le_sum hnn (Finset.mem_univ i)).trans hs0) (hq.1 x i)
      have hz : (∑ i : Fin n, if x i ≠ y i then Real.sqrt (q x i * q y i) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hqx0 i]
      linarith
    have hfeas0 : CAdvFeasibleRel (partialToRel f) (fun _ _ => 0) :=
      ⟨fun _ _ => le_rfl, fun x y hdisj => absurd hdisj (hno_disj x y)⟩
    have hc0 : CAdvPartial f ≤ (0 : ℝ) :=
      cadvRel_le_of_scheme (partialToRel f) (fun _ _ => 0) hfeas0 (fun _ => by simp)
    linarith
  · let q' : Assignment n → Fin n → ℝ := fun x i => (2 * M) * q x i
    have hq'_feas : CAdvFeasibleRel (partialToRel f) q' := by
      refine ⟨fun x i => mul_nonneg (by linarith) (hq.1 x i), fun x y hdisj => ?_⟩
      obtain ⟨hx, hy, hxy⟩ := (disjointSatPair_partialToRel_iff f x y).mp hdisj
      let u : Fin n → ℝ := fun i => if x i ≠ y i then Real.sqrt (min (q x i) (q y i)) else 0
      let v : Fin n → ℝ := fun i => if x i ≠ y i then Real.sqrt (max (q x i) (q y i)) else 0
      have huv : (∑ i : Fin n, u i * v i) =
          ∑ i : Fin n, if x i ≠ y i then Real.sqrt (q x i * q y i) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [u, v]
        split_ifs
        · rw [← Real.sqrt_mul (le_min (hq.1 x i) (hq.1 y i)), min_mul_max]
        · ring
      have hu2 : (∑ i : Fin n, u i ^ 2) =
          ∑ i : Fin n, if x i ≠ y i then min (q x i) (q y i) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hne : x i ≠ y i
        · simp [u, hne, Real.sq_sqrt (le_min (hq.1 x i) (hq.1 y i))]
        · simp [u, hne]
      have hv2 : (∑ i : Fin n, v i ^ 2) ≤ 2 * M := by
        calc ∑ i : Fin n, v i ^ 2
            = ∑ i : Fin n, if x i ≠ y i then max (q x i) (q y i) else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hne : x i ≠ y i
              · simp [v, hne, Real.sq_sqrt (le_max_of_le_left (hq.1 x i))]
              · simp [v, hne]
          _ ≤ ∑ i : Fin n, (q x i + q y i) := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs
              · exact max_le (le_add_of_nonneg_right (hq.1 y i)) (le_add_of_nonneg_left (hq.1 x i))
              · exact add_nonneg (hq.1 x i) (hq.1 y i)
          _ = (∑ i : Fin n, q x i) + ∑ i : Fin n, q y i := Finset.sum_add_distrib
          _ ≤ M + M := add_le_add (hM x) (hM y)
          _ = 2 * M := by ring
      have hcs := sum_mul_sq_le_sq_mul_sq_fin u v
      have h1 : 1 ≤ ∑ i : Fin n, u i * v i := by rw [huv]; exact hq.2 x y hx hy hxy
      have h1sq : 1 ≤ (∑ i : Fin n, u i * v i) ^ 2 := by nlinarith
      have hmin_nn : 0 ≤ ∑ i : Fin n, if x i ≠ y i then min (q x i) (q y i) else 0 :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> [exact le_min (hq.1 x i) (hq.1 y i); exact le_rfl]
      have hmul_le : 1 ≤ (∑ i : Fin n, if x i ≠ y i then min (q x i) (q y i) else 0) * (2 * M) := by
        calc (1 : ℝ) ≤ (∑ i : Fin n, u i * v i) ^ 2 := h1sq
          _ ≤ (∑ i : Fin n, u i ^ 2) * ∑ i : Fin n, v i ^ 2 := hcs
          _ ≤ (∑ i : Fin n, if x i ≠ y i then min (q x i) (q y i) else 0) * (2 * M) := by
              rw [hu2]
              exact mul_le_mul_of_nonneg_left hv2 hmin_nn
      calc (1 : ℝ) ≤ (∑ i : Fin n, if x i ≠ y i then min (q x i) (q y i) else 0) * (2 * M) := hmul_le
        _ = ∑ i : Fin n, if x i ≠ y i then min (q' x i) (q' y i) else 0 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs
            · simp only [q', mul_comm _ (2 * M), ← mul_min_of_nonneg _ _ (by linarith : 0 ≤ 2 * M)]
            · ring
    refine cadvRel_le_of_scheme (partialToRel f) q' hq'_feas fun x => ?_
    calc ∑ i : Fin n, q' x i = (2 * M) * ∑ i : Fin n, q x i := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * M) * M := mul_le_mul_of_nonneg_left (hM x) (by linarith)
      _ = 2 * M ^ 2 := by ring

/-- **Total-Function Single-Bit Bridge (`mm1_le_advPartial`):**
For every total Boolean function `f : Assignment n → Bool`, the single-bit minimax adversary
bound (equal to `Adv₁(f)` and spectral sensitivity `λ(f)` by `abkrt21_thm28_spectral_adv1_equiv`)
satisfies `mm1 f ≤ AdvPartial (totalPartial f)`. -/
theorem mm1_le_advPartial {n : Nat} (f : Assignment n → Bool) :
    mm1 f ≤ AdvPartial (totalPartial f) := by
  classical
  have hne_adv : ({ M : ℝ | ∃ q, AdvFeasiblePartial (totalPartial f) q ∧
      ∀ x, ∑ i, q x i ≤ M }).Nonempty := by
    refine ⟨(n : ℝ), fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun x y _ _ hxy => ?_⟩, fun _ => by simp⟩
    have hxne : x ≠ y := fun h => hxy (by subst h; rfl)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ y i₀ := by
      by_contra h; push Not at h; exact hxne (funext h)
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ if x i ≠ y i then Real.sqrt (1 * 1) else 0 := fun i _ => by split_ifs <;> positivity
    calc (1 : ℝ) = if x i₀ ≠ y i₀ then Real.sqrt (1 * 1) else 0 := by simp [hi₀]
      _ ≤ ∑ i : Fin n, if x i ≠ y i then Real.sqrt (1 * 1) else 0 :=
          Finset.single_le_sum hnn (Finset.mem_univ i₀)
  refine le_csInf hne_adv ?_
  rintro M ⟨q, hq, hM⟩
  have hmm_feas : IsFeasibleMM1 f q := by
    refine ⟨hq.1, fun x i hfx => ?_⟩
    have h1 := hq.2 x (flipBit x i) trivial trivial hfx
    have hsingle : (∑ j : Fin n, if x j ≠ flipBit x i j then
        Real.sqrt (q x j * q (flipBit x i) j) else 0) =
        Real.sqrt (q x i * q (flipBit x i) i) := by
      rw [Finset.sum_eq_single i]
      · have hne : x i ≠ flipBit x i i := by cases hxi : x i <;> simp [flipBit, hxi]
        rw [ite_eq_left_iff.mpr (fun h => absurd hne h)]
      · intro j _ hne
        have heq : x j = flipBit x i j := by simp [flipBit, hne]
        rw [ite_eq_right_iff.mpr (fun h => absurd heq h)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsingle] at h1
    have hsq := pow_le_pow_left₀ zero_le_one h1 2
    rw [one_pow, Real.sq_sqrt (mul_nonneg (hq.1 x i) (hq.1 (flipBit x i) i))] at hsq
    exact hsq
  have hobj_le : mm1Obj q ≤ M := by
    have hne_x : ({ r : ℝ | ∃ x : Assignment n, r = ∑ i : Fin n, q x i }).Nonempty :=
      ⟨∑ i : Fin n, q (fun _ => false) i, fun _ => false, rfl⟩
    refine csSup_le hne_x ?_
    rintro r ⟨x, rfl⟩
    exact hM x
  have hbdd_mm : BddBelow { r : ℝ | ∃ w, IsFeasibleMM1 f w ∧ r = mm1Obj w } := by
    refine ⟨0, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    have hbdd_obj : BddAbove { s : ℝ | ∃ x : Assignment n, s = ∑ i : Fin n, w x i } := by
      let umax : ℝ := ∑ x : Assignment n, ∑ i : Fin n, w x i
      refine ⟨umax, ?_⟩
      rintro s ⟨x, rfl⟩
      exact Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun i _ => hw.1 y i)
        (Finset.mem_univ x)
    exact le_trans (Finset.sum_nonneg fun i _ => hw.1 (fun _ => false) i)
      (le_csSup hbdd_obj ⟨fun _ => false, rfl⟩)
  exact le_trans (csInf_le hbdd_mm ⟨q, hmm_feas, rfl⟩) hobj_le

end Theorems29And30

end PNP.ABDK21FractionalCertificateFarkasCore


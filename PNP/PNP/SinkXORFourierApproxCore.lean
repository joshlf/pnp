/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.XORCommFourierSparsityCore
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tournament Sink Function (`Sink_m`), Exact Fourier Sparsity, & Parity-Hash `L_∞` Approximation

This module formalizes the tournament sink Boolean function `Sink_m : {0, 1}^{C(m, 2)} → {0, 1}`,
its exact Fourier spectrum and sparsity, and the randomized `𝔽₂`-linear parity-hash `L_∞` Fourier
approximator introduced by Arkadev Chattopadhyay, Nikhil S. Mande, and Suhail Sherif (*STOC 2019*,
pp. 443–453, `doi:10.1145/3313276.3316353`; *J. ACM* 67(4):23, 2020, `doi:10.1145/3396695`) to
refute Lee and Shraibman's Log-Approximate-Rank Conjecture (*Found. Trends Theor. Comput. Sci.*
3(4):263–399, 2009, `doi:10.1561/0400000040`).

## Main Results

1. **Tournament Edge Indexing & Disjoint-Sum Decomposition:**
   - Encodes undirected pairs `0 ≤ i < j < m` bijectively into `Fin (m.choose 2)` via triangular
     indexing `edgeIdx i j = j * (j - 1) / 2 + i` (`edgeFin`, `edgeFin_injective`), with explicit
     star incidence maps `incEdge m v : Fin (m - 1) ↪ Fin (m.choose 2)` and target orientations
     `incTarget m v`.
   - Defines `vertexSink m v` (`AND_{m - 1}` on the `m - 1` edges incident to `v`) and `sinkFn m`
     ("exists a vertex of in-degree `m - 1`"), proves mutual exclusivity
     (`vertexSink_mutually_exclusive`), and derives the exact disjoint-sum decomposition
     `sink_eq_sum_vertexSink`: `boolZeroOne F (sinkFn m) x = ∑ v, boolZeroOne F (vertexSink m v) x`.
2. **Exact Fourier Spectrum & Sparsity of `Sink_m` (`1 + m · (2^{m - 1} - m)`):**
   - Computes `fourierCoeff ℝ (boolZeroOne ℝ (vertexSink m v)) S` exactly and proves exact
     degree-`1` cancellation across adjacent stars (`fourierCoeff_sinkFn_weight_one`), yielding the
     closed-form sparsity `fourierSparsity_sinkFn`:
     `fourierSparsity ℝ (boolZeroOne ℝ (sinkFn m)) = 1 + m * (2 ^ (m - 1) - m)` for all `m ≥ 1`.
   - Certifies `Sink_3`, `Sink_4`, and `Sink_5` exact Fourier sparsities `4`, `17`, and `56` via a
     depth-`n` balanced-tree Fast Walsh–Hadamard Transform (`fwhtTree`) and kernel-checked `decide`
     witnesses (`sink3_sparsity_decide`, `sink4_sparsity_decide`, `sink5_sparsity_decide`).
3. **Parity-Hash `L_∞` Approximation of `AND_k` and `Sink_m`:**
   - Defines `parityHashInd A z = 1[A z = 0^t]`, proves its exact `2^t`-sparse Walsh expansion
     (`parityHashInd_eq_walsh_avg`), and establishes the exponential-moment Chernoff existence
     theorem (`exists_zeroInd_parityHash_approx`, `exists_andFn_parityHash_approx`) yielding an
     `s · 2^t`-sparse `δ`-approximator in `L_∞`.
   - Provides a concrete kernel-checked `decide` witness on `AND_{12}` over `𝔽₆₄ × 𝔽₆₄`
     (`and12_parityHash_approx_witness`) achieving `L_∞` error `≤ 1 / 9 ≤ 0.12 < 1 / 3` with
     Fourier sparsity `≤ 576 < 4096`.
   - Lifts the parity-hash approximator across all `m` vertex stars to obtain
     `exists_sinkFn_fourier_approx_oneThird`: for every `m ≥ 1`, there exists `P` with
     `‖P - boolZeroOne ℝ (sinkFn m)‖_∞ ≤ 1 / 3` and `fourierSparsity ℝ P ≤ 168 * m ^ 4`,
     contrasting with exact rank `(sinkXORMatrix m).rank = 1 + m * (2 ^ (m - 1) - m)`.

## References

- Arkadev Chattopadhyay, Nikhil S. Mande, and Suhail Sherif (2019 / 2020), *The Log-Approximate-Rank
  Conjecture is False*, *STOC 2019*, pp. 443–453, `doi:10.1145/3313276.3316353`; *J. ACM*
  67(4):23:1–23:28 (2020), `doi:10.1145/3396695`.
- Troy Lee and Adi Shraibman (2009), *Lower Bounds in Communication Complexity*, *Found. Trends
  Theor. Comput. Sci.* 3(4):263–399, `doi:10.1561/0400000040`.
- Hamed Hatami, Kaave Hosseini, and Shachar Lovett (2018), *Structure of protocols for XOR
  functions*, *SIAM J. Comput.* 47(1):208–217, `doi:10.1137/17m1136869`.
-/

namespace PNP.SinkXORFourierApproxCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor vecZMod f2Dot f2Dot_comm f2Dot_xor_left f2Dot_xor_right
    exists_unit_dot_true walshSignF walshSignF_xor walshCharF walshCharF_comm
    walshCharF_mul_left walshCharF_mul_right sum_walshCharF sum_walshCharF_mul
    fourierCoeff unnormHat two_pow_mul_fourierCoeff fourierCoeff_add fourierCoeff_smul
    fourierCoeff_walshChar fourier_inversion boolZeroOne fourierSupport fourierSparsity
    mem_fourierSupport xorLift xorMatrix xorMatrix_rank_eq_fourierSparsity)

/-! ## Section 1: Tournament Edge Indexing & `Sink_m` Disjoint-Sum Decomposition -/

/-- Triangular index `j * (j - 1) / 2 + i` encoding an undirected edge `{i, j}` with `i < j`. -/
def edgeIdx (i j : Nat) : Nat :=
  j * (j - 1) / 2 + i

/-- Closed form `m.choose 2 = m * (m - 1) / 2`. -/
theorem choose_two_eq (m : Nat) : m.choose 2 = m * (m - 1) / 2 :=
  Nat.choose_two_right m

/-- Monotonicity step `j * (j - 1) / 2 + j = (j + 1) * j / 2`. -/
theorem tri_step (j : Nat) : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
  cases j with
  | zero => simp
  | succ k =>
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub]
      have h1 : (k + 1) * k + 2 * (k + 1) = (k + 1 + 1) * (k + 1) := by ring
      have heven : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨(r + r + 1) * r, by ring⟩
        · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      obtain ⟨q, hq⟩ := heven
      have h2 : (k + 1 + 1) * (k + 1) = 2 * (q + (k + 1)) := by omega
      rw [hq, h2]
      omega

/-- Monotonicity of triangular numbers `j * (j - 1) / 2`. -/
theorem tri_mono {a b : Nat} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  induction h with
  | refl => exact le_rfl
  | @step c _ ih =>
      calc
        a * (a - 1) / 2 ≤ c * (c - 1) / 2 := ih
        _ ≤ c * (c - 1) / 2 + c := Nat.le_add_right _ _
        _ = (c + 1) * c / 2 := tri_step c

/-- For `i < j < m`, `edgeIdx i j < m.choose 2`. -/
theorem edgeIdx_lt_choose_two {m i j : Nat} (hij : i < j) (hjm : j < m) :
    edgeIdx i j < m.choose 2 := by
  rw [choose_two_eq]
  have h1 : edgeIdx i j < (j + 1) * j / 2 := by
    unfold edgeIdx
    rw [← tri_step j]
    omega
  exact lt_of_lt_of_le h1 (tri_mono hjm)

/-- Strictly ordered edge index `Fin (m.choose 2)` for `i < j` in `Fin m`. -/
def edgeFin {m : Nat} (i j : Fin m) (hij : i < j) : Fin (m.choose 2) :=
  ⟨edgeIdx i.val j.val, edgeIdx_lt_choose_two hij j.isLt⟩

/-- Injectivity of `edgeIdx` on strictly ordered pairs `i < j`. -/
theorem edgeIdx_injective {i₁ j₁ i₂ j₂ : Nat}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (heq : edgeIdx i₁ j₁ = edgeIdx i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle1 : edgeIdx i₁ j₁ < (j₁ + 1) * j₁ / 2 := by
        unfold edgeIdx; rw [← tri_step j₁]; omega
      have hle2 : (j₁ + 1) * j₁ / 2 ≤ j₂ * (j₂ - 1) / 2 := tri_mono hlt
      have hle3 : j₂ * (j₂ - 1) / 2 ≤ edgeIdx i₂ j₂ := Nat.le_add_right _ _
      omega
    · have hle1 : edgeIdx i₂ j₂ < (j₂ + 1) * j₂ / 2 := by
        unfold edgeIdx; rw [← tri_step j₂]; omega
      have hle2 : (j₂ + 1) * j₂ / 2 ≤ j₁ * (j₁ - 1) / 2 := tri_mono hgt
      have hle3 : j₁ * (j₁ - 1) / 2 ≤ edgeIdx i₁ j₁ := Nat.le_add_right _ _
      omega
  subst hj
  unfold edgeIdx at heq
  exact ⟨by omega, rfl⟩

/-- Injectivity of `edgeFin` on ordered vertex pairs. -/
theorem edgeFin_injective {m : Nat} {i₁ j₁ i₂ j₂ : Fin m}
    {h₁ : i₁ < j₁} {h₂ : i₂ < j₂} (heq : edgeFin i₁ j₁ h₁ = edgeFin i₂ j₂ h₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hv := congrArg Fin.val heq
  obtain ⟨hi, hj⟩ := edgeIdx_injective h₁ h₂ hv
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- Undirected edge index for any two distinct vertices `u ≠ v` in `Fin m`. -/
def uEdgeFin {m : Nat} (u v : Fin m) (hne : u ≠ v) : Fin (m.choose 2) :=
  if h : u < v then edgeFin u v h else edgeFin v u (lt_of_le_of_ne (le_of_not_gt h) hne.symm)

/-- Proof-irrelevance congruence for `uEdgeFin`. -/
theorem uEdgeFin_congr {m : Nat} {u₁ v₁ u₂ v₂ : Fin m}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    uEdgeFin u₁ v₁ h₁ = uEdgeFin u₂ v₂ h₂ := by
  subst hu; subst hv; rfl

/-- Symmetry of `uEdgeFin`. -/
theorem uEdgeFin_symm {m : Nat} (u v : Fin m) (hne : u ≠ v) :
    uEdgeFin u v hne = uEdgeFin v u hne.symm := by
  unfold uEdgeFin
  by_cases h1 : u < v
  · have h2 : ¬ v < u := not_lt_of_gt h1
    simp [h1, h2]
  · have h2 : v < u := lt_of_le_of_ne (le_of_not_gt h1) hne.symm
    simp [h1, h2]

/-- Uniqueness of endpoints for `uEdgeFin`: equal undirected edges have the same unordered pair. -/
theorem uEdgeFin_eq_iff {m : Nat} {u₁ v₁ u₂ v₂ : Fin m}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    uEdgeFin u₁ v₁ h₁ = uEdgeFin u₂ v₂ h₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  constructor
  · intro heq
    unfold uEdgeFin at heq
    split_ifs at heq with ha hb
    · exact Or.inl (edgeFin_injective heq)
    · obtain ⟨hA, hB⟩ := edgeFin_injective heq; exact Or.inr ⟨hA, hB⟩
    · obtain ⟨hA, hB⟩ := edgeFin_injective heq; exact Or.inr ⟨hB, hA⟩
    · obtain ⟨hA, hB⟩ := edgeFin_injective heq; exact Or.inl ⟨hB, hA⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact uEdgeFin_symm u₁ v₁ h₁

/-- Every edge index `e : Fin (m.choose 2)` arises from a unique ordered pair `i < j`. -/
theorem exists_edgeFin_eq {m : Nat} (e : Fin (m.choose 2)) :
    ∃ (i j : Fin m) (hij : i < j), edgeFin i j hij = e := by
  have hlt : e.val < m * (m - 1) / 2 := by rw [← choose_two_eq]; exact e.isLt
  have hex : ∃ j : Nat, e.val < (j + 1) * j / 2 := by
    cases m with
    | zero => simp at hlt
    | succ k =>
        refine ⟨k, ?_⟩
        simpa [Nat.succ_sub_one] using hlt
  let j := Nat.find hex
  have hj_lt : e.val < (j + 1) * j / 2 := Nat.find_spec hex
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0] at hj_lt
    simp at hj_lt
  have hj_ge : j * (j - 1) / 2 ≤ e.val := by
    have hpred : ¬ e.val < ((j - 1) + 1) * (j - 1) / 2 := Nat.find_min hex (by omega)
    have hsub : (j - 1) + 1 = j := by omega
    rw [hsub] at hpred
    omega
  have hj_lt_m : j < m := by
    by_contra hge
    have hmj : m ≤ j := Nat.not_lt.mp hge
    have htri : m * (m - 1) / 2 ≤ j * (j - 1) / 2 := tri_mono hmj
    omega
  let i := e.val - j * (j - 1) / 2
  have hi_lt_j : i < j := by
    have hstep := tri_step j
    omega
  refine ⟨⟨i, lt_trans hi_lt_j hj_lt_m⟩, ⟨j, hj_lt_m⟩, hi_lt_j, ?_⟩
  apply Fin.ext
  change j * (j - 1) / 2 + (e.val - j * (j - 1) / 2) = e.val
  omega

/-- The `r`-th vertex distinct from `v : Fin m` (for `r : Fin (m - 1)`). -/
def otherVertex (m : Nat) (v : Fin m) (r : Fin (m - 1)) : Fin m :=
  ⟨if r.val < v.val then r.val else r.val + 1, by
    split_ifs <;> omega⟩

/-- `otherVertex m v r` is always distinct from `v`. -/
theorem otherVertex_ne (m : Nat) (v : Fin m) (r : Fin (m - 1)) :
    otherVertex m v r ≠ v := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [otherVertex] at hv
  split_ifs at hv <;> omega

/-- `otherVertex m v` is injective on `Fin (m - 1)`. -/
theorem otherVertex_injective (m : Nat) (v : Fin m) :
    Function.Injective (otherVertex m v) := by
  intro r₁ r₂ heq
  have hv := congrArg Fin.val heq
  dsimp only [otherVertex] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

/-- Every vertex `u ≠ v` equals `otherVertex m v r` for a unique `r : Fin (m - 1)`. -/
theorem exists_otherVertex_eq {m : Nat} {u v : Fin m} (hne : u ≠ v) :
    ∃ r : Fin (m - 1), otherVertex m v r = u := by
  by_cases hlt : u.val < v.val
  · refine ⟨⟨u.val, by omega⟩, ?_⟩
    apply Fin.ext
    simp [otherVertex, hlt]
  · have hgt : v.val < u.val := by
      have : u.val ≠ v.val := fun h => hne (Fin.ext h)
      omega
    refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    have hnot : ¬ u.val - 1 < v.val := by omega
    simp [otherVertex, hnot]
    omega

/-- The `r`-th edge in the star of vertex `v : Fin m`. -/
def incEdge (m : Nat) (v : Fin m) (r : Fin (m - 1)) : Fin (m.choose 2) :=
  uEdgeFin (otherVertex m v r) v (otherVertex_ne m v r)

/-- `incEdge m v` is injective: distinct star indices give distinct edges. -/
theorem incEdge_injective (m : Nat) (v : Fin m) :
    Function.Injective (incEdge m v) := by
  intro r₁ r₂ heq
  have h := (uEdgeFin_eq_iff (otherVertex_ne m v r₁) (otherVertex_ne m v r₂)).mp heq
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact otherVertex_injective m v h1
  · exact absurd h2.symm (otherVertex_ne m v r₂)

/-- Required bit value on `incEdge m v r` so that the edge is oriented inward toward `v`:
`true` when `otherVertex m v r < v` (`u → v`), and `false` when `v < otherVertex m v r` (`v ← u`). -/
def incTarget (m : Nat) (v : Fin m) (r : Fin (m - 1)) : Bool :=
  decide (otherVertex m v r < v)

/-- Pullback of a tournament assignment `x` onto the `m - 1` star coordinates of vertex `v`,
XORed with `incTarget m v` so that `v` is a sink iff the resulting vector is `vecZero (m - 1)`. -/
def incShiftVec (m : Nat) (v : Fin m) (x : Assignment (m.choose 2)) : Assignment (m - 1) :=
  fun r => xor (x (incEdge m v r)) (incTarget m v r)

/-- Indicator that vertex `v : Fin m` is a sink (all `m - 1` incident edges point into `v`). -/
def vertexSink (m : Nat) (v : Fin m) (x : Assignment (m.choose 2)) : Bool :=
  decide (∀ r : Fin (m - 1), x (incEdge m v r) = incTarget m v r)

/-- All-zero indicator `zeroInd k z = true ↔ z = vecZero k` (`NOR_k`). -/
def zeroInd (k : Nat) (z : Assignment k) : Bool :=
  decide (z = vecZero k)

/-- All-one indicator `andFn k z = true ↔ ∀ i, z i = true` (`AND_k`). -/
def andFn (k : Nat) (z : Assignment k) : Bool :=
  decide (∀ i : Fin k, z i = true)

/-- `vertexSink m v x` equals `zeroInd (m - 1) (incShiftVec m v x)`. -/
theorem vertexSink_eq_zeroInd_incShiftVec (m : Nat) (v : Fin m)
    (x : Assignment (m.choose 2)) :
    vertexSink m v x = zeroInd (m - 1) (incShiftVec m v x) := by
  unfold vertexSink zeroInd incShiftVec vecZero
  by_cases h : ∀ r : Fin (m - 1), x (incEdge m v r) = incTarget m v r
  · have h2 : (fun r => xor (x (incEdge m v r)) (incTarget m v r)) = fun _ => false := by
      funext r; rw [h r]; cases incTarget m v r <;> rfl
    simp [h]
  · have h2 : (fun r => xor (x (incEdge m v r)) (incTarget m v r)) ≠ fun _ => false := by
      intro heq
      apply h
      intro r
      have hr := congrFun heq r
      cases hx : x (incEdge m v r) <;> cases ht : incTarget m v r <;> simp [hx, ht] at hr ⊢
    simp [h, h2]

/-- **Mutual Exclusivity of Tournament Sinks (`vertexSink_mutually_exclusive`):**
In any tournament, at most one vertex can have in-degree `m - 1`. -/
theorem vertexSink_mutually_exclusive {m : Nat} {v₁ v₂ : Fin m}
    {x : Assignment (m.choose 2)}
    (h₁ : vertexSink m v₁ x = true) (h₂ : vertexSink m v₂ x = true) :
    v₁ = v₂ := by
  by_contra hne
  have hne' : v₁ ≠ v₂ := hne
  have hs₁ : ∀ r : Fin (m - 1), x (incEdge m v₁ r) = incTarget m v₁ r :=
    of_decide_eq_true h₁
  have hs₂ : ∀ r : Fin (m - 1), x (incEdge m v₂ r) = incTarget m v₂ r :=
    of_decide_eq_true h₂
  obtain ⟨r₁, hr₁⟩ := exists_otherVertex_eq hne'.symm
  obtain ⟨r₂, hr₂⟩ := exists_otherVertex_eq hne'
  have hedge : incEdge m v₁ r₁ = incEdge m v₂ r₂ := by
    unfold incEdge
    calc
      uEdgeFin (otherVertex m v₁ r₁) v₁ (otherVertex_ne m v₁ r₁)
          = uEdgeFin v₂ v₁ hne'.symm := uEdgeFin_congr _ _ hr₁ rfl
      _ = uEdgeFin v₁ v₂ hne' := uEdgeFin_symm v₂ v₁ hne'.symm
      _ = uEdgeFin (otherVertex m v₂ r₂) v₂ (otherVertex_ne m v₂ r₂) :=
            uEdgeFin_congr _ _ hr₂.symm rfl
  have hb₁ := hs₁ r₁
  have hb₂ := hs₂ r₂
  rw [hedge] at hb₁
  have ht_eq : incTarget m v₁ r₁ = incTarget m v₂ r₂ := hb₁.symm.trans hb₂
  unfold incTarget at ht_eq
  rw [hr₁, hr₂] at ht_eq
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hnot : ¬ v₂ < v₁ := not_lt_of_gt hlt
    rw [decide_eq_false hnot, decide_eq_true hlt] at ht_eq
    exact Bool.false_ne_true ht_eq
  · have hnot : ¬ v₁ < v₂ := not_lt_of_gt hgt
    rw [decide_eq_true hgt, decide_eq_false hnot] at ht_eq
    exact Bool.noConfusion ht_eq

/-- The tournament sink Boolean function `Sink_m : Assignment (m.choose 2) → Bool`:
outputs `true` iff some vertex `v : Fin m` has all `m - 1` incident edges directed inward. -/
def sinkFn (m : Nat) (x : Assignment (m.choose 2)) : Bool :=
  decide (∃ v : Fin m, vertexSink m v x = true)

/-- **Disjoint-Sum Decomposition of `Sink_m` (`sink_eq_sum_vertexSink`):**
Over every ring `F`, `boolZeroOne F (sinkFn m) x = ∑ v : Fin m, boolZeroOne F (vertexSink m v) x`. -/
theorem sink_eq_sum_vertexSink (F : Type) [Ring F] (m : Nat)
    (x : Assignment (m.choose 2)) :
    boolZeroOne F (sinkFn m) x = ∑ v : Fin m, boolZeroOne F (vertexSink m v) x := by
  by_cases hs : ∃ v : Fin m, vertexSink m v x = true
  · obtain ⟨v₀, hv₀⟩ := hs
    have hsink : sinkFn m x = true := decide_eq_true ⟨v₀, hv₀⟩
    rw [boolZeroOne, hsink]
    simp only [ite_true]
    rw [Finset.sum_eq_single v₀]
    · simp [boolZeroOne, hv₀]
    · intro v _ hvne
      have hvf : vertexSink m v x = false := by
        cases h : vertexSink m v x
        · rfl
        · exact absurd (vertexSink_mutually_exclusive h hv₀) hvne
      simp [boolZeroOne, hvf]
    · intro hmem; exact absurd (Finset.mem_univ v₀) hmem
  · have hsink : sinkFn m x = false := decide_eq_false hs
    rw [boolZeroOne, hsink]
    simp only [Bool.false_eq_true, ite_false]
    symm
    refine Finset.sum_eq_zero fun v _ => ?_
    have hvf : vertexSink m v x = false := by
      cases h : vertexSink m v x
      · rfl
      · exact absurd ⟨v, h⟩ hs
    simp [boolZeroOne, hvf]

/-- For `m = 1`, `Sink_1` is identically `true` (the unique vertex has `0` incident edges). -/
theorem sinkFn_one (x : Assignment (Nat.choose 1 2)) : sinkFn 1 x = true := by
  apply decide_eq_true
  refine ⟨⟨0, by omega⟩, decide_eq_true fun r => Fin.elim0 r⟩

/-- For `m = 2`, `Sink_2` is identically `true` (one of the two vertices receives the single edge). -/
theorem sinkFn_two (x : Assignment (Nat.choose 2 2)) : sinkFn 2 x = true := by
  apply decide_eq_true
  cases hx : x ⟨0, by decide⟩
  · refine ⟨⟨0, by omega⟩, decide_eq_true fun r => ?_⟩
    have hr : r = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hr
    simpa [incEdge, otherVertex, uEdgeFin, edgeFin, edgeIdx, incTarget] using hx
  · refine ⟨⟨1, by omega⟩, decide_eq_true fun r => ?_⟩
    have hr : r = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hr
    simpa [incEdge, otherVertex, uEdgeFin, edgeFin, edgeIdx, incTarget] using hx

/-! ## Section 2: Exact Fourier Spectrum & Sparsity of `Sink_m` -/

/-- Embed a frequency vector `T : Assignment (m - 1)` on the star of `v` into `Assignment (m.choose 2)`. -/
def starLift (m : Nat) (v : Fin m) (T : Assignment (m - 1)) : Assignment (m.choose 2) :=
  fun e => decide (∃ r : Fin (m - 1), incEdge m v r = e ∧ T r = true)

/-- Evaluating `starLift m v T` at an incident edge `incEdge m v r` recovers `T r`. -/
theorem starLift_incEdge (m : Nat) (v : Fin m) (T : Assignment (m - 1)) (r : Fin (m - 1)) :
    starLift m v T (incEdge m v r) = T r := by
  unfold starLift
  cases hTr : T r
  · apply decide_eq_false
    rintro ⟨r', hr', hTr'⟩
    have := incEdge_injective m v hr'
    subst this
    rw [hTr] at hTr'
    exact Bool.false_ne_true hTr'
  · exact decide_eq_true ⟨r, rfl, hTr⟩

/-- `starLift m v T` vanishes on every edge outside the star of `v`. -/
theorem starLift_outside (m : Nat) (v : Fin m) (T : Assignment (m - 1))
    (e : Fin (m.choose 2)) (hout : ∀ r : Fin (m - 1), incEdge m v r ≠ e) :
    starLift m v T e = false := by
  unfold starLift
  apply decide_eq_false
  rintro ⟨r, hr, _⟩
  exact hout r hr

/-- `starLift m v` is injective on `Assignment (m - 1)`. -/
theorem starLift_injective (m : Nat) (v : Fin m) :
    Function.Injective (starLift m v) := by
  intro T₁ T₂ heq
  funext r
  have h := congrFun heq (incEdge m v r)
  simpa [starLift_incEdge] using h

/-- `starLift m v` maps `vecZero (m - 1)` to `vecZero (m.choose 2)`. -/
theorem starLift_zero (m : Nat) (v : Fin m) :
    starLift m v (vecZero (m - 1)) = vecZero (m.choose 2) := by
  funext e
  simp [starLift, vecZero]

/-- `f2Dot` pullback identity along `incEdge m v`:
`f2Dot (starLift m v T) x = f2Dot T (fun r => x (incEdge m v r))`. -/
theorem f2Dot_starLift (m : Nat) (v : Fin m) (T : Assignment (m - 1))
    (x : Assignment (m.choose 2)) :
    f2Dot (starLift m v T) x = f2Dot T (fun r => x (incEdge m v r)) := by
  unfold f2Dot dotProduct vecZMod
  apply congrArg (fun z : ZMod 2 => decide (z = 1))
  let emb : Fin (m - 1) ↪ Fin (m.choose 2) := ⟨incEdge m v, incEdge_injective m v⟩
  have hsub : (Finset.univ.map emb) ⊆ (Finset.univ : Finset (Fin (m.choose 2))) :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [emb, starLift_incEdge]
  · intro e _ hnot
    have hout : ∀ r : Fin (m - 1), incEdge m v r ≠ e := by
      intro r hr
      apply hnot
      exact Finset.mem_map.mpr ⟨r, Finset.mem_univ r, hr⟩
    simp [starLift_outside m v T e hout]

/-- Walsh character pullback identity along `incShiftVec m v`:
`walshCharF ℝ T (incShiftVec m v x) = walshCharF ℝ T (incTarget m v) * walshCharF ℝ (starLift m v T) x`. -/
theorem walshCharF_incShiftVec (m : Nat) (v : Fin m) (T : Assignment (m - 1))
    (x : Assignment (m.choose 2)) :
    walshCharF ℝ T (incShiftVec m v x) =
      walshCharF ℝ T (incTarget m v) * walshCharF ℝ (starLift m v T) x := by
  have h1 : incShiftVec m v x = vecXor (fun r => x (incEdge m v r)) (incTarget m v) := rfl
  rw [h1, ← walshCharF_mul_right, mul_comm]
  congr 1
  unfold walshCharF
  rw [f2Dot_starLift]

/-- Exact Fourier expansion of `zeroInd k`:
`boolZeroOne ℝ (zeroInd k) z = ((2 : ℝ) ^ k)⁻¹ * ∑ T : Assignment k, walshCharF ℝ T z`. -/
theorem boolZeroOne_zeroInd_eq_walsh_avg (k : Nat) (z : Assignment k) :
    boolZeroOne ℝ (zeroInd k) z =
      ((2 : ℝ) ^ k)⁻¹ * ∑ T : Assignment k, walshCharF ℝ T z := by
  have hsum : (∑ T : Assignment k, walshCharF ℝ T z) =
      if z = vecZero k then (2 : ℝ) ^ k else 0 := by
    have hcomm : (∑ T : Assignment k, walshCharF ℝ T z) =
        ∑ T : Assignment k, walshCharF ℝ z T :=
      Finset.sum_congr rfl fun T _ => walshCharF_comm ℝ T z
    rw [hcomm]
    exact sum_walshCharF (F := ℝ) (by norm_num) k z
  rw [hsum]
  have hpow : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  by_cases hz : z = vecZero k
  · simp [boolZeroOne, zeroInd, hz]
  · simp [boolZeroOne, zeroInd, hz]

/-- Exact Fourier coefficients of `vertexSink m v`: supported strictly on the star of `v`,
with magnitude `2^{-(m - 1)}` and sign `walshCharF ℝ T (incTarget m v)`. -/
theorem fourierCoeff_vertexSink (m : Nat) (v : Fin m) (S : Assignment (m.choose 2)) :
    fourierCoeff ℝ (boolZeroOne ℝ (vertexSink m v)) S =
      ((2 : ℝ) ^ (m - 1))⁻¹ *
        ∑ T : Assignment (m - 1),
          if starLift m v T = S then walshCharF ℝ T (incTarget m v) else 0 := by
  have hexp : boolZeroOne ℝ (vertexSink m v) =
      fun x => ((2 : ℝ) ^ (m - 1))⁻¹ *
        ∑ T : Assignment (m - 1),
          walshCharF ℝ T (incTarget m v) * walshCharF ℝ (starLift m v T) x := by
    funext x
    have hb : boolZeroOne ℝ (vertexSink m v) x =
        boolZeroOne ℝ (zeroInd (m - 1)) (incShiftVec m v x) := by
      unfold boolZeroOne; rw [vertexSink_eq_zeroInd_incShiftVec]
    rw [hb, boolZeroOne_zeroInd_eq_walsh_avg]
    congr 1
    refine Finset.sum_congr rfl fun T _ => walshCharF_incShiftVec m v T x
  rw [hexp, fourierCoeff_smul]
  congr 1
  have hlin : ∀ (s : Finset (Assignment (m - 1))),
      fourierCoeff ℝ (fun x => ∑ T ∈ s, walshCharF ℝ T (incTarget m v) *
        walshCharF ℝ (starLift m v T) x) S =
      ∑ T ∈ s, walshCharF ℝ T (incTarget m v) *
        fourierCoeff ℝ (walshCharF ℝ (starLift m v T)) S := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simp [fourierCoeff]
    | @insert a s' ha ih =>
        have hfun : (fun x => ∑ T ∈ insert a s',
            walshCharF ℝ T (incTarget m v) * walshCharF ℝ (starLift m v T) x) =
            (fun x => walshCharF ℝ a (incTarget m v) * walshCharF ℝ (starLift m v a) x +
              ∑ T ∈ s', walshCharF ℝ T (incTarget m v) * walshCharF ℝ (starLift m v T) x) := by
          funext x; exact Finset.sum_insert ha
        rw [hfun, fourierCoeff_add, fourierCoeff_smul, ih, Finset.sum_insert ha]
  rw [hlin Finset.univ]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [fourierCoeff_walshChar (F := ℝ) (by norm_num)]
  by_cases h : starLift m v T = S
  · simp [h]
  · have h' : S ≠ starLift m v T := Ne.symm h
    simp [h, h']

/-- Predicate that frequency `S : Assignment (m.choose 2)` is supported inside the star of vertex `v`. -/
def InStar (m : Nat) (v : Fin m) (S : Assignment (m.choose 2)) : Prop :=
  ∀ e : Fin (m.choose 2), S e = true → ∃ r : Fin (m - 1), incEdge m v r = e

/-- `S` lies in `InStar m v` iff `S = starLift m v T` for some `T : Assignment (m - 1)`. -/
theorem inStar_iff_exists_starLift (m : Nat) (v : Fin m) (S : Assignment (m.choose 2)) :
    InStar m v S ↔ ∃ T : Assignment (m - 1), starLift m v T = S := by
  constructor
  · intro hS
    refine ⟨fun r => S (incEdge m v r), ?_⟩
    funext e
    by_cases he : ∃ r : Fin (m - 1), incEdge m v r = e
    · obtain ⟨r, rfl⟩ := he
      exact starLift_incEdge m v (fun r => S (incEdge m v r)) r
    · push Not at he
      rw [starLift_outside m v _ e he]
      cases hSe : S e
      · rfl
      · obtain ⟨r, hr⟩ := hS e hSe
        exact absurd hr (he r)
  · rintro ⟨T, rfl⟩ e hTe
    unfold starLift at hTe
    obtain ⟨r, hr, _⟩ := of_decide_eq_true hTe
    exact ⟨r, hr⟩

/-- Hamming weight (number of `true` coordinates) of `S : Assignment n`. -/
def hammingWeight {n : Nat} (S : Assignment n) : Nat :=
  (Finset.univ.filter fun i : Fin n => S i = true).card

/-- `hammingWeight S = 0` iff `S = vecZero n`. -/
theorem hammingWeight_eq_zero_iff {n : Nat} (S : Assignment n) :
    hammingWeight S = 0 ↔ S = vecZero n := by
  unfold hammingWeight vecZero
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i
    have hi := h (Finset.mem_univ i)
    cases hSi : S i
    · rfl
    · exact absurd hSi hi
  · intro h i _; rw [h]; exact Bool.false_ne_true

/-- Two distinct vertex stars intersect in at most one edge: if `S` has Hamming weight `≥ 2` and
lies in both `InStar m v₁` and `InStar m v₂`, then `v₁ = v₂`. -/
theorem inStar_unique_of_weight_ge_two {m : Nat} {v₁ v₂ : Fin m}
    {S : Assignment (m.choose 2)} (hw : 2 ≤ hammingWeight S)
    (h₁ : InStar m v₁ S) (h₂ : InStar m v₂ S) : v₁ = v₂ := by
  by_contra hne
  have hgt : 1 < (Finset.univ.filter fun e : Fin (m.choose 2) => S e = true).card := by
    unfold hammingWeight at hw; omega
  obtain ⟨e₁, he₁, e₂, he₂, hene⟩ := Finset.one_lt_card.mp hgt
  have hSe₁ : S e₁ = true := (Finset.mem_filter.mp he₁).2
  have hSe₂ : S e₂ = true := (Finset.mem_filter.mp he₂).2
  obtain ⟨r₁a, hr₁a⟩ := h₁ e₁ hSe₁
  obtain ⟨r₁b, hr₁b⟩ := h₂ e₁ hSe₁
  obtain ⟨r₂a, hr₂a⟩ := h₁ e₂ hSe₂
  obtain ⟨r₂b, hr₂b⟩ := h₂ e₂ hSe₂
  have heq1 : incEdge m v₁ r₁a = incEdge m v₂ r₁b := hr₁a.trans hr₁b.symm
  have heq2 : incEdge m v₁ r₂a = incEdge m v₂ r₂b := hr₂a.trans hr₂b.symm
  have h1 := (uEdgeFin_eq_iff (otherVertex_ne m v₁ r₁a) (otherVertex_ne m v₂ r₁b)).mp heq1
  have h2 := (uEdgeFin_eq_iff (otherVertex_ne m v₁ r₂a) (otherVertex_ne m v₂ r₂b)).mp heq2
  have hu₁ : otherVertex m v₁ r₁a = v₂ := by
    rcases h1 with ⟨_, hvv⟩ | ⟨hu, _⟩
    · exact absurd hvv hne
    · exact hu
  have hu₂ : otherVertex m v₁ r₂a = v₂ := by
    rcases h2 with ⟨_, hvv⟩ | ⟨hu, _⟩
    · exact absurd hvv hne
    · exact hu
  have hr_eq : r₁a = r₂a := otherVertex_injective m v₁ (hu₁.trans hu₂.symm)
  exact hene (hr₁a.symm.trans (by rw [hr_eq]; exact hr₂a))

/-- Exact Fourier coefficient of `Sink_m` at the zero frequency: `m / 2^{m - 1}`. -/
theorem fourierCoeff_sinkFn_zero (m : Nat) :
    fourierCoeff ℝ (boolZeroOne ℝ (sinkFn m)) (vecZero (m.choose 2)) =
      (m : ℝ) / (2 : ℝ) ^ (m - 1) := by
  have hsum : boolZeroOne ℝ (sinkFn m) =
      fun x => ∑ v : Fin m, boolZeroOne ℝ (vertexSink m v) x := by
    funext x; exact sink_eq_sum_vertexSink ℝ m x
  rw [hsum]
  have hlin : ∀ (s : Finset (Fin m)),
      fourierCoeff ℝ (fun x => ∑ v ∈ s, boolZeroOne ℝ (vertexSink m v) x) (vecZero (m.choose 2)) =
      ∑ v ∈ s, fourierCoeff ℝ (boolZeroOne ℝ (vertexSink m v)) (vecZero (m.choose 2)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [fourierCoeff]
    | @insert a s' ha ih =>
        have hf : (fun x => ∑ v ∈ insert a s', boolZeroOne ℝ (vertexSink m v) x) =
            (fun x => boolZeroOne ℝ (vertexSink m a) x +
              ∑ v ∈ s', boolZeroOne ℝ (vertexSink m v) x) := by
          funext x; exact Finset.sum_insert ha
        rw [hf, fourierCoeff_add, ih, Finset.sum_insert ha]
  rw [hlin Finset.univ]
  have hterm : ∀ v : Fin m,
      fourierCoeff ℝ (boolZeroOne ℝ (vertexSink m v)) (vecZero (m.choose 2)) =
        ((2 : ℝ) ^ (m - 1))⁻¹ := by
    intro v
    rw [fourierCoeff_vertexSink]
    rw [Finset.sum_eq_single (vecZero (m - 1))]
    · simp only [starLift_zero, ite_true]
      have hwc : walshCharF ℝ (vecZero (m - 1)) (incTarget m v) = 1 := by
        simp [walshCharF, f2Dot, dotProduct, vecZMod, vecZero, walshSignF]
      rw [hwc, mul_one]
    · intro T _ hTne
      have hne : starLift m v T ≠ vecZero (m.choose 2) := fun heq =>
        hTne (starLift_injective m v (heq.trans (starLift_zero m v).symm))
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hterm]
  simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Linear expansion of `fourierCoeff` over `sinkFn m`. -/
theorem fourierCoeff_sinkFn_eq_sum (m : Nat) (S : Assignment (m.choose 2)) :
    fourierCoeff ℝ (boolZeroOne ℝ (sinkFn m)) S =
      ∑ v : Fin m, fourierCoeff ℝ (boolZeroOne ℝ (vertexSink m v)) S := by
  have hsum : boolZeroOne ℝ (sinkFn m) =
      fun x => ∑ v : Fin m, boolZeroOne ℝ (vertexSink m v) x := by
    funext x; exact sink_eq_sum_vertexSink ℝ m x
  rw [hsum]
  have hlin : ∀ (s : Finset (Fin m)),
      fourierCoeff ℝ (fun x => ∑ v ∈ s, boolZeroOne ℝ (vertexSink m v) x) S =
      ∑ v ∈ s, fourierCoeff ℝ (boolZeroOne ℝ (vertexSink m v)) S := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [fourierCoeff]
    | @insert a s' ha ih =>
        have hf : (fun x => ∑ v ∈ insert a s', boolZeroOne ℝ (vertexSink m v) x) =
            (fun x => boolZeroOne ℝ (vertexSink m a) x +
              ∑ v ∈ s', boolZeroOne ℝ (vertexSink m v) x) := by
          funext x; exact Finset.sum_insert ha
        rw [hf, fourierCoeff_add, ih, Finset.sum_insert ha]
  exact hlin Finset.univ

/-- `f2Dot (vecUnit n i) v = v i`. -/
theorem f2Dot_vecUnit {n : Nat} (i : Fin n) (v : Assignment n) :
    f2Dot (vecUnit n i) v = v i := by
  unfold f2Dot dotProduct vecZMod vecUnit
  rw [Finset.sum_eq_single i]
  · cases v i <;> simp
  · intro b _ hb; simp [hb]
  · intro hm; exact absurd (Finset.mem_univ i) hm

/-- **Exact Degree-1 Fourier Cancellation (`fourierCoeff_sinkFn_weight_one`):**
Every weight-`1` frequency `S = vecUnit (m.choose 2) e` cancels identically between the two
endpoints of edge `e`, giving `fourierCoeff ℝ (boolZeroOne ℝ (sinkFn m)) S = 0`. -/
theorem fourierCoeff_sinkFn_weight_one (m : Nat) (e : Fin (m.choose 2)) :
    fourierCoeff ℝ (boolZeroOne ℝ (sinkFn m)) (vecUnit (m.choose 2) e) = 0 := by
  rw [fourierCoeff_sinkFn_eq_sum]
  obtain ⟨u, w, huw, hedge⟩ := exists_edgeFin_eq e
  have huw_ne : u ≠ w := ne_of_lt huw
  obtain ⟨ru, hru⟩ := exists_otherVertex_eq huw_ne.symm
  obtain ⟨rw_, hrw⟩ := exists_otherVertex_eq huw_ne
  have huEdge_uw : uEdgeFin u w huw_ne = e := by
    unfold uEdgeFin
    simp only [huw, dite_true]
    exact hedge
  have hinc_u : incEdge m u ru = e := by
    unfold incEdge
    calc
      uEdgeFin (otherVertex m u ru) u (otherVertex_ne m u ru)
          = uEdgeFin w u huw_ne.symm := uEdgeFin_congr _ _ hru rfl
      _ = uEdgeFin u w huw_ne := uEdgeFin_symm w u huw_ne.symm
      _ = e := huEdge_uw
  have hinc_w : incEdge m w rw_ = e := by
    unfold incEdge
    calc
      uEdgeFin (otherVertex m w rw_) w (otherVertex_ne m w rw_)
          = uEdgeFin u w huw_ne := uEdgeFin_congr _ _ hrw rfl
      _ = e := huEdge_uw
  have hstar_u : starLift m u (vecUnit (m - 1) ru) = vecUnit (m.choose 2) e := by
    funext e'
    unfold starLift vecUnit
    by_cases he' : e' = e
    · subst he'
      simp [hinc_u]
    · have hne_inc : incEdge m u ru ≠ e' := fun h => he' (h.symm.trans hinc_u)
      simp [he', hne_inc]
  have hstar_w : starLift m w (vecUnit (m - 1) rw_) = vecUnit (m.choose 2) e := by
    funext e'
    unfold starLift vecUnit
    by_cases he' : e' = e
    · subst he'
      simp [hinc_w]
    · have hne_inc : incEdge m w rw_ ≠ e' := fun h => he' (h.symm.trans hinc_w)
      simp [he', hne_inc]
  have hother : ∀ v : Fin m, v ≠ u → v ≠ w →
      fourierCoeff ℝ (boolZeroOne ℝ (vertexSink m v)) (vecUnit (m.choose 2) e) = 0 := by
    intro v hvu hvw
    rw [fourierCoeff_vertexSink]
    have hsum0 : (∑ T : Assignment (m - 1),
        if starLift m v T = vecUnit (m.choose 2) e then walshCharF ℝ T (incTarget m v) else 0) = 0 := by
      refine Finset.sum_eq_zero fun T _ => ?_
      have hne : starLift m v T ≠ vecUnit (m.choose 2) e := by
        intro heq
        have hTe : starLift m v T e = true := by rw [heq]; simp [vecUnit]
        unfold starLift at hTe
        obtain ⟨r, hr, _⟩ := of_decide_eq_true hTe
        have hpair : uEdgeFin (otherVertex m v r) v (otherVertex_ne m v r) =
            uEdgeFin u w huw_ne := hr.trans huEdge_uw.symm
        have hres := (uEdgeFin_eq_iff (otherVertex_ne m v r) huw_ne).mp hpair
        rcases hres with ⟨_, hvw'⟩ | ⟨_, hvu'⟩
        · exact hvw hvw'
        · exact hvu hvu'
      simp [hne]
    rw [hsum0, mul_zero]
  have hsum_pair :
      (∑ v : Fin m, fourierCoeff ℝ (boolZeroOne ℝ (vertexSink m v)) (vecUnit (m.choose 2) e)) =
      fourierCoeff ℝ (boolZeroOne ℝ (vertexSink m u)) (vecUnit (m.choose 2) e) +
      fourierCoeff ℝ (boolZeroOne ℝ (vertexSink m w)) (vecUnit (m.choose 2) e) := by
    have hsub : ({u, w} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair huw_ne]
    · intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact hother v hv.1 hv.2
  rw [hsum_pair]
  have hf_u : fourierCoeff ℝ (boolZeroOne ℝ (vertexSink m u)) (vecUnit (m.choose 2) e) =
      ((2 : ℝ) ^ (m - 1))⁻¹ := by
    rw [fourierCoeff_vertexSink]
    rw [Finset.sum_eq_single (vecUnit (m - 1) ru)]
    · simp only [hstar_u, ite_true]
      have htar : incTarget m u ru = false := by
        unfold incTarget; rw [hru]; exact decide_eq_false (not_lt_of_gt huw)
      rw [walshCharF, f2Dot_vecUnit, htar]
      simp [walshSignF]
    · intro T _ hTne
      have hne : starLift m u T ≠ vecUnit (m.choose 2) e := fun heq =>
        hTne (starLift_injective m u (heq.trans hstar_u.symm))
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hf_w : fourierCoeff ℝ (boolZeroOne ℝ (vertexSink m w)) (vecUnit (m.choose 2) e) =
      -((2 : ℝ) ^ (m - 1))⁻¹ := by
    rw [fourierCoeff_vertexSink]
    rw [Finset.sum_eq_single (vecUnit (m - 1) rw_)]
    · simp only [hstar_w, ite_true]
      have htar : incTarget m w rw_ = true := by
        unfold incTarget; rw [hrw]; exact decide_eq_true huw
      rw [walshCharF, f2Dot_vecUnit, htar]
      simp [walshSignF]
    · intro T _ hTne
      have hne : starLift m w T ≠ vecUnit (m.choose 2) e := fun heq =>
        hTne (starLift_injective m w (heq.trans hstar_w.symm))
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hf_u, hf_w, add_neg_cancel]

/-- Exact characterization of the Fourier support of `Sink_m` for `m ≥ 1`:
`S ∈ fourierSupport ℝ (boolZeroOne ℝ (sinkFn m))` iff `S = vecZero (m.choose 2)` or
`2 ≤ hammingWeight S ∧ ∃ v : Fin m, InStar m v S`. -/
theorem mem_fourierSupport_sinkFn_iff {m : Nat} (hm : 1 ≤ m) (S : Assignment (m.choose 2)) :
    S ∈ fourierSupport ℝ (boolZeroOne ℝ (sinkFn m)) ↔
      S = vecZero (m.choose 2) ∨ (2 ≤ hammingWeight S ∧ ∃ v : Fin m, InStar m v S) := by
  rw [mem_fourierSupport]
  by_cases hw0 : hammingWeight S = 0
  · have hSz : S = vecZero (m.choose 2) := (hammingWeight_eq_zero_iff S).mp hw0
    subst hSz
    rw [fourierCoeff_sinkFn_zero]
    have hpos : (0 : ℝ) < (m : ℝ) / (2 : ℝ) ^ (m - 1) := by positivity
    simp [ne_of_gt hpos]
  · by_cases hw1 : hammingWeight S = 1
    · have hcard : (Finset.univ.filter fun e : Fin (m.choose 2) => S e = true).card = 1 := hw1
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
      have hSu : S = vecUnit (m.choose 2) e := by
        funext e'
        unfold vecUnit
        by_cases hee : e' = e
        · subst hee
          have hmem : e' ∈ Finset.univ.filter (fun i : Fin (m.choose 2) => S i = true) := by
            rw [he]; exact Finset.mem_singleton_self e'
          simp [(Finset.mem_filter.mp hmem).2]
        · have hnot : e' ∉ Finset.univ.filter (fun i : Fin (m.choose 2) => S i = true) := by
            rw [he]; simp [hee]
          have hne : S e' ≠ true := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          cases hSe' : S e'
          · simp [hee]
          · exact absurd hSe' hne
      rw [hSu, fourierCoeff_sinkFn_weight_one]
      have hne0 : vecUnit (m.choose 2) e ≠ vecZero (m.choose 2) := by
        intro h; have := congrFun h e; simp [vecUnit, vecZero] at this
      have hnot2 : ¬ 2 ≤ hammingWeight (vecUnit (m.choose 2) e) := by rw [← hSu]; omega
      simp [hne0, hnot2]
    · have hw2 : 2 ≤ hammingWeight S := by omega
      have hne0 : S ≠ vecZero (m.choose 2) := fun h => hw0 ((hammingWeight_eq_zero_iff S).mpr h)
      simp only [hne0, false_or, hw2, true_and]
      rw [fourierCoeff_sinkFn_eq_sum]
      constructor
      · intro hne
        by_contra hno
        push Not at hno
        apply hne
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [fourierCoeff_vertexSink]
        have hz : (∑ T : Assignment (m - 1),
            if starLift m v T = S then walshCharF ℝ T (incTarget m v) else 0) = 0 := by
          refine Finset.sum_eq_zero fun T _ => ?_
          have hneq : starLift m v T ≠ S := fun heq =>
            hno v ((inStar_iff_exists_starLift m v S).mpr ⟨T, heq⟩)
          simp [hneq]
        rw [hz, mul_zero]
      · rintro ⟨v, hv⟩
        obtain ⟨T, hT⟩ := (inStar_iff_exists_starLift m v S).mp hv
        rw [Finset.sum_eq_single v]
        · rw [fourierCoeff_vertexSink]
          rw [Finset.sum_eq_single T]
          · simp only [hT, ite_true]
            have hpow : ((2 : ℝ) ^ (m - 1))⁻¹ ≠ 0 := by positivity
            have hsign : walshCharF ℝ T (incTarget m v) ≠ 0 := by
              unfold walshCharF walshSignF; split_ifs <;> norm_num
            exact mul_ne_zero hpow hsign
          · intro T' _ hT'ne
            have hneq : starLift m v T' ≠ S := fun heq =>
              hT'ne (starLift_injective m v (heq.trans hT.symm))
            simp [hneq]
          · intro hm; exact absurd (Finset.mem_univ T) hm
        · intro v' _ hv'ne
          rw [fourierCoeff_vertexSink]
          have hz : (∑ T' : Assignment (m - 1),
              if starLift m v' T' = S then walshCharF ℝ T' (incTarget m v') else 0) = 0 := by
            refine Finset.sum_eq_zero fun T' _ => ?_
            have hneq : starLift m v' T' ≠ S := fun heq =>
              hv'ne (inStar_unique_of_weight_ge_two hw2
                ((inStar_iff_exists_starLift m v' S).mpr ⟨T', heq⟩) hv)
            simp [hneq]
          rw [hz, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ v) hm

/-- `hammingWeight (starLift m v T) = hammingWeight T`. -/
theorem hammingWeight_starLift (m : Nat) (v : Fin m) (T : Assignment (m - 1)) :
    hammingWeight (starLift m v T) = hammingWeight T := by
  unfold hammingWeight
  let emb : Fin (m - 1) ↪ Fin (m.choose 2) := ⟨incEdge m v, incEdge_injective m v⟩
  have hset : (Finset.univ.filter fun e : Fin (m.choose 2) => starLift m v T e = true) =
      (Finset.univ.filter fun r : Fin (m - 1) => T r = true).map emb := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h
      unfold starLift at h
      obtain ⟨r, hr, hTr⟩ := of_decide_eq_true h
      exact ⟨r, hTr, hr⟩
    · rintro ⟨r, hTr, rfl⟩
      rw [starLift_incEdge]; exact hTr
  rw [hset, Finset.card_map]

/-- Cardinality of weight-`≥ 2` vectors in `Assignment k` is `2 ^ k - (k + 1)`. -/
theorem card_weight_ge_two (k : Nat) :
    (Finset.univ.filter fun T : Assignment k => 2 ≤ hammingWeight T).card = 2 ^ k - (k + 1) := by
  let S0 : Finset (Assignment k) := {vecZero k}
  let S1 : Finset (Assignment k) := Finset.univ.image (vecUnit k)
  let S2 : Finset (Assignment k) := Finset.univ.filter fun T : Assignment k => 2 ≤ hammingWeight T
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have := congrFun hi i
    simp [vecUnit, vecZero] at this
  have hdisj012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro T hT hT2
    have hw2 : 2 ≤ hammingWeight T := (Finset.mem_filter.mp hT2).2
    rcases Finset.mem_union.mp hT with h0 | h1
    · rw [Finset.mem_singleton.mp h0] at hw2
      have : hammingWeight (vecZero k) = 0 := (hammingWeight_eq_zero_iff _).mpr rfl
      omega
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      have hw1 : hammingWeight (vecUnit k i) = 1 := by
        unfold hammingWeight vecUnit
        have : (Finset.univ.filter fun j : Fin k => decide (j = i) = true) = {i} := by
          ext j; simp
        rw [this, Finset.card_singleton]
      omega
  have hunion : (S0 ∪ S1) ∪ S2 = Finset.univ := by
    ext T
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hw0 : hammingWeight T = 0
    · exact Or.inl (Or.inl (Finset.mem_singleton.mpr ((hammingWeight_eq_zero_iff T).mp hw0)))
    · by_cases hw1 : hammingWeight T = 1
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hw1
        have hTu : T = vecUnit k i := by
          funext j
          unfold vecUnit
          by_cases hji : j = i
          · subst hji
            have hm : j ∈ Finset.univ.filter (fun r : Fin k => T r = true) := by
              rw [hi]; exact Finset.mem_singleton_self j
            simp [(Finset.mem_filter.mp hm).2]
          · have hm : j ∉ Finset.univ.filter (fun r : Fin k => T r = true) := by
              rw [hi]; simp [hji]
            have hne : T j ≠ true := fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            cases hTj : T j
            · simp [hji]
            · exact absurd hTj hne
        exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hTu.symm⟩))
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hcard_u : S1.card = k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have := congrFun hij i
      simp [vecUnit] at this
      exact this
  have htot : (S0.card + S1.card) + S2.card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012, hunion]
    simp [Assignment]
  rw [Finset.card_singleton, hcard_u] at htot
  dsimp only [S2] at htot ⊢
  omega

/-- **Exact Closed-Form Fourier Sparsity of `Sink_m` (`fourierSparsity_sinkFn`):**
For every `m ≥ 1`, `fourierSparsity ℝ (boolZeroOne ℝ (sinkFn m)) = 1 + m * (2 ^ (m - 1) - m)`. -/
theorem fourierSparsity_sinkFn {m : Nat} (hm : 1 ≤ m) :
    fourierSparsity ℝ (boolZeroOne ℝ (sinkFn m)) = 1 + m * (2 ^ (m - 1) - m) := by
  classical
  let starHigh : Fin m → Finset (Assignment (m.choose 2)) := fun v =>
    (Finset.univ.filter fun T : Assignment (m - 1) => 2 ≤ hammingWeight T).image (starLift m v)
  have hsupp : fourierSupport ℝ (boolZeroOne ℝ (sinkFn m)) =
      insert (vecZero (m.choose 2)) (Finset.univ.biUnion starHigh) := by
    ext S
    rw [mem_fourierSupport_sinkFn_iff hm, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro (rfl | ⟨hw, v, hv⟩)
      · exact Or.inl rfl
      · right
        obtain ⟨T, rfl⟩ := (inStar_iff_exists_starLift m v S).mp hv
        refine ⟨v, Finset.mem_univ v, Finset.mem_image.mpr ⟨T, ?_, rfl⟩⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ T, by rwa [← hammingWeight_starLift m v T]⟩
    · rintro (rfl | ⟨v, _, hv⟩)
      · exact Or.inl rfl
      · right
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hv
        have hwT : 2 ≤ hammingWeight T := (Finset.mem_filter.mp hT).2
        refine ⟨by rw [hammingWeight_starLift]; exact hwT, v, ?_⟩
        exact (inStar_iff_exists_starLift m v _).mpr ⟨T, rfl⟩
  have hnotmem : vecZero (m.choose 2) ∉ Finset.univ.biUnion starHigh := by
    intro hmem
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.mp hv
    have hwT : 2 ≤ hammingWeight T := (Finset.mem_filter.mp hT).2
    have hTz : T = vecZero (m - 1) :=
      starLift_injective m v (hTeq.trans (starLift_zero m v).symm)
    rw [hTz] at hwT
    have : hammingWeight (vecZero (m - 1)) = 0 := (hammingWeight_eq_zero_iff _).mpr rfl
    omega
  have hpdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) starHigh := by
    intro v₁ _ v₂ _ hne
    change Disjoint (starHigh v₁) (starHigh v₂)
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hS₁
    obtain ⟨T₂, hT₂, hTeq⟩ := Finset.mem_image.mp hS₂
    have hw1 : 2 ≤ hammingWeight (starLift m v₁ T₁) := by
      rw [hammingWeight_starLift]; exact (Finset.mem_filter.mp hT₁).2
    have hin1 : InStar m v₁ (starLift m v₁ T₁) := (inStar_iff_exists_starLift _ _ _).mpr ⟨T₁, rfl⟩
    have hin2 : InStar m v₂ (starLift m v₁ T₁) :=
      (inStar_iff_exists_starLift _ _ _).mpr ⟨T₂, hTeq⟩
    exact hne (inStar_unique_of_weight_ge_two hw1 hin1 hin2)
  have hcard_v : ∀ v : Fin m, (starHigh v).card = 2 ^ (m - 1) - m := by
    intro v
    dsimp only [starHigh]
    rw [Finset.card_image_of_injective _ (starLift_injective m v), card_weight_ge_two]
    have hm1 : (m - 1) + 1 = m := by omega
    rw [hm1]
  change (fourierSupport ℝ (boolZeroOne ℝ (sinkFn m))).card = _
  rw [hsupp, Finset.card_insert_of_notMem hnotmem, Finset.card_biUnion hpdisj]
  simp_rw [hcard_v]
  simp [add_comm]

/-! ## Section 3: Kernel-Checked `decide` Witnesses for `Sink_3`, `Sink_4`, & `Sink_5` -/

/-- Depth-indexed complete binary tree over `α` of size `2 ^ k` (for depth-`k` kernel FWHT). -/
inductive BTree (α : Type) : Nat → Type
  | leaf : α → BTree α 0
  | node : {k : Nat} → BTree α k → BTree α k → BTree α (k + 1)

/-- Build a depth-`k` complete binary tree tabulating `f : Nat → Int` on `[offset, offset + 2^k)`. -/
def buildBTree (f : Nat → Int) : (k : Nat) → Nat → BTree Int k
  | 0, off => .leaf (f off)
  | k + 1, off => .node (buildBTree f k off) (buildBTree f k (off + 2 ^ k))

/-- Pointwise addition of two depth-`k` binary trees. -/
def btreeAdd : {k : Nat} → BTree Int k → BTree Int k → BTree Int k
  | 0, .leaf a, .leaf b => .leaf (a + b)
  | _ + 1, .node l₁ r₁, .node l₂ r₂ => .node (btreeAdd l₁ l₂) (btreeAdd r₁ r₂)

/-- Pointwise subtraction of two depth-`k` binary trees. -/
def btreeSub : {k : Nat} → BTree Int k → BTree Int k → BTree Int k
  | 0, .leaf a, .leaf b => .leaf (a - b)
  | _ + 1, .node l₁ r₁, .node l₂ r₂ => .node (btreeSub l₁ l₂) (btreeSub r₁ r₂)

/-- Depth-`k` Fast Walsh–Hadamard Transform on `BTree Int k` (recursion depth strictly `k`). -/
def fwhtTree : {k : Nat} → BTree Int k → BTree Int k
  | 0, .leaf a => .leaf a
  | _ + 1, .node l r =>
      let l' := fwhtTree l
      let r' := fwhtTree r
      .node (btreeAdd l' r') (btreeSub l' r')

/-- Count nonzero leaves of a `BTree Int k`. -/
def btreeCountNonzero : {k : Nat} → BTree Int k → Nat
  | 0, .leaf a => if a != 0 then 1 else 0
  | _ + 1, .node l r => btreeCountNonzero l + btreeCountNonzero r

/-- Computable bit-vector decoder from a natural number `mask < 2 ^ n` to `Assignment n`. -/
def natToAssign (n mask : Nat) : Assignment n :=
  fun i => decide ((mask >>> i.val) % 2 = 1)

/-- Bitmask of all edges incident to vertex `v` in a tournament on `m` vertices. -/
def starBitMask (m v : Nat) : Nat :=
  (List.range m).foldl (fun acc u =>
    if u < v then acc ||| (1 <<< edgeIdx u v)
    else if v < u then acc ||| (1 <<< edgeIdx v u)
    else acc) 0

/-- Bitmask of inward-target edges (`u < v`, requiring bit `1`) for vertex `v`. -/
def targetBitMask (m v : Nat) : Nat :=
  (List.range m).foldl (fun acc u =>
    if u < v then acc ||| (1 <<< edgeIdx u v) else acc) 0

/-- Precomputed `(starMask, targetMask)` pairs for all `m` vertices. -/
def vertexMasks (m : Nat) : List (Nat × Nat) :=
  (List.range m).map fun v => (starBitMask m v, targetBitMask m v)

/-- Fast bitmask evaluator for `Sink_m` given precomputed `vertexMasks m`. -/
def sinkMaskEval (ms : List (Nat × Nat)) (mask : Nat) : Bool :=
  ms.any fun p => (mask &&& p.1) == p.2

/-- Computable unnormalized Walsh spectrum size of `Sink_m` via balanced-tree FWHT. -/
def sinkSparsityFast (m : Nat) : Nat :=
  let n := m.choose 2
  let ms := vertexMasks m
  let tbl := buildBTree (fun mask => if sinkMaskEval ms mask then 1 else 0) n 0
  btreeCountNonzero (fwhtTree tbl)

/-- Popcount parity (XOR of bits `0..9`) of a natural number mask. -/
def parity10 (x : Nat) : Bool :=
  let a := Nat.xor x (x >>> 5)
  let b := Nat.xor a (a >>> 2)
  let c := Nat.xor b (b >>> 1)
  ((Nat.xor c (a >>> 4)) % 2 == 1)

/-- Exact signed star-Fourier contribution of vertex `(starMask, targetMask)` at frequency `S`:
`+1` if `S ⊆ starMask` with even overlap with `targetMask`, `-1` if odd overlap, `0` otherwise. -/
def starHatTerm (starMask targetMask S : Nat) : Int :=
  if (S &&& starMask) == S then
    if parity10 (S &&& targetMask) then -1 else 1
  else 0

/-- Exact unnormalized star-summed Fourier coefficient (divided by `2^{n - (m - 1)}`) of `Sink_m`
at frequency mask `S`. -/
def sinkStarHat (ms : List (Nat × Nat)) (S : Nat) : Int :=
  ms.foldl (fun acc p => acc + starHatTerm p.1 p.2 S) 0

/-- Count nonzero frequencies in `[off, off + 2^k)` via depth-`k` balanced recursion. -/
def countNonzeroRange (f : Nat → Int) : Nat → Nat → Nat
  | 0, off => if f off != 0 then 1 else 0
  | k + 1, off => countNonzeroRange f k off + countNonzeroRange f k (off + 2 ^ k)

/-- Fast computable Fourier sparsity of `Sink_m` via exact star-Fourier summation. -/
def sinkStarSparsity (m : Nat) : Nat :=
  let n := m.choose 2
  let ms := vertexMasks m
  countNonzeroRange (sinkStarHat ms) n 0

/-- Kernel-checked `decide` witness verifying `Sink_3` has exact Fourier sparsity `4` (both FWHT
and star-Fourier evaluator). -/
theorem sink3_sparsity_decide : sinkSparsityFast 3 = 4 ∧ sinkStarSparsity 3 = 4 := by
  decide

/-- Kernel-checked `decide` witness verifying `Sink_4` has exact Fourier sparsity `17` (both FWHT
and star-Fourier evaluator). -/
theorem sink4_sparsity_decide : sinkSparsityFast 4 = 17 ∧ sinkStarSparsity 4 = 17 := by
  decide

/-- Kernel-checked `decide` witness verifying `Sink_5` has exact Fourier sparsity `56`. -/
theorem sink5_sparsity_decide : sinkStarSparsity 5 = 56 := by
  decide

/-- Exact `fourierSparsity` values `4, 17, 56` for `Sink_3`, `Sink_4`, and `Sink_5` deduced directly
from `fourierSparsity_sinkFn` and matching the FWHT `decide` witnesses. -/
theorem sink345_exact_sparsities :
    fourierSparsity ℝ (boolZeroOne ℝ (sinkFn 3)) = 4 ∧
    fourierSparsity ℝ (boolZeroOne ℝ (sinkFn 4)) = 17 ∧
    fourierSparsity ℝ (boolZeroOne ℝ (sinkFn 5)) = 56 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fourierSparsity_sinkFn (by omega)]; decide
  · rw [fourierSparsity_sinkFn (by omega)]; decide
  · rw [fourierSparsity_sinkFn (by omega)]; decide

/-! ## Section 4: `𝔽₂`-Linear Parity-Hash `L_∞` Fourier Approximation of `AND_k` & `Sink_m` -/

/-- `𝔽₂`-linear combination `∑_{r : Fin t} u_r · A_r` in `Assignment k`. -/
def hashComb {k t : Nat} (A : Fin t → Assignment k) (u : Assignment t) : Assignment k :=
  fun i => decide (((∑ r : Fin t, vecZMod u r * vecZMod (A r) i) : ZMod 2) = 1)

/-- Indicator cast of `v : ZMod 2` back to `v` via `decide (v = 1)`. -/
private theorem zmod2_ite_decide_eq (v : ZMod 2) :
    (if decide (v = 1) = true then (1 : ZMod 2) else 0) = v := by
  by_cases hv : v = 1
  · simp [hv]
  · have hlt := ZMod.val_lt v
    have hne1 : v.val ≠ 1 := fun h => hv (by rw [← ZMod.natCast_zmod_val v, h]; simp)
    have hv0 : v = 0 := by rw [← ZMod.natCast_zmod_val v, show v.val = 0 by omega]; simp
    simp [hv0]

/-- Bilinearity of `f2Dot` with `hashComb`:
`f2Dot (hashComb A u) z = f2Dot u (fun r => f2Dot (A r) z)`. -/
theorem f2Dot_hashComb {k t : Nat} (A : Fin t → Assignment k) (u : Assignment t)
    (z : Assignment k) :
    f2Dot (hashComb A u) z = f2Dot u (fun r => f2Dot (A r) z) := by
  unfold f2Dot dotProduct hashComb
  apply congrArg (fun w : ZMod 2 => decide (w = 1))
  have h1 : ∀ i : Fin k,
      vecZMod (fun j => decide ((∑ r : Fin t, vecZMod u r * vecZMod (A r) j) = 1)) i * vecZMod z i =
      (∑ r : Fin t, vecZMod u r * vecZMod (A r) i) * vecZMod z i := by
    intro i
    change (if decide ((∑ r : Fin t, vecZMod u r * vecZMod (A r) i) = 1) = true
      then (1 : ZMod 2) else 0) * vecZMod z i = _
    rw [zmod2_ite_decide_eq]
  have h2 : ∀ r : Fin t,
      vecZMod u r *
        vecZMod (fun r' => decide ((∑ i : Fin k, vecZMod (A r') i * vecZMod z i) = 1)) r =
      vecZMod u r * (∑ i : Fin k, vecZMod (A r) i * vecZMod z i) := by
    intro r
    change vecZMod u r *
      (if decide ((∑ i : Fin k, vecZMod (A r) i * vecZMod z i) = 1) = true
        then (1 : ZMod 2) else 0) = _
    rw [zmod2_ite_decide_eq]
  simp_rw [h1, h2, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Real indicator of the kernel `{z | ∀ r, ⟨A_r, z⟩ = 0}` of a `t × k` binary hash matrix `A`. -/
def parityHashInd {k t : Nat} (A : Fin t → Assignment k) (z : Assignment k) : ℝ :=
  if ∀ r : Fin t, f2Dot (A r) z = false then 1 else 0

/-- Exact `2^t`-term Walsh–Hadamard expansion of `parityHashInd A`:
`parityHashInd A z = (2^t)⁻¹ * ∑ u : Assignment t, walshCharF ℝ (hashComb A u) z`. -/
theorem parityHashInd_eq_walsh_avg {k t : Nat} (A : Fin t → Assignment k) (z : Assignment k) :
    parityHashInd A z =
      ((2 : ℝ) ^ t)⁻¹ * ∑ u : Assignment t, walshCharF ℝ (hashComb A u) z := by
  let hv : Assignment t := fun r => f2Dot (A r) z
  have hchar : ∀ u : Assignment t,
      walshCharF ℝ (hashComb A u) z = walshCharF ℝ hv u := by
    intro u
    unfold walshCharF
    rw [f2Dot_hashComb, f2Dot_comm]
  simp_rw [hchar]
  rw [sum_walshCharF (F := ℝ) (by norm_num) t hv]
  have hpow : ((2 : ℝ) ^ t) ≠ 0 := by positivity
  by_cases h0 : hv = vecZero t
  · have hall : ∀ r : Fin t, f2Dot (A r) z = false := fun r => congrFun h0 r
    simp [parityHashInd, hall, h0]
  · have hnall : ¬ ∀ r : Fin t, f2Dot (A r) z = false := fun hall =>
      h0 (funext hall)
    simp [parityHashInd, hnall, h0]

/-- `parityHashInd A` is nonnegative and bounded by `1`, equaling `1` at `vecZero k`. -/
theorem parityHashInd_props {k t : Nat} (A : Fin t → Assignment k) :
    parityHashInd A (vecZero k) = 1 ∧
    ∀ z : Assignment k, 0 ≤ parityHashInd A z ∧ parityHashInd A z ≤ 1 := by
  refine ⟨?_, fun z => ?_⟩
  · have hall : ∀ r : Fin t, f2Dot (A r) (vecZero k) = false := by
      intro r; simp [f2Dot, dotProduct, vecZMod, vecZero]
    simp [parityHashInd, hall]
  · unfold parityHashInd
    split_ifs <;> norm_num

/-- Fourier sparsity of a finite linear combination of Walsh characters is at most the size of the
index set. -/
theorem fourierSparsity_walsh_sum_le {n : Nat} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (freq : ι → Assignment n) :
    fourierSparsity ℝ (fun x => ∑ i ∈ s, c i * walshCharF ℝ (freq i) x) ≤ s.card := by
  classical
  have hsub : fourierSupport ℝ (fun x => ∑ i ∈ s, c i * walshCharF ℝ (freq i) x) ⊆
      s.image freq := by
    intro S hS
    rw [mem_fourierSupport] at hS
    by_contra hnot
    apply hS
    have hlin : ∀ (t : Finset ι), (∀ i ∈ t, freq i ≠ S) →
        fourierCoeff ℝ (fun x => ∑ i ∈ t, c i * walshCharF ℝ (freq i) x) S = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp [fourierCoeff]
      | @insert a t' ha ih =>
          intro hne
          have hf : (fun x => ∑ i ∈ insert a t', c i * walshCharF ℝ (freq i) x) =
              (fun x => c a * walshCharF ℝ (freq a) x +
                ∑ i ∈ t', c i * walshCharF ℝ (freq i) x) := by
            funext x; exact Finset.sum_insert ha
          have hnea : S ≠ freq a := Ne.symm (hne a (Finset.mem_insert_self a t'))
          rw [hf, fourierCoeff_add, fourierCoeff_smul,
            fourierCoeff_walshChar (F := ℝ) (by norm_num)]
          simp only [hnea, ite_false, mul_zero, zero_add]
          exact ih fun i hi => hne i (Finset.mem_insert_of_mem hi)
    exact hlin s fun i hi heq => hnot (Finset.mem_image.mpr ⟨i, hi, heq⟩)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- `fourierSparsity ℝ (parityHashInd A) ≤ 2 ^ t`. -/
theorem fourierSparsity_parityHashInd_le {k t : Nat} (A : Fin t → Assignment k) :
    fourierSparsity ℝ (parityHashInd A) ≤ 2 ^ t := by
  have heq : parityHashInd A =
      fun z => ∑ u : Assignment t, ((2 : ℝ) ^ t)⁻¹ * walshCharF ℝ (hashComb A u) z := by
    funext z
    rw [parityHashInd_eq_walsh_avg, Finset.mul_sum]
  rw [heq]
  have h := fourierSparsity_walsh_sum_le (Finset.univ : Finset (Assignment t))
    (fun _ => ((2 : ℝ) ^ t)⁻¹) (hashComb A)
  simpa [Assignment] using h

/-- Fourier sparsity is subadditive under finite sums. -/
theorem fourierSparsity_finset_sum_le {n : Nat} {ι : Type*} (s : Finset ι)
    (g : ι → Assignment n → ℝ) :
    fourierSparsity ℝ (fun x => ∑ i ∈ s, g i x) ≤ ∑ i ∈ s, fourierSparsity ℝ (g i) := by
  classical
  have hsub : fourierSupport ℝ (fun x => ∑ i ∈ s, g i x) ⊆
      s.biUnion (fun i => fourierSupport ℝ (g i)) := by
    intro S hS
    rw [mem_fourierSupport] at hS
    by_contra hnot
    apply hS
    have hlin : ∀ (t : Finset ι), (∀ i ∈ t, fourierCoeff ℝ (g i) S = 0) →
        fourierCoeff ℝ (fun x => ∑ i ∈ t, g i x) S = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp [fourierCoeff]
      | @insert a t' ha ih =>
          intro hzero
          have hf : (fun x => ∑ i ∈ insert a t', g i x) =
              (fun x => g a x + ∑ i ∈ t', g i x) := by
            funext x; exact Finset.sum_insert ha
          rw [hf, fourierCoeff_add, hzero a (Finset.mem_insert_self a t'), zero_add]
          exact ih fun i hi => hzero i (Finset.mem_insert_of_mem hi)
    refine hlin s fun i hi => ?_
    by_contra hne
    exact hnot (Finset.mem_biUnion.mpr ⟨i, hi, (mem_fourierSupport (g i) S).mpr hne⟩)
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Scalar scaling does not increase Fourier sparsity. -/
theorem fourierSparsity_smul_le {n : Nat} (c : ℝ) (g : Assignment n → ℝ) :
    fourierSparsity ℝ (fun x => c * g x) ≤ fourierSparsity ℝ g := by
  classical
  refine Finset.card_le_card fun S hS => ?_
  rw [mem_fourierSupport] at hS ⊢
  rw [fourierCoeff_smul] at hS
  exact right_ne_zero_of_mul hS

/-- Average of `s` parity-hash indicators `As : Fin s → Fin t → Assignment k`. -/
noncomputable def parityHashAvg {k t s : Nat} (As : Fin s → Fin t → Assignment k)
    (z : Assignment k) : ℝ :=
  (s : ℝ)⁻¹ * ∑ j : Fin s, parityHashInd (As j) z

/-- `fourierSparsity ℝ (parityHashAvg As) ≤ s * 2 ^ t`. -/
theorem fourierSparsity_parityHashAvg_le {k t s : Nat}
    (As : Fin s → Fin t → Assignment k) :
    fourierSparsity ℝ (parityHashAvg As) ≤ s * 2 ^ t := by
  unfold parityHashAvg
  calc
    fourierSparsity ℝ (fun z => (s : ℝ)⁻¹ * ∑ j : Fin s, parityHashInd (As j) z)
        ≤ fourierSparsity ℝ (fun z => ∑ j : Fin s, parityHashInd (As j) z) :=
          fourierSparsity_smul_le _ _
    _ ≤ ∑ j : Fin s, fourierSparsity ℝ (parityHashInd (As j)) :=
          fourierSparsity_finset_sum_le _ _
    _ ≤ ∑ _j : Fin s, 2 ^ t := Finset.sum_le_sum fun j _ => fourierSparsity_parityHashInd_le (As j)
    _ = s * 2 ^ t := by simp

/-- For any nonzero `z : Assignment k`, exactly half of all vectors `a : Assignment k` satisfy
`f2Dot a z = false`. -/
theorem sum_f2Dot_false_eq_half {k : Nat} {z : Assignment k} (hz : z ≠ vecZero k) :
    (∑ a : Assignment k, if f2Dot a z = false then (1 : ℝ) else 0) = (2 : ℝ) ^ k / 2 := by
  have hsum : (∑ a : Assignment k, walshCharF ℝ z a) = 0 := by
    rw [sum_walshCharF (F := ℝ) (by norm_num) k z]
    simp [hz]
  have hrel : ∀ a : Assignment k,
      (if f2Dot a z = false then (1 : ℝ) else 0) = (1 + walshCharF ℝ z a) * (2 : ℝ)⁻¹ := by
    intro a
    unfold walshCharF walshSignF
    rw [f2Dot_comm]
    cases h : f2Dot z a <;> norm_num
  simp_rw [hrel, ← Finset.sum_mul, Finset.sum_add_distrib, hsum, add_zero]
  simp [Assignment, div_eq_mul_inv]

/-- Number of `t × k` binary matrices `A` annihilating a fixed nonzero vector `z` is
`(2 ^ k / 2) ^ t = 2 ^ (t * k) / 2 ^ t`. -/
theorem sum_parityHashInd_eq {k t : Nat} {z : Assignment k} (hz : z ≠ vecZero k) :
    (∑ A : Fin t → Assignment k, parityHashInd A z) =
      ((2 : ℝ) ^ k) ^ t / (2 : ℝ) ^ t := by
  have hprod : ∀ A : Fin t → Assignment k,
      parityHashInd A z = ∏ r : Fin t, if f2Dot (A r) z = false then (1 : ℝ) else 0 := by
    intro A
    unfold parityHashInd
    by_cases hall : ∀ r : Fin t, f2Dot (A r) z = false
    · have hl : (if ∀ r : Fin t, f2Dot (A r) z = false then (1 : ℝ) else 0) = 1 := by simp [hall]
      rw [hl]
      symm
      exact Finset.prod_eq_one fun r _ => by simp [hall r]
    · have hl : (if ∀ r : Fin t, f2Dot (A r) z = false then (1 : ℝ) else 0) = 0 := by simp [hall]
      rw [hl]
      push Not at hall
      obtain ⟨r₀, hr₀⟩ := hall
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (a : Assignment k) =>
    if f2Dot a z = false then (1 : ℝ) else 0)]
  simp_rw [sum_f2Dot_false_eq_half hz]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]

/-- Exact single-hash exponential moment for any nonzero `z : Assignment k`:
`E_A[exp(parityHashInd A z)] = 1 + (exp 1 - 1) * 2^{-t}`. -/
theorem avg_exp_parityHashInd {k t : Nat} {z : Assignment k} (hz : z ≠ vecZero k) :
    (((2 : ℝ) ^ k) ^ t)⁻¹ * ∑ A : Fin t → Assignment k, Real.exp (parityHashInd A z) =
      1 + (Real.exp 1 - 1) * ((2 : ℝ) ^ t)⁻¹ := by
  have hpt : ∀ A : Fin t → Assignment k,
      Real.exp (parityHashInd A z) = 1 + (Real.exp 1 - 1) * parityHashInd A z := by
    intro A
    unfold parityHashInd
    split_ifs <;> simp
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_parityHashInd_eq hz]
  have hcard : (∑ _A : Fin t → Assignment k, (1 : ℝ)) = ((2 : ℝ) ^ k) ^ t := by
    simp [Assignment, Fintype.card_pi]
  rw [hcard]
  have hpow : (((2 : ℝ) ^ k) ^ t) ≠ 0 := by positivity
  field_simp [hpow]

/-- Exact `s`-hash product exponential moment for any nonzero `z : Assignment k`:
`E_{As}[exp(∑_j parityHashInd (As j) z)] ≤ exp(2 * s * 2^{-t})`. -/
theorem avg_exp_sum_parityHashInd_le {k t s : Nat} {z : Assignment k} (hz : z ≠ vecZero k) :
    ((((2 : ℝ) ^ k) ^ t) ^ s)⁻¹ *
      ∑ As : Fin s → Fin t → Assignment k,
        Real.exp (∑ j : Fin s, parityHashInd (As j) z) ≤
      Real.exp (2 * (s : ℝ) * ((2 : ℝ) ^ t)⁻¹) := by
  have hprod : ∀ As : Fin s → Fin t → Assignment k,
      Real.exp (∑ j : Fin s, parityHashInd (As j) z) =
        ∏ j : Fin s, Real.exp (parityHashInd (As j) z) := fun As =>
    Real.exp_sum Finset.univ (fun j : Fin s => parityHashInd (As j) z)
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin s) (A : Fin t → Assignment k) =>
    Real.exp (parityHashInd A z))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbase : (∑ A : Fin t → Assignment k, Real.exp (parityHashInd A z)) =
      ((2 : ℝ) ^ k) ^ t * (1 + (Real.exp 1 - 1) * ((2 : ℝ) ^ t)⁻¹) := by
    have h := avg_exp_parityHashInd (t := t) hz
    have hpow : (((2 : ℝ) ^ k) ^ t) ≠ 0 := by positivity
    calc
      ∑ A : Fin t → Assignment k, Real.exp (parityHashInd A z)
          = ((2 : ℝ) ^ k) ^ t * ((((2 : ℝ) ^ k) ^ t)⁻¹ *
              ∑ A : Fin t → Assignment k, Real.exp (parityHashInd A z)) := by
            field_simp [hpow]
      _ = ((2 : ℝ) ^ k) ^ t * (1 + (Real.exp 1 - 1) * ((2 : ℝ) ^ t)⁻¹) := by rw [h]
  rw [hbase, mul_pow]
  have hpow : ((((2 : ℝ) ^ k) ^ t) ^ s) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hpow, one_mul]
  have he1 : Real.exp 1 - 1 ≤ 2 := by
    have := Real.exp_one_lt_d9
    linarith
  have hstep : 1 + (Real.exp 1 - 1) * ((2 : ℝ) ^ t)⁻¹ ≤ Real.exp (2 * ((2 : ℝ) ^ t)⁻¹) := by
    calc
      1 + (Real.exp 1 - 1) * ((2 : ℝ) ^ t)⁻¹
          ≤ 1 + 2 * ((2 : ℝ) ^ t)⁻¹ := by
            gcongr
      _ = 2 * ((2 : ℝ) ^ t)⁻¹ + 1 := by ring
      _ ≤ Real.exp (2 * ((2 : ℝ) ^ t)⁻¹) := Real.add_one_le_exp _
  have hnn : 0 ≤ 1 + (Real.exp 1 - 1) * ((2 : ℝ) ^ t)⁻¹ := by
    have : 1 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have : 0 ≤ (Real.exp 1 - 1) * ((2 : ℝ) ^ t)⁻¹ := by positivity
    linarith
  calc
    (1 + (Real.exp 1 - 1) * ((2 : ℝ) ^ t)⁻¹) ^ s
        ≤ (Real.exp (2 * ((2 : ℝ) ^ t)⁻¹)) ^ s := pow_le_pow_left₀ hnn hstep s
    _ = Real.exp ((s : ℝ) * (2 * ((2 : ℝ) ^ t)⁻¹)) := (Real.exp_nat_mul _ s).symm
    _ = Real.exp (2 * (s : ℝ) * ((2 : ℝ) ^ t)⁻¹) := by ring_nf

/-- **Chernoff Probabilistic Existence of Sparse Parity-Hash `L_∞` Approximators for `zeroInd k`
(`exists_zeroInd_parityHash_approx`):**
Whenever `0 < δ`, `4 / δ ≤ 2 ^ t`, `1 ≤ s`, and `k ≤ (δ / 2) * s`, there exists a deterministic
family `As : Fin s → Fin t → Assignment k` whose average `parityHashAvg As` has Fourier sparsity
`≤ s * 2 ^ t`, equals `1` at `vecZero k`, lies in `[0, δ]` on all nonzero inputs, and approximates
`boolZeroOne ℝ (zeroInd k)` within `δ` in `L_∞`. -/
theorem exists_zeroInd_parityHash_approx (k t s : Nat) (hs : 1 ≤ s)
    (δ : ℝ) (hδ : 0 < δ) (ht : 4 / δ ≤ (2 : ℝ) ^ t) (hks : (k : ℝ) ≤ (δ / 2) * (s : ℝ)) :
    ∃ As : Fin s → Fin t → Assignment k,
      parityHashAvg As (vecZero k) = 1 ∧
      (∀ z : Assignment k, 0 ≤ parityHashAvg As z) ∧
      (∀ z : Assignment k, z ≠ vecZero k → parityHashAvg As z ≤ δ) ∧
      (∀ z : Assignment k, |parityHashAvg As z - boolZeroOne ℝ (zeroInd k) z| ≤ δ) ∧
      fourierSparsity ℝ (parityHashAvg As) ≤ s * 2 ^ t := by
  classical
  let Ω := Fin s → Fin t → Assignment k
  let cardΩ : ℝ := (((2 : ℝ) ^ k) ^ t) ^ s
  have hcardΩ_eq : (Fintype.card Ω : ℝ) = cardΩ := by
    simp [Ω, cardΩ, Assignment, Fintype.card_pi]
  have hcardΩ_pos : 0 < cardΩ := by positivity
  let badInd : Assignment k → Ω → ℝ := fun z As =>
    if δ * (s : ℝ) < ∑ j : Fin s, parityHashInd (As j) z then 1 else 0
  have hbad_z : ∀ z : Assignment k, z ≠ vecZero k →
      cardΩ⁻¹ * ∑ As : Ω, badInd z As ≤ ((2 : ℝ) ^ k)⁻¹ := by
    intro z hz
    have hmarkov : ∀ As : Ω,
        badInd z As * Real.exp (δ * (s : ℝ)) ≤
          Real.exp (∑ j : Fin s, parityHashInd (As j) z) := by
      intro As
      dsimp only [badInd]
      split_ifs with hgt
      · rw [one_mul]; exact Real.exp_le_exp.mpr hgt.le
      · rw [zero_mul]; exact (Real.exp_pos _).le
    have hsum_m : (∑ As : Ω, badInd z As) * Real.exp (δ * (s : ℝ)) ≤
        ∑ As : Ω, Real.exp (∑ j : Fin s, parityHashInd (As j) z) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun As _ => hmarkov As
    have hexp_pos : 0 < Real.exp (δ * (s : ℝ)) := Real.exp_pos _
    have havg := avg_exp_sum_parityHashInd_le (t := t) (s := s) hz
    have hdiv : cardΩ⁻¹ * ∑ As : Ω, badInd z As ≤
        Real.exp (2 * (s : ℝ) * ((2 : ℝ) ^ t)⁻¹ - δ * (s : ℝ)) := by
      rw [Real.exp_sub, le_div_iff₀ hexp_pos]
      calc
        cardΩ⁻¹ * (∑ As : Ω, badInd z As) * Real.exp (δ * (s : ℝ))
            = cardΩ⁻¹ * ((∑ As : Ω, badInd z As) * Real.exp (δ * (s : ℝ))) := by ring
        _ ≤ cardΩ⁻¹ * ∑ As : Ω, Real.exp (∑ j : Fin s, parityHashInd (As j) z) := by
              gcongr
        _ ≤ Real.exp (2 * (s : ℝ) * ((2 : ℝ) ^ t)⁻¹) := havg
    have hq : ((2 : ℝ) ^ t)⁻¹ ≤ δ / 4 := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      simpa [one_div, inv_div] using ht
    have hexp_arg : 2 * (s : ℝ) * ((2 : ℝ) ^ t)⁻¹ - δ * (s : ℝ) ≤ -(k : ℝ) := by
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have h1 : 2 * (s : ℝ) * ((2 : ℝ) ^ t)⁻¹ ≤ 2 * (s : ℝ) * (δ / 4) := by gcongr
      linarith
    have he2 : ((2 : ℝ) ^ k) ≤ Real.exp (k : ℝ) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc
        (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2e k
        _ = Real.exp ((k : ℝ) * 1) := (Real.exp_nat_mul 1 k).symm
        _ = Real.exp (k : ℝ) := by ring_nf
    calc
      cardΩ⁻¹ * ∑ As : Ω, badInd z As
          ≤ Real.exp (2 * (s : ℝ) * ((2 : ℝ) ^ t)⁻¹ - δ * (s : ℝ)) := hdiv
      _ ≤ Real.exp (-(k : ℝ)) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp (k : ℝ))⁻¹ := Real.exp_neg (k : ℝ)
      _ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ (by positivity) he2
  let nzSet : Finset (Assignment k) := Finset.univ.erase (vecZero k)
  have hnz_card : (nzSet.card : ℝ) = (2 : ℝ) ^ k - 1 := by
    have hmem : vecZero k ∈ (Finset.univ : Finset (Assignment k)) := Finset.mem_univ _
    rw [Finset.card_erase_of_mem hmem, Finset.card_univ]
    have h1 : 1 ≤ Fintype.card (Assignment k) := Fintype.card_pos
    rw [Nat.cast_sub h1]
    simp [Assignment]
  have htot : ∑ As : Ω, ∑ z ∈ nzSet, badInd z As < cardΩ := by
    rw [Finset.sum_comm]
    have h1 : cardΩ⁻¹ * ∑ z ∈ nzSet, ∑ As : Ω, badInd z As ≤
        ((2 : ℝ) ^ k - 1) * ((2 : ℝ) ^ k)⁻¹ := by
      rw [Finset.mul_sum]
      calc
        ∑ z ∈ nzSet, cardΩ⁻¹ * ∑ As : Ω, badInd z As
            ≤ ∑ _z ∈ nzSet, ((2 : ℝ) ^ k)⁻¹ :=
              Finset.sum_le_sum fun z hz => hbad_z z (Finset.ne_of_mem_erase hz)
        _ = (nzSet.card : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by simp
        _ = ((2 : ℝ) ^ k - 1) * ((2 : ℝ) ^ k)⁻¹ := by rw [hnz_card]
    have hlt1 : ((2 : ℝ) ^ k - 1) * ((2 : ℝ) ^ k)⁻¹ < 1 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [sub_mul, mul_inv_cancel₀ hpos.ne', one_mul]
      have : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := inv_pos.mpr hpos
      linarith
    have h2 : cardΩ⁻¹ * ∑ z ∈ nzSet, ∑ As : Ω, badInd z As < 1 := lt_of_le_of_lt h1 hlt1
    have h3 := mul_lt_mul_of_pos_left h2 hcardΩ_pos
    rw [← mul_assoc, mul_inv_cancel₀ hcardΩ_pos.ne', one_mul, mul_one] at h3
    exact h3
  have hex : ∃ As : Ω, ∑ z ∈ nzSet, badInd z As < 1 := by
    by_contra hall
    push Not at hall
    have hge : cardΩ ≤ ∑ As : Ω, ∑ z ∈ nzSet, badInd z As := by
      calc
        cardΩ = ∑ _As : Ω, (1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardΩ_eq]
        _ ≤ ∑ As : Ω, ∑ z ∈ nzSet, badInd z As := Finset.sum_le_sum fun As _ => hall As
    linarith
  obtain ⟨As, hAs⟩ := hex
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hzero_val : parityHashAvg As (vecZero k) = 1 := by
    unfold parityHashAvg
    have h1 : ∀ j : Fin s, parityHashInd (As j) (vecZero k) = 1 := fun j =>
      (parityHashInd_props (As j)).1
    simp_rw [h1]
    simp [inv_mul_cancel₀ hs_pos.ne']
  have hnn_val : ∀ z : Assignment k, 0 ≤ parityHashAvg As z := by
    intro z
    unfold parityHashAvg
    exact mul_nonneg (inv_nonneg.mpr hs_pos.le)
      (Finset.sum_nonneg fun j _ => ((parityHashInd_props (As j)).2 z).1)
  have hnz_val : ∀ z : Assignment k, z ≠ vecZero k → parityHashAvg As z ≤ δ := by
    intro z hz
    have hmem : z ∈ nzSet := Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩
    have hle : badInd z As ≤ ∑ z' ∈ nzSet, badInd z' As :=
      Finset.single_le_sum (f := fun z' => badInd z' As)
        (fun z' _ => by dsimp only [badInd]; split_ifs <;> norm_num) hmem
    have hlt1 : badInd z As < 1 := lt_of_le_of_lt hle hAs
    have hsum_le : ∑ j : Fin s, parityHashInd (As j) z ≤ δ * (s : ℝ) := by
      by_contra hgt
      push Not at hgt
      have hbad1 : badInd z As = 1 := by simp [badInd, hgt]
      linarith
    unfold parityHashAvg
    rw [inv_mul_le_iff₀ hs_pos]
    linarith
  refine ⟨As, hzero_val, hnn_val, hnz_val, fun z => ?_, fourierSparsity_parityHashAvg_le As⟩
  by_cases hz : z = vecZero k
  · subst hz
    rw [hzero_val]
    simp [boolZeroOne, zeroInd, hδ.le]
  · have hb : boolZeroOne ℝ (zeroInd k) z = 0 := by
      simp [boolZeroOne, zeroInd, hz]
    rw [hb, sub_zero, abs_of_nonneg (hnn_val z)]
    exact hnz_val z hz

/-- Complement involution on `Assignment k` mapping `andFn k` to `zeroInd k`. -/
def bitFlip {k : Nat} (z : Assignment k) : Assignment k :=
  fun i => !z i

/-- `andFn k z = zeroInd k (bitFlip z)`. -/
theorem andFn_eq_zeroInd_bitFlip (k : Nat) (z : Assignment k) :
    andFn k z = zeroInd k (bitFlip z) := by
  unfold andFn zeroInd bitFlip vecZero
  by_cases h : ∀ i : Fin k, z i = true
  · have h2 : (fun i => !z i) = fun _ => false := by funext i; simp [h i]
    simp [h]
  · have h2 : (fun i => !z i) ≠ fun _ => false := by
      intro heq; apply h; intro i
      have hi := congrFun heq i
      cases hz : z i <;> simp [hz] at hi ⊢
    simp [h, h2]

/-- Bit-flip pullback preserves Fourier sparsity identically (`fourierSparsity (g ∘ bitFlip) ≤ fourierSparsity g`). -/
theorem fourierSparsity_comp_bitFlip_le {k : Nat} (g : Assignment k → ℝ) :
    fourierSparsity ℝ (fun z => g (bitFlip z)) ≤ fourierSparsity ℝ g := by
  classical
  let allTrue : Assignment k := fun _ => true
  have hflip : ∀ z : Assignment k, bitFlip z = vecXor z allTrue := by
    intro z; funext i; simp [bitFlip, vecXor, allTrue]
  have hcoeff : ∀ S : Assignment k,
      fourierCoeff ℝ (fun z => g (bitFlip z)) S =
        walshCharF ℝ S allTrue * fourierCoeff ℝ g S := by
    intro S
    unfold fourierCoeff
    have hshift : (∑ z : Assignment k, g (bitFlip z) * walshCharF ℝ S z) =
        ∑ z : Assignment k, g z * walshCharF ℝ S (vecXor z allTrue) := by
      refine Fintype.sum_equiv (PNP.XORCommFourierSparsityCore.xorShiftEquiv allTrue) _ _ fun z => ?_
      simp only [PNP.XORCommFourierSparsityCore.xorShiftEquiv, Equiv.coe_fn_mk, hflip]
      have hinv : vecXor (vecXor z allTrue) allTrue = z := by
        funext i; simp [vecXor]
      rw [hinv]
    rw [hshift]
    have hpull : (∑ z : Assignment k, g z * walshCharF ℝ S (vecXor z allTrue)) =
        walshCharF ℝ S allTrue * ∑ z : Assignment k, g z * walshCharF ℝ S z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← walshCharF_mul_right]; ring
    rw [hpull]; ring
  refine Finset.card_le_card fun S hS => ?_
  rw [mem_fourierSupport] at hS ⊢
  rw [hcoeff] at hS
  exact right_ne_zero_of_mul hS

/-- **Sparse Parity-Hash `L_∞` Approximator for `AND_k` (`exists_andFn_parityHash_approx`):**
Direct bit-flip corollary of `exists_zeroInd_parityHash_approx`. -/
theorem exists_andFn_parityHash_approx (k t s : Nat) (hs : 1 ≤ s)
    (δ : ℝ) (hδ : 0 < δ) (ht : 4 / δ ≤ (2 : ℝ) ^ t) (hks : (k : ℝ) ≤ (δ / 2) * (s : ℝ)) :
    ∃ p : Assignment k → ℝ,
      (∀ z : Assignment k, |p z - boolZeroOne ℝ (andFn k) z| ≤ δ) ∧
      fourierSparsity ℝ p ≤ s * 2 ^ t := by
  obtain ⟨As, _, _, _, herr, hsp⟩ := exists_zeroInd_parityHash_approx k t s hs δ hδ ht hks
  refine ⟨fun z => parityHashAvg As (bitFlip z), fun z => ?_, ?_⟩
  · have hb : boolZeroOne ℝ (andFn k) z = boolZeroOne ℝ (zeroInd k) (bitFlip z) := by
      unfold boolZeroOne; rw [andFn_eq_zeroInd_bitFlip]
    rw [hb]
    exact herr (bitFlip z)
  · exact (fourierSparsity_comp_bitFlip_le (parityHashAvg As)).trans hsp

/-! ## Section 5: Kernel-Checked `AND_{12}` Parity-Hash `L_∞ ≤ 0.12 < 1/3` Witness -/

/-- Multiplication by `x` in `𝔽₆₄ = 𝔽₂[x] / (x⁶ + x + 1)` represented as a 6-bit `Nat` (`0..63`). -/
def gf64MulX (b : Nat) : Nat :=
  let shifted := (b <<< 1) % 64
  if (b >>> 5) % 2 = 1 then Nat.xor shifted 3 else shifted

/-- `j`-fold shift `x^j * b` in `𝔽₆₄` (`j = 0` gives `0`, `j ≥ 1` gives `x^(j-1) * b`). -/
def gf64MulStep : Nat → Nat → Nat
  | 0, _ => 0
  | 1, b => b % 64
  | j + 2, b => gf64MulX (gf64MulStep (j + 1) b)

/-- Explicit `6 × 12` parity-hash matrix for `j : Fin 9` encoding `h_j(a, b) = a ⊕ (c_j * b)` over
`𝔽₆₄ × 𝔽₆₄ ≅ 𝔽₂¹²` with `9` distinct multipliers `c_0 = 0`, `c_j = x^{j-1}` (`1 ≤ j ≤ 8`). -/
def and12HashMat (j : Fin 9) : Fin 6 → Assignment 12 :=
  fun r i =>
    if i.val < 6 then
      decide (i.val = r.val)
    else
      decide (((gf64MulStep j.val (1 <<< (i.val - 6))) >>> r.val) % 2 = 1)

/-- Kernel-checked `decide` witness that for every `j₁ < j₂ < 9` and every nonzero 6-bit vector
`b ∈ {1..63}`, the `𝔽₆₄` images `c_{j₁} * b` and `c_{j₂} * b` are distinct. -/
theorem gf64_nine_multipliers_distinct_decide :
    (List.finRange 9).all (fun j₁ =>
      (List.finRange 9).all (fun j₂ =>
        if j₁.val < j₂.val then
          (List.range 63).all (fun b0 =>
            let b := b0 + 1
            gf64MulStep j₁.val b != gf64MulStep j₂.val b)
        else true)) = true := by
  decide

/-- Extract the low 6 bits of `z : Assignment 12` as a natural number `< 64`. -/
def assign12Low (z : Assignment 12) : Nat :=
  ∑ i : Fin 6, if z ⟨i.val, by omega⟩ then 2 ^ i.val else 0

/-- Extract the high 6 bits of `z : Assignment 12` as a natural number `< 64`. -/
def assign12High (z : Assignment 12) : Nat :=
  ∑ i : Fin 6, if z ⟨i.val + 6, by omega⟩ then 2 ^ i.val else 0

/-- `assign12Low z < 64` and `assign12High z < 64`. -/
theorem assign12_parts_lt (z : Assignment 12) :
    assign12Low z < 64 ∧ assign12High z < 64 := by
  have hsum : ∀ f : Fin 6 → Bool, (∑ i : Fin 6, if f i then 2 ^ i.val else 0) < 64 := by
    intro f
    calc
      ∑ i : Fin 6, (if f i then 2 ^ i.val else 0)
          ≤ ∑ i : Fin 6, 2 ^ i.val := Finset.sum_le_sum fun i _ => by
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
      _ = 63 := by decide
      _ < 64 := by omega
  exact ⟨hsum _, hsum _⟩

/-- Auxiliary parity cast: `(if c then 1 else 0) * (if b then 1 else 0)` in `ZMod 2` equals the
cast of `(if b && c then 1 else 0 : Nat)`. -/
private theorem zmod2_mul_bool_eq_natCast (c b : Bool) :
    (if c then (1 : ZMod 2) else 0) * (if b then 1 else 0) =
      (((if b && c then (1 : Nat) else 0) : Nat) : ZMod 2) := by
  cases c <;> cases b <;> decide

/-- Auxiliary parity equality: `decide ((n : ZMod 2) = 1) = (n % 2 == 1)`. -/
private theorem zmod2_natCast_eq_one_iff (n : Nat) :
    decide ((n : ZMod 2) = 1) = (n % 2 == 1) := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ((k + k : Nat) : ZMod 2) = 0 := by
      have : k + k = 2 * k := by omega
      rw [this, Nat.cast_mul, Nat.cast_ofNat, h2z, zero_mul]
    rw [h1]
    have h2 : (k + k) % 2 = 0 := by omega
    rw [h2]; decide
  · have h1 : ((2 * k + 1 : Nat) : ZMod 2) = 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2z, zero_mul, zero_add, Nat.cast_one]
    rw [h1]
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    rw [h2]; decide

/-- Computing `f2Dot (and12HashMat j r) z` equals bit `r` of `z_low ⊕ gf64MulStep j (assign12High z)`. -/
private theorem and12_hash_bit_eq (j : Fin 9) (r : Fin 6) (z : Assignment 12) :
    f2Dot (and12HashMat j r) z =
      xor (z ⟨r.val, by omega⟩)
        (decide (((gf64MulStep j.val (assign12High z)) >>> r.val) % 2 = 1)) := by
  have hlin : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      decide ((((if decide (((gf64MulStep j.val 1) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
                (if b0 then 1 else 0) +
                (if decide (((gf64MulStep j.val 2) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
                (if b1 then 1 else 0) +
                (if decide (((gf64MulStep j.val 4) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
                (if b2 then 1 else 0) +
                (if decide (((gf64MulStep j.val 8) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
                (if b3 then 1 else 0) +
                (if decide (((gf64MulStep j.val 16) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
                (if b4 then 1 else 0) +
                (if decide (((gf64MulStep j.val 32) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
                (if b5 then 1 else 0)) : ZMod 2) = 1) =
      decide (((gf64MulStep j.val
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) >>> r.val) % 2 = 1) := by
    have hall : (List.finRange 9).all (fun j' =>
      (List.finRange 6).all (fun r' =>
        [false, true].all (fun b0 => [false, true].all (fun b1 =>
        [false, true].all (fun b2 => [false, true].all (fun b3 =>
        [false, true].all (fun b4 => [false, true].all (fun b5 =>
          let lhs :=
            ((if b0 && ((gf64MulStep j'.val 1 >>> r'.val) % 2 == 1) then 1 else 0) +
             (if b1 && ((gf64MulStep j'.val 2 >>> r'.val) % 2 == 1) then 1 else 0) +
             (if b2 && ((gf64MulStep j'.val 4 >>> r'.val) % 2 == 1) then 1 else 0) +
             (if b3 && ((gf64MulStep j'.val 8 >>> r'.val) % 2 == 1) then 1 else 0) +
             (if b4 && ((gf64MulStep j'.val 16 >>> r'.val) % 2 == 1) then 1 else 0) +
             (if b5 && ((gf64MulStep j'.val 32 >>> r'.val) % 2 == 1) then 1 else 0)) % 2 == 1
          let rhs :=
            ((gf64MulStep j'.val
              ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
               (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) >>> r'.val) % 2 == 1)
          lhs == rhs)))))))) = true := by decide
    intro b0 b1 b2 b3 b4 b5
    have h1 := List.all_eq_true.mp hall j (List.mem_finRange j)
    have h2 := List.all_eq_true.mp h1 r (List.mem_finRange r)
    have h3 := List.all_eq_true.mp h2 b0 (by cases b0 <;> simp)
    have h4 := List.all_eq_true.mp h3 b1 (by cases b1 <;> simp)
    have h5 := List.all_eq_true.mp h4 b2 (by cases b2 <;> simp)
    have h6 := List.all_eq_true.mp h5 b3 (by cases b3 <;> simp)
    have h7 := List.all_eq_true.mp h6 b4 (by cases b4 <;> simp)
    have h8 := List.all_eq_true.mp h7 b5 (by cases b5 <;> simp)
    have heq := beq_iff_eq.mp h8
    have hbit : ∀ m : Nat, decide (m % 2 = 1) = (m % 2 == 1) := fun m => by
      by_cases hm : m % 2 = 1 <;> simp [hm]
    rw [zmod2_mul_bool_eq_natCast, zmod2_mul_bool_eq_natCast, zmod2_mul_bool_eq_natCast,
      zmod2_mul_bool_eq_natCast, zmod2_mul_bool_eq_natCast, zmod2_mul_bool_eq_natCast]
    rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
    rw [zmod2_natCast_eq_one_iff, hbit, hbit, hbit, hbit, hbit, hbit, hbit]
    exact heq
  have hhigh : assign12High z =
      (if z ⟨6, by omega⟩ then 1 else 0) + (if z ⟨7, by omega⟩ then 2 else 0) +
      (if z ⟨8, by omega⟩ then 4 else 0) + (if z ⟨9, by omega⟩ then 8 else 0) +
      (if z ⟨10, by omega⟩ then 16 else 0) + (if z ⟨11, by omega⟩ then 32 else 0) := by
    unfold assign12High
    simp [Fin.sum_univ_six]
  rw [hhigh, ← hlin (z ⟨6, by omega⟩) (z ⟨7, by omega⟩) (z ⟨8, by omega⟩)
    (z ⟨9, by omega⟩) (z ⟨10, by omega⟩) (z ⟨11, by omega⟩)]
  unfold f2Dot dotProduct vecZMod
  have hsplit : (∑ i : Fin 12,
      (if and12HashMat j r i then (1 : ZMod 2) else 0) * (if z i then 1 else 0)) =
      (if z ⟨r.val, by omega⟩ then (1 : ZMod 2) else 0) +
      ((if decide (((gf64MulStep j.val 1) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
        (if z ⟨6, by omega⟩ then 1 else 0) +
       (if decide (((gf64MulStep j.val 2) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
        (if z ⟨7, by omega⟩ then 1 else 0) +
       (if decide (((gf64MulStep j.val 4) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
        (if z ⟨8, by omega⟩ then 1 else 0) +
       (if decide (((gf64MulStep j.val 8) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
        (if z ⟨9, by omega⟩ then 1 else 0) +
       (if decide (((gf64MulStep j.val 16) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
        (if z ⟨10, by omega⟩ then 1 else 0) +
       (if decide (((gf64MulStep j.val 32) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
        (if z ⟨11, by omega⟩ then 1 else 0)) := by
    have hlow : (∑ i : Fin 6,
        (if and12HashMat j r ⟨i.val, by omega⟩ then (1 : ZMod 2) else 0) *
          (if z ⟨i.val, by omega⟩ then 1 else 0)) =
        (if z ⟨r.val, by omega⟩ then (1 : ZMod 2) else 0) := by
      rw [Finset.sum_eq_single r]
      · simp [and12HashMat]
      · intro b _ hbr
        have hne : b.val ≠ r.val := fun h => hbr (Fin.ext h)
        simp [and12HashMat, hne]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    have hsum12 : (∑ i : Fin 12,
        (if and12HashMat j r i then (1 : ZMod 2) else 0) * (if z i then 1 else 0)) =
        (∑ i : Fin 6,
          (if and12HashMat j r ⟨i.val, by omega⟩ then (1 : ZMod 2) else 0) *
            (if z ⟨i.val, by omega⟩ then 1 else 0)) +
        (∑ i : Fin 6,
          (if and12HashMat j r ⟨6 + i.val, by omega⟩ then (1 : ZMod 2) else 0) *
            (if z ⟨6 + i.val, by omega⟩ then 1 else 0)) := by
      rw [Fin.sum_univ_add (a := 6) (b := 6)]
      rfl
    rw [hsum12, hlow]
    congr 1
    simp only [Fin.sum_univ_six, and12HashMat]
    rfl
  rw [hsplit]
  set v : ZMod 2 :=
    (if decide (((gf64MulStep j.val 1) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
      (if z ⟨6, by omega⟩ then 1 else 0) +
    (if decide (((gf64MulStep j.val 2) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
      (if z ⟨7, by omega⟩ then 1 else 0) +
    (if decide (((gf64MulStep j.val 4) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
      (if z ⟨8, by omega⟩ then 1 else 0) +
    (if decide (((gf64MulStep j.val 8) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
      (if z ⟨9, by omega⟩ then 1 else 0) +
    (if decide (((gf64MulStep j.val 16) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
      (if z ⟨10, by omega⟩ then 1 else 0) +
    (if decide (((gf64MulStep j.val 32) >>> r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
      (if z ⟨11, by omega⟩ then 1 else 0)
  have hvv : v = 0 ∨ v = 1 := by
    have hlt := ZMod.val_lt v
    by_cases hv : v = 1
    · exact Or.inr hv
    · left
      have hne1 : v.val ≠ 1 := fun h => hv (by rw [← ZMod.natCast_zmod_val v, h]; simp)
      rw [← ZMod.natCast_zmod_val v, show v.val = 0 by omega]; simp
  rcases hvv with hv0 | hv1
  · rw [hv0]; cases z ⟨r.val, by omega⟩ <;> decide
  · rw [hv1]; cases z ⟨r.val, by omega⟩ <;> decide

/-- Explicit `9`-hash `𝔽₆₄` parity-hash approximator for `AND_{12}` (`s = 9`, `t = 6`, sparsity
`≤ 576 < 4096`). -/
noncomputable def and12ParityHashApprox (z : Assignment 12) : ℝ :=
  parityHashAvg and12HashMat (bitFlip z)

/-- **Kernel-Checked `AND_{12}` Parity-Hash `L_∞ ≤ 0.12 < 1/3` Witness
(`and12_parityHash_approx_witness`):**
The explicit `9`-hash (`t = 6`) `𝔽₆₄` linear hash approximator `and12ParityHashApprox` satisfies:
1. `fourierSparsity ℝ and12ParityHashApprox ≤ 576 < 4096`,
2. `∀ z : Assignment 12, |and12ParityHashApprox z - boolZeroOne ℝ (andFn 12) z| ≤ 1 / 9`,
3. `(1 / 9 : ℝ) ≤ 12 / 100` (`0.12`) and `(12 / 100 : ℝ) < 1 / 3`. -/
theorem and12_parityHash_approx_witness :
    fourierSparsity ℝ and12ParityHashApprox ≤ 576 ∧
    (∀ z : Assignment 12,
      |and12ParityHashApprox z - boolZeroOne ℝ (andFn 12) z| ≤ (1 / 9 : ℝ)) ∧
    (1 / 9 : ℝ) ≤ (12 / 100 : ℝ) ∧
    (12 / 100 : ℝ) < (1 / 3 : ℝ) := by
  have hsp : fourierSparsity ℝ and12ParityHashApprox ≤ 576 := by
    unfold and12ParityHashApprox
    calc
      fourierSparsity ℝ (fun z => parityHashAvg and12HashMat (bitFlip z))
          ≤ fourierSparsity ℝ (parityHashAvg and12HashMat) :=
            fourierSparsity_comp_bitFlip_le _
      _ ≤ 9 * 2 ^ 6 := fourierSparsity_parityHashAvg_le and12HashMat
      _ = 576 := by norm_num
  have huniq : ∀ (w : Assignment 12), w ≠ vecZero 12 →
      ∀ (j₁ j₂ : Fin 9),
        (∀ r : Fin 6, f2Dot (and12HashMat j₁ r) w = false) →
        (∀ r : Fin 6, f2Dot (and12HashMat j₂ r) w = false) →
        j₁ = j₂ := by
    intro w hw j₁ j₂ h₁ h₂
    by_contra hne
    have hbit : ∀ r : Fin 6,
        decide (((gf64MulStep j₁.val (assign12High w)) >>> r.val) % 2 = 1) =
        decide (((gf64MulStep j₂.val (assign12High w)) >>> r.val) % 2 = 1) := by
      intro r
      have hr1 := h₁ r
      have hr2 := h₂ r
      rw [and12_hash_bit_eq] at hr1 hr2
      cases hwr : w ⟨r.val, by omega⟩ <;>
        cases hb1 : decide (((gf64MulStep j₁.val (assign12High w)) >>> r.val) % 2 = 1) <;>
        cases hb2 : decide (((gf64MulStep j₂.val (assign12High w)) >>> r.val) % 2 = 1) <;>
        simp [hwr, hb1, hb2] at hr1 hr2 ⊢
    have hlt64 : ∀ j : Fin 9, ∀ b < 64, gf64MulStep j.val b < 64 := by
      have hall : (List.finRange 9).all (fun j' =>
        (List.range 64).all (fun b => decide (gf64MulStep j'.val b < 64))) = true := by decide
      intro j b hb
      have h1 := List.all_eq_true.mp hall j (List.mem_finRange j)
      have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
      exact of_decide_eq_true h2
    have heq_val : gf64MulStep j₁.val (assign12High w) = gf64MulStep j₂.val (assign12High w) := by
      have ha1 := hlt64 j₁ (assign12High w) (assign12_parts_lt w).2
      have ha2 := hlt64 j₂ (assign12High w) (assign12_parts_lt w).2
      have h6 : ∀ x y : Nat, x < 64 → y < 64 →
          (∀ r : Fin 6, decide ((x >>> r.val) % 2 = 1) = decide ((y >>> r.val) % 2 = 1)) →
          x = y := by
        have hcheck : (List.range 64).all (fun x =>
          (List.range 64).all (fun y =>
            if (List.finRange 6).all (fun r => ((x >>> r.val) % 2 == 1) == ((y >>> r.val) % 2 == 1))
            then x == y else true)) = true := by decide
        intro x y hx hy hbits
        have h1 := List.all_eq_true.mp hcheck x (List.mem_range.mpr hx)
        have h2 := List.all_eq_true.mp h1 y (List.mem_range.mpr hy)
        have hallb : (List.finRange 6).all
            (fun r => ((x >>> r.val) % 2 == 1) == ((y >>> r.val) % 2 == 1)) = true := by
          rw [List.all_eq_true]
          intro r _
          have hr := hbits r
          have hx_eq : ((x >>> r.val) % 2 == 1) = decide ((x >>> r.val) % 2 = 1) := by
            by_cases h : (x >>> r.val) % 2 = 1 <;> simp [h]
          have hy_eq : ((y >>> r.val) % 2 == 1) = decide ((y >>> r.val) % 2 = 1) := by
            by_cases h : (y >>> r.val) % 2 = 1 <;> simp [h]
          rw [hx_eq, hy_eq, hr, beq_self_eq_true]
        simp only [hallb, ite_true] at h2
        exact beq_iff_eq.mp h2
      exact h6 _ _ ha1 ha2 hbit
    have hhi0 : assign12High w = 0 := by
      by_contra hhi_ne
      have hhi_lt := (assign12_parts_lt w).2
      have hmem : assign12High w - 1 ∈ List.range 63 := List.mem_range.mpr (by omega)
      have hadd : assign12High w - 1 + 1 = assign12High w := by omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hltv : j₁.val < j₂.val := hlt
        have h1 := List.all_eq_true.mp gf64_nine_multipliers_distinct_decide j₁ (List.mem_finRange j₁)
        have h2 := List.all_eq_true.mp h1 j₂ (List.mem_finRange j₂)
        simp only [hltv, ite_true] at h2
        have h3 := List.all_eq_true.mp h2 (assign12High w - 1) hmem
        simp only [hadd, bne_iff_ne] at h3
        exact h3 heq_val
      · have hgtv : j₂.val < j₁.val := hgt
        have h1 := List.all_eq_true.mp gf64_nine_multipliers_distinct_decide j₂ (List.mem_finRange j₂)
        have h2 := List.all_eq_true.mp h1 j₁ (List.mem_finRange j₁)
        simp only [hgtv, ite_true] at h2
        have h3 := List.all_eq_true.mp h2 (assign12High w - 1) hmem
        simp only [hadd, bne_iff_ne] at h3
        exact h3 heq_val.symm
    have hzero_mul : gf64MulStep j₁.val 0 = 0 := by
      have hall : (List.finRange 9).all (fun j' => gf64MulStep j'.val 0 == 0) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp hall j₁ (List.mem_finRange j₁))
    apply hw
    funext i
    by_cases hi : i.val < 6
    · have hr := h₁ ⟨i.val, hi⟩
      rw [and12_hash_bit_eq, hhi0, hzero_mul] at hr
      simpa [vecZero] using hr
    · have hhi_zero : w i = false := by
        by_contra hwt
        have hwt' : w i = true := by cases h : w i <;> simp [h] at hwt ⊢
        have hle : 2 ^ (i.val - 6) ≤ assign12High w := by
          unfold assign12High
          have hmem : (⟨i.val - 6, by omega⟩ : Fin 6) ∈ (Finset.univ : Finset (Fin 6)) :=
            Finset.mem_univ _
          have hidx : (⟨(i.val - 6) + 6, by omega⟩ : Fin 12) = i := Fin.ext (by
            change (i.val - 6) + 6 = i.val; omega)
          have hsingle := Finset.single_le_sum (f := fun r : Fin 6 =>
            if w ⟨r.val + 6, by omega⟩ then 2 ^ r.val else 0) (fun _ _ => Nat.zero_le _) hmem
          simpa [hidx, hwt'] using hsingle
        have hpos : 0 < 2 ^ (i.val - 6) := by positivity
        omega
      simp [vecZero, hhi_zero]
  refine ⟨hsp, fun z => ?_, by norm_num, by norm_num⟩
  unfold and12ParityHashApprox
  have hb_flip : boolZeroOne ℝ (andFn 12) z = boolZeroOne ℝ (zeroInd 12) (bitFlip z) := by
    unfold boolZeroOne; rw [andFn_eq_zeroInd_bitFlip]
  rw [hb_flip]
  set w := bitFlip z
  by_cases hw : w = vecZero 12
  · rw [hw]
    have h1 : parityHashAvg and12HashMat (vecZero 12) = 1 := by
      unfold parityHashAvg
      have ha : ∀ j : Fin 9, parityHashInd (and12HashMat j) (vecZero 12) = 1 :=
        fun j => (parityHashInd_props (and12HashMat j)).1
      simp_rw [ha]; norm_num
    rw [h1]
    simp [boolZeroOne, zeroInd]
  · have hb : boolZeroOne ℝ (zeroInd 12) w = 0 := by simp [boolZeroOne, zeroInd, hw]
    have hnn : 0 ≤ parityHashAvg and12HashMat w := by
      unfold parityHashAvg
      exact mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun j _ => ((parityHashInd_props (and12HashMat j)).2 w).1)
    rw [hb, sub_zero, abs_of_nonneg hnn]
    unfold parityHashAvg
    have hsum_le : (∑ j : Fin 9, parityHashInd (and12HashMat j) w) ≤ 1 := by
      by_cases hex : ∃ j₀ : Fin 9, ∀ r : Fin 6, f2Dot (and12HashMat j₀ r) w = false
      · obtain ⟨j₀, hj₀⟩ := hex
        rw [Finset.sum_eq_single j₀]
        · simp [parityHashInd, hj₀]
        · intro j _ hne
          have hnj : ¬ ∀ r : Fin 6, f2Dot (and12HashMat j r) w = false :=
            fun hj => hne (huniq w hw j j₀ hj hj₀)
          simp [parityHashInd, hnj]
        · intro hm; exact absurd (Finset.mem_univ j₀) hm
      · push Not at hex
        have hzero : (∑ j : Fin 9, parityHashInd (and12HashMat j) w) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hnj : ¬ ∀ r : Fin 6, f2Dot (and12HashMat j r) w = false := by
              intro hj; obtain ⟨r, hr⟩ := hex j; exact hr (hj r)
            simp [parityHashInd, hnj]
        linarith
    have h9 : (0 : ℝ) ≤ ((9 : Nat) : ℝ)⁻¹ := by norm_num
    calc
      ((9 : Nat) : ℝ)⁻¹ * ∑ j : Fin 9, parityHashInd (and12HashMat j) w
          ≤ ((9 : Nat) : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum_le h9
      _ = (1 / 9 : ℝ) := by norm_num

/-! ## Section 6: Lifting Parity-Hash Approximation to `Sink_m` (`O(m^4)` Sparsity) -/

/-- Pullback of any real function `p : Assignment (m - 1) → ℝ` along `incShiftVec m v` preserves
Fourier sparsity: `fourierSparsity ℝ (fun x => p (incShiftVec m v x)) ≤ fourierSparsity ℝ p`. -/
theorem fourierSparsity_pullback_incShiftVec_le (m : Nat) (v : Fin m)
    (p : Assignment (m - 1) → ℝ) :
    fourierSparsity ℝ (fun x => p (incShiftVec m v x)) ≤ fourierSparsity ℝ p := by
  classical
  have hexp : (fun x => p (incShiftVec m v x)) =
      fun x => ∑ T ∈ fourierSupport ℝ p,
        (fourierCoeff ℝ p T * walshCharF ℝ T (incTarget m v)) *
          walshCharF ℝ (starLift m v T) x := by
    funext x
    have hinv := fourier_inversion (F := ℝ) (by norm_num) p (incShiftVec m v x)
    rw [hinv]
    have hsub : fourierSupport ℝ p ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun T _ => ?_
      rw [walshCharF_incShiftVec]; ring
    · intro T _ hT
      have h0 : fourierCoeff ℝ p T = 0 := by
        by_contra hne
        exact hT ((mem_fourierSupport p T).mpr hne)
      rw [h0, zero_mul]
  rw [hexp]
  exact fourierSparsity_walsh_sum_le (fourierSupport ℝ p)
    (fun T => fourierCoeff ℝ p T * walshCharF ℝ T (incTarget m v)) (starLift m v)

/-- **General `ε`-Approximate Fourier Sparsity Upper Bound for `Sink_m`
(`exists_sinkFn_fourier_approx`):**
For every `m ≥ 1` and `ε > 0`, choosing `t = Nat.clog 2 ⌈4 * m / ε⌉` and `s = ⌈2 * m * (m - 1) / ε⌉ + 1`
yields a real function `P : Assignment (m.choose 2) → ℝ` with
`‖P - boolZeroOne ℝ (sinkFn m)‖_∞ ≤ ε` and `fourierSparsity ℝ P ≤ m * s * 2 ^ t`. -/
theorem exists_sinkFn_fourier_approx {m : Nat} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t s : Nat) (P : Assignment (m.choose 2) → ℝ),
      1 ≤ s ∧
      t = Nat.clog 2 (Nat.ceil (4 * (m : ℝ) / ε)) ∧
      s = Nat.ceil (2 * (m : ℝ) * ((m - 1 : Nat) : ℝ) / ε) + 1 ∧
      (∀ x : Assignment (m.choose 2), |P x - boolZeroOne ℝ (sinkFn m) x| ≤ ε) ∧
      fourierSparsity ℝ P ≤ m * s * 2 ^ t := by
  let δ : ℝ := ε / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hδ : 0 < δ := div_pos hε hm_pos
  let t : Nat := Nat.clog 2 (Nat.ceil (4 * (m : ℝ) / ε))
  let s : Nat := Nat.ceil (2 * (m : ℝ) * ((m - 1 : Nat) : ℝ) / ε) + 1
  have hs : 1 ≤ s := Nat.le_add_left 1 _
  have ht : 4 / δ ≤ (2 : ℝ) ^ t := by
    have h1 : 4 / δ = 4 * (m : ℝ) / ε := by
      dsimp only [δ]; field_simp [hm_pos.ne', hε.ne']
    rw [h1]
    have hceil : 4 * (m : ℝ) / ε ≤ (Nat.ceil (4 * (m : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have hclog : Nat.ceil (4 * (m : ℝ) / ε) ≤ 2 ^ t :=
      Nat.le_pow_clog (by norm_num) _
    exact hceil.trans (by exact_mod_cast hclog)
  have hks : ((m - 1 : Nat) : ℝ) ≤ (δ / 2) * (s : ℝ) := by
    have hceil : 2 * (m : ℝ) * ((m - 1 : Nat) : ℝ) / ε ≤ (s : ℝ) := by
      have hc : 2 * (m : ℝ) * ((m - 1 : Nat) : ℝ) / ε ≤
          (Nat.ceil (2 * (m : ℝ) * ((m - 1 : Nat) : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have hs' : (Nat.ceil (2 * (m : ℝ) * ((m - 1 : Nat) : ℝ) / ε) : ℝ) ≤ (s : ℝ) := by
        dsimp only [s]; push_cast; linarith
      exact hc.trans hs'
    have hmul := mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℝ) ≤ δ / 2)
    have hsimp : δ / 2 * (2 * (m : ℝ) * ((m - 1 : Nat) : ℝ) / ε) = ((m - 1 : Nat) : ℝ) := by
      dsimp only [δ]; field_simp [hm_pos.ne', hε.ne']
    linarith
  obtain ⟨As, _, _, _, herr, hsp⟩ :=
    exists_zeroInd_parityHash_approx (m - 1) t s hs δ hδ ht hks
  let P : Assignment (m.choose 2) → ℝ :=
    fun x => ∑ v : Fin m, parityHashAvg As (incShiftVec m v x)
  refine ⟨t, s, P, hs, rfl, rfl, fun x => ?_, ?_⟩
  · rw [sink_eq_sum_vertexSink ℝ m x]
    dsimp only [P]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ v : Fin m, (parityHashAvg As (incShiftVec m v x) -
          boolZeroOne ℝ (vertexSink m v) x)|
          ≤ ∑ v : Fin m, |parityHashAvg As (incShiftVec m v x) -
              boolZeroOne ℝ (vertexSink m v) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin m, δ := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hb : boolZeroOne ℝ (vertexSink m v) x =
                boolZeroOne ℝ (zeroInd (m - 1)) (incShiftVec m v x) := by
              unfold boolZeroOne; rw [vertexSink_eq_zeroInd_incShiftVec]
            rw [hb]
            exact herr (incShiftVec m v x)
      _ = (m : ℝ) * δ := by simp
      _ = ε := by dsimp only [δ]; field_simp [hm_pos.ne']
  · dsimp only [P]
    calc
      fourierSparsity ℝ (fun x => ∑ v : Fin m, parityHashAvg As (incShiftVec m v x))
          ≤ ∑ v : Fin m, fourierSparsity ℝ (fun x => parityHashAvg As (incShiftVec m v x)) :=
            fourierSparsity_finset_sum_le _ _
      _ ≤ ∑ _v : Fin m, s * 2 ^ t := Finset.sum_le_sum fun v _ =>
            (fourierSparsity_pullback_incShiftVec_le m v (parityHashAvg As)).trans hsp
      _ = m * (s * 2 ^ t) := by simp
      _ = m * s * 2 ^ t := by ring

/-- Upper bound `2 ^ Nat.clog 2 n ≤ 2 * n` for every `n ≥ 1`. -/
theorem pow_clog_two_le_two_mul {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases h1 : n = 1
  · subst h1; decide
  · have hgt : 1 < n := by omega
    have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hgt
    rw [Nat.pred_eq_sub_one] at hlt
    have hpos : 1 ≤ Nat.clog 2 n := by
      by_contra h0
      have hc0 : Nat.clog 2 n = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) n
      rw [hc0] at hle; omega
    have heq : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      have : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    omega

/-- **`O(m^4)` Fourier Approximation of `Sink_m` at `ε = 1 / 3`
(`exists_sinkFn_fourier_approx_oneThird`):**
For every `m ≥ 1`, there exists `P : Assignment (m.choose 2) → ℝ` with
`∀ x, |P x - boolZeroOne ℝ (sinkFn m) x| ≤ 1 / 3` and
`fourierSparsity ℝ P ≤ 168 * m ^ 4`. -/
theorem exists_sinkFn_fourier_approx_oneThird {m : Nat} (hm : 1 ≤ m) :
    ∃ P : Assignment (m.choose 2) → ℝ,
      (∀ x : Assignment (m.choose 2), |P x - boolZeroOne ℝ (sinkFn m) x| ≤ (1 / 3 : ℝ)) ∧
      fourierSparsity ℝ P ≤ 168 * m ^ 4 := by
  obtain ⟨t, s, P, _, ht, hs, herr, hsp⟩ :=
    exists_sinkFn_fourier_approx hm (ε := 1 / 3) (by norm_num)
  have hceil1 : Nat.ceil (4 * (m : ℝ) / (1 / 3 : ℝ)) = 12 * m := by
    have heq : 4 * (m : ℝ) / (1 / 3 : ℝ) = ((12 * m : Nat) : ℝ) := by push_cast; ring
    rw [heq, Nat.ceil_natCast]
  have hceil2 : Nat.ceil (2 * (m : ℝ) * ((m - 1 : Nat) : ℝ) / (1 / 3 : ℝ)) = 6 * m * (m - 1) := by
    have heq : 2 * (m : ℝ) * ((m - 1 : Nat) : ℝ) / (1 / 3 : ℝ) =
        ((6 * m * (m - 1) : Nat) : ℝ) := by push_cast; ring
    rw [heq, Nat.ceil_natCast]
  have hpow_le : 2 ^ t ≤ 24 * m := by
    rw [ht, hceil1]
    have h := pow_clog_two_le_two_mul (n := 12 * m) (by omega)
    omega
  have hs_le : s ≤ 7 * m ^ 2 := by
    rw [hs, hceil2]
    have h1 : m - 1 ≤ m := Nat.sub_le m 1
    have h2 : 1 ≤ m ^ 2 := by nlinarith
    have h3 : 6 * m * (m - 1) ≤ 6 * m * m := Nat.mul_le_mul_left _ h1
    nlinarith
  refine ⟨P, herr, ?_⟩
  calc
    fourierSparsity ℝ P ≤ m * s * 2 ^ t := hsp
    _ ≤ m * (7 * m ^ 2) * (24 * m) := by gcongr
    _ = 168 * m ^ 4 := by ring

/-! ## Section 7: `Sink_m ◦ XOR` Matrix Structure & Exact Rank = Sparsity -/

/-- The XOR-lifted tournament sink communication function `Sink_m ◦ XOR`. -/
def sinkXORFn (m : Nat) : Assignment (m.choose 2) → Assignment (m.choose 2) → Bool :=
  xorLift (sinkFn m)

/-- The negated XOR-lifted tournament sink communication function `¬(Sink_m ◦ XOR)`. -/
def noSinkXORFn (m : Nat) : Assignment (m.choose 2) → Assignment (m.choose 2) → Bool :=
  fun x y => !(sinkXORFn m x y)

/-- Real `{0, 1}` communication matrix of `Sink_m ◦ XOR`. -/
def sinkXORMatrix (m : Nat) : Matrix (Assignment (m.choose 2)) (Assignment (m.choose 2)) ℝ :=
  xorMatrix (boolZeroOne ℝ (sinkFn m))

/-- Real `{0, 1}` communication matrix of `¬(Sink_m ◦ XOR)`. -/
def noSinkXORMatrix (m : Nat) : Matrix (Assignment (m.choose 2)) (Assignment (m.choose 2)) ℝ :=
  fun x y => 1 - sinkXORMatrix m x y

/-- Entrywise identity relating `sinkXORMatrix m` to `sinkXORFn m`. -/
theorem sinkXORMatrix_apply (m : Nat) (x y : Assignment (m.choose 2)) :
    sinkXORMatrix m x y = if sinkXORFn m x y then 1 else 0 := rfl

/-- Entrywise identity relating `noSinkXORMatrix m` to `noSinkXORFn m`. -/
theorem noSinkXORMatrix_apply (m : Nat) (x y : Assignment (m.choose 2)) :
    noSinkXORMatrix m x y = if noSinkXORFn m x y then 1 else 0 := by
  unfold noSinkXORMatrix noSinkXORFn sinkXORMatrix xorMatrix boolZeroOne sinkXORFn xorLift
  cases h : sinkFn m (vecXor x y) <;> simp [h]

/-- **Exact Real Rank of `Sink_m ◦ XOR` (`sinkXORMatrix_rank_eq`):**
By the Walsh–Hadamard spectral-rank theorem (`xorMatrix_rank_eq_fourierSparsity`) and
`fourierSparsity_sinkFn`, for every `m ≥ 1`,
`rank_ℝ(Sink_m ◦ XOR) = 1 + m * (2 ^ (m - 1) - m)` (exponential `Θ(m · 2^m)`). -/
theorem sinkXORMatrix_rank_eq {m : Nat} (hm : 1 ≤ m) :
    (sinkXORMatrix m).rank = 1 + m * (2 ^ (m - 1) - m) := by
  unfold sinkXORMatrix
  rw [xorMatrix_rank_eq_fourierSparsity (F := ℝ) (by norm_num)]
  exact fourierSparsity_sinkFn hm

end PNP.SinkXORFourierApproxCore

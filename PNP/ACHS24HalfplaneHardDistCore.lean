/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HHL20SignRankThreeHardDistCore
import PNP.BFS86CommClassTaxonomyCore
import PNP.CommunicationComplexityClassesCore
import PNP.DeterministicQueryLiftingCore
import PNP.RS10ForsterSignRankCore
import PNP.SherstovApproxDegreeDualCore
import PNP.SherstovDiscrepancyAndCommLB
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ahmed–Cheung–Hatami–Sareen (2024): Halfplane Matrix, Hard Distributions, & Shift-TV Reduction

This module builds the combinatorial, domain-validity, and distributional foundations for the
`n^{-1/6} log^{3/2} n` discrepancy upper bound and exact sign-rank `3` separation of
Manasseh Ahmed, Tsun-Ming Cheung, Hamed Hatami, and Kusha Sareen,
*"Communication Complexity and Discrepancy of Halfplanes"*, *40th International Symposium on
Computational Geometry (SoCG 2024)*, LIPIcs Vol. 293, Art. 5, pp. 5:1–5:17
(`https://doi.org/10.4230/LIPIcs.SoCG.2024.5`; ECCC `TR23-050`,
`https://eccc.weizmann.ac.il/report/2023/050/`), unconditionally in Lean 4 using only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Halfplane Membership Matrix `phBool m` & Sign-Rank `3` (`Section 1`):**
   - Defines `PHDom m := Fin m × Fin (m ^ 2)` representing `[m] × [m²]` (`|PHDom m| = m³`), and
     the Boolean matrix `phBool m x y = decide (x₂ ≤ x₁ y₁ + y₂)` (where `sgn (phBool m x y) = -1`
     when `x₁ y₁ + y₂ ≥ x₂` and `+1` when `x₁ y₁ + y₂ < x₂`).
   - Proves `phBool_hasSignRankLe_three` via the exact half-integer-shifted rank-3 inner product
     `⟨(x₂ - 1/2, -x₁, -1), (1, y₁, y₂)⟩ ∈ ℤ + 1/2`, giving `signRank (sgnMatrix (phBool m)) ≤ 3`
     and `HasUPPCost (phBool m) 4` via `paturi_simon_upp_of_signRank`.
   - Defines the dyadic communication family `phFamily` (`m = 2 ^ (n + 14)`, `inputBits n = 3n + 42`),
     proving `phFamily_in_uppcc : InUPPcc phFamily`.
   - Constructs an explicit deterministic protocol (`phBool_hasCCCost`, `phBool_hasBPPCost`)
     showing `D(phBool m) ≤ 3 * Nat.clog 2 m` (`O(log n)` for `n = m³`).
2. **Exact Domain Validity `[ACHS24-E1]` & Bertrand Prime `[ACHS24-E2]` (`Section 2`):**
   - Sets `achsT m = 10 * Nat.log 2 m` (`t = 10 ⌊log₂ m⌋`) and proves `achs_domain_bounds`
     (`[ACHS24-E1]`): for all `m ≥ 16384 = 2^{14}`, `20 * m * t < m² / 4`, guaranteeing both
     `1 + m²/4 + t - 20 m t ≥ 1` and `(m/2)² + m²/2 + 20 m t ≤ m²` (together with an explicit
     counterexample showing `m = 8192` leaves `[1, m²]`).
   - Selects a Bertrand prime `p ∈ [4 m² + 1, 8 m²]` (`exists_achs_prime`, `[ACHS24-E2]`).
3. **Extended Distribution `ν`, Conditioning `μ = ν | S`, & Shift-TV Bound (`Section 3`):**
   - Defines `phNuDist m hm` on `PHExtAlice m × PHDom m` (`x₂ ∈ [-m², 3m²]`), proves the event
     probability lower bound `Pr_ν[S] ≥ 1 / 17` (`= 1 / 16` when `4 ∣ m`), defines the conditioned
     distribution `phMuDist m hm` on `PHDom m × PHDom m`, and proves
     `phMuDist_rectDisc_le_nu` (`Disc_μ ≤ 17 · Disc_ν`, and `16 · Disc_ν` when `4 ∣ m`).
   - Defines `nuXB_achs` on `ZMod p`, proves wrap-around-free `ℤ → ZMod p` shift matching
     (`ph_wrap_around_free`), and proves the rectangle-discrepancy-to-shift-TV reduction
     `phNuDist_rectDisc_le_shift_tv`.
-/

set_option autoImplicit false

namespace PNP.ACHS24HalfplaneHardDistCore

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore (CommFamily PubRandProtocol HasBPPCost countFin
  polylogCost_const)
open PNP.BFS86CommClassTaxonomyCore (HasUPPCost InUPPcc detCommPullback
  detCommPullback_eval detCommPullback_ccCost)
open PNP.SherstovApproxDegreeDualCore (sgn)
open PNP.SherstovDiscrepancyAndCommLB (HasSignRankLe)
open PNP.RS10ForsterSignRankCore (sgnMatrix isSignMatrix_sgnMatrix signRank signRank_le_iff
  paturi_simon_upp_of_signRank)
open PNP.HHL20SignRankThreeHardDistCore (ProbDist2 rectDisc)

/-! ## Section 1: Halfplane Membership Matrix `phBool m`, Sign-Rank `3`, & `O(log n)` Protocol -/

/-- Two-dimensional non-homogeneous halfplane domain `[m] × [m²]` encoded as `Fin m × Fin (m ^ 2)`. -/
abbrev PHDom (m : ℕ) : Type := Fin m × Fin (m ^ 2)

/-- Positive first coordinate `i.val + 1 ∈ [1, m]` for `i : Fin m`. -/
def phPos1 {m : ℕ} (i : Fin m) : ℤ := (i.val : ℤ) + 1

/-- Positive second coordinate `j.val + 1 ∈ [1, m²]` for `j : Fin (m ^ 2)`. -/
def phPos2 {m : ℕ} (j : Fin (m ^ 2)) : ℤ := (j.val : ℤ) + 1

/-- Halfplane inner evaluation `x₁ y₁ + y₂` for Alice's slope `x₁ : Fin m` and Bob's point
`y = (y₁, y₂) : PHDom m`. -/
def phInner {m : ℕ} (x1 : Fin m) (y : PHDom m) : ℤ :=
  phPos1 x1 * phPos1 y.1 + phPos2 y.2

/-- The `ACHS24` Boolean halfplane membership predicate: `true` (`sgn = -1`) iff
`x₁ y₁ + y₂ ≥ x₂`, and `false` (`sgn = +1`) iff `x₂ > x₁ y₁ + y₂`. -/
def phBool (m : ℕ) (x y : PHDom m) : Bool :=
  decide (phPos2 x.2 ≤ phInner x.1 y)

/-- Coordinate bounds `1 ≤ phPos1 i ≤ m`. -/
theorem phPos1_bounds {m : ℕ} (i : Fin m) : 1 ≤ phPos1 i ∧ phPos1 i ≤ (m : ℤ) := by
  dsimp only [phPos1]
  have hi : i.val < m := i.isLt
  omega

/-- Coordinate bounds `1 ≤ phPos2 j ≤ m²`. -/
theorem phPos2_bounds {m : ℕ} (j : Fin (m ^ 2)) : 1 ≤ phPos2 j ∧ phPos2 j ≤ (m : ℤ) ^ 2 := by
  dsimp only [phPos2]
  have hj : j.val < m ^ 2 := j.isLt
  have hj' : (j.val : ℤ) + 1 ≤ (m : ℤ) ^ 2 := by exact_mod_cast hj
  omega

/-- Inner evaluation bounds `2 ≤ phInner x₁ y ≤ 2 m²`. -/
theorem phInner_bounds {m : ℕ} (x1 : Fin m) (y : PHDom m) :
    2 ≤ phInner x1 y ∧ phInner x1 y ≤ 2 * (m : ℤ) ^ 2 := by
  have hx := phPos1_bounds x1
  have hy1 := phPos1_bounds y.1
  have hy2 := phPos2_bounds y.2
  dsimp only [phInner]
  constructor
  · nlinarith
  · nlinarith

/-- Explicit strict rank-3 sign realization of `phBool m`:
`⟨(x₂ - 1/2, -x₁, -1), (1, y₁, y₂)⟩ = (x₂ - (x₁ y₁ + y₂)) - 1/2 ∈ ℤ + 1/2`. -/
theorem phBool_hasSignRankLe_three (m : ℕ) :
    HasSignRankLe (sgnMatrix (phBool m)) 3 := by
  let u : PHDom m → Fin 3 → ℝ := fun x i =>
    match i with
    | ⟨0, _⟩ => (phPos2 x.2 : ℝ) - 1 / 2
    | ⟨1, _⟩ => -(phPos1 x.1 : ℝ)
    | ⟨2, _⟩ => -1
  let v : PHDom m → Fin 3 → ℝ := fun y i =>
    match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => (phPos1 y.1 : ℝ)
    | ⟨2, _⟩ => (phPos2 y.2 : ℝ)
  refine ⟨u, v, fun x y => ?_⟩
  have hdot : dotProduct (u x) (v y) =
      ((phPos2 x.2 - phInner x.1 y : ℤ) : ℝ) - 1 / 2 := by
    simp only [dotProduct, Fin.sum_univ_three, u, v, phInner]
    push_cast
    ring
  rw [hdot]
  dsimp only [sgnMatrix, phBool, sgn]
  by_cases hle : phPos2 x.2 ≤ phInner x.1 y
  · simp only [hle, decide_true, ↓reduceIte]
    have hdiff : ((phPos2 x.2 - phInner x.1 y : ℤ) : ℝ) ≤ 0 := by
      exact_mod_cast (show phPos2 x.2 - phInner x.1 y ≤ 0 by omega)
    linarith
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hdiff : (1 : ℝ) ≤ ((phPos2 x.2 - phInner x.1 y : ℤ) : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ phPos2 x.2 - phInner x.1 y by omega)
    linarith

/-- Sign-rank upper bound `signRank (sgnMatrix (phBool m)) ≤ 3` for every `m`. -/
theorem phBool_signRank_le_three (m : ℕ) :
    signRank (sgnMatrix (phBool m)) ≤ 3 :=
  (signRank_le_iff (isSignMatrix_sgnMatrix (phBool m)) 3).mpr (phBool_hasSignRankLe_three m)

/-- Constant 4-bit private-coin `UPP` protocol `HasUPPCost (phBool m) 4` for all `m ≥ 1`. -/
theorem phBool_hasUPPCost_four {m : ℕ} (hm : 1 ≤ m) :
    HasUPPCost (phBool m) 4 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm2 : 0 < m ^ 2 := Nat.pow_pos hm
  have : Nonempty (Fin (m ^ 2)) := ⟨⟨0, hm2⟩⟩
  have : Nonempty (PHDom m) := inferInstance
  obtain ⟨P, hpp, hcost, _⟩ := paturi_simon_upp_of_signRank (phBool m) (r := 3)
    (by decide) (phBool_hasSignRankLe_three m)
  have hclog : Nat.clog 2 3 = 2 := by decide
  rw [hclog] at hcost
  exact ⟨P, hcost, hpp⟩

/-- Dyadic `ACHS24` halfplane communication family: at index `n`, `m = 2 ^ (n + 14) ≥ 16384`
and `inputBits n = 3 * n + 42 = log₂(m³)`. -/
def phFamily : CommFamily where
  X n := PHDom (2 ^ (n + 14))
  Y n := PHDom (2 ^ (n + 14))
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := 3 * n + 42
  cardX_le n := by
    simp only [PHDom, Fintype.card_prod, Fintype.card_fin]
    calc 2 ^ (n + 14) * (2 ^ (n + 14)) ^ 2
        = 2 ^ (n + 14) * 2 ^ (2 * (n + 14)) := by rw [← Nat.pow_mul, mul_comm (n + 14) 2]
      _ ≤ 2 ^ (3 * n + 42) := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  cardY_le n := by
    simp only [PHDom, Fintype.card_prod, Fintype.card_fin]
    calc 2 ^ (n + 14) * (2 ^ (n + 14)) ^ 2
        = 2 ^ (n + 14) * 2 ^ (2 * (n + 14)) := by rw [← Nat.pow_mul, mul_comm (n + 14) 2]
      _ ≤ 2 ^ (3 * n + 42) := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  fn n := phBool (2 ^ (n + 14))

/-- The halfplane family `phFamily` lies in `UPP^{cc}` with constant `4`-bit communication cost. -/
theorem phFamily_in_uppcc : InUPPcc phFamily :=
  ⟨fun _ => 4, polylogCost_const _ 4, fun n =>
    phBool_hasUPPCost_four (Nat.one_le_two_pow (n := n + 14))⟩

/-- Deterministic Alice-sends-`k`-bits protocol tree reading bit `k - 1` down to bit `0` of `x : ℕ`,
followed by Bob sending the `1`-bit Boolean output `eval acc y`. -/
private def detProtocolNatAux {Y : Type} (eval : ℕ → Y → Bool) :
    (k : ℕ) → ℕ → DetCommProtocol ℕ Y Bool
  | 0, acc => .bob (fun y => eval acc y) (.leaf false) (.leaf true)
  | k + 1, acc =>
      .alice (fun x => x.testBit k)
        (detProtocolNatAux eval k (2 * acc))
        (detProtocolNatAux eval k (2 * acc + 1))

private theorem detProtocolNatAux_ccCost {Y : Type} (eval : ℕ → Y → Bool) :
    ∀ (k acc : ℕ), (detProtocolNatAux eval k acc).ccCost ≤ k + 1
  | 0, _ => by simp [detProtocolNatAux, DetCommProtocol.ccCost]
  | k + 1, acc => by
      dsimp only [detProtocolNatAux, DetCommProtocol.ccCost]
      have h0 := detProtocolNatAux_ccCost eval k (2 * acc)
      have h1 := detProtocolNatAux_ccCost eval k (2 * acc + 1)
      omega

private theorem detProtocolNatAux_eval {Y : Type} (eval : ℕ → Y → Bool) :
    ∀ (k acc x : ℕ) (y : Y),
      (detProtocolNatAux eval k acc).eval x y = eval (acc * 2 ^ k + x % 2 ^ k) y
  | 0, acc, x, y => by
      simp only [detProtocolNatAux, DetCommProtocol.eval, pow_zero, mul_one, Nat.mod_one, add_zero]
      cases eval acc y <;> rfl
  | k + 1, acc, x, y => by
      dsimp only [detProtocolNatAux, DetCommProtocol.eval]
      have hmod : x % 2 ^ (k + 1) =
          (if x.testBit k then 1 else 0) * 2 ^ k + x % 2 ^ k := by
        have hbit : x.testBit k = decide ((x / 2 ^ k) % 2 = 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : x / 2 ^ k = 2 * (x / 2 ^ (k + 1)) + (x / 2 ^ k) % 2 := by
          have h1 : x / 2 ^ (k + 1) = (x / 2 ^ k) / 2 := by
            rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
          rw [h1]
          omega
        have h1 := Nat.div_add_mod x (2 ^ k)
        have h2 := Nat.div_add_mod x (2 ^ (k + 1))
        have hr : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hp : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
        rw [hbit]
        by_cases hodd : (x / 2 ^ k) % 2 = 1
        · simp only [hodd, decide_true, ↓reduceIte, one_mul]
          rw [hdiv, hodd, mul_add] at h1
          have hmc : 2 ^ k * (2 * (x / 2 ^ (k + 1))) = 2 ^ (k + 1) * (x / 2 ^ (k + 1)) := by
            rw [hp]; ring
          linarith
        · have hev : (x / 2 ^ k) % 2 = 0 := by omega
          simp only [hev]
          have hne : ¬ (0 = 1) := by decide
          simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
          rw [hdiv, hev, mul_add] at h1
          have hmc : 2 ^ k * (2 * (x / 2 ^ (k + 1))) = 2 ^ (k + 1) * (x / 2 ^ (k + 1)) := by
            rw [hp]; ring
          linarith
      by_cases htb : x.testBit k = true
      · simp only [htb, ↓reduceIte]
        rw [detProtocolNatAux_eval eval k (2 * acc + 1) x y, hmod, htb]
        simp only [↓reduceIte, one_mul]
        have hp : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
        rw [hp]
        congr 1
        ring
      · have htbf : x.testBit k = false := Bool.eq_false_iff.mpr htb
        simp only [htbf, Bool.false_eq_true, ↓reduceIte]
        rw [detProtocolNatAux_eval eval k (2 * acc) x y, hmod, htbf]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
        have hp : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
        rw [hp]
        congr 1
        ring

/-- **Deterministic `O(log n)` Upper Bound for `phBool m` (`phBool_hasCCCost`):**
Alice sends her pair `(x₁, x₂) ∈ [m] × [m²]` in `3 · ⌈log₂ m⌉` bits and Bob sends the `1`-bit
output `phBool m x y`. -/
theorem phBool_hasCCCost (m : ℕ) :
    HasCCCost (phBool m) (3 * Nat.clog 2 m + 1) := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨.leaf false, Nat.zero_le _, fun x => Fin.elim0 x.1⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let enc : PHDom m → ℕ := fun x => x.1.val * m ^ 2 + x.2.val
  let dec : ℕ → PHDom m := fun n =>
    ⟨⟨(n / m ^ 2) % m, Nat.mod_lt _ hm_pos⟩, ⟨n % m ^ 2, Nat.mod_lt _ (Nat.pow_pos hm_pos)⟩⟩
  have hdec_enc : ∀ x : PHDom m, dec (enc x) = x := by
    intro x
    have hx1 : x.1.val < m := x.1.isLt
    have hx2 : x.2.val < m ^ 2 := x.2.isLt
    have hm2_pos : 0 < m ^ 2 := Nat.pow_pos hm_pos
    have hdiv : enc x / m ^ 2 = x.1.val := by
      dsimp only [enc]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm2_pos, Nat.div_eq_of_lt hx2, zero_add]
    have hmod : enc x % m ^ 2 = x.2.val := by
      dsimp only [enc]
      rw [Nat.mul_comm x.1.val (m ^ 2), Nat.mul_add_mod, Nat.mod_eq_of_lt hx2]
    ext
    · simp [dec, hdiv, Nat.mod_eq_of_lt hx1]
    · simp [dec, hmod]
  let k : ℕ := 3 * Nat.clog 2 m
  have henc_lt : ∀ x : PHDom m, enc x < 2 ^ k := by
    intro x
    have hx1 : x.1.val < m := x.1.isLt
    have hx2 : x.2.val < m ^ 2 := x.2.isLt
    have hm_le : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide : 1 < 2) m
    have hmul : enc x < m ^ 3 := by
      dsimp only [enc]
      calc x.1.val * m ^ 2 + x.2.val
          < x.1.val * m ^ 2 + m ^ 2 := Nat.add_lt_add_left hx2 _
        _ = (x.1.val + 1) * m ^ 2 := by ring
        _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hx1
        _ = m ^ 3 := by ring
    have hpow : m ^ 3 ≤ 2 ^ k := by
      calc m ^ 3 ≤ (2 ^ Nat.clog 2 m) ^ 3 := Nat.pow_le_pow_left hm_le 3
        _ = 2 ^ k := by rw [← Nat.pow_mul, mul_comm (Nat.clog 2 m) 3]
    exact lt_of_lt_of_le hmul hpow
  let P : DetCommProtocol (PHDom m) (PHDom m) Bool :=
    detCommPullback enc id (detProtocolNatAux (fun n y => phBool m (dec n) y) k 0)
  refine ⟨P, ?_, fun x y => ?_⟩
  · dsimp only [P]
    rw [detCommPullback_ccCost]
    exact detProtocolNatAux_ccCost _ k 0
  · dsimp only [P]
    rw [detCommPullback_eval, detProtocolNatAux_eval]
    simp only [zero_mul, zero_add, id_eq]
    rw [Nat.mod_eq_of_lt (henc_lt x), hdec_enc x]

/-- Public-coin `BPP` upper bound `HasBPPCost (phBool m) (3 * Nat.clog 2 m + 1)` from `phBool_hasCCCost`. -/
theorem phBool_hasBPPCost (m : ℕ) :
    HasBPPCost (phBool m) (3 * Nat.clog 2 m + 1) := by
  obtain ⟨P, hcost, heval⟩ := phBool_hasCCCost m
  let π : PubRandProtocol (PHDom m) (PHDom m) Bool :=
    { R := 1
      hR := Nat.zero_lt_one
      prot := fun _ => P
      cost := 3 * Nat.clog 2 m + 1
      cost_le := fun _ => hcost }
  refine ⟨π, le_refl _, fun x y => ?_⟩
  have hcnt : countFin (fun r : Fin 1 => (π.prot r).eval x y != phBool m x y) = 0 := by
    dsimp only [countFin, π]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _
    simp [heval x y]
  rw [hcnt]
  dsimp only [π]
  omega

/-- On `phFamily`, Alice and Bob solve `phFamily.fn n` in `phFamily.inputBits n + 1 = 3 * n + 43`
bits (`O(log (m³))`) deterministically and in public-coin `BPP`. -/
theorem phFamily_hasCCCost_and_hasBPPCost (n : ℕ) :
    HasCCCost (phFamily.fn n) (phFamily.inputBits n + 1) ∧
    HasBPPCost (phFamily.fn n) (phFamily.inputBits n + 1) := by
  have hclog : 3 * Nat.clog 2 (2 ^ (n + 14)) + 1 = phFamily.inputBits n + 1 := by
    rw [Nat.clog_pow _ _ (by decide : 1 < 2)]
    dsimp only [phFamily]
    omega
  refine ⟨?_, ?_⟩
  · change HasCCCost (phBool (2 ^ (n + 14))) (phFamily.inputBits n + 1)
    rw [← hclog]
    exact phBool_hasCCCost (2 ^ (n + 14))
  · change HasBPPCost (phBool (2 ^ (n + 14))) (phFamily.inputBits n + 1)
    rw [← hclog]
    exact phBool_hasBPPCost (2 ^ (n + 14))

/-! ## Section 2: Domain Validity `[ACHS24-E1]` & Bertrand Prime `[ACHS24-E2]` -/

/-- Number of independent shifts `t = 10 * ⌊log₂ m⌋` in the `ACHS24` hard distribution. -/
def achsT (m : ℕ) : ℕ := 10 * Nat.log 2 m

/-- Exponential domination `800 * Nat.log 2 m < m` for all `m ≥ 16384 = 2^{14}` (`[ACHS24-E1]`). -/
theorem achs_log_bound_of_ge {m : ℕ} (hm : 16384 ≤ m) : 800 * Nat.log 2 m < m := by
  set k : ℕ := Nat.log 2 m
  have hk14 : 14 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hm)
  have hpow_le : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hk_lt : ∀ j : ℕ, 14 ≤ j → 800 * j < 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ r hr ih =>
        have hr1 : 1 ≤ r := by omega
        rw [Nat.pow_succ']
        omega
  exact lt_of_lt_of_le (hk_lt k hk14) hpow_le

/-- **`[ACHS24-E1]` Domain Validity Theorem:** For all `m ≥ 16384 = 2^{14}` with `t = achsT m`:
1. `20 * m * t < m² / 4` (strictly inside `[1, m²]` on `S` and `[-m², 3 m²]` globally);
2. `1 + (m : ℤ)² / 4 + t - 20 * m * t ≥ 1` (minimum `x₂` on `S` is positive);
3. `(m / 2)² + m² / 2 + 20 * m * t ≤ m²` (maximum `x₂` on `S` is at most `m²`);
4. `2 * m² + 20 * m * t < 3 * m²` (upper global support of `ν`). -/
theorem achs_domain_bounds {m : ℕ} (hm : 16384 ≤ m) :
    20 * m * achsT m < m ^ 2 / 4 ∧
    (1 : ℤ) ≤ 1 + ((m : ℤ) ^ 2 / 4) + (achsT m : ℤ) - 20 * (m : ℤ) * (achsT m : ℤ) ∧
    (m / 2) ^ 2 + m ^ 2 / 2 + 20 * m * achsT m ≤ m ^ 2 ∧
    2 * m ^ 2 + 20 * m * achsT m < 3 * m ^ 2 := by
  have h800 := achs_log_bound_of_ge hm
  have h4mul : 4 * (20 * m * achsT m) + 4 ≤ m ^ 2 := by
    dsimp only [achsT]
    have hdiff : 800 * Nat.log 2 m + 1 ≤ m := h800
    have hmul : (800 * Nat.log 2 m + 1) * m ≤ m * m := Nat.mul_le_mul_right m hdiff
    nlinarith
  have hlt_div : 20 * m * achsT m < m ^ 2 / 4 := by omega
  have hm_sq : (m / 2) ^ 2 ≤ m ^ 2 / 4 := by
    have h1 : 4 * (m / 2) ^ 2 ≤ m ^ 2 := by
      have h2 : 2 * (m / 2) ≤ m := by omega
      calc 4 * (m / 2) ^ 2 = (2 * (m / 2)) ^ 2 := by ring
        _ ≤ m ^ 2 := Nat.pow_le_pow_left h2 2
    omega
  refine ⟨hlt_div, ?_, ?_, ?_⟩
  · have hz : (20 * (m : ℤ) * (achsT m : ℤ)) < (m : ℤ) ^ 2 / 4 := by exact_mod_cast hlt_div
    have ht0 : (0 : ℤ) ≤ (achsT m : ℤ) := Int.natCast_nonneg _
    linarith
  · omega
  · omega

/-- Explicit `[ACHS24-E1]` falsification witness at `m = 8192 = 2^{13}` (`t = 130`):
minimum `x₂` on `S` drops to `-4,521,852 ≤ 0` and maximum `x₂` exceeds `8192² = 67,108,864`. -/
theorem achs_e1_threshold_8192_counterexample :
    achsT 8192 = 130 ∧
    (1 : ℤ) + (8192 : ℤ) ^ 2 / 4 + 1 + (achsT 8192 : ℤ) - 20 * 8192 * (achsT 8192 : ℤ) =
      -4521852 ∧
    (8192 / 2) ^ 2 + 8192 ^ 2 / 2 + 20 * 8192 * achsT 8192 = 71630848 ∧
    67108864 < 71630848 := by
  have ht : achsT 8192 = 130 := by
    dsimp only [achsT]
    have hl : Nat.log 2 8192 = 13 := by
      rw [show (8192 : ℕ) = 2 ^ 13 by decide, Nat.log_pow (by decide : 1 < 2)]
    rw [hl]
  rw [ht]
  decide

/-- **`[ACHS24-E2]` Bertrand Prime Selection:** For every `m ≥ 1`, there exists a prime
`p ∈ [4 m² + 1, 8 m²]`. -/
theorem exists_achs_prime {m : ℕ} (hm : 1 ≤ m) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p ≤ 8 * m ^ 2 := by
  have hne : 4 * m ^ 2 ≠ 0 := by positivity
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * m ^ 2) hne
  exact ⟨p, hp, hgt, by omega⟩

/-! ## Section 3: Distributions `ν` & `μ = ν | S`, `ZMod p` Embedding, & Shift-TV Reduction -/

/-- Extended second-coordinate threshold domain `[-m², 3m²]` encoded as `Fin (4 * m ^ 2 + 1)`. -/
abbrev PHZDom (m : ℕ) : Type := Fin (4 * m ^ 2 + 1)

/-- Extended Alice input `(x₁, x₂) ∈ [m] × [-m², 3m²]` in the support of `ν`. -/
abbrev PHExtAlice (m : ℕ) : Type := Fin m × PHZDom m

/-- Integer value `z.val - m² ∈ [-m², 3m²]` for `z : PHZDom m`. -/
def phZVal (m : ℕ) (z : PHZDom m) : ℤ := (z.val : ℤ) - (m : ℤ) ^ 2

/-- Extended halfplane predicate on `PHExtAlice m × PHDom m`: `true` (`sgn = -1`) iff
`x₁ y₁ + y₂ ≥ x₂`. -/
def phBoolExt (m : ℕ) (a : PHExtAlice m) (y : PHDom m) : Bool :=
  decide (phZVal m a.2 ≤ phInner a.1 y)

/-- Range bounds `-m² ≤ phZVal m z ≤ 3 m²`. -/
theorem phZVal_bounds (m : ℕ) (z : PHZDom m) :
    -((m : ℤ) ^ 2) ≤ phZVal m z ∧ phZVal m z ≤ 3 * (m : ℤ) ^ 2 := by
  dsimp only [phZVal]
  have hz : z.val < 4 * m ^ 2 + 1 := z.isLt
  have hz' : (z.val : ℤ) ≤ 4 * (m : ℤ) ^ 2 := by exact_mod_cast Nat.le_of_lt_succ hz
  constructor <;> linarith

/-- Tuple `(k₁, ..., k_t) ∈ [20m]^t` of uniform shifts for `t = achsT m`. -/
abbrev PHKVec (m : ℕ) : Type := Fin (achsT m) → Fin (20 * m)

/-- Sum `k = ∑_{j=1}^t k_j` with 1-indexed coordinates `k_j ∈ [1, 20m]`. -/
def phKSum {m : ℕ} (k : PHKVec m) : ℤ :=
  ∑ j : Fin (achsT m), (((k j).val : ℤ) + 1)

/-- Range bounds `t ≤ phKSum k ≤ 20 * m * t`. -/
theorem phKSum_bounds {m : ℕ} (_hm : 1 ≤ m) (k : PHKVec m) :
    (achsT m : ℤ) ≤ phKSum k ∧ phKSum k ≤ 20 * (m : ℤ) * (achsT m : ℤ) := by
  dsimp only [phKSum]
  have hpt : ∀ j : Fin (achsT m), (1 : ℤ) ≤ ((k j).val : ℤ) + 1 ∧
      ((k j).val : ℤ) + 1 ≤ 20 * (m : ℤ) := fun j => by
    have hj : (k j).val < 20 * m := (k j).isLt
    omega
  constructor
  · calc (achsT m : ℤ)
        = ∑ _j : Fin (achsT m), (1 : ℤ) := by simp
      _ ≤ ∑ j : Fin (achsT m), (((k j).val : ℤ) + 1) :=
          Finset.sum_le_sum fun j _ => (hpt j).1
  · calc ∑ j : Fin (achsT m), (((k j).val : ℤ) + 1)
        ≤ ∑ _j : Fin (achsT m), (20 * (m : ℤ)) :=
          Finset.sum_le_sum fun j _ => (hpt j).2
      _ = 20 * (m : ℤ) * (achsT m : ℤ) := by simp [mul_comm]

/-- Positive-side threshold `x₂ = x₁ y₁ + y₂ + k` inside `PHZDom m` for `m ≥ 16384`. -/
def phPlusX2 (m : ℕ) (hm : 16384 ≤ m) (x1 : Fin m) (y : PHDom m) (k : PHKVec m) : PHZDom m :=
  ⟨(phInner x1 y + phKSum k + (m : ℤ) ^ 2).toNat, by
    have hi := phInner_bounds x1 y
    have hk := phKSum_bounds (by omega) k
    have hdom := achs_domain_bounds hm
    have h20 : 20 * (m : ℤ) * (achsT m : ℤ) < (m : ℤ) ^ 2 := by exact_mod_cast (by omega : 20 * m * achsT m < m ^ 2)
    have ht0 : (0 : ℤ) ≤ (achsT m : ℤ) := Int.natCast_nonneg _
    have hnn : 0 ≤ phInner x1 y + phKSum k + (m : ℤ) ^ 2 := by nlinarith
    have hub : phInner x1 y + phKSum k + (m : ℤ) ^ 2 < (4 * m ^ 2 + 1 : ℕ) := by
      have h3 : 2 * (m : ℤ) ^ 2 + 20 * (m : ℤ) * (achsT m : ℤ) < 3 * (m : ℤ) ^ 2 := by
        exact_mod_cast hdom.2.2.2
      push_cast
      linarith
    omega⟩

/-- Negative-side threshold `x₂ = x₁ y₁ + y₂ + k - 20 m t` inside `PHZDom m` for `m ≥ 16384`. -/
def phMinusX2 (m : ℕ) (hm : 16384 ≤ m) (x1 : Fin m) (y : PHDom m) (k : PHKVec m) : PHZDom m :=
  ⟨(phInner x1 y + phKSum k - 20 * (m : ℤ) * (achsT m : ℤ) + (m : ℤ) ^ 2).toNat, by
    have hi := phInner_bounds x1 y
    have hk := phKSum_bounds (by omega) k
    have hdom := achs_domain_bounds hm
    have h20 : 20 * (m : ℤ) * (achsT m : ℤ) < (m : ℤ) ^ 2 / 4 := by exact_mod_cast hdom.1
    have hlt_m2 : 20 * (m : ℤ) * (achsT m : ℤ) ≤ (m : ℤ) ^ 2 := by omega
    have ht0 : (0 : ℤ) ≤ (achsT m : ℤ) := Int.natCast_nonneg _
    have hnn : 0 ≤ phInner x1 y + phKSum k - 20 * (m : ℤ) * (achsT m : ℤ) + (m : ℤ) ^ 2 := by
      linarith
    have hub : phInner x1 y + phKSum k - 20 * (m : ℤ) * (achsT m : ℤ) + (m : ℤ) ^ 2 <
        (4 * m ^ 2 + 1 : ℕ) := by
      push_cast
      linarith
    omega⟩

/-- Exact integer value of `phPlusX2`. -/
theorem phZVal_phPlusX2 (m : ℕ) (hm : 16384 ≤ m) (x1 : Fin m) (y : PHDom m) (k : PHKVec m) :
    phZVal m (phPlusX2 m hm x1 y k) = phInner x1 y + phKSum k := by
  have hi := phInner_bounds x1 y
  have hk := phKSum_bounds (by omega) k
  have ht0 : (0 : ℤ) ≤ (achsT m : ℤ) := Int.natCast_nonneg _
  have hnn : 0 ≤ phInner x1 y + phKSum k + (m : ℤ) ^ 2 := by nlinarith
  dsimp only [phZVal, phPlusX2]
  rw [Int.toNat_of_nonneg hnn]
  ring

/-- Exact integer value of `phMinusX2`. -/
theorem phZVal_phMinusX2 (m : ℕ) (hm : 16384 ≤ m) (x1 : Fin m) (y : PHDom m) (k : PHKVec m) :
    phZVal m (phMinusX2 m hm x1 y k) =
      phInner x1 y + phKSum k - 20 * (m : ℤ) * (achsT m : ℤ) := by
  have hi := phInner_bounds x1 y
  have hk := phKSum_bounds (by omega) k
  have hdom := achs_domain_bounds hm
  have h20 : 20 * (m : ℤ) * (achsT m : ℤ) ≤ (m : ℤ) ^ 2 := by
    have : 20 * m * achsT m < m ^ 2 := by omega
    exact_mod_cast le_of_lt this
  have ht0 : (0 : ℤ) ≤ (achsT m : ℤ) := Int.natCast_nonneg _
  have hnn : 0 ≤ phInner x1 y + phKSum k - 20 * (m : ℤ) * (achsT m : ℤ) + (m : ℤ) ^ 2 := by
    linarith
  dsimp only [phZVal, phMinusX2]
  rw [Int.toNat_of_nonneg hnn]
  ring

/-- On `phPlusX2`, `x₂ > x₁ y₁ + y₂`, so `phBoolExt` evaluates to `false` (`sgn = +1`). -/
theorem phBoolExt_phPlusX2 (m : ℕ) (hm : 16384 ≤ m) (x1 : Fin m) (y : PHDom m) (k : PHKVec m) :
    phBoolExt m (x1, phPlusX2 m hm x1 y k) y = false := by
  dsimp only [phBoolExt]
  rw [phZVal_phPlusX2]
  have hk := phKSum_bounds (by omega) k
  have ht_pos : (1 : ℤ) ≤ (achsT m : ℤ) := by
    dsimp only [achsT]
    have hl : 14 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hm)
    omega
  simp only [decide_eq_false_iff_not, not_le]
  linarith

/-- On `phMinusX2`, `x₂ ≤ x₁ y₁ + y₂`, so `phBoolExt` evaluates to `true` (`sgn = -1`). -/
theorem phBoolExt_phMinusX2 (m : ℕ) (hm : 16384 ≤ m) (x1 : Fin m) (y : PHDom m) (k : PHKVec m) :
    phBoolExt m (x1, phMinusX2 m hm x1 y k) y = true := by
  dsimp only [phBoolExt]
  rw [phZVal_phMinusX2]
  have hk := phKSum_bounds (by omega) k
  simp only [decide_eq_true_eq]
  linarith

/-- The extended `ACHS24` distribution `ν` on `PHExtAlice m × PHDom m`: sample `x₁, y₁ ∼ [m]`,
`y₂ ∼ [m²]`, `k₁, ..., k_t ∼ [20m]` uniformly, and set `x₂ = x₁ y₁ + y₂ + k` or
`x₁ y₁ + y₂ + k - 20 m t` with equal probability `1/2`. -/
noncomputable def phNuDist (m : ℕ) (hm : 16384 ≤ m) :
    ProbDist2 (PHExtAlice m) (PHDom m) where
  prob a y :=
    (1 / (2 * (m : ℝ) ^ 4 * ((20 * (m : ℝ)) ^ achsT m))) *
      ∑ k : PHKVec m,
        ((if a.2 = phPlusX2 m hm a.1 y k then (1 : ℝ) else 0) +
         (if a.2 = phMinusX2 m hm a.1 y k then (1 : ℝ) else 0))
  nonneg a y := by
    refine mul_nonneg (by positivity) ?_
    refine Finset.sum_nonneg fun k _ => add_nonneg ?_ ?_ <;> split_ifs <;> norm_num
  sum_eq_one := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h20m_pos : (0 : ℝ) < (20 * (m : ℝ)) ^ achsT m := by positivity
    have hcard_k : (Fintype.card (PHKVec m) : ℝ) = (20 * (m : ℝ)) ^ achsT m := by
      simp [PHKVec, Fintype.card_fin]
    have hsum :
        (∑ a : PHExtAlice m, ∑ y : PHDom m, ∑ k : PHKVec m,
          ((if a.2 = phPlusX2 m hm a.1 y k then (1 : ℝ) else 0) +
           (if a.2 = phMinusX2 m hm a.1 y k then (1 : ℝ) else 0))) =
        2 * (m : ℝ) ^ 4 * ((20 * (m : ℝ)) ^ achsT m) := by
      rw [Fintype.sum_prod_type]
      have hswap : ∀ x1 : Fin m,
          (∑ z : PHZDom m, ∑ y : PHDom m, ∑ k : PHKVec m,
            ((if z = phPlusX2 m hm x1 y k then (1 : ℝ) else 0) +
             (if z = phMinusX2 m hm x1 y k then (1 : ℝ) else 0))) =
          ∑ y : PHDom m, ∑ k : PHKVec m,
            ((∑ z : PHZDom m, if z = phPlusX2 m hm x1 y k then (1 : ℝ) else 0) +
             (∑ z : PHZDom m, if z = phMinusX2 m hm x1 y k then (1 : ℝ) else 0)) := by
        intro x1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_add_distrib]
      simp_rw [hswap]
      have hinner : ∀ (x1 : Fin m) (y : PHDom m) (k : PHKVec m),
          ((∑ z : PHZDom m, if z = phPlusX2 m hm x1 y k then (1 : ℝ) else 0) +
           (∑ z : PHZDom m, if z = phMinusX2 m hm x1 y k then (1 : ℝ) else 0)) = 2 := by
        intro x1 y k
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        norm_num
      simp_rw [hinner]
      simp [PHDom, Fintype.card_prod, Fintype.card_fin]
      ring
    simp_rw [← Finset.mul_sum]
    rw [hsum]
    field_simp [hm_pos.ne', h20m_pos.ne']

/-- Conditioning event `S`: `x₁ ∈ [m/2]`, `y₁ ∈ [m/2]`, and `y₂ ∈ (m²/4, m²/2]`. -/
def phEventS (m : ℕ) (x1 : Fin m) (y : PHDom m) : Prop :=
  x1.val + 1 ≤ m / 2 ∧ y.1.val + 1 ≤ m / 2 ∧ m ^ 2 / 4 < y.2.val + 1 ∧ y.2.val + 1 ≤ m ^ 2 / 2

instance (m : ℕ) (x1 : Fin m) (y : PHDom m) : Decidable (phEventS m x1 y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Exact probability `Pr_ν[S] = (m/2)² · (m²/2 - m²/4) / m⁴`. -/
noncomputable def phProbS (m : ℕ) : ℝ :=
  ((m / 2 : ℕ) : ℝ) ^ 2 * ((m ^ 2 / 2 - m ^ 2 / 4 : ℕ) : ℝ) / (m : ℝ) ^ 4

/-- `Pr_ν[S] ≥ 1 / 17` for all `m ≥ 16384` (and `Pr_ν[S] = 1 / 16` whenever `4 ∣ m`). -/
theorem phProbS_ge_inv17 {m : ℕ} (hm : 16384 ≤ m) :
    (1 / 17 : ℝ) ≤ phProbS m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h1 : m ≤ 2 * (m / 2) + 1 := by omega
  have h2 : m ^ 2 ≤ 4 * (m ^ 2 / 2 - m ^ 2 / 4) + 2 := by omega
  have hnum : (m : ℝ) ^ 4 ≤ 17 * (((m / 2 : ℕ) : ℝ) ^ 2 * ((m ^ 2 / 2 - m ^ 2 / 4 : ℕ) : ℝ)) := by
    have hm1 : 1 ≤ m := by omega
    have hm22 : 2 ≤ m ^ 2 := by nlinarith
    have ha : (m : ℝ) - 1 ≤ 2 * ((m / 2 : ℕ) : ℝ) := by
      have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1]; simp
      rw [← hc]
      exact_mod_cast (by omega : m - 1 ≤ 2 * (m / 2))
    have hb : (m : ℝ) ^ 2 - 2 ≤ 4 * ((m ^ 2 / 2 - m ^ 2 / 4 : ℕ) : ℝ) := by
      have hc : ((m ^ 2 - 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 - 2 := by
        rw [Nat.cast_sub hm22]; push_cast; ring
      rw [← hc]
      exact_mod_cast (by omega : m ^ 2 - 2 ≤ 4 * (m ^ 2 / 2 - m ^ 2 / 4))
    have hm_r : (16384 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have ha_sq : ((m : ℝ) - 1) ^ 2 ≤ 4 * ((m / 2 : ℕ) : ℝ) ^ 2 := by
      have h0 : 0 ≤ (m : ℝ) - 1 := by linarith
      nlinarith
    have hprod : ((m : ℝ) - 1) ^ 2 * ((m : ℝ) ^ 2 - 2) ≤
        16 * (((m / 2 : ℕ) : ℝ) ^ 2 * ((m ^ 2 / 2 - m ^ 2 / 4 : ℕ) : ℝ)) := by
      have h0a : 0 ≤ ((m : ℝ) - 1) ^ 2 := sq_nonneg _
      have h0b : 0 ≤ (m : ℝ) ^ 2 - 2 := by nlinarith
      nlinarith
    have h16_17 : 16 * (m : ℝ) ^ 4 ≤ 17 * (((m : ℝ) - 1) ^ 2 * ((m : ℝ) ^ 2 - 2)) := by
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ) by positivity,
        show (0 : ℝ) ≤ (m : ℝ) ^ 2 by positivity]
    nlinarith
  dsimp only [phProbS]
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- When `4 ∣ m`, `Pr_ν[S]` equals `1 / 16` exactly. -/
theorem phProbS_eq_inv16 {m : ℕ} (hm : 1 ≤ m) (hdvd : 4 ∣ m) :
    phProbS m = 1 / 16 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : (4 * k) / 2 = 2 * k := by omega
  have h2 : (4 * k) ^ 2 / 2 - (4 * k) ^ 2 / 4 = 4 * k ^ 2 := by
    have : (4 * k) ^ 2 = 16 * k ^ 2 := by ring
    rw [this]
    omega
  dsimp only [phProbS]
  rw [h1, h2]
  push_cast
  field_simp [hk_pos.ne']
  ring

/-- Embed `x₂ : Fin (m²)` (`[1, m²]`) into `PHZDom m` (`[-m², 3m²]`). -/
def phToZDom (m : ℕ) (j : Fin (m ^ 2)) : PHZDom m :=
  ⟨j.val + 1 + m ^ 2, by have := j.isLt; omega⟩

/-- `phZVal m (phToZDom m j) = phPos2 j`. -/
theorem phZVal_phToZDom (m : ℕ) (j : Fin (m ^ 2)) :
    phZVal m (phToZDom m j) = phPos2 j := by
  dsimp only [phZVal, phToZDom, phPos2]
  push_cast
  ring

/-- `phToZDom m` is injective. -/
theorem phToZDom_injective (m : ℕ) : Function.Injective (phToZDom m) := by
  intro a b hab
  have h := congrArg Fin.val hab
  dsimp only [phToZDom] at h
  exact Fin.ext (by omega)

/-- On event `S`, `phPlusX2` and `phMinusX2` always land inside `[1, m²]` (the image of `phToZDom`). -/
theorem phPlus_phMinus_in_range_on_S (m : ℕ) (hm : 16384 ≤ m) (x1 : Fin m) (y : PHDom m)
    (k : PHKVec m) (hS : phEventS m x1 y) :
    (∃ j : Fin (m ^ 2), phPlusX2 m hm x1 y k = phToZDom m j) ∧
    (∃ j : Fin (m ^ 2), phMinusX2 m hm x1 y k = phToZDom m j) := by
  have hdom := achs_domain_bounds hm
  have hk := phKSum_bounds (by omega) k
  have hx1_lo : (1 : ℤ) ≤ phPos1 x1 := (phPos1_bounds x1).1
  have hy1_lo : (1 : ℤ) ≤ phPos1 y.1 := (phPos1_bounds y.1).1
  have hx1_hi : phPos1 x1 ≤ ((m / 2 : ℕ) : ℤ) := by
    dsimp only [phPos1]; exact_mod_cast hS.1
  have hy1_hi : phPos1 y.1 ≤ ((m / 2 : ℕ) : ℤ) := by
    dsimp only [phPos1]; exact_mod_cast hS.2.1
  have hy2_lo : (m : ℤ) ^ 2 / 4 + 1 ≤ phPos2 y.2 := by
    have hc : ((m ^ 2 / 4 : ℕ) : ℤ) = (m : ℤ) ^ 2 / 4 := by push_cast; rfl
    rw [← hc]
    dsimp only [phPos2]; exact_mod_cast hS.2.2.1
  have hy2_hi : phPos2 y.2 ≤ ((m ^ 2 / 2 : ℕ) : ℤ) := by
    dsimp only [phPos2]; exact_mod_cast hS.2.2.2
  have h1 : (1 : ℤ) ≤ phInner x1 y + phKSum k - 20 * (m : ℤ) * (achsT m : ℤ) := by
    have hz := hdom.2.1
    dsimp only [phInner]
    have hprod : 1 ≤ phPos1 x1 * phPos1 y.1 := by nlinarith
    linarith
  have h2 : phInner x1 y + phKSum k ≤ (m : ℤ) ^ 2 := by
    have hz : ((m / 2 : ℕ) : ℤ) ^ 2 + ((m ^ 2 / 2 : ℕ) : ℤ) + 20 * (m : ℤ) * (achsT m : ℤ) ≤
        (m : ℤ) ^ 2 := by exact_mod_cast hdom.2.2.1
    dsimp only [phInner]
    have hprod : phPos1 x1 * phPos1 y.1 ≤ ((m / 2 : ℕ) : ℤ) ^ 2 := by nlinarith
    linarith
  have ht0 : (0 : ℤ) ≤ (achsT m : ℤ) := Int.natCast_nonneg _
  have h20 : (0 : ℤ) ≤ 20 * (m : ℤ) * (achsT m : ℤ) := by positivity
  constructor
  · have hlo : 1 ≤ phInner x1 y + phKSum k := by linarith
    have hhi : phInner x1 y + phKSum k - 1 < (m : ℤ) ^ 2 := by linarith
    refine ⟨⟨(phInner x1 y + phKSum k - 1).toNat, by
      have : ((phInner x1 y + phKSum k - 1).toNat : ℤ) < (m : ℤ) ^ 2 := by
        rw [Int.toNat_of_nonneg (by linarith)]; exact hhi
      exact_mod_cast this⟩, Fin.ext ?_⟩
    dsimp only [phPlusX2, phToZDom]
    zify
    rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)]
    ring
  · have hup : phInner x1 y + phKSum k - 20 * (m : ℤ) * (achsT m : ℤ) ≤ (m : ℤ) ^ 2 := by
      linarith
    have hhi : phInner x1 y + phKSum k - 20 * (m : ℤ) * (achsT m : ℤ) - 1 < (m : ℤ) ^ 2 := by
      linarith
    refine ⟨⟨(phInner x1 y + phKSum k - 20 * (m : ℤ) * (achsT m : ℤ) - 1).toNat, by
      have : ((phInner x1 y + phKSum k - 20 * (m : ℤ) * (achsT m : ℤ) - 1).toNat : ℤ) < (m : ℤ) ^ 2 := by
        rw [Int.toNat_of_nonneg (by linarith)]; exact hhi
      exact_mod_cast this⟩, Fin.ext ?_⟩
    dsimp only [phMinusX2, phToZDom]
    zify
    rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)]
    ring

/-- Exact total `ν`-mass on event `S` equals `phProbS m`. -/
theorem phNuDist_sum_on_S (m : ℕ) (hm : 16384 ≤ m) :
    (∑ x : PHDom m, ∑ y : PHDom m,
      if phEventS m x.1 y then (phNuDist m hm).prob (x.1, phToZDom m x.2) y else 0) =
    phProbS m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h20m_pos : (0 : ℝ) < (20 * (m : ℝ)) ^ achsT m := by positivity
  have hcard_k : (Fintype.card (PHKVec m) : ℝ) = (20 * (m : ℝ)) ^ achsT m := by
    simp [PHKVec, Fintype.card_fin]
  have hinner : ∀ (x1 : Fin m) (y : PHDom m), phEventS m x1 y →
      (∑ x2 : Fin (m ^ 2), ∑ k : PHKVec m,
        ((if phToZDom m x2 = phPlusX2 m hm x1 y k then (1 : ℝ) else 0) +
         (if phToZDom m x2 = phMinusX2 m hm x1 y k then (1 : ℝ) else 0))) =
      2 * ((20 * (m : ℝ)) ^ achsT m) := by
    intro x1 y hS
    rw [Finset.sum_comm]
    have hterm : ∀ k : PHKVec m,
        (∑ x2 : Fin (m ^ 2),
          ((if phToZDom m x2 = phPlusX2 m hm x1 y k then (1 : ℝ) else 0) +
           (if phToZDom m x2 = phMinusX2 m hm x1 y k then (1 : ℝ) else 0))) = 2 := by
      intro k
      obtain ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩ := phPlus_phMinus_in_range_on_S m hm x1 y k hS
      rw [Finset.sum_add_distrib]
      simp_rw [hj1, hj2]
      have hinj := phToZDom_injective m
      have hsum1 : (∑ x2 : Fin (m ^ 2), if phToZDom m x2 = phToZDom m j1 then (1 : ℝ) else 0) = 1 := by
        simp [hinj.eq_iff]
      have hsum2 : (∑ x2 : Fin (m ^ 2), if phToZDom m x2 = phToZDom m j2 then (1 : ℝ) else 0) = 1 := by
        simp [hinj.eq_iff]
      linarith
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_k]
    ring
  have hsum_xy :
      (∑ x : PHDom m, ∑ y : PHDom m,
        if phEventS m x.1 y then (phNuDist m hm).prob (x.1, phToZDom m x.2) y else 0) =
      (1 / (2 * (m : ℝ) ^ 4 * ((20 * (m : ℝ)) ^ achsT m))) *
        ∑ x1 : Fin m, ∑ y : PHDom m,
          if phEventS m x1 y then
            ∑ x2 : Fin (m ^ 2), ∑ k : PHKVec m,
              ((if phToZDom m x2 = phPlusX2 m hm x1 y k then (1 : ℝ) else 0) +
               (if phToZDom m x2 = phMinusX2 m hm x1 y k then (1 : ℝ) else 0))
          else 0 := by
    rw [Fintype.sum_prod_type]
    have hsw :
        (∑ x1 : Fin m, ∑ x2 : Fin (m ^ 2), ∑ y : PHDom m,
          if phEventS m x1 y then (phNuDist m hm).prob (x1, phToZDom m x2) y else 0) =
        ∑ x1 : Fin m, ∑ y : PHDom m, ∑ x2 : Fin (m ^ 2),
          if phEventS m x1 y then (phNuDist m hm).prob (x1, phToZDom m x2) y else 0 := by
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_comm
    rw [hsw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hS : phEventS m x1 y
    · simp only [hS, ↓reduceIte, phNuDist, ← Finset.mul_sum]
    · simp [hS]
  rw [hsum_xy]
  have hcond : ∀ x1 : Fin m, ∀ y : PHDom m,
      (if phEventS m x1 y then
        ∑ x2 : Fin (m ^ 2), ∑ k : PHKVec m,
          ((if phToZDom m x2 = phPlusX2 m hm x1 y k then (1 : ℝ) else 0) +
           (if phToZDom m x2 = phMinusX2 m hm x1 y k then (1 : ℝ) else 0))
       else 0) =
      if phEventS m x1 y then 2 * ((20 * (m : ℝ)) ^ achsT m) else 0 := by
    intro x1 y
    split_ifs with hS
    · exact hinner x1 y hS
    · rfl
  simp_rw [hcond]
  -- Count `(x₁, y₁, y₂)` satisfying `phEventS m x₁ y`.
  let Sx : Finset (Fin m) := Finset.univ.filter fun x1 : Fin m => x1.val + 1 ≤ m / 2
  let Sy : Finset (PHDom m) := Finset.univ.filter fun y : PHDom m =>
    y.1.val + 1 ≤ m / 2 ∧ m ^ 2 / 4 < y.2.val + 1 ∧ y.2.val + 1 ≤ m ^ 2 / 2
  have hSx_card : Sx.card = m / 2 := by
    rw [← Finset.card_range (m / 2)]
    refine Finset.card_bij (fun x1 _ => x1.val) ?_ ?_ ?_
    · intro x1 hx1
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx1).2; omega)
    · intro a _ b _ h; exact Fin.ext h
    · intro i hi
      have hi_lt : i < m / 2 := Finset.mem_range.mp hi
      exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
  have hSy_card : Sy.card = (m / 2) * (m ^ 2 / 2 - m ^ 2 / 4) := by
    let Sy1 : Finset (Fin m) := Finset.univ.filter fun y1 : Fin m => y1.val + 1 ≤ m / 2
    let Sy2 : Finset (Fin (m ^ 2)) := Finset.univ.filter fun y2 : Fin (m ^ 2) =>
      m ^ 2 / 4 < y2.val + 1 ∧ y2.val + 1 ≤ m ^ 2 / 2
    have hprod : Sy = Sy1 ×ˢ Sy2 := by
      ext y
      simp only [Sy, Sy1, Sy2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    have hSy1 : Sy1.card = m / 2 := by simpa [Sy1, Sx] using hSx_card
    have hSy2 : Sy2.card = m ^ 2 / 2 - m ^ 2 / 4 := by
      have hm2_16 : 16 ≤ m ^ 2 := by nlinarith
      have hle : m ^ 2 / 4 < m ^ 2 / 2 := by omega
      have hcard_icc : (Finset.Icc (m ^ 2 / 4) (m ^ 2 / 2 - 1)).card = m ^ 2 / 2 - m ^ 2 / 4 := by
        rw [Nat.card_Icc]
        omega
      rw [← hcard_icc]
      refine Finset.card_bij (fun y2 _ => y2.val) ?_ ?_ ?_
      · intro y2 hy2
        have h := (Finset.mem_filter.mp hy2).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
    rw [hprod, Finset.card_product, hSy1, hSy2]
  have hsum_ind :
      (∑ x1 : Fin m, ∑ y : PHDom m,
        if phEventS m x1 y then (2 * ((20 * (m : ℝ)) ^ achsT m) : ℝ) else 0) =
      (((m / 2 : ℕ) : ℝ) ^ 2 * ((m ^ 2 / 2 - m ^ 2 / 4 : ℕ) : ℝ)) *
        (2 * ((20 * (m : ℝ)) ^ achsT m)) := by
    have hpt : ∀ x1 : Fin m,
        (∑ y : PHDom m, if phEventS m x1 y then (2 * ((20 * (m : ℝ)) ^ achsT m) : ℝ) else 0) =
        if x1 ∈ Sx then (Sy.card : ℝ) * (2 * ((20 * (m : ℝ)) ^ achsT m)) else 0 := by
      intro x1
      by_cases hx : x1 ∈ Sx
      · have hx' : x1.val + 1 ≤ m / 2 := (Finset.mem_filter.mp hx).2
        have heq : (∑ y : PHDom m,
            if phEventS m x1 y then (2 * ((20 * (m : ℝ)) ^ achsT m) : ℝ) else 0) =
            ∑ y : PHDom m, if y ∈ Sy then (2 * ((20 * (m : ℝ)) ^ achsT m) : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [phEventS, Sy, Finset.mem_filter, Finset.mem_univ, true_and, hx', true_and]
        rw [heq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        simp only [hx, ↓reduceIte]
      · have hx' : ¬ x1.val + 1 ≤ m / 2 := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have heq : (∑ y : PHDom m,
            if phEventS m x1 y then (2 * ((20 * (m : ℝ)) ^ achsT m) : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          simp [phEventS, hx']
        simp only [hx, ↓reduceIte, heq]
    simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, hSx_card, hSy_card]
    push_cast
    ring
  rw [hsum_ind]
  dsimp only [phProbS]
  field_simp [hm_pos.ne', h20m_pos.ne']

/-- The conditioned `ACHS24` distribution `μ = ν | S` on `PHDom m × PHDom m`. -/
noncomputable def phMuDist (m : ℕ) (hm : 16384 ≤ m) : ProbDist2 (PHDom m) (PHDom m) where
  prob x y :=
    if phEventS m x.1 y then (1 / phProbS m) * (phNuDist m hm).prob (x.1, phToZDom m x.2) y else 0
  nonneg x y := by
    split_ifs
    · have hps : (0 : ℝ) < phProbS m := lt_of_lt_of_le (by norm_num) (phProbS_ge_inv17 hm)
      exact mul_nonneg (by positivity) ((phNuDist m hm).nonneg _ _)
    · norm_num
  sum_eq_one := by
    have hps_ne : phProbS m ≠ 0 := (lt_of_lt_of_le (by norm_num) (phProbS_ge_inv17 hm)).ne'
    have hrew :
        (∑ x : PHDom m, ∑ y : PHDom m,
          if phEventS m x.1 y then (1 / phProbS m) * (phNuDist m hm).prob (x.1, phToZDom m x.2) y else 0) =
        (1 / phProbS m) * ∑ x : PHDom m, ∑ y : PHDom m,
          if phEventS m x.1 y then (phNuDist m hm).prob (x.1, phToZDom m x.2) y else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hrew, phNuDist_sum_on_S m hm]
    field_simp [hps_ne]

/-- **Conditioning Reduction (`phMuDist_rectDisc_le_nu`):**
For every `m ≥ 16384` and every rectangle `A × B ⊆ PHDom m × PHDom m`,
`Disc_μ^{A×B}(phBool m) ≤ (1 / Pr_ν[S]) · Disc_ν^{A'×B'}(phBoolExt m)`
for explicit restricted rectangles `A' ⊆ PHExtAlice m` and `B' ⊆ PHDom m`. -/
theorem phMuDist_rectDisc_le_nu (m : ℕ) (hm : 16384 ≤ m) (A B : Finset (PHDom m)) :
    ∃ (A' : Finset (PHExtAlice m)) (B' : Finset (PHDom m)),
      rectDisc (phMuDist m hm) (phBool m) A B ≤
        (1 / phProbS m) * rectDisc (phNuDist m hm) (phBoolExt m) A' B' := by
  let A' : Finset (PHExtAlice m) :=
    (A.filter fun x : PHDom m => x.1.val + 1 ≤ m / 2).map
      (⟨fun x : PHDom m => (x.1, phToZDom m x.2), fun a b hab =>
        Prod.ext (congrArg (fun p : PHExtAlice m => p.1) hab)
          (phToZDom_injective m (congrArg (fun p : PHExtAlice m => p.2) hab))⟩ :
        PHDom m ↪ PHExtAlice m)
  let B' : Finset (PHDom m) :=
    B.filter fun y => y.1.val + 1 ≤ m / 2 ∧ m ^ 2 / 4 < y.2.val + 1 ∧ y.2.val + 1 ≤ m ^ 2 / 2
  refine ⟨A', B', ?_⟩
  have hps_pos : 0 < phProbS m := lt_of_lt_of_le (by norm_num) (phProbS_ge_inv17 hm)
  have hbool_eq : ∀ x : PHDom m, ∀ y : PHDom m,
      phBool m x y = phBoolExt m (x.1, phToZDom m x.2) y := fun x y => by
    dsimp only [phBool, phBoolExt]
    rw [phZVal_phToZDom]
  have hsum_eq :
      (∑ x ∈ A, ∑ y ∈ B, (phMuDist m hm).prob x y * sgn (phBool m x y)) =
      (1 / phProbS m) *
        ∑ a ∈ A', ∑ y ∈ B', (phNuDist m hm).prob a y * sgn (phBoolExt m a y) := by
    have hleft :
        (∑ x ∈ A, ∑ y ∈ B, (phMuDist m hm).prob x y * sgn (phBool m x y)) =
        (1 / phProbS m) *
          ∑ x ∈ A.filter (fun x => x.1.val + 1 ≤ m / 2), ∑ y ∈ B',
            (phNuDist m hm).prob (x.1, phToZDom m x.2) y * sgn (phBoolExt m (x.1, phToZDom m x.2) y) := by
      have hterm : ∀ x ∈ A,
          (∑ y ∈ B, (phMuDist m hm).prob x y * sgn (phBool m x y)) =
          if x.1.val + 1 ≤ m / 2 then
            (1 / phProbS m) * ∑ y ∈ B',
              (phNuDist m hm).prob (x.1, phToZDom m x.2) y * sgn (phBoolExt m (x.1, phToZDom m x.2) y)
          else 0 := by
        intro x _
        by_cases hx : x.1.val + 1 ≤ m / 2
        · simp only [hx, ↓reduceIte, Finset.mul_sum]
          have heq : (∑ y ∈ B, (phMuDist m hm).prob x y * sgn (phBool m x y)) =
              ∑ y ∈ B, if y ∈ B' then
                (1 / phProbS m) *
                  ((phNuDist m hm).prob (x.1, phToZDom m x.2) y * sgn (phBoolExt m (x.1, phToZDom m x.2) y))
              else 0 := by
            refine Finset.sum_congr rfl fun y hy => ?_
            by_cases hyB : y ∈ B'
            · have hy' := (Finset.mem_filter.mp hyB).2
              have hS : phEventS m x.1 y := ⟨hx, hy'⟩
              simp only [phMuDist, hS, ↓reduceIte, hyB, hbool_eq]
              ring
            · have hS : ¬ phEventS m x.1 y := fun h =>
                hyB (Finset.mem_filter.mpr ⟨hy, h.2⟩)
              simp only [phMuDist, hS, ↓reduceIte, zero_mul, hyB]
          rw [heq, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y
          simp only [Finset.mem_filter, B']
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h⟩⟩
        · simp only [hx, ↓reduceIte]
          refine Finset.sum_eq_zero fun y _ => ?_
          have hS : ¬ phEventS m x.1 y := fun h => hx h.1
          simp [phMuDist, hS]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]
    have hmap :
        (∑ a ∈ A', ∑ y ∈ B', (phNuDist m hm).prob a y * sgn (phBoolExt m a y)) =
        ∑ x ∈ A.filter (fun x => x.1.val + 1 ≤ m / 2), ∑ y ∈ B',
          (phNuDist m hm).prob (x.1, phToZDom m x.2) y * sgn (phBoolExt m (x.1, phToZDom m x.2) y) := by
      dsimp only [A']
      rw [Finset.sum_map]
      rfl
    rw [hleft, hmap]
  dsimp only [rectDisc]
  rw [hsum_eq, abs_mul, abs_of_nonneg (by positivity)]

/-- Concrete `17 · Disc_ν` corollary of `phMuDist_rectDisc_le_nu` for all `m ≥ 16384`. -/
theorem phMuDist_rectDisc_le_17_nu (m : ℕ) (hm : 16384 ≤ m) (A B : Finset (PHDom m)) :
    ∃ (A' : Finset (PHExtAlice m)) (B' : Finset (PHDom m)),
      rectDisc (phMuDist m hm) (phBool m) A B ≤
        17 * rectDisc (phNuDist m hm) (phBoolExt m) A' B' := by
  obtain ⟨A', B', hle⟩ := phMuDist_rectDisc_le_nu m hm A B
  have hinv : 1 / phProbS m ≤ 17 := by
    have hp := phProbS_ge_inv17 hm
    have hps_pos : 0 < phProbS m := lt_of_lt_of_le (by norm_num) hp
    rw [div_le_iff₀ hps_pos]
    linarith
  refine ⟨A', B', hle.trans (mul_le_mul_of_nonneg_right hinv (abs_nonneg _))⟩

/-- Sharp `16 · Disc_ν` corollary of `phMuDist_rectDisc_le_nu` when `4 ∣ m`. -/
theorem phMuDist_rectDisc_le_16_nu (m : ℕ) (hm : 16384 ≤ m) (hdvd : 4 ∣ m)
    (A B : Finset (PHDom m)) :
    ∃ (A' : Finset (PHExtAlice m)) (B' : Finset (PHDom m)),
      rectDisc (phMuDist m hm) (phBool m) A B ≤
        16 * rectDisc (phNuDist m hm) (phBoolExt m) A' B' := by
  obtain ⟨A', B', hle⟩ := phMuDist_rectDisc_le_nu m hm A B
  rw [phProbS_eq_inv16 (by omega) hdvd] at hle
  norm_num at hle
  exact ⟨A', B', hle⟩

/-- Conditional distribution `ν_{x₁}^B` on `ZMod p` of `(x₁ y₁ + y₂ + k) mod p` given `(y₁, y₂) ∼ B`
and `k = k₁ + ... + k_t` (`k_j ∼ [20m]`). -/
noncomputable def nuXB_achs (m p : ℕ) (B : Finset (PHDom m)) (x1 : Fin m) (w : ZMod p) : ℝ :=
  if B.card = 0 then 0
  else
    (1 / ((B.card : ℝ) * ((20 * (m : ℝ)) ^ achsT m))) *
      ∑ y ∈ B, ∑ k : PHKVec m,
        if (((phInner x1 y + phKSum k : ℤ) : ZMod p) = w) then (1 : ℝ) else 0

/-- Embed `z : PHZDom m` (`[-m², 3m²]`) into `ZMod p`. -/
def phEmbedZ (m p : ℕ) (z : PHZDom m) : ZMod p :=
  (phZVal m z : ZMod p)

/-- Injectivity of `phEmbedZ m p` whenever `4 m² + 1 ≤ p`. -/
theorem phEmbedZ_injective {m p : ℕ} (hp : 4 * m ^ 2 + 1 ≤ p) :
    Function.Injective (phEmbedZ m p) := by
  intro z₁ z₂ heq
  dsimp only [phEmbedZ] at heq
  have hsub : ((phZVal m z₁ - phZVal m z₂ : ℤ) : ZMod p) = 0 := by
    push_cast
    exact sub_eq_zero.mpr heq
  have hdvd : (p : ℤ) ∣ phZVal m z₁ - phZVal m z₂ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsub
  have hb1 := phZVal_bounds m z₁
  have hb2 := phZVal_bounds m z₂
  have hpZ : 4 * (m : ℤ) ^ 2 + 1 ≤ (p : ℤ) := by exact_mod_cast hp
  have habs : |phZVal m z₁ - phZVal m z₂| < (p : ℤ) := by
    rw [abs_lt]; constructor <;> linarith
  have hzero : phZVal m z₁ - phZVal m z₂ = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by
      by_contra hne
      have hq1 : 1 ≤ |q| := Int.one_le_abs hne
      have hpq : (p : ℤ) ≤ |phZVal m z₁ - phZVal m z₂| := by
        rw [hq, abs_mul, abs_of_nonneg (by linarith)]
        nlinarith
      linarith
    rw [hq, hq0, mul_zero]
  have hval : (z₁.val : ℤ) = (z₂.val : ℤ) := by
    dsimp only [phZVal] at hzero; linarith
  exact Fin.ext (by exact_mod_cast hval)

/-- Wrap-around-free characterization of `z = phPlusX2` and `z = phMinusX2` inside `ZMod p`
for `m ≥ 16384` and `4 m² + 1 ≤ p`. -/
theorem ph_wrap_around_free {m p : ℕ} (hm : 16384 ≤ m) (hp : 4 * m ^ 2 + 1 ≤ p)
    (x1 : Fin m) (y : PHDom m) (k : PHKVec m) (z : PHZDom m) :
    (z = phPlusX2 m hm x1 y k ↔
      (((phInner x1 y + phKSum k : ℤ) : ZMod p) = phEmbedZ m p z)) ∧
    (z = phMinusX2 m hm x1 y k ↔
      (((phInner x1 y + phKSum k : ℤ) : ZMod p) =
        phEmbedZ m p z + ((20 * m * achsT m : ℕ) : ZMod p))) := by
  have hinj := phEmbedZ_injective hp
  constructor
  · rw [← hinj.eq_iff]
    dsimp only [phEmbedZ]
    rw [phZVal_phPlusX2]
    exact eq_comm
  · rw [← hinj.eq_iff]
    dsimp only [phEmbedZ]
    rw [phZVal_phMinusX2]
    have hcast :
        ((phInner x1 y + phKSum k - 20 * (m : ℤ) * (achsT m : ℤ) : ℤ) : ZMod p) =
        ((phInner x1 y + phKSum k : ℤ) : ZMod p) - ((20 * m * achsT m : ℕ) : ZMod p) := by
      push_cast; ring
    rw [hcast]
    constructor
    · intro h
      have h' := congrArg (· + ((20 * m * achsT m : ℕ) : ZMod p)) h
      simpa [sub_add_cancel] using h'.symm
    · intro h
      have h' := congrArg (· - ((20 * m * achsT m : ℕ) : ZMod p)) h
      simpa [add_sub_cancel_right] using h'.symm

/-- Exact rectangle correlation identity under `phNuDist`: for nonempty `B ⊆ [m] × [m²]` and
`4 m² + 1 ≤ p`, the signed rectangle sum equals
`(|B| / (2 m⁴)) ∑_{x₁} ∑_{z ∈ A_{x₁}} (ν_{x₁}^B(z) - ν_{x₁}^B(z + 20 m t))`. -/
theorem phNuDist_rectCorr_eq_shift_sum {m p : ℕ} (hm : 16384 ≤ m) (hp : 4 * m ^ 2 + 1 ≤ p)
    (A : Finset (PHExtAlice m)) (B : Finset (PHDom m)) (hB : B.Nonempty) :
    (∑ a ∈ A, ∑ y ∈ B, (phNuDist m hm).prob a y * sgn (phBoolExt m a y)) =
      ((B.card : ℝ) / (2 * (m : ℝ) ^ 4)) *
        ∑ x1 : Fin m,
          ∑ z ∈ (Finset.univ.filter fun z : PHZDom m => (x1, z) ∈ A),
            (nuXB_achs m p B x1 (phEmbedZ m p z) -
              nuXB_achs m p B x1 (phEmbedZ m p z + ((20 * m * achsT m : ℕ) : ZMod p))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h20m_pos : (0 : ℝ) < (20 * (m : ℝ)) ^ achsT m := by positivity
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hB_ne0 : B.card ≠ 0 := hB.card_pos.ne'
  have hterm : ∀ (a : PHExtAlice m) (y : PHDom m),
      (phNuDist m hm).prob a y * sgn (phBoolExt m a y) =
      (1 / (2 * (m : ℝ) ^ 4 * ((20 * (m : ℝ)) ^ achsT m))) *
        ∑ k : PHKVec m,
          ((if (((phInner a.1 y + phKSum k : ℤ) : ZMod p) = phEmbedZ m p a.2)
            then (1 : ℝ) else 0) -
           (if (((phInner a.1 y + phKSum k : ℤ) : ZMod p) =
              phEmbedZ m p a.2 + ((20 * m * achsT m : ℕ) : ZMod p)) then (1 : ℝ) else 0)) := by
    intro a y
    dsimp only [phNuDist]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hw := ph_wrap_around_free hm hp a.1 y k a.2
    rw [add_mul]
    have h1 : (if a.2 = phPlusX2 m hm a.1 y k then (1 : ℝ) else 0) * sgn (phBoolExt m a y) =
        if (((phInner a.1 y + phKSum k : ℤ) : ZMod p) = phEmbedZ m p a.2) then 1 else 0 := by
      by_cases heq : a.2 = phPlusX2 m hm a.1 y k
      · have hmod := hw.1.mp heq
        have ha : a = (a.1, phPlusX2 m hm a.1 y k) := Prod.ext rfl heq
        simp only [heq, hmod, ↓reduceIte, one_mul]
        rw [ha, phBoolExt_phPlusX2]
        rfl
      · have hmod : ¬ (((phInner a.1 y + phKSum k : ℤ) : ZMod p) = phEmbedZ m p a.2) :=
          fun h => heq (hw.1.mpr h)
        simp only [heq, hmod, ↓reduceIte, zero_mul]
    have h2 : (if a.2 = phMinusX2 m hm a.1 y k then (1 : ℝ) else 0) * sgn (phBoolExt m a y) =
        -(if (((phInner a.1 y + phKSum k : ℤ) : ZMod p) =
            phEmbedZ m p a.2 + ((20 * m * achsT m : ℕ) : ZMod p)) then 1 else 0) := by
      by_cases heq : a.2 = phMinusX2 m hm a.1 y k
      · have hmod := hw.2.mp heq
        have ha : a = (a.1, phMinusX2 m hm a.1 y k) := Prod.ext rfl heq
        simp only [heq, hmod, ↓reduceIte, one_mul]
        rw [ha, phBoolExt_phMinusX2]
        rfl
      · have hmod : ¬ (((phInner a.1 y + phKSum k : ℤ) : ZMod p) =
            phEmbedZ m p a.2 + ((20 * m * achsT m : ℕ) : ZMod p)) :=
          fun h => heq (hw.2.mpr h)
        simp only [heq, hmod, ↓reduceIte, zero_mul, neg_zero]
    rw [h1, h2, sub_eq_add_neg]
  have hfiber :
      ∀ (F : PHExtAlice m → ℝ),
        (∑ a ∈ A, F a) =
        ∑ x1 : Fin m, ∑ z ∈ (Finset.univ.filter fun z : PHZDom m => (x1, z) ∈ A), F (x1, z) := by
    intro F
    have h1 : (∑ a ∈ A, F a) = ∑ a : PHExtAlice m, if a ∈ A then F a else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext a; simp) fun _ _ => rfl
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [← Finset.sum_filter]
  rw [hfiber]
  simp_rw [hterm, ← Finset.mul_sum]
  have hnu : ∀ (x1 : Fin m) (z : PHZDom m),
      (∑ y ∈ B, ∑ k : PHKVec m,
        ((if (((phInner x1 y + phKSum k : ℤ) : ZMod p) = phEmbedZ m p z)
          then (1 : ℝ) else 0) -
         (if (((phInner x1 y + phKSum k : ℤ) : ZMod p) =
            phEmbedZ m p z + ((20 * m * achsT m : ℕ) : ZMod p)) then (1 : ℝ) else 0))) =
      ((B.card : ℝ) * ((20 * (m : ℝ)) ^ achsT m)) *
        (nuXB_achs m p B x1 (phEmbedZ m p z) -
          nuXB_achs m p B x1 (phEmbedZ m p z + ((20 * m * achsT m : ℕ) : ZMod p))) := by
    intro x1 z
    simp only [nuXB_achs, hB_ne0, ↓reduceIte, Finset.sum_sub_distrib]
    have hbn : (B.card : ℝ) * ((20 * (m : ℝ)) ^ achsT m) ≠ 0 := by positivity
    field_simp [hbn]
  simp_rw [hnu, ← Finset.mul_sum]
  field_simp [hm_pos.ne', h20m_pos.ne']

/-- **`ACHS24` Discrepancy-to-Shift-TV Bound (`phNuDist_rectDisc_le_shift_tv`):**
For `m ≥ 16384`, `4 m² + 1 ≤ p`, and any nonempty `B ⊆ [m] × [m²]`,
`Disc_ν^{A×B}(phBoolExt m) ≤ (|B| · p / (2 m³)) · E_{x₁ ∼ [m], w ∼ ZMod p} |ν_{x₁}^B(w) - ν_{x₁}^B(w + 20 m t)|`. -/
theorem phNuDist_rectDisc_le_shift_tv {m p : ℕ} [NeZero p] (hm : 16384 ≤ m)
    (hp : 4 * m ^ 2 + 1 ≤ p) (A : Finset (PHExtAlice m)) (B : Finset (PHDom m))
    (hB : B.Nonempty) :
    rectDisc (phNuDist m hm) (phBoolExt m) A B ≤
      ((B.card : ℝ) * (p : ℝ) / (2 * (m : ℝ) ^ 3)) *
        ((1 / ((m : ℝ) * (p : ℝ))) *
          ∑ x1 : Fin m, ∑ w : ZMod p,
            |nuXB_achs m p B x1 w -
              nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))|) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  dsimp only [rectDisc]
  rw [phNuDist_rectCorr_eq_shift_sum hm hp A B hB, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (B.card : ℝ) / (2 * (m : ℝ) ^ 4))]
  have hfactor :
      ((B.card : ℝ) * (p : ℝ) / (2 * (m : ℝ) ^ 3)) * (1 / ((m : ℝ) * (p : ℝ))) =
      (B.card : ℝ) / (2 * (m : ℝ) ^ 4) := by
    field_simp [hm_pos.ne', hp_pos.ne']
  rw [← mul_assoc, hfactor]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    |∑ x1 : Fin m,
        ∑ z ∈ (Finset.univ.filter fun z : PHZDom m => (x1, z) ∈ A),
          (nuXB_achs m p B x1 (phEmbedZ m p z) -
            nuXB_achs m p B x1 (phEmbedZ m p z + ((20 * m * achsT m : ℕ) : ZMod p)))|
      ≤ ∑ x1 : Fin m,
          |∑ z ∈ (Finset.univ.filter fun z : PHZDom m => (x1, z) ∈ A),
            (nuXB_achs m p B x1 (phEmbedZ m p z) -
              nuXB_achs m p B x1 (phEmbedZ m p z + ((20 * m * achsT m : ℕ) : ZMod p)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x1 : Fin m,
          ∑ z ∈ (Finset.univ.filter fun z : PHZDom m => (x1, z) ∈ A),
            |nuXB_achs m p B x1 (phEmbedZ m p z) -
              nuXB_achs m p B x1 (phEmbedZ m p z + ((20 * m * achsT m : ℕ) : ZMod p))| :=
        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x1 : Fin m, ∑ w : ZMod p,
          |nuXB_achs m p B x1 w -
            nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))| := by
        refine Finset.sum_le_sum fun x1 _ => ?_
        let emb : PHZDom m ↪ ZMod p := ⟨phEmbedZ m p, phEmbedZ_injective hp⟩
        let Ax : Finset (PHZDom m) := Finset.univ.filter fun z : PHZDom m => (x1, z) ∈ A
        have hmap :
            (∑ z ∈ Ax,
              |nuXB_achs m p B x1 (phEmbedZ m p z) -
                nuXB_achs m p B x1 (phEmbedZ m p z + ((20 * m * achsT m : ℕ) : ZMod p))|) =
            ∑ w ∈ Ax.map emb,
              |nuXB_achs m p B x1 w -
                nuXB_achs m p B x1 (w + ((20 * m * achsT m : ℕ) : ZMod p))| := by
          rw [Finset.sum_map]; rfl
        rw [hmap]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _

end PNP.ACHS24HalfplaneHardDistCore

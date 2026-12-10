/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFS86CommClassTaxonomyCore
import PNP.BFS86ProjectionReductionsAndCompleteCore
import PNP.RS10ForsterSignRankCore
import PNP.SherstovDiscrepancyAndCommLB
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Hatami–Hosseini–Lovett (2020): Sign-Rank 3 Construction, Hard Distribution, & Sign-Rank 1–2 Floor

This module establishes the combinatorial, geometric, and communication-theoretic foundations for
Hamed Hatami, Kaave Hosseini, and Shachar Lovett, *"Sign Rank vs Discrepancy"*, *35th Computational
Complexity Conference (CCC 2020)*, LIPIcs Vol. 169, Art. 18, pp. 18:1–18:14
(`doi:10.4230/LIPIcs.CCC.2020.18`; ECCC `TR19-067`), unconditionally in Lean 4 using only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Explicit Sign-Rank 3 Boolean Matrix & Constant `UPP^{cc}` Cost (`Section 1`):**
   - Defines `hhlBool N` on Alice's domain `([N]^2 × [-3N^2, 3N^2])` and Bob's domain `[N]^2` by
     `hhlBool N (x, z) y = decide (z ≤ ⟨x, y⟩)`, so `sgn (hhlBool N (x, z) y) = +1` iff
     `z > ⟨x, y⟩` and `-1` iff `z ≤ ⟨x, y⟩`.
   - Proves `hhlBool_hasSignRankLe_three` via the exact half-integer-shifted rank-3 inner product
     `⟨(z - 1/2, -x₁, -x₂), (1, y₁, y₂)⟩ ∈ ℤ + 1/2`, yielding `HasUPPCost (hhlBool N) 4` via
     `RS10ForsterSignRankCore.paturi_simon_upp_of_signRank` and `InUPPcc hhlFamily` for the
     dyadic communication family `hhlFamily` (`N = 2^(n+1)`, `inputBits n = 4n + 7`).
2. **Distributional Rectangle Discrepancy & Protocol Lower-Bound Bridges (`Section 2`):**
   - Defines finite probability distributions `ProbDist2 X Y` and rectangle discrepancy
     `rectDisc μ f A B = |∑ x ∈ A, ∑ y ∈ B, μ.prob x y * sgn (f x y)|`.
   - Connects `rectDisc` directly to `SherstovDiscrepancyAndCommLB.randComm_generalized_discrepancy_lb`
     for arbitrary public-coin `RandProtocol`, bounded-error `HasBPPCost`, and weakly unbounded-error
     `HasPPCost` (`1 ≤ 2^(2c) · D`).
3. **Balanced Hard Distribution `ν` & Wrap-Around-Free `ℤ → ZMod p` Reduction (`Section 3`):**
   - Selects a Bertrand prime `p ∈ [6N² + 1, 12N²]` (`exists_hhl_prime`), constructs the balanced
     hard distribution `hhlHardDist N hN`, proves injectivity of `[-3N², 3N²] ↪ ZMod p` and
     wrap-around-free translation matching, and proves the exact rectangle-discrepancy-to-shift-TV
     bound (`hhlHardDist_rectDisc_le_shift_tv`).
4. **Section 3 of HHL '20 — Combinatorial Simplicity of Sign-Rank `1` and `2` (`Section 4`):**
   - Proves every sign-rank `1` matrix has `rectDisc μ f A B ≥ 1 / 4` under every distribution `μ`
     (`signRank_one_rectDisc_ge_quarter`).
   - Uses a finite rational Pythagorean rotation `pythRot t` (avoiding transcendental trigonometry)
     to perturb any sign-rank `2` realization off the coordinate axes, decomposes all four sign
     quadrants uniformly into order-preserving embeddings into `gtMatrix (n + 1)`, and combines
     with `BFS86ProjectionReductionsAndCompleteCore.gtMatrix_hasBPPCost` to prove
     `HasBPPCost f (d * (t + 1) + 4)` (`O(log n · log log n)`) and
     `rectDisc μ f A B ≥ 1 / (3 * 2 ^ (d * (t + 1) + 4))` (`signRank_two_rectDisc_lb`).
-/

set_option autoImplicit false

namespace PNP.HHL20SignRankThreeHardDistCore

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.CommunicationComplexityClassesCore (CommFamily PubRandProtocol HasBPPCost countFin
  polylogCost_const)
open PNP.BFS86CommClassTaxonomyCore (HasPPCost HasUPPCost InUPPcc detCommPullback
  detCommPullback_eval detCommPullback_ccCost)
open PNP.LovettRootRankProtocolTheorem (gtMatrix)
open PNP.BFS86ProjectionReductionsAndCompleteCore (gtMatrix_hasBPPCost)
open PNP.SherstovApproxDegreeDualCore (sgn)
open PNP.GoosPitassiCBSLiftingEngine (RandProtocol)
open PNP.SherstovDiscrepancyAndCommLB (abs_sgn_eq_one PrivRandProtocol PrivComputesPP HasSignRankLe
  randComm_generalized_discrepancy_lb)
open PNP.RS10ForsterSignRankCore (sgnMatrix isSignMatrix_sgnMatrix signRank signRank_le_iff
  paturi_simon_upp_of_signRank)

/-! ## Section 1: Explicit Sign-Rank 3 Boolean Matrix `hhlBool N` & `hhlFamily` -/

/-- Two-dimensional grid point `[N]²` encoded as `Fin N × Fin N` (1-indexed via `hhlPos`). -/
abbrev HHLVec (N : ℕ) : Type := Fin N × Fin N

/-- Integer threshold domain `[-3N², 3N²]` encoded as `Fin (6 * N ^ 2 + 1)`. -/
abbrev HHLZDom (N : ℕ) : Type := Fin (6 * N ^ 2 + 1)

/-- Alice's input `(x, z) ∈ [N]² × [-3N², 3N²]` in HHL '20 Theorem 7. -/
abbrev HHLAlice (N : ℕ) : Type := HHLVec N × HHLZDom N

/-- Bob's input `y ∈ [N]²` in HHL '20 Theorem 7. -/
abbrev HHLBob (N : ℕ) : Type := HHLVec N

/-- Positive integer coordinate `i.val + 1 ∈ [1, N]` corresponding to `i : Fin N`. -/
def hhlPos {N : ℕ} (i : Fin N) : ℤ := (i.val : ℤ) + 1

/-- Two-dimensional integer inner product `⟨x, y⟩ = x₁ y₁ + x₂ y₂` on `[N]²`. -/
def hhlInner {N : ℕ} (x y : HHLVec N) : ℤ :=
  hhlPos x.1 * hhlPos y.1 + hhlPos x.2 * hhlPos y.2

/-- Integer threshold value `z.val - 3N² ∈ [-3N², 3N²]` corresponding to `z : HHLZDom N`. -/
def hhlZVal (N : ℕ) (z : HHLZDom N) : ℤ := (z.val : ℤ) - 3 * (N : ℤ) ^ 2

/-- The HHL '20 Boolean communication function: `false` (`sgn = +1`) when `z > ⟨x, y⟩`,
and `true` (`sgn = -1`) when `z ≤ ⟨x, y⟩`. -/
def hhlBool (N : ℕ) (a : HHLAlice N) (b : HHLBob N) : Bool :=
  decide (hhlZVal N a.2 ≤ hhlInner a.1 b)

/-- Positive bounds `1 ≤ hhlPos i ≤ N` for `i : Fin N`. -/
theorem hhlPos_bounds {N : ℕ} (i : Fin N) : 1 ≤ hhlPos i ∧ hhlPos i ≤ (N : ℤ) := by
  dsimp only [hhlPos]
  have hi : i.val < N := i.isLt
  omega

/-- Range bounds `2 ≤ hhlInner x y ≤ 2N²` for `x, y ∈ [N]²`. -/
theorem hhlInner_bounds {N : ℕ} (x y : HHLVec N) :
    2 ≤ hhlInner x y ∧ hhlInner x y ≤ 2 * (N : ℤ) ^ 2 := by
  have hx1 := hhlPos_bounds x.1
  have hx2 := hhlPos_bounds x.2
  have hy1 := hhlPos_bounds y.1
  have hy2 := hhlPos_bounds y.2
  dsimp only [hhlInner]
  constructor
  · nlinarith
  · nlinarith

/-- Range bounds `-3N² ≤ hhlZVal N z ≤ 3N²` for `z : HHLZDom N`. -/
theorem hhlZVal_bounds (N : ℕ) (z : HHLZDom N) :
    -(3 * (N : ℤ) ^ 2) ≤ hhlZVal N z ∧ hhlZVal N z ≤ 3 * (N : ℤ) ^ 2 := by
  dsimp only [hhlZVal]
  have hz : z.val < 6 * N ^ 2 + 1 := z.isLt
  have hz' : (z.val : ℤ) ≤ 6 * (N : ℤ) ^ 2 := by exact_mod_cast Nat.le_of_lt_succ hz
  constructor <;> linarith

/-- Explicit strict rank-3 sign realization of `hhlBool N`:
`⟨(z - 1/2, -x₁, -x₂), (1, y₁, y₂)⟩ = (z - ⟨x, y⟩) - 1/2 ∈ ℤ + 1/2`. -/
theorem hhlBool_hasSignRankLe_three (N : ℕ) :
    HasSignRankLe (sgnMatrix (hhlBool N)) 3 := by
  let u : HHLAlice N → Fin 3 → ℝ := fun a i =>
    match i with
    | ⟨0, _⟩ => (hhlZVal N a.2 : ℝ) - 1 / 2
    | ⟨1, _⟩ => -(hhlPos a.1.1 : ℝ)
    | ⟨2, _⟩ => -(hhlPos a.1.2 : ℝ)
  let v : HHLBob N → Fin 3 → ℝ := fun b i =>
    match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => (hhlPos b.1 : ℝ)
    | ⟨2, _⟩ => (hhlPos b.2 : ℝ)
  refine ⟨u, v, fun a b => ?_⟩
  have hdot : dotProduct (u a) (v b) =
      ((hhlZVal N a.2 - hhlInner a.1 b : ℤ) : ℝ) - 1 / 2 := by
    simp only [dotProduct, Fin.sum_univ_three, u, v, hhlInner]
    push_cast
    ring
  rw [hdot]
  dsimp only [sgnMatrix, hhlBool, sgn]
  by_cases hle : hhlZVal N a.2 ≤ hhlInner a.1 b
  · simp only [hle, decide_true, ↓reduceIte]
    have hdiff : ((hhlZVal N a.2 - hhlInner a.1 b : ℤ) : ℝ) ≤ 0 := by
      exact_mod_cast (show hhlZVal N a.2 - hhlInner a.1 b ≤ 0 by omega)
    linarith
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hgt : hhlInner a.1 b + 1 ≤ hhlZVal N a.2 := by omega
    have hdiff : (1 : ℝ) ≤ ((hhlZVal N a.2 - hhlInner a.1 b : ℤ) : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ hhlZVal N a.2 - hhlInner a.1 b by omega)
    linarith

/-- Sign-rank upper bound `signRank (sgnMatrix (hhlBool N)) ≤ 3` for every `N`. -/
theorem hhlBool_signRank_le_three (N : ℕ) :
    signRank (sgnMatrix (hhlBool N)) ≤ 3 :=
  (signRank_le_iff (isSignMatrix_sgnMatrix (hhlBool N)) 3).mpr (hhlBool_hasSignRankLe_three N)

/-- Constant 4-bit unbounded-error private-coin protocol `HasUPPCost (hhlBool N) 4` for all `N ≥ 1`,
obtained directly from `hhlBool_hasSignRankLe_three` via Paturi–Simon. -/
theorem hhlBool_hasUPPCost_four {N : ℕ} (hN : 1 ≤ N) :
    HasUPPCost (hhlBool N) 4 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nonempty (HHLAlice N) := inferInstance
  have : Nonempty (HHLBob N) := inferInstance
  obtain ⟨P, hpp, hcost, _⟩ := paturi_simon_upp_of_signRank (hhlBool N) (r := 3)
    (by decide) (hhlBool_hasSignRankLe_three N)
  have hclog : Nat.clog 2 3 = 2 := by decide
  rw [hclog] at hcost
  exact ⟨P, hcost, hpp⟩

/-- Dyadic HHL '20 communication problem family: at index `n`, `N = 2^(n + 1) ≥ 2` and
`inputBits n = 4 * n + 7` bounds both `|HHLAlice N|` and `|HHLBob N|`. -/
def hhlFamily : CommFamily where
  X n := HHLAlice (2 ^ (n + 1))
  Y n := HHLBob (2 ^ (n + 1))
  finX _ := inferInstance
  finY _ := inferInstance
  inputBits n := 4 * n + 7
  cardX_le n := by
    simp only [HHLAlice, HHLVec, HHLZDom, Fintype.card_prod, Fintype.card_fin]
    set N : ℕ := 2 ^ (n + 1)
    have hNpos : 1 ≤ N := Nat.one_le_two_pow
    have h1 : 6 * N ^ 2 + 1 ≤ 8 * N ^ 2 := by nlinarith
    calc N * N * (6 * N ^ 2 + 1)
        ≤ N * N * (8 * N ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ 3 * (2 ^ (n + 1)) ^ 4 := by dsimp only [N]; ring
      _ = 2 ^ (4 * n + 7) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]
          congr 1; omega
  cardY_le n := by
    simp only [HHLBob, HHLVec, Fintype.card_prod, Fintype.card_fin]
    calc 2 ^ (n + 1) * 2 ^ (n + 1)
        = 2 ^ (2 * n + 2) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ (4 * n + 7) := Nat.pow_le_pow_right (by decide) (by omega)
  fn n := hhlBool (2 ^ (n + 1))

/-- The HHL '20 family lies in `UPP^{cc}` with constant 4-bit communication cost. -/
theorem hhlFamily_in_uppcc : InUPPcc hhlFamily :=
  ⟨fun _ => 4, polylogCost_const _ 4, fun n =>
    hhlBool_hasUPPCost_four (Nat.one_le_two_pow (n := n + 1))⟩

/-! ## Section 2: Finite Distributions, Rectangle Discrepancy, & Protocol Lower Bounds -/

/-- A probability distribution on a finite product `X × Y`. -/
structure ProbDist2 (X Y : Type) [Fintype X] [Fintype Y] where
  -- Pointwise probability mass `μ(x, y)`.
  prob : X → Y → ℝ
  -- Every entry is nonnegative.
  nonneg : ∀ x y, 0 ≤ prob x y
  -- Total probability mass equals `1`.
  sum_eq_one : (∑ x : X, ∑ y : Y, prob x y) = 1

/-- Rectangle discrepancy `Disc_μ^{A×B}(f) = |∑_{x ∈ A, y ∈ B} μ(x, y) · sgn(f(x, y))|`. -/
def rectDisc {X Y : Type} [Fintype X] [Fintype Y] (μ : ProbDist2 X Y)
    (f : X → Y → Bool) (A : Finset X) (B : Finset Y) : ℝ :=
  |∑ x ∈ A, ∑ y ∈ B, μ.prob x y * sgn (f x y)|

/-- Generalized discrepancy lower bound for any public-coin `RandProtocol` under any distribution
`μ : ProbDist2 X Y`: if `∀ A B, rectDisc μ f A B ≤ D` and `P` errs at most `ε`, then
`1 - 2 * ε ≤ 2 ^ P.cost * D`. -/
theorem randProtocol_rectDisc_lb {X Y : Type} [Fintype X] [Fintype Y]
    (μ : ProbDist2 X Y) (f : X → Y → Bool) {D ε : ℝ}
    (hD : ∀ (A : Finset X) (B : Finset Y), rectDisc μ f A B ≤ D)
    (P : RandProtocol X Y Bool) (hε : 0 ≤ ε)
    (hP : P.ErrLe (fun x y v => v = f x y) ε) :
    1 - 2 * ε ≤ (2 : ℝ) ^ P.cost * D := by
  let Ψ : X → Y → ℝ := fun x y => μ.prob x y * sgn (f x y)
  have hL1 : (∑ x : X, ∑ y : Y, |Ψ x y|) ≤ 1 := by
    have hpt : ∀ x y, |Ψ x y| = μ.prob x y := fun x y => by
      dsimp only [Ψ]
      rw [abs_mul, abs_of_nonneg (μ.nonneg x y), abs_sgn_eq_one, mul_one]
    simp_rw [hpt]
    exact le_of_eq μ.sum_eq_one
  have hcorr : (1 : ℝ) ≤ ∑ x : X, ∑ y : Y, Ψ x y * sgn (f x y) := by
    have hpt : ∀ x y, Ψ x y * sgn (f x y) = μ.prob x y := fun x y => by
      dsimp only [Ψ]
      have hsq : sgn (f x y) * sgn (f x y) = 1 := by
        dsimp only [sgn]; cases f x y <;> norm_num
      calc μ.prob x y * sgn (f x y) * sgn (f x y)
          = μ.prob x y * (sgn (f x y) * sgn (f x y)) := by ring
        _ = μ.prob x y := by rw [hsq, mul_one]
    simp_rw [hpt]
    exact le_of_eq μ.sum_eq_one.symm
  have hmain := randComm_generalized_discrepancy_lb f Ψ D 1 1 ε hD hL1 hcorr P hε hP
  linarith

/-- Discrepancy lower bound for bounded-error `HasBPPCost`: if `HasBPPCost f c` and
`∀ A B, rectDisc μ f A B ≤ D`, then `1 / 3 ≤ 2 ^ c * D`. -/
theorem hasBPPCost_rectDisc_lb {X Y : Type} [Fintype X] [Fintype Y]
    (μ : ProbDist2 X Y) (f : X → Y → Bool) {c : ℕ} {D : ℝ}
    (hBPP : HasBPPCost f c)
    (hD : ∀ (A : Finset X) (B : Finset Y), rectDisc μ f A B ≤ D) :
    (1 / 3 : ℝ) ≤ (2 : ℝ) ^ c * D := by
  classical
  obtain ⟨π, hcost, herr⟩ := hBPP
  have : Nonempty (Fin π.R) := ⟨⟨0, π.hR⟩⟩
  let P : RandProtocol X Y Bool :=
    { Seed := Fin π.R
      run := π.prot }
  have hPcost : P.cost ≤ c := Finset.sup_le fun r _ => (π.cost_le r).trans hcost
  have hErrLe : P.ErrLe (fun x y v => v = f x y) (1 / 3) := by
    intro x y
    have hnat := herr x y
    have hcnt : P.count (fun v => ¬ v = f x y) x y =
        countFin (fun r => (π.prot r).eval x y != f x y) := by
      dsimp only [RandProtocol.count, countFin, P]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases heq : (π.prot r).eval x y = f x y <;> simp [heq]
    rw [hcnt]
    have hcard : (Fintype.card P.Seed : ℝ) = (π.R : ℝ) := by simp [P]
    rw [hcard]
    have hreal : (3 : ℝ) * (countFin (fun r => (π.prot r).eval x y != f x y) : ℝ) ≤ (π.R : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hlb := randProtocol_rectDisc_lb μ f hD P (by norm_num) hErrLe
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD ∅ ∅)
  have hpow : (2 : ℝ) ^ P.cost ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hPcost
  have hmul : (2 : ℝ) ^ P.cost * D ≤ (2 : ℝ) ^ c * D := mul_le_mul_of_nonneg_right hpow hD0
  linarith

/-- Discrepancy lower bound for weakly unbounded-error `HasPPCost`: if `HasPPCost f c` and
`∀ A B, rectDisc μ f A B ≤ D`, then `1 ≤ 2 ^ (2 * c) * D`. -/
theorem hasPPCost_rectDisc_lb {X Y : Type} [Fintype X] [Fintype Y]
    (μ : ProbDist2 X Y) (f : X → Y → Bool) {c : ℕ} {D : ℝ}
    (hPP : HasPPCost f c)
    (hD : ∀ (A : Finset X) (B : Finset Y), rectDisc μ f A B ≤ D) :
    (1 : ℝ) ≤ (2 : ℝ) ^ (2 * c) * D := by
  classical
  obtain ⟨Ppriv, hcost, hbias⟩ := hPP
  let P : RandProtocol X Y Bool :=
    { Seed := Ppriv.SeedA × Ppriv.SeedB
      run := fun p => detCommPullback (fun x => (x, p.1)) (fun y => (y, p.2)) Ppriv.run }
  have hPcost : P.cost ≤ c := Finset.sup_le fun p _ => by
    dsimp only [P]
    rw [detCommPullback_ccCost]
    exact hcost
  let ε : ℝ := 1 / 2 - 1 / (2 * (2 : ℝ) ^ c)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ c := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hε_nn : 0 ≤ ε := by
    dsimp only [ε]
    have hinv : 1 / (2 * (2 : ℝ) ^ c) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hErrLe : P.ErrLe (fun x y v => v = f x y) ε := by
    intro x y
    have hb := hbias x y
    set S : ℕ := Fintype.card Ppriv.SeedA * Fintype.card Ppriv.SeedB
    set K : ℕ := (Finset.univ.filter fun p : Ppriv.SeedA × Ppriv.SeedB =>
      Ppriv.run.eval (x, p.1) (y, p.2) = f x y).card
    set E : ℕ := (Finset.univ.filter fun p : Ppriv.SeedA × Ppriv.SeedB =>
      ¬ Ppriv.run.eval (x, p.1) (y, p.2) = f x y).card
    have hcnt : P.count (fun v => ¬ v = f x y) x y = E := by
      dsimp only [RandProtocol.count, P, E]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [detCommPullback_eval]
    have hpart : K + E = S := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Ppriv.SeedA × Ppriv.SeedB)))
        (p := fun p => Ppriv.run.eval (x, p.1) (y, p.2) = f x y)
      simpa [K, E, S, Fintype.card_prod] using h1
    have hE_nat : 2 * 2 ^ c * E ≤ (2 ^ c - 1) * S := by
      have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      have h2 : 2 * 2 ^ c * K + 2 * 2 ^ c * E = 2 * 2 ^ c * S := by
        rw [← Nat.mul_add, hpart]
      have h3 : (2 ^ c + 1) * S + (2 ^ c - 1) * S = 2 * 2 ^ c * S := by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega
    rw [hcnt]
    have hcard : (Fintype.card P.Seed : ℝ) = (S : ℝ) := by
      simp [P, S, Fintype.card_prod]
    rw [hcard]
    have hE_real : (2 * (2 : ℝ) ^ c) * (E : ℝ) ≤ ((2 : ℝ) ^ c - 1) * (S : ℝ) := by
      have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      have hcast : (((2 ^ c - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ c - 1 := by
        rw [Nat.cast_sub h1]; push_cast; rfl
      rw [← hcast]
      exact_mod_cast hE_nat
    have hε_eq : ε = ((2 : ℝ) ^ c - 1) / (2 * (2 : ℝ) ^ c) := by
      dsimp only [ε]
      field_simp [hpow_pos.ne']
    rw [hε_eq, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ c)]
    linarith
  have hlb := randProtocol_rectDisc_lb μ f hD P hε_nn hErrLe
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD ∅ ∅)
  have hpowP : (2 : ℝ) ^ P.cost ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hPcost
  have hlb' : 1 - 2 * ε ≤ (2 : ℝ) ^ c * D := hlb.trans (mul_le_mul_of_nonneg_right hpowP hD0)
  have h1m : 1 - 2 * ε = 1 / (2 : ℝ) ^ c := by
    dsimp only [ε]
    field_simp [hpow_pos.ne']
    ring
  rw [h1m] at hlb'
  have hmul := mul_le_mul_of_nonneg_left hlb' hpow_pos.le
  have hlhs : (2 : ℝ) ^ c * (1 / (2 : ℝ) ^ c) = 1 := by field_simp [hpow_pos.ne']
  have hrhs : (2 : ℝ) ^ c * ((2 : ℝ) ^ c * D) = (2 : ℝ) ^ (2 * c) * D := by
    rw [← mul_assoc, ← pow_add, two_mul]
  linarith

/-! ## Section 3: Balanced Hard Distribution `ν` & Wrap-Around-Free `ℤ → ZMod p` Reduction -/

/-- Bertrand's postulate supplies a prime `p ∈ [6N² + 1, 12N²]` for every `N ≥ 1`. -/
theorem exists_hhl_prime {N : ℕ} (hN : 1 ≤ N) :
    ∃ p : ℕ, Nat.Prime p ∧ 6 * N ^ 2 + 1 ≤ p ∧ p ≤ 12 * N ^ 2 := by
  have hne : 6 * N ^ 2 ≠ 0 := by positivity
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (6 * N ^ 2) hne
  exact ⟨p, hp, hgt, by omega⟩

/-- The positive-side threshold `z_+ = ⟨x, y⟩ + k₁ + k₂` inside `HHLZDom N` (for `N ≥ 2`). -/
def hhlPlusZ (N : ℕ) (hN : 2 ≤ N) (x y k : HHLVec N) : HHLZDom N :=
  ⟨(hhlInner x y + hhlPos k.1 + hhlPos k.2 + 3 * (N : ℤ) ^ 2).toNat, by
    have hi := hhlInner_bounds x y
    have hk1 := hhlPos_bounds k.1
    have hk2 := hhlPos_bounds k.2
    have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    have hnn : 0 ≤ hhlInner x y + hhlPos k.1 + hhlPos k.2 + 3 * (N : ℤ) ^ 2 := by nlinarith
    have hub : hhlInner x y + hhlPos k.1 + hhlPos k.2 + 3 * (N : ℤ) ^ 2 <
        (6 * N ^ 2 + 1 : ℕ) := by
      push_cast
      nlinarith
    omega⟩

/-- The negative-side threshold `z_- = ⟨x, y⟩ + k₁ + k₂ - 2N` inside `HHLZDom N` (for `N ≥ 2`). -/
def hhlMinusZ (N : ℕ) (hN : 2 ≤ N) (x y k : HHLVec N) : HHLZDom N :=
  ⟨(hhlInner x y + hhlPos k.1 + hhlPos k.2 - 2 * (N : ℤ) + 3 * (N : ℤ) ^ 2).toNat, by
    have hi := hhlInner_bounds x y
    have hk1 := hhlPos_bounds k.1
    have hk2 := hhlPos_bounds k.2
    have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    have hnn : 0 ≤ hhlInner x y + hhlPos k.1 + hhlPos k.2 - 2 * (N : ℤ) + 3 * (N : ℤ) ^ 2 := by
      nlinarith
    have hub : hhlInner x y + hhlPos k.1 + hhlPos k.2 - 2 * (N : ℤ) + 3 * (N : ℤ) ^ 2 <
        (6 * N ^ 2 + 1 : ℕ) := by
      push_cast
      nlinarith
    omega⟩

/-- Exact integer value of `hhlPlusZ`. -/
theorem hhlZVal_hhlPlusZ (N : ℕ) (hN : 2 ≤ N) (x y k : HHLVec N) :
    hhlZVal N (hhlPlusZ N hN x y k) = hhlInner x y + hhlPos k.1 + hhlPos k.2 := by
  have hi := hhlInner_bounds x y
  have hk1 := hhlPos_bounds k.1
  have hk2 := hhlPos_bounds k.2
  dsimp only [hhlZVal, hhlPlusZ]
  have hnn : 0 ≤ hhlInner x y + hhlPos k.1 + hhlPos k.2 + 3 * (N : ℤ) ^ 2 := by nlinarith
  rw [Int.toNat_of_nonneg hnn]
  ring

/-- Exact integer value of `hhlMinusZ`. -/
theorem hhlZVal_hhlMinusZ (N : ℕ) (hN : 2 ≤ N) (x y k : HHLVec N) :
    hhlZVal N (hhlMinusZ N hN x y k) = hhlInner x y + hhlPos k.1 + hhlPos k.2 - 2 * (N : ℤ) := by
  have hi := hhlInner_bounds x y
  have hk1 := hhlPos_bounds k.1
  have hk2 := hhlPos_bounds k.2
  have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  dsimp only [hhlZVal, hhlMinusZ]
  have hnn : 0 ≤ hhlInner x y + hhlPos k.1 + hhlPos k.2 - 2 * (N : ℤ) + 3 * (N : ℤ) ^ 2 := by
    nlinarith
  rw [Int.toNat_of_nonneg hnn]
  ring

/-- On `hhlPlusZ`, `z > ⟨x, y⟩`, so `hhlBool` evaluates to `false` (`sgn = +1`). -/
theorem hhlBool_hhlPlusZ (N : ℕ) (hN : 2 ≤ N) (x y k : HHLVec N) :
    hhlBool N (x, hhlPlusZ N hN x y k) y = false := by
  dsimp only [hhlBool]
  rw [hhlZVal_hhlPlusZ]
  have hk1 := hhlPos_bounds k.1
  have hk2 := hhlPos_bounds k.2
  simp only [decide_eq_false_iff_not, not_le]
  linarith

/-- On `hhlMinusZ`, `z ≤ ⟨x, y⟩`, so `hhlBool` evaluates to `true` (`sgn = -1`). -/
theorem hhlBool_hhlMinusZ (N : ℕ) (hN : 2 ≤ N) (x y k : HHLVec N) :
    hhlBool N (x, hhlMinusZ N hN x y k) y = true := by
  dsimp only [hhlBool]
  rw [hhlZVal_hhlMinusZ]
  have hk1 := hhlPos_bounds k.1
  have hk2 := hhlPos_bounds k.2
  simp only [decide_eq_true_eq]
  linarith

/-- The HHL '20 balanced hard distribution `ν` on `HHLAlice N × HHLBob N`: sample
`x, y, k ∼ [N]²` uniformly and set `z = ⟨x, y⟩ + k₁ + k₂` or `z = ⟨x, y⟩ + k₁ + k₂ - 2N`
with equal probability `1/2`. -/
noncomputable def hhlHardDist (N : ℕ) (hN : 2 ≤ N) : ProbDist2 (HHLAlice N) (HHLBob N) where
  prob a y :=
    (1 / (2 * (N : ℝ) ^ 6)) *
      ∑ k : HHLVec N,
        ((if a.2 = hhlPlusZ N hN a.1 y k then (1 : ℝ) else 0) +
         (if a.2 = hhlMinusZ N hN a.1 y k then (1 : ℝ) else 0))
  nonneg a y := by
    refine mul_nonneg (by positivity) ?_
    refine Finset.sum_nonneg fun k _ => add_nonneg ?_ ?_ <;> split_ifs <;> norm_num
  sum_eq_one := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h1 :
        (∑ a : HHLAlice N, ∑ y : HHLBob N,
          ∑ k : HHLVec N,
            ((if a.2 = hhlPlusZ N hN a.1 y k then (1 : ℝ) else 0) +
             (if a.2 = hhlMinusZ N hN a.1 y k then (1 : ℝ) else 0))) =
        2 * (N : ℝ) ^ 6 := by
      rw [Fintype.sum_prod_type]
      have hswap : ∀ x : HHLVec N,
          (∑ z : HHLZDom N, ∑ y : HHLBob N, ∑ k : HHLVec N,
            ((if z = hhlPlusZ N hN x y k then (1 : ℝ) else 0) +
             (if z = hhlMinusZ N hN x y k then (1 : ℝ) else 0))) =
          ∑ y : HHLBob N, ∑ k : HHLVec N,
            ((∑ z : HHLZDom N, if z = hhlPlusZ N hN x y k then (1 : ℝ) else 0) +
             (∑ z : HHLZDom N, if z = hhlMinusZ N hN x y k then (1 : ℝ) else 0)) := by
        intro x
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_add_distrib]
      simp_rw [hswap]
      have hinner : ∀ (x y k : HHLVec N),
          ((∑ z : HHLZDom N, if z = hhlPlusZ N hN x y k then (1 : ℝ) else 0) +
           (∑ z : HHLZDom N, if z = hhlMinusZ N hN x y k then (1 : ℝ) else 0)) = 2 := by
        intro x y k
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        norm_num
      simp_rw [hinner]
      simp [HHLVec, HHLBob, Fintype.card_prod, Fintype.card_fin]
      ring
    simp_rw [← Finset.mul_sum]
    rw [h1]
    field_simp [hN_pos.ne']

/-- Conditional distribution `ν_x^B` over `ZMod p` of `(⟨x, y⟩ + k₁ + k₂) mod p` given `y ∼ B`
and `k₁, k₂ ∼ [N]` (identically `0` when `B = ∅`). -/
noncomputable def nuXB (N p : ℕ) (B : Finset (HHLBob N)) (x : HHLVec N) (w : ZMod p) : ℝ :=
  if B.card = 0 then 0
  else
    (1 / ((B.card : ℝ) * (N : ℝ) ^ 2)) *
      ∑ y ∈ B, ∑ k : HHLVec N,
        if (((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) = w) then (1 : ℝ) else 0

/-- Embed `z : HHLZDom N` into `ZMod p` via its integer value `hhlZVal N z`. -/
def hhlEmbedZ (N p : ℕ) (z : HHLZDom N) : ZMod p :=
  (hhlZVal N z : ZMod p)

/-- Injectivity of `hhlEmbedZ N p` whenever `6N² + 1 ≤ p`. -/
theorem hhlEmbedZ_injective {N p : ℕ} (hp : 6 * N ^ 2 + 1 ≤ p) :
    Function.Injective (hhlEmbedZ N p) := by
  intro z₁ z₂ heq
  dsimp only [hhlEmbedZ] at heq
  have hsub : ((hhlZVal N z₁ - hhlZVal N z₂ : ℤ) : ZMod p) = 0 := by
    push_cast
    exact sub_eq_zero.mpr heq
  have hdvd : (p : ℤ) ∣ hhlZVal N z₁ - hhlZVal N z₂ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsub
  have hb1 := hhlZVal_bounds N z₁
  have hb2 := hhlZVal_bounds N z₂
  have hpZ : 6 * (N : ℤ) ^ 2 + 1 ≤ (p : ℤ) := by exact_mod_cast hp
  have habs : |hhlZVal N z₁ - hhlZVal N z₂| < (p : ℤ) := by
    rw [abs_lt]; constructor <;> linarith
  have hzero : hhlZVal N z₁ - hhlZVal N z₂ = 0 := by
    obtain ⟨m, hm⟩ := hdvd
    have hm0 : m = 0 := by
      by_contra hne
      have hm1 : 1 ≤ |m| := Int.one_le_abs hne
      have hpm : (p : ℤ) ≤ |hhlZVal N z₁ - hhlZVal N z₂| := by
        rw [hm, abs_mul, abs_of_nonneg (by linarith)]
        nlinarith
      linarith
    rw [hm, hm0, mul_zero]
  have hval : (z₁.val : ℤ) = (z₂.val : ℤ) := by
    dsimp only [hhlZVal] at hzero; linarith
  exact Fin.ext (by exact_mod_cast hval)

/-- Wrap-around-free characterization of `z = hhlPlusZ` and `z = hhlMinusZ` inside `ZMod p`
for all `N ≥ 2` and `6N² + 1 ≤ p`. -/
theorem hhl_wrap_around_free {N p : ℕ} (hN : 2 ≤ N) (hp : 6 * N ^ 2 + 1 ≤ p)
    (x y k : HHLVec N) (z : HHLZDom N) :
    (z = hhlPlusZ N hN x y k ↔
      (((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) = hhlEmbedZ N p z)) ∧
    (z = hhlMinusZ N hN x y k ↔
      (((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) =
        hhlEmbedZ N p z + ((2 * N : ℕ) : ZMod p))) := by
  have hinj := hhlEmbedZ_injective hp
  constructor
  · rw [← hinj.eq_iff]
    dsimp only [hhlEmbedZ]
    rw [hhlZVal_hhlPlusZ]
    exact eq_comm
  · rw [← hinj.eq_iff]
    dsimp only [hhlEmbedZ]
    rw [hhlZVal_hhlMinusZ]
    have hcast :
        ((hhlInner x y + hhlPos k.1 + hhlPos k.2 - 2 * (N : ℤ) : ℤ) : ZMod p) =
        ((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) - ((2 * N : ℕ) : ZMod p) := by
      push_cast; ring
    rw [hcast]
    constructor
    · intro h
      have h' := congrArg (· + ((2 * N : ℕ) : ZMod p)) h
      simpa [sub_add_cancel] using h'.symm
    · intro h
      have h' := congrArg (· - ((2 * N : ℕ) : ZMod p)) h
      simpa [add_sub_cancel_right] using h'.symm

/-- Exact rectangle correlation identity under `hhlHardDist`: for nonempty `B ⊆ [N]²` and
`6N² + 1 ≤ p`, the signed rectangle sum equals `(|B| / (2N⁴)) ∑_x ∑_{z ∈ A_x} (ν_x^B(z) - ν_x^B(z + 2N))`. -/
theorem hhlHardDist_rectCorr_eq_shift_sum {N p : ℕ} (hN : 2 ≤ N) (hp : 6 * N ^ 2 + 1 ≤ p)
    (A : Finset (HHLAlice N)) (B : Finset (HHLBob N)) (hB : B.Nonempty) :
    (∑ a ∈ A, ∑ y ∈ B, (hhlHardDist N hN).prob a y * sgn (hhlBool N a y)) =
      ((B.card : ℝ) / (2 * (N : ℝ) ^ 4)) *
        ∑ x : HHLVec N,
          ∑ z ∈ (Finset.univ.filter fun z : HHLZDom N => (x, z) ∈ A),
            (nuXB N p B x (hhlEmbedZ N p z) -
              nuXB N p B x (hhlEmbedZ N p z + ((2 * N : ℕ) : ZMod p))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hB_ne0 : B.card ≠ 0 := hB.card_pos.ne'
  -- Expand each `(a, y)` term using `hhlBool_hhlPlusZ` (`sgn = +1`) and `hhlBool_hhlMinusZ` (`sgn = -1`).
  have hterm : ∀ (a : HHLAlice N) (y : HHLBob N),
      (hhlHardDist N hN).prob a y * sgn (hhlBool N a y) =
      (1 / (2 * (N : ℝ) ^ 6)) *
        ∑ k : HHLVec N,
          ((if (((hhlInner a.1 y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) = hhlEmbedZ N p a.2)
            then (1 : ℝ) else 0) -
           (if (((hhlInner a.1 y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) =
              hhlEmbedZ N p a.2 + ((2 * N : ℕ) : ZMod p)) then (1 : ℝ) else 0)) := by
    intro a y
    dsimp only [hhlHardDist]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hw := hhl_wrap_around_free hN hp a.1 y k a.2
    rw [add_mul]
    have h1 : (if a.2 = hhlPlusZ N hN a.1 y k then (1 : ℝ) else 0) * sgn (hhlBool N a y) =
        if (((hhlInner a.1 y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) = hhlEmbedZ N p a.2)
        then 1 else 0 := by
      by_cases heq : a.2 = hhlPlusZ N hN a.1 y k
      · have hmod : (((hhlInner a.1 y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) =
            hhlEmbedZ N p a.2) := hw.1.mp heq
        have ha : a = (a.1, hhlPlusZ N hN a.1 y k) := Prod.ext rfl heq
        simp only [heq, hmod, ↓reduceIte, one_mul]
        rw [ha, hhlBool_hhlPlusZ]
        rfl
      · have hmod : ¬ (((hhlInner a.1 y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) =
            hhlEmbedZ N p a.2) := fun h => heq (hw.1.mpr h)
        simp only [heq, hmod, ↓reduceIte, zero_mul]
    have h2 : (if a.2 = hhlMinusZ N hN a.1 y k then (1 : ℝ) else 0) * sgn (hhlBool N a y) =
        -(if (((hhlInner a.1 y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) =
            hhlEmbedZ N p a.2 + ((2 * N : ℕ) : ZMod p)) then 1 else 0) := by
      by_cases heq : a.2 = hhlMinusZ N hN a.1 y k
      · have hmod : (((hhlInner a.1 y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) =
            hhlEmbedZ N p a.2 + ((2 * N : ℕ) : ZMod p)) := hw.2.mp heq
        have ha : a = (a.1, hhlMinusZ N hN a.1 y k) := Prod.ext rfl heq
        simp only [heq, hmod, ↓reduceIte, one_mul]
        rw [ha, hhlBool_hhlMinusZ]
        rfl
      · have hmod : ¬ (((hhlInner a.1 y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) =
            hhlEmbedZ N p a.2 + ((2 * N : ℕ) : ZMod p)) := fun h => heq (hw.2.mpr h)
        simp only [heq, hmod, ↓reduceIte, zero_mul, neg_zero]
    rw [h1, h2, sub_eq_add_neg]
  -- Rewrite the `A` sum as a fibered sum over `x : HHLVec N` and `z ∈ A_x`.
  have hfiber :
      ∀ (F : HHLAlice N → ℝ),
        (∑ a ∈ A, F a) =
        ∑ x : HHLVec N, ∑ z ∈ (Finset.univ.filter fun z : HHLZDom N => (x, z) ∈ A), F (x, z) := by
    intro F
    have h1 : (∑ a ∈ A, F a) = ∑ a : HHLAlice N, if a ∈ A then F a else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext a; simp) fun _ _ => rfl
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter]
  rw [hfiber]
  simp_rw [hterm, ← Finset.mul_sum]
  -- Match each `(x, z)` inner sum with `nuXB`.
  have hnu : ∀ (x : HHLVec N) (z : HHLZDom N),
      (∑ y ∈ B, ∑ k : HHLVec N,
        ((if (((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) = hhlEmbedZ N p z)
          then (1 : ℝ) else 0) -
         (if (((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) =
            hhlEmbedZ N p z + ((2 * N : ℕ) : ZMod p)) then (1 : ℝ) else 0))) =
      ((B.card : ℝ) * (N : ℝ) ^ 2) *
        (nuXB N p B x (hhlEmbedZ N p z) -
          nuXB N p B x (hhlEmbedZ N p z + ((2 * N : ℕ) : ZMod p))) := by
    intro x z
    simp only [nuXB, hB_ne0, ↓reduceIte, Finset.sum_sub_distrib]
    have hbn : (B.card : ℝ) * (N : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hbn]
  simp_rw [hnu, ← Finset.mul_sum]
  field_simp [hN_pos.ne']

/-- **HHL '20 Discrepancy-to-Shift-TV Bound (`hhlHardDist_rectDisc_le_shift_tv`):**
For `N ≥ 2`, `6N² + 1 ≤ p`, and any nonempty `B ⊆ [N]²`,
`Disc_ν^{A×B}(hhlBool N) ≤ (|B| · p / (2N²)) · E_{x ∼ [N]², w ∼ ZMod p} |ν_x^B(w) - ν_x^B(w + 2N)|`. -/
theorem hhlHardDist_rectDisc_le_shift_tv {N p : ℕ} [NeZero p] (hN : 2 ≤ N)
    (hp : 6 * N ^ 2 + 1 ≤ p)
    (A : Finset (HHLAlice N)) (B : Finset (HHLBob N)) (hB : B.Nonempty) :
    rectDisc (hhlHardDist N hN) (hhlBool N) A B ≤
      ((B.card : ℝ) * (p : ℝ) / (2 * (N : ℝ) ^ 2)) *
        ((1 / ((N : ℝ) ^ 2 * (p : ℝ))) *
          ∑ x : HHLVec N, ∑ w : ZMod p,
            |nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))|) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  dsimp only [rectDisc]
  rw [hhlHardDist_rectCorr_eq_shift_sum hN hp A B hB, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (B.card : ℝ) / (2 * (N : ℝ) ^ 4))]
  have hfactor :
      ((B.card : ℝ) * (p : ℝ) / (2 * (N : ℝ) ^ 2)) * (1 / ((N : ℝ) ^ 2 * (p : ℝ))) =
      (B.card : ℝ) / (2 * (N : ℝ) ^ 4) := by
    field_simp [hN_pos.ne', hp_pos.ne']
  rw [← mul_assoc, hfactor]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    |∑ x : HHLVec N,
        ∑ z ∈ (Finset.univ.filter fun z : HHLZDom N => (x, z) ∈ A),
          (nuXB N p B x (hhlEmbedZ N p z) -
            nuXB N p B x (hhlEmbedZ N p z + ((2 * N : ℕ) : ZMod p)))|
      ≤ ∑ x : HHLVec N,
          |∑ z ∈ (Finset.univ.filter fun z : HHLZDom N => (x, z) ∈ A),
            (nuXB N p B x (hhlEmbedZ N p z) -
              nuXB N p B x (hhlEmbedZ N p z + ((2 * N : ℕ) : ZMod p)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : HHLVec N,
          ∑ z ∈ (Finset.univ.filter fun z : HHLZDom N => (x, z) ∈ A),
            |nuXB N p B x (hhlEmbedZ N p z) -
              nuXB N p B x (hhlEmbedZ N p z + ((2 * N : ℕ) : ZMod p))| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : HHLVec N, ∑ w : ZMod p,
          |nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))| := by
        refine Finset.sum_le_sum fun x _ => ?_
        let emb : HHLZDom N ↪ ZMod p := ⟨hhlEmbedZ N p, hhlEmbedZ_injective hp⟩
        let Ax : Finset (HHLZDom N) := Finset.univ.filter fun z : HHLZDom N => (x, z) ∈ A
        have hmap :
            (∑ z ∈ Ax,
              |nuXB N p B x (hhlEmbedZ N p z) -
                nuXB N p B x (hhlEmbedZ N p z + ((2 * N : ℕ) : ZMod p))|) =
            ∑ w ∈ Ax.map emb,
              |nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))| := by
          rw [Finset.sum_map]; rfl
        rw [hmap]
        exact Finset.sum_le_univ_sum_of_nonneg fun w => abs_nonneg _

/-! ## Section 4: HHL '20 Section 3 — Combinatorial Simplicity of Sign-Rank `1` and `2` -/

/-- **HHL '20 Section 3 (Sign-Rank 1 Floor):** Every Boolean matrix of sign-rank `1` decomposes
into four monochromatic rectangles and therefore has rectangle discrepancy at least `1 / 4`
under every probability distribution `μ`. -/
theorem signRank_one_rectDisc_ge_quarter {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (h1 : HasSignRankLe (sgnMatrix f) 1) (μ : ProbDist2 X Y) :
    ∃ (A : Finset X) (B : Finset Y), (1 / 4 : ℝ) ≤ rectDisc μ f A B := by
  classical
  obtain ⟨u, v, huv⟩ := h1
  let Xp : Finset X := Finset.univ.filter fun x => 0 < u x 0
  let Xm : Finset X := Finset.univ.filter fun x => ¬ 0 < u x 0
  let Yp : Finset Y := Finset.univ.filter fun y => 0 < v y 0
  let Ym : Finset Y := Finset.univ.filter fun y => ¬ 0 < v y 0
  have hXne : ∀ x y, u x 0 ≠ 0 ∧ v y 0 ≠ 0 := fun x y => by
    have h := huv x y
    simp only [dotProduct, Fin.sum_univ_one] at h
    constructor <;> intro h0 <;> simp [h0] at h
  have hmono : ∀ (A : Finset X) (B : Finset Y) (s : ℝ), (s = 1 ∨ s = -1) →
      (∀ x ∈ A, ∀ y ∈ B, sgn (f x y) = s) →
      rectDisc μ f A B = ∑ x ∈ A, ∑ y ∈ B, μ.prob x y := by
    intro A B s hs hall
    dsimp only [rectDisc]
    have hrew : (∑ x ∈ A, ∑ y ∈ B, μ.prob x y * sgn (f x y)) =
        s * ∑ x ∈ A, ∑ y ∈ B, μ.prob x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hall x hx y hy, mul_comm]
    rw [hrew, abs_mul]
    have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [habs_s, one_mul, abs_of_nonneg (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => μ.nonneg x y)]
  have hpp : rectDisc μ f Xp Yp = ∑ x ∈ Xp, ∑ y ∈ Yp, μ.prob x y := by
    refine hmono Xp Yp 1 (Or.inl rfl) fun x hx y hy => ?_
    have hux : 0 < u x 0 := (Finset.mem_filter.mp hx).2
    have hvy : 0 < v y 0 := (Finset.mem_filter.mp hy).2
    have h := huv x y
    simp only [sgnMatrix, dotProduct, Fin.sum_univ_one] at h
    dsimp only [sgn] at h ⊢
    cases hfx : f x y
    · rfl
    · simp only [hfx, ↓reduceIte] at h; nlinarith
  have hpm : rectDisc μ f Xp Ym = ∑ x ∈ Xp, ∑ y ∈ Ym, μ.prob x y := by
    refine hmono Xp Ym (-1) (Or.inr rfl) fun x hx y hy => ?_
    have hux : 0 < u x 0 := (Finset.mem_filter.mp hx).2
    have hvy : v y 0 < 0 := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hy).2) (hXne x y).2
    have h := huv x y
    simp only [sgnMatrix, dotProduct, Fin.sum_univ_one] at h
    dsimp only [sgn] at h ⊢
    cases hfx : f x y
    · simp only [hfx, Bool.false_eq_true, ↓reduceIte] at h; nlinarith
    · rfl
  have hmp : rectDisc μ f Xm Yp = ∑ x ∈ Xm, ∑ y ∈ Yp, μ.prob x y := by
    refine hmono Xm Yp (-1) (Or.inr rfl) fun x hx y hy => ?_
    have hux : u x 0 < 0 := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hx).2) (hXne x y).1
    have hvy : 0 < v y 0 := (Finset.mem_filter.mp hy).2
    have h := huv x y
    simp only [sgnMatrix, dotProduct, Fin.sum_univ_one] at h
    dsimp only [sgn] at h ⊢
    cases hfx : f x y
    · simp only [hfx, Bool.false_eq_true, ↓reduceIte] at h; nlinarith
    · rfl
  have hmm : rectDisc μ f Xm Ym = ∑ x ∈ Xm, ∑ y ∈ Ym, μ.prob x y := by
    refine hmono Xm Ym 1 (Or.inl rfl) fun x hx y hy => ?_
    have hux : u x 0 < 0 := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hx).2) (hXne x y).1
    have hvy : v y 0 < 0 := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hy).2) (hXne x y).2
    have h := huv x y
    simp only [sgnMatrix, dotProduct, Fin.sum_univ_one] at h
    dsimp only [sgn] at h ⊢
    cases hfx : f x y
    · rfl
    · simp only [hfx, ↓reduceIte] at h; nlinarith
  have htot :
      rectDisc μ f Xp Yp + rectDisc μ f Xp Ym + rectDisc μ f Xm Yp + rectDisc μ f Xm Ym = 1 := by
    rw [hpp, hpm, hmp, hmm]
    have hYsplit : ∀ (S : Finset X),
        (∑ x ∈ S, ∑ y ∈ Yp, μ.prob x y) + (∑ x ∈ S, ∑ y ∈ Ym, μ.prob x y) =
        ∑ x ∈ S, ∑ y : Y, μ.prob x y := fun S => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => 0 < v y 0) (fun y => μ.prob x y)
    have hXsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => 0 < u x 0)
      (fun x => ∑ y : Y, μ.prob x y)
    calc (∑ x ∈ Xp, ∑ y ∈ Yp, μ.prob x y) + (∑ x ∈ Xp, ∑ y ∈ Ym, μ.prob x y) +
          (∑ x ∈ Xm, ∑ y ∈ Yp, μ.prob x y) + (∑ x ∈ Xm, ∑ y ∈ Ym, μ.prob x y)
        = ((∑ x ∈ Xp, ∑ y ∈ Yp, μ.prob x y) + (∑ x ∈ Xp, ∑ y ∈ Ym, μ.prob x y)) +
          ((∑ x ∈ Xm, ∑ y ∈ Yp, μ.prob x y) + (∑ x ∈ Xm, ∑ y ∈ Ym, μ.prob x y)) := by ring
      _ = (∑ x ∈ Xp, ∑ y : Y, μ.prob x y) + (∑ x ∈ Xm, ∑ y : Y, μ.prob x y) := by
          rw [hYsplit Xp, hYsplit Xm]
      _ = ∑ x : X, ∑ y : Y, μ.prob x y := hXsplit
      _ = 1 := μ.sum_eq_one
  by_contra hall
  push Not at hall
  have h1 := hall Xp Yp
  have h2 := hall Xp Ym
  have h3 := hall Xm Yp
  have h4 := hall Xm Ym
  linarith

/-- Scaled rational Pythagorean planar rotation `((1 - t²) w₀ - 2 t w₁, 2 t w₀ + (1 - t²) w₁)`,
preserving inner-product signs with positive scale `(1 + t²)²` and zero trigonometry. -/
def pythRot (t : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => if i.val = 0 then (1 - t ^ 2) * w 0 - 2 * t * w 1
           else 2 * t * w 0 + (1 - t ^ 2) * w 1

/-- Exact inner-product scaling identity for `pythRot`:
`⟨pythRot t w₁, pythRot t w₂⟩ = (1 + t²)² · ⟨w₁, w₂⟩`. -/
theorem pythRot_dotProduct (t : ℝ) (w₁ w₂ : Fin 2 → ℝ) :
    dotProduct (pythRot t w₁) (pythRot t w₂) = (1 + t ^ 2) ^ 2 * dotProduct w₁ w₂ := by
  simp only [dotProduct, Fin.sum_univ_two, pythRot]
  norm_num
  ring

/-- Helper: a non-identically-zero quadratic `(1 - t²) a + t c` has at most `2` roots in `Fin M`. -/
private theorem card_quad_roots_le_two (M : ℕ) (a c : ℝ) (hne : a ≠ 0 ∨ c ≠ 0) :
    (Finset.univ.filter fun t : Fin M => (1 - (t.val : ℝ) ^ 2) * a + (t.val : ℝ) * c = 0).card ≤
      2 := by
  classical
  set S := Finset.univ.filter fun t : Fin M => (1 - (t.val : ℝ) ^ 2) * a + (t.val : ℝ) * c = 0
  by_contra hgt
  have hge3 : 3 ≤ S.card := by omega
  obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23⟩ :
      ∃ t₁ ∈ S, ∃ t₂ ∈ S, ∃ t₃ ∈ S, t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ := by
    have h2 : 1 < S.card := by omega
    obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hS1 : 2 ≤ (S.erase t₁).card := by rw [Finset.card_erase_of_mem ht₁]; omega
    obtain ⟨t₂, ht₂'⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase t₁).card)
    have hS2 : 1 ≤ ((S.erase t₁).erase t₂).card := by
      rw [Finset.card_erase_of_mem ht₂']; omega
    obtain ⟨t₃, ht₃'⟩ := Finset.card_pos.mp hS2
    have ht₂ := Finset.mem_of_mem_erase ht₂'
    have h21 : t₂ ≠ t₁ := Finset.ne_of_mem_erase ht₂'
    have h32 : t₃ ≠ t₂ := Finset.ne_of_mem_erase ht₃'
    have ht₃'' := Finset.mem_of_mem_erase ht₃'
    have h31 : t₃ ≠ t₁ := Finset.ne_of_mem_erase ht₃''
    have ht₃ := Finset.mem_of_mem_erase ht₃''
    exact ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h21.symm, h31.symm, h32.symm⟩
  have heq1 : (1 - (t₁.val : ℝ) ^ 2) * a + (t₁.val : ℝ) * c = 0 := (Finset.mem_filter.mp ht₁).2
  have heq2 : (1 - (t₂.val : ℝ) ^ 2) * a + (t₂.val : ℝ) * c = 0 := (Finset.mem_filter.mp ht₂).2
  have heq3 : (1 - (t₃.val : ℝ) ^ 2) * a + (t₃.val : ℝ) * c = 0 := (Finset.mem_filter.mp ht₃).2
  have hne12 : (t₁.val : ℝ) - (t₂.val : ℝ) ≠ 0 := by
    intro h; exact h12 (Fin.ext (by exact_mod_cast sub_eq_zero.mp h))
  have hne13 : (t₁.val : ℝ) - (t₃.val : ℝ) ≠ 0 := by
    intro h; exact h13 (Fin.ext (by exact_mod_cast sub_eq_zero.mp h))
  have hne23 : (t₂.val : ℝ) - (t₃.val : ℝ) ≠ 0 := by
    intro h; exact h23 (Fin.ext (by exact_mod_cast sub_eq_zero.mp h))
  have hd12 : ((t₁.val : ℝ) - (t₂.val : ℝ)) * (-((t₁.val : ℝ) + (t₂.val : ℝ)) * a + c) = 0 := by
    linarith
  have hd13 : ((t₁.val : ℝ) - (t₃.val : ℝ)) * (-((t₁.val : ℝ) + (t₃.val : ℝ)) * a + c) = 0 := by
    linarith
  have hl12 : -((t₁.val : ℝ) + (t₂.val : ℝ)) * a + c = 0 :=
    (mul_eq_zero.mp hd12).resolve_left hne12
  have hl13 : -((t₁.val : ℝ) + (t₃.val : ℝ)) * a + c = 0 :=
    (mul_eq_zero.mp hd13).resolve_left hne13
  have ha0 : ((t₂.val : ℝ) - (t₃.val : ℝ)) * a = 0 := by linarith
  have ha : a = 0 := (mul_eq_zero.mp ha0).resolve_left hne23
  have hc : c = 0 := by rw [ha] at hl12; linarith
  rcases hne with h | h <;> contradiction

/-- Finite pigeonhole existence of an integer Pythagorean rotation parameter `t` moving every
`u x` off the `y`-axis (`(pythRot t (u x)) 0 ≠ 0`) and every `v y` off the `x`-axis
(`(pythRot t (v y)) 1 ≠ 0`). -/
theorem exists_nonvanishing_pythRot {X Y : Type} [Fintype X] [Fintype Y]
    (u : X → Fin 2 → ℝ) (v : Y → Fin 2 → ℝ)
    (hu : ∀ x, u x 0 ≠ 0 ∨ u x 1 ≠ 0) (hv : ∀ y, v y 0 ≠ 0 ∨ v y 1 ≠ 0) :
    ∃ t : ℕ, (∀ x, pythRot (t : ℝ) (u x) 0 ≠ 0) ∧ (∀ y, pythRot (t : ℝ) (v y) 1 ≠ 0) := by
  classical
  let M : ℕ := 2 * Fintype.card X + 2 * Fintype.card Y + 1
  let badX : X → Finset (Fin M) := fun x =>
    Finset.univ.filter fun t : Fin M => pythRot (t.val : ℝ) (u x) 0 = 0
  let badY : Y → Finset (Fin M) := fun y =>
    Finset.univ.filter fun t : Fin M => pythRot (t.val : ℝ) (v y) 1 = 0
  let bad : Finset (Fin M) :=
    (Finset.univ.biUnion badX) ∪ (Finset.univ.biUnion badY)
  have hbad_lt : bad.card < M := by
    have hX : (Finset.univ.biUnion badX).card ≤ 2 * Fintype.card X := by
      calc (Finset.univ.biUnion badX).card
          ≤ ∑ x : X, (badX x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x : X, 2 := Finset.sum_le_sum fun x _ => by
            have hne : u x 0 ≠ 0 ∨ (-2 * u x 1) ≠ 0 := by
              rcases hu x with h | h
              · exact Or.inl h
              · exact Or.inr (mul_ne_zero (by norm_num) h)
            have heq : badX x = Finset.univ.filter (fun t : Fin M =>
                (1 - (t.val : ℝ) ^ 2) * u x 0 + (t.val : ℝ) * (-2 * u x 1) = 0) := by
              ext t; simp only [badX, Finset.mem_filter, Finset.mem_univ, true_and, pythRot]
              norm_num; constructor <;> intro h <;> linarith
            rw [heq]
            exact card_quad_roots_le_two M (u x 0) (-2 * u x 1) hne
        _ = 2 * Fintype.card X := by simp [Finset.sum_const, mul_comm]
    have hY : (Finset.univ.biUnion badY).card ≤ 2 * Fintype.card Y := by
      calc (Finset.univ.biUnion badY).card
          ≤ ∑ y : Y, (badY y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y : Y, 2 := Finset.sum_le_sum fun y _ => by
            have hne : v y 1 ≠ 0 ∨ (2 * v y 0) ≠ 0 := by
              rcases hv y with h | h
              · exact Or.inr (mul_ne_zero (by norm_num) h)
              · exact Or.inl h
            have heq : badY y = Finset.univ.filter (fun t : Fin M =>
                (1 - (t.val : ℝ) ^ 2) * v y 1 + (t.val : ℝ) * (2 * v y 0) = 0) := by
              ext t; simp only [badY, Finset.mem_filter, Finset.mem_univ, true_and, pythRot]
              norm_num; constructor <;> intro h <;> linarith
            rw [heq]
            exact card_quad_roots_le_two M (v y 1) (2 * v y 0) hne
        _ = 2 * Fintype.card Y := by simp [Finset.sum_const, mul_comm]
    have hunion := Finset.card_union_le (Finset.univ.biUnion badX) (Finset.univ.biUnion badY)
    dsimp only [bad, M]; omega
  have hne : (Finset.univ \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin M)) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨t, ht⟩ := hne
  have hnt : t ∉ bad := (Finset.mem_sdiff.mp ht).2
  refine ⟨t.val, fun x h0 => ?_, fun y h0 => ?_⟩
  · apply hnt
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, h0⟩
  · apply hnt
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y, ?_⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, h0⟩

/-- **HHL '20 Section 3 (`O(log n · log log n)` `BPP^{cc}` Protocol for Sign-Rank `≤ 2`):**
Every sign-rank-`≤ 2` Boolean function on domains of size `≤ 2^n` decomposes (after a finite
Pythagorean planar rotation) into four quadrants each isomorphic to a submatrix of
`gtMatrix (n + 1)`, yielding a public-coin `BPP^{cc}` protocol of cost `d * (t + 1) + 4`. -/
theorem signRank_two_hasBPPCost {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (hX : Fintype.card X ≤ 2 ^ n) (hY : Fintype.card Y ≤ 2 ^ n)
    (f : X → Y → Bool) (h2 : HasSignRankLe (sgnMatrix f) 2) :
    let d := Nat.clog 2 (n + 2)
    let t := Nat.clog 2 (3 * d)
    HasBPPCost f (d * (t + 1) + 4) := by
  classical
  intro d t
  by_cases hemp : IsEmpty X ∨ IsEmpty Y
  · let π0 : PubRandProtocol X Y Bool :=
      { R := 1
        hR := Nat.zero_lt_one
        prot := fun _ => .leaf false
        cost := 0
        cost_le := fun _ => Nat.le_refl 0 }
    refine ⟨π0, Nat.zero_le _, fun x y => ?_⟩
    rcases hemp with h | h
    · exact False.elim (h.false x)
    · exact False.elim (h.false y)
  have : Nonempty X := not_isEmpty_iff.mp (fun h => hemp (Or.inl h))
  have : Nonempty Y := not_isEmpty_iff.mp (fun h => hemp (Or.inr h))
  obtain ⟨u, v, huv⟩ := h2
  have hu_nz : ∀ x : X, u x 0 ≠ 0 ∨ u x 1 ≠ 0 := by
    intro x
    obtain ⟨y0⟩ := ‹Nonempty Y›
    by_contra h0; push Not at h0
    have h := huv x y0
    simp [dotProduct, Fin.sum_univ_two, h0.1, h0.2] at h
  have hv_nz : ∀ y : Y, v y 0 ≠ 0 ∨ v y 1 ≠ 0 := by
    intro y
    obtain ⟨x0⟩ := ‹Nonempty X›
    by_contra h0; push Not at h0
    have h := huv x0 y
    simp [dotProduct, Fin.sum_univ_two, h0.1, h0.2] at h
  obtain ⟨tRot, huRot, hvRot⟩ := exists_nonvanishing_pythRot u v hu_nz hv_nz
  let u' : X → Fin 2 → ℝ := fun x => pythRot (tRot : ℝ) (u x)
  let v' : Y → Fin 2 → ℝ := fun y => pythRot (tRot : ℝ) (v y)
  have huv' : ∀ x y, 0 < sgn (f x y) * dotProduct (u' x) (v' y) := fun x y => by
    dsimp only [u', v']
    rw [pythRot_dotProduct, ← mul_assoc, mul_comm (sgn (f x y)), mul_assoc]
    have hscale : (0 : ℝ) < (1 + (tRot : ℝ) ^ 2) ^ 2 := by positivity
    exact mul_pos hscale (huv x y)
  -- For each quadrant `(bX, bY) : Bool × Bool`, unify the sign inequality into `b_y < a_x`.
  let sgnOf : Bool → ℝ := fun b => if b then 1 else -1
  let aVal : Bool → X → ℝ := fun bY x => -sgnOf bY * (u' x 1 / |u' x 0|)
  let bVal : Bool → Y → ℝ := fun bX y => sgnOf bX * (v' y 0 / |v' y 1|)
  let rankSet : Bool → Bool → Finset ℝ := fun bX bY =>
    (Finset.univ.image (aVal bY)) ∪ (Finset.univ.image (bVal bX))
  have hcard_rankSet : ∀ bX bY, (rankSet bX bY).card ≤ 2 ^ (n + 1) := fun bX bY => by
    have h1 := Finset.card_union_le (Finset.univ.image (aVal bY)) (Finset.univ.image (bVal bX))
    have h2 : (Finset.univ.image (aVal bY)).card ≤ Fintype.card X := by
      simpa using Finset.card_image_le (f := aVal bY) (s := Finset.univ)
    have h3 : (Finset.univ.image (bVal bX)).card ≤ Fintype.card Y := by
      simpa using Finset.card_image_le (f := bVal bX) (s := Finset.univ)
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
    dsimp only [rankSet]; omega
  let rankIdx : ∀ (bX bY : Bool) (r : ℝ), r ∈ rankSet bX bY → Fin (2 ^ (n + 1)) :=
    fun bX bY r hr =>
      ⟨((rankSet bX bY).filter fun z => z < r).card, by
        have hss : ((rankSet bX bY).filter fun z => z < r) ⊂ rankSet bX bY := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
          have hmem : r ∈ (rankSet bX bY).filter fun z => z < r := by rw [heq]; exact hr
          exact lt_irrefl r (Finset.mem_filter.mp hmem).2
        exact Nat.lt_of_lt_of_le (Finset.card_lt_card hss) (hcard_rankSet bX bY)⟩
  have hrank_lt_iff : ∀ (bX bY : Bool) (r₁ r₂ : ℝ) (h₁ : r₁ ∈ rankSet bX bY)
      (h₂ : r₂ ∈ rankSet bX bY),
      (rankIdx bX bY r₁ h₁).val < (rankIdx bX bY r₂ h₂).val ↔ r₁ < r₂ := by
    intro bX bY r₁ r₂ h₁ h₂
    dsimp only [rankIdx]
    constructor
    · intro hlt
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | h21
      · exact lt_irrefl _ hlt
      · have hss : ((rankSet bX bY).filter fun z => z < r₂) ⊂
            ((rankSet bX bY).filter fun z => z < r₁) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 h21⟩,
            fun heq => ?_⟩
          have hmem : r₂ ∈ (rankSet bX bY).filter fun z => z < r₂ := by
            rw [heq]; exact Finset.mem_filter.mpr ⟨h₂, h21⟩
          exact lt_irrefl r₂ (Finset.mem_filter.mp hmem).2
        exact lt_asymm hlt (Finset.card_lt_card hss)
    · intro h12
      have hss : ((rankSet bX bY).filter fun z => z < r₁) ⊂
          ((rankSet bX bY).filter fun z => z < r₂) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 h12⟩,
          fun heq => ?_⟩
        have hmem : r₁ ∈ (rankSet bX bY).filter fun z => z < r₁ := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨h₁, h12⟩
        exact lt_irrefl r₁ (Finset.mem_filter.mp hmem).2
      exact Finset.card_lt_card hss
  let φ : Bool → Bool → X → Fin (2 ^ (n + 1)) := fun bX bY x =>
    rankIdx bX bY (aVal bY x) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  let ψ : Bool → Bool → Y → Fin (2 ^ (n + 1)) := fun bX bY y =>
    rankIdx bX bY (bVal bX y) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
  -- On every quadrant `(bX, bY)` matching `(0 < u' x 0, 0 < v' y 1)`, `f x y = gtMatrix (n+1) (φ x) (ψ y)`.
  have hgt_eq : ∀ (x : X) (y : Y),
      let bX := decide (0 < u' x 0)
      let bY := decide (0 < v' y 1)
      f x y = gtMatrix (n + 1) (φ bX bY x) (ψ bX bY y) := by
    intro x y bX bY
    have hu0 : u' x 0 = sgnOf bX * |u' x 0| := by
      dsimp only [bX, sgnOf]
      by_cases h : 0 < u' x 0
      · simp [h, abs_of_pos h]
      · have hneg : u' x 0 < 0 := lt_of_le_of_ne (not_lt.mp h) (huRot x)
        simp [h, abs_of_neg hneg]
    have hv1 : v' y 1 = sgnOf bY * |v' y 1| := by
      dsimp only [bY, sgnOf]
      by_cases h : 0 < v' y 1
      · simp [h, abs_of_pos h]
      · have hneg : v' y 1 < 0 := lt_of_le_of_ne (not_lt.mp h) (hvRot y)
        simp [h, abs_of_neg hneg]
    have ha_pos : 0 < |u' x 0| := abs_pos.mpr (huRot x)
    have hb_pos : 0 < |v' y 1| := abs_pos.mpr (hvRot y)
    have hdot_eq : dotProduct (u' x) (v' y) =
        (|u' x 0| * |v' y 1|) * (bVal bX y - aVal bY x) := by
      calc dotProduct (u' x) (v' y)
          = (sgnOf bX * |u' x 0|) * v' y 0 + u' x 1 * (sgnOf bY * |v' y 1|) := by
            simp only [dotProduct, Fin.sum_univ_two]
            exact congrArg₂ (· + ·) (congrArg (· * _) hu0) (congrArg (_ * ·) hv1)
        _ = (|u' x 0| * |v' y 1|) * (bVal bX y - aVal bY x) := by
            dsimp only [aVal, bVal]; field_simp [ha_pos.ne', hb_pos.ne']; ring
    have hpos := huv' x y
    rw [hdot_eq] at hpos
    have hprod_pos : 0 < |u' x 0| * |v' y 1| := mul_pos ha_pos hb_pos
    have hgt_iff : gtMatrix (n + 1) (φ bX bY x) (ψ bX bY y) = true ↔ bVal bX y < aVal bY x := by
      dsimp only [gtMatrix, φ, ψ]
      rw [decide_eq_true_eq]
      exact hrank_lt_iff bX bY (bVal bX y) (aVal bY x)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    cases hfx : f x y
    · -- `f x y = false` => `sgn = +1` => `bVal > aVal` => `¬ (bVal < aVal)` => `gtMatrix = false`.
      simp only [hfx, sgn, Bool.false_eq_true, ↓reduceIte, one_mul] at hpos
      have hba : 0 < bVal bX y - aVal bY x := by nlinarith
      have hnot : ¬ bVal bX y < aVal bY x := by linarith
      symm
      exact Bool.eq_false_iff.mpr fun ht => hnot (hgt_iff.mp ht)
    · -- `f x y = true` => `sgn = -1` => `bVal < aVal` => `gtMatrix = true`.
      simp only [hfx, sgn, ↓reduceIte] at hpos
      have hba : bVal bX y - aVal bY x < 0 := by nlinarith
      exact (hgt_iff.mpr (by linarith)).symm
  -- Pull back `gtMatrix_hasBPPCost (n + 1)` behind a 2-bit quadrant selector.
  obtain ⟨πGT, hπGT_cost, hπGT_err⟩ := gtMatrix_hasBPPCost (n + 1)
  have hπGT_cost' : πGT.cost ≤ d * (t + 1) + 2 := by
    simpa only [d, t] using hπGT_cost
  let branch : Fin πGT.R → DetCommProtocol X Y Bool := fun r =>
    .alice (fun x => decide (0 < u' x 0))
      (.bob (fun y => decide (0 < v' y 1))
        (detCommPullback (φ false false) (ψ false false) (πGT.prot r))
        (detCommPullback (φ false true) (ψ false true) (πGT.prot r)))
      (.bob (fun y => decide (0 < v' y 1))
        (detCommPullback (φ true false) (ψ true false) (πGT.prot r))
        (detCommPullback (φ true true) (ψ true true) (πGT.prot r)))
  let π : PubRandProtocol X Y Bool :=
    { R := πGT.R
      hR := πGT.hR
      prot := branch
      cost := d * (t + 1) + 4
      cost_le := fun r => by
        have hr := (πGT.cost_le r).trans hπGT_cost'
        simp only [branch, DetCommProtocol.ccCost, detCommPullback_ccCost]
        omega }
  refine ⟨π, Nat.le_refl _, fun x y => ?_⟩
  have heval : ∀ r : Fin πGT.R,
      (π.prot r).eval x y =
        (πGT.prot r).eval (φ (decide (0 < u' x 0)) (decide (0 < v' y 1)) x)
          (ψ (decide (0 < u' x 0)) (decide (0 < v' y 1)) y) := fun r => by
    dsimp only [π, branch, DetCommProtocol.eval]
    rcases Bool.eq_false_or_eq_true (decide (0 < u' x 0)) with hbX | hbX <;>
      rcases Bool.eq_false_or_eq_true (decide (0 < v' y 1)) with hbY | hbY <;>
      simp [hbX, hbY, detCommPullback_eval]
  have hcnt_eq :
      countFin (fun r => (π.prot r).eval x y != f x y) =
      countFin (fun r => (πGT.prot r).eval (φ (decide (0 < u' x 0)) (decide (0 < v' y 1)) x)
          (ψ (decide (0 < u' x 0)) (decide (0 < v' y 1)) y) !=
        gtMatrix (n + 1) (φ (decide (0 < u' x 0)) (decide (0 < v' y 1)) x)
          (ψ (decide (0 < u' x 0)) (decide (0 < v' y 1)) y)) := by
    dsimp only [countFin]
    congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heval r, hgt_eq x y]
  rw [hcnt_eq]
  exact hπGT_err _ _

/-- **HHL '20 Section 3 (Sign-Rank 2 Discrepancy Floor):** Every sign-rank-`≤ 2` Boolean function
on domains of size `≤ 2^n` has rectangle discrepancy at least `1 / (3 * 2 ^ (d * (t + 1) + 4))`
(`n^{-O(log log n)}`) under every probability distribution `μ`. -/
theorem signRank_two_rectDisc_lb {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (hX : Fintype.card X ≤ 2 ^ n) (hY : Fintype.card Y ≤ 2 ^ n)
    (f : X → Y → Bool) (h2 : HasSignRankLe (sgnMatrix f) 2) (μ : ProbDist2 X Y) :
    let d := Nat.clog 2 (n + 2)
    let t := Nat.clog 2 (3 * d)
    ∃ (A : Finset X) (B : Finset Y),
      1 / (3 * (2 : ℝ) ^ (d * (t + 1) + 4)) ≤ rectDisc μ f A B := by
  intro d t
  by_contra hall
  push Not at hall
  have hD : ∃ D : ℝ, D < 1 / (3 * (2 : ℝ) ^ (d * (t + 1) + 4)) ∧
      ∀ (A : Finset X) (B : Finset Y), rectDisc μ f A B ≤ D := by
    classical
    let S : Finset (Finset X × Finset Y) := Finset.univ
    have hSne : S.Nonempty := ⟨(∅, ∅), Finset.mem_univ _⟩
    obtain ⟨⟨A0, B0⟩, _, hmax⟩ := Finset.exists_max_image S (fun p => rectDisc μ f p.1 p.2) hSne
    exact ⟨rectDisc μ f A0 B0, hall A0 B0, fun A B => hmax (A, B) (Finset.mem_univ _)⟩
  obtain ⟨D, hD_lt, hD_le⟩ := hD
  have hlb := hasBPPCost_rectDisc_lb μ f (signRank_two_hasBPPCost hX hY f h2) hD_le
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (d * (t + 1) + 4) := by positivity
  have hmul : (2 : ℝ) ^ (d * (t + 1) + 4) * D < 1 / 3 := by
    calc (2 : ℝ) ^ (d * (t + 1) + 4) * D
        < (2 : ℝ) ^ (d * (t + 1) + 4) * (1 / (3 * (2 : ℝ) ^ (d * (t + 1) + 4))) :=
          mul_lt_mul_of_pos_left hD_lt hpow_pos
      _ = 1 / 3 := by field_simp [hpow_pos.ne']
  linarith

end PNP.HHL20SignRankThreeHardDistCore

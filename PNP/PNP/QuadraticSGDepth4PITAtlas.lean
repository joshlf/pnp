/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KerenidisDeWolfNonLinear2LDCCore
import PNP.MatchingVectorBBR94CodesCore
import PNP.RainbowCycleKikuchi3LCCLB
import PNP.BBR94Mod6DegreeUpperBound
import PNP.CompositeModulusPolynomialCore
import PNP.PITDerandomizationBarrierAtlas
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic Sylvester–Gallai, Depth-4 `Σ^{[3]}ΠΣΠ^{[2]}` `PIT`, & LDC/LCC Unified Barrier Atlas

This capstone atlas formalizes Sylvester–Gallai incidence geometry for linear and quadratic
polynomials, deterministic black-box identity testing (`PIT`) for bounded-rank depth-4
`Σ^{[3]}ΠΣΠ^{[2]}` circuits over characteristic `0`, and unifies all three core modules of the
LDC / LCC / Matching-Vector / Quadratic-SG `PIT` development with five live complexity-barrier
modules:

- **Non-Linear `2`-Query LDC Exponential Wall:** Iordanis Kerenidis and Ronald de Wolf
  (*J. Comput. Syst. Sci.* 2004, `doi:10.1016/j.jcss.2004.04.007`; `ECCC TR02-059`) via finite
  density-matrix / `QRAC` trace-moment bounds (`PNP.KerenidisDeWolfNonLinear2LDCCore`).
- **Composite-Modulus Matching-Vector Subexponential LDCs:** Klim Efremenko (*SIAM J. Comput.*
  2012 / *STOC* 2009, `doi:10.1137/090772721`) and Zeev Dvir, Parikshit Gopalan, and Sergey
  Yekhanin (*SIAM J. Comput.* 2011, `doi:10.1137/100804322`), wired to Barrington–Beigel–Rudich
  (`PNP.BBR94Mod6DegreeUpperBound`) and composite vs. prime-power polynomial walls
  (`PNP.CompositeModulusPolynomialCore`) in `PNP.MatchingVectorBBR94CodesCore`.
- **Exponential `3`-Query LCC Lower Bounds:** Pravesh K. Kothari and Peter Manohar (*STOC* 2024,
  `arXiv:2311.00558`; `arXiv:2404.06513`) and Omar Alrabiah and Venkatesan Guruswami (*SIAM J.
  Comput.* / *FOCS* 2024, `doi:10.1137/24M1718524`) via rainbow cycles and Kikuchi spectral bounds
  (`PNP.RainbowCycleKikuchi3LCCLB`).
- **Linear & Quadratic Sylvester–Gallai Theorems & Depth-4 `Σ^{[3]}ΠΣΠ^{[2]}` `PIT`:**
  Zeev Dvir, Shubhangi Saraf, and Avi Wigderson (`arXiv:1211.0330`), Amir Shpilka
  (`arXiv:1904.06245`), and Shir Peleg and Amir Shpilka (*STOC* 2021,
  `doi:10.1145/3406325.3451013`).

## Related Mechanizations & Honest Scope Boundaries

Constructively credits external Lean 4 prior art in `https://github.com/cslib-community/cslib-frontier`
(`LocallyDecodable/{Basic,LinearTwoQuery,LowerBound,Matching}.lean`).

**Honest Scope Caveats (explicitly formalized, never overstated):**
1. **Bounded-Rank `Σ^{[3]}ΠΣΠ^{[2]}` `PIT` vs. General Depth-4 `ΣΠΣΠ^{[√d]}` `PIT`:** Section 1
   proves an unconditional, deterministic, polynomial-size black-box hitting set of cardinality
   `≤ ((n + 1) * (D + 1))^r` over any characteristic-`0` field for every nonzero polynomial of
   linear-projection rank `≤ r` (wired directly to multivariate Schwartz–Zippel in
   `PNP.PITDerandomizationBarrierAtlas`), and applies it to `Σ^{[3]}ΠΣΠ^{[2]}` circuits obeying
   an `O(1)` rank bound (Peleg–Shpilka `doi:10.1145/3406325.3451013`). This does **not** prove
   deterministic `PIT` for unbounded top fan-in `ΣΠΣΠ^{[√d]}` circuits (which by Kabanets–
   Impagliazzo in `PNP.PITDerandomizationBarrierAtlas` would yield `NEXP ⊄ P/poly ∨ Perm ∉ VP`).
2. **Respect for `AC⁰[6]` / `BBR94` & Natural-Proofs Barriers:** Composite-modulus `ZMod 6` weak
   polynomial degree collapses to `O(√n)`, blocking Smolensky prime-modulus lower-bound methods
   for `AC⁰[6]` while simultaneously enabling super-polynomial Matching-Vector LDCs. Nothing in
   this atlas claims `P ≠ NP` or an `AC⁰[6]` circuit lower bound.
3. **Strict Isolation of Peano Consistency:** `quadratic_sg_ldc_lcc_pit_unconditional_atlas` and
   Bridges 1–4 are completely Peano-free; `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
   appears strictly in `bridge5_grand_barrier_synthesis` and `quadratic_sg_ldc_lcc_pit_grand_atlas`.
-/

set_option autoImplicit false

namespace PNP.QuadraticSGDepth4PITAtlas

open PNP.KerenidisDeWolfNonLinear2LDCCore
open PNP.MatchingVectorBBR94CodesCore
open PNP.RainbowCycleKikuchi3LCCLB
open PNP.BBR94Mod6DegreeUpperBound
open PNP.CompositeModulusPolynomialCore
open PNP.PITDerandomizationBarrierAtlas
open PNP.SchwartzZippelPIT
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Sylvester–Gallai (`Char 2` vs. `Char 0`), `Σ^{[3]}ΠΣΠ^{[2]}` Incidence, & Bounded-Rank `PIT` -/

/-- A finite projective-point configuration of `m` nonzero, pairwise linearly independent vectors
in `F^d` (the ambient geometric setting of Sylvester–Gallai theorems, `arXiv:1211.0330`). -/
structure LinearSGConfig (F : Type) [Field F] (d m : Nat) where
  -- Configuration vectors `v_0, …, v_{m-1} ∈ F^d`.
  vec : Fin m → (Fin d → F)
  -- Every configuration vector is nonzero.
  nonzero : ∀ i : Fin m, vec i ≠ 0
  -- Any two distinct vectors are linearly independent (no scalar multiples).
  pairwise_indep : ∀ i j : Fin m, i ≠ j → ∀ c : F, vec i ≠ c • vec j

/-- An ordinary-line-free (Sylvester–Gallai) configuration: every pair of distinct points spans a
`2`-space containing at least one third distinct point of the configuration. -/
def IsOrdinaryLineFree {F : Type} [Field F] {d m : Nat} (C : LinearSGConfig F d m) : Prop :=
  ∀ i j : Fin m, i ≠ j →
    ∃ k : Fin m, k ≠ i ∧ k ≠ j ∧ ∃ a b : F, C.vec k = a • C.vec i + b • C.vec j

/-- Binary vector representation of `i.val + 1 ∈ {1, …, 2^d - 1}` in `(ZMod 2)^d`. -/
def allNonzeroZMod2Vec (d : Nat) (i : Fin (2 ^ d - 1)) : Fin d → ZMod 2 := fun a =>
  if Nat.testBit (i.val + 1) a.val then 1 else 0

/-- Helper: `if (p ^^ q) then 1 else 0 = (if p then 1 else 0) + (if q then 1 else 0)` in `ZMod 2`. -/
private theorem xor_bool_to_zmod2 (p q : Bool) :
    (if (p != q) then (1 : ZMod 2) else 0) =
      (if p then (1 : ZMod 2) else 0) + (if q then (1 : ZMod 2) else 0) := by
  cases p <;> cases q <;> decide

/-- Canonical full nonzero space `(ZMod 2)^d \ {0}` packaged as a `LinearSGConfig (ZMod 2) d (2^d - 1)`. -/
def fullChar2SGConfig (d : Nat) : LinearSGConfig (ZMod 2) d (2 ^ d - 1) where
  vec := allNonzeroZMod2Vec d
  nonzero := fun i h0 => by
    have hlt : i.val + 1 < 2 ^ d := by
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      omega
    have hne : i.val + 1 ≠ 0 := Nat.succ_ne_zero i.val
    have hzero_all : ∀ k : Nat, Nat.testBit (i.val + 1) k = false := by
      intro k
      by_cases hkd : k < d
      · have hk0 := congrFun h0 ⟨k, hkd⟩
        dsimp only [allNonzeroZMod2Vec, Pi.zero_apply] at hk0
        by_cases hb : Nat.testBit (i.val + 1) k = true
        · simp [hb] at hk0
        · exact Bool.eq_false_iff.mpr hb
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    have heq0 : i.val + 1 = 0 := Nat.eq_of_testBit_eq fun k => by
      rw [hzero_all k, Nat.zero_testBit]
    exact hne heq0
  pairwise_indep := fun i j hij c heq => by
    have hc : c = 0 ∨ c = 1 := by
      have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact this c
    rcases hc with rfl | rfl
    · rw [zero_smul] at heq
      have hlt : i.val + 1 < 2 ^ d := by
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        omega
      have hzero_all : ∀ k : Nat, Nat.testBit (i.val + 1) k = false := by
        intro k
        by_cases hkd : k < d
        · have hk0 := congrFun heq ⟨k, hkd⟩
          dsimp only [allNonzeroZMod2Vec, Pi.zero_apply] at hk0
          by_cases hb : Nat.testBit (i.val + 1) k = true
          · simp [hb] at hk0
          · exact Bool.eq_false_iff.mpr hb
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      have heq0 : i.val + 1 = 0 := Nat.eq_of_testBit_eq fun k => by
        rw [hzero_all k, Nat.zero_testBit]
      exact Nat.succ_ne_zero i.val heq0
    · rw [one_smul] at heq
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have hlti : i.val + 1 < 2 ^ d := by omega
      have hltj : j.val + 1 < 2 ^ d := by omega
      have hbit : i.val + 1 = j.val + 1 := Nat.eq_of_testBit_eq fun k => by
        by_cases hkd : k < d
        · have hkeq := congrFun heq ⟨k, hkd⟩
          dsimp only [allNonzeroZMod2Vec] at hkeq
          cases hi : Nat.testBit (i.val + 1) k <;> cases hj : Nat.testBit (j.val + 1) k <;>
            simp [hi, hj] at hkeq ⊢
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlti (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hltj (Nat.pow_le_pow_right (by decide) (by omega)))]
      exact hij (Fin.ext (by omega))

/-- **Characteristic-`2` Unbounded-Dimension Sylvester–Gallai Failure
(`char2_unbounded_dim_ordinary_line_free`):**
For every dimension `d ≥ 2`, `fullChar2SGConfig d hd` over `ZMod 2` is ordinary-line-free AND
contains all `d` standard basis vectors, proving that Sylvester–Gallai dimension bounds fail
arbitrarily badly in characteristic `2` (generalizing the Fano plane at `d = 3`). -/
theorem char2_unbounded_dim_ordinary_line_free (d : Nat) (_hd : 2 ≤ d) :
    IsOrdinaryLineFree (fullChar2SGConfig d) ∧
    ∀ e : Fin d, ∃ i : Fin (2 ^ d - 1),
      (fullChar2SGConfig d).vec i = fun a => if a = e then 1 else 0 := by
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  constructor
  · intro i j hij
    let x := (i.val + 1) ^^^ (j.val + 1)
    have hlti : i.val + 1 < 2 ^ d := by omega
    have hltj : j.val + 1 < 2 ^ d := by omega
    have hx_lt : x < 2 ^ d := Nat.xor_lt_two_pow hlti hltj
    have hx_ne0 : x ≠ 0 := by
      intro hx0
      have heq : i.val + 1 = j.val + 1 := Nat.eq_of_testBit_eq fun r => by
        have h := congrArg (fun t => Nat.testBit t r) hx0
        rw [Nat.testBit_xor, Nat.zero_testBit] at h
        cases h1 : Nat.testBit (i.val + 1) r <;> cases h2 : Nat.testBit (j.val + 1) r <;>
          simp [h1, h2] at h ⊢
      exact hij (Fin.ext (by omega))
    have hx_pos : 1 ≤ x := Nat.pos_of_ne_zero hx_ne0
    let k : Fin (2 ^ d - 1) := ⟨x - 1, by omega⟩
    have hkv : k.val + 1 = x := by dsimp only [k]; omega
    have hki : k ≠ i := by
      intro hk
      have h1 : x = i.val + 1 := by rw [← hkv, hk]
      have h2 : (i.val + 1) ^^^ (j.val + 1) = (i.val + 1) ^^^ 0 := by
        simpa [x, Nat.xor_zero] using h1
      have h3 : (i.val + 1) ^^^ ((i.val + 1) ^^^ (j.val + 1)) =
          (i.val + 1) ^^^ ((i.val + 1) ^^^ 0) :=
        congrArg (fun t => (i.val + 1) ^^^ t) h2
      simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h3
      omega
    have hkj : k ≠ j := by
      intro hk
      have h1 : x = j.val + 1 := by rw [← hkv, hk]
      have h2 : (i.val + 1) ^^^ (j.val + 1) = 0 ^^^ (j.val + 1) := by
        simpa [x, Nat.zero_xor] using h1
      have h3 : ((i.val + 1) ^^^ (j.val + 1)) ^^^ (j.val + 1) =
          (0 ^^^ (j.val + 1)) ^^^ (j.val + 1) :=
        congrArg (fun t => t ^^^ (j.val + 1)) h2
      simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h3
      omega
    refine ⟨k, hki, hkj, 1, 1, ?_⟩
    funext a
    simp only [fullChar2SGConfig, allNonzeroZMod2Vec, Pi.add_apply, one_smul, hkv]
    dsimp only [x]
    rw [Nat.testBit_xor]
    exact xor_bool_to_zmod2 (Nat.testBit (i.val + 1) a.val) (Nat.testBit (j.val + 1) a.val)
  · intro e
    have he_lt : 2 ^ e.val < 2 ^ d := Nat.pow_lt_pow_right (by decide) e.isLt
    have he_pos : 1 ≤ 2 ^ e.val := Nat.one_le_pow e.val 2 (by decide)
    refine ⟨⟨2 ^ e.val - 1, by omega⟩, ?_⟩
    funext a
    dsimp only [fullChar2SGConfig, allNonzeroZMod2Vec]
    have hval : 2 ^ e.val - 1 + 1 = 2 ^ e.val := by omega
    rw [hval, Nat.testBit_two_pow]
    by_cases hae : a = e
    · subst hae; simp
    · have hne : e.val ≠ a.val := fun h => hae (Fin.ext h.symm)
      simp [hae, hne]

/-- Projective Fano-plane realization predicate in `F^d`: three linearly independent triangle
vertices `p 0, p 1, p 2`, three side midpoints `p 3, p 4, p 5`, and a center `p 6` incident with
all three medians while the three side midpoints `p 3, p 4, p 5` lie on a seventh collinear line. -/
structure FanoRealization (F : Type) [Field F] (d : Nat) where
  -- Seven Fano points `p 0, …, p 6 ∈ F^d`.
  p : Fin 7 → (Fin d → F)
  -- Vertices `p 0, p 1, p 2` are linearly independent.
  indep : ∀ c₀ c₁ c₂ : F, c₀ • p 0 + c₁ • p 1 + c₂ • p 2 = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0
  -- Side scalars `p 3 = a₃ p 0 + b₃ p 1`, `p 4 = a₄ p 1 + b₄ p 2`, `p 5 = a₅ p 0 + b₅ p 2`.
  a₃ : F
  b₃ : F
  a₄ : F
  b₄ : F
  a₅ : F
  b₅ : F
  ha₃ : a₃ ≠ 0
  hb₃ : b₃ ≠ 0
  ha₄ : a₄ ≠ 0
  hb₄ : b₄ ≠ 0
  ha₅ : a₅ ≠ 0
  hb₅ : b₅ ≠ 0
  hp₃ : p 3 = a₃ • p 0 + b₃ • p 1
  hp₄ : p 4 = a₄ • p 1 + b₄ • p 2
  hp₅ : p 5 = a₅ • p 0 + b₅ • p 2
  -- Median incidences for `p 6` on `(p 0, p 4)`, `(p 1, p 5)`, and `(p 2, p 3)`.
  u₀ : F
  u₄ : F
  u₁ : F
  u₅ : F
  u₂ : F
  u₃ : F
  hu₀ : u₀ ≠ 0
  hu₄ : u₄ ≠ 0
  hu₁ : u₁ ≠ 0
  hu₅ : u₅ ≠ 0
  hu₂ : u₂ ≠ 0
  hu₃ : u₃ ≠ 0
  hmed₀ : p 6 = u₀ • p 0 + u₄ • p 4
  hmed₁ : p 6 = u₁ • p 1 + u₅ • p 5
  hmed₂ : p 6 = u₂ • p 2 + u₃ • p 3
  -- Seventh Fano line: `p 3, p 4, p 5` are linearly dependent (collinear in `ℙ^{d-1}`).
  r₃ : F
  r₄ : F
  r₅ : F
  hr_nontriv : r₃ ≠ 0 ∨ r₄ ≠ 0 ∨ r₅ ≠ 0
  hcol_345 : r₃ • p 3 + r₄ • p 4 + r₅ • p 5 = 0

/-- **Characteristic-`0` Impossibility of Fano-Plane Realization (`fano_impossible_over_charZero`):**
Over ANY field `F` of characteristic `0` and ANY dimension `d`, no `FanoRealization F d` exists:
matching median coordinates forces the determinant equation `2 = 0` in `F`, sharply separating
characteristic `0` from characteristic `2` (`char2_unbounded_dim_ordinary_line_free`). -/
theorem fano_impossible_over_charZero {F : Type} [Field F] [CharZero F] {d : Nat}
    (R : FanoRealization F d) : False := by
  -- Express `p 6` in the basis `{p 0, p 1, p 2}` along all three medians.
  have h6_0 : R.p 6 = R.u₀ • R.p 0 + (R.u₄ * R.a₄) • R.p 1 + (R.u₄ * R.b₄) • R.p 2 := by
    rw [R.hmed₀, R.hp₄, smul_add, smul_smul, smul_smul, add_assoc]
  have h6_1 : R.p 6 = (R.u₅ * R.a₅) • R.p 0 + R.u₁ • R.p 1 + (R.u₅ * R.b₅) • R.p 2 := by
    rw [R.hmed₁, R.hp₅, smul_add, smul_smul, smul_smul]
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h6_2 : R.p 6 = (R.u₃ * R.a₃) • R.p 0 + (R.u₃ * R.b₃) • R.p 1 + R.u₂ • R.p 2 := by
    rw [R.hmed₂, R.hp₃, smul_add, smul_smul, smul_smul]
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h01 : (R.u₀ - R.u₅ * R.a₅) • R.p 0 + (R.u₄ * R.a₄ - R.u₁) • R.p 1 +
      (R.u₄ * R.b₄ - R.u₅ * R.b₅) • R.p 2 = 0 := by
    have heq := h6_0.symm.trans h6_1
    funext i
    have hi := congrFun heq i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have h02 : (R.u₀ - R.u₃ * R.a₃) • R.p 0 + (R.u₄ * R.a₄ - R.u₃ * R.b₃) • R.p 1 +
      (R.u₄ * R.b₄ - R.u₂) • R.p 2 = 0 := by
    have heq := h6_0.symm.trans h6_2
    funext i
    have hi := congrFun heq i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  obtain ⟨hA1, _, hC1⟩ := R.indep _ _ _ h01
  obtain ⟨hA2, hB2, _⟩ := R.indep _ _ _ h02
  have hAeq : R.u₃ * R.a₃ = R.u₅ * R.a₅ := by
    have h1 : R.u₀ = R.u₅ * R.a₅ := sub_eq_zero.mp hA1
    have h2 : R.u₀ = R.u₃ * R.a₃ := sub_eq_zero.mp hA2
    exact h2.symm.trans h1
  have hBeq : R.u₄ * R.a₄ = R.u₃ * R.b₃ := sub_eq_zero.mp hB2
  have hCeq : R.u₄ * R.b₄ = R.u₅ * R.b₅ := sub_eq_zero.mp hC1
  -- Expand the seventh Fano line `r₃ p 3 + r₄ p 4 + r₅ p 5 = 0` in `{p 0, p 1, p 2}`.
  have hlin : (R.r₃ * R.a₃ + R.r₅ * R.a₅) • R.p 0 + (R.r₃ * R.b₃ + R.r₄ * R.a₄) • R.p 1 +
      (R.r₄ * R.b₄ + R.r₅ * R.b₅) • R.p 2 = 0 := by
    have hcol := R.hcol_345
    rw [R.hp₃, R.hp₄, R.hp₅] at hcol
    funext i
    have hi := congrFun hcol i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  obtain ⟨heq0, heq1, heq2⟩ := R.indep _ _ _ hlin
  -- Rescale `x = r₃ / u₃`, `y = r₄ / u₄`, `z = r₅ / u₅`: `x + z = x + y = y + z = 0`!
  let x := R.r₃ / R.u₃
  let y := R.r₄ / R.u₄
  let z := R.r₅ / R.u₅
  have hx : R.r₃ = x * R.u₃ := (div_mul_cancel₀ R.r₃ R.hu₃).symm
  have hy : R.r₄ = y * R.u₄ := (div_mul_cancel₀ R.r₄ R.hu₄).symm
  have hz : R.r₅ = z * R.u₅ := (div_mul_cancel₀ R.r₅ R.hu₅).symm
  have hxz : (x + z) * (R.u₃ * R.a₃) = 0 := by
    rw [hx, hz] at heq0
    linear_combination heq0 + z * hAeq
  have hxy : (x + y) * (R.u₃ * R.b₃) = 0 := by
    rw [hx, hy] at heq1
    linear_combination heq1 - y * hBeq
  have hyz : (y + z) * (R.u₄ * R.b₄) = 0 := by
    rw [hy, hz] at heq2
    linear_combination heq2 + z * hCeq
  have hxz0 : x + z = 0 := (mul_eq_zero.mp hxz).resolve_right (mul_ne_zero R.hu₃ R.ha₃)
  have hxy0 : x + y = 0 := (mul_eq_zero.mp hxy).resolve_right (mul_ne_zero R.hu₃ R.hb₃)
  have hyz0 : y + z = 0 := (mul_eq_zero.mp hyz).resolve_right (mul_ne_zero R.hu₄ R.hb₄)
  have h2x : (2 : F) * x = 0 := by linear_combination hxz0 + hxy0 - hyz0
  have h2ne : (2 : F) ≠ 0 := by exact_mod_cast (by decide : (2 : Nat) ≠ 0)
  have hx0 : x = 0 := (mul_eq_zero.mp h2x).resolve_left h2ne
  have hy0 : y = 0 := by linear_combination hxy0 - hx0
  have hz0 : z = 0 := by linear_combination hxz0 - hx0
  have hr3 : R.r₃ = 0 := by rw [hx, hx0, zero_mul]
  have hr4 : R.r₄ = 0 := by rw [hy, hy0, zero_mul]
  have hr5 : R.r₅ = 0 := by rw [hz, hz0, zero_mul]
  rcases R.hr_nontriv with h | h | h
  · exact h hr3
  · exact h hr4
  · exact h hr5

/-- Depth-4 `Σ^{[3]}ΠΣΠ^{[2]}` algebraic circuit over `F` in `n` variables: a sum of `3` products
of quadratic (`totalDegree ≤ 2`) polynomials (Peleg–Shpilka `doi:10.1145/3406325.3451013`, Shpilka
`arXiv:1904.06245`). -/
structure Depth4Sigma3PiSigmaPi2 (F : Type) [CommRing F] (n : Nat) where
  -- First multiplication gate's list of quadratic factors.
  T₁ : List (MvPolynomial (Fin n) F)
  -- Second multiplication gate's list of quadratic factors.
  T₂ : List (MvPolynomial (Fin n) F)
  -- Third multiplication gate's list of quadratic factors.
  T₃ : List (MvPolynomial (Fin n) F)
  -- Every factor in `T₁` has total degree `≤ 2`.
  quad₁ : ∀ q ∈ T₁, q.totalDegree ≤ 2
  -- Every factor in `T₂` has total degree `≤ 2`.
  quad₂ : ∀ q ∈ T₂, q.totalDegree ≤ 2
  -- Every factor in `T₃` has total degree `≤ 2`.
  quad₃ : ∀ q ∈ T₃, q.totalDegree ≤ 2

/-- Polynomial computed by a `Depth4Sigma3PiSigmaPi2 F n` circuit: `∏ T₁ + ∏ T₂ + ∏ T₃`. -/
noncomputable def Depth4Sigma3PiSigmaPi2.toMvPoly {F : Type} [CommRing F] {n : Nat}
    (C : Depth4Sigma3PiSigmaPi2 F n) : MvPolynomial (Fin n) F :=
  C.T₁.prod + C.T₂.prod + C.T₃.prod

/-- Total degree of a list product of polynomials of degree `≤ 2` is at most `2 * L.length`. -/
theorem list_prod_quad_totalDegree_le {F : Type} [CommRing F] {n : Nat} :
    ∀ L : List (MvPolynomial (Fin n) F),
      (∀ q ∈ L, q.totalDegree ≤ 2) → L.prod.totalDegree ≤ 2 * L.length
  | [], _ => by simp
  | q :: qs, hq => by
      rw [List.prod_cons, List.length_cons]
      have h1 := hq q List.mem_cons_self
      have h2 := list_prod_quad_totalDegree_le qs fun r hr => hq r (List.mem_cons_of_mem q hr)
      calc (q * qs.prod).totalDegree
          ≤ q.totalDegree + qs.prod.totalDegree := MvPolynomial.totalDegree_mul q qs.prod
        _ ≤ 2 + 2 * qs.length := Nat.add_le_add h1 h2
        _ = 2 * (qs.length + 1) := by ring

/-- Total degree of a `Depth4Sigma3PiSigmaPi2` circuit is bounded by `2 * max(|T₁|, |T₂|, |T₃|)`. -/
theorem Depth4Sigma3PiSigmaPi2.totalDegree_le {F : Type} [CommRing F] {n : Nat}
    (C : Depth4Sigma3PiSigmaPi2 F n) :
    C.toMvPoly.totalDegree ≤ 2 * max (max C.T₁.length C.T₂.length) C.T₃.length := by
  dsimp only [Depth4Sigma3PiSigmaPi2.toMvPoly]
  have h1 := list_prod_quad_totalDegree_le C.T₁ C.quad₁
  have h2 := list_prod_quad_totalDegree_le C.T₂ C.quad₂
  have h3 := list_prod_quad_totalDegree_le C.T₃ C.quad₃
  have ha := MvPolynomial.totalDegree_add (C.T₁.prod + C.T₂.prod) C.T₃.prod
  have hb := MvPolynomial.totalDegree_add C.T₁.prod C.T₂.prod
  omega

/-- **Quadratic Sylvester–Gallai Radical Incidence Property (`IsQuadSGClosed`):**
Every common zero `x ∈ V(Q₁, Q₂)` of a pair `(Q₁, Q₂)` from two distinct product gates must vanish
on at least one quadratic factor `Q₃` of the third product gate (`V(Q₁, Q₂) ⊆ ⋃_{Q₃ ∈ T₃} V(Q₃)`,
and symmetrically across all three pairs of gates). -/
def IsQuadSGClosed {F : Type} [CommRing F] {n : Nat} (C : Depth4Sigma3PiSigmaPi2 F n) : Prop :=
  (∀ q₁ ∈ C.T₁, ∀ q₂ ∈ C.T₂, ∀ x : Fin n → F,
    MvPolynomial.eval x q₁ = 0 → MvPolynomial.eval x q₂ = 0 →
      ∃ q₃ ∈ C.T₃, MvPolynomial.eval x q₃ = 0) ∧
  (∀ q₂ ∈ C.T₂, ∀ q₃ ∈ C.T₃, ∀ x : Fin n → F,
    MvPolynomial.eval x q₂ = 0 → MvPolynomial.eval x q₃ = 0 →
      ∃ q₁ ∈ C.T₁, MvPolynomial.eval x q₁ = 0) ∧
  (∀ q₃ ∈ C.T₃, ∀ q₁ ∈ C.T₁, ∀ x : Fin n → F,
    MvPolynomial.eval x q₃ = 0 → MvPolynomial.eval x q₁ = 0 →
      ∃ q₂ ∈ C.T₂, MvPolynomial.eval x q₂ = 0)

/-- Evaluation of a list product of multivariate polynomials is the list product of evaluations. -/
private theorem eval_list_prod {F : Type} [CommRing F] {n : Nat} (x : Fin n → F) :
    ∀ L : List (MvPolynomial (Fin n) F),
      MvPolynomial.eval x L.prod = (L.map (MvPolynomial.eval x)).prod
  | [] => by simp
  | q :: qs => by simp [eval_list_prod x qs]

/-- **Depth-4 `Σ^{[3]}ΠΣΠ^{[2]}` Zero-Identity Implies Quadratic-SG Incidence
(`depth4_sigma3_zero_implies_quad_sg_incidence`):**
Over any integral domain `F`, every identically zero `Σ^{[3]}ΠΣΠ^{[2]}` circuit `C` satisfies
`IsQuadSGClosed C` (`V(Q_a, Q_b) ⊆ ⋃_{Q_c ∈ T_c} V(Q_c)`), the geometric starting point of
Shpilka (`arXiv:1904.06245`) and Peleg–Shpilka (`doi:10.1145/3406325.3451013`). -/
theorem depth4_sigma3_zero_implies_quad_sg_incidence {F : Type} [CommRing F] [IsDomain F] {n : Nat}
    (C : Depth4Sigma3PiSigmaPi2 F n) (hzero : C.toMvPoly = 0) :
    IsQuadSGClosed C := by
  have heval0 : ∀ x : Fin n → F,
      MvPolynomial.eval x C.T₁.prod + MvPolynomial.eval x C.T₂.prod +
        MvPolynomial.eval x C.T₃.prod = 0 := fun x => by
    have h := congrArg (MvPolynomial.eval x) hzero
    simpa [Depth4Sigma3PiSigmaPi2.toMvPoly] using h
  have hprod0 : ∀ (L : List (MvPolynomial (Fin n) F)) (x : Fin n → F),
      (∃ q ∈ L, MvPolynomial.eval x q = 0) → MvPolynomial.eval x L.prod = 0 := by
    intro L x ⟨q, hq, hqx⟩
    rw [eval_list_prod]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨q, hq, hqx⟩)
  have hzero_mem : ∀ (L : List (MvPolynomial (Fin n) F)) (x : Fin n → F),
      MvPolynomial.eval x L.prod = 0 → ∃ q ∈ L, MvPolynomial.eval x q = 0 := by
    intro L x hL
    rw [eval_list_prod] at hL
    obtain ⟨q, hq, hqx⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hL)
    exact ⟨q, hq, hqx⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ x hx₁ hx₂
    have hp1 := hprod0 C.T₁ x ⟨q₁, hq₁, hx₁⟩
    have hp2 := hprod0 C.T₂ x ⟨q₂, hq₂, hx₂⟩
    have hp3 : MvPolynomial.eval x C.T₃.prod = 0 := by
      have := heval0 x; rw [hp1, hp2] at this; simpa using this
    exact hzero_mem C.T₃ x hp3
  · intro q₂ hq₂ q₃ hq₃ x hx₂ hx₃
    have hp2 := hprod0 C.T₂ x ⟨q₂, hq₂, hx₂⟩
    have hp3 := hprod0 C.T₃ x ⟨q₃, hq₃, hx₃⟩
    have hp1 : MvPolynomial.eval x C.T₁.prod = 0 := by
      have := heval0 x; rw [hp2, hp3] at this; simpa using this
    exact hzero_mem C.T₁ x hp1
  · intro q₃ hq₃ q₁ hq₁ x hx₃ hx₁
    have hp3 := hprod0 C.T₃ x ⟨q₃, hq₃, hx₃⟩
    have hp1 := hprod0 C.T₁ x ⟨q₁, hq₁, hx₁⟩
    have hp2 : MvPolynomial.eval x C.T₂.prod = 0 := by
      have := heval0 x; rw [hp1, hp3] at this; simpa using this
    exact hzero_mem C.T₂ x hp2

/-- Bounded linear-projection rank (`HasLinearRankBound P r D`): `P ∈ F[x_1, …, x_n]` factors
through `r` linear forms `L_1(x), …, L_r(x)` via an `r`-variate polynomial `Q` of total degree
`≤ D`. (Models `O(1)` linear-rank / transcendence-degree bounds implied by Sylvester–Gallai
theorems for `Σ^{[3]}ΠΣΠ^{[2]}` circuits over characteristic `0`.) -/
def HasLinearRankBound {F : Type} [CommRing F] {n : Nat}
    (P : MvPolynomial (Fin n) F) (r D : Nat) : Prop :=
  ∃ (Q : MvPolynomial (Fin r) F) (L : Fin r → Fin n → F),
    Q.totalDegree ≤ D ∧
    P = MvPolynomial.bind₁ (fun k => ∑ j : Fin n, MvPolynomial.C (L k j) * MvPolynomial.X j) Q

/-- **Column-Spanning Subset Lemma (`exists_column_spanning_subset`):**
For any field `F` and any `r × n` matrix `L : Fin r → Fin n → F`, there exists a subset
`I : Finset (Fin n)` of cardinality `≤ r` such that every linear image `L x ∈ F^r` is attained
by some vector `x' : Fin n → F` supported strictly inside `I` (`∀ j ∉ I, x' j = 0`). Proved by
elementary Gaussian row elimination on `r`. -/
theorem exists_column_spanning_subset {F : Type} [Field F] {n : Nat} :
    ∀ (r : Nat) (L : Fin r → Fin n → F),
      ∃ I : Finset (Fin n), I.card ≤ r ∧
        ∀ x : Fin n → F, ∃ x' : Fin n → F,
          (∀ j : Fin n, j ∉ I → x' j = 0) ∧
          (∀ k : Fin r, ∑ j : Fin n, L k j * x' j = ∑ j : Fin n, L k j * x j)
  | 0, _ => ⟨∅, by simp, fun _ => ⟨fun _ => 0, fun _ _ => rfl, fun k => Fin.elim0 k⟩⟩
  | r + 1, L => by
      classical
      by_cases hrow0 : ∀ j : Fin n, L 0 j = 0
      · obtain ⟨I, hIcard, hIspan⟩ := exists_column_spanning_subset r (fun k => L k.succ)
        refine ⟨I, Nat.le_succ_of_le hIcard, fun x => ?_⟩
        obtain ⟨x', hsupp, hmatch⟩ := hIspan x
        refine ⟨x', hsupp, fun k => ?_⟩
        refine Fin.cases ?_ (fun k' => hmatch k') k
        simp [hrow0]
      · push Not at hrow0
        obtain ⟨j₀, hj₀⟩ := hrow0
        let L' : Fin r → Fin n → F := fun k j => L k.succ j - (L k.succ j₀ / L 0 j₀) * L 0 j
        obtain ⟨I', hI'card, hI'span⟩ := exists_column_spanning_subset r L'
        let I := insert j₀ I'
        have hIcard : I.card ≤ r + 1 := by
          calc I.card ≤ I'.card + 1 := Finset.card_insert_le j₀ I'
            _ ≤ r + 1 := Nat.add_le_add_right hI'card 1
        refine ⟨I, hIcard, fun x => ?_⟩
        obtain ⟨y, hy_supp, hy_match⟩ := hI'span x
        let δ : F := ((∑ t : Fin n, L 0 t * x t) - (∑ t : Fin n, L 0 t * y t)) / L 0 j₀
        let x' : Fin n → F := fun j => y j + if j = j₀ then δ else 0
        refine ⟨x', ?_, ?_⟩
        · intro j hj
          have hjne : j ≠ j₀ := fun h => hj (h ▸ Finset.mem_insert_self j₀ I')
          have hjI' : j ∉ I' := fun h => hj (Finset.mem_insert_of_mem h)
          simp [x', hjne, hy_supp j hjI']
        · intro k
          have hrow0_eq : ∑ j : Fin n, L 0 j * x' j = ∑ j : Fin n, L 0 j * x j := by
            have hexp : ∀ j : Fin n, L 0 j * x' j =
                L 0 j * y j + if j = j₀ then L 0 j₀ * δ else 0 := fun j => by
              dsimp only [x']
              split_ifs with h
              · subst h; ring
              · ring
            simp_rw [hexp]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            dsimp only [δ]
            rw [mul_div_cancel₀ _ hj₀]
            ring
          refine Fin.cases hrow0_eq (fun k' => ?_) k
          have hL'j₀ : L' k' j₀ = 0 := by
            dsimp only [L']
            rw [div_mul_cancel₀ _ hj₀, sub_self]
          have hL'_eq : ∑ j : Fin n, L' k' j * x' j = ∑ j : Fin n, L' k' j * x j := by
            have hstep : ∑ j : Fin n, L' k' j * x' j = ∑ j : Fin n, L' k' j * y j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp only [x']
              split_ifs with h
              · subst h; rw [hL'j₀]; ring
              · ring
            exact hstep.trans (hy_match k')
          have hdecomp : ∀ v : Fin n → F,
              ∑ j : Fin n, L k'.succ j * v j =
                (∑ j : Fin n, L' k' j * v j) +
                  (L k'.succ j₀ / L 0 j₀) * (∑ j : Fin n, L 0 j * v j) := fun v => by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [L']; ring
          rw [hdecomp x', hdecomp x, hL'_eq, hrow0_eq]

/-- **Deterministic Black-Box `r`-Sparse Grid Hitting Set (`sparseGridHittingSet`):**
The set of all points `x : Fin n → F` supported on at most `min r n` coordinates taking values in
the finite grid `S ⊆ F` (and `0` outside the support). Cardinality is at most
`Nat.choose n (min r n) * S.card ^ (min r n) ≤ (n + 1)^r * S.card^r` (polynomial in `n` and `|S|`
for every constant rank `r = O(1)`). -/
noncomputable def sparseGridHittingSet {F : Type} [DecidableEq F] [Zero F]
    (n r : Nat) (S : Finset F) : Finset (Fin n → F) :=
  ((Finset.univ : Finset (Fin n)).powersetCard (min r n)).biUnion fun J =>
    Fintype.piFinset fun j : Fin n => if j ∈ J then S else ({0} : Finset F)

/-- Cardinality upper bound on `sparseGridHittingSet n r S`:
`≤ Nat.choose n (min r n) * S.card ^ (min r n) ≤ (n + 1)^r * S.card^r` (for `1 ≤ S.card`). -/
theorem sparseGridHittingSet_card_le {F : Type} [DecidableEq F] [Zero F]
    (n r : Nat) (S : Finset F) (hS : 1 ≤ S.card) :
    (sparseGridHittingSet n r S).card ≤ Nat.choose n (min r n) * S.card ^ (min r n) ∧
    (sparseGridHittingSet n r S).card ≤ (n + 1) ^ r * S.card ^ r := by
  have h1 : (sparseGridHittingSet n r S).card ≤ Nat.choose n (min r n) * S.card ^ (min r n) := by
    calc (sparseGridHittingSet n r S).card
        ≤ ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (min r n),
            (Fintype.piFinset fun j : Fin n => if j ∈ J then S else ({0} : Finset F)).card :=
          Finset.card_biUnion_le
      _ = ∑ _J ∈ (Finset.univ : Finset (Fin n)).powersetCard (min r n), S.card ^ (min r n) := by
          refine Finset.sum_congr rfl fun J hJ => ?_
          rw [Fintype.card_piFinset]
          have hJcard : J.card = min r n := (Finset.mem_powersetCard.mp hJ).2
          have hprod : (∏ j : Fin n, (if j ∈ J then S else ({0} : Finset F)).card) =
              ∏ j : Fin n, if j ∈ J then S.card else 1 := by
            refine Finset.prod_congr rfl fun j _ => ?_
            split_ifs <;> simp
          rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          have hfilt : (Finset.univ.filter fun j : Fin n => j ∈ J) = J := by ext j; simp
          rw [hfilt, hJcard]
      _ = ((Finset.univ : Finset (Fin n)).powersetCard (min r n)).card * S.card ^ (min r n) := by
          simp
      _ = Nat.choose n (min r n) * S.card ^ (min r n) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hchoose : Nat.choose n (min r n) ≤ (n + 1) ^ r := by
    have hle1 : Nat.choose n (min r n) ≤ n ^ (min r n) := by
      have hdesc := Nat.descFactorial_le_pow n (min r n)
      have hfac := Nat.descFactorial_eq_factorial_mul_choose n (min r n)
      have hpos : 1 ≤ (min r n).factorial := Nat.factorial_pos _
      calc Nat.choose n (min r n)
          = 1 * Nat.choose n (min r n) := (Nat.one_mul _).symm
        _ ≤ (min r n).factorial * Nat.choose n (min r n) := Nat.mul_le_mul_right _ hpos
        _ = n.descFactorial (min r n) := hfac.symm
        _ ≤ n ^ (min r n) := hdesc
    calc Nat.choose n (min r n)
        ≤ n ^ (min r n) := hle1
      _ ≤ (n + 1) ^ (min r n) := Nat.pow_le_pow_left (Nat.le_succ n) _
      _ ≤ (n + 1) ^ r := Nat.pow_le_pow_right (Nat.succ_pos n) (min_le_left r n)
  have hSpow : S.card ^ (min r n) ≤ S.card ^ r :=
    Nat.pow_le_pow_right hS (min_le_left r n)
  exact ⟨h1, le_trans h1 (Nat.mul_le_mul hchoose hSpow)⟩

/-- Helper: every subset `I : Finset (Fin n)` with `I.card ≤ r` extends to a subset `J ⊇ I` of
exact cardinality `min r n`. -/
private theorem exists_superset_card_min {n r : Nat} (I : Finset (Fin n)) (hI : I.card ≤ r) :
    ∃ J : Finset (Fin n), I ⊆ J ∧ J.card = min r n := by
  have hle : I.card ≤ min r n := le_min hI (le_trans (Finset.card_le_univ I) (by simp))
  have hdiff : min r n - I.card ≤ (Finset.univ \ I).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    have hmn : min r n ≤ n := min_le_right r n
    omega
  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨I ∪ K, Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint I K := by
    rw [Finset.disjoint_left]
    intro a haI haK
    exact (Finset.mem_sdiff.mp (hKsub haK)).2 haI
  rw [Finset.card_union_of_disjoint hdisj, hKcard]
  omega

/-- Helper: any nonzero multivariate polynomial `P : MvPolynomial (Fin n) F` over a domain `F` has
a nonzero evaluation on every grid `S^n` with `P.totalDegree < S.card` (direct corollary of live
multivariate Schwartz–Zippel `PNP.PITDerandomizationBarrierAtlas.pit_randomized_and_nonuniform_synthesis.1`). -/
theorem exists_nonzero_on_grid_of_sz {F : Type} [CommRing F] [IsDomain F] [DecidableEq F]
    {n : Nat} (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) (S : Finset F)
    (hS : P.totalDegree < S.card) :
    ∃ x : Fin n → F, (∀ j : Fin n, x j ∈ S) ∧ MvPolynomial.eval x P ≠ 0 := by
  have hSpos : 0 < S.card := Nat.lt_of_le_of_lt (Nat.zero_le _) hS
  have hsz := pit_randomized_and_nonuniform_synthesis.1 n P S hP hSpos
  have hlt : (gridZeros P S).card < (gridPoints n S).card := by
    have hgp : (gridPoints n S).card = S.card ^ n := by
      simp [gridPoints, Fintype.card_piFinset]
    rw [hgp]
    cases n with
    | zero =>
        have hP0 : P.totalDegree = 0 := by
          apply Nat.eq_zero_of_le_zero
          rw [MvPolynomial.totalDegree]
          refine Finset.sup_le fun s _ => ?_
          rw [show s = 0 from Finsupp.ext fun j => Fin.elim0 j]
          simp
        rw [hP0, zero_mul] at hsz
        have : (0 : Nat) < 1 := by decide
        simpa using Nat.lt_of_le_of_lt hsz this
    | succ n' =>
        calc (gridZeros P S).card
            ≤ P.totalDegree * S.card ^ n' := by simpa using hsz
          _ < S.card * S.card ^ n' := Nat.mul_lt_mul_of_pos_right hS (Nat.pow_pos hSpos)
          _ = S.card ^ (n' + 1) := (pow_succ' S.card n').symm
  have hsub : gridZeros P S ⊆ gridPoints n S := Finset.filter_subset _ _
  have hne : (gridPoints n S \ gridZeros P S).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hsub]; omega)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hx_gp, hx_nz⟩ := Finset.mem_sdiff.mp hx
  have hxS : ∀ j : Fin n, x j ∈ S := by
    simpa [gridPoints, Fintype.mem_piFinset] using hx_gp
  have heval_ne : MvPolynomial.eval x P ≠ 0 := by
    intro h0
    exact hx_nz (Finset.mem_filter.mpr ⟨hx_gp, h0⟩)
  exact ⟨x, hxS, heval_ne⟩

/-- Helper: evaluating `MvPolynomial.bind₁ f P` at `x` equals evaluating `P` at `j ↦ eval x (f j)`. -/
private theorem eval_bind₁_eq {F : Type} [CommRing F] {n k : Nat}
    (f : Fin n → MvPolynomial (Fin k) F) (x : Fin k → F) (P : MvPolynomial (Fin n) F) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval x (f j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp => simp [map_mul, hp]

/-- Helper: total degree of `MvPolynomial.bind₁ f P` when every `f j` has total degree `≤ 1` is
bounded by `P.totalDegree`. -/
private theorem totalDegree_bind₁_var_or_zero {F : Type} [CommRing F] {n k : Nat}
    (f : Fin n → MvPolynomial (Fin k) F) (hf : ∀ j : Fin n, (f j).totalDegree ≤ 1)
    (P : MvPolynomial (Fin n) F) :
    (MvPolynomial.bind₁ f P).totalDegree ≤ P.totalDegree := by
  have has_sum : P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) := P.as_sum
  conv_lhs => rw [has_sum]
  rw [map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum P.support _) ?_
  refine Finset.sup_le fun s hs => ?_
  have hmon : MvPolynomial.bind₁ f (MvPolynomial.monomial s (P.coeff s)) =
      MvPolynomial.C (P.coeff s) * ∏ j ∈ s.support, (f j) ^ (s j) := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, MvPolynomial.bind₁_X_right]
  rw [hmon]
  have h1 : (MvPolynomial.C (P.coeff s) * ∏ j ∈ s.support, (f j) ^ (s j)).totalDegree ≤
      (∏ j ∈ s.support, (f j) ^ (s j)).totalDegree := by
    calc (MvPolynomial.C (P.coeff s) * ∏ j ∈ s.support, (f j) ^ (s j)).totalDegree
        ≤ (MvPolynomial.C (P.coeff s)).totalDegree +
            (∏ j ∈ s.support, (f j) ^ (s j)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = (∏ j ∈ s.support, (f j) ^ (s j)).totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
  have h2 : (∏ j ∈ s.support, (f j) ^ (s j)).totalDegree ≤ s.sum (fun _ e => e) := by
    calc (∏ j ∈ s.support, (f j) ^ (s j)).totalDegree
        ≤ ∑ j ∈ s.support, ((f j) ^ (s j)).totalDegree :=
          MvPolynomial.totalDegree_finsetProd s.support _
      _ ≤ ∑ j ∈ s.support, s j * (f j).totalDegree :=
          Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow (f j) (s j)
      _ ≤ ∑ j ∈ s.support, s j * 1 :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left (s j) (hf j)
      _ = s.sum (fun _ e => e) := by simp [Finsupp.sum]
  exact le_trans (le_trans h1 h2)
    (Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hs)

/-- **Deterministic Black-Box `PIT` for Bounded Linear-Rank Polynomials over `CharZero`
(`peleg_shpilka_bounded_rank_blackbox_pit`, `doi:10.1145/3406325.3451013`):**
Over ANY characteristic-`0` field `F`, for ANY nonzero polynomial `P : MvPolynomial (Fin n) F`
satisfying `HasLinearRankBound P r D` and ANY finite grid `S : Finset F` with `0 ∈ S` and
`D < S.card`, the deterministic black-box hitting set `sparseGridHittingSet n r S` of size
`≤ (n + 1)^r * S.card^r` contains a witness `x ∈ sparseGridHittingSet n r S` with
`MvPolynomial.eval x P ≠ 0`. Wired directly to live multivariate Schwartz–Zippel in
`PNP.PITDerandomizationBarrierAtlas`. -/
theorem peleg_shpilka_bounded_rank_blackbox_pit {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n r D : Nat} (P : MvPolynomial (Fin n) F) (hrank : HasLinearRankBound P r D)
    (hP : P ≠ 0) (S : Finset F) (h0S : (0 : F) ∈ S) (hS : D < S.card) :
    (sparseGridHittingSet n r S).card ≤ (n + 1) ^ r * S.card ^ r ∧
    ∃ x ∈ sparseGridHittingSet n r S, MvPolynomial.eval x P ≠ 0 := by
  classical
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  refine ⟨(sparseGridHittingSet_card_le n r S hSpos).2, ?_⟩
  obtain ⟨Q, L, hQdeg, hPeq⟩ := hrank
  -- Step 1: Total degree of `P` is at most `D`, since each linear form `∑ L k j * X j` has deg ≤ 1.
  have hLdeg : ∀ k : Fin r, (∑ j : Fin n, MvPolynomial.C (L k j) * MvPolynomial.X j).totalDegree ≤ 1 := by
    intro k
    refine le_trans (MvPolynomial.totalDegree_finsetSum Finset.univ _) ?_
    refine Finset.sup_le fun j _ => ?_
    have hX1 : (MvPolynomial.X j : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]
      refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single j 1) (1 : F)) ?_
      simp
    calc (MvPolynomial.C (L k j) * MvPolynomial.X j).totalDegree
        ≤ (MvPolynomial.C (L k j)).totalDegree +
            (MvPolynomial.X j : MvPolynomial (Fin n) F).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by rw [MvPolynomial.totalDegree_C]; exact Nat.add_le_add_left hX1 0
      _ = 1 := rfl
  have hPdeg : P.totalDegree ≤ D := by
    rw [hPeq]
    exact le_trans (totalDegree_bind₁_var_or_zero _ hLdeg Q) hQdeg
  -- Step 2: By Schwartz–Zippel on `S^n`, `P` has a nonzero evaluation point `x₀ : Fin n → F`.
  obtain ⟨x₀, _, hx₀_ne⟩ := exists_nonzero_on_grid_of_sz P hP S (Nat.lt_of_le_of_lt hPdeg hS)
  -- Step 3: Extract a column-spanning subset `I ⊆ Fin n` of size `≤ r` and pad to `J` of size `min r n`.
  obtain ⟨I, hIcard, hIspan⟩ := exists_column_spanning_subset r L
  obtain ⟨x₁, hx₁_supp, hx₁_match⟩ := hIspan x₀
  have hx₁_ne : MvPolynomial.eval x₁ P ≠ 0 := by
    have heq : MvPolynomial.eval x₁ P = MvPolynomial.eval x₀ P := by
      rw [hPeq, eval_bind₁_eq, eval_bind₁_eq]
      have harg :
          (fun k => MvPolynomial.eval x₁ (∑ j : Fin n, MvPolynomial.C (L k j) * MvPolynomial.X j)) =
            (fun k => MvPolynomial.eval x₀ (∑ j : Fin n, MvPolynomial.C (L k j) * MvPolynomial.X j)) := by
        funext k
        simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        exact hx₁_match k
      rw [harg]
    rwa [heq]
  obtain ⟨J, hIJ, hJcard⟩ := exists_superset_card_min I hIcard
  -- Step 4: Enumerate `J` via `e : Fin (min r n) ≃ J` and restrict `P` to `P_J` in `min r n` variables.
  let e : Fin (min r n) ≃ {j : Fin n // j ∈ J} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJcard])).symm
  let restrMap : Fin n → MvPolynomial (Fin (min r n)) F := fun j =>
    if hj : j ∈ J then MvPolynomial.X (e.symm ⟨j, hj⟩) else 0
  let P_J : MvPolynomial (Fin (min r n)) F := MvPolynomial.bind₁ restrMap P
  have hrestr_deg : ∀ j : Fin n, (restrMap j).totalDegree ≤ 1 := by
    intro j
    dsimp only [restrMap]
    split_ifs with hj
    · rw [MvPolynomial.X]
      refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single _ 1) (1 : F)) ?_
      simp
    · simp
  have hPJ_deg : P_J.totalDegree ≤ D :=
    le_trans (totalDegree_bind₁_var_or_zero restrMap hrestr_deg P) hPdeg
  have hPJ_eval : ∀ u : Fin (min r n) → F,
      MvPolynomial.eval u P_J =
        MvPolynomial.eval (fun j : Fin n => if hj : j ∈ J then u (e.symm ⟨j, hj⟩) else 0) P := by
    intro u
    dsimp only [P_J]
    rw [eval_bind₁_eq]
    have harg : (fun j : Fin n => MvPolynomial.eval u (restrMap j)) =
        (fun j : Fin n => if hj : j ∈ J then u (e.symm ⟨j, hj⟩) else 0) := by
      funext j
      dsimp only [restrMap]
      split_ifs <;> simp
    rw [harg]
  have hPJ_ne : P_J ≠ 0 := by
    intro h0
    have hlift : (fun j : Fin n => if hj : j ∈ J then x₁ (e (e.symm ⟨j, hj⟩)).1 else 0) = x₁ := by
      funext j
      by_cases hj : j ∈ J
      · simp [hj]
      · have hjI : j ∉ I := fun h => hj (hIJ h)
        simp [hj, hx₁_supp j hjI]
    have hval := hPJ_eval (fun a => x₁ (e a).1)
    rw [h0, map_zero, hlift] at hval
    exact hx₁_ne hval.symm
  -- Step 5: Apply live multivariate Schwartz–Zippel to `P_J` on `S^(min r n)`!
  obtain ⟨u, huS, hu_ne⟩ := exists_nonzero_on_grid_of_sz P_J hPJ_ne S (Nat.lt_of_le_of_lt hPJ_deg hS)
  let xStar : Fin n → F := fun j => if hj : j ∈ J then u (e.symm ⟨j, hj⟩) else 0
  refine ⟨xStar, ?_, ?_⟩
  · refine Finset.mem_biUnion.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJcard⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro j
    dsimp only [xStar]
    split_ifs with hj
    · exact huS _
    · exact Finset.mem_singleton_self 0
  · rw [← hPJ_eval u]
    exact hu_ne

/-- **Deterministic Black-Box `PIT` for Bounded-Rank Depth-4 `Σ^{[3]}ΠΣΠ^{[2]}` Circuits
(`peleg_shpilka_depth4_sigma3_pit`, `doi:10.1145/3406325.3451013`):**
For any characteristic-`0` field `F` and any `Depth4Sigma3PiSigmaPi2 F n` circuit `C` of product
fan-in `≤ s` obeying a rank bound `r` (`HasLinearRankBound C.toMvPoly r (2 * s)`, as implied by
Peleg–Shpilka's `O(1)` Quadratic Sylvester–Gallai bound), testing `C.toMvPoly = 0` reduces
deterministically and black-box to evaluating `C` on `sparseGridHittingSet n r S` (`|S| = 2 s + 1`),
of cardinality `≤ ((n + 1) * (2 * s + 1))^r`. -/
theorem peleg_shpilka_depth4_sigma3_pit {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n r s : Nat} (C : Depth4Sigma3PiSigmaPi2 F n)
    (hrank : HasLinearRankBound C.toMvPoly r (2 * s)) :
    let S : Finset F := (Finset.range (2 * s + 1)).image (Nat.cast : Nat → F)
    (sparseGridHittingSet n r S).card ≤ (n + 1) ^ r * (2 * s + 1) ^ r ∧
    (C.toMvPoly = 0 ↔ ∀ x ∈ sparseGridHittingSet n r S, MvPolynomial.eval x C.toMvPoly = 0) := by
  intro S
  have hScard : S.card = 2 * s + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have h0S : (0 : F) ∈ S :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), Nat.cast_zero⟩
  have hSpos : 1 ≤ S.card := by omega
  refine ⟨?_, ?_⟩
  · have h := (sparseGridHittingSet_card_le n r S hSpos).2
    rwa [hScard] at h
  · constructor
    · intro h0 x _; rw [h0, map_zero]
    · intro hall
      by_contra hne
      obtain ⟨_, x, hx, hxne⟩ :=
        peleg_shpilka_bounded_rank_blackbox_pit C.toMvPoly hrank hne S h0S (by omega)
      exact hxne (hall x hx)

/-! ## Section 2: Bridges to All Five Live Complexity-Barrier Modules -/

/-- **Bridge 1 (`BBR94Mod6DegreeUpperBound` + `MatchingVectorBBR94CodesCore`):**
Wires the `O(√n)` weak polynomial representation of `OR_n` modulo `6` and strict prime-power vs.
mod-`6` degree separation directly to our `ZMod 6` `4`-query MV-LDC over `𝔽_7` (evaluation table
`[5, 0, 6, 0, 0, 5]`), Efremenko's `m = 511 = 7 · 73` `3`-query MV-LDC over `𝔽_{512}`, and
super-polynomial dimension escape `zmod6_mv_beats_every_poly_of_dim`. -/
theorem bridge1_bbr94_mod6_mv_escape :
    (∀ n : Nat, WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
      (bbr94Mod6Poly n).degree ≤ 3 * Nat.sqrt n) ∧
    (∀ {p k : Nat} [Fact p.Prime], 1 ≤ k → ∀ C : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
      WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
      ∀ P : ZModMLPoly (p ^ k) n, WeakRepMod (p ^ k) n (orFin n) P →
        C * (bbr94Mod6Poly n).degree < P.degree) ∧
    (f7DecodePoly6.support.card = 4 ∧
      (List.finRange 6).map (fun s : Fin 6 => f7DecodePoly6.evalAt (s.val : ZMod 6)) =
        [(5 : ZMod 7), 0, 6, 0, 0, 5]) ∧
    (efremenko511DecodePoly.support.card = 3 ∧
      ∀ h x i z, mvDecodeAt (bbr94Mod511MVFamily h) efremenko511DecodePoly
        (mvEncode (bbr94Mod511MVFamily h) gf512Alpha x) i z = x i) ∧
    (∀ c : Nat, ∃ h₀ : Nat, ∀ h ≥ h₀, (mvDimMod6 h + 1) ^ c < 2 ^ h) :=
  ⟨bbr94_weakRep_or_mod6_sqrt_deg,
   fun hk C => primePow_vs_mod6_strict_degree_separation hk C,
   bbr94_mv_composite_vs_prime_synthesis.1,
   bbr94_mv_composite_vs_prime_synthesis.2.1,
   zmod6_mv_beats_every_poly_of_dim⟩

/-- **Bridge 2 (`CompositeModulusPolynomialCore` + `MatchingVectorBBR94CodesCore`):**
Pairs the exact prime and prime-power polynomial-degree walls (`StrongRepMod` degree `= n`,
`WeakRepMod p` degree `≥ ⌈n/(p-1)⌉`, `WeakRepMod (p^k)` degree `≥ n/(p^k - 1)`) with the
polynomial upper bound `k ≤ (D + 1)^{|S|}` on every prime-modulus Matching-Vector family
(`prime_mv_family_poly_upper_bound`), contrasting prime rigidity against composite `ZMod 6` escape. -/
theorem bridge2_composite_modulus_prime_rigidity :
    ((∀ (m n : Nat), 2 ≤ m → ∀ P : ZModMLPoly m n,
        StrongRepMod m n (orFin n) P → P.degree = n) ∧
      (∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ (n : Nat) (P : ZModMLPoly (p ^ k) n),
        WeakRepMod (p ^ k) n (orFin n) P → n ≤ (p ^ k - 1) * P.degree)) ∧
    (∀ {p D k : Nat} [Fact p.Prime] {S : Finset (ZMod p)},
      MVFamily p D k S → k ≤ (D + 1) ^ S.card) ∧
    (∀ c : Nat, ∃ h₀ : Nat, ∀ h ≥ h₀, (mvDimMod6 h + 1) ^ c < 2 ^ h) :=
  ⟨⟨prime_and_primePow_or_degree_walls.1, prime_and_primePow_or_degree_walls.2.2.2⟩,
   fun MV => prime_mv_family_poly_upper_bound MV,
   zmod6_mv_beats_every_poly_of_dim⟩

/-- **Bridge 3 (`PITDerandomizationBarrierAtlas` + Bounded-Rank Depth-4 `Σ^{[3]}ΠΣΠ^{[2]}` `PIT`):**
Combines our deterministic black-box hitting set for bounded-rank `Σ^{[3]}ΠΣΠ^{[2]}` circuits
over `CharZero` with the full `PIT` derandomization barrier (Schwartz–Zippel, Adleman non-uniform
HSGs, Algebraic NW HSG ↔ Circuit Lower Bounds, Valiant Permanent `VNP`, and the Kabanets–
Impagliazzo Dichotomy `InBM_P circuitPITLang → NEXP ⊄ P/poly ∨ Perm ∉ VP`). This explicitly marks
the scope wall separating constant-rank `Σ^{[3]}ΠΣΠ^{[2]}` `PIT` from general `PIT ∈ P`. -/
theorem bridge3_pit_derandomization_and_ki_scope :
    (∀ {F : Type} [Field F] [CharZero F] [DecidableEq F] {n r s : Nat}
        (C : Depth4Sigma3PiSigmaPi2 F n),
        HasLinearRankBound C.toMvPoly r (2 * s) →
        let S : Finset F := (Finset.range (2 * s + 1)).image (Nat.cast : Nat → F)
        (sparseGridHittingSet n r S).card ≤ (n + 1) ^ r * (2 * s + 1) ^ r ∧
        (C.toMvPoly = 0 ↔
          ∀ x ∈ sparseGridHittingSet n r S, MvPolynomial.eval x C.toMvPoly = 0)) ∧
    (∀ {R : Type} [CommRing R] [IsDomain R] [DecidableEq R] (n : Nat)
        (P : MvPolynomial (Fin n) R) (S : Finset R),
        P ≠ 0 → 0 < S.card → (gridZeros P S).card ≤ P.totalDegree * S.card ^ (n - 1)) ∧
    (PNP.ClockedAlternationCore.InBM_P
        PNP.SchwartzZippelPIT.circuitPITLang →
      ((∃ L : List Bool → Bool,
          PNP.WilliamsBinaryInstantiation.InBM_NEXP L ∧
          ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
        ¬ PNP.SchwartzZippelPIT.InBitBoundedVP
            (PNP.IdealProofSystem.permanentFamily ℤ))) :=
  ⟨fun C hrank => peleg_shpilka_depth4_sigma3_pit C hrank,
   pit_randomized_and_nonuniform_synthesis.1,
   fun hpit => (pit_derandomization_barrier_atlas.2.2.2.2.2 hpit).1⟩

/-- **Bridge 4 (`NaturalProofsBarrier` + `AC⁰[6]` / `BBR94` Obstruction):**
Unites the Razborov–Rudich Natural Proofs barrier (`razborov_rudich_natural_proofs_barrier`),
anti-large usefulness (`firstHardTable_useful_yet_anti_large`), and non-extensional white-box
compilation (`compileTableauWord_non_extensional`) with the `ZMod 6` Smolensky obstruction
witnesses (`zmod6_smolensky_obstruction_witnesses`: zero divisors `2 * 3 = 0`, Fermat failure,
and `bbr94Mod6Poly` sublinear weak degree `< n` for all `n ≥ 10`). -/
theorem bridge4_natural_proofs_and_ac06_barriers :
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : List Bool) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) ∧
    (((2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0) ∧
      ((2 : ZMod 6) ^ 5 ≠ 1 ∧ (3 : ZMod 6) ^ 5 ≠ 1) ∧
      (∀ n ≥ 10, WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
        (bbr94Mod6Poly n).degree < n ∧
        ∀ P : ZModMLPoly 6 n, StrongRepMod 6 n (orFin n) P → P.degree = n)) := by
  obtain ⟨p₁, p₂, heq, _, hne⟩ := compileTableauWord_non_extensional
  exact ⟨fun F hF P => razborov_rudich_natural_proofs_barrier F hF P,
    fun S hS => let h := firstHardTable_useful_yet_anti_large S hS; ⟨h.1, h.2.1⟩,
    ⟨p₁, p₂, heq, hne⟩,
    zmod6_smolensky_obstruction_witnesses⟩

/-- **Bridge 5 (`GrandBarrierSynthesis` — Peano Consistency Strictly Isolated Here):**
Bridges the full four-barrier synthesis (`four_barrier_and_escape_route_synthesis`, requiring
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`) together with the choice-free
unconditional constructive separations (`unconditional_constructive_separations_choice_free`). -/
theorem bridge5_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  ⟨unconditional_constructive_separations_choice_free.2.1,
   ⟨four_barrier_and_escape_route_synthesis.1.1.1,
    four_barrier_and_escape_route_synthesis.1.1.2.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.2.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.1⟩,
   four_barrier_and_escape_route_synthesis.2.2.2.1⟩

/-! ## Section 3: Sharpness Contrasts & Concrete `decide` Witness Suite -/

/-- Concrete `decide`-verified Fano plane (`d = 3`, `m = 7`) ordinary-line-free configuration in
`(ZMod 2)^3`: every pair of distinct nonzero vectors has a third collinear sum vector. -/
theorem witness_fano_char2_ordinary_line_free :
    (∀ i : Fin 7, allNonzeroZMod2Vec 3 i ≠ 0) ∧
    (∀ i j : Fin 7, i ≠ j →
      ∃ k : Fin 7, k ≠ i ∧ k ≠ j ∧
        allNonzeroZMod2Vec 3 k = allNonzeroZMod2Vec 3 i + allNonzeroZMod2Vec 3 j) := by
  decide

/-- Concrete depth-4 `Σ^{[3]}ΠΣΠ^{[2]}` quadratic-factor identity in `4` variables over any
commutative ring `R`:
`(x₀² - x₁²)(x₂² - x₃²) + (x₀² - x₂²)(x₃² - x₁²) + (x₀² - x₃²)(x₁² - x₂²) = 0`. -/
noncomputable def pluckerQuadCircuit (R : Type) [CommRing R] : Depth4Sigma3PiSigmaPi2 R 4 where
  T₁ := [MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2,
         MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2]
  T₂ := [MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ^ 2,
         MvPolynomial.X 3 ^ 2 - MvPolynomial.X 1 ^ 2]
  T₃ := [MvPolynomial.X 0 ^ 2 - MvPolynomial.X 3 ^ 2,
         MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2]
  quad₁ := by
    intro q hq
    have hX2 : ∀ i : Fin 4, (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 4) R).totalDegree ≤ 2 := by
      intro i
      have hX1 : (MvPolynomial.X i : MvPolynomial (Fin 4) R).totalDegree ≤ 1 := by
        rw [MvPolynomial.X]
        refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)) ?_
        simp
      calc (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 4) R).totalDegree
          ≤ 2 * (MvPolynomial.X i : MvPolynomial (Fin 4) R).totalDegree :=
            MvPolynomial.totalDegree_pow _ 2
        _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hX1
        _ = 2 := rfl
    have hdiff : ∀ i j : Fin 4,
        (MvPolynomial.X i ^ 2 - MvPolynomial.X j ^ 2 : MvPolynomial (Fin 4) R).totalDegree ≤ 2 := by
      intro i j
      rw [sub_eq_add_neg]
      have h1 := MvPolynomial.totalDegree_add (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 4) R)
        (-MvPolynomial.X j ^ 2)
      rw [MvPolynomial.totalDegree_neg] at h1
      have hi := hX2 i; have hj := hX2 j; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact hdiff _ _
  quad₂ := by
    intro q hq
    have hX2 : ∀ i : Fin 4, (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 4) R).totalDegree ≤ 2 := by
      intro i
      have hX1 : (MvPolynomial.X i : MvPolynomial (Fin 4) R).totalDegree ≤ 1 := by
        rw [MvPolynomial.X]
        refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)) ?_
        simp
      calc (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 4) R).totalDegree
          ≤ 2 * (MvPolynomial.X i : MvPolynomial (Fin 4) R).totalDegree :=
            MvPolynomial.totalDegree_pow _ 2
        _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hX1
        _ = 2 := rfl
    have hdiff : ∀ i j : Fin 4,
        (MvPolynomial.X i ^ 2 - MvPolynomial.X j ^ 2 : MvPolynomial (Fin 4) R).totalDegree ≤ 2 := by
      intro i j
      rw [sub_eq_add_neg]
      have h1 := MvPolynomial.totalDegree_add (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 4) R)
        (-MvPolynomial.X j ^ 2)
      rw [MvPolynomial.totalDegree_neg] at h1
      have hi := hX2 i; have hj := hX2 j; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact hdiff _ _
  quad₃ := by
    intro q hq
    have hX2 : ∀ i : Fin 4, (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 4) R).totalDegree ≤ 2 := by
      intro i
      have hX1 : (MvPolynomial.X i : MvPolynomial (Fin 4) R).totalDegree ≤ 1 := by
        rw [MvPolynomial.X]
        refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)) ?_
        simp
      calc (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 4) R).totalDegree
          ≤ 2 * (MvPolynomial.X i : MvPolynomial (Fin 4) R).totalDegree :=
            MvPolynomial.totalDegree_pow _ 2
        _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hX1
        _ = 2 := rfl
    have hdiff : ∀ i j : Fin 4,
        (MvPolynomial.X i ^ 2 - MvPolynomial.X j ^ 2 : MvPolynomial (Fin 4) R).totalDegree ≤ 2 := by
      intro i j
      rw [sub_eq_add_neg]
      have h1 := MvPolynomial.totalDegree_add (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 4) R)
        (-MvPolynomial.X j ^ 2)
      rw [MvPolynomial.totalDegree_neg] at h1
      have hi := hX2 i; have hj := hX2 j; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact hdiff _ _

/-- Concrete algebraic + `decide` witness for `pluckerQuadCircuit`: identically zero over `ℚ` (and
every commutative ring), satisfies `IsQuadSGClosed (pluckerQuadCircuit ℚ)`, and passes finite
`decide` verification of both the `Σ^{[3]}ΠΣΠ^{[2]}` zero identity and quadratic-SG incidence over
all `3^4 = 81` points of `(ZMod 3)^4`. -/
theorem witness_depth4_sigma3_quad_sg_identity :
    (pluckerQuadCircuit ℚ).toMvPoly = 0 ∧
    IsQuadSGClosed (pluckerQuadCircuit ℚ) ∧
    (∀ x : Fin 4 → ZMod 3,
      (x 0 ^ 2 - x 1 ^ 2) * (x 2 ^ 2 - x 3 ^ 2) +
        (x 0 ^ 2 - x 2 ^ 2) * (x 3 ^ 2 - x 1 ^ 2) +
        (x 0 ^ 2 - x 3 ^ 2) * (x 1 ^ 2 - x 2 ^ 2) = 0 ∧
      ((x 0 ^ 2 - x 1 ^ 2 = 0 ∧ x 0 ^ 2 - x 2 ^ 2 = 0) →
        (x 0 ^ 2 - x 3 ^ 2 = 0 ∨ x 1 ^ 2 - x 2 ^ 2 = 0))) := by
  have h0 : (pluckerQuadCircuit ℚ).toMvPoly = 0 := by
    dsimp only [pluckerQuadCircuit, Depth4Sigma3PiSigmaPi2.toMvPoly]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    ring
  refine ⟨h0, depth4_sigma3_zero_implies_quad_sg_incidence (pluckerQuadCircuit ℚ) h0, by decide⟩

/-- **Consolidated Concrete Witness Suite (`ldc_lcc_sg_pit_concrete_witness_suite`, `6` Verified Witnesses):**
Bundles concrete finite witnesses across all four modules:
1. Non-linear `2`-LDC strictly beyond `GF(2)`-linear codes (`witness_nonlinear_2ldc_strictly_stronger`);
2. `ZMod 6` `4`-query MV-LDC evaluation table `[5, 0, 6, 0, 0, 5]` over `𝔽_7` (`witness_zmod6_f7_eval_table`);
3. Efremenko `m = 511 = 7 · 73` `3`-sparse MV-LDC over `𝔽_{512}` (`witness_efremenko_511_3sparse`);
4. `K_4` rainbow `3`-cycle, Hadamard `RM(1, 3)` Design `3`-LCC, & level-`2` Kikuchi codeword lift;
5. Characteristic-`2` Fano plane ordinary-line-free configuration (`witness_fano_char2_ordinary_line_free`);
6. Depth-4 `Σ^{[3]}ΠΣΠ^{[2]}` Plücker-type quadratic-SG identity (`witness_depth4_sigma3_quad_sg_identity`). -/
theorem ldc_lcc_sg_pit_concrete_witness_suite :
    (¬ IsGF2LinearCode nonLinearHadamard3) ∧
    (f7DecodePoly6.support.card = 4 ∧
      (List.finRange 6).map (fun s : Fin 6 => f7DecodePoly6.evalAt (s.val : ZMod 6)) =
        [(5 : ZMod 7), 0, 6, 0, 0, 5]) ∧
    (7 * 73 = 511 ∧ gf512PowNat 2 511 = 1 ∧ (393 ^^^ 309 ^^^ 189) = 1) ∧
    (k4ProperColoring.adj 0 1 = some 0 ∧ k4ProperColoring.adj 1 2 = some 2 ∧
      k4ProperColoring.adj 2 0 = some 1) ∧
    (∀ i j : Fin 7, i ≠ j →
      ∃ k : Fin 7, k ≠ i ∧ k ≠ j ∧
        allNonzeroZMod2Vec 3 k = allNonzeroZMod2Vec 3 i + allNonzeroZMod2Vec 3 j) ∧
    ((pluckerQuadCircuit ℚ).toMvPoly = 0 ∧ IsQuadSGClosed (pluckerQuadCircuit ℚ)) :=
  ⟨witness_nonlinear_2ldc_strictly_stronger.2.1,
   ⟨witness_zmod6_f7_eval_table.1, witness_zmod6_f7_eval_table.2.1⟩,
   ⟨witness_efremenko_511_3sparse.1, witness_efremenko_511_3sparse.2.1.1,
    witness_efremenko_511_3sparse.2.2.1⟩,
   ⟨witness_k4_proper_coloring_rainbow_cycle.1, witness_k4_proper_coloring_rainbow_cycle.2.1,
    witness_k4_proper_coloring_rainbow_cycle.2.2.1⟩,
   witness_fano_char2_ordinary_line_free.2,
   ⟨witness_depth4_sigma3_quad_sg_identity.1, witness_depth4_sigma3_quad_sg_identity.2.1⟩⟩

/-- **Three-Way Sharpness Contrast (`three_way_ldc_lcc_sg_sharpness_contrasts`):**
Collects all three fundamental structural phase transitions side by side:
1. **`2`-LDC vs. `3`-LDC vs. `3`-LCC:** Non-linear `2`-LDCs require exponential length
   (`kdw_nonlinear_2ldc_two_pow_lb`), `3`-LDCs escape subexponentially via Efremenko `m = 511`
   MV codes (`efremenko_511_3query_mv_ldc_exact`), yet `3`-LCCs snap back to exponential length
   (`design_3lcc_exponential_lb_unconditional` & `ag24_3lcc_covering_radius_rainbow_lb`);
2. **Composite `ZMod 6` vs. Prime `ZMod p`:** `ZMod 6` MV families beat every polynomial of
   dimension `D` (`zmod6_mv_beats_every_poly_of_dim`), whereas every prime `ZMod p` MV family is
   polynomially bounded `k ≤ (D + 1)^{|S|}` (`prime_mv_family_poly_upper_bound`);
3. **Characteristic `2` vs. Characteristic `0` Sylvester–Gallai:** Ordinary-line-free configurations
   span arbitrarily large dimension `d ≥ 2` over `ZMod 2` (`char2_unbounded_dim_ordinary_line_free`),
   whereas Fano realizations are impossible over every characteristic-`0` field
   (`fano_impossible_over_charZero`), enabling bounded-rank black-box `Σ^{[3]}ΠΣΠ^{[2]}` `PIT`. -/
theorem three_way_ldc_lcc_sg_sharpness_contrasts :
    -- Contrast 1: 2-LDC exponential vs. 3-LDC subexponential escape vs. 3-LCC exponential wall
    ((∀ {n m : Nat}, 1 ≤ m → ∀ L : NonLinear2LDC n m, ∀ s : Nat,
        ((2 ^ s : Nat) : ℚ) ≤ L.eta ^ 2 * L.alpha ^ 2 * ((parityIndices L).card : ℚ) →
          2 ^ (2 ^ s) ≤ m) ∧
      (efremenko511DecodePoly.support.card = 3 ∧
        ∀ h x i z, mvDecodeAt (bbr94Mod511MVFamily h) efremenko511DecodePoly
          (mvEncode (bbr94Mod511MVFamily h) gf512Alpha x) i z = x i) ∧
      (∀ {n m : Nat}, 1 ≤ m → ∀ C : Design3LCC n m, 1 ≤ C.pairMinMatch →
        2 ^ (n - 1) ≤ (m + 1) ^ (3 * m * (Nat.log 2 m + 1) / C.pairMinMatch))) ∧
    -- Contrast 2: Composite ZMod 6 super-polynomial MV escape vs. Prime ZMod p polynomial wall
    ((∀ c : Nat, ∃ h₀ : Nat, ∀ h ≥ h₀, (mvDimMod6 h + 1) ^ c < 2 ^ h) ∧
      (∀ {p D k : Nat} [Fact p.Prime] {S : Finset (ZMod p)},
        MVFamily p D k S → k ≤ (D + 1) ^ S.card)) ∧
    -- Contrast 3: Char 2 unbounded-dim SG vs. Char 0 Fano impossibility
    ((∀ d : Nat, 2 ≤ d → IsOrdinaryLineFree (fullChar2SGConfig d)) ∧
      (∀ {F : Type} [Field F] [CharZero F] {d : Nat}, FanoRealization F d → False)) :=
  ⟨⟨fun hm L => (kdw_nonlinear_2ldc_two_pow_lb hm L).1,
    bbr94_mv_composite_vs_prime_synthesis.2.1,
    fun hm C hP => design_3lcc_exponential_lb_unconditional hm C hP⟩,
   ⟨zmod6_mv_beats_every_poly_of_dim, fun MV => prime_mv_family_poly_upper_bound MV⟩,
   ⟨fun d hd => (char2_unbounded_dim_ordinary_line_free d hd).1,
    fun R => fano_impossible_over_charZero R⟩⟩

/-! ## Section 4: Unified Capstone Atlas Theorems (Peano-Free & Peano-Isolated) -/

/-- **Unconditional Peano-Free LDC / LCC / Matching-Vector / Quadratic-SG `PIT` Atlas
(`quadratic_sg_ldc_lcc_pit_unconditional_atlas`):**
Synthesizes ALL four new modules together with Bridges 1–4 and choice-free unconditional
constructive separations (`unconditional_constructive_separations_choice_free`), using zero
consistency assumptions beyond Lean's standard kernel axioms. -/
theorem quadratic_sg_ldc_lcc_pit_unconditional_atlas :
    -- (1) Three-way sharpness contrasts (2-LDC vs. 3-LDC vs. 3-LCC, ZMod 6 vs. ZMod p, Char 2 vs. Char 0 SG)
    ((∀ {n m : Nat}, 1 ≤ m → ∀ L : NonLinear2LDC n m, ∀ s : Nat,
        ((2 ^ s : Nat) : ℚ) ≤ L.eta ^ 2 * L.alpha ^ 2 * ((parityIndices L).card : ℚ) →
          2 ^ (2 ^ s) ≤ m) ∧
      (∀ c : Nat, ∃ h₀ : Nat, ∀ h ≥ h₀, (mvDimMod6 h + 1) ^ c < 2 ^ h) ∧
      (∀ {p D k : Nat} [Fact p.Prime] {S : Finset (ZMod p)},
        MVFamily p D k S → k ≤ (D + 1) ^ S.card) ∧
      (∀ {n m : Nat}, 1 ≤ m → ∀ C : Design3LCC n m, 1 ≤ C.pairMinMatch →
        2 ^ (n - 1) ≤ (m + 1) ^ (3 * m * (Nat.log 2 m + 1) / C.pairMinMatch)) ∧
      (∀ {N k : Nat}, 1 ≤ N → ∀ {D : ℚ}, 0 ≤ D →
        ∀ (A : Fin k → Matrix (Fin N) (Fin N) ℚ),
          (∀ i, (A i).IsSymm) → (∀ i, RowL1Bound (A i) D) →
          ∀ (w : (Fin k → Bool) → (Fin N → ℚ)), (∀ x, vecNormSq (w x) = (N : ℚ)) →
          ∀ (R : ℚ), 0 ≤ R →
            (R ≤ (∑ x : Fin k → Bool,
              quadForm (∑ i : Fin k, signRat (x i) • A i) (w x) / (N : ℚ)) / (2 ^ k : ℚ)) →
            ∀ (r : Nat), 1 ≤ r →
              let t := 2 ^ (r - 1)
              R ^ (2 * t) ≤ (N : ℚ) * ((2 * t * k : Nat) : ℚ) ^ t * D ^ (2 * t))) ∧
    -- (2) Quadratic-SG incidence + Deterministic black-box bounded-rank Σ^{[3]}ΠΣΠ^{[2]} PIT
    ((∀ {F : Type} [Field F] [CharZero F] {d : Nat}, FanoRealization F d → False) ∧
      (∀ {F : Type} [CommRing F] [IsDomain F] {n : Nat} (C : Depth4Sigma3PiSigmaPi2 F n),
        C.toMvPoly = 0 → IsQuadSGClosed C) ∧
      (∀ {F : Type} [Field F] [CharZero F] [DecidableEq F] {n r s : Nat}
        (C : Depth4Sigma3PiSigmaPi2 F n),
        HasLinearRankBound C.toMvPoly r (2 * s) →
        let S : Finset F := (Finset.range (2 * s + 1)).image (Nat.cast : Nat → F)
        (sparseGridHittingSet n r S).card ≤ (n + 1) ^ r * (2 * s + 1) ^ r ∧
        (C.toMvPoly = 0 ↔
          ∀ x ∈ sparseGridHittingSet n r S, MvPolynomial.eval x C.toMvPoly = 0))) ∧
    -- (3) Live BBR94 + CompositeModulus + PIT/Kabanets–Impagliazzo + NaturalProofs/AC⁰[6] barriers
    ((∀ n : Nat, WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
        (bbr94Mod6Poly n).degree ≤ 3 * Nat.sqrt n) ∧
      (PNP.ClockedAlternationCore.InBM_P
          PNP.SchwartzZippelPIT.circuitPITLang →
        ((∃ L : List Bool → Bool,
            PNP.WilliamsBinaryInstantiation.InBM_NEXP L ∧
            ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
          ¬ PNP.SchwartzZippelPIT.InBitBoundedVP
              (PNP.IdealProofSystem.permanentFamily ℤ))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) ∧
    -- (4) Concrete witness suite across all 4 modules
    ((¬ IsGF2LinearCode nonLinearHadamard3) ∧
      (f7DecodePoly6.support.card = 4 ∧
        (List.finRange 6).map (fun s : Fin 6 => f7DecodePoly6.evalAt (s.val : ZMod 6)) =
          [(5 : ZMod 7), 0, 6, 0, 0, 5]) ∧
      (7 * 73 = 511 ∧ gf512PowNat 2 511 = 1 ∧ (393 ^^^ 309 ^^^ 189) = 1) ∧
      ((pluckerQuadCircuit ℚ).toMvPoly = 0 ∧ IsQuadSGClosed (pluckerQuadCircuit ℚ))) :=
  ⟨⟨fun hm L => (kdw_nonlinear_2ldc_two_pow_lb hm L).1,
    zmod6_mv_beats_every_poly_of_dim,
    fun MV => prime_mv_family_poly_upper_bound MV,
    fun hm C hP => design_3lcc_exponential_lb_unconditional hm C hP,
    fun {_N _k} hN {_D} hD A hS hA w hw R hRnn hR r hr =>
      kikuchi_spectral_refutation_bound hN hD A hS hA w hw R hRnn hR r hr⟩,
   ⟨fun R => fano_impossible_over_charZero R,
    fun C h0 => depth4_sigma3_zero_implies_quad_sg_incidence C h0,
    fun C hrank => peleg_shpilka_depth4_sigma3_pit C hrank⟩,
   ⟨bridge1_bbr94_mod6_mv_escape.1,
    bridge3_pit_derandomization_and_ki_scope.2.2,
    bridge4_natural_proofs_and_ac06_barriers.1,
    unconditional_constructive_separations_choice_free.2.1⟩,
   ⟨ldc_lcc_sg_pit_concrete_witness_suite.1,
    ldc_lcc_sg_pit_concrete_witness_suite.2.1,
    ldc_lcc_sg_pit_concrete_witness_suite.2.2.1,
    ldc_lcc_sg_pit_concrete_witness_suite.2.2.2.2.2⟩⟩

/-- **Grand Unified LDC / LCC / Matching-Vector / Quadratic-SG `PIT` & Four-Barrier Atlas
(`quadratic_sg_ldc_lcc_pit_grand_atlas`):**
Pairs the unconditional Peano-free atlas (`quadratic_sg_ldc_lcc_pit_unconditional_atlas`) with the
full Peano-consistency-gated four-barrier synthesis (`bridge5_grand_barrier_synthesis` /
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem quadratic_sg_ldc_lcc_pit_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n m : Nat}, 1 ≤ m → ∀ L : NonLinear2LDC n m, ∀ s : Nat,
        ((2 ^ s : Nat) : ℚ) ≤ L.eta ^ 2 * L.alpha ^ 2 * ((parityIndices L).card : ℚ) →
          2 ^ (2 ^ s) ≤ m) ∧
      (efremenko511DecodePoly.support.card = 3 ∧
        ∀ h x i z, mvDecodeAt (bbr94Mod511MVFamily h) efremenko511DecodePoly
          (mvEncode (bbr94Mod511MVFamily h) gf512Alpha x) i z = x i) ∧
      (∀ {n m : Nat}, 1 ≤ m → ∀ C : Design3LCC n m, 1 ≤ C.pairMinMatch →
        2 ^ (n - 1) ≤ (m + 1) ^ (3 * m * (Nat.log 2 m + 1) / C.pairMinMatch))) ∧
    ((∀ {F : Type} [Field F] [CharZero F] {d : Nat}, FanoRealization F d → False) ∧
      (∀ {F : Type} [Field F] [CharZero F] [DecidableEq F] {n r s : Nat}
        (C : Depth4Sigma3PiSigmaPi2 F n),
        HasLinearRankBound C.toMvPoly r (2 * s) →
        let S : Finset F := (Finset.range (2 * s + 1)).image (Nat.cast : Nat → F)
        (sparseGridHittingSet n r S).card ≤ (n + 1) ^ r * (2 * s + 1) ^ r ∧
        (C.toMvPoly = 0 ↔
          ∀ x ∈ sparseGridHittingSet n r S, MvPolynomial.eval x C.toMvPoly = 0))) ∧
    ((PNP.ClockedAlternationCore.InBM_P
          PNP.SchwartzZippelPIT.circuitPITLang →
        ((∃ L : List Bool → Bool,
            PNP.WilliamsBinaryInstantiation.InBM_NEXP L ∧
            ¬ PNP.ConstructiveKarpLipton.InPPoly L) ∨
          ¬ PNP.SchwartzZippelPIT.InBitBoundedVP
              (PNP.IdealProofSystem.permanentFamily ℤ))) ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) :=
  ⟨three_way_ldc_lcc_sg_sharpness_contrasts.1,
   ⟨quadratic_sg_ldc_lcc_pit_unconditional_atlas.2.1.1,
    quadratic_sg_ldc_lcc_pit_unconditional_atlas.2.1.2.2⟩,
   ⟨bridge3_pit_derandomization_and_ki_scope.2.2,
    bridge5_grand_barrier_synthesis.2.1,
    bridge5_grand_barrier_synthesis.2.2⟩⟩

end PNP.QuadraticSGDepth4PITAtlas

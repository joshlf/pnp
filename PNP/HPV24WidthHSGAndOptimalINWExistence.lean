/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.INW94SpectralExpanderCore
import PNP.INW94RecursiveGeneratorCore
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.HPV24SpectralINWLowerBoundCore
import PNP.HPV24ReversibleBacktrackingAndSpectralNorm

/-!
# Width-Dependent HSG Lower Bounds, General ROBP Separation, & Optimal Non-Explicit INW (`HPV '21/'24`)

This module formalizes Section 5 and Appendix B of William M. Hoza, Edward Pyne, and Salil
Vadhan, *Limitations of the Impagliazzo–Nisan–Wigderson Pseudorandom Generator Against Permutation
Branching Programs* (*COCOON 2021*, LNCS 13025, `doi:10.1007/978-3-030-89543-3_1`; *Algorithmica*
86:3153–3185, 2024, `doi:10.1007/s00453-024-01251-2`); Appendices A and C reside in
`PNP.HPV24GeneralROBPsAndPRGLowerBounds`.

## Main Contents

1. **Explicit Power-of-Two Expanders (`Section 1`, Proposition 5.4):**
   - Discharges `hpv24_prop5_4_pow2` unconditionally from `INW94SpectralExpanderCore`'s
     `exists_cube_expander_small_lambda`, proving `cayley_isSymmetricWalk` and using the repaired
     ceiling exponent `t = (m + 7) / 8` (`m ≥ 53`) so `deg < √(2^m)` and `λ ≤ (2^m)^{-1/8}`,
     alongside `hpv24_erratum_f7_floor_refutation` refuting the floor formula `⌊m / 8⌋` at `m = 57`.
2. **Unweighted Cloud Blow-Up Approximate Tensor (`Section 2`, Proposition 5.5):**
   - Constructs an explicit unweighted regular graph `cloudBlowupGraph` on `Fin S` partitioned into
     `b` clouds of sizes `⌊S / b⌋` or `⌈S / b⌉`, proves exact walk-matrix decomposition
     `W̃ = L W P + Δ`, symmetry, cloud-edge containment, and `λ(Z) ≤ λ(N) + b / S`
     (`hpv24_prop5_5`).
3. **Width-Dependent HSG Lower Bound (`Section 3`, Lemma 5.3, Claim 5.6, Theorem 5.2):**
   - Routes both `d ≤ w` (`S = d^l`) and `w < d` (`S = d`) uniformly through `hpv24_prop5_5` with
     power-of-two cloud count `b = 2^m`, requires the load-bearing `2 ≤ d` alphabet guard, proves
     `hpv24_lemma5_3`, `hpv24_claim5_6`, and `hpv24_theorem5_2` (`Ω(log w · (log n - log log w))`).
4. **Optimal Non-Explicit INW Generators (`Section 4`, Appendix B, Lemma B.4, Theorem B.1,
   Corollary B.2):**
   - Proves a self-contained finite-space Hoeffding inequality (`hoeffding_cgf_le`),
     `hpv24_lemma_B4`, repaired `hpv24_theorem_B1` (with `d^{2^r} > L` and seed length
     `O(log log |F| + log(n/ε) + log d)`, plus `hpv24_erratum_f6_log_d_witness` refuting the
     printed `log log d` at `d = 2^100`), and `hpv24_corollary_B2` (`O(log(n w d / ε))`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

namespace PNP.HPV24WidthHSGAndOptimalINWExistence

open scoped BigOperators Matrix
open Finset PNP.INW94SpectralExpanderCore PNP.INW94RecursiveGeneratorCore
open PNP.INW94ROBPAndNetworkFoolingTheorem PNP.HPV24SpectralINWLowerBoundCore
open PNP.HPV24ReversibleBacktrackingAndSpectralNorm

/-! ## Section 1: Explicit Power-of-Two Expanders (Proposition 5.4, Ceiling Parameter Repair) -/

section Proposition54

/-- Every Cayley graph on `𝔽₂^m` (`Cube m`) is undirected (`IsSymmetricWalk`), because every
element of `Cube m` has order `2` (`u + s e = v ↔ v + s e = u`). -/
theorem cayley_isSymmetricWalk {m : ℕ} {S : Type} [Fintype S] (s : S → Cube m) :
    IsSymmetricWalk (cayley s) := by
  intro u v
  unfold walkMat cayley
  have hiff : ∀ e : S, (u + s e = v) ↔ (v + s e = u) := by
    intro e
    constructor
    · intro h
      rw [← h, add_assoc, cube_add_self, add_zero]
    · intro h
      rw [← h, add_assoc, cube_add_self, add_zero]
  simp_rw [hiff]

/-- Every `cubeExpander m ℓ` is undirected (`IsSymmetricWalk`). -/
theorem cubeExpander_isSymmetricWalk (m ℓ : ℕ) :
    IsSymmetricWalk (cubeExpander m ℓ) :=
  cayley_isSymmetricWalk (aghpVec (gfFunctional ℓ) m)

/-- Inductive domination `8 * k + 17 ≤ 2 ^ k` for every `k ≥ 7`. -/
theorem eight_mul_add_seventeen_le_two_pow : ∀ k : ℕ, 7 ≤ k → 8 * k + 17 ≤ 2 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h7 : k = 6
    · subst h7; norm_num
    · have ih := eight_mul_add_seventeen_le_two_pow k (by omega)
      have hpos : 8 ≤ 2 ^ k := by
        have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [pow_succ']
      omega

/-- Exact arithmetic bound for Proposition 5.4: for every `m ≥ 53`, choosing the ceiling exponent
`t = (m + 7) / 8` and `ℓ = Nat.log 2 m + 1 + t` satisfies `4 * ℓ < m`, so `2 ^ (2 * ℓ) < √(2 ^ m)`. -/
theorem four_mul_ell_lt_m {m : ℕ} (hm : 53 ≤ m) :
    4 * (Nat.log 2 m + 1 + (m + 7) / 8) < m := by
  by_cases h64 : m < 64
  · have hlog : Nat.log 2 m = 5 := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) (by omega : m < 2 ^ 6))
      · exact Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 5 ≤ m)
    rw [hlog]; omega
  · by_cases h128 : m < 128
    · have hlog : Nat.log 2 m = 6 := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) (by omega : m < 2 ^ 7))
        · exact Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 6 ≤ m)
      rw [hlog]; omega
    · have hlog7 : 7 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 7 ≤ m)
      have hdom := eight_mul_add_seventeen_le_two_pow (Nat.log 2 m) hlog7
      have hpow_le : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
      omega

/-- **Proposition 5.4 (Power-of-Two Unconditional Discharge from `cubeExpander`):**
For every `m ≥ 53`, setting `t = (m + 7) / 8` and `ℓ = Nat.log 2 m + 1 + t` yields an undirected
regular graph `Z` on `Fin (2 ^ m)` of degree `deg = 2 ^ (2 * ℓ)` satisfying `0 < deg`,
`deg ^ 2 < 2 ^ m` (hence `deg < √(2 ^ m)`), and `IsUndirectedSpectral Z ((2 ^ m : ℝ) ^ (-1 / 8))`. -/
theorem hpv24_prop5_4_pow2 {m : ℕ} (hm : 53 ≤ m) :
    ∃ (deg : ℕ) (Z : LabelledGraph (Fin (2 ^ m)) (Fin deg)),
      0 < deg ∧
      deg * deg < 2 ^ m ∧
      (deg : ℝ) < Real.sqrt ((2 ^ m : ℕ) : ℝ) ∧
      IsUndirectedSpectral Z (((2 ^ m : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) := by
  let t : ℕ := (m + 7) / 8
  let ℓ : ℕ := Nat.log 2 m + 1 + t
  let deg : ℕ := 2 ^ (2 * ℓ)
  obtain ⟨hspec, hlam_le, hcard_lab⟩ := exists_cube_expander_small_lambda m t
  have hsym : IsSymmetricWalk (cubeExpander m ℓ) := cubeExpander_isSymmetricWalk m ℓ
  have hlt_m : 4 * ℓ < m := four_mul_ell_lt_m hm
  have hdeg_pos : 0 < deg := Nat.two_pow_pos (2 * ℓ)
  have hdeg_sq : deg * deg < 2 ^ m := by
    dsimp only [deg]
    rw [← pow_add, show 2 * ℓ + 2 * ℓ = 4 * ℓ by omega]
    exact Nat.pow_lt_pow_right (by omega) hlt_m
  have hdeg_sqrt : (deg : ℝ) < Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
    rw [Real.lt_sqrt (Nat.cast_nonneg deg)]
    rw [sq]
    exact_mod_cast hdeg_sq
  have hpow_bound : (1 : ℝ) / (2 : ℝ) ^ t ≤ ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have h8t : m ≤ t * 8 := by dsimp only [t]; omega
    have h8tr : (m : ℝ) / 8 ≤ (t : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      exact_mod_cast h8t
    have hrhs : ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) = (2 : ℝ) ^ (-((m : ℝ) / 8)) := by
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hlhs : (1 : ℝ) / (2 : ℝ) ^ t = (2 : ℝ) ^ (-(t : ℝ)) := by
      rw [one_div, ← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hlhs, hrhs]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hundir : IsUndirectedSpectral (cubeExpander m ℓ) (((2 ^ m : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) :=
    (IsUndirectedSpectral.mono ⟨hsym, hspec⟩ hlam_le).mono hpow_bound
  let eVert : Cube m ≃ Fin (2 ^ m) := Fintype.equivFinOfCardEq card_cube
  let eLab : Fin deg ≃ GF2 ℓ × GF2 ℓ := (Fintype.equivFinOfCardEq hcard_lab).symm
  haveI : Nonempty (GF2 ℓ × GF2 ℓ) := Fintype.card_pos_iff.mp (by rw [hcard_lab]; exact hdeg_pos)
  refine ⟨deg, relabelEdges ((cubeExpander m ℓ).transport eVert) eLab, hdeg_pos, hdeg_sq,
    hdeg_sqrt, (hundir.transport eVert).relabelEdges eLab⟩

/-- **Explicit ceiling-vs-floor witness for Proposition 5.4 (`m = 57`):**
Using `t_floor = ⌊57 / 8⌋ = 7` violates `2 ^ (-t_floor) ≤ (2 ^ 57) ^ (-1 / 8)`, whereas the
repaired ceiling `t_ceil = (57 + 7) / 8 = 8` satisfies `2 ^ (-8) ≤ (2 ^ 57) ^ (-1 / 8)`. -/
theorem hpv24_erratum_f7_floor_refutation :
    57 / 8 = 7 ∧ (57 + 7) / 8 = 8 ∧
      ((2 ^ 57 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) < (1 : ℝ) / (2 : ℝ) ^ (57 / 8) ∧
      (1 : ℝ) / (2 : ℝ) ^ ((57 + 7) / 8) ≤ ((2 ^ 57 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have h1 : ((2 ^ 57 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) = (2 : ℝ) ^ (-(57 / 8 : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 57,
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h2 : (1 : ℝ) / (2 : ℝ) ^ (57 / 8 : ℕ) = (2 : ℝ) ^ (-(7 : ℝ)) := by
      rw [show (57 / 8 : ℕ) = 7 by norm_num, one_div, ← Real.rpow_natCast (2 : ℝ) 7,
        ← Real.rpow_neg (by norm_num)]
      simp
    rw [h1, h2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  · have h1 : ((2 ^ 57 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) = (2 : ℝ) ^ (-(57 / 8 : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 57,
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h2 : (1 : ℝ) / (2 : ℝ) ^ ((57 + 7) / 8 : ℕ) = (2 : ℝ) ^ (-(8 : ℝ)) := by
      rw [show ((57 + 7) / 8 : ℕ) = 8 by norm_num, one_div, ← Real.rpow_natCast (2 : ℝ) 8,
        ← Real.rpow_neg (by norm_num)]
      simp
    rw [h1, h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

end Proposition54

/-! ## Section 2: Unweighted Cloud Blow-Up Approximate Tensor (Proposition 5.5) -/

section Proposition55

/-- Canonical partition `p : Fin S → Fin b` assigning `u` to cloud `u % b`. -/
def cloudPart {S b : ℕ} (hb : 0 < b) (u : Fin S) : Fin b :=
  ⟨u.1 % b, Nat.mod_lt _ hb⟩

/-- Size of cloud `i : Fin b` under `cloudPart`: equals `S / b + 1` if `i < S % b`, else `S / b`. -/
def cloudSize (S b : ℕ) (i : Fin b) : ℕ :=
  if i.1 < S % b then S / b + 1 else S / b

/-- `cloudSize S b i` is strictly positive whenever `0 < b` and `b ≤ S`. -/
theorem cloudSize_pos {S b : ℕ} (hb : 0 < b) (hbS : b ≤ S) (i : Fin b) :
    0 < cloudSize S b i := by
  have ha : 1 ≤ S / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  unfold cloudSize; split_ifs <;> omega

/-- `cloudSize S b i` lies in `{S / b, S / b + 1}`. -/
theorem cloudSize_bounds (S b : ℕ) (i : Fin b) :
    S / b ≤ cloudSize S b i ∧ cloudSize S b i ≤ S / b + 1 := by
  unfold cloudSize; split_ifs <;> omega

/-- `cloudSize S b i` divides `(S / b) * (S / b + 1)`. -/
theorem cloudSize_dvd_mul (S b : ℕ) (i : Fin b) :
    cloudSize S b i ∣ (S / b) * (S / b + 1) := by
  unfold cloudSize
  split_ifs
  · exact dvd_mul_left _ _
  · exact dvd_mul_right _ _

/-- Canonical vertex `q * b + i < S` inside cloud `i` for any `q < cloudSize S b i`. -/
theorem cloudVertex_lt {S b : ℕ} (i : Fin b) {q : ℕ} (hq : q < cloudSize S b i) :
    q * b + i.1 < S := by
  have hdiv := Nat.div_add_mod S b
  unfold cloudSize at hq
  split_ifs at hq with hrem
  · have hqle : q ≤ S / b := by omega
    have hmul : q * b ≤ (S / b) * b := Nat.mul_le_mul_right b hqle
    have : (S / b) * b = b * (S / b) := mul_comm _ _
    omega
  · have hqle : q + 1 ≤ S / b := by omega
    have hmul : (q + 1) * b ≤ (S / b) * b := Nat.mul_le_mul_right b hqle
    have : (q + 1) * b = q * b + b := by ring
    have : (S / b) * b = b * (S / b) := mul_comm _ _
    have hi : i.1 < b := i.2
    omega

/-- Quotient bound `u / b < cloudSize S b (cloudPart hb u)` for every `u : Fin S`. -/
theorem div_lt_cloudSize {S b : ℕ} (hb : 0 < b) (u : Fin S) :
    u.1 / b < cloudSize S b (cloudPart hb u) := by
  have hdivS := Nat.div_add_mod S b
  have hdivu := Nat.div_add_mod u.1 b
  have hu : u.1 < S := u.2
  have hmod : u.1 % b < b := Nat.mod_lt u.1 hb
  unfold cloudSize cloudPart
  dsimp only
  split_ifs with hrem
  · by_contra hge
    have h1 : S / b + 1 ≤ u.1 / b := by omega
    have hmul : b * (S / b + 1) ≤ b * (u.1 / b) := Nat.mul_le_mul_left b h1
    have h2 : b * (S / b + 1) = b * (S / b) + b := by ring
    have hmodS : S % b < b := Nat.mod_lt S hb
    omega
  · by_contra hge
    have h1 : S / b ≤ u.1 / b := by omega
    have hmul : b * (S / b) ≤ b * (u.1 / b) := Nat.mul_le_mul_left b h1
    omega

/-- Exact fiber cardinality `|{ u : Fin S | cloudPart hb u = i }| = cloudSize S b i`. -/
theorem card_cloudFiber {S b : ℕ} (hb : 0 < b) (i : Fin b) :
    (Finset.univ.filter fun u : Fin S => cloudPart hb u = i).card = cloudSize S b i := by
  have heq : Fintype.card { u : Fin S // cloudPart hb u = i } = Fintype.card (Fin (cloudSize S b i)) := by
    refine Fintype.card_congr
      { toFun := fun u => ⟨u.1.1 / b, by
          have h := div_lt_cloudSize hb u.1
          rwa [u.2] at h⟩
        invFun := fun q => ⟨⟨q.1 * b + i.1, cloudVertex_lt i q.2⟩, by
          apply Fin.ext
          dsimp only [cloudPart]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]⟩
        left_inv := fun u => by
          apply Subtype.ext; apply Fin.ext
          have hdiv := Nat.div_add_mod u.1.1 b
          have hmod : u.1.1 % b = i.1 := congrArg Fin.val u.2
          dsimp only
          nlinarith
        right_inv := fun q => by
          apply Fin.ext; dsimp only
          rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt i.2, add_zero] }
  simpa [Fintype.card_subtype, Fintype.card_fin] using heq

/-- Number of `sub : Fin (a * (a + 1))` with `sub % c = q` equals `a * (a + 1) / c` whenever
`c ∣ a * (a + 1)` and `q < c`. -/
theorem card_mod_eq_of_dvd {M c q : ℕ} (hc : 0 < c) (hdvd : c ∣ M) (hq : q < c) :
    (Finset.univ.filter fun s : Fin M => s.1 % c = q).card = M / c := by
  have hmul : (M / c) * c = M := Nat.div_mul_cancel hdvd
  have heq : Fintype.card { s : Fin M // s.1 % c = q } = Fintype.card (Fin (M / c)) := by
    refine Fintype.card_congr
      { toFun := fun s => ⟨s.1.1 / c, by
          have hdiv := Nat.div_add_mod s.1.1 c
          have hs : s.1.1 < M := s.1.2
          have hs_mod : s.1.1 % c = q := s.2
          have hc_pos : c * (s.1.1 / c) + q < M := by nlinarith
          have hsub : c * (s.1.1 / c) < c * (M / c) := by rw [Nat.mul_comm c (M / c), hmul]; omega
          exact Nat.lt_of_mul_lt_mul_left hsub⟩
        invFun := fun k => ⟨⟨k.1 * c + q, by
          have hk : k.1 + 1 ≤ M / c := k.2
          have h1 : (k.1 + 1) * c ≤ M := (Nat.mul_le_mul_right c hk).trans hmul.le
          have h2 : (k.1 + 1) * c = k.1 * c + c := by ring
          omega⟩, by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq]⟩
        left_inv := fun s => by
          apply Subtype.ext; apply Fin.ext
          have hdiv := Nat.div_add_mod s.1.1 c
          have hs := s.2
          dsimp only; nlinarith
        right_inv := fun k => by
          apply Fin.ext; dsimp only
          rw [mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt hq, add_zero] }
  simpa [Fintype.card_subtype, Fintype.card_fin] using heq

/-- **Unweighted Cloud Blow-Up Graph (`Proposition 5.5`):**
Given an undirected `d_N`-regular base graph `N` on `Fin b` and target size `S ≥ b > 0`
(`a := S / b`), defines a regular unweighted graph on `Fin S` with edge label type
`Fin d_N × Fin (a + 1) × Fin (a * (a + 1))`. Each cross-cloud slot `slot < cloudSize j` routes to
the `slot`-th vertex of cloud `j = N.nbr (p u) e_N` (multiplicity `a * (a + 1)`), while the
deficit slot `slot = a` when `cloudSize j = a` routes uniformly across cloud `p u` via
`sub % cloudSize (p u)`. -/
def cloudBlowupGraph {S b dN : ℕ} (hb : 0 < b) (hbS : b ≤ S)
    (N : LabelledGraph (Fin b) (Fin dN)) :
    LabelledGraph (Fin S) (Fin dN × Fin (S / b + 1) × Fin ((S / b) * (S / b + 1))) where
  nbr u e :=
    let i := cloudPart hb u
    let j := N.nbr i e.1
    if hslot : e.2.1.1 < cloudSize S b j then
      ⟨e.2.1.1 * b + j.1, cloudVertex_lt j hslot⟩
    else
      ⟨(e.2.2.1 % cloudSize S b i) * b + i.1,
        cloudVertex_lt i (Nat.mod_lt _ (cloudSize_pos hb hbS i))⟩

/-- Every edge of `cloudBlowupGraph` either stays inside the same cloud or projects to an edge of
the base graph `N`. -/
theorem cloudBlowupGraph_cloud_edge {S b dN : ℕ} (hb : 0 < b) (hbS : b ≤ S)
    (N : LabelledGraph (Fin b) (Fin dN)) (u : Fin S)
    (e : Fin dN × Fin (S / b + 1) × Fin ((S / b) * (S / b + 1))) :
    cloudPart hb ((cloudBlowupGraph hb hbS N).nbr u e) = cloudPart hb u ∨
      cloudPart hb ((cloudBlowupGraph hb hbS N).nbr u e) = N.nbr (cloudPart hb u) e.1 := by
  dsimp only [cloudBlowupGraph]
  split_ifs with hslot
  · right
    apply Fin.ext
    dsimp only [cloudPart]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (N.nbr _ _).2]
  · left
    apply Fin.ext
    dsimp only [cloudPart]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt u.1 hb)]

/-- Deficit clique weight `w_i ∈ [0, 1 / (a + 1)]` of cloud `i` in `cloudBlowupGraph`:
the fraction of incident edges that land on the deficit clique within cloud `i`. -/
noncomputable def cloudDeficitWeight {S b dN : ℕ} (N : LabelledGraph (Fin b) (Fin dN))
    (i : Fin b) : ℝ :=
  (((Finset.univ.filter fun eN : Fin dN => cloudSize S b (N.nbr i eN) = S / b).card : ℝ) /
    (dN : ℝ)) / ((S / b + 1 : ℕ) : ℝ)

/-- `0 ≤ cloudDeficitWeight N i ≤ 1 / (S / b + 1)`. -/
theorem cloudDeficitWeight_bounds {S b dN : ℕ} (hdN : 0 < dN)
    (N : LabelledGraph (Fin b) (Fin dN)) (i : Fin b) :
    0 ≤ cloudDeficitWeight (S := S) N i ∧
      cloudDeficitWeight (S := S) N i ≤ 1 / ((S / b + 1 : ℕ) : ℝ) := by
  unfold cloudDeficitWeight
  refine ⟨by positivity, ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_one (by exact_mod_cast hdN)]
  have hle : (Finset.univ.filter fun eN : Fin dN => cloudSize S b (N.nbr i eN) = S / b).card ≤ dN := by
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin dN)).card :=
          Finset.card_filter_le _ _
      _ = dN := by simp
  exact_mod_cast hle

/-- **Exact walk-matrix decomposition `W̃ = L W P + Δ` of `cloudBlowupGraph` (`Proposition 5.5`):**
`walkMat (cloudBlowupGraph N) u v = walkMat N (p u) (p v) / (a + 1) +
  (if p u = p v then cloudDeficitWeight N (p u) / cloudSize (p u) else 0)`. -/
theorem walkMat_cloudBlowupGraph {S b dN : ℕ} (hb : 0 < b) (hbS : b ≤ S) (hdN : 0 < dN)
    (N : LabelledGraph (Fin b) (Fin dN)) (u v : Fin S) :
    walkMat (cloudBlowupGraph hb hbS N) u v =
      walkMat N (cloudPart hb u) (cloudPart hb v) / ((S / b + 1 : ℕ) : ℝ) +
      if cloudPart hb u = cloudPart hb v then
        cloudDeficitWeight (S := S) N (cloudPart hb u) / (cloudSize S b (cloudPart hb u) : ℝ)
      else 0 := by
  have ha_pos : 0 < S / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  haveI : Nonempty (Fin dN) := ⟨⟨0, hdN⟩⟩
  haveI : Nonempty (Fin (S / b + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  haveI : Nonempty (Fin ((S / b) * (S / b + 1))) := ⟨⟨0, Nat.mul_pos ha_pos (Nat.succ_pos _)⟩⟩
  let a := S / b
  let i := cloudPart hb u
  let k := cloudPart hb v
  unfold walkMat
  rw [avg_prod]
  have hinner : ∀ eN : Fin dN,
      avg (fun q : Fin (a + 1) × Fin (a * (a + 1)) =>
        if (cloudBlowupGraph hb hbS N).nbr u (eN, q) = v then (1 : ℝ) else 0) =
      (if N.nbr i eN = k then (1 : ℝ) else 0) / ((a + 1 : ℕ) : ℝ) +
      (if cloudSize S b (N.nbr i eN) = a ∧ i = k then (1 : ℝ) else 0) /
        (((a + 1 : ℕ) : ℝ) * (cloudSize S b i : ℝ)) := by
    intro eN; rw [avg_prod]
    let j := N.nbr i eN
    have hslot_eval : ∀ slot : Fin (a + 1),
        avg (fun sub : Fin (a * (a + 1)) =>
          if (cloudBlowupGraph hb hbS N).nbr u (eN, (slot, sub)) = v then (1 : ℝ) else 0) =
        if hlt : slot.1 < cloudSize S b j then
          if slot.1 = v.1 / b ∧ j = k then (1 : ℝ) else 0
        else if i = k then (1 : ℝ) / (cloudSize S b i : ℝ) else 0 := by
      intro slot
      by_cases hlt : slot.1 < cloudSize S b j
      · simp only [hlt, ↓reduceDIte]
        have hnbr : ∀ sub : Fin (a * (a + 1)),
            (cloudBlowupGraph hb hbS N).nbr u (eN, (slot, sub)) =
              ⟨slot.1 * b + j.1, cloudVertex_lt j hlt⟩ := fun sub => by
          dsimp only [cloudBlowupGraph]; split_ifs with h <;> [rfl; exact absurd hlt h]
        have hiff : (⟨slot.1 * b + j.1, cloudVertex_lt j hlt⟩ : Fin S) = v ↔
            slot.1 = v.1 / b ∧ j = k := by
          constructor
          · intro heq
            have hval : slot.1 * b + j.1 = v.1 := congrArg Fin.val heq
            exact ⟨by rw [← hval, mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt j.2, add_zero],
              Fin.ext (by dsimp only [k, cloudPart]; rw [← hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2])⟩
          · rintro ⟨hq, hjk⟩; apply Fin.ext
            have := Nat.div_add_mod v.1 b; have : j.1 = v.1 % b := congrArg Fin.val hjk; nlinarith
        simp_rw [hnbr, hiff]; exact avg_const _
      · simp only [hlt, ↓reduceDIte]
        have hnbr : ∀ sub : Fin (a * (a + 1)),
            (cloudBlowupGraph hb hbS N).nbr u (eN, (slot, sub)) =
              ⟨(sub.1 % cloudSize S b i) * b + i.1,
                cloudVertex_lt i (Nat.mod_lt _ (cloudSize_pos hb hbS i))⟩ := fun sub => by
          dsimp only [cloudBlowupGraph]; split_ifs with h <;> [exact absurd h hlt; rfl]
        by_cases hik : i = k
        · simp only [hik, ↓reduceIte]
          have hiff : ∀ sub : Fin (a * (a + 1)),
              ((⟨(sub.1 % cloudSize S b i) * b + i.1,
                cloudVertex_lt i (Nat.mod_lt _ (cloudSize_pos hb hbS i))⟩ : Fin S) = v) ↔
              sub.1 % cloudSize S b i = v.1 / b := fun sub => ⟨fun heq => by
            have hval : (sub.1 % cloudSize S b i) * b + i.1 = v.1 := congrArg Fin.val heq
            have hq : ((sub.1 % cloudSize S b i) * b + i.1) / b = v.1 / b := congrArg (· / b) hval
            rwa [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt i.2, add_zero] at hq,
            fun hq => Fin.ext (by
              have := Nat.div_add_mod v.1 b; have : i.1 = v.1 % b := congrArg Fin.val hik; nlinarith)⟩
          have hrew : (fun sub : Fin (a * (a + 1)) =>
              if (cloudBlowupGraph hb hbS N).nbr u (eN, (slot, sub)) = v then (1 : ℝ) else 0) =
              fun sub => if sub.1 % cloudSize S b i = v.1 / b then (1 : ℝ) else 0 := by
            funext sub; simp only [hnbr sub, hiff sub]
          rw [hrew]; unfold avg; rw [Finset.sum_boole]
          have hqv : v.1 / b < cloudSize S b i := hik ▸ div_lt_cloudSize hb v
          rw [card_mod_eq_of_dvd (cloudSize_pos hb hbS i) (cloudSize_dvd_mul S b i) hqv, Fintype.card_fin]
          have hc_pos : (0 : ℝ) < (cloudSize S b i : ℝ) := by exact_mod_cast cloudSize_pos hb hbS i
          have hM_pos : (0 : ℝ) < ((a * (a + 1) : ℕ) : ℝ) := by positivity
          rw [Nat.cast_div (cloudSize_dvd_mul S b i) hc_pos.ne', ← hik]
          dsimp only [a]; field_simp [hc_pos.ne', hM_pos.ne']
        · have hne : ∀ sub : Fin (a * (a + 1)),
              (⟨(sub.1 % cloudSize S b i) * b + i.1,
                cloudVertex_lt i (Nat.mod_lt _ (cloudSize_pos hb hbS i))⟩ : Fin S) ≠ v := fun sub heq =>
            hik (Fin.ext (by
              dsimp only [k, cloudPart]
              rw [← congrArg Fin.val heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]))
          simp only [hik, ↓reduceIte, show (fun sub : Fin (a * (a + 1)) =>
            if (cloudBlowupGraph hb hbS N).nbr u (eN, (slot, sub)) = v then (1 : ℝ) else 0) =
            fun _ => 0 from funext fun sub => by simp [hnbr sub, hne sub], avg_const]
    simp_rw [hslot_eval]; unfold avg; rw [Fintype.card_fin]
    have hbounds := cloudSize_bounds S b j
    have hqv : v.1 / b < cloudSize S b k := div_lt_cloudSize hb v
    have hqv_a : v.1 / b < a + 1 := lt_of_lt_of_le hqv (cloudSize_bounds S b k).2
    have hsum_eq : ∑ slot : Fin (a + 1),
        (if hlt : slot.1 < cloudSize S b j then
          if slot.1 = v.1 / b ∧ j = k then (1 : ℝ) else 0
        else if i = k then (1 : ℝ) / (cloudSize S b i : ℝ) else 0) =
        (if j = k then (1 : ℝ) else 0) +
        (if cloudSize S b j = a ∧ i = k then (1 : ℝ) / (cloudSize S b i : ℝ) else 0) := by
      have hsplit : ∀ slot : Fin (a + 1),
          (if hlt : slot.1 < cloudSize S b j then
            if slot.1 = v.1 / b ∧ j = k then (1 : ℝ) else 0
          else if i = k then (1 : ℝ) / (cloudSize S b i : ℝ) else 0) =
          (if slot = ⟨v.1 / b, hqv_a⟩ ∧ j = k then (1 : ℝ) else 0) +
          (if slot = ⟨a, Nat.lt_succ_self a⟩ ∧ cloudSize S b j = a ∧ i = k then
            (1 : ℝ) / (cloudSize S b i : ℝ) else 0) := by
        intro slot; by_cases hlt : slot.1 < cloudSize S b j <;> simp only [hlt, ↓reduceDIte]
        · have hnd : ¬ (slot = ⟨a, Nat.lt_succ_self a⟩ ∧ cloudSize S b j = a ∧ i = k) := by
            rintro ⟨hs, hc, _⟩; have hsval : slot.1 = a := congrArg Fin.val hs; omega
          simp only [hnd, ↓reduceIte, add_zero]
          by_cases hl : slot.1 = v.1 / b ∧ j = k
          · simp [hl, (Fin.ext hl.1 : slot = ⟨v.1 / b, hqv_a⟩)]
          · simp [hl, show ¬ (slot = ⟨v.1 / b, hqv_a⟩ ∧ j = k) from fun ⟨hs, hjk⟩ =>
              hl ⟨congrArg Fin.val hs, hjk⟩]
        · have hca : cloudSize S b j = a := by have := slot.2; dsimp only [a] at *; omega
          have hsa : slot = ⟨a, Nat.lt_succ_self a⟩ := Fin.ext (by
            have := slot.2; dsimp only [a] at *; omega)
          subst hsa
          have hnv : ¬ ((⟨a, Nat.lt_succ_self a⟩ : Fin (a + 1)) = ⟨v.1 / b, hqv_a⟩ ∧ j = k) := by
            rintro ⟨hs, hjk⟩; have : a = v.1 / b := congrArg Fin.val hs
            rw [← hjk] at hqv; dsimp only [a] at *; omega
          simp only [hnv, hca, true_and, ↓reduceIte, zero_add]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hs1 : ∑ slot : Fin (a + 1), (if slot = ⟨v.1 / b, hqv_a⟩ ∧ j = k then (1 : ℝ) else 0) =
          if j = k then 1 else 0 := by by_cases hjk : j = k <;> simp [hjk]
      have hs2 : ∑ slot : Fin (a + 1),
          (if slot = ⟨a, Nat.lt_succ_self a⟩ ∧ cloudSize S b j = a ∧ i = k then
            (1 : ℝ) / (cloudSize S b i : ℝ) else 0) =
          if cloudSize S b j = a ∧ i = k then (1 : ℝ) / (cloudSize S b i : ℝ) else 0 := by
        by_cases hc : cloudSize S b j = a ∧ i = k <;> simp [hc]
      rw [hs1, hs2]
    rw [hsum_eq, add_div]; congr 1
    change (if cloudSize S b (N.nbr i eN) = a ∧ i = k then (1 : ℝ) / (cloudSize S b i : ℝ) else 0) /
        ((a + 1 : ℕ) : ℝ) = _
    by_cases hcd : cloudSize S b (N.nbr i eN) = a ∧ i = k
    · simp only [eq_true hcd, ↓reduceIte]; rw [div_div, mul_comm ((a + 1 : ℕ) : ℝ) _]
    · simp only [hcd, ↓reduceIte, zero_div]
  rw [show (fun eN : Fin dN =>
      avg (fun q : Fin (S / b + 1) × Fin (S / b * (S / b + 1)) =>
        if (cloudBlowupGraph hb hbS N).nbr u (eN, q) = v then (1 : ℝ) else 0)) =
      fun eN => (if N.nbr i eN = k then (1 : ℝ) else 0) / ((a + 1 : ℕ) : ℝ) +
        (if cloudSize S b (N.nbr i eN) = a ∧ i = k then (1 : ℝ) else 0) /
          (((a + 1 : ℕ) : ℝ) * (cloudSize S b i : ℝ)) from funext hinner, avg_add]
  congr 1
  · rw [show (fun eN : Fin dN => (if N.nbr i eN = k then (1 : ℝ) else 0) / ((a + 1 : ℕ) : ℝ)) =
        fun eN => (if N.nbr i eN = k then (1 : ℝ) else 0) * (((a + 1 : ℕ) : ℝ)⁻¹) by
      funext eN; rw [div_eq_mul_inv], avg_mul_const, ← div_eq_mul_inv]
  · by_cases hik : i = k
    · change avg (fun eN : Fin dN =>
          (if cloudSize S b (N.nbr i eN) = a ∧ i = k then (1 : ℝ) else 0) /
            (((a + 1 : ℕ) : ℝ) * (cloudSize S b i : ℝ))) =
          if i = k then cloudDeficitWeight (S := S) N i / (cloudSize S b i : ℝ) else 0
      simp only [hik, and_true, ↓reduceIte]; unfold avg cloudDeficitWeight
      rw [← Finset.sum_div, Finset.sum_boole, Fintype.card_fin]
      have hd_r : (dN : ℝ) ≠ 0 := by exact_mod_cast hdN.ne'
      have ha1_r : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hc_r : (cloudSize S b k : ℝ) ≠ 0 := by exact_mod_cast (cloudSize_pos hb hbS k).ne'
      dsimp only [a]; field_simp [hd_r, ha1_r, hc_r]
    · simp only [hik, and_false, ↓reduceIte, zero_div, avg_const]
      simp [show cloudPart hb u ≠ cloudPart hb v from hik]

/-- `cloudBlowupGraph` is undirected (`IsSymmetricWalk`) whenever `N` is undirected. -/
theorem cloudBlowupGraph_isSymmetricWalk {S b dN : ℕ} (hb : 0 < b) (hbS : b ≤ S) (hdN : 0 < dN)
    {N : LabelledGraph (Fin b) (Fin dN)} (hN : IsSymmetricWalk N) :
    IsSymmetricWalk (cloudBlowupGraph hb hbS N) := by
  intro u v
  rw [walkMat_cloudBlowupGraph hb hbS hdN N u v, walkMat_cloudBlowupGraph hb hbS hdN N v u,
    hN (cloudPart hb u) (cloudPart hb v)]
  congr 1; by_cases h : cloudPart hb u = cloudPart hb v
  · rw [h]
  · simp [h, Ne.symm h]

/-- Helper for `Prop 5.5`: cloud-wise Cauchy–Schwarz bound on the deficit-correction term `B`. -/
private theorem prop5_5_B_l2_le {S b dN : ℕ} (hb : 0 < b) (hbS : b ≤ S) (hdN : 0 < dN)
    (N : LabelledGraph (Fin b) (Fin dN)) (g : Fin S → ℝ) :
    let a := S / b
    let B : Fin S → ℝ := fun u =>
      cloudDeficitWeight (S := S) N (cloudPart hb u) *
        ((∑ v ∈ Finset.univ.filter (fun v : Fin S => cloudPart hb v = cloudPart hb u), g v) /
          (cloudSize S b (cloudPart hb u) : ℝ))
    ∑ u : Fin S, B u ^ 2 ≤ (1 / ((a + 1 : ℕ) : ℝ)) ^ 2 * ∑ u : Fin S, g u ^ 2 := by
  intro a B
  have hpart : ∀ φ : Fin S → ℝ, ∑ u : Fin S, φ u ^ 2 =
      ∑ i : Fin b, ∑ u ∈ Finset.univ.filter (fun u : Fin S => cloudPart hb u = i), φ u ^ 2 :=
    fun φ => (Finset.sum_fiberwise_of_maps_to (g := cloudPart hb) (fun _ _ => Finset.mem_univ _)
      (fun u => φ u ^ 2)).symm
  rw [hpart B, hpart g, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let fib := Finset.univ.filter (fun u : Fin S => cloudPart hb u = i)
  have hcard_fib : fib.card = cloudSize S b i := card_cloudFiber hb i
  have hconst : ∑ u ∈ fib, B u ^ 2 = (cloudSize S b i : ℝ) *
      (cloudDeficitWeight (S := S) N i * ((∑ v ∈ fib, g v) / (cloudSize S b i : ℝ))) ^ 2 := by
    have heq : ∀ u ∈ fib, B u ^ 2 =
        (cloudDeficitWeight (S := S) N i * ((∑ v ∈ fib, g v) / (cloudSize S b i : ℝ))) ^ 2 :=
      fun u hu => by simp only [B, (Finset.mem_filter.mp hu).2, fib]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, hcard_fib]
  have hcs : (∑ v ∈ fib, g v) ^ 2 ≤ (cloudSize S b i : ℝ) * ∑ v ∈ fib, g v ^ 2 := by
    simpa [hcard_fib] using Finset.sum_mul_sq_le_sq_mul_sq fib (fun _ => (1 : ℝ)) g
  have hc_pos : (0 : ℝ) < (cloudSize S b i : ℝ) := by exact_mod_cast cloudSize_pos hb hbS i
  have hwb := cloudDeficitWeight_bounds (S := S) hdN N i
  have hdiv_cs : (cloudSize S b i : ℝ) * ((∑ v ∈ fib, g v) / (cloudSize S b i : ℝ)) ^ 2 ≤
      ∑ v ∈ fib, g v ^ 2 := by
    rw [div_pow, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hc_pos)]
    nlinarith [mul_le_mul_of_nonneg_left hcs hc_pos.le]
  rw [hconst, mul_pow, ← mul_assoc, mul_comm (cloudSize S b i : ℝ) _, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ hwb.1 hwb.2 2) hdiv_cs (by positivity) (sq_nonneg _)

/-- Helper for `Prop 5.5`: padded-grid sums match fiberwise `Fin S` sums whenever `H i 0 = 0`. -/
private theorem sum_cloudPad {S b : ℕ} (hb : 0 < b) (hbS : b ≤ S) (g : Fin S → ℝ)
    (H : Fin b → ℝ → ℝ) (hH0 : ∀ i, H i 0 = 0) :
    let a := S / b
    let gPad : Fin b × Fin (a + 1) → ℝ := fun p =>
      if h : p.2.1 * b + p.1.1 < S then g ⟨p.2.1 * b + p.1.1, h⟩ else 0
    ∑ p : Fin b × Fin (a + 1), H p.1 (gPad p) = ∑ u : Fin S, H (cloudPart hb u) (g u) := by
  intro a gPad
  have hS_pos : 0 < S := lt_of_lt_of_le hb hbS
  have hfilt : ∑ p : Fin b × Fin (a + 1), H p.1 (gPad p) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin b × Fin (a + 1) => p.2.1 * b + p.1.1 < S),
        H p.1 (gPad p) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    simp [gPad, hnot, hH0]
  rw [hfilt]
  refine Finset.sum_nbij (fun p : Fin b × Fin (a + 1) =>
      if h : p.2.1 * b + p.1.1 < S then (⟨p.2.1 * b + p.1.1, h⟩ : Fin S) else ⟨0, hS_pos⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      simp only [h1, h2, ↓reduceDIte] at heq
      have hval : p₁.2.1 * b + p₁.1.1 = p₂.2.1 * b + p₂.1.1 := congrArg Fin.val heq
      have hm1 : p₁.1.1 = p₂.1.1 := by
        have := congrArg (· % b) hval
        rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt p₁.1.2, Nat.mod_eq_of_lt p₂.1.2] at this
      have hq1 : p₁.2.1 = p₂.2.1 := by
        have := congrArg (· / b) hval
        rwa [mul_comm p₁.2.1 b, mul_comm p₂.2.1 b, Nat.mul_add_div hb, Nat.mul_add_div hb,
          Nat.div_eq_of_lt p₁.1.2, Nat.div_eq_of_lt p₂.1.2, add_zero, add_zero] at this
      exact Prod.ext (Fin.ext hm1) (Fin.ext hq1))
    (fun u _ => by
      have hq : u.1 / b < a + 1 :=
        lt_of_lt_of_le (div_lt_cloudSize hb u) (cloudSize_bounds S b _).2
      have hdiv : (u.1 / b) * b + (cloudPart hb u).1 = u.1 := by
        have := Nat.div_add_mod u.1 b; dsimp only [cloudPart]; nlinarith
      refine ⟨(cloudPart hb u, ⟨u.1 / b, hq⟩), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hdiv, u.2]
      · dsimp only; split_ifs with hlt <;> [exact Fin.ext hdiv; exact absurd (by rw [hdiv]; exact u.2) hlt])
    (fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).2
      have hcp : cloudPart hb ⟨p.2.1 * b + p.1.1, h1⟩ = p.1 := Fin.ext (by
        dsimp only [cloudPart]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.2])
      simp only [gPad, h1, ↓reduceDIte, hcp])

/-- **Proposition 5.5 (Spectral Bound for `cloudBlowupGraph`):**
If `N` is an undirected `lamN`-spectral expander on `Fin b` (`0 < b ≤ S`, `0 < dN`), then
`cloudBlowupGraph hb hbS N` is an undirected `(lamN + b / S)`-spectral expander on `Fin S`. -/
theorem hpv24_prop5_5_spectral {S b dN : ℕ} (hb : 0 < b) (hbS : b ≤ S) (hdN : 0 < dN)
    {N : LabelledGraph (Fin b) (Fin dN)} {lamN : ℝ} (hN : IsUndirectedSpectral N lamN) :
    IsUndirectedSpectral (cloudBlowupGraph hb hbS N) (lamN + (b : ℝ) / (S : ℝ)) := by
  have ha_pos : 0 < S / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hS_pos : 0 < S := lt_of_lt_of_le hb hbS
  haveI : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩; haveI : Nonempty (Fin S) := ⟨⟨0, hS_pos⟩⟩
  haveI : Nonempty (Fin dN) := ⟨⟨0, hdN⟩⟩
  haveI : Nonempty (Fin (S / b + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  haveI : Nonempty (Fin ((S / b) * (S / b + 1))) := ⟨⟨0, Nat.mul_pos ha_pos (Nat.succ_pos _)⟩⟩
  have hsym := cloudBlowupGraph_isSymmetricWalk hb hbS hdN hN.1
  let a := S / b
  have h1_le_bs : 1 / ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) / (S : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hS_pos), one_mul]
    have hdiv := Nat.div_add_mod S b; have hmod := Nat.mod_lt S hb
    exact_mod_cast (show S ≤ b * (a + 1) by dsimp only [a]; nlinarith)
  refine ⟨hsym, by linarith [hN.2.1, show (0 : ℝ) ≤ (b : ℝ) / (S : ℝ) by positivity],
    hsym.inRegular, ?_⟩
  intro g hg
  have hsum_g0 : ∑ u : Fin S, g u = 0 := by
    unfold avg at hg; exact (div_eq_zero_iff.mp hg).resolve_right (by simp [hS_pos.ne'])
  let A : Fin S → ℝ := fun u =>
    ∑ v : Fin S, (walkMat N (cloudPart hb u) (cloudPart hb v) / ((a + 1 : ℕ) : ℝ)) * g v
  let B : Fin S → ℝ := fun u =>
    cloudDeficitWeight (S := S) N (cloudPart hb u) *
      ((∑ v ∈ Finset.univ.filter (fun v : Fin S => cloudPart hb v = cloudPart hb u), g v) /
        (cloudSize S b (cloudPart hb u) : ℝ))
  have hwalk_split : ∀ u : Fin S, walk (cloudBlowupGraph hb hbS N) g u = A u + B u := by
    intro u; rw [walk_eq_mulVec]
    simp_rw [walkMat_cloudBlowupGraph hb hbS hdN N u, add_mul, Finset.sum_add_distrib]
    congr 1; simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun v : Fin S => cloudPart hb u = cloudPart hb v) =
        Finset.univ.filter fun v : Fin S => cloudPart hb v = cloudPart hb u := by
      ext v; simp [eq_comm]
    rw [hfilt, ← Finset.mul_sum]; dsimp only [B]; ring
  let gPad : Fin b × Fin (a + 1) → ℝ := fun p =>
    if h : p.2.1 * b + p.1.1 < S then g ⟨p.2.1 * b + p.1.1, h⟩ else 0
  have hgPad_avg0 : avg gPad = 0 := by
    unfold avg
    rw [sum_cloudPad hb hbS g (fun _ y => y) (fun _ => rfl), hsum_g0, zero_div]
  have hA_eq_walk : ∀ u : Fin S, A u = walk (tensorGraph N (completeGraph (Fin (a + 1)))) gPad
      (cloudPart hb u, ⟨u.1 / b, lt_of_lt_of_le (div_lt_cloudSize hb u) (cloudSize_bounds S b _).2⟩) := by
    intro u; rw [walk_eq_mulVec]
    have hterm : ∀ p : Fin b × Fin (a + 1), walkMat (tensorGraph N (completeGraph (Fin (a + 1))))
          (cloudPart hb u, ⟨u.1 / b, lt_of_lt_of_le (div_lt_cloudSize hb u) (cloudSize_bounds S b _).2⟩)
          p * gPad p = (walkMat N (cloudPart hb u) p.1 / ((a + 1 : ℕ) : ℝ)) * gPad p := fun p => by
      rw [walkMat_tensorGraph, walkMat_completeGraph, Fintype.card_fin]; ring
    simp_rw [hterm]
    exact (sum_cloudPad hb hbS g (fun i y => (walkMat N (cloudPart hb u) i / ((a + 1 : ℕ) : ℝ)) * y)
      (fun _ => mul_zero _)).symm
  have hsum_A : ∑ u : Fin S, A u ^ 2 ≤ lamN ^ 2 * ∑ u : Fin S, g u ^ 2 := by
    have htens := tensorGraph_isUndirectedSpectral hN (completeGraph_isUndirectedSpectral (Fin (a + 1)))
    rw [max_eq_left hN.2.1] at htens
    have hspec_pad := htens.2.2.2 gPad hgPad_avg0
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin b × Fin (a + 1)) : ℝ) := by positivity
    unfold avg at hspec_pad
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hcard_pos] at hspec_pad
    let emb : Fin S → Fin b × Fin (a + 1) := fun u =>
      (cloudPart hb u, ⟨u.1 / b, lt_of_lt_of_le (div_lt_cloudSize hb u) (cloudSize_bounds S b _).2⟩)
    have hemb_inj : Function.Injective emb := fun u₁ u₂ h => Fin.ext (by
      have h1 : u₁.1 % b = u₂.1 % b := congrArg (fun p => p.1.1) h
      have h2 : u₁.1 / b = u₂.1 / b := congrArg (fun p => p.2.1) h
      have := Nat.div_add_mod u₁.1 b; have := Nat.div_add_mod u₂.1 b; nlinarith)
    have hsub_A : ∑ u : Fin S, A u ^ 2 ≤
        ∑ p : Fin b × Fin (a + 1), walk (tensorGraph N (completeGraph (Fin (a + 1)))) gPad p ^ 2 :=
      calc ∑ u : Fin S, A u ^ 2
          = ∑ u : Fin S, walk (tensorGraph N (completeGraph (Fin (a + 1)))) gPad (emb u) ^ 2 :=
            Finset.sum_congr rfl fun u _ => by rw [hA_eq_walk u]
        _ = ∑ p ∈ Finset.univ.image emb,
              walk (tensorGraph N (completeGraph (Fin (a + 1)))) gPad p ^ 2 :=
            (Finset.sum_image (f := fun p =>
              walk (tensorGraph N (completeGraph (Fin (a + 1)))) gPad p ^ 2)
              (fun _ _ _ _ h => hemb_inj h)).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have hg_eq := sum_cloudPad hb hbS g (fun _ y => y ^ 2) (fun _ => by norm_num)
    exact hsub_A.trans (by rwa [hg_eq] at hspec_pad)
  have hsum_B := prop5_5_B_l2_le hb hbS hdN N g
  have hS_rpos : (0 : ℝ) < (Fintype.card (Fin S) : ℝ) := by exact_mod_cast Fintype.card_pos
  have havgA : avg (fun u => A u ^ 2) ≤ lamN ^ 2 * avg (fun u => g u ^ 2) := by
    unfold avg; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hsum_A hS_rpos.le
  have havgB : avg (fun u => B u ^ 2) ≤ (1 / ((a + 1 : ℕ) : ℝ)) ^ 2 * avg (fun u => g u ^ 2) := by
    unfold avg; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hsum_B hS_rpos.le
  have havg_g_nn : 0 ≤ avg (fun u => g u ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hsqrtA : Real.sqrt (avg (fun u => A u ^ 2)) ≤ lamN * Real.sqrt (avg (fun u => g u ^ 2)) :=
    (Real.sqrt_le_sqrt havgA).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN.2.1])
  have hsqrtB : Real.sqrt (avg (fun u => B u ^ 2)) ≤
      (1 / ((a + 1 : ℕ) : ℝ)) * Real.sqrt (avg (fun u => g u ^ 2)) :=
    (Real.sqrt_le_sqrt havgB).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
  have htri : Real.sqrt (avg (fun u => walk (cloudBlowupGraph hb hbS N) g u ^ 2)) ≤
      (lamN + (b : ℝ) / (S : ℝ)) * Real.sqrt (avg (fun u => g u ^ 2)) := by
    simp_rw [hwalk_split]
    calc Real.sqrt (avg (fun u => (A u + B u) ^ 2))
        ≤ Real.sqrt (avg (fun u => A u ^ 2)) + Real.sqrt (avg (fun u => B u ^ 2)) :=
          sqrt_avg_add_sq_le A B
      _ ≤ (lamN + 1 / ((a + 1 : ℕ) : ℝ)) * Real.sqrt (avg (fun u => g u ^ 2)) := by linarith
      _ ≤ (lamN + (b : ℝ) / (S : ℝ)) * Real.sqrt (avg (fun u => g u ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  rwa [Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _), mul_pow, Real.sq_sqrt havg_g_nn] at hsq

/-- **Proposition 5.5 (Complete Packaged Cloud Blow-Up for Power-of-Two Cloud Count `b = 2 ^ m`):**
For every `m ≥ 53` and `S ≥ 2 ^ m`, there exist an undirected regular graph `N` on `Fin (2 ^ m)`
of degree `dN < √(2 ^ m)` and an undirected regular graph `Z` on `Fin S` with cloud partition
`p = cloudPart` such that every edge of `Z` satisfies `p (Z.nbr u e) = p u` or
`p (Z.nbr u e) = N.nbr (p u) eN`, and `λ(Z) ≤ (2 ^ m) ^ (-1 / 8) + 2 ^ m / S`. -/
theorem hpv24_prop5_5 {S m : ℕ} (hm : 53 ≤ m) (hbS : 2 ^ m ≤ S) :
    ∃ (dN : ℕ) (N : LabelledGraph (Fin (2 ^ m)) (Fin dN))
      (dZ : ℕ) (Z : LabelledGraph (Fin S) (Fin dZ)),
      0 < dN ∧ 0 < dZ ∧
      dN * dN < 2 ^ m ∧
      (∀ (u : Fin S) (e : Fin dZ),
        cloudPart (Nat.two_pow_pos m) (Z.nbr u e) = cloudPart (Nat.two_pow_pos m) u ∨
        ∃ eN : Fin dN, cloudPart (Nat.two_pow_pos m) (Z.nbr u e) =
          N.nbr (cloudPart (Nat.two_pow_pos m) u) eN) ∧
      IsUndirectedSpectral Z (((2 ^ m : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) +
        ((2 ^ m : ℕ) : ℝ) / (S : ℝ)) := by
  have hb_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  obtain ⟨dN, N, hdN_pos, hdN_sq, _, hN_spec⟩ := hpv24_prop5_4_pow2 hm
  let a := S / 2 ^ m
  have ha_pos : 0 < a := (Nat.le_div_iff_mul_le hb_pos).mpr (by omega)
  let Zraw := cloudBlowupGraph hb_pos hbS N
  let dZ := dN * ((a + 1) * (a * (a + 1)))
  have hdZ_pos : 0 < dZ :=
    Nat.mul_pos hdN_pos (Nat.mul_pos (Nat.succ_pos a) (Nat.mul_pos ha_pos (Nat.succ_pos a)))
  let eLab : Fin dZ ≃ Fin dN × Fin (a + 1) × Fin (a * (a + 1)) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  let Z := relabelEdges Zraw eLab
  haveI : Nonempty (Fin dN) := ⟨⟨0, hdN_pos⟩⟩
  haveI : Nonempty (Fin (a + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  haveI : Nonempty (Fin (a * (a + 1))) := ⟨⟨0, Nat.mul_pos ha_pos (Nat.succ_pos _)⟩⟩
  refine ⟨dN, N, dZ, Z, hdN_pos, hdZ_pos, hdN_sq, ?_, ?_⟩
  · intro u e
    rcases cloudBlowupGraph_cloud_edge hb_pos hbS N u (eLab e) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(eLab e).1, h⟩
  · exact (hpv24_prop5_5_spectral hb_pos hbS hdN_pos hN_spec).relabelEdges eLab

end Proposition55

/-! ## Section 3: Width-Dependent HSG Lower Bound (Lemma 5.3, Claim 5.6, Theorem 5.2) -/

section WidthHSGLowerBound

/-- Linear coordinate indexing `Fin (2 ^ k) → α` of a balanced-tree word `Word α k`. -/
def wordIdx {α : Type} : {k : ℕ} → Word α k → Fin (2 ^ k) → α
  | 0, a, _ => a
  | k + 1, p, i =>
    let q : Word α k × Word α k := p
    if h : i.1 < 2 ^ k then wordIdx q.1 ⟨i.1, h⟩
    else wordIdx q.2 ⟨i.1 - 2 ^ k, by
      have hi : i.1 < 2 ^ k + 2 ^ k := by
        simpa only [pow_succ', two_mul] using i.2
      omega⟩

/-- Inverse construction of a balanced-tree word `Word α k` from a function `Fin (2 ^ k) → α`. -/
def wordOfFn {α : Type} : {k : ℕ} → (Fin (2 ^ k) → α) → Word α k
  | 0, f => f ⟨0, Nat.one_pos⟩
  | k + 1, f =>
    let left : Word α k := wordOfFn fun i : Fin (2 ^ k) =>
      f ⟨i.1, lt_of_lt_of_le i.2 (by rw [pow_succ']; omega)⟩
    let right : Word α k := wordOfFn fun i : Fin (2 ^ k) =>
      f ⟨2 ^ k + i.1, by
        have hi : i.1 < 2 ^ k := i.2
        have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ', two_mul]
        omega⟩
    ((left, right) : Word α k × Word α k)

/-- `wordIdx` is left inverse to `wordOfFn`. -/
theorem wordOfFn_wordIdx {α : Type} :
    ∀ {k : ℕ} (w : Word α k), wordOfFn (wordIdx w) = w
  | 0, _ => rfl
  | k + 1, w => by
    obtain ⟨w₁, w₂⟩ := (w : Word α k × Word α k)
    change ((wordOfFn (fun i : Fin (2 ^ k) =>
        wordIdx (k := k + 1) ((w₁, w₂) : Word α (k + 1)) ⟨i.1, _⟩),
      wordOfFn (fun i : Fin (2 ^ k) =>
        wordIdx (k := k + 1) ((w₁, w₂) : Word α (k + 1)) ⟨2 ^ k + i.1, _⟩)) :
        Word α k × Word α k) = (w₁, w₂)
    have hL : (fun i : Fin (2 ^ k) => wordIdx (k := k + 1) ((w₁, w₂) : Word α (k + 1))
        ⟨i.1, lt_of_lt_of_le i.2 (by rw [pow_succ']; omega)⟩) = wordIdx w₁ := by
      funext i; simp only [wordIdx, i.2, ↓reduceDIte]
    have hR : (fun i : Fin (2 ^ k) => wordIdx (k := k + 1) ((w₁, w₂) : Word α (k + 1))
        ⟨2 ^ k + i.1, by
          have hi := i.2; have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ', two_mul]
          omega⟩) = wordIdx w₂ := by
      funext i
      have hnot : ¬ (2 ^ k + i.1 < 2 ^ k) := by omega
      simp only [wordIdx, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [hL, hR, wordOfFn_wordIdx w₁, wordOfFn_wordIdx w₂]

/-- `wordOfFn` is right inverse to `wordIdx`. -/
theorem wordIdx_wordOfFn {α : Type} :
    ∀ {k : ℕ} (f : Fin (2 ^ k) → α) (i : Fin (2 ^ k)), wordIdx (wordOfFn f) i = f i
  | 0, f, i => by
    have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by have := i.2; omega)
    subst hi; rfl
  | k + 1, f, i => by
    change wordIdx (k := k + 1) ((wordOfFn _, wordOfFn _) : Word α (k + 1)) i = f i
    dsimp only [wordIdx]
    split_ifs with h1
    · rw [wordIdx_wordOfFn (k := k)]
    · rw [wordIdx_wordOfFn (k := k)]
      congr 1; apply Fin.ext; dsimp only; omega

/-- Structural bijection `Word α k ≃ (Fin (2 ^ k) → α)`. -/
def wordIdxEquiv {α : Type} (k : ℕ) : Word α k ≃ (Fin (2 ^ k) → α) where
  toFun := wordIdx
  invFun := wordOfFn
  left_inv := wordOfFn_wordIdx
  right_inv f := funext (wordIdx_wordOfFn f)

/-- Prefix of length `l ≤ 2 ^ k` of `w : Word α k`. -/
def wordPrefix {α : Type} {k l : ℕ} (hl : l ≤ 2 ^ k) (w : Word α k) : Fin l → α :=
  fun i => wordIdx w ⟨i.1, lt_of_lt_of_le i.2 hl⟩

/-- Suffix of length `2 ^ k - l` of `w : Word α k` (`l ≤ 2 ^ k`). -/
def wordSuffix {α : Type} {k l : ℕ} (hl : l ≤ 2 ^ k) (w : Word α k) : Fin (2 ^ k - l) → α :=
  fun j => wordIdx w ⟨l + j.1, by have hj := j.2; omega⟩

/-- Combine an `l`-tuple prefix and `(2 ^ k - l)`-tuple suffix back into `Word α k`. -/
def wordJoin {α : Type} {k l : ℕ} (u : Fin l → α) (v : Fin (2 ^ k - l) → α) : Word α k :=
  wordOfFn fun q : Fin (2 ^ k) =>
    if h : q.1 < l then u ⟨q.1, h⟩
    else v ⟨q.1 - l, by have hq := q.2; omega⟩

/-- Prefix/suffix split equivalence `Word α k ≃ (Fin l → α) × (Fin (2 ^ k - l) → α)` for `l ≤ 2 ^ k`. -/
def wordPrefixSplit {α : Type} {k l : ℕ} (hl : l ≤ 2 ^ k) :
    Word α k ≃ (Fin l → α) × (Fin (2 ^ k - l) → α) where
  toFun w := (wordPrefix hl w, wordSuffix hl w)
  invFun p := wordJoin p.1 p.2
  left_inv w := by
    apply (wordIdxEquiv k).injective
    funext q
    change wordIdx (wordOfFn _) q = wordIdx w q
    rw [wordIdx_wordOfFn]
    by_cases h : q.1 < l
    · simp only [h, ↓reduceDIte, wordPrefix]
    · simp only [h, ↓reduceDIte, wordSuffix]
      congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    ext i
    · change wordIdx (wordOfFn _) ⟨i.1, lt_of_lt_of_le i.2 hl⟩ = p.1 i
      rw [wordIdx_wordOfFn]
      simp only [i.2, ↓reduceDIte]
    · change wordIdx (wordOfFn _) ⟨l + i.1, by have := i.2; omega⟩ = p.2 i
      rw [wordIdx_wordOfFn]
      have hnot : ¬ (l + i.1 < l) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Base-`d` encoding `(Fin l → Fin d) → Fin (d ^ l)` (`∑_{i < l} f i * d ^ i`). -/
def evalBaseD (d : ℕ) : ∀ l : ℕ, (Fin l → Fin d) → ℕ
  | 0, _ => 0
  | l + 1, f =>
    (f ⟨l, Nat.lt_succ_self l⟩).1 * d ^ l + evalBaseD d l (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

/-- `evalBaseD d l f < d ^ l` whenever `0 < d`. -/
theorem evalBaseD_lt {d : ℕ} (hd : 0 < d) : ∀ (l : ℕ) (f : Fin l → Fin d), evalBaseD d l f < d ^ l
  | 0, _ => Nat.one_pos
  | l + 1, f => by
    have ih := evalBaseD_lt hd l (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    have hfl : (f ⟨l, Nat.lt_succ_self l⟩).1 + 1 ≤ d := (f ⟨l, Nat.lt_succ_self l⟩).2
    have hpow : d ^ (l + 1) = d * d ^ l := by rw [pow_succ']
    unfold evalBaseD
    have h1 : (f ⟨l, Nat.lt_succ_self l⟩).1 * d ^ l + d ^ l =
        ((f ⟨l, Nat.lt_succ_self l⟩).1 + 1) * d ^ l := by ring
    have h2 : ((f ⟨l, Nat.lt_succ_self l⟩).1 + 1) * d ^ l ≤ d * d ^ l :=
      Nat.mul_le_mul_right (d ^ l) hfl
    omega

/-- Inverse base-`d` decoding `Fin (d ^ l) → (Fin l → Fin d)`. -/
def unbaseD (d l : ℕ) (hd : 0 < d) (x : Fin (d ^ l)) (i : Fin l) : Fin d :=
  ⟨(x.1 / d ^ i.1) % d, Nat.mod_lt _ hd⟩

/-- Structural bijection `(Fin l → Fin d) ≃ Fin (d ^ l)` for `0 < d`. -/
def baseDEquiv (d l : ℕ) (hd : 0 < d) : (Fin l → Fin d) ≃ Fin (d ^ l) where
  toFun f := ⟨evalBaseD d l f, evalBaseD_lt hd l f⟩
  invFun := unbaseD d l hd
  left_inv := by
    induction l with
    | zero => intro f; funext i; exact Fin.elim0 i
    | succ l ih =>
      intro f
      let f0 : Fin l → Fin d := fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      let top : Fin d := f ⟨l, Nat.lt_succ_self l⟩
      have h0_lt : evalBaseD d l f0 < d ^ l := evalBaseD_lt hd l f0
      have hsum_eq : evalBaseD d (l + 1) f = top.1 * d ^ l + evalBaseD d l f0 := rfl
      funext i; by_cases hi : i.1 < l
      · have hih := congrArg Fin.val (congrFun (ih f0) ⟨i.1, hi⟩)
        apply Fin.ext; change (evalBaseD d (l + 1) f / d ^ i.1) % d = (f i).1
        have hdvd : d ^ (l - i.1) * d ^ i.1 = d ^ l := by rw [← pow_add]; congr 1; omega
        have hsplit : evalBaseD d (l + 1) f =
            (top.1 * d ^ (l - i.1)) * d ^ i.1 + evalBaseD d l f0 := by
          rw [hsum_eq, ← hdvd]; ring
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ l - i.1)
        have hdvd_d : d ∣ top.1 * d ^ (l - i.1) := by
          rw [hm, pow_add, pow_one]; exact dvd_mul_of_dvd_right ⟨d ^ m, by ring⟩ _
        rw [hsplit, mul_comm (top.1 * d ^ (l - i.1)) (d ^ i.1), Nat.mul_add_div (Nat.pow_pos hd),
          Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd_d, zero_add, Nat.mod_mod]
        simpa [f0, unbaseD] using hih
      · have hieq : i = ⟨l, Nat.lt_succ_self l⟩ := Fin.ext (by dsimp only; have := i.2; omega)
        subst hieq; apply Fin.ext
        change (evalBaseD d (l + 1) f / d ^ l) % d = (f ⟨l, Nat.lt_succ_self l⟩).1
        rw [hsum_eq, mul_comm top.1 (d ^ l), Nat.mul_add_div (Nat.pow_pos hd),
          Nat.div_eq_of_lt h0_lt, add_zero, Nat.mod_eq_of_lt top.2]
  right_inv := by
    induction l with
    | zero => intro x; apply Fin.ext; have := x.2; simp only [pow_zero] at this; simp only [evalBaseD]; omega
    | succ l ih =>
      intro x; have hpow_pos : 0 < d ^ l := Nat.pow_pos hd
      have hx_lt : x.1 < d * d ^ l := by simpa [pow_succ'] using x.2
      let r : Fin (d ^ l) := ⟨x.1 % d ^ l, Nat.mod_lt x.1 hpow_pos⟩
      have hrec : (fun i : Fin l => unbaseD d (l + 1) hd x ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
          unbaseD d l hd r := by
        funext i; apply Fin.ext; dsimp only [unbaseD, r]
        have hdiv : d ^ l = d ^ (l - i.1) * d ^ i.1 := by rw [← pow_add]; congr 1; omega
        have hdecomp : x.1 = d ^ i.1 * ((x.1 / d ^ l) * d ^ (l - i.1)) + x.1 % d ^ l := by
          have := Nat.div_add_mod x.1 (d ^ l)
          calc x.1 = d ^ l * (x.1 / d ^ l) + x.1 % d ^ l := this.symm
            _ = (d ^ (l - i.1) * d ^ i.1) * (x.1 / d ^ l) + x.1 % d ^ l := by rw [hdiv]
            _ = _ := by ring
        have hstep : x.1 / d ^ i.1 = (x.1 / d ^ l) * d ^ (l - i.1) + (x.1 % d ^ l) / d ^ i.1 := by
          conv_lhs => rw [hdecomp]; rw [Nat.mul_add_div (Nat.pow_pos hd)]
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ l - i.1)
        have hpow1 : d ^ (l - i.1) = d * d ^ m := by rw [hm, pow_add, pow_one]
        have hdvd_d : d ∣ (x.1 / d ^ l) * d ^ (l - i.1) := by
          rw [hpow1]; exact dvd_mul_of_dvd_right ⟨d ^ m, by ring⟩ _
        rw [hstep, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd_d, zero_add, Nat.mod_mod]
      have hih : evalBaseD d l (unbaseD d l hd r) = r.1 := congrArg Fin.val (ih r)
      apply Fin.ext; dsimp only [evalBaseD]; rw [hrec, hih]
      have htop : (unbaseD d (l + 1) hd x ⟨l, Nat.lt_succ_self l⟩).1 = x.1 / d ^ l :=
        Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hpow_pos).mpr (by nlinarith))
      rw [htop]; dsimp only [r]; linarith [Nat.div_add_mod x.1 (d ^ l)]

/-- Sequential position-indexed permutation branching program built from layer family
`L : ℕ → Layer w Sym`. -/
def seqProg {w : ℕ} {Sym : Type} (L : ℕ → Layer w Sym) : (k offset : ℕ) → Prog w Sym k
  | 0, offset => L offset
  | k + 1, offset => ((seqProg L k offset, seqProg L k (offset + 2 ^ k)) :
      Prog w Sym k × Prog w Sym k)

/-- `seqProg L k offset` is a permutation program whenever every layer `L idx` is a permutation layer. -/
theorem seqProg_isPermProg {w d : ℕ} {L : ℕ → Layer w (Fin d)} (hL : ∀ idx, IsPermLayer (L idx)) :
    ∀ k offset : ℕ, IsPermProg (seqProg L k offset)
  | 0, offset => (isPermProg_zero_iff _).mpr (hL offset)
  | k + 1, offset => (isPermProg_succ_iff _ _).mpr
      ⟨seqProg_isPermProg hL k offset, seqProg_isPermProg hL k (offset + 2 ^ k)⟩

/-- Modular translation layer `(u, v) ↦ ((u + a * d ^ idx) % b, v)` on left block `[0, l)` and
`(u, v) ↦ (u, (v + a * d ^ (idx - 2^k)) % b)` on right block `[2^k, 2^k + l)`. -/
def modCloudLayer (d l b : ℕ) (hb : 0 < b) (k idx : ℕ) : Layer (b * b) (Fin d) :=
  fun st a =>
    let uv := finProdFinEquiv.symm st
    if idx < l then
      finProdFinEquiv (⟨(uv.1.1 + a.1 * d ^ idx) % b, Nat.mod_lt _ hb⟩, uv.2)
    else if 2 ^ k ≤ idx ∧ idx < 2 ^ k + l then
      finProdFinEquiv (uv.1, ⟨(uv.2.1 + a.1 * d ^ (idx - 2 ^ k)) % b, Nat.mod_lt _ hb⟩)
    else st

/-- Translation modulo `b` (`x ↦ (x + c) % b`) is bijective on `Fin b`. -/
theorem mod_add_bijective {b : ℕ} (hb : 0 < b) (c : ℕ) :
    Function.Bijective (fun x : Fin b => (⟨(x.1 + c) % b, Nat.mod_lt _ hb⟩ : Fin b)) := by
  have hdm : b * (c / b) + c % b = c := Nat.div_add_mod c b
  have hc_div : (c / b + 1) * b = c - c % b + b := by
    have : (c / b + 1) * b = b * (c / b) + b := by ring
    omega
  have hc_mod : c % b < b := Nat.mod_lt c hb
  have hcancel : ∀ a : Fin b, ((a.1 + c) % b + (b - c % b)) % b = a.1 ∧
      ((a.1 + (b - c % b)) % b + c) % b = a.1 := fun a =>
    ⟨by calc ((a.1 + c) % b + (b - c % b)) % b
          = (a.1 + c + (b - c % b)) % b := Nat.mod_add_mod _ _ _
        _ = (a.1 + (c / b + 1) * b) % b := by rw [hc_div]; congr 1; omega
        _ = a.1 % b := Nat.add_mul_mod_self_right _ _ _
        _ = a.1 := Nat.mod_eq_of_lt a.2,
     by calc ((a.1 + (b - c % b)) % b + c) % b
          = (a.1 + (b - c % b) + c) % b := Nat.mod_add_mod _ _ _
        _ = (a.1 + (c / b + 1) * b) % b := by rw [hc_div]; congr 1; omega
        _ = a.1 % b := Nat.add_mul_mod_self_right _ _ _
        _ = a.1 := Nat.mod_eq_of_lt a.2⟩
  refine ⟨fun x₁ x₂ h => Fin.ext ?_, fun y => ⟨⟨(y.1 + (b - c % b)) % b, Nat.mod_lt _ hb⟩,
    Fin.ext (hcancel y).2⟩⟩
  have h2 := congrArg (fun t => (t + (b - c % b)) % b) (congrArg Fin.val h)
  rwa [(hcancel x₁).1, (hcancel x₂).1] at h2

/-- Every layer of `modCloudLayer` is a permutation layer (`IsPermLayer`). -/
theorem modCloudLayer_isPermLayer (d l b : ℕ) (hb : 0 < b) (k idx : ℕ) :
    IsPermLayer (modCloudLayer d l b hb k idx) := by
  intro a
  by_cases h1 : idx < l
  · let e : Fin b × Fin b ≃ Fin b × Fin b :=
      Equiv.prodCongr (Equiv.ofBijective _ (mod_add_bijective hb (a.1 * d ^ idx))) (Equiv.refl (Fin b))
    have hfun : (fun st => modCloudLayer d l b hb k idx st a) =
        ⇑((finProdFinEquiv.symm.trans e).trans finProdFinEquiv) := by
      funext st; simp only [modCloudLayer, h1, ↓reduceIte]; rfl
    rw [hfun]; exact Equiv.bijective _
  · by_cases h2 : 2 ^ k ≤ idx ∧ idx < 2 ^ k + l
    · let e : Fin b × Fin b ≃ Fin b × Fin b :=
        Equiv.prodCongr (Equiv.refl (Fin b))
          (Equiv.ofBijective _ (mod_add_bijective hb (a.1 * d ^ (idx - 2 ^ k))))
      have hfun : (fun st => modCloudLayer d l b hb k idx st a) =
          ⇑((finProdFinEquiv.symm.trans e).trans finProdFinEquiv) := by
        funext st; simp only [modCloudLayer, h1, h2, ↓reduceIte, and_self]; rfl
      rw [hfun]; exact Equiv.bijective _
    · have hfun : (fun st => modCloudLayer d l b hb k idx st a) = id := by
        funext st; simp only [modCloudLayer, h1, h2, ↓reduceIte]; rfl
      rw [hfun]; exact Function.bijective_id

/-- Partial weighted sum of symbols across coordinates `[offset, offset + 2 ^ m)` intersecting
`[0, l)`. -/
def leftWindowSum (d l : ℕ) : (m offset : ℕ) → Word (Fin d) m → ℕ
  | 0, offset, a => if offset < l then a.1 * d ^ offset else 0
  | m + 1, offset, p =>
    let q : Word (Fin d) m × Word (Fin d) m := p
    leftWindowSum d l m offset q.1 + leftWindowSum d l m (offset + 2 ^ m) q.2

/-- Sum formula `evalBaseD d l f = ∑ i : Fin l, (f i).1 * d ^ i.1`. -/
theorem evalBaseD_eq_sum (d : ℕ) : ∀ (l : ℕ) (f : Fin l → Fin d),
    evalBaseD d l f = ∑ i : Fin l, (f i).1 * d ^ i.1
  | 0, f => by simp [evalBaseD]
  | l + 1, f => by
    unfold evalBaseD
    rw [evalBaseD_eq_sum d l, Fin.sum_univ_castSucc, add_comm]
    simp only [Fin.val_last, Fin.val_castAdd]
    rfl

/-- Explicit equivalence `Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1))`. -/
def wordSplit2PowEquiv (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) where
  toFun s := match s with
    | Sum.inl q => ⟨q.1, lt_of_lt_of_le q.2 (by rw [pow_succ']; omega)⟩
    | Sum.inr q => ⟨2 ^ m + q.1, by
        have hq := q.2; have hpow : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ', two_mul]
        omega⟩
  invFun q :=
    if h : q.1 < 2 ^ m then Sum.inl ⟨q.1, h⟩
    else Sum.inr ⟨q.1 - 2 ^ m, by
      have hq : q.1 < 2 ^ m + 2 ^ m := by
        simpa only [pow_succ', two_mul] using q.2
      omega⟩
  left_inv s := by
    cases s with
    | inl q => simp [q.2]
    | inr q =>
      have hnot : ¬ (2 ^ m + q.1 < 2 ^ m) := by omega
      simp [hnot]
  right_inv q := by
    by_cases h : q.1 < 2 ^ m
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext; dsimp only; omega

/-- Sum representation of `leftWindowSum d l m offset x` over `q : Fin (2 ^ m)`. -/
theorem leftWindowSum_eq_sum (d l : ℕ) : ∀ (m offset : ℕ) (x : Word (Fin d) m),
    leftWindowSum d l m offset x =
      ∑ q : Fin (2 ^ m), if offset + q.1 < l then (wordIdx x q).1 * d ^ (offset + q.1) else 0
  | 0, offset, a => by
    have hs : (∑ q : Fin (2 ^ 0),
        if offset + q.1 < l then (wordIdx (k := 0) a q).1 * d ^ (offset + q.1) else 0) =
        if offset + 0 < l then (wordIdx (k := 0) a ⟨0, Nat.one_pos⟩).1 * d ^ (offset + 0) else 0 :=
      Finset.sum_eq_single ⟨0, Nat.one_pos⟩
        (fun q _ hne => absurd (Fin.ext (by have hq := q.2; omega)) hne)
        (fun h => absurd (Finset.mem_univ _) h)
    dsimp only [leftWindowSum]
    rw [hs]
    rfl
  | m + 1, offset, p => by
    obtain ⟨x₁, x₂⟩ := (p : Word (Fin d) m × Word (Fin d) m)
    change leftWindowSum d l m offset x₁ + leftWindowSum d l m (offset + 2 ^ m) x₂ = _
    rw [leftWindowSum_eq_sum d l m offset x₁, leftWindowSum_eq_sum d l m (offset + 2 ^ m) x₂]
    symm
    let G : Fin (2 ^ (m + 1)) → ℕ := fun q =>
      if offset + q.1 < l then
        (wordIdx (k := m + 1) ((x₁, x₂) : Word (Fin d) (m + 1)) q).1 * d ^ (offset + q.1)
      else 0
    change ∑ q : Fin (2 ^ (m + 1)), G q = _
    rw [(Fintype.sum_equiv (wordSplit2PowEquiv m)
      (fun s => G (wordSplit2PowEquiv m s)) G (fun _ => rfl)).symm, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun q _ => ?_
      have hval : (wordSplit2PowEquiv m (Sum.inl q)).1 = q.1 := rfl
      have hidx : wordIdx (k := m + 1) ((x₁, x₂) : Word (Fin d) (m + 1))
            (wordSplit2PowEquiv m (Sum.inl q)) =
          wordIdx x₁ q := by
        change wordIdx (k := m + 1) ((x₁, x₂) : Word (Fin d) (m + 1)) ⟨q.1, _⟩ = _
        simp only [wordIdx, q.2, ↓reduceDIte]
      dsimp only [G]
      rw [hval, hidx]
    · refine Finset.sum_congr rfl fun q _ => ?_
      have hval : (wordSplit2PowEquiv m (Sum.inr q)).1 = 2 ^ m + q.1 := rfl
      have hidx : wordIdx (k := m + 1) ((x₁, x₂) : Word (Fin d) (m + 1))
            (wordSplit2PowEquiv m (Sum.inr q)) =
          wordIdx x₂ q := by
        change wordIdx (k := m + 1) ((x₁, x₂) : Word (Fin d) (m + 1)) ⟨2 ^ m + q.1, _⟩ = _
        have hnot : ¬ (2 ^ m + q.1 < 2 ^ m) := by omega
        simp only [wordIdx, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      dsimp only [G]
      rw [hval, hidx, add_assoc]

/-- Exact equivalence between `leftWindowSum d l k 0 w` and `evalBaseD d l (wordPrefix hl w)`. -/
theorem leftWindowSum_eq_evalBaseD {d k l : ℕ} (hl : l ≤ 2 ^ k) (w : Word (Fin d) k) :
    leftWindowSum d l k 0 w = evalBaseD d l (wordPrefix hl w) := by
  rw [leftWindowSum_eq_sum, evalBaseD_eq_sum]
  simp only [zero_add]
  have hfilt : (∑ q : Fin (2 ^ k), if q.1 < l then (wordIdx w q).1 * d ^ q.1 else 0) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ k) => q.1 < l), (wordIdx w q).1 * d ^ q.1 := by
    rw [Finset.sum_filter]
  rw [hfilt]
  symm
  refine Finset.sum_nbij (fun i : Fin l => (⟨i.1, lt_of_lt_of_le i.2 hl⟩ : Fin (2 ^ k)))
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 ^ k) → ℕ) h))
    (fun q hq => ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ => rfl)

/-- Running `seqProg (modCloudLayer d l b hb k)` on any subtree `[offset, offset + 2^m) ⊆ [0, 2^k)`
updates the left modular accumulator by `leftWindowSum d l m offset x` and preserves `v`. -/
theorem run_seqProg_modCloudLayer_left {d l b k : ℕ} (hb : 0 < b) :
    ∀ (m offset : ℕ), offset + 2 ^ m ≤ 2 ^ k →
      ∀ (u v : Fin b) (x : Word (Fin d) m),
        run (seqProg (modCloudLayer d l b hb k) m offset) (finProdFinEquiv (u, v)) x =
          finProdFinEquiv (⟨(u.1 + leftWindowSum d l m offset x) % b, Nat.mod_lt _ hb⟩, v)
  | 0, offset, hm, u, v, a => by
    change modCloudLayer d l b hb k offset (finProdFinEquiv (u, v)) a = _
    have hnot : ¬ (2 ^ k ≤ offset) := by omega
    unfold modCloudLayer
    simp only [Equiv.symm_apply_apply]
    by_cases hlt : offset < l
    · simp only [hlt, ↓reduceIte, leftWindowSum]
    · simp only [hlt, ↓reduceIte, hnot, false_and, leftWindowSum, add_zero, Nat.mod_eq_of_lt u.2]
  | m + 1, offset, hm, u, v, p => by
    obtain ⟨x₁, x₂⟩ := (p : Word (Fin d) m × Word (Fin d) m)
    change run (seqProg (modCloudLayer d l b hb k) m (offset + 2 ^ m))
      (run (seqProg (modCloudLayer d l b hb k) m offset) (finProdFinEquiv (u, v)) x₁) x₂ = _
    have hm1 : offset + 2 ^ m ≤ 2 ^ k := by have := Nat.two_pow_pos m; omega
    have hm2 : offset + 2 ^ m + 2 ^ m ≤ 2 ^ k := by rw [pow_succ'] at hm; omega
    rw [run_seqProg_modCloudLayer_left hb m offset hm1 u v x₁,
      run_seqProg_modCloudLayer_left hb m (offset + 2 ^ m) hm2 _ v x₂]
    congr 1
    refine Prod.ext (Fin.ext ?_) rfl
    change ((u.1 + leftWindowSum d l m offset x₁) % b +
      leftWindowSum d l m (offset + 2 ^ m) x₂) % b =
      (u.1 + (leftWindowSum d l m offset x₁ + leftWindowSum d l m (offset + 2 ^ m) x₂)) % b
    rw [Nat.mod_add_mod, add_assoc]

/-- Running `seqProg (modCloudLayer d l b hb k)` on any subtree `[offset, offset + 2^m)` inside
`[2^k, 2^(k+1))` (`l ≤ 2^k ≤ offset`) updates `v` by `leftWindowSum d l m (offset - 2^k) x`
and preserves `u`. -/
theorem run_seqProg_modCloudLayer_right {d l b k : ℕ} (hb : 0 < b) (hl : l ≤ 2 ^ k) :
    ∀ (m offset : ℕ), 2 ^ k ≤ offset →
      ∀ (u v : Fin b) (x : Word (Fin d) m),
        run (seqProg (modCloudLayer d l b hb k) m offset) (finProdFinEquiv (u, v)) x =
          finProdFinEquiv (u, ⟨(v.1 + leftWindowSum d l m (offset - 2 ^ k) x) % b, Nat.mod_lt _ hb⟩)
  | 0, offset, hm, u, v, a => by
    change modCloudLayer d l b hb k offset (finProdFinEquiv (u, v)) a = _
    have hnotl : ¬ (offset < l) := by omega
    unfold modCloudLayer
    simp only [Equiv.symm_apply_apply, hnotl, ↓reduceIte, hm, true_and]
    by_cases hlt : offset < 2 ^ k + l
    · have hsub : offset - 2 ^ k < l := by omega
      simp only [hlt, ↓reduceIte, leftWindowSum, hsub]
    · have hsub : ¬ (offset - 2 ^ k < l) := by omega
      simp only [hlt, ↓reduceIte, leftWindowSum, hsub, add_zero, Nat.mod_eq_of_lt v.2]
  | m + 1, offset, hm, u, v, p => by
    obtain ⟨x₁, x₂⟩ := (p : Word (Fin d) m × Word (Fin d) m)
    change run (seqProg (modCloudLayer d l b hb k) m (offset + 2 ^ m))
      (run (seqProg (modCloudLayer d l b hb k) m offset) (finProdFinEquiv (u, v)) x₁) x₂ = _
    rw [run_seqProg_modCloudLayer_right hb hl m offset hm u v x₁,
      run_seqProg_modCloudLayer_right hb hl m (offset + 2 ^ m)
        (le_trans hm (Nat.le_add_right _ _)) u _ x₂]
    congr 1
    refine Prod.ext rfl (Fin.ext ?_)
    have hoff : offset + 2 ^ m - 2 ^ k = offset - 2 ^ k + 2 ^ m :=
      Nat.sub_add_comm hm
    change ((v.1 + leftWindowSum d l m (offset - 2 ^ k) x₁) % b +
      leftWindowSum d l m (offset + 2 ^ m - 2 ^ k) x₂) % b =
      (v.1 + (leftWindowSum d l m (offset - 2 ^ k) x₁ +
        leftWindowSum d l m (offset - 2 ^ k + 2 ^ m) x₂)) % b
    rw [hoff, Nat.mod_add_mod, add_assoc]

/-- Exact output state of `seqProg (modCloudLayer d l b hb k) (k + 1) 0` on pair `(w₁, w₂)` from
start state `0`: returns `finProdFinEquiv (evalBaseD(w₁) % b, evalBaseD(w₂) % b)`. -/
theorem run_seqProg_modCloudLayer {d l b k : ℕ} (hb : 0 < b) (hl : l ≤ 2 ^ k)
    (w₁ w₂ : Word (Fin d) k) :
    run (seqProg (modCloudLayer d l b hb k) (k + 1) 0) ⟨0, Nat.mul_pos hb hb⟩
        ((w₁, w₂) : Word (Fin d) k × Word (Fin d) k) =
      finProdFinEquiv
        (⟨evalBaseD d l (wordPrefix hl w₁) % b, Nat.mod_lt _ hb⟩,
         ⟨evalBaseD d l (wordPrefix hl w₂) % b, Nat.mod_lt _ hb⟩) := by
  have h00 : (⟨0, Nat.mul_pos hb hb⟩ : Fin (b * b)) = finProdFinEquiv (⟨0, hb⟩, ⟨0, hb⟩) := by
    apply Fin.ext; simp [finProdFinEquiv]
  change run (seqProg (modCloudLayer d l b hb k) k (0 + 2 ^ k))
    (run (seqProg (modCloudLayer d l b hb k) k 0) ⟨0, Nat.mul_pos hb hb⟩ w₁) w₂ = _
  rw [h00, run_seqProg_modCloudLayer_left hb k 0 (by omega),
    run_seqProg_modCloudLayer_right hb hl k (0 + 2 ^ k) (by omega)]
  congr 1
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · simp only [Nat.add_sub_cancel_left, zero_add, leftWindowSum_eq_evalBaseD hl w₁]
  · simp only [Nat.add_sub_cancel_left, Nat.sub_self, zero_add, leftWindowSum_eq_evalBaseD hl w₂]

/-- Identity permutation layer on `Fin w`. -/
def idLayer (w d : ℕ) : Layer w (Fin d) := fun st _ => st

/-- `idLayer` is a permutation layer. -/
theorem idLayer_isPermLayer (w d : ℕ) : IsPermLayer (idLayer w d) :=
  fun _ => Function.bijective_id

/-- Length-`2 ^ k` all-identity program on `Fin w`. -/
def idProg (w d : ℕ) : (k : ℕ) → Prog w (Fin d) k
  | 0 => idLayer w d
  | k + 1 => ((idProg w d k, idProg w d k) : Prog w (Fin d) k × Prog w (Fin d) k)

/-- `idProg` preserves every state on every input. -/
theorem run_idProg {w d : ℕ} : ∀ (k : ℕ) (s : Fin w) (x : Word (Fin d) k),
    run (idProg w d k) s x = s
  | 0, _, _ => rfl
  | k + 1, s, x => by
    obtain ⟨x₁, x₂⟩ := (x : Word (Fin d) k × Word (Fin d) k)
    change run (idProg w d k) (run (idProg w d k) s x₁) x₂ = s
    rw [run_idProg k s x₁, run_idProg k s x₂]

/-- `idProg` is a permutation program. -/
theorem idProg_isPermProg {w d : ℕ} : ∀ k : ℕ, IsPermProg (idProg w d k)
  | 0 => (isPermProg_zero_iff _).mpr (idLayer_isPermLayer w d)
  | k + 1 => (isPermProg_succ_iff _ _).mpr ⟨idProg_isPermProg k, idProg_isPermProg k⟩

/-- Embed a length-`2 ^ m` program into length `2 ^ k` (`m ≤ k`) by padding with identity
layers on the suffix. -/
def prefixProg {w d : ℕ} : (m k : ℕ) → m ≤ k → Prog w (Fin d) m → Prog w (Fin d) k
  | m, 0, hmk, P =>
    have hm0 : m = 0 := Nat.le_zero.mp hmk
    hm0 ▸ P
  | m, k + 1, hmk, P =>
    if heq : m = k + 1 then heq ▸ P
    else ((prefixProg m k (by omega) P, idProg w d k) : Prog w (Fin d) k × Prog w (Fin d) k)

/-- `prefixProg` preserves `IsPermProg`. -/
theorem prefixProg_isPermProg {w d : ℕ} :
    ∀ (m k : ℕ) (hmk : m ≤ k) {P : Prog w (Fin d) m}, IsPermProg P →
      IsPermProg (prefixProg m k hmk P)
  | m, 0, hmk, P, hP => by
    have hm0 : m = 0 := Nat.le_zero.mp hmk
    subst hm0; exact hP
  | m, k + 1, hmk, P, hP => by
    by_cases heq : m = k + 1
    · subst heq; simp [prefixProg, hP]
    · unfold prefixProg
      simp only [heq, ↓reduceDIte]
      exact (isPermProg_succ_iff _ _).mpr
        ⟨prefixProg_isPermProg m k (by omega) hP, idProg_isPermProg k⟩

/-- Running `prefixProg m k hmk P` depends only on `leftPrefix m k hmk x`. -/
theorem run_prefixProg {w d : ℕ} :
    ∀ (m k : ℕ) (hmk : m ≤ k) (P : Prog w (Fin d) m) (s : Fin w) (x : Word (Fin d) k),
      run (prefixProg m k hmk P) s x = run P s (leftPrefix m k hmk x)
  | m, 0, hmk, P, s, x => by
    have hm0 : m = 0 := Nat.le_zero.mp hmk
    subst hm0; rfl
  | m, k + 1, hmk, P, s, x => by
    by_cases heq : m = k + 1
    · subst heq; simp [prefixProg, leftPrefix]
    · obtain ⟨x₁, x₂⟩ := (x : Word (Fin d) k × Word (Fin d) k)
      unfold prefixProg
      simp only [heq, ↓reduceDIte]
      change run (idProg w d k) (run (prefixProg m k (by omega) P) s x₁) x₂ = _
      rw [run_idProg, run_prefixProg m k (by omega) P s x₁]
      simp [leftPrefix, heq]

/-- Averaging `f (leftPrefix m k hmk x)` over uniform `x : Word (Fin d) k` equals `avg f`
when `0 < d`. -/
theorem avg_leftPrefix_word {d : ℕ} (hd : 0 < d) {m : ℕ} :
    ∀ (k : ℕ) (hmk : m ≤ k) (f : Word (Fin d) m → ℝ),
      avg (fun x : Word (Fin d) k => f (leftPrefix m k hmk x)) = avg f
  | 0, hmk, f => by
    have hm0 : m = 0 := Nat.le_zero.mp hmk
    subst hm0; rfl
  | k + 1, hmk, f => by
    haveI : Nonempty (Word (Fin d) k) := by
      clear f hmk m
      induction k with
      | zero => exact ⟨⟨0, hd⟩⟩
      | succ k ih => obtain ⟨x⟩ := ih; exact ⟨(x, x)⟩
    by_cases heq : m = k + 1
    · subst heq; simp [leftPrefix]
    · have hmk' : m ≤ k := by omega
      have hfun : (fun x : Word (Fin d) k × Word (Fin d) k =>
          f (leftPrefix m (k + 1) hmk x)) =
          fun x : Word (Fin d) k × Word (Fin d) k =>
            f (leftPrefix m k hmk' x.1) := by
        funext x; simp [leftPrefix, heq]
      change avg (fun x : Word (Fin d) k × Word (Fin d) k =>
        f (leftPrefix m (k + 1) hmk x)) = _
      rw [hfun, avg_prod]
      simp_rw [avg_const]
      exact avg_leftPrefix_word hd k hmk' f

/-- Uniform acceptance probability is preserved by `prefixProg`. -/
theorem uniAccept_prefixProg {w d : ℕ} (hd : 0 < d) (m k : ℕ) (hmk : m ≤ k)
    (P : Prog w (Fin d) m) (s : Fin w) (acc : Finset (Fin w)) :
    uniAccept (prefixProg m k hmk P) s acc = uniAccept P s acc := by
  unfold uniAccept
  simp_rw [run_prefixProg m k hmk P s]
  exact avg_leftPrefix_word hd k hmk (fun x => if run P s x ∈ acc then (1 : ℝ) else 0)

/-- `IsHSGPermROBP` is antitone in width `w`: an `ε`-HSG for width `w₂` is also an `ε`-HSG for
any width `w₁ ≤ w₂` (via `padWidthProg`). -/
theorem isHSGPermROBP_mono_width {d₀ ℓ w₁ w₂ : ℕ} (hmw : w₁ ≤ w₂)
    {lam : Fin ℓ → ℝ} {ε : ℝ} (h : IsHSGPermROBP d₀ ℓ lam w₂ ε) :
    IsHSGPermROBP d₀ ℓ lam w₁ ε := by
  intro T hT P hP s acc hacc
  let inj : Fin w₁ ↪ Fin w₂ :=
    ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hmw⟩,
     fun _ _ h => Fin.ext (congrArg (Fin.val : Fin w₂ → ℕ) h)⟩
  let P' : Prog w₂ (Fin d₀) ℓ := padWidthProg hmw P
  let s' : Fin w₂ := inj s
  let acc' : Finset (Fin w₂) := acc.map inj
  have huni' : uniAccept P' s' acc' = uniAccept P s acc := by
    unfold uniAccept; congr 1; funext x
    have hrun : run P' s' x = inj (run P s x) := run_padWidthProg_lt hmw P s x
    rw [hrun]
    simp only [acc', Finset.mem_map, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  have hacc' : ε < uniAccept P' s' acc' := by rwa [huni']
  obtain ⟨z, hz⟩ := h T hT P' (padWidthProg_isPermProg hmw hP) s' acc' hacc'
  refine ⟨z, ?_⟩
  have hrun : run P' s' (T.gen z) = inj (run P s (T.gen z)) :=
    run_padWidthProg_lt hmw P s (T.gen z)
  rw [hrun] at hz
  simpa [acc'] using hz

/-- Concrete degree profile for `singleGraphTower d ℓ r dR`: complete graphs `d ^ (2 ^ j)` at
levels `j < r`, degree `dR` at level `r`, and complete graphs at levels `j > r`. -/
def singleGraphDeg (d ℓ : ℕ) (r : Fin ℓ) (dR : ℕ) (j : Fin ℓ) : ℕ :=
  if j.1 < r.1 then d ^ (2 ^ j.1)
  else if j.1 = r.1 then dR
  else (d ^ (2 ^ r.1) * dR) ^ (2 ^ (j.1 - (r.1 + 1)))

/-- Every degree in `singleGraphDeg` is positive when `0 < d` and `0 < dR`. -/
theorem singleGraphDeg_pos {d ℓ : ℕ} (hd : 0 < d) (r : Fin ℓ) {dR : ℕ} (hdR : 0 < dR)
    (j : Fin ℓ) : 0 < singleGraphDeg d ℓ r dR j := by
  unfold singleGraphDeg
  split_ifs
  · exact Nat.pow_pos hd
  · exact hdR
  · exact Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hd) hdR)

/-- Seed cardinality at levels `k ≤ r.1` for `singleGraphDeg`. -/
theorem card_seed_singleGraphDeg_le {d ℓ : ℕ} (r : Fin ℓ) (dR : ℕ) :
    ∀ k : ℕ, k ≤ r.1 →
      Fintype.card (Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) k) = d ^ (2 ^ k)
  | 0, _ => by simp [Seed.card_zero]
  | k + 1, hk => by
    have hkℓ : k < ℓ := lt_of_lt_of_le (by omega) r.2.le
    rw [Seed.card_succ, card_seed_singleGraphDeg_le r dR k (by omega),
      card_extLab_of_lt (singleGraphDeg d ℓ r dR) ⟨k, hkℓ⟩]
    have hlt : k < r.1 := by omega
    simp only [singleGraphDeg, hlt, ↓reduceIte, ← pow_add, pow_succ, mul_two]

/-- Seed cardinality at levels `r.1 + 1 ≤ k ≤ ℓ` for `singleGraphDeg`. -/
theorem card_seed_singleGraphDeg_ge {d ℓ : ℕ} (r : Fin ℓ) (dR : ℕ) :
    ∀ k : ℕ, r.1 + 1 ≤ k → k ≤ ℓ →
      Fintype.card (Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) k) =
        (d ^ (2 ^ r.1) * dR) ^ (2 ^ (k - (r.1 + 1))) := by
  intro k hkr hkℓ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkr
  induction m with
  | zero =>
    simp only [add_zero, Nat.sub_self, pow_zero, pow_one]
    rw [Seed.card_succ, card_seed_singleGraphDeg_le r dR r.1 le_rfl,
      card_extLab_of_lt (singleGraphDeg d ℓ r dR) r]
    simp [singleGraphDeg]
  | succ m ih =>
    have hstep_lt : r.1 + 1 + m < ℓ := by omega
    have hnotlt : ¬ (r.1 + 1 + m < r.1) := by omega
    have hne : r.1 + 1 + m ≠ r.1 := by omega
    rw [show r.1 + 1 + (m + 1) = (r.1 + 1 + m) + 1 by omega, Seed.card_succ,
      ih (by omega) (by omega),
      card_extLab_of_lt (singleGraphDeg d ℓ r dR) ⟨r.1 + 1 + m, hstep_lt⟩]
    simp only [singleGraphDeg, hnotlt, hne, ↓reduceIte,
      show r.1 + 1 + m - (r.1 + 1) = m by omega,
      show r.1 + 1 + m + 1 - (r.1 + 1) = m + 1 by omega, ← pow_add, pow_succ, mul_two]

/-- Concrete equivalence `extLab ℓ (singleGraphDeg d ℓ r dR) k ≃ Word (Fin d) k` for `k < r.1`. -/
noncomputable def singleGraphExtEquivWord {d ℓ : ℕ} (hd : 0 < d) (r : Fin ℓ) (dR : ℕ)
    (k : ℕ) (hk : k < r.1) :
    extLab ℓ (singleGraphDeg d ℓ r dR) k ≃ Word (Fin d) k :=
  have hkℓ : k < ℓ := lt_of_lt_of_le hk r.2.le
  have hdeg : singleGraphDeg d ℓ r dR ⟨k, hkℓ⟩ = d ^ (2 ^ k) := by
    simp [singleGraphDeg, hk]
  (extLabEquiv (singleGraphDeg d ℓ r dR) ⟨k, hkℓ⟩).trans
    ((finCongr hdeg).trans ((baseDEquiv d (2 ^ k) hd).symm.trans (wordIdxEquiv k).symm))

/-- Concrete equivalence `Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) k ≃ Word (Fin d) k`
for all `k ≤ r.1`. -/
noncomputable def singleGraphSeedEquivWord {d ℓ : ℕ} (hd : 0 < d) (r : Fin ℓ) (dR : ℕ) :
    (k : ℕ) → k ≤ r.1 →
      Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) k ≃ Word (Fin d) k
  | 0, _ => Equiv.refl (Fin d)
  | k + 1, hk =>
    Equiv.prodCongr (singleGraphSeedEquivWord hd r dR k (by omega))
      (singleGraphExtEquivWord hd r dR k (by omega))

/-- **Single-level arbitrary-graph INW tower (`singleGraphTower`):**
Places complete graphs on all levels `j ≠ r` and the transported graph `Hr` on level `r`,
ensuring `T.genAt r.1` coincides with `singleGraphSeedEquivWord hd r dR r.1 le_rfl`. -/
noncomputable def singleGraphTower {d ℓ : ℕ} (hd : 0 < d) (r : Fin ℓ) {dR : ℕ} (hdR : 0 < dR)
    (Hr : LabelledGraph (Word (Fin d) r.1) (Fin dR)) : INWGraphTower d ℓ where
  deg := singleGraphDeg d ℓ r dR
  deg_pos := singleGraphDeg_pos hd r hdR
  graph j :=
    if hlt : j.1 < r.1 then
      let e : Fin (singleGraphDeg d ℓ r dR j) ≃
          Fin (Fintype.card (Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) j.1)) :=
        (((extLabEquiv (singleGraphDeg d ℓ r dR) j).symm.trans
          (singleGraphExtEquivWord hd r dR j.1 hlt)).trans
          (singleGraphSeedEquivWord hd r dR j.1 hlt.le).symm).trans
          (Fintype.equivFin _)
      relabelEdges (completeGraph _) e
    else if heq : j.1 = r.1 then
      have hdj : singleGraphDeg d ℓ r dR j = dR := by simp [singleGraphDeg, hlt, heq]
      relabelEdges
        (Hr.transport ((singleGraphSeedEquivWord hd r dR r.1 le_rfl).symm.trans
          (Equiv.cast (congrArg (fun m => Seed (Fin d) _ m) heq.symm))))
        (finCongr hdj)
    else
      have hEq : Fintype.card (Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) j.1) =
          singleGraphDeg d ℓ r dR j := by
        rw [card_seed_singleGraphDeg_ge r dR j.1 (by omega) j.2.le]
        simp [singleGraphDeg, hlt, heq]
      relabelEdges (completeGraph _) (finCongr hEq.symm)

/-- Helper: edge neighbor on level `k < r.1` of `singleGraphTower`. -/
private theorem singleGraphTower_nbr_lt {d ℓ : ℕ} (hd : 0 < d) (r : Fin ℓ)
    {dR : ℕ} (hdR : 0 < dR) (Hr : LabelledGraph (Word (Fin d) r.1) (Fin dR))
    {k : ℕ} (hk : k < r.1) (hkℓ : k < ℓ)
    (z₁ : Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) k)
    (e : extLab ℓ (singleGraphDeg d ℓ r dR) k) :
    ((singleGraphTower hd r hdR Hr).graph ⟨k, hkℓ⟩).nbr z₁
        (extLabEquiv (singleGraphDeg d ℓ r dR) ⟨k, hkℓ⟩ e) =
      (singleGraphSeedEquivWord hd r dR k hk.le).symm
        (singleGraphExtEquivWord hd r dR k hk e) := by
  dsimp only [singleGraphTower, relabelEdges, completeGraph]
  simp only [hk, ↓reduceDIte, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- On `singleGraphTower`, every prefix level `k ≤ r.1` satisfies
`T.genAt k _ z = singleGraphSeedEquivWord hd r dR k _ z`. -/
theorem singleGraphTower_genAt_le {d ℓ : ℕ} (hd : 0 < d) (r : Fin ℓ) {dR : ℕ} (hdR : 0 < dR)
    (Hr : LabelledGraph (Word (Fin d) r.1) (Fin dR)) :
    ∀ (k : ℕ) (hk : k ≤ r.1) (z : Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) k),
      (singleGraphTower hd r hdR Hr).genAt k (hk.trans r.2.le) z =
        singleGraphSeedEquivWord hd r dR k hk z
  | 0, _, _ => rfl
  | k + 1, hk, z => by
    have hk' : k < r.1 := by omega
    have hkℓ : k < ℓ := lt_of_lt_of_le hk' r.2.le
    obtain ⟨z₁, e⟩ := (z : Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) k ×
      extLab ℓ (singleGraphDeg d ℓ r dR) k)
    have hnbr := singleGraphTower_nbr_lt hd r hdR Hr hk' hkℓ z₁ e
    have hstep : (singleGraphTower hd r hdR Hr).genAt (k + 1) (hk.trans r.2.le) (z₁, e) =
        (((singleGraphTower hd r hdR Hr).genAt k (hk'.le.trans r.2.le) z₁,
          (singleGraphTower hd r hdR Hr).genAt k (hk'.le.trans r.2.le)
            (((singleGraphTower hd r hdR Hr).graph ⟨k, hkℓ⟩).nbr z₁
              (extLabEquiv (singleGraphTower hd r hdR Hr).deg ⟨k, hkℓ⟩ e))) :
          Word (Fin d) (k + 1)) := rfl
    change (singleGraphTower hd r hdR Hr).genAt (k + 1) (hk.trans r.2.le) (z₁, e) = _
    rw [hstep, singleGraphTower_genAt_le hd r hdR Hr k hk'.le z₁]
    have hR : (singleGraphTower hd r hdR Hr).genAt k (hk'.le.trans r.2.le)
          (((singleGraphTower hd r hdR Hr).graph ⟨k, hkℓ⟩).nbr z₁
            (extLabEquiv (singleGraphTower hd r hdR Hr).deg ⟨k, hkℓ⟩ e)) =
        singleGraphExtEquivWord hd r dR k hk' e :=
      (congrArg ((singleGraphTower hd r hdR Hr).genAt k (hk'.le.trans r.2.le)) hnbr).trans
        ((singleGraphTower_genAt_le hd r hdR Hr k hk'.le _).trans (Equiv.apply_symm_apply _ _))
    exact Prod.ext rfl hR

/-- Top-level `(r.1 + 1)`-prefix generated by `singleGraphTower`: for every seed `z`, the pair
`(x, y) := leftPrefix (r.1 + 1) ℓ r.2 (T.gen z)` has `y = Hr.nbr x e'` for some `e' : Fin dR`. -/
theorem singleGraphTower_leftPrefix {d ℓ : ℕ} (hd : 0 < d) (r : Fin ℓ) {dR : ℕ} (hdR : 0 < dR)
    (Hr : LabelledGraph (Word (Fin d) r.1) (Fin dR))
    (z : Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) ℓ) :
    ∃ (x : Word (Fin d) r.1) (e' : Fin dR),
      leftPrefix (r.1 + 1) ℓ r.2 ((singleGraphTower hd r hdR Hr).gen z) =
        ((x, Hr.nbr x e') : Word (Fin d) (r.1 + 1)) := by
  have hprefix_aux : ∀ (m k : ℕ) (hm : k = r.1 + 1 + m) (hk : k ≤ ℓ)
      (w : Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) k),
      ∃ p : Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) (r.1 + 1),
        leftPrefix (r.1 + 1) k (by omega) ((singleGraphTower hd r hdR Hr).genAt k hk w) =
          (singleGraphTower hd r hdR Hr).genAt (r.1 + 1) r.2 p := by
    intro m
    induction m with
    | zero =>
      intro k hm hk w
      subst hm
      exact ⟨w, by simp [leftPrefix]⟩
    | succ m ih =>
      intro k hm hk w
      subst hm
      obtain ⟨w₁, _⟩ := (w : Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) (r.1 + 1 + m) ×
        extLab ℓ (singleGraphDeg d ℓ r dR) (r.1 + 1 + m))
      obtain ⟨p, hp⟩ := ih (r.1 + 1 + m) rfl (by omega) w₁
      refine ⟨p, ?_⟩
      change leftPrefix (r.1 + 1) (r.1 + 1 + m + 1) (by omega)
        (((singleGraphTower hd r hdR Hr).genAt (r.1 + 1 + m) (by omega) w₁, _) :
          Word (Fin d) (r.1 + 1 + m + 1)) = _
      simp only [leftPrefix, show r.1 + 1 ≠ r.1 + 1 + m + 1 by omega, ↓reduceDIte]
      exact hp
  obtain ⟨⟨z₁, e⟩, hp⟩ := hprefix_aux (ℓ - (r.1 + 1)) ℓ (by have := r.2; omega) le_rfl z
  have hgen1 : (singleGraphTower hd r hdR Hr).genAt (r.1 + 1) r.2 (z₁, e) =
      (((singleGraphTower hd r hdR Hr).genAt r.1 r.2.le z₁,
        (singleGraphTower hd r hdR Hr).genAt r.1 r.2.le
          (((singleGraphTower hd r hdR Hr).graph r).nbr z₁
            (extLabEquiv (singleGraphTower hd r hdR Hr).deg r e))) :
        Word (Fin d) (r.1 + 1)) := rfl
  have hlt_false : ¬ (r.1 < r.1) := lt_irrefl r.1
  have hdeg : singleGraphDeg d ℓ r dR r = dR := by simp [singleGraphDeg]
  let e' : Fin dR := finCongr hdeg (extLabEquiv (singleGraphDeg d ℓ r dR) r e)
  have hnbr_r : ((singleGraphTower hd r hdR Hr).graph r).nbr z₁
        (extLabEquiv (singleGraphTower hd r hdR Hr).deg r e) =
      (singleGraphSeedEquivWord hd r dR r.1 le_rfl).symm
        (Hr.nbr (singleGraphSeedEquivWord hd r dR r.1 le_rfl z₁) e') := by
    dsimp only [singleGraphTower, relabelEdges]
    simp only [hlt_false, ↓reduceDIte, LabelledGraph.transport, Equiv.trans_apply,
      Equiv.symm_trans_apply, Equiv.cast_apply, Equiv.apply_symm_apply]
    rfl
  refine ⟨singleGraphSeedEquivWord hd r dR r.1 le_rfl z₁, e', ?_⟩
  change leftPrefix (r.1 + 1) ℓ r.2
      ((singleGraphTower hd r hdR Hr).genAt ℓ le_rfl z) = _
  refine hp.trans (hgen1.trans ?_)
  have hL := singleGraphTower_genAt_le hd r hdR Hr r.1 le_rfl z₁
  have hR : (singleGraphTower hd r hdR Hr).genAt r.1 r.2.le
        (((singleGraphTower hd r hdR Hr).graph r).nbr z₁
          (extLabEquiv (singleGraphTower hd r hdR Hr).deg r e)) =
      Hr.nbr (singleGraphSeedEquivWord hd r dR r.1 le_rfl z₁) e' :=
    (congrArg ((singleGraphTower hd r hdR Hr).genAt r.1 r.2.le) hnbr_r).trans
      ((singleGraphTower_genAt_le hd r hdR Hr r.1 le_rfl _).trans (Equiv.apply_symm_apply _ _))
  exact Prod.ext hL hR

/-- `singleGraphTower` satisfies any nonnegative constraint `lam` with `IsUndirectedSpectral Hr (lam r)`. -/
theorem singleGraphTower_satisfiesConstraint {d ℓ : ℕ} (hd : 0 < d) (r : Fin ℓ)
    {dR : ℕ} (hdR : 0 < dR) {Hr : LabelledGraph (Word (Fin d) r.1) (Fin dR)}
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ j, 0 ≤ lam j) (hHr : IsUndirectedSpectral Hr (lam r)) :
    SatisfiesConstraint (singleGraphTower hd r hdR Hr) lam := by
  intro j
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nonempty (Fin dR) := ⟨⟨0, hdR⟩⟩
  haveI : ∀ m, Nonempty (extLab ℓ (singleGraphDeg d ℓ r dR) m) :=
    extLabNonempty (singleGraphDeg_pos hd r hdR)
  haveI : Nonempty (Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) j.1) := inferInstance
  change IsUndirectedSpectral ((singleGraphTower hd r hdR Hr).graph j) (lam j)
  dsimp only [singleGraphTower]
  split_ifs with hlt heq
  · exact ((completeGraph_isUndirectedSpectral _).relabelEdges _).mono (hlam0 j)
  · have hjr : j = r := Fin.ext heq
    subst hjr
    exact (hHr.transport _).relabelEdges _
  · exact ((completeGraph_isUndirectedSpectral _).relabelEdges _).mono (hlam0 j)

/-- Real power rewrite `((2 ^ n : ℕ) : ℝ) ^ p = (2 : ℝ) ^ ((n : ℝ) * p)`. -/
theorem rpow_two_pow_cast (n : ℕ) (p : ℝ) :
    ((2 ^ n : ℕ) : ℝ) ^ p = (2 : ℝ) ^ ((n : ℝ) * p) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- Base-2 logarithm of `2 ^ k` equals `k`. -/
theorem logb2_two_pow_nat (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; simp

private theorem nonempty_seed_of_one {ℓ : ℕ} {deg : Fin ℓ → ℕ}
    (hpos : ∀ j, 0 < deg j) : ∀ k : ℕ, Nonempty (Seed (Fin 1) (extLab ℓ deg) k)
  | 0 => ⟨⟨0, Nat.one_pos⟩⟩
  | k + 1 => haveI := extLabNonempty hpos k; ⟨((nonempty_seed_of_one hpos k).some, Classical.arbitrary _)⟩

/-- Explicit `[F-HPV24-5]` witness: for `d = 1` (`[1]` singleton alphabet), every `INWGraphTower`
has unique seed and output (`sINW = 0`) and trivially `0`-fools every program, making `Lemma 5.3`
false at `d = 1`. -/
theorem hpv24_erratum_f5_d1_hsg (ℓ w : ℕ) (lam : Fin ℓ → ℝ) (hlam0 : ∀ i, 0 ≤ lam i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    FoolsPermROBP 1 ℓ lam w 0 ∧ (0 < w → IsHSGPermROBP 1 ℓ lam w ε) ∧ sINW 1 ℓ lam = 0 := by
  have huniv_word : ∀ {k : ℕ} (x y : Word (Fin 1) k), x = y := by
    intro k; induction k with
    | zero => intro x y; exact Fin.ext (by have := (x : Fin 1).2; have := (y : Fin 1).2; omega)
    | succ k ih =>
      intro x y
      obtain ⟨x₁, x₂⟩ := (x : Word (Fin 1) k × Word (Fin 1) k)
      obtain ⟨y₁, y₂⟩ := (y : Word (Fin 1) k × Word (Fin 1) k)
      exact Prod.ext (ih x₁ y₁) (ih x₂ y₂)
  haveI : Subsingleton (Word (Fin 1) ℓ) := ⟨fun x y => huniv_word x y⟩
  have hnon_word : ∀ k : ℕ, Nonempty (Word (Fin 1) k) := by
    intro k; induction k with
    | zero => exact ⟨⟨0, Nat.one_pos⟩⟩
    | succ k ih => obtain ⟨x⟩ := ih; exact ⟨(x, x)⟩
  haveI : Nonempty (Word (Fin 1) ℓ) := hnon_word ℓ
  refine ⟨fun T _ P _ s acc => ?_, fun _ T _ P _ s acc hacc => ?_, ?_⟩
  · haveI := nonempty_seed_of_one T.deg_pos ℓ
    have hg : T.genAccept P s acc =
        if run P s (Classical.arbitrary _) ∈ acc then (1 : ℝ) else 0 := by
      unfold INWGraphTower.genAccept
      simp_rw [fun z => Subsingleton.elim (T.gen z) (Classical.arbitrary _)]; exact avg_const _
    have hu : uniAccept P s acc =
        if run P s (Classical.arbitrary _) ∈ acc then (1 : ℝ) else 0 := by
      unfold uniAccept
      simp_rw [fun x => Subsingleton.elim x (Classical.arbitrary _)]; exact avg_const _
    rw [hg, hu, sub_self, abs_zero]
  · haveI := nonempty_seed_of_one T.deg_pos ℓ
    let z₀ := Classical.arbitrary (Seed (Fin 1) (extLab ℓ T.deg) ℓ)
    refine ⟨z₀, ?_⟩
    by_contra hmiss
    have hu0 : uniAccept P s acc = 0 := by
      unfold uniAccept
      rw [show (fun x : Word (Fin 1) ℓ => if run P s x ∈ acc then (1 : ℝ) else 0) = fun _ => 0 from
        funext fun x => by rw [Subsingleton.elim x (T.gen z₀)]; simp [hmiss], avg_const 0]
    linarith
  · apply le_antisymm
    · refine csInf_le ⟨0, fun _ ⟨T, _, hs⟩ => hs ▸ T.seedLen_nonneg Nat.one_pos⟩
        ⟨completeTower 1 ℓ Nat.one_pos, completeTower_satisfiesConstraint Nat.one_pos hlam0, ?_⟩
      unfold INWGraphTower.seedLen
      rw [(completeTower 1 ℓ Nat.one_pos).seedCard_eq_prod]; simp [completeTower]
    · exact le_sINW_of_forall Nat.one_pos hlam0 fun T _ => T.seedLen_nonneg Nat.one_pos

/-- Monotonicity helper: `2 ^ k ≤ w` implies `k ≤ Nat.log 2 w`. -/
theorem log2_ge_of_pow_le {k w : ℕ} (h : 2 ^ k ≤ w) : k ≤ Nat.log 2 w :=
  Nat.le_log_of_pow_le (by norm_num) h

/-- Monotonicity of base-2 powers. -/
theorem two_pow_le_two_pow {a b : ℕ} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right Nat.one_lt_two.le hab

private theorem two_pow_mul_self_eq {a b : ℕ} (h : a + a = b) : 2 ^ a * 2 ^ a = 2 ^ b := by
  rw [← pow_add, h]

/-- Unified natural-number parameter selection for `Lemma 5.3` across both `d ≤ w` (Case 1)
and `w < d` (Case 2), routing BOTH through `Prop 5.5` with power-of-2 cloud count `b = 2 ^ m`
(`80 ≤ m`, `b ^ 4 ≤ d ^ l`, `b * b ≤ w`, `w ≤ b ^ 9`) so non-power-of-2 alphabets `[F-HPV24-7]`
require zero separate case logic. -/
theorem exists_width_cloud_params {d w r : ℕ} (hd : 2 ≤ d) (hw : 2 ^ 640 ≤ w)
    (_hr : 1 ≤ r) (hlogw : Nat.log 2 w ≤ 2 ^ (r - 1)) :
    ∃ l m : ℕ, 1 ≤ l ∧ l ≤ 2 ^ (r - 1) ∧ 80 ≤ m ∧
      (2 ^ m) ^ 4 ≤ d ^ l ∧ 2 ^ m * 2 ^ m ≤ w ∧ w ≤ (2 ^ m) ^ 9 := by
  have hw_pos : w ≠ 0 := ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_two_pow.trans hw))
  have hlogw_ge : 640 ≤ Nat.log 2 w := log2_ge_of_pow_le hw
  by_cases hdw : d ≤ w
  · let l := Nat.log d w; let S := d ^ l; let m := Nat.log 2 S / 4
    have hl_ge1 : 1 ≤ l := Nat.le_log_of_pow_le (by omega : 1 < d) (by simpa using hdw)
    have hS_le_w : S ≤ w := Nat.pow_log_le_self d hw_pos
    have hw_lt_S2 : w < S * S := by
      have h2 : d ≤ S := (pow_one d).symm.trans_le (Nat.pow_le_pow_right (by omega) hl_ge1)
      have h1 : w < d ^ (Nat.log d w + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < d) w
      rw [pow_succ'] at h1
      exact h1.trans_le (Nat.mul_le_mul_right S h2)
    have hl_le : l ≤ 2 ^ (r - 1) :=
      (Nat.le_log_of_pow_le (by omega) ((Nat.pow_le_pow_left hd l).trans hS_le_w)).trans hlogw
    have hS_gt_320 : 2 ^ 320 < S := by
      by_contra hle; push Not at hle
      have h1 : S * S ≤ 2 ^ 640 := (Nat.mul_le_mul hle hle).trans_eq (two_pow_mul_self_eq (by norm_num))
      exact absurd hw_lt_S2 (Nat.not_lt.mpr (h1.trans hw))
    have hlogS : 320 ≤ Nat.log 2 S := log2_ge_of_pow_le hS_gt_320.le
    have hS_pos : S ≠ 0 := ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_two_pow.trans hS_gt_320.le))
    clear hw hS_gt_320
    have hm4 : (2 ^ m) ^ 4 ≤ S := by
      rw [← pow_mul, mul_comm m 4]
      exact (two_pow_le_two_pow (by omega : 4 * m ≤ Nat.log 2 S)).trans (Nat.pow_log_le_self 2 hS_pos)
    have hbb_le : 2 ^ m * 2 ^ m ≤ w :=
      ((by rw [← pow_two]; exact Nat.pow_le_pow_right Nat.one_le_two_pow (by omega) :
        2 ^ m * 2 ^ m ≤ (2 ^ m) ^ 4).trans hm4).trans hS_le_w
    have hw_le_b9 : w ≤ (2 ^ m) ^ 9 := by
      have hS_lt2 := (Nat.lt_pow_succ_log_self (by omega : 1 < 2) S).le.trans
        (two_pow_le_two_pow (by omega : Nat.log 2 S + 1 ≤ 4 * m + 4))
      calc w ≤ S * S := hw_lt_S2.le
        _ ≤ 2 ^ (4 * m + 4) * 2 ^ (4 * m + 4) := Nat.mul_le_mul hS_lt2 hS_lt2
        _ = 2 ^ (8 * m + 8) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ (9 * m) := two_pow_le_two_pow (by omega)
        _ = (2 ^ m) ^ 9 := by rw [← pow_mul, mul_comm]
    exact ⟨l, m, hl_ge1, hl_le, by omega, hm4, hbb_le, hw_le_b9⟩
  · push Not at hdw; let m := Nat.log 2 w / 8
    have h8m : (2 ^ m) ^ 8 ≤ w := by
      rw [← pow_mul, mul_comm m 8]
      exact (two_pow_le_two_pow (by omega : 8 * m ≤ Nat.log 2 w)).trans (Nat.pow_log_le_self 2 hw_pos)
    have hm4 : (2 ^ m) ^ 4 ≤ d ^ 1 := by
      rw [pow_one]
      exact ((Nat.pow_le_pow_right Nat.one_le_two_pow (by omega) :
        (2 ^ m) ^ 4 ≤ (2 ^ m) ^ 8).trans h8m).trans hdw.le
    have hbb_le : 2 ^ m * 2 ^ m ≤ w :=
      (by rw [← pow_two]; exact Nat.pow_le_pow_right Nat.one_le_two_pow (by omega) :
        2 ^ m * 2 ^ m ≤ (2 ^ m) ^ 8).trans h8m
    have hw_le_b9 : w ≤ (2 ^ m) ^ 9 :=
      ((Nat.lt_pow_succ_log_self (by omega : 1 < 2) w).le.trans
        (two_pow_le_two_pow (by omega : Nat.log 2 w + 1 ≤ 9 * m))).trans_eq
        (by rw [← pow_mul, mul_comm])
    exact ⟨1, m, le_rfl, Nat.one_le_two_pow, by omega, hm4, hbb_le, hw_le_b9⟩

/-- Analytic comparison helper for `Lemma 5.3`: when `80 ≤ m`, `b = 2 ^ m`, `b ^ 4 ≤ S`,
`w ≤ b ^ 9`, and `dN ^ 2 < b`, both the `Prop 5.5` spectral bound and the uniform non-edge accept
deficit `8 / √b` are strictly below `(w : ℝ) ^ (-(1 / 80 : ℝ))`. -/
theorem width_cloud_rpow_bounds {m S w dN : ℕ} (hm : 80 ≤ m) (hS : (2 ^ m) ^ 4 ≤ S)
    (hw_pos : 0 < w) (hw : w ≤ (2 ^ m) ^ 9) (hdN : dN * dN < 2 ^ m) :
    ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 80 : ℝ)) ≥ (2 : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) ∧
      ((2 ^ m : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) + ((2 ^ m : ℕ) : ℝ) / (S : ℝ) ≤
        (w : ℝ) ^ (-(1 / 80 : ℝ)) ∧
      (8 : ℝ) * (dN : ℝ) / ((2 ^ m : ℕ) : ℝ) < (w : ℝ) ^ (-(1 / 80 : ℝ)) := by
  let b : ℕ := 2 ^ m
  have hb_ge_80 : ((2 ^ 80 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast two_pow_le_two_pow hm
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := le_trans (by norm_num) hb_ge_80
  have hw_pos_r : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
  have hw_le_b9 : (w : ℝ) ≤ (b : ℝ) ^ (9 : ℕ) := by
    simpa only [Nat.cast_pow] using (show (w : ℝ) ≤ ((b ^ 9 : ℕ) : ℝ) by exact_mod_cast hw)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by
    exact_mod_cast (Nat.one_le_pow _ _ (Nat.two_pow_pos m)).trans hS
  have hS_ge_b4 : (b : ℝ) ^ 4 ≤ (S : ℝ) := by exact_mod_cast hS
  have hbw : (b : ℝ) ^ (-(9 / 80 : ℝ)) ≤ (w : ℝ) ^ (-(1 / 80 : ℝ)) := by
    have hrpow : (w : ℝ) ^ (1 / 80 : ℝ) ≤ (b : ℝ) ^ (9 / 80 : ℝ) :=
      calc (w : ℝ) ^ (1 / 80 : ℝ) ≤ ((b : ℝ) ^ (9 : ℕ)) ^ (1 / 80 : ℝ) :=
            Real.rpow_le_rpow hw_pos_r.le hw_le_b9 (by norm_num)
        _ = (b : ℝ) ^ (9 / 80 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]; norm_num
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hw_pos_r _) hrpow
    rwa [← Real.rpow_neg hw_pos_r.le, ← Real.rpow_neg hb_pos.le] at hinv
  have h2_le : (2 : ℝ) ≤ (b : ℝ) ^ (1 / 80 : ℝ) := by
    rw [show (2 : ℝ) = ((2 ^ 80 : ℕ) : ℝ) ^ (1 / 80 : ℝ) by
      rw [rpow_two_pow_cast]; norm_num]
    exact Real.rpow_le_rpow (by positivity) hb_ge_80 (by norm_num)
  have h2_rpow : (2 : ℝ) * (b : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (b : ℝ) ^ (-(9 / 80 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hb_pos.le (-(1 / 8 : ℝ)))
    rwa [mul_comm ((b : ℝ) ^ _), ← Real.rpow_add hb_pos, show (-(1 / 8 : ℝ)) + 1 / 80 = -(9 / 80) by norm_num] at hmul
  have hbS_le : (b : ℝ) / (S : ℝ) ≤ (b : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have h1 : (b : ℝ) / (S : ℝ) ≤ (b : ℝ) ^ (-3 : ℝ) := by
      have hdiv := div_le_div_of_nonneg_left hb_pos.le (pow_pos hb_pos 4) hS_ge_b4
      have heq : (b : ℝ) / (b : ℝ) ^ (4 : ℕ) = (b : ℝ) ^ (-3 : ℝ) := by
        rw [show (b : ℝ) ^ (-3 : ℝ) = ((b : ℝ) ^ (3 : ℕ))⁻¹ by
          rw [← Real.rpow_natCast]; exact Real.rpow_neg hb_pos.le 3]
        field_simp [hb_pos.ne']
      linarith
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hb_ge1 (by norm_num))
  have hdN_lt : (dN : ℝ) < (b : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : (dN : ℝ) ^ 2 < (b : ℝ) := by
      have : ((dN * dN : ℕ) : ℝ) < (b : ℝ) := by exact_mod_cast hdN
      push_cast at this; linarith
    calc (dN : ℝ) = Real.sqrt ((dN : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ < Real.sqrt (b : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      _ = (b : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have h8_lt : (8 : ℝ) < (b : ℝ) ^ (31 / 80 : ℝ) := by
    have h231 : (2 : ℝ) ^ (31 : ℝ) ≤ (b : ℝ) ^ (31 / 80 : ℝ) := by
      rw [show (2 : ℝ) ^ (31 : ℝ) = ((2 ^ 80 : ℕ) : ℝ) ^ (31 / 80 : ℝ) by
        rw [rpow_two_pow_cast]; norm_num]
      exact Real.rpow_le_rpow (by positivity) hb_ge_80 (by norm_num)
    exact (by norm_num : (8 : ℝ) < (2 : ℝ) ^ (31 : ℝ)).trans_le h231
  have hfrac_lt : (8 : ℝ) * (dN : ℝ) / (b : ℝ) < (b : ℝ) ^ (-(9 / 80 : ℝ)) := by
    have hmul1 : (8 : ℝ) * (dN : ℝ) < (b : ℝ) ^ (31 / 80 : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ) :=
      mul_lt_mul' h8_lt.le hdN_lt (Nat.cast_nonneg _) (by positivity)
    rw [← Real.rpow_add hb_pos, show (31 / 80 : ℝ) + 1 / 2 = 71 / 80 by norm_num] at hmul1
    have hdiv : (b : ℝ) ^ (71 / 80 : ℝ) / (b : ℝ) = (b : ℝ) ^ (-(9 / 80 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one (b : ℝ)]
      rw [← Real.rpow_sub hb_pos]; congr 1; norm_num
    exact (div_lt_div_of_pos_right hmul1 hb_pos).trans_eq hdiv
  exact ⟨h2_rpow.trans (Real.rpow_le_rpow_of_exponent_le hb_ge1 (by norm_num)),
    (by linarith : (b : ℝ) ^ (-(1 / 8 : ℝ)) + (b : ℝ) / (S : ℝ) ≤ (b : ℝ) ^ (-(9 / 80 : ℝ))).trans hbw,
    hfrac_lt.trans_le hbw⟩

/-- Prefix-tensor helper lifting an undirected graph `E` on `Fin (d ^ l)` to `Word (Fin d) r`. -/
noncomputable def prefixTensorWord {d r l dE : ℕ} (hd : 0 < d) (hl : l ≤ 2 ^ r)
    (E : LabelledGraph (Fin (d ^ l)) (Fin dE)) :
    LabelledGraph (Word (Fin d) r) (Fin (dE * Fintype.card (Fin (2 ^ r - l) → Fin d))) :=
  haveI : Nonempty (Fin (2 ^ r - l) → Fin d) := ⟨fun _ => ⟨0, hd⟩⟩
  let eTop : Word (Fin d) r ≃ Fin (d ^ l) × (Fin (2 ^ r - l) → Fin d) :=
    (wordPrefixSplit hl).trans (Equiv.prodCongr (baseDEquiv d l hd) (Equiv.refl _))
  relabelEdges ((tensorGraph E (completeGraph (Fin (2 ^ r - l) → Fin d))).transport eTop.symm)
    finProdFinEquiv.symm

/-- Spectral expansion preservation for `prefixTensorWord`. -/
theorem prefixTensorWord_spec {d r l dE : ℕ} (hd : 0 < d) (hdE : 0 < dE)
    (hl : l ≤ 2 ^ r) {E : LabelledGraph (Fin (d ^ l)) (Fin dE)} {lamE : ℝ}
    (hE : IsUndirectedSpectral E lamE) :
    IsUndirectedSpectral (prefixTensorWord hd hl E) lamE := by
  haveI : Nonempty (Fin (2 ^ r - l) → Fin d) := ⟨fun _ => ⟨0, hd⟩⟩
  haveI : Nonempty (Fin dE) := ⟨⟨0, hdE⟩⟩
  haveI : Nonempty (Fin (Fintype.card (Fin (2 ^ r - l) → Fin d))) := ⟨⟨0, Fintype.card_pos⟩⟩
  have ht := tensorGraph_isUndirectedSpectral hE
    (completeGraph_isUndirectedSpectral (Fin (2 ^ r - l) → Fin d))
  rw [max_eq_left hE.2.1] at ht
  exact (ht.transport _).relabelEdges _

/-- Projection of a `prefixTensorWord` neighbor onto the `l`-symbol prefix `Fin (d ^ l)`. -/
theorem prefixTensorWord_nbr_prefix {d r l dE : ℕ} (hd : 0 < d)
    (hl : l ≤ 2 ^ r) (E : LabelledGraph (Fin (d ^ l)) (Fin dE))
    (x : Word (Fin d) r) (e' : Fin (dE * Fintype.card (Fin (2 ^ r - l) → Fin d))) :
    baseDEquiv d l hd (wordPrefix hl ((prefixTensorWord hd hl E).nbr x e')) =
      E.nbr (baseDEquiv d l hd (wordPrefix hl x)) (finProdFinEquiv.symm e').1 := by
  haveI : Nonempty (Fin (2 ^ r - l) → Fin d) := ⟨fun _ => ⟨0, hd⟩⟩
  have h1 : (prefixTensorWord hd hl E).nbr x e' =
      (wordPrefixSplit hl).symm ((baseDEquiv d l hd).symm
          (E.nbr (baseDEquiv d l hd (wordPrefix hl x)) (finProdFinEquiv.symm e').1),
        (completeGraph _).nbr (wordSuffix hl x) (finProdFinEquiv.symm e').2) := rfl
  have hfst : wordPrefix hl ((prefixTensorWord hd hl E).nbr x e') =
      (baseDEquiv d l hd).symm
        (E.nbr (baseDEquiv d l hd (wordPrefix hl x)) (finProdFinEquiv.symm e').1) :=
    h1 ▸ congrArg Prod.fst ((wordPrefixSplit hl).apply_symm_apply _)
  rw [hfst, Equiv.apply_symm_apply]

/-- Core level-parameterized construction for `Lemma 5.3` (`[F-HPV24-5]`, `[F-HPV24-7]`):
for any level `r : Fin ℓ`, alphabet `d ≥ 2`, sub-width `w ≥ 2 ^ 640` with `Nat.log 2 w ≤ 2 ^ r.1`,
and spectral constraint `lam : Fin ℓ → ℝ` satisfying `w ^ (-1 / 80) < lam r`, there exists an
`ℓ`-level tower `T` satisfying `lam` and a width-`(w * w)` length-`2 ^ ℓ` permutation branching
program `B` (`start = ⟨0, _⟩`, explicit accept set `acc`) such that
`1 - w ^ (-1 / 80) < uniAccept B s0 acc` yet `T` never hits `B`. -/
theorem hpv24_lemma5_3_at_level {d ℓ w : ℕ} (hd : 2 ≤ d) (hw : 2 ^ 640 ≤ w)
    (r : Fin ℓ) (hlogw : Nat.log 2 w ≤ 2 ^ r.1) {lam : Fin ℓ → ℝ}
    (hlam0 : ∀ i, 0 ≤ lam i) (hr : (w : ℝ) ^ (-(1 / 80 : ℝ)) < lam r) :
    ∃ (T : INWGraphTower d ℓ) (B : Prog (w * w) (Fin d) ℓ) (acc : Finset (Fin (w * w))),
      SatisfiesConstraint T lam ∧ IsPermProg B ∧
      ∀ (hw_pos : 0 < w * w),
        (1 : ℝ) - (w : ℝ) ^ (-(1 / 80 : ℝ)) < uniAccept B ⟨0, hw_pos⟩ acc ∧
        ∀ z : Seed (Fin d) (extLab ℓ T.deg) ℓ, run B ⟨0, hw_pos⟩ (T.gen z) ∉ acc := by
  have hr1 : 1 ≤ r.1 + 1 := Nat.succ_pos _
  have hw_pos : 0 < w := lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_two_pow.trans hw)
  obtain ⟨l, m, hl1, hl_le, hm80, hb4_le_S, hbb_le_w, hw_le_b9⟩ :=
    exists_width_cloud_params hd hw hr1 (by simpa only [Nat.add_sub_cancel] using hlogw)
  have hl_le' : l ≤ 2 ^ r.1 := by simpa only [Nat.add_sub_cancel] using hl_le
  let b := 2 ^ m; let S := d ^ l
  have hb_pos : 0 < b := Nat.two_pow_pos m
  have hb_le_S : b ≤ S := (Nat.le_self_pow (by omega : 4 ≠ 0) b).trans hb4_le_S
  obtain ⟨dN, N, dZ, Z, hdN_pos, hdZ_pos, hdN_sq, hZ_edge, hZ_spec⟩ :=
    hpv24_prop5_5 (S := S) (by omega) hb_le_S
  have hd_pos : 0 < d := by omega
  haveI : Nonempty (Fin (2 ^ r.1 - l) → Fin d) := ⟨fun _ => ⟨0, hd_pos⟩⟩
  let Hr := prefixTensorWord hd_pos hl_le' Z
  have hdR_pos : 0 < dZ * Fintype.card (Fin (2 ^ r.1 - l) → Fin d) :=
    Nat.mul_pos hdZ_pos Fintype.card_pos
  obtain ⟨_, hlamZ_le_w, h8_lt_w⟩ := width_cloud_rpow_bounds hm80 hb4_le_S hw_pos hw_le_b9 hdN_sq
  let T := singleGraphTower hd_pos r hdR_pos Hr
  have hT_sat : SatisfiesConstraint T lam :=
    singleGraphTower_satisfiesConstraint hd_pos r hdR_pos hlam0
      ((prefixTensorWord_spec hd_pos hdZ_pos hl_le' hZ_spec).mono (le_trans hlamZ_le_w hr.le))
  let accSub : Finset (Fin (b * b)) := Finset.univ.filter fun st : Fin (b * b) =>
    let ij := finProdFinEquiv.symm st
    ij.1 ≠ ij.2 ∧ ∀ eN : Fin dN, N.nbr ij.1 eN ≠ ij.2
  let P_core : Prog (b * b) (Fin d) (r.1 + 1) := seqProg (modCloudLayer d l b hb_pos r.1) (r.1 + 1) 0
  let B_sub : Prog (b * b) (Fin d) ℓ := prefixProg (r.1 + 1) ℓ r.2 P_core
  have hB_sub_perm : IsPermProg B_sub := prefixProg_isPermProg (r.1 + 1) ℓ r.2
    (seqProg_isPermProg (modCloudLayer_isPermLayer d l b hb_pos r.1) _ _)
  have hbb_ww : b * b ≤ w * w := hbb_le_w.trans (Nat.le_mul_self w)
  let B : Prog (w * w) (Fin d) ℓ := padWidthProg hbb_ww B_sub
  let inj : Fin (b * b) ↪ Fin (w * w) :=
    ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hbb_ww⟩,
     fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (w * w) → ℕ) h)⟩
  let acc : Finset (Fin (w * w)) := accSub.map inj
  refine ⟨T, B, acc, hT_sat, padWidthProg_isPermProg hbb_ww hB_sub_perm, fun hw_pos' => ?_⟩
  have h0_ww : (⟨0, hw_pos'⟩ : Fin (w * w)) = inj ⟨0, Nat.mul_pos hb_pos hb_pos⟩ := Fin.ext rfl
  constructor
  · have huni_eq : uniAccept B ⟨0, hw_pos'⟩ acc =
        uniAccept P_core ⟨0, Nat.mul_pos hb_pos hb_pos⟩ accSub := by
      have h1 : uniAccept B ⟨0, hw_pos'⟩ acc =
          uniAccept B_sub ⟨0, Nat.mul_pos hb_pos hb_pos⟩ accSub := by
        unfold uniAccept; congr 1; funext x; rw [h0_ww]
        have hrun := run_padWidthProg_lt hbb_ww B_sub ⟨0, Nat.mul_pos hb_pos hb_pos⟩ x
        change run B (inj ⟨0, Nat.mul_pos hb_pos hb_pos⟩) x =
          inj (run B_sub ⟨0, Nat.mul_pos hb_pos hb_pos⟩ x) at hrun
        rw [hrun]
        simp only [acc, Finset.mem_map, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
      rw [h1]
      exact uniAccept_prefixProg hd_pos (r.1 + 1) ℓ r.2 P_core ⟨0, Nat.mul_pos hb_pos hb_pos⟩ accSub
    rw [huni_eq]
    let eS := (wordPrefixSplit hl_le').trans (Equiv.prodCongr (baseDEquiv d l hd_pos) (Equiv.refl _))
    let WEquiv := (Equiv.prodCongr eS eS).trans (Equiv.prodProdProdComm _ _ _ _)
    have hrun_eq : ∀ w : Word (Fin d) (r.1 + 1),
        (run P_core ⟨0, Nat.mul_pos hb_pos hb_pos⟩ w ∈ accSub) ↔
          let xy := (WEquiv w).1
          cloudPart hb_pos xy.1 ≠ cloudPart hb_pos xy.2 ∧
            ∀ eN : Fin dN, N.nbr (cloudPart hb_pos xy.1) eN ≠ cloudPart hb_pos xy.2 := by
      intro w; obtain ⟨w₁, w₂⟩ := (w : Word (Fin d) r.1 × Word (Fin d) r.1)
      rw [run_seqProg_modCloudLayer hb_pos hl_le' w₁ w₂]
      simp only [accSub, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]; rfl
    haveI : Nonempty (Fin S) := ⟨⟨0, lt_of_lt_of_le hb_pos hb_le_S⟩⟩
    let pairPred : Fin S × Fin S → ℝ := fun xy =>
      if cloudPart hb_pos xy.1 ≠ cloudPart hb_pos xy.2 ∧
          ∀ eN : Fin dN, N.nbr (cloudPart hb_pos xy.1) eN ≠ cloudPart hb_pos xy.2
      then (1 : ℝ) else 0
    have havg_uni : uniAccept P_core ⟨0, Nat.mul_pos hb_pos hb_pos⟩ accSub = avg pairPred := by
      unfold uniAccept
      have h1 : (fun w : Word (Fin d) (r.1 + 1) =>
          if run P_core ⟨0, Nat.mul_pos hb_pos hb_pos⟩ w ∈ accSub then (1 : ℝ) else 0) =
          fun w => pairPred (WEquiv w).1 := funext fun w => by simp only [hrun_eq w, pairPred]
      rw [h1]; change avg (fun w : Word (Fin d) r.1 × Word (Fin d) r.1 => pairPred (WEquiv w).1) = _
      rw [avg_equiv WEquiv (fun p => pairPred p.1), avg_prod]; simp_rw [avg_const]
    rw [havg_uni]
    let badPred : Fin S × Fin S → Prop := fun xy =>
      cloudPart hb_pos xy.1 = cloudPart hb_pos xy.2 ∨
        ∃ eN : Fin dN, N.nbr (cloudPart hb_pos xy.1) eN = cloudPart hb_pos xy.2
    have hcomp : avg pairPred =
        1 - ((Finset.univ.filter badPred).card : ℝ) / ((S * S : ℕ) : ℝ) := by
      have hfun : pairPred = fun xy => 1 - (if badPred xy then (1 : ℝ) else 0) := by
        funext xy; simp only [pairPred]
        by_cases hbad : badPred xy
        · simp [hbad, show ¬ (cloudPart hb_pos xy.1 ≠ cloudPart hb_pos xy.2 ∧
            ∀ eN : Fin dN, N.nbr (cloudPart hb_pos xy.1) eN ≠ cloudPart hb_pos xy.2) from
            fun ⟨hne, hall⟩ => hbad.elim hne fun ⟨eN, heN⟩ => hall eN heN]
        · simp [hbad, show cloudPart hb_pos xy.1 ≠ cloudPart hb_pos xy.2 ∧
            ∀ eN : Fin dN, N.nbr (cloudPart hb_pos xy.1) eN ≠ cloudPart hb_pos xy.2 from
            ⟨fun h => hbad (Or.inl h), fun eN heN => hbad (Or.inr ⟨eN, heN⟩)⟩]
      rw [hfun, avg_sub, avg_const]; unfold avg; rw [Finset.sum_boole, Fintype.card_prod, Fintype.card_fin]
    have hbad_card : (Finset.univ.filter badPred).card ≤ b * (1 + dN) * ((S / b + 1) * (S / b + 1)) := by
      let fibPair (i j : Fin b) : Finset (Fin S × Fin S) :=
        (Finset.univ.filter fun x : Fin S => cloudPart hb_pos x = i) ×ˢ
        (Finset.univ.filter fun y : Fin S => cloudPart hb_pos y = j)
      have hfib_card : ∀ i j : Fin b, (fibPair i j).card ≤ (S / b + 1) * (S / b + 1) := fun i j => by
        rw [Finset.card_product, card_cloudFiber hb_pos i, card_cloudFiber hb_pos j]
        exact Nat.mul_le_mul (cloudSize_bounds S b i).2 (cloudSize_bounds S b j).2
      let badSet := Finset.univ.biUnion fun i : Fin b =>
        fibPair i i ∪ Finset.univ.biUnion fun eN : Fin dN => fibPair i (N.nbr i eN)
      have hsub : Finset.univ.filter badPred ⊆ badSet := fun xy hxy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, badPred, badSet,
          Finset.mem_biUnion, Finset.mem_union] at hxy ⊢
        refine ⟨cloudPart hb_pos xy.1, ?_⟩
        rcases hxy with h | ⟨eN, heN⟩
        · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩⟩)
        · exact Or.inr ⟨eN, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heN.symm⟩⟩⟩
      calc (Finset.univ.filter badPred).card ≤ badSet.card := Finset.card_le_card hsub
        _ ≤ ∑ i : Fin b, (fibPair i i ∪
              Finset.univ.biUnion fun eN : Fin dN => fibPair i (N.nbr i eN)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ i : Fin b, ((fibPair i i).card + ∑ eN : Fin dN, (fibPair i (N.nbr i eN)).card) :=
            Finset.sum_le_sum fun i _ =>
              (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
        _ ≤ ∑ _i : Fin b, ((S / b + 1) * (S / b + 1) + ∑ _eN : Fin dN, (S / b + 1) * (S / b + 1)) :=
            Finset.sum_le_sum fun i _ => Nat.add_le_add (hfib_card i i)
              (Finset.sum_le_sum fun eN _ => hfib_card i (N.nbr i eN))
        _ = b * (1 + dN) * ((S / b + 1) * (S / b + 1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hS_pos_nat : 0 < S := lt_of_lt_of_le hb_pos hb_le_S
    have hb_pos_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    have hdiv_le : ((Finset.univ.filter badPred).card : ℝ) / ((S * S : ℕ) : ℝ) ≤
        (8 : ℝ) * (dN : ℝ) / (b : ℝ) := by
      have ha1 : S / b + 1 ≤ 2 * (S / b) := by
        have : 1 ≤ S / b := (Nat.le_div_iff_mul_le hb_pos).mpr (by omega); omega
      have haS : (S / b + 1) * b ≤ 2 * S := by nlinarith [Nat.div_mul_le_self S b]
      have hbad2 : (Finset.univ.filter badPred).card * (b * b) ≤ 8 * dN * (b * (S * S)) := by
        have hsq : ((S / b + 1) * (S / b + 1)) * (b * b) ≤ (2 * S) * (2 * S) := by
          rw [show ((S / b + 1) * (S / b + 1)) * (b * b) = ((S / b + 1) * b) * ((S / b + 1) * b) by ring]
          exact Nat.mul_le_mul haS haS
        calc (Finset.univ.filter badPred).card * (b * b)
            ≤ b * (1 + dN) * ((S / b + 1) * (S / b + 1)) * (b * b) := Nat.mul_le_mul_right _ hbad_card
          _ = b * (1 + dN) * (((S / b + 1) * (S / b + 1)) * (b * b)) := by ring
          _ ≤ b * (1 + dN) * (2 * S * (2 * S)) := Nat.mul_le_mul_left _ hsq
          _ ≤ b * (2 * dN) * (2 * S * (2 * S)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b (by omega))
          _ = 8 * dN * (b * (S * S)) := by ring
      have hbad2_r : ((Finset.univ.filter badPred).card : ℝ) * (b : ℝ) * (b : ℝ) ≤
          ((8 : ℝ) * (dN : ℝ) * (S : ℝ) ^ 2) * (b : ℝ) := by
        have : (((Finset.univ.filter badPred).card * (b * b) : ℕ) : ℝ) ≤
            (((8 * dN * (b * (S * S)) : ℕ) : ℝ)) := by exact_mod_cast hbad2
        push_cast at this; linarith
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ((S * S : ℕ) : ℝ)) hb_pos_r,
        show ((S * S : ℕ) : ℝ) = (S : ℝ) ^ 2 by push_cast; ring]
      linarith [le_of_mul_le_mul_right hbad2_r hb_pos_r]
    rw [hcomp]; linarith
  · intro z
    have hrun : run B (inj ⟨0, Nat.mul_pos hb_pos hb_pos⟩) (T.gen z) =
        inj (run B_sub ⟨0, Nat.mul_pos hb_pos hb_pos⟩ (T.gen z)) :=
      run_padWidthProg_lt hbb_ww B_sub ⟨0, Nat.mul_pos hb_pos hb_pos⟩ (T.gen z)
    rw [h0_ww, hrun]
    simp only [acc, Finset.mem_map, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    intro ha; dsimp only [B_sub] at ha
    rw [run_prefixProg (r.1 + 1) ℓ r.2 P_core ⟨0, Nat.mul_pos hb_pos hb_pos⟩ (T.gen z)] at ha
    obtain ⟨x, e', hx⟩ := singleGraphTower_leftPrefix hd_pos r hdR_pos Hr z
    rw [hx] at ha
    let u := baseDEquiv d l hd_pos (wordPrefix hl_le' x)
    let v := baseDEquiv d l hd_pos (wordPrefix hl_le' (Hr.nbr x e'))
    change run (seqProg (modCloudLayer d l b hb_pos r.1) (r.1 + 1) 0)
      ⟨0, Nat.mul_pos hb_pos hb_pos⟩ (x, Hr.nbr x e') ∈ accSub at ha
    rw [run_seqProg_modCloudLayer hb_pos hl_le' x (Hr.nbr x e')] at ha
    simp only [accSub, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at ha
    change cloudPart hb_pos u ≠ cloudPart hb_pos v ∧
        ∀ eN : Fin dN, N.nbr (cloudPart hb_pos u) eN ≠ cloudPart hb_pos v at ha
    rw [show v = Z.nbr u (finProdFinEquiv.symm e').1 from
      prefixTensorWord_nbr_prefix hd_pos hl_le' Z x e'] at ha
    rcases hZ_edge u (finProdFinEquiv.symm e').1 with h | ⟨eN, heN⟩
    · exact ha.1 h.symm
    · exact ha.2 eN heN.symm

/-- **Lemma 5.3 (`hpv24_lemma5_3`, repaired `[F-HPV24-5]` & `[F-HPV24-7]`):**
For every `d ≥ 2`, `w ≥ 2 ^ 640`, `r ≥ 1` with `Nat.log 2 w ≤ 2 ^ (r - 1)`, and nonnegative
constraint `lam : Fin r → ℝ` with `w ^ (-1 / 80) < lam ⟨r - 1, _⟩`, `INW(d, lam)` is NOT a
`(1 - w ^ (-1 / 80))`-HSG for width `w ^ 2` permutation ROBPs of length `2 ^ r`. -/
theorem hpv24_lemma5_3 {d w r : ℕ} (hd : 2 ≤ d) (hw : 2 ^ 640 ≤ w) (hr : 1 ≤ r)
    (hlogw : Nat.log 2 w ≤ 2 ^ (r - 1)) {lam : Fin r → ℝ} (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam_r : (w : ℝ) ^ (-(1 / 80 : ℝ)) < lam ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) :
    ¬ IsHSGPermROBP d r lam (w * w) (1 - (w : ℝ) ^ (-(1 / 80 : ℝ))) := by
  obtain ⟨T, B, acc, hT, hB, hprop⟩ :=
    hpv24_lemma5_3_at_level hd hw ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ hlogw hlam0 hlam_r
  have hw_pos : 0 < w := lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_two_pow.trans hw)
  obtain ⟨huni, hmiss⟩ := hprop (Nat.mul_pos hw_pos hw_pos)
  intro hhsg
  obtain ⟨z, hz⟩ := hhsg T hT B hB ⟨0, Nat.mul_pos hw_pos hw_pos⟩ acc huni
  exact hmiss z hz

/-- Spectral upper-bound consequence of `Lemma 5.3`: if `INW(d, lam)` `(1 / 2)`-hits width-`w`
permutation branching programs of length `2 ^ ℓ`, then at every level `r : Fin ℓ` and every
width parameter `w_sub ≥ 2 ^ 640` with `w_sub * w_sub ≤ w` and `Nat.log 2 w_sub ≤ 2 ^ r.1`,
the spectral constraint must satisfy `lam r ≤ w_sub ^ (-1 / 80)`. -/
theorem lam_le_rpow_of_isHSG {d ℓ w w_sub : ℕ} (hd : 2 ≤ d) (hw_sub : 2 ^ 640 ≤ w_sub)
    (hsub_le : w_sub * w_sub ≤ w) {lam : Fin ℓ → ℝ} (hlam0 : ∀ i, 0 ≤ lam i)
    (hhsg : IsHSGPermROBP d ℓ lam w (1 / 2)) (r : Fin ℓ)
    (hlogw : Nat.log 2 w_sub ≤ 2 ^ r.1) :
    lam r ≤ (w_sub : ℝ) ^ (-(1 / 80 : ℝ)) := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, B, acc, hT, hB, hprop⟩ :=
    hpv24_lemma5_3_at_level hd hw_sub r hlogw hlam0 hgt
  have hw_pos : 0 < w_sub := lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_two_pow.trans hw_sub)
  obtain ⟨huni, hmiss⟩ := hprop (Nat.mul_pos hw_pos hw_pos)
  have hhalf_lt : (1 / 2 : ℝ) < (1 : ℝ) - (w_sub : ℝ) ^ (-(1 / 80 : ℝ)) := by
    have h2 : (2 : ℝ) < (w_sub : ℝ) ^ (1 / 80 : ℝ) := by
      have h28 : (2 : ℝ) ^ (8 : ℝ) ≤ (w_sub : ℝ) ^ (1 / 80 : ℝ) := by
        have hw_r : ((2 ^ 640 : ℕ) : ℝ) ≤ (w_sub : ℝ) := by exact_mod_cast hw_sub
        have hcast : ((2 ^ 640 : ℕ) : ℝ) ^ (1 / 80 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by
          have h0 : ((2 ^ 640 : ℕ) : ℝ) = (2 : ℝ) ^ ((640 : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
          rw [h0, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [← hcast]
        exact Real.rpow_le_rpow (by positivity) hw_r (by norm_num)
      have : (2 : ℝ) < (2 : ℝ) ^ (8 : ℝ) := by norm_num
      linarith
    have hpos : (0 : ℝ) < (w_sub : ℝ) := by exact_mod_cast hw_pos
    have hinv : (w_sub : ℝ) ^ (-(1 / 80 : ℝ)) < 1 / 2 := by
      rw [Real.rpow_neg hpos.le, ← one_div]
      exact (div_lt_div_iff₀ (Real.rpow_pos_of_pos hpos _) (by norm_num)).mpr (by linarith)
    linarith
  have hhsg_sub := isHSGPermROBP_mono_width hsub_le hhsg
  obtain ⟨z, hz⟩ := hhsg_sub T hT B hB ⟨0, Nat.mul_pos hw_pos hw_pos⟩ acc (hhalf_lt.trans huni)
  exact hmiss z hz

/-- Degree lower bound combining `Proposition 2.6` with `lam r ≤ w_sub ^ (-1 / 80)` (including
`lam r = 0`). -/
theorem deg_ge_min_of_lam_le {d ℓ w_sub : ℕ} (hd : 2 ≤ d) (hw_sub : 2 ^ 640 ≤ w_sub)
    (T : INWGraphTower d ℓ) {lam : Fin ℓ → ℝ} (hT : SatisfiesConstraint T lam) (r : Fin ℓ)
    (hlam_le : lam r ≤ (w_sub : ℝ) ^ (-(1 / 80 : ℝ))) :
    ((w_sub : ℝ) ^ (1 / 40 : ℝ) / 2 ≤ (T.deg r : ℝ)) ∨
      ((T.seedCardAt r.1 : ℝ) + 1) / 2 ≤ (T.deg r : ℝ) := by
  haveI : Nonempty (Fin (T.deg r)) := ⟨⟨0, T.deg_pos r⟩⟩
  have hcard : 2 ≤ T.seedCardAt r.1 := hd.trans (T.d0_le_seedCardAt r.2.le)
  have hcard_eq : Fintype.card (Seed (Fin d) (extLab ℓ T.deg) r.1) = T.seedCardAt r.1 := rfl
  by_cases hzero : lam r = 0
  · right
    have hsq := prop2_6_sq_lower_bound (hT r).2 hcard
    rw [hzero] at hsq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Fintype.card_fin, hcard_eq] at hsq
    have hVm1 : (0 : ℝ) < (T.seedCardAt r.1 : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (T.seedCardAt r.1 : ℝ) := by exact_mod_cast hcard
      linarith
    have hd_pos : (0 : ℝ) < (T.deg r : ℝ) := by exact_mod_cast T.deg_pos r
    rw [div_le_iff₀ (mul_pos hd_pos hVm1)] at hsq
    have hle : (T.seedCardAt r.1 : ℝ) ≤ (T.deg r : ℝ) := by linarith
    have h1 : ((T.seedCardAt r.1 : ℝ) + 1) / 2 ≤ (T.seedCardAt r.1 : ℝ) := by
      have : (1 : ℝ) ≤ (T.seedCardAt r.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ T.seedCardAt r.1)
      linarith
    exact h1.trans hle
  · have hlam_pos : 0 < lam r := lt_of_le_of_ne (hT r).2.1 (Ne.symm hzero)
    have hbd := prop2_6_deg_lower_bound (hT r).2 hcard hlam_pos
    simp only [Fintype.card_fin, hcard_eq] at hbd
    rcases le_total (1 / (2 * lam r ^ 2)) (((T.seedCardAt r.1 : ℝ) + 1) / 2) with hmin | hmin
    · left
      rw [min_eq_left hmin] at hbd
      have hw_pos : (0 : ℝ) < (w_sub : ℝ) := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_two_pow.trans hw_sub)
      have hsq_le : lam r ^ 2 ≤ (w_sub : ℝ) ^ (-(1 / 40 : ℝ)) := by
        have h1 := pow_le_pow_left₀ hlam_pos.le hlam_le 2
        have h2 : ((w_sub : ℝ) ^ (-(1 / 80 : ℝ))) ^ 2 = (w_sub : ℝ) ^ (-(1 / 40 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]
          congr 1; norm_num
        linarith
      have hinv : (w_sub : ℝ) ^ (1 / 40 : ℝ) / 2 ≤ 1 / (2 * lam r ^ 2) := by
        have hle1 : (w_sub : ℝ) ^ (1 / 40 : ℝ) ≤ 1 / lam r ^ 2 := by
          have h1 : 1 / (w_sub : ℝ) ^ (-(1 / 40 : ℝ)) ≤ 1 / lam r ^ 2 :=
            one_div_le_one_div_of_le (sq_pos_of_pos hlam_pos) hsq_le
          rwa [one_div, ← Real.rpow_neg hw_pos.le, neg_neg] at h1
        calc (w_sub : ℝ) ^ (1 / 40 : ℝ) / 2
            ≤ (1 / lam r ^ 2) / 2 := div_le_div_of_nonneg_right hle1 (by norm_num)
          _ = 1 / (2 * lam r ^ 2) := by ring
      exact hinv.trans hbd
    · right
      rwa [min_eq_right hmin] at hbd

/-- **Claim 5.6 (`hpv24_claim5_6`):**
For any `T : INWGraphTower d ℓ` (`d ≥ 2`) satisfying `lam` such that `INW(d, lam)` `(1 / 2)`-hits
width-`w` permutation ROBPs of length `2 ^ ℓ`, for all levels `11 ≤ i ≤ t` (where
`w_i = 2 ^ (2 ^ (i - 1))` satisfies `w_i * w_i ≤ w` and `i ≤ ℓ`),
`log₂(T.seedCardAt i) ≥ (1 / 2048) * 2 ^ i + 1`. -/
theorem hpv24_claim5_6 {d ℓ w : ℕ} (hd : 2 ≤ d)
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ j, 0 ≤ lam j) (hhsg : IsHSGPermROBP d ℓ lam w (1 / 2))
    (T : INWGraphTower d ℓ) (hT : SatisfiesConstraint T lam) :
    ∀ i : ℕ, 11 ≤ i → i ≤ ℓ →
      (2 ^ (2 ^ (i - 1))) * (2 ^ (2 ^ (i - 1))) ≤ w →
      (1 / 2048 : ℝ) * ((2 ^ i : ℕ) : ℝ) + 1 ≤ Real.logb 2 (T.seedCardAt i : ℝ) := by
  intro i hi11 hiℓ hwi_w
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi10 : i = 10
    · subst hi10
      let w11 := 2 ^ (2 ^ 10)
      have hw11_ge : 2 ^ 640 ≤ w11 := two_pow_le_two_pow (by decide : 640 ≤ 2 ^ 10)
      have hlog11 : Nat.log 2 w11 ≤ 2 ^ 10 := by
        dsimp only [w11]; rw [Nat.log_pow (by norm_num : 1 < 2) (2 ^ 10)]
      have hwi_w11 : w11 * w11 ≤ w := by simpa only [Nat.add_sub_cancel] using hwi_w
      have hlam_le := lam_le_rpow_of_isHSG hd hw11_ge hwi_w11 hlam0 hhsg ⟨10, hiℓ⟩ hlog11
      have hdeg := deg_ge_min_of_lam_le hd hw11_ge T hT ⟨10, hiℓ⟩ hlam_le
      have hdeg_ge2 : 2 ≤ T.deg ⟨10, hiℓ⟩ := by
        rcases hdeg with hA | hB
        · have hbig : (2 : ℝ) < (w11 : ℝ) ^ (1 / 40 : ℝ) / 2 := by
            have h1 : (4 : ℝ) < (w11 : ℝ) ^ (1 / 40 : ℝ) := by
              have hcast : (w11 : ℝ) = (2 : ℝ) ^ ((1024 : ℕ) : ℝ) := by
                dsimp only [w11]
                have h210 : (2 ^ 10 : ℕ) = 1024 := by decide
                rw [h210, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
              rw [hcast, ← Real.rpow_mul (by norm_num)]
              have hexp : (2 : ℝ) ^ (3 : ℝ) ≤ (2 : ℝ) ^ (((1024 : ℕ) : ℝ) * (1 / 40 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              have h8 : (4 : ℝ) < (2 : ℝ) ^ (3 : ℝ) := by norm_num
              linarith
            linarith
          have hreal : (2 : ℝ) ≤ (T.deg ⟨10, hiℓ⟩ : ℝ) := by linarith
          exact_mod_cast hreal
        · have hp10 : 2 ≤ T.seedCardAt 10 := hd.trans (T.d0_le_seedCardAt (by omega))
          have hreal : ((T.seedCardAt 10 : ℝ) + 1) / 2 ≤ (T.deg ⟨10, hiℓ⟩ : ℝ) := hB
          have hnat10 : (2 : ℝ) ≤ (T.seedCardAt 10 : ℝ) := by exact_mod_cast hp10
          have h32 : (3 / 2 : ℝ) ≤ (T.deg ⟨10, hiℓ⟩ : ℝ) := by linarith
          by_contra hlt2
          have h1 : T.deg ⟨10, hiℓ⟩ ≤ 1 := by omega
          have : (T.deg ⟨10, hiℓ⟩ : ℝ) ≤ 1 := by exact_mod_cast h1
          linarith
      have hp11 : 4 ≤ T.seedCardAt 11 := by
        rw [T.seedCardAt_succ ⟨10, hiℓ⟩]
        exact Nat.mul_le_mul (hd.trans (T.d0_le_seedCardAt (by omega))) hdeg_ge2
      have hlog4 : (2 : ℝ) ≤ Real.logb 2 (T.seedCardAt 11 : ℝ) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; simp
          _ = Real.logb 2 4 := by rw [← h4]
          _ ≤ Real.logb 2 (T.seedCardAt 11 : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp11)
      have hpow11 : ((2 ^ 11 : ℕ) : ℝ) = 2048 := by norm_num
      rw [hpow11]; linarith
    · have hi11' : 11 ≤ i := by omega
      have hwi_prev : (2 ^ (2 ^ (i - 1))) * (2 ^ (2 ^ (i - 1))) ≤ w := by
        have h1 : 2 ^ (i - 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (2 ^ (i - 1)) ≤ 2 ^ (2 ^ i) := Nat.pow_le_pow_right (by omega) h1
        exact (Nat.mul_le_mul h2 h2).trans (by simpa only [Nat.add_sub_cancel] using hwi_w)
      have hih := ih hi11' (by omega) hwi_prev
      let wi := 2 ^ (2 ^ i)
      have hwi_ge : 2 ^ 640 ≤ wi :=
        two_pow_le_two_pow (le_trans (by norm_num : 640 ≤ 2 ^ 11)
          (Nat.pow_le_pow_right (by omega) hi11'))
      have hlogi : Nat.log 2 wi ≤ 2 ^ i := by
        dsimp only [wi]; rw [Nat.log_pow (by omega)]
      have hwi_w' : wi * wi ≤ w := by simpa only [Nat.add_sub_cancel] using hwi_w
      have hlam_le := lam_le_rpow_of_isHSG hd hwi_ge hwi_w' hlam0 hhsg ⟨i, hiℓ⟩ hlogi
      have hdeg := deg_ge_min_of_lam_le hd hwi_ge T hT ⟨i, hiℓ⟩ hlam_le
      have hp_pos : (0 : ℝ) < (T.seedCardAt i : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by omega : 0 < d) (T.d0_le_seedCardAt (by omega))
      have hd_pos : (0 : ℝ) < (T.deg ⟨i, hiℓ⟩ : ℝ) := by exact_mod_cast T.deg_pos ⟨i, hiℓ⟩
      have hprod_log : Real.logb 2 (T.seedCardAt (i + 1) : ℝ) =
          Real.logb 2 (T.seedCardAt i : ℝ) + Real.logb 2 (T.deg ⟨i, hiℓ⟩ : ℝ) := by
        rw [T.seedCardAt_succ ⟨i, hiℓ⟩, Nat.cast_mul, Real.logb_mul hp_pos.ne' hd_pos.ne']
      have hpi_nn : 0 ≤ Real.logb 2 (T.seedCardAt i : ℝ) :=
        Real.logb_nonneg (by norm_num)
          (by exact_mod_cast (by omega : 1 ≤ d).trans (T.d0_le_seedCardAt (by omega)))
      have hpow_succ : ((2 ^ (i + 1) : ℕ) : ℝ) = 2 * ((2 ^ i : ℕ) : ℝ) := by
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
      rw [hpow_succ]
      rcases hdeg with hA | hB
      · have h2i_ge : (2048 : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ^ 11 ≤ 2 ^ i from Nat.pow_le_pow_right (by omega) hi11')
        have hpow_half : (2 : ℝ) ^ (((2 ^ i : ℕ) : ℝ) / 40 - 1) ≤ (T.deg ⟨i, hiℓ⟩ : ℝ) := by
          have hrew : (2 : ℝ) ^ (((2 ^ i : ℕ) : ℝ) / 40 - 1) = (wi : ℝ) ^ (1 / 40 : ℝ) / 2 := by
            have hwi_r : (wi : ℝ) = (2 : ℝ) ^ (((2 ^ i : ℕ) : ℝ)) := by
              dsimp only [wi]
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
            rw [hwi_r, ← Real.rpow_mul (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one]
            ring_nf
          linarith
        have hlog_deg : ((2 ^ i : ℕ) : ℝ) / 40 - 1 ≤ Real.logb 2 (T.deg ⟨i, hiℓ⟩ : ℝ) := by
          have h1 : ((2 ^ i : ℕ) : ℝ) / 40 - 1 =
              Real.logb 2 ((2 : ℝ) ^ (((2 ^ i : ℕ) : ℝ) / 40 - 1)) := by
            rw [Real.logb_rpow (by norm_num) (by norm_num)]
          rw [h1]
          exact Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hpow_half
        rw [hprod_log]
        linarith
      · have hsq_le : (T.seedCardAt i : ℝ) ^ 2 / 2 ≤ (T.seedCardAt (i + 1) : ℝ) := by
          rw [T.seedCardAt_succ ⟨i, hiℓ⟩, Nat.cast_mul]
          nlinarith [hp_pos]
        have hlog_bd : 2 * Real.logb 2 (T.seedCardAt i : ℝ) - 1 ≤
            Real.logb 2 (T.seedCardAt (i + 1) : ℝ) := by
          have h1 : 2 * Real.logb 2 (T.seedCardAt i : ℝ) - 1 =
              Real.logb 2 ((T.seedCardAt i : ℝ) ^ 2 / 2) := by
            rw [Real.logb_div (sq_pos_of_pos hp_pos).ne' (by norm_num),
              Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
            simp
          rw [h1]
          exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hsq_le
        linarith

/-- **Theorem 5.2 (`hpv24_theorem5_2`, Formal Statement of Theorem 1.8):**
For every alphabet size `d ≥ 2`, length `n = 2 ^ ℓ` (`ℓ ≥ 2`), width `w ≥ 2 ^ 4096` satisfying
`w ≤ 2 ^ (2 ^ (ℓ - 1))` (i.e. `w ≤ 2 ^ (n / 2)`), and nonnegative spectral constraint
`lam : Fin ℓ → ℝ`, if `INW(d, lam)` is a `(1 / 2)`-hitting set generator for width-`w` ordered
permutation branching programs of length `n`, then
`((ℓ : ℝ) - log₂(log₂ w) - 2) * log₂ w / 16384 ≤ sINW d ℓ lam`
(i.e. `Ω(log w · (log n - log log w))`). -/
theorem hpv24_theorem5_2 {d ℓ w : ℕ} (hd : 2 ≤ d) (hℓ : 2 ≤ ℓ)
    (hw_lo : 2 ^ 4096 ≤ w) (hw_hi : w ≤ 2 ^ (2 ^ (ℓ - 1)))
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ j, 0 ≤ lam j)
    (hhsg : IsHSGPermROBP d ℓ lam w (1 / 2)) :
    (((ℓ : ℝ) - Real.logb 2 (Real.logb 2 (w : ℝ)) - 2) * Real.logb 2 (w : ℝ)) / 16384 ≤
      sINW d ℓ lam := by
  let w' := Nat.sqrt w; let t := Nat.log 2 (Nat.log 2 w')
  have hw'_sq : w' * w' ≤ w := by simpa only [sq] using Nat.sqrt_le' w
  have hw'_ge : 2 ^ 2048 ≤ w' :=
    Nat.le_sqrt.mpr (by rw [two_pow_mul_self_eq (by norm_num : 2048 + 2048 = 4096)]; exact hw_lo)
  have hw'_sub_ge : 2 ^ 640 ≤ w' := (two_pow_le_two_pow (by norm_num : 640 ≤ 2048)).trans hw'_ge
  have hw'_pos : w' ≠ 0 := ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_two_pow.trans hw'_ge))
  have hw_pos : 0 < w := lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_two_pow.trans hw_lo)
  have hlog_w'_ge : 2048 ≤ Nat.log 2 w' := log2_ge_of_pow_le hw'_ge
  have ht_ge11 : 11 ≤ t := Nat.le_log_of_pow_le (by omega) hlog_w'_ge
  have hw'_le_2 : w' ≤ 2 ^ (2 ^ (ℓ - 2)) := by
    by_contra hgt; push Not at hgt
    have hsq : 2 ^ 2 ^ (ℓ - 2) * 2 ^ 2 ^ (ℓ - 2) < w' * w' :=
      calc 2 ^ 2 ^ (ℓ - 2) * 2 ^ 2 ^ (ℓ - 2) < 2 ^ 2 ^ (ℓ - 2) * w' :=
            Nat.mul_lt_mul_of_pos_left hgt (Nat.two_pow_pos _)
        _ < w' * w' := Nat.mul_lt_mul_of_pos_right hgt (lt_trans (Nat.two_pow_pos _) hgt)
    have hpow : 2 ^ 2 ^ (ℓ - 2) * 2 ^ 2 ^ (ℓ - 2) = 2 ^ 2 ^ (ℓ - 1) := by
      rw [← pow_add, show 2 ^ (ℓ - 2) + 2 ^ (ℓ - 2) = 2 * 2 ^ (ℓ - 2) by ring, ← pow_succ']
      congr 2; omega
    exact Nat.lt_irrefl _ ((hpow ▸ hsq).trans_le (hw'_sq.trans hw_hi))
  have hlogw'_le : Nat.log 2 w' ≤ 2 ^ (ℓ - 2) :=
    (Nat.log_mono_right hw'_le_2).trans_eq (Nat.log_pow (by norm_num : 1 < 2) _)
  have ht_le_2 : t ≤ ℓ - 2 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 (by omega)).trans hlogw'_le)
  apply le_sINW_of_forall (by omega) hlam0
  intro T hT
  have hwt_sq : 2 ^ (2 ^ (t - 1)) * 2 ^ (2 ^ (t - 1)) ≤ w := by
    have hpow : 2 ^ (2 ^ (t - 1)) * 2 ^ (2 ^ (t - 1)) = 2 ^ (2 ^ t) := by
      rw [← pow_add, show 2 ^ (t - 1) + 2 ^ (t - 1) = 2 * 2 ^ (t - 1) by ring, ← pow_succ']
      congr 2; omega
    rw [hpow]
    exact ((Nat.pow_le_pow_right (by omega) (Nat.pow_log_le_self 2 (by omega))).trans
      (Nat.pow_log_le_self 2 hw'_pos)).trans (Nat.sqrt_le_self w)
  have hp_t_bd : (1 / 2048 : ℝ) * ((2 ^ t : ℕ) : ℝ) + 1 ≤ Real.logb 2 (T.seedCardAt t : ℝ) :=
    hpv24_claim5_6 hd hlam0 hhsg T hT t ht_ge11 (by omega) hwt_sq
  have hlogw_rel : Real.logb 2 (w : ℝ) ≤ 4 * (Nat.log 2 w' : ℝ) := by
    have hw_lt : w < (w' + 1) ^ 2 := by simpa only [Nat.succ_eq_add_one, ← sq] using Nat.lt_succ_sqrt w
    have hw'_lt : w' < 2 ^ (Nat.log 2 w' + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) w'
    have h1 := hw_lt.le.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt hw'_lt) 2)
    rw [← pow_mul, show (Nat.log 2 w' + 1) * 2 = 2 * Nat.log 2 w' + 2 by ring] at h1
    have h3 : (w : ℝ) ≤ (2 : ℝ) ^ ((4 * Nat.log 2 w' : ℕ) : ℝ) := by
      have : (w : ℝ) ≤ ((2 ^ (4 * Nat.log 2 w') : ℕ) : ℝ) := by
        exact_mod_cast h1.trans (two_pow_le_two_pow (by
          have : 2048 ≤ Nat.log 2 w' := hlog_w'_ge; omega))
      rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at this
    calc Real.logb 2 (w : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ ((4 * Nat.log 2 w' : ℕ) : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hw_pos) h3
      _ = 4 * (Nat.log 2 w' : ℝ) := by rw [Real.logb_rpow (by norm_num) (by norm_num)]; push_cast; ring
  have h2t_ge : (Nat.log 2 w' : ℝ) < 2 * ((2 ^ t : ℕ) : ℝ) := by
    have hlt_r : (Nat.log 2 w' : ℝ) < ((2 ^ (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.log 2 w')
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat] at hlt_r; linarith
  have hlog_w'_r : (Nat.log 2 w' : ℝ) ≤ Real.logb 2 (w' : ℝ) := by
    rw [← logb2_two_pow_nat (Nat.log 2 w')]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 hw'_pos)
  have hdeg_ge_hi : ∀ j : Fin ℓ, t + 1 ≤ j.1 → Real.logb 2 (w : ℝ) / 16384 ≤ Real.logb 2 (T.deg j : ℝ) := by
    intro j hj
    have hlogw'_j : Nat.log 2 w' ≤ 2 ^ j.1 :=
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.log 2 w')).le.trans
        (Nat.pow_le_pow_right (by omega) hj)
    rcases deg_ge_min_of_lam_le hd hw'_sub_ge T hT j
        (lam_le_rpow_of_isHSG hd hw'_sub_ge hw'_sq hlam0 hhsg j hlogw'_j) with hA | hB
    · have hw'_rpos : (0 : ℝ) < (w' : ℝ) := by exact_mod_cast (by omega : 0 < w')
      have hlog_bd := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hA
      rw [Real.logb_div (Real.rpow_pos_of_pos hw'_rpos _).ne' (by norm_num),
        Real.logb_rpow_eq_mul_logb_of_pos hw'_rpos, Real.logb_self_eq_one (by norm_num)] at hlog_bd
      have hge1 : (2048 : ℝ) ≤ Real.logb 2 (w' : ℝ) :=
        le_trans (by exact_mod_cast hlog_w'_ge) hlog_w'_r
      linarith
    · have hp_pos : (0 : ℝ) < (T.seedCardAt t : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by omega : 0 < d) (T.d0_le_seedCardAt (by omega))
      have hpj_gt : (T.seedCardAt t : ℝ) / 2 ≤ ((T.seedCardAt j.1 : ℝ) + 1) / 2 := by
        have : (T.seedCardAt t : ℝ) ≤ (T.seedCardAt j.1 : ℝ) :=
          by exact_mod_cast T.seedCardAt_mono (by omega) j.2.le
        linarith
      have hlog_bd := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) (hpj_gt.trans hB)
      rw [Real.logb_div hp_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at hlog_bd
      linarith
  have hsum_ge : (((ℓ - (t + 1) : ℕ) : ℝ)) * (Real.logb 2 (w : ℝ) / 16384) ≤ T.seedLen := by
    rw [T.seedLen_eq_sum (by omega)]
    let hiSet : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ => t + 1 ≤ j.1
    have hcard_hi : hiSet.card = ℓ - (t + 1) := by
      have heq : { j : Fin ℓ // t + 1 ≤ j.1 } ≃ Fin (ℓ - (t + 1)) :=
        { toFun := fun j => ⟨j.1.1 - (t + 1), by have := j.1.2; omega⟩
          invFun := fun k => ⟨⟨t + 1 + k.1, by have := k.2; omega⟩, Nat.le_add_right _ _⟩
          left_inv := fun j => Subtype.ext (Fin.ext (Nat.add_sub_cancel' j.2))
          right_inv := fun k => Fin.ext (Nat.add_sub_cancel_left _ _) }
      simpa [hiSet, Fintype.card_subtype] using Fintype.card_congr heq
    have hdeg_nn : ∀ j : Fin ℓ, 0 ≤ Real.logb 2 (T.deg j : ℝ) := fun j =>
      Real.logb_nonneg (by norm_num) (by exact_mod_cast T.deg_pos j)
    have hd_nn : 0 ≤ Real.logb 2 (d : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ d))
    calc (((ℓ - (t + 1) : ℕ) : ℝ)) * (Real.logb 2 (w : ℝ) / 16384)
        = ∑ _j ∈ hiSet, Real.logb 2 (w : ℝ) / 16384 := by rw [← hcard_hi, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ hiSet, Real.logb 2 (T.deg j : ℝ) :=
          Finset.sum_le_sum fun j hj => hdeg_ge_hi j (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j : Fin ℓ, Real.logb 2 (T.deg j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hdeg_nn j
      _ ≤ Real.logb 2 (d : ℝ) + ∑ j : Fin ℓ, Real.logb 2 (T.deg j : ℝ) := by linarith
  have ht_ub : ((t + 1 : ℕ) : ℝ) ≤ Real.logb 2 (Real.logb 2 (w : ℝ)) + 2 := by
    have h2t : ((2 ^ t : ℕ) : ℝ) ≤ (Nat.log 2 w' : ℝ) :=
      by exact_mod_cast Nat.pow_log_le_self 2 (by omega : Nat.log 2 w' ≠ 0)
    have hw'_w : Real.logb 2 (w' : ℝ) ≤ Real.logb 2 (w : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < w'))
        (by exact_mod_cast Nat.sqrt_le_self w)
    have hlogt : (t : ℝ) ≤ Real.logb 2 (Real.logb 2 (w : ℝ)) := by
      rw [← logb2_two_pow_nat t]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (h2t.trans (hlog_w'_r.trans hw'_w))
    push_cast; linarith
  have hlogw_nn : 0 ≤ Real.logb 2 (w : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ w))
  have hℓ_sub : (ℓ : ℝ) - Real.logb 2 (Real.logb 2 (w : ℝ)) - 2 ≤ ((ℓ - (t + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; linarith
  calc (((ℓ : ℝ) - Real.logb 2 (Real.logb 2 (w : ℝ)) - 2) * Real.logb 2 (w : ℝ)) / 16384
      = ((ℓ : ℝ) - Real.logb 2 (Real.logb 2 (w : ℝ)) - 2) * (Real.logb 2 (w : ℝ) / 16384) := by ring
    _ ≤ ((ℓ - (t + 1) : ℕ) : ℝ) * (Real.logb 2 (w : ℝ) / 16384) :=
        mul_le_mul_of_nonneg_right hℓ_sub (by linarith)
    _ ≤ T.seedLen := hsum_ge

end WidthHSGLowerBound

/-! ## Section 4: Appendix B — Non-Explicit Optimal INW Generators (`[F-HPV24-6]`) -/

section AppendixB

/-- Expectation of a coordinatewise product over independent uniform `Fin n → B` equals the
product of marginal expectations. -/
theorem avg_fin_pi_prod {B : Type} [Fintype B] [Nonempty B] :
    ∀ (n : ℕ) (g : Fin n → B → ℝ),
      avg (fun h : Fin n → B => ∏ i : Fin n, g i (h i)) =
        ∏ i : Fin n, avg (fun b : B => g i b)
  | 0, g => by simp [avg]
  | n + 1, g => by
    let e : (Fin (n + 1) → B) ≃ B × (Fin n → B) :=
      { toFun := fun h => (h 0, fun j => h j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun h => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => Prod.ext rfl rfl }
    have hsplit : (fun h : Fin (n + 1) → B => ∏ i : Fin (n + 1), g i (h i)) =
        fun h => g 0 (e h).1 * ∏ j : Fin n, g j.succ ((e h).2 j) :=
      funext fun h => Fin.prod_univ_succ fun i => g i (h i)
    let F : B × (Fin n → B) → ℝ := fun p => g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j)
    have heq : (avg fun h : Fin (n + 1) → B => g 0 (e h).1 * ∏ j : Fin n, g j.succ ((e h).2 j)) =
        avg F := avg_equiv e F
    rw [hsplit, heq]
    dsimp only [F]; rw [avg_prod]
    have hfact : ∀ b : B, avg (fun f : Fin n → B => g 0 b * ∏ j : Fin n, g j.succ (f j)) =
        g 0 b * avg (fun f : Fin n → B => ∏ j : Fin n, g j.succ (f j)) :=
      fun b => avg_const_mul _ _
    simp_rw [hfact, avg_mul_const, avg_fin_pi_prod n (fun j => g j.succ), Fin.prod_univ_succ]

private theorem bern_cgf_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t * μ) * (1 - μ + μ * Real.exp t) ≤ Real.exp (t ^ 2 / 8) := by
  let K : ℝ → ℝ := fun s => 1 - μ + μ * Real.exp s
  have hK_pos : ∀ s : ℝ, 0 < K s := fun s => by
    by_cases h0 : μ = 0
    · simp [K, h0]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hμ1)
        (mul_pos (lt_of_le_of_ne hμ0 (Ne.symm h0)) (Real.exp_pos s))
  let L : ℝ → ℝ := fun s => -s * μ + Real.log (K s)
  let L' : ℝ → ℝ := fun s => -μ + (μ * Real.exp s) / K s
  let L'' : ℝ → ℝ := fun s => ((1 - μ) * (μ * Real.exp s)) / (K s) ^ 2
  have hK_deriv : ∀ s : ℝ, HasDerivAt K (μ * Real.exp s) s := fun s =>
    ((hasDerivAt_const s (1 - μ)).add ((Real.hasDerivAt_exp s).const_mul μ)).congr_deriv
      (zero_add _)
  have hL_deriv : ∀ s : ℝ, HasDerivAt L (L' s) s := fun s => by
    have hlin : HasDerivAt (fun x : ℝ => -x * μ) (-μ) s := by
      simpa using ((hasDerivAt_id s).neg.mul_const μ)
    exact hlin.add ((hK_deriv s).log (hK_pos s).ne')
  have hL'_deriv : ∀ s : ℝ, HasDerivAt L' (L'' s) s := fun s => by
    have hnum := (Real.hasDerivAt_exp s).const_mul μ
    have hdiv := hnum.div (hK_deriv s) (hK_pos s).ne'
    have hadd := (hasDerivAt_const s (-μ)).add hdiv
    convert hadd using 1
    dsimp only [L'', K]; have hne := (hK_pos s).ne'; field_simp [hne]; ring
  have hL''_le : ∀ s : ℝ, L'' s ≤ 1 / 4 := fun s => by
    dsimp only [L'']; rw [div_le_iff₀ (sq_pos_of_pos (hK_pos s))]
    have ham := sq_nonneg ((1 - μ) - μ * Real.exp s)
    dsimp only [K]; nlinarith
  have hL'_le : ∀ x ∈ Set.Icc (0 : ℝ) t, L' x ≤ x / 4 := by
    refine image_le_of_deriv_right_le_deriv_boundary
      (fun x _ => (hL'_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hL'_deriv x).hasDerivWithinAt) (by simp [L', K])
      (by fun_prop) (fun x _ => ((hasDerivAt_id x).div_const 4).hasDerivWithinAt)
      (fun x _ => by simpa [one_div] using hL''_le x)
  have hL_le : L t ≤ t ^ 2 / 8 :=
    image_le_of_deriv_right_le_deriv_boundary
      (B := fun x : ℝ => x ^ 2 / 8) (B' := fun x : ℝ => x / 4)
      (fun x _ => (hL_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hL_deriv x).hasDerivWithinAt) (by simp [L, K])
      (by fun_prop)
      (fun x _ => by
        have hd := ((hasDerivAt_pow 2 x).div_const 8)
        convert hd.hasDerivWithinAt using 1; ring)
      (fun x hx => hL'_le x (Set.Ico_subset_Icc_self hx))
      (Set.right_mem_Icc.mpr ht)
  calc Real.exp (-t * μ) * (1 - μ + μ * Real.exp t)
      = Real.exp (-t * μ) * Real.exp (Real.log (K t)) := by rw [Real.exp_log (hK_pos t)]
    _ = Real.exp (L t) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (t ^ 2 / 8) := Real.exp_le_exp.mpr hL_le

/-- Finite-space **Hoeffding MGF lemma** (`hoeffding_cgf_le`):
for any `[0, 1]`-valued random variable `X : V → ℝ` on a finite nonempty domain `V` and any
real `t : ℝ`, `𝔼[exp(t · (X - 𝔼[X]))] ≤ exp(t² / 8)`. -/
theorem hoeffding_cgf_le {V : Type} [Fintype V] [Nonempty V] {X : V → ℝ}
    (hX : ∀ y, 0 ≤ X y ∧ X y ≤ 1) (t : ℝ) :
    avg (fun y => Real.exp (t * (X y - avg X))) ≤ Real.exp (t ^ 2 / 8) := by
  have hnonneg : ∀ {Y : V → ℝ}, (∀ y, 0 ≤ Y y ∧ Y y ≤ 1) → ∀ {s : ℝ}, 0 ≤ s →
      avg (fun y => Real.exp (s * (Y y - avg Y))) ≤ Real.exp (s ^ 2 / 8) := by
    intro Y hY s hs
    let μ := avg Y
    have hμ0 : 0 ≤ μ := avg_nonneg fun y => (hY y).1
    have hμ1 : μ ≤ 1 := by
      have := avg_mono (fun y => (hY y).2); rwa [avg_const] at this
    have hconv : ∀ y : V, Real.exp (s * Y y) ≤ (1 - Y y) + Y y * Real.exp s := fun y => by
      have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
        (sub_nonneg.mpr (hY y).2) (hY y).1 (by ring)
      simpa [mul_comm s (Y y)] using hc
    have havg_conv : avg (fun y => Real.exp (s * Y y)) ≤ 1 - μ + μ * Real.exp s := by
      have h1 := avg_mono hconv
      rw [show (fun y => (1 - Y y) + Y y * Real.exp s) =
          fun y => 1 - Y y + Y y * Real.exp s by rfl, avg_add, avg_sub, avg_const,
          avg_mul_const] at h1
      exact h1
    have hsplit : (fun y => Real.exp (s * (Y y - μ))) =
        fun y => Real.exp (-s * μ) * Real.exp (s * Y y) := funext fun y => by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, avg_const_mul]
    exact (mul_le_mul_of_nonneg_left havg_conv (Real.exp_pos _).le).trans
      (bern_cgf_le hμ0 hμ1 hs)
  rcases le_or_gt 0 t with ht | ht
  · exact hnonneg hX ht
  · let Y : V → ℝ := fun y => 1 - X y
    have hY : ∀ y, 0 ≤ Y y ∧ Y y ≤ 1 := fun y => ⟨by linarith [(hX y).2], by linarith [(hX y).1]⟩
    have havgY : avg Y = 1 - avg X := by
      change avg (fun y => 1 - X y) = 1 - avg X; rw [avg_sub, avg_const]
    have hrew : (fun y => Real.exp (t * (X y - avg X))) =
        fun y => Real.exp ((-t) * (Y y - avg Y)) := funext fun y => by
      congr 1; dsimp only [Y]; rw [havgY]; ring
    rw [hrew, show t ^ 2 / 8 = (-t) ^ 2 / 8 by ring]
    exact hnonneg hY (by linarith)

/-- **Lemma B.4 (`hpv24_lemma_B4`, Non-Explicit `1`-Outregular Graph via Hoeffding):**
Given `G : Fin S → α` (`0 < S`), `ε > 0`, and a finite family `F : ι → α × α → ℝ` taking values in
`[0, 1]` with `2 * |ι| < exp(2 ε² S)`, there exists a `1`-outregular graph `H : LabelledGraph (Fin S) (Fin 1)`
such that `(G, G ∘ H)` `ε`-fools every `f ∈ F` relative to independent `(G, G)`. -/
theorem hpv24_lemma_B4 {S : ℕ} (hS : 0 < S) {α ι : Type} [Fintype ι]
    (G : Fin S → α) (F : ι → α × α → ℝ) (hF : ∀ i p, 0 ≤ F i p ∧ F i p ≤ 1)
    {ε : ℝ} (hε : 0 < ε)
    (hcard : 2 * (Fintype.card ι : ℝ) < Real.exp (2 * ε ^ 2 * (S : ℝ))) :
    ∃ H : LabelledGraph (Fin S) (Fin 1), ∀ i : ι,
      |avg (fun s : Fin S => F i (G s, G (H.nbr s ⟨0, Nat.one_pos⟩))) -
        avg (fun p : Fin S × Fin S => F i (G p.1, G p.2))| ≤ ε := by
  haveI : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  let D : ι → (Fin S → Fin S) → ℝ := fun i h =>
    avg (fun s : Fin S => F i (G s, G (h s))) -
      avg (fun p : Fin S × Fin S => F i (G p.1, G p.2))
  have htail : ∀ (i : ι) (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      avg (fun h : Fin S → Fin S => if ε < sgn * D i h then (1 : ℝ) else 0) ≤
        Real.exp (-2 * ε ^ 2 * (S : ℝ)) := by
    intro i sgn hsgn
    let t : ℝ := sgn * (4 * ε)
    let μ : Fin S → ℝ := fun s => avg (fun y : Fin S => F i (G s, G y))
    have hμ_avg : avg μ = avg (fun p : Fin S × Fin S => F i (G p.1, G p.2)) :=
      (avg_prod (fun p : Fin S × Fin S => F i (G p.1, G p.2))).symm
    have hsum_diff : ∀ h : Fin S → Fin S,
        t * (S : ℝ) * D i h = ∑ s : Fin S, t * (F i (G s, G (h s)) - μ s) := by
      intro h
      have hS_ne : (S : ℝ) ≠ 0 := by positivity
      have hsum1 : (S : ℝ) * avg (fun s : Fin S => F i (G s, G (h s))) =
          ∑ s : Fin S, F i (G s, G (h s)) := by
        unfold avg; rw [Fintype.card_fin, mul_div_cancel₀ _ hS_ne]
      have hsum2 : (S : ℝ) * avg μ = ∑ s : Fin S, μ s := by
        unfold avg; rw [Fintype.card_fin, mul_div_cancel₀ _ hS_ne]
      calc t * (S : ℝ) * D i h
          = t * ((S : ℝ) * avg (fun s : Fin S => F i (G s, G (h s))) - (S : ℝ) * avg μ) := by
            dsimp only [D]; rw [← hμ_avg]; ring
        _ = ∑ s : Fin S, t * (F i (G s, G (h s)) - μ s) := by
            rw [hsum1, hsum2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hexp_pt : ∀ h : Fin S → Fin S,
        (if ε < sgn * D i h then (1 : ℝ) else 0) ≤
          Real.exp (-4 * ε ^ 2 * (S : ℝ)) * Real.exp (t * (S : ℝ) * D i h) := by
      intro h; rw [← Real.exp_add]
      split_ifs with hlt
      · rw [Real.one_le_exp_iff]
        have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
        have hmul_pos : (0 : ℝ) ≤ 4 * ε * (S : ℝ) := by positivity
        dsimp only [t]
        rcases hsgn with rfl | rfl
        · have hlt' : ε ≤ D i h := by simpa using hlt.le
          have hle : (4 * ε * (S : ℝ)) * ε ≤ (4 * ε * (S : ℝ)) * D i h :=
            mul_le_mul_of_nonneg_left hlt' hmul_pos
          linarith
        · have hle : (4 * ε * (S : ℝ)) * ε ≤ (4 * ε * (S : ℝ)) * ((-1 : ℝ) * D i h) :=
            mul_le_mul_of_nonneg_left hlt.le hmul_pos
          linarith
      · exact (Real.exp_pos _).le
    have hmgf : avg (fun h : Fin S → Fin S => Real.exp (t * (S : ℝ) * D i h)) ≤
        Real.exp (2 * ε ^ 2 * (S : ℝ)) := by
      have hprod_eq : (fun h : Fin S → Fin S => Real.exp (t * (S : ℝ) * D i h)) =
          fun h => ∏ s : Fin S, Real.exp (t * (F i (G s, G (h s)) - μ s)) := funext fun h => by
        rw [hsum_diff h, Real.exp_sum]
      rw [hprod_eq, avg_fin_pi_prod S (fun s y => Real.exp (t * (F i (G s, G y) - μ s)))]
      calc ∏ s : Fin S, avg (fun y : Fin S => Real.exp (t * (F i (G s, G y) - μ s)))
          ≤ ∏ _s : Fin S, Real.exp (t ^ 2 / 8) :=
            Finset.prod_le_prod₀ (fun _ _ => avg_nonneg fun _ => (Real.exp_pos _).le)
              (fun s _ => hoeffding_cgf_le (fun y => hF i (G s, G y)) t)
        _ = Real.exp (2 * ε ^ 2 * (S : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            congr 1; rcases hsgn with rfl | rfl <;> dsimp only [t] <;> ring
    calc avg (fun h : Fin S → Fin S => if ε < sgn * D i h then (1 : ℝ) else 0)
        ≤ avg (fun h : Fin S → Fin S =>
            Real.exp (-4 * ε ^ 2 * (S : ℝ)) * Real.exp (t * (S : ℝ) * D i h)) := avg_mono hexp_pt
      _ = Real.exp (-4 * ε ^ 2 * (S : ℝ)) * avg (fun h => Real.exp (t * (S : ℝ) * D i h)) :=
          avg_const_mul _ _
      _ ≤ Real.exp (-4 * ε ^ 2 * (S : ℝ)) * Real.exp (2 * ε ^ 2 * (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp (-2 * ε ^ 2 * (S : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hbad : avg (fun h : Fin S → Fin S => ∑ i : ι, (if ε < |D i h| then (1 : ℝ) else 0)) < 1 := by
    have hsplit : ∀ h : Fin S → Fin S, (∑ i : ι, if ε < |D i h| then (1 : ℝ) else 0) ≤
        ∑ i : ι, ((if ε < D i h then (1 : ℝ) else 0) +
          (if ε < (-1 : ℝ) * D i h then (1 : ℝ) else 0)) := fun h => by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h1 : ε < |D i h|
      · simp only [h1, ↓reduceIte]
        rcases lt_abs.mp h1 with hpos | hneg
        · simp only [hpos, ↓reduceIte]
          linarith [show (0 : ℝ) ≤ if ε < (-1 : ℝ) * D i h then 1 else 0 by split_ifs <;> norm_num]
        · have hneg' : ε < (-1 : ℝ) * D i h := by linarith
          simp only [hneg', ↓reduceIte]
          linarith [show (0 : ℝ) ≤ if ε < D i h then 1 else 0 by split_ifs <;> norm_num]
      · simp only [h1, ↓reduceIte]; positivity
    have havg_sum : ∀ f : (Fin S → Fin S) → ι → ℝ,
        avg (fun h => ∑ i : ι, f h i) = ∑ i : ι, avg (fun h => f h i) := fun f => by
      unfold avg; rw [Finset.sum_comm, Finset.sum_div]
    have hle_sum : avg (fun h => ∑ i : ι, if ε < |D i h| then (1 : ℝ) else 0) ≤
        2 * (Fintype.card ι : ℝ) * Real.exp (-2 * ε ^ 2 * (S : ℝ)) := by
      calc _ ≤ avg (fun h => ∑ i : ι, ((if ε < D i h then (1 : ℝ) else 0) +
            (if ε < (-1 : ℝ) * D i h then (1 : ℝ) else 0))) := avg_mono hsplit
        _ = ∑ i : ι, (avg (fun h => if ε < D i h then (1 : ℝ) else 0) +
            avg (fun h => if ε < (-1 : ℝ) * D i h then (1 : ℝ) else 0)) := by
            rw [havg_sum]; refine Finset.sum_congr rfl fun i _ => avg_add _ _
        _ ≤ ∑ _i : ι, (Real.exp (-2 * ε ^ 2 * (S : ℝ)) + Real.exp (-2 * ε ^ 2 * (S : ℝ))) :=
            Finset.sum_le_sum fun i _ => add_le_add
              (by simpa using htail i 1 (Or.inl rfl)) (htail i (-1) (Or.inr rfl))
        _ = 2 * (Fintype.card ι : ℝ) * Real.exp (-2 * ε ^ 2 * (S : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hlt1 : 2 * (Fintype.card ι : ℝ) * Real.exp (-2 * ε ^ 2 * (S : ℝ)) < 1 := by
      rw [show (-2 * ε ^ 2 * (S : ℝ)) = -(2 * ε ^ 2 * (S : ℝ)) by ring, Real.exp_neg]
      exact (mul_inv_lt_iff₀ (Real.exp_pos _)).mpr (by simpa using hcard)
    exact lt_of_le_of_lt hle_sum hlt1
  have hex : ∃ h : Fin S → Fin S, ∑ i : ι, (if ε < |D i h| then (1 : ℝ) else 0) < 1 := by
    by_contra hnone; push Not at hnone
    have := avg_mono hnone; rw [avg_const] at this; linarith
  obtain ⟨h, hh⟩ := hex
  refine ⟨⟨fun s _ => h s⟩, fun i => ?_⟩
  by_contra hgt; push Not at hgt
  change ε < |D i h| at hgt
  have h1 : (1 : ℝ) ≤ ∑ j : ι, if ε < |D j h| then (1 : ℝ) else 0 := by
    have hmem := Finset.single_le_sum (fun j _ => by split_ifs <;> norm_num :
        ∀ j ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ if ε < |D j h| then 1 else 0)
      (Finset.mem_univ i)
    simp only [hgt, ↓reduceIte] at hmem; exact hmem
  linarith

/-- Index of top-down half-word restrictions from length `2 ^ ℓ` down to `2 ^ (ℓ - t)`. -/
def ResKey (d ℓ : ℕ) : ℕ → Type
  | 0 => Fin 1
  | t + 1 => Bool × Word (Fin d) (ℓ - (t + 1)) × ResKey d ℓ t

instance resKey_fintype (d ℓ : ℕ) : (t : ℕ) → Fintype (ResKey d ℓ t)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | t + 1 =>
    haveI := resKey_fintype d ℓ t
    inferInstanceAs (Fintype (Bool × Word (Fin d) (ℓ - (t + 1)) × ResKey d ℓ t))

private theorem card_word {α : Type} [Fintype α] :
    ∀ k : ℕ, Fintype.card (Word α k) = Fintype.card α ^ (2 ^ k)
  | 0 => by change Fintype.card α = Fintype.card α ^ 1; rw [pow_one]
  | k + 1 => by
    change Fintype.card (Word α k × Word α k) = _
    rw [Fintype.card_prod, card_word k, ← pow_add, pow_succ', two_mul]

private theorem card_resKey_le (d ℓ : ℕ) :
    ∀ (t : ℕ), t ≤ ℓ → Fintype.card (ResKey d ℓ t) ≤ 2 ^ t * d ^ (2 ^ ℓ - 2 ^ (ℓ - t))
  | 0, _ => by change Fintype.card (Fin 1) ≤ 1 * d ^ (2 ^ ℓ - 2 ^ (ℓ - 0)); simp [Fintype.card_fin]
  | t + 1, ht => by
    have ih := card_resKey_le d ℓ t (Nat.le_of_succ_le ht)
    change Fintype.card (Bool × Word (Fin d) (ℓ - (t + 1)) × ResKey d ℓ t) ≤ _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, card_word, Fintype.card_fin]
    have hexp : 2 ^ (ℓ - (t + 1)) + (2 ^ ℓ - 2 ^ (ℓ - t)) = 2 ^ ℓ - 2 ^ (ℓ - (t + 1)) := by
      have h2 : 2 ^ (ℓ - t) = 2 ^ (ℓ - (t + 1)) + 2 ^ (ℓ - (t + 1)) := by
        rw [show ℓ - t = ℓ - (t + 1) + 1 by omega, pow_succ', two_mul]
      have hle : 2 ^ (ℓ - t) ≤ 2 ^ ℓ := two_pow_le_two_pow (by omega)
      rw [h2] at hle ⊢
      have h1 : 2 ^ (ℓ - (t + 1)) ≤ 2 ^ ℓ := le_trans (Nat.le_add_right _ _) hle
      zify [hle, h1]; ring
    calc 2 * (d ^ (2 ^ (ℓ - (t + 1))) * Fintype.card (ResKey d ℓ t))
        ≤ 2 * (d ^ (2 ^ (ℓ - (t + 1))) * (2 ^ t * d ^ (2 ^ ℓ - 2 ^ (ℓ - t)))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ ih)
      _ = 2 ^ (t + 1) * d ^ (2 ^ (ℓ - (t + 1)) + (2 ^ ℓ - 2 ^ (ℓ - t))) := by
          rw [pow_succ', pow_add]; ring
      _ = 2 ^ (t + 1) * d ^ (2 ^ ℓ - 2 ^ (ℓ - (t + 1))) := by rw [hexp]

private theorem card_resKey_le_top {d ℓ t : ℕ} (hd : 1 ≤ d) (ht : t ≤ ℓ) :
    Fintype.card (ResKey d ℓ t) ≤ 2 ^ ℓ * d ^ (2 ^ ℓ) :=
  (card_resKey_le d ℓ t ht).trans
    (Nat.mul_le_mul (two_pow_le_two_pow ht) (Nat.pow_le_pow_right hd (Nat.sub_le _ _)))

private def wordCast {α : Type} {m n : ℕ} (h : m = n) (w : Word α m) : Word α n :=
  cast (congrArg (Word α) h) w

private def evalResKey {d ℓ M : ℕ} (F : Fin M → Word (Fin d) ℓ → ℝ) :
    {t : ℕ} → t ≤ ℓ → Fin M × ResKey d ℓ t → Word (Fin d) (ℓ - t) → ℝ
  | 0, _, (i, _), w => F i w
  | t + 1, ht, (i, side, u, r), w =>
    let pair : Word (Fin d) (ℓ - (t + 1) + 1) := if side then (w, u) else (u, w)
    evalResKey F (Nat.le_of_succ_le ht) (i, r) (wordCast (by omega) pair)

private theorem evalResKey_bounds {d ℓ M : ℕ} (F : Fin M → Word (Fin d) ℓ → ℝ)
    (hF : ∀ i w, 0 ≤ F i w ∧ F i w ≤ 1) :
    ∀ {t : ℕ} (ht : t ≤ ℓ) (q : Fin M × ResKey d ℓ t) (w : Word (Fin d) (ℓ - t)),
      0 ≤ evalResKey F ht q w ∧ evalResKey F ht q w ≤ 1
  | 0, _, (i, _), w => hF i w
  | _ + 1, _, (i, _, _, r), _ => evalResKey_bounds F hF _ (i, r) _

private theorem wordCast_wordCast {α : Type} {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (w : Word α a) : wordCast h2 (wordCast h1 w) = wordCast (h1.trans h2) w := by
  subst h1 h2; rfl

private def evalResAt {d ℓ M : ℕ} (F : Fin M → Word (Fin d) ℓ → ℝ) (k : ℕ) (hk : k ≤ ℓ)
    (q : Fin M × ResKey d ℓ (ℓ - k)) (w : Word (Fin d) k) : ℝ :=
  evalResKey F (Nat.sub_le ℓ k) q (wordCast (by omega) w)

private def resCons {d ℓ k : ℕ} (side : Bool) (hk : k + 1 ≤ ℓ) (u : Word (Fin d) k)
    (r : ResKey d ℓ (ℓ - (k + 1))) : ResKey d ℓ (ℓ - k) :=
  cast (congrArg (ResKey d ℓ) (by omega : ℓ - (k + 1) + 1 = ℓ - k))
    ((side, wordCast (by omega : k = ℓ - (ℓ - (k + 1) + 1)) u, r) :
      ResKey d ℓ (ℓ - (k + 1) + 1))

private theorem evalResKey_resCast {d ℓ M : ℕ} (F : Fin M → Word (Fin d) ℓ → ℝ)
    {s₁ s₂ : ℕ} (h : s₁ = s₂) (hs₁ : s₁ ≤ ℓ) (hs₂ : s₂ ≤ ℓ)
    (i : Fin M) (r : ResKey d ℓ s₁) (w : Word (Fin d) (ℓ - s₂)) :
    evalResKey F hs₂ (i, cast (congrArg (ResKey d ℓ) h) r) w =
      evalResKey F hs₁ (i, r) (wordCast (by subst h; rfl) w) := by
  subst h; rfl

private theorem evalResKey_step_cast {d ℓ M : ℕ} (F : Fin M → Word (Fin d) ℓ → ℝ)
    {t m : ℕ} (ht1 : t + 1 ≤ ℓ) (hm : m = ℓ - (t + 1)) (hs2 : m + 1 = ℓ - t)
    (i : Fin M) (r : ResKey d ℓ t) (u v : Word (Fin d) m) :
    evalResKey F (Nat.le_of_succ_le ht1) (i, r) (wordCast hs2 ((u, v) : Word (Fin d) (m + 1))) =
      evalResKey F ht1 (i, ((false, wordCast hm u, r) : ResKey d ℓ (t + 1))) (wordCast hm v) ∧
    evalResKey F (Nat.le_of_succ_le ht1) (i, r) (wordCast hs2 ((u, v) : Word (Fin d) (m + 1))) =
      evalResKey F ht1 (i, ((true, wordCast hm v, r) : ResKey d ℓ (t + 1))) (wordCast hm u) := by
  subst hm; constructor <;> rfl

private theorem evalResKey_cast_arg {d ℓ M : ℕ} (F : Fin M → Word (Fin d) ℓ → ℝ)
    {s₁ s₂ : ℕ} (h : s₁ = s₂) (hs₁ : s₁ ≤ ℓ) (hs₂ : s₂ ≤ ℓ)
    (i : Fin M) (r₁ : ResKey d ℓ s₁) (r₂ : ResKey d ℓ s₂) (hr : HEq r₂ r₁)
    (w₁ : Word (Fin d) (ℓ - s₁)) (w₂ : Word (Fin d) (ℓ - s₂)) (hw : HEq w₂ w₁) :
    evalResKey F hs₂ (i, r₂) w₂ = evalResKey F hs₁ (i, r₁) w₁ := by
  subst h; cases eq_of_heq hr; cases eq_of_heq hw; rfl

private theorem evalResKey_resCons {d ℓ M k : ℕ} (F : Fin M → Word (Fin d) ℓ → ℝ)
    (hk : k + 1 ≤ ℓ) (side : Bool) (u : Word (Fin d) k)
    (r : ResKey d ℓ (ℓ - (k + 1))) (v : Word (Fin d) k) (i : Fin M) :
    evalResKey F (by omega : ℓ - (k + 1) + 1 ≤ ℓ)
        (i, ((side, wordCast (by omega : k = ℓ - (ℓ - (k + 1) + 1)) u, r) :
          ResKey d ℓ (ℓ - (k + 1) + 1)))
        (wordCast (by omega : k = ℓ - (ℓ - (k + 1) + 1)) v) =
      evalResAt F k (Nat.le_of_succ_le hk) (i, resCons side hk u r) v := by
  dsimp only [evalResAt]
  exact (evalResKey_cast_arg F (by omega : ℓ - (k + 1) + 1 = ℓ - k) (by omega)
    (Nat.sub_le ℓ k) i _ (resCons side hk u r)
    (by dsimp only [resCons]; exact cast_heq _ _)
    (wordCast (by omega) v) (wordCast (by omega) v)
    ((cast_heq _ _).trans (cast_heq _ _).symm)).symm

private theorem evalResAt_pair {d ℓ M k : ℕ} (F : Fin M → Word (Fin d) ℓ → ℝ)
    (hk : k + 1 ≤ ℓ) (i : Fin M) (r : ResKey d ℓ (ℓ - (k + 1))) (u v : Word (Fin d) k) :
    evalResAt F (k + 1) hk (i, r) ((u, v) : Word (Fin d) (k + 1)) =
        evalResAt F k (Nat.le_of_succ_le hk) (i, resCons false hk u r) v ∧
      evalResAt F (k + 1) hk (i, r) ((u, v) : Word (Fin d) (k + 1)) =
        evalResAt F k (Nat.le_of_succ_le hk) (i, resCons true hk v r) u := by
  have h1 := evalResKey_step_cast F (t := ℓ - (k + 1)) (m := k) (by omega) (by omega) (by omega) i r u v
  exact ⟨h1.1.trans (evalResKey_resCons F hk false u r v i),
    h1.2.trans (evalResKey_resCons F hk true v r u i)⟩

private def degB1 (d ℓ r : ℕ) (j : Fin ℓ) : ℕ :=
  if j.1 < r then d ^ (2 ^ j.1) else 1

private theorem degB1_pos {d : ℕ} (hd : 0 < d) (ℓ r : ℕ) (j : Fin ℓ) : 0 < degB1 d ℓ r j := by
  unfold degB1; split_ifs; exacts [Nat.pow_pos hd, Nat.one_pos]

private structure B1Prefix (d ℓ r k : ℕ) (hk : k ≤ ℓ) where
  graphs : (j : Fin ℓ) → j.1 < k →
    LabelledGraph (Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) j.1) (Fin (degB1 d ℓ r j))

private def B1Prefix.genAt {d ℓ r k : ℕ} {hk : k ≤ ℓ} (P : B1Prefix d ℓ r k hk) :
    (m : ℕ) → m ≤ k → Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) m → Word (Fin d) m
  | 0, _, x => x
  | m + 1, hm, z =>
    have hm' : m < ℓ := lt_of_lt_of_le hm hk
    let p : Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) m × extLab ℓ (degB1 d ℓ r) m := z
    let g := P.graphs ⟨m, hm'⟩ hm
    ((P.genAt m (by omega) p.1,
      P.genAt m (by omega) (g.nbr p.1 (extLabEquiv (degB1 d ℓ r) ⟨m, hm'⟩ p.2))) :
      Word (Fin d) m × Word (Fin d) m)

private theorem B1Prefix.genAt_le {d ℓ r k : ℕ} {hk : k ≤ ℓ} (P : B1Prefix d ℓ r k hk)
    (m : ℕ) (hm : m ≤ k) (hmk : m ≤ ℓ) (P' : B1Prefix d ℓ r m hmk)
    (hagree : ∀ j hj, P.graphs j (lt_of_lt_of_le hj hm) = P'.graphs j hj) :
    ∀ n (hn : n ≤ m) z, P.genAt n (hn.trans hm) z = P'.genAt n hn z
  | 0, _, _ => rfl
  | n + 1, hn, z => by
    obtain ⟨z₁, e⟩ := (z : Seed _ _ n × extLab ℓ _ n)
    change (P.genAt n _ z₁, P.genAt n _ ((P.graphs ⟨n, _⟩ _).nbr z₁ _)) =
      (P'.genAt n _ z₁, P'.genAt n _ ((P'.graphs ⟨n, _⟩ _).nbr z₁ _))
    rw [P.genAt_le m hm hmk P' hagree n (by omega) z₁,
      P.genAt_le m hm hmk P' hagree n (by omega), hagree ⟨n, _⟩ hn]

private def B1Prefix.toTower {d ℓ r : ℕ} (hd : 0 < d) (P : B1Prefix d ℓ r ℓ le_rfl) :
    INWGraphTower d ℓ where
  deg := degB1 d ℓ r
  deg_pos := degB1_pos hd ℓ r
  graph j := P.graphs j j.2

private theorem B1Prefix.toTower_genAt {d ℓ r : ℕ} (hd : 0 < d) (P : B1Prefix d ℓ r ℓ le_rfl) :
    ∀ (k : ℕ) (hk : k ≤ ℓ) z, (P.toTower hd).genAt k hk z = P.genAt k hk z
  | 0, _, _ => rfl
  | k + 1, hk, z => by
    obtain ⟨z₁, e⟩ := (z : Seed _ _ k × extLab ℓ _ k)
    change ((P.toTower hd).genAt k _ z₁,
        (P.toTower hd).genAt k _ (((P.toTower hd).graph ⟨k, _⟩).nbr z₁ _)) =
      (P.genAt k _ z₁, P.genAt k _ ((P.graphs ⟨k, _⟩ _).nbr z₁ _))
    rw [P.toTower_genAt hd k (by omega) z₁, P.toTower_genAt hd k (by omega)]; rfl

private theorem seedCard_degB1 (d ℓ r : ℕ) :
    ∀ k ≤ ℓ, Fintype.card (Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) k) = d ^ (2 ^ min k r)
  | 0, _ => by simp [Seed.card_zero]
  | k + 1, hk => by
    have hk' : k < ℓ := by omega
    rw [Seed.card_succ, seedCard_degB1 d ℓ r k (by omega), card_extLab_of_lt (degB1 d ℓ r) ⟨k, hk'⟩]
    unfold degB1; dsimp only; split_ifs with hlt
    · rw [Nat.min_eq_left hlt.le, Nat.min_eq_left hlt, ← pow_add, pow_succ, mul_two]
    · have hge : r ≤ k := Nat.not_lt.mp hlt
      rw [Nat.min_eq_right (hge.trans (Nat.le_succ k)), Nat.min_eq_right hge, mul_one]

private noncomputable def completeB1Prefix {d ℓ r : ℕ} (_hd : 0 < d) (k : ℕ) (hk : k ≤ ℓ)
    (hkr : k ≤ r) : B1Prefix d ℓ r k hk where
  graphs j hj :=
    have hcard : Fintype.card (Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) j.1) = degB1 d ℓ r j := by
      have hjr : j.1 < r := lt_of_lt_of_le hj hkr
      rw [seedCard_degB1 d ℓ r j.1 j.2.le, Nat.min_eq_left hjr.le]; simp [degB1, hjr]
    relabelEdges (completeGraph _) (finCongr hcard.symm)

private theorem completeB1Prefix_bijective {d ℓ r : ℕ} (hd : 0 < d) :
    ∀ (k : ℕ) (hk : k ≤ ℓ) (hkr : k ≤ r),
      Function.Bijective ((completeB1Prefix hd k hk hkr).genAt k le_rfl)
  | 0, _, _ => Function.bijective_id
  | k + 1, hk, hkr => by
    have hk' : k ≤ ℓ := Nat.le_of_succ_le hk
    have hkr' : k ≤ r := Nat.le_of_succ_le hkr
    have ih := completeB1Prefix_bijective hd k hk' hkr'
    let Psub := completeB1Prefix hd k hk' hkr'
    let P := completeB1Prefix hd (k + 1) hk hkr
    have heq : ∀ z : Seed _ _ k, P.genAt k (Nat.le_succ k) z = Psub.genAt k le_rfl z :=
      fun z => P.genAt_le k (Nat.le_succ k) hk' Psub (fun _ _ => rfl) k le_rfl z
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    haveI : ∀ t, Nonempty (extLab ℓ (degB1 d ℓ r) t) := extLabNonempty (degB1_pos hd ℓ r)
    have hcard_k : Fintype.card (Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) k) = degB1 d ℓ r ⟨k, hk⟩ := by
      rw [seedCard_degB1 d ℓ r k hk', Nat.min_eq_left hkr']
      simp [degB1, show k < r from hkr]
    let eExt := (extLabEquiv (degB1 d ℓ r) ⟨k, hk⟩).trans
      ((finCongr hcard_k.symm).trans
        (Fintype.equivFin (Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) k)).symm)
    have hfun : P.genAt (k + 1) le_rfl = fun z : Seed _ _ k × extLab ℓ _ k =>
        ((Psub.genAt k le_rfl z.1, Psub.genAt k le_rfl (eExt z.2)) :
          Word (Fin d) k × Word (Fin d) k) := by
      funext ⟨z₁, e⟩
      change (P.genAt k _ z₁, P.genAt k _ ((P.graphs ⟨k, hk⟩ _).nbr z₁ _)) = _
      rw [heq z₁, heq]; rfl
    rw [hfun]
    exact ((Equiv.ofBijective _ ih).prodCongr (eExt.trans (Equiv.ofBijective _ ih))).bijective

private theorem real_logb_le_self {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ x := by
  by_cases hx1 : x < 1
  · exact (Real.logb_neg (by norm_num) hx hx1).le.trans hx.le
  · push Not at hx1
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
    rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
    have hlogx : Real.log x ≤ x / 2 :=
      (by linarith : Real.log x ≤ x / Real.exp 1).trans
        (div_le_div_of_nonneg_left hx.le (by norm_num) (by linarith [Real.exp_one_gt_d9]))
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [Real.logb]
    have hx2_nn : 0 ≤ x / 2 := by positivity
    exact (div_le_div₀ hx2_nn hlogx (by norm_num) hlog2.le).trans_eq (by ring)

private theorem b1_seedBound {d ℓ M r : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {L : ℝ} (hL_pos : 0 < L)
    (hL_def : L = (((2 ^ (2 * ℓ) : ℕ) : ℝ) / ε ^ 2) *
      Real.log (2 * ((M : ℝ) + 1) * ((2 ^ ℓ : ℕ) : ℝ) * ((d : ℝ) ^ (2 ^ ℓ))))
    (hmin : 0 < r → ((d ^ (2 ^ (r - 1)) : ℕ) : ℝ) ≤ L) :
    Real.logb 2 ((d ^ (2 ^ r) : ℕ) : ℝ) ≤
      2 * Real.logb 2 (Real.logb 2 ((M : ℝ) + 2) + 2) +
        6 * Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / ε) + 3 * Real.logb 2 (d : ℝ) + 4 := by
  let Q : ℝ := 2 * ((M : ℝ) + 1) * ((2 ^ ℓ : ℕ) : ℝ) * ((d : ℝ) ^ (2 ^ ℓ))
  let A : ℝ := Real.logb 2 ((M : ℝ) + 2) + 2
  let B : ℝ := Real.logb 2 (d : ℝ)
  let nR : ℝ := ((2 ^ ℓ : ℕ) : ℝ)
  have hQ_ge4 : 4 ≤ Q := by
    have h2 : (2 : ℝ) ≤ (d : ℝ) ^ (2 ^ ℓ) :=
      by exact_mod_cast hd.trans (Nat.le_self_pow (Nat.two_pow_pos ℓ).ne' d)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ M by positivity]
    have h2l : (1 : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_two_pow (n := ℓ))
    have hprod1 : (2 : ℝ) ≤ 2 * ((M : ℝ) + 1) * ((2 ^ ℓ : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ 2 * ((M : ℝ) + 1) := by linarith
      nlinarith
    dsimp only [Q]; nlinarith
  have hA_ge2 : 2 ≤ A := by
    have : 0 ≤ Real.logb 2 ((M : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [show (0 : ℝ) ≤ M by positivity])
    linarith
  have hB_ge1 : 1 ≤ B := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) (by exact_mod_cast hd)
  have hn_ge1 : 1 ≤ nR := by
    change (1 : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ); exact_mod_cast (Nat.one_le_two_pow (n := ℓ))
  have hlogQ_le : Real.log Q ≤ 3 * A * nR * B := by
    have hQ_le : Q ≤ 2 * ((M : ℝ) + 2) * nR * (d : ℝ) ^ (2 ^ ℓ) := by
      dsimp only [Q, nR]; gcongr; linarith
    have h1 : Real.log Q ≤ Real.logb 2 Q := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [Real.log_nonneg (by linarith : 1 ≤ Q), Real.log_two_lt_d9]
    have h2 : Real.logb 2 Q ≤ 1 + Real.logb 2 ((M : ℝ) + 2) + (ℓ : ℝ) + nR * B := by
      have h3 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hQ_le
      have h4 : Real.logb 2 (2 * ((M : ℝ) + 2) * nR * (d : ℝ) ^ (2 ^ ℓ)) =
          1 + Real.logb 2 ((M : ℝ) + 2) + (ℓ : ℝ) + nR * B := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
          show Real.logb 2 nR = (ℓ : ℝ) by dsimp only [nR]; exact logb2_two_pow_nat ℓ,
          Real.logb_pow]
      exact h3.trans_eq h4
    have hℓ_n : (ℓ : ℝ) ≤ nR := by
      change (ℓ : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ); exact_mod_cast (Nat.lt_two_pow_self (n := ℓ)).le
    have hA_B : A ≤ A * B := by nlinarith
    have hAB_n : A * B ≤ A * nR * B := by nlinarith
    nlinarith
  have hL_le : L ≤ (nR / ε) ^ 2 * (3 * A * nR * B) := by
    have hpow2 : ((2 ^ (2 * ℓ) : ℕ) : ℝ) = nR ^ 2 := by
      dsimp only [nR]; rw [two_mul, pow_add]; push_cast; ring
    rw [hL_def, hpow2, div_pow]; gcongr
  have hlogL : Real.logb 2 L ≤ 2 * Real.logb 2 (nR / ε) + 2 + Real.logb 2 A +
      Real.logb 2 nR + Real.logb 2 B := by
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hL_pos hL_le
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (by positivity)] at hmono
    have hlog3 : Real.logb 2 3 ≤ 2 :=
      (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
        (by norm_num : (3 : ℝ) ≤ ((2 ^ 2 : ℕ) : ℝ))).trans_eq (logb2_two_pow_nat 2)
    linarith
  have hn_eps : Real.logb 2 nR ≤ Real.logb 2 (nR / ε) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) ((le_div_iff₀ hε0).mpr (by nlinarith))
  have hB_le : Real.logb 2 B ≤ B := real_logb_le_self (by linarith)
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have h0 : Real.logb 2 ((d ^ (2 ^ 0) : ℕ) : ℝ) = B := by simp [B]
    have hA_nn : 0 ≤ Real.logb 2 A := Real.logb_nonneg (by norm_num) (by linarith)
    have hne_nn : 0 ≤ Real.logb 2 (nR / ε) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hε0).mpr (by linarith))
    rw [h0]; linarith
  · have hpow_r : d ^ (2 ^ r) = (d ^ (2 ^ (r - 1))) ^ 2 := by
      rw [← pow_mul, ← pow_succ, show r - 1 + 1 = r by omega]
    have hlog_r : Real.logb 2 ((d ^ (2 ^ r) : ℕ) : ℝ) ≤ 2 * Real.logb 2 L := by
      rw [hpow_r, Nat.cast_pow, Real.logb_pow]
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) (hmin hrpos)) (by norm_num)
    linarith

private theorem abs_sub_le_three (a b c d : ℝ) :
    |a - d| ≤ |a - b| + (|b - c| + |c - d|) := by
  have h1 := abs_add_le (a - b) (b - d)
  have h2 := abs_add_le (b - c) (c - d)
  rw [show (a - b) + (b - d) = a - d by ring] at h1
  rw [show (b - c) + (c - d) = b - d by ring] at h2
  linarith

private theorem b1_card_bound {d ℓ M r k : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε)
    (_hk : k + 1 ≤ ℓ)
    (hS_gt : (((2 ^ (2 * ℓ) : ℕ) : ℝ) / ε ^ 2) *
      Real.log (2 * ((M : ℝ) + 1) * ((2 ^ ℓ : ℕ) : ℝ) * ((d : ℝ) ^ (2 ^ ℓ))) <
        ((d ^ (2 ^ r) : ℕ) : ℝ)) :
    2 * (Fintype.card (Fin M × ResKey d ℓ (ℓ - (k + 1))) : ℝ) <
      Real.exp (2 * (ε / ((2 ^ ℓ : ℕ) : ℝ)) ^ 2 * ((d ^ (2 ^ r) : ℕ) : ℝ)) := by
  have hd_pos : 0 < d := by omega
  let δ : ℝ := ε / ((2 ^ ℓ : ℕ) : ℝ)
  let S : ℕ := d ^ (2 ^ r)
  let ι := Fin M × ResKey d ℓ (ℓ - (k + 1))
  let Q : ℝ := 2 * ((M : ℝ) + 1) * ((2 ^ ℓ : ℕ) : ℝ) * ((d : ℝ) ^ (2 ^ ℓ))
  have hcard_nat : Fintype.card ι ≤ M * (2 ^ ℓ * d ^ (2 ^ ℓ)) := by
    dsimp only [ι]; rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left M (card_resKey_le_top (by omega : 1 ≤ d) (Nat.sub_le ℓ (k + 1)))
  have h1 : 2 * (Fintype.card ι : ℝ) < Q := by
    have hle : 2 * (Fintype.card ι : ℝ) ≤
        2 * (M : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) * ((d : ℝ) ^ (2 ^ ℓ)) := by
      have : (Fintype.card ι : ℝ) ≤ (M : ℝ) * (((2 ^ ℓ : ℕ) : ℝ) * (d : ℝ) ^ (2 ^ ℓ)) :=
        by exact_mod_cast hcard_nat
      linarith
    have : (0 : ℝ) < ((2 ^ ℓ : ℕ) : ℝ) * ((d : ℝ) ^ (2 ^ ℓ)) := by positivity
    dsimp only [Q]; nlinarith
  have hQ_ge4 : 4 ≤ Q := by
    have h2d : (2 : ℝ) ≤ (d : ℝ) ^ (2 ^ ℓ) :=
      by exact_mod_cast hd.trans (Nat.le_self_pow (Nat.two_pow_pos ℓ).ne' d)
    have h2l : (1 : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_two_pow (n := ℓ))
    have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ M by positivity]
    have hprod1 : (2 : ℝ) ≤ 2 * ((M : ℝ) + 1) * ((2 ^ ℓ : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ 2 * ((M : ℝ) + 1) := by linarith
      nlinarith
    dsimp only [Q]; nlinarith
  have h2 : Real.log Q < 2 * δ ^ 2 * (S : ℝ) := by
    have h2pow : ((2 ^ (2 * ℓ) : ℕ) : ℝ) = ((2 ^ ℓ : ℕ) : ℝ) ^ 2 := by
      rw [two_mul, pow_add]; push_cast; ring
    have hlog_eq : Real.log Q = 2 * δ ^ 2 *
        ((((2 ^ (2 * ℓ) : ℕ) : ℝ) / ε ^ 2) * Real.log Q / 2) := by
      dsimp only [δ]; rw [h2pow]
      have hne : ((2 ^ ℓ : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hε0.ne', hne]
    have hL2 : (((2 ^ (2 * ℓ) : ℕ) : ℝ) / ε ^ 2) * Real.log Q / 2 < (S : ℝ) := by
      have hnn : 0 ≤ (((2 ^ (2 * ℓ) : ℕ) : ℝ) / ε ^ 2) * Real.log Q :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
      linarith
    rw [hlog_eq]; exact mul_lt_mul_of_pos_left hL2 (by positivity)
  exact h1.trans ((Real.exp_log (by linarith)).symm.trans_lt (Real.exp_lt_exp.mpr h2))

private theorem b1_avg_tri23 {Seed₀ Word₀ : Type} [Fintype Seed₀] [Nonempty Seed₀]
    [Fintype Word₀] [Nonempty Word₀] (genK : Seed₀ → Word₀) (f : Word₀ → Word₀ → ℝ)
    {err_k : ℝ}
    (h2 : ∀ z₁ : Seed₀,
      |avg (fun z₂ : Seed₀ => f (genK z₁) (genK z₂)) - avg (fun w₂ : Word₀ => f (genK z₁) w₂)| ≤
        err_k)
    (h3 : ∀ w₂ : Word₀,
      |avg (fun z₁ : Seed₀ => f (genK z₁) w₂) - avg (fun u : Word₀ => f u w₂)| ≤ err_k) :
    |avg (fun z : Seed₀ × Seed₀ => f (genK z.1) (genK z.2)) -
        avg (fun zw : Seed₀ × Word₀ => f (genK zw.1) zw.2)| ≤ err_k ∧
      |avg (fun zw : Seed₀ × Word₀ => f (genK zw.1) zw.2) -
        avg (fun uv : Word₀ × Word₀ => f uv.1 uv.2)| ≤ err_k := by
  refine ⟨?_, ?_⟩
  · rw [avg_prod, avg_prod, ← avg_sub]
    refine (abs_avg_le _).trans ?_
    calc avg (fun z₁ : Seed₀ => |avg (fun z₂ => f (genK z₁) (genK z₂)) -
          avg (fun w₂ => f (genK z₁) w₂)|) ≤ avg (fun _ : Seed₀ => err_k) := avg_mono h2
      _ = err_k := avg_const _
  · have hL : avg (fun zw : Seed₀ × Word₀ => f (genK zw.1) zw.2) =
        avg (fun w₂ : Word₀ => avg (fun z₁ : Seed₀ => f (genK z₁) w₂)) :=
      (avg_prod (fun zw : Seed₀ × Word₀ => f (genK zw.1) zw.2)).trans
        (avg_comm (fun z₁ w₂ => f (genK z₁) w₂))
    have hR : avg (fun uv : Word₀ × Word₀ => f uv.1 uv.2) =
        avg (fun w₂ : Word₀ => avg (fun u : Word₀ => f u w₂)) :=
      (avg_prod (fun uv : Word₀ × Word₀ => f uv.1 uv.2)).trans (avg_comm f)
    rw [hL, hR, ← avg_sub]
    refine (abs_avg_le _).trans ?_
    calc avg (fun w₂ : Word₀ => |avg (fun z₁ => f (genK z₁) w₂) - avg (fun u => f u w₂)|) ≤
        avg (fun _ : Word₀ => err_k) := avg_mono h3
      _ = err_k := avg_const _

private theorem b1_ind_step {d ℓ M r k : ℕ} (hd : 2 ≤ d) (F : Fin M → Word (Fin d) ℓ → ℝ)
    (hF : ∀ i w, 0 ≤ F i w ∧ F i w ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hrk : r ≤ k) (hk : k + 1 ≤ ℓ)
    (P : B1Prefix d ℓ r k (Nat.le_of_succ_le hk)) (err_k : ℝ)
    (hP : ∀ q : Fin M × ResKey d ℓ (ℓ - k),
      |avg (fun z => evalResAt F k (Nat.le_of_succ_le hk) q (P.genAt k le_rfl z)) -
        avg (evalResAt F k (Nat.le_of_succ_le hk) q)| ≤ err_k)
    (hS_gt : (((2 ^ (2 * ℓ) : ℕ) : ℝ) / ε ^ 2) *
      Real.log (2 * ((M : ℝ) + 1) * ((2 ^ ℓ : ℕ) : ℝ) * ((d : ℝ) ^ (2 ^ ℓ))) <
        ((d ^ (2 ^ r) : ℕ) : ℝ)) :
    ∃ P' : B1Prefix d ℓ r (k + 1) hk,
      ∀ q : Fin M × ResKey d ℓ (ℓ - (k + 1)),
        |avg (fun z => evalResAt F (k + 1) hk q (P'.genAt (k + 1) le_rfl z)) -
          avg (evalResAt F (k + 1) hk q)| ≤ ε / ((2 ^ ℓ : ℕ) : ℝ) + (err_k + err_k) := by
  have hd_pos : 0 < d := by omega
  let δ : ℝ := ε / ((2 ^ ℓ : ℕ) : ℝ)
  have hδ_pos : 0 < δ := div_pos hε0 (by positivity)
  let S : ℕ := d ^ (2 ^ r)
  have hS_pos : 0 < S := Nat.pow_pos hd_pos
  have hcardS : Fintype.card (Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) k) = S := by
    rw [seedCard_degB1 d ℓ r k (Nat.le_of_succ_le hk), min_eq_right hrk]
  let eSeed : Fin S ≃ Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) k :=
    (Fintype.equivFinOfCardEq hcardS).symm
  let G : Fin S → Word (Fin d) k := fun s => P.genAt k le_rfl (eSeed s)
  let ι := Fin M × ResKey d ℓ (ℓ - (k + 1))
  let F_step : ι → Word (Fin d) k × Word (Fin d) k → ℝ := fun q uv => evalResAt F (k + 1) hk q uv
  have hcard_lt : 2 * (Fintype.card ι : ℝ) < Real.exp (2 * δ ^ 2 * (S : ℝ)) :=
    b1_card_bound hd hε0 hk hS_gt
  obtain ⟨H_raw, hH⟩ := hpv24_lemma_B4 hS_pos G F_step
    (fun q _ => evalResKey_bounds F hF (Nat.sub_le ℓ (k + 1)) q _) hδ_pos hcard_lt
  have hk_deg : degB1 d ℓ r ⟨k, hk⟩ = 1 := by simp [degB1, show ¬ k < r by omega]
  let H_k : LabelledGraph (Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) k)
      (Fin (degB1 d ℓ r ⟨k, hk⟩)) :=
    relabelEdges (H_raw.transport eSeed) (finCongr hk_deg)
  let P' : B1Prefix d ℓ r (k + 1) hk :=
    { graphs := fun j hj =>
        if hjk : j = ⟨k, hk⟩ then hjk.symm ▸ H_k
        else P.graphs j (by have : j.1 ≠ k := fun h => hjk (Fin.ext h); omega) }
  refine ⟨P', fun ⟨i, r₀⟩ => ?_⟩
  let f : Word (Fin d) k → Word (Fin d) k → ℝ :=
    fun u v => evalResAt F (k + 1) hk (i, r₀) ((u, v) : Word (Fin d) (k + 1))
  haveI : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  haveI : ∀ t, Nonempty (extLab ℓ (degB1 d ℓ r) t) := extLabNonempty (degB1_pos hd_pos ℓ r)
  haveI : Nonempty (Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) k) := ⟨eSeed ⟨0, hS_pos⟩⟩
  have hP'_k : ∀ z, P'.genAt k (Nat.le_succ k) z = P.genAt k le_rfl z := fun z =>
    P'.genAt_le k (Nat.le_succ k) (Nat.le_of_succ_le hk) P
      (fun j hj => by simp [P', show j ≠ ⟨k, hk⟩ from fun h => by subst h; exact lt_irrefl _ hj])
      k le_rfl z
  have havg_gen : avg (fun z => f (P'.genAt (k + 1) le_rfl z).1 (P'.genAt (k + 1) le_rfl z).2) =
      avg (fun s : Fin S => F_step (i, r₀) (G s, G (H_raw.nbr s ⟨0, Nat.one_pos⟩))) := by
    have hleft : ∀ z : Seed _ _ k × extLab ℓ _ k,
        f (P'.genAt (k + 1) le_rfl z).1 (P'.genAt (k + 1) le_rfl z).2 =
          F_step (i, r₀) (G (eSeed.symm z.1), G (H_raw.nbr (eSeed.symm z.1) ⟨0, Nat.one_pos⟩)) := by
      rintro ⟨z₁, e⟩
      have hPk : P'.graphs ⟨k, hk⟩ (Nat.lt_succ_self k) = H_k := by simp [P']
      have hnbr : ((P'.graphs ⟨k, hk⟩ (Nat.lt_succ_self k)).nbr z₁ (extLabEquiv (degB1 d ℓ r) ⟨k, hk⟩ e)) =
          eSeed (H_raw.nbr (eSeed.symm z₁) ⟨0, Nat.one_pos⟩) := by
        rw [hPk]; dsimp only [H_k, relabelEdges, LabelledGraph.transport]
        exact congrArg (fun a => eSeed (H_raw.nbr (eSeed.symm z₁) a)) (Subsingleton.elim _ _)
      change f (P'.genAt k _ z₁) (P'.genAt k _ _) = _
      rw [hnbr, hP'_k z₁, hP'_k _]; simp only [F_step, f, G, Equiv.apply_symm_apply]
    have havg_gen_fun :
        avg (fun z : Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) (k + 1) =>
          f (P'.genAt (k + 1) le_rfl z).1 (P'.genAt (k + 1) le_rfl z).2) =
        @avg (Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) k × extLab ℓ (degB1 d ℓ r) k) inferInstance
          (fun z => F_step (i, r₀)
            (G (eSeed.symm z.1), G (H_raw.nbr (eSeed.symm z.1) ⟨0, Nat.one_pos⟩))) := by
      have hcard_eq : Fintype.card (Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) (k + 1)) =
          Fintype.card (Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) k × extLab ℓ (degB1 d ℓ r) k) :=
        Fintype.card_congr (Equiv.refl _)
      unfold avg; rw [hcard_eq]
      congr 1
      exact Fintype.sum_equiv (Equiv.refl _) _ _ fun z => hleft z
    have hprod_avg :
        @avg (Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) k × extLab ℓ (degB1 d ℓ r) k) inferInstance
          (fun z => F_step (i, r₀)
            (G (eSeed.symm z.1), G (H_raw.nbr (eSeed.symm z.1) ⟨0, Nat.one_pos⟩))) =
        avg (fun s : Fin S => F_step (i, r₀) (G s, G (H_raw.nbr s ⟨0, Nat.one_pos⟩))) := by
      rw [avg_prod]; simp_rw [avg_const]
      exact avg_equiv eSeed.symm (fun s : Fin S => F_step (i, r₀) (G s, G (H_raw.nbr s ⟨0, Nat.one_pos⟩)))
    exact havg_gen_fun.trans hprod_avg
  have havg_seed : avg (fun p : Fin S × Fin S => F_step (i, r₀) (G p.1, G p.2)) =
      avg (fun z : Seed _ _ k × Seed _ _ k => f (P.genAt k le_rfl z.1) (P.genAt k le_rfl z.2)) :=
    avg_equiv (eSeed.prodCongr eSeed)
      (fun z : Seed _ _ k × Seed _ _ k => f (P.genAt k le_rfl z.1) (P.genAt k le_rfl z.2))
  have htri1 := hH (i, r₀)
  rw [← havg_gen, havg_seed] at htri1
  have h2_pt : ∀ z₁, |avg (fun z₂ => f (P.genAt k le_rfl z₁) (P.genAt k le_rfl z₂)) -
      avg (fun w₂ => f (P.genAt k le_rfl z₁) w₂)| ≤ err_k := fun z₁ => by
    have hgenK : (fun z₂ => f (P.genAt k le_rfl z₁) (P.genAt k le_rfl z₂)) =
        fun z₂ => evalResAt F k (Nat.le_of_succ_le hk)
          (i, resCons false hk (P.genAt k le_rfl z₁) r₀) (P.genAt k le_rfl z₂) :=
      funext fun z₂ => (evalResAt_pair F hk i r₀ _ _).1
    have hfun : (fun w₂ => f (P.genAt k le_rfl z₁) w₂) =
        evalResAt F k (Nat.le_of_succ_le hk) (i, resCons false hk (P.genAt k le_rfl z₁) r₀) :=
      funext fun w₂ => (evalResAt_pair F hk i r₀ _ w₂).1
    rw [hgenK, hfun]; exact hP (i, resCons false hk (P.genAt k le_rfl z₁) r₀)
  have h3_pt : ∀ w₂, |avg (fun z₁ => f (P.genAt k le_rfl z₁) w₂) - avg (fun u => f u w₂)| ≤ err_k :=
    fun w₂ => by
      have hgenK : (fun z₁ => f (P.genAt k le_rfl z₁) w₂) =
          fun z₁ => evalResAt F k (Nat.le_of_succ_le hk)
            (i, resCons true hk w₂ r₀) (P.genAt k le_rfl z₁) :=
        funext fun z₁ => (evalResAt_pair F hk i r₀ _ _).2
      have hfun : (fun u => f u w₂) =
          evalResAt F k (Nat.le_of_succ_le hk) (i, resCons true hk w₂ r₀) :=
        funext fun u => (evalResAt_pair F hk i r₀ u w₂).2
      rw [hgenK, hfun]; exact hP (i, resCons true hk w₂ r₀)
  obtain ⟨htri2, htri3⟩ := b1_avg_tri23 (P.genAt k le_rfl) f h2_pt h3_pt
  exact (abs_sub_le_three _ _ _ _).trans (add_le_add htri1 (add_le_add htri2 htri3))

/-- **Theorem B.1 (`hpv24_theorem_B1`, repaired `[F-HPV24-6]` with `d^{2^r} > L` and `log d`):**
For every alphabet `d ≥ 2`, depth `ℓ : ℕ` (`n = 2 ^ ℓ`), error `ε ∈ (0, 1]`, and family
`F : Fin M → Word (Fin d) ℓ → ℝ` taking values in `[0, 1]`, there exists an INW graph tower
`T : INWGraphTower d ℓ` whose generator `T.gen` `ε`-fools every `F i` with seed length
`T.seedLen ≤ 2 * log₂(log₂(M + 2) + 2) + 6 * log₂(n / ε) + 3 * log₂ d + 4`
(`O(log log |F| + log(n / ε) + log d)`). -/
theorem hpv24_theorem_B1 {d ℓ M : ℕ} (hd : 2 ≤ d) (F : Fin M → Word (Fin d) ℓ → ℝ)
    (hF : ∀ i w, 0 ≤ F i w ∧ F i w ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : INWGraphTower d ℓ,
      (∀ i : Fin M, |avg (fun z => F i (T.gen z)) - avg (F i)| ≤ ε) ∧
      T.seedLen ≤ 2 * Real.logb 2 (Real.logb 2 ((M : ℝ) + 2) + 2) +
        6 * Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / ε) + 3 * Real.logb 2 (d : ℝ) + 4 := by
  have hd_pos : 0 < d := by omega
  haveI : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let Q : ℝ := 2 * ((M : ℝ) + 1) * ((2 ^ ℓ : ℕ) : ℝ) * ((d : ℝ) ^ (2 ^ ℓ))
  have hQ_ge4 : 4 ≤ Q := by
    have h2 : (2 : ℝ) ≤ (d : ℝ) ^ (2 ^ ℓ) :=
      by exact_mod_cast hd.trans (Nat.le_self_pow (Nat.two_pow_pos ℓ).ne' d)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ M by positivity]
    have h2l : (1 : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_two_pow (n := ℓ))
    have hprod1 : (2 : ℝ) ≤ 2 * ((M : ℝ) + 1) * ((2 ^ ℓ : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ 2 * ((M : ℝ) + 1) := by linarith
      nlinarith
    dsimp only [Q]; nlinarith
  let L : ℝ := (((2 ^ (2 * ℓ) : ℕ) : ℝ) / ε ^ 2) * Real.log Q
  have hL_pos : 0 < L := mul_pos (div_pos (by positivity) (sq_pos_of_pos hε0)) (Real.log_pos (by linarith))
  have hex_r : ∃ r : ℕ, L < ((d ^ (2 ^ r) : ℕ) : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt L
    exact ⟨m, hm.trans_le (by
      exact_mod_cast (Nat.lt_two_pow_self.le.trans (two_pow_le_two_pow Nat.lt_two_pow_self.le)).trans
        (Nat.pow_le_pow_left hd _))⟩
  classical
  let r := Nat.find hex_r
  have hr_gt : L < ((d ^ (2 ^ r) : ℕ) : ℝ) := Nat.find_spec hex_r
  have hseed_bd := b1_seedBound hd hε0 hε1 hL_pos rfl fun hrpos =>
    not_lt.mp (Nat.find_min hex_r (show r - 1 < r by omega))
  let δ : ℝ := ε / ((2 ^ ℓ : ℕ) : ℝ)
  let err : ℕ → ℝ := fun k => δ * (((2 ^ (k - r) : ℕ) : ℝ) - 1)
  have hpref : ∀ (k : ℕ) (hk : k ≤ ℓ), ∃ P : B1Prefix d ℓ r k hk,
      ∀ q : Fin M × ResKey d ℓ (ℓ - k),
        |avg (fun z => evalResAt F k hk q (P.genAt k le_rfl z)) - avg (evalResAt F k hk q)| ≤ err k := by
    intro k; induction k with
    | zero =>
      intro hk
      refine ⟨completeB1Prefix hd_pos 0 hk (Nat.zero_le r), fun q => ?_⟩
      let e0 := Equiv.ofBijective _ (completeB1Prefix_bijective hd_pos 0 hk (Nat.zero_le r))
      have heq := avg_equiv e0 (evalResAt F 0 hk q)
      change |avg (fun z => evalResAt F 0 hk q (e0 z)) - avg (evalResAt F 0 hk q)| ≤ err 0
      rw [heq, sub_self, abs_zero]; simp [err]
    | succ k ih =>
      intro hk
      by_cases hkr : k + 1 ≤ r
      · refine ⟨completeB1Prefix hd_pos (k + 1) hk hkr, fun q => ?_⟩
        let e1 := Equiv.ofBijective _ (completeB1Prefix_bijective hd_pos (k + 1) hk hkr)
        have heq := avg_equiv e1 (evalResAt F (k + 1) hk q)
        change |avg (fun z => evalResAt F (k + 1) hk q (e1 z)) - avg (evalResAt F (k + 1) hk q)| ≤
          err (k + 1)
        rw [heq, sub_self, abs_zero]; simp [err, show k + 1 - r = 0 by omega]
      · obtain ⟨P, hP⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨P', hP'⟩ := b1_ind_step hd F hF hε0 (by omega) hk P (err k) hP hr_gt
        refine ⟨P', fun q => (hP' q).trans_eq ?_⟩
        dsimp only [err, δ]
        have hpow : 2 ^ (k + 1 - r) = 2 ^ (k - r) * 2 := by
          rw [show k + 1 - r = (k - r) + 1 by omega, pow_succ]
        rw [hpow]; push_cast; ring
  obtain ⟨P_top, hP_top⟩ := hpref ℓ le_rfl
  refine ⟨P_top.toTower hd_pos, fun i => ?_, ?_⟩
  · let z0 : ResKey d ℓ 0 := (⟨0, Nat.one_pos⟩ : Fin 1)
    let r₀ : ResKey d ℓ (ℓ - ℓ) := cast (congrArg (ResKey d ℓ) (Nat.sub_self ℓ).symm) z0
    have hev : ∀ w : Word (Fin d) ℓ, evalResAt F ℓ le_rfl (i, r₀) w = F i w := fun w =>
      evalResKey_cast_arg F (Nat.sub_self ℓ).symm (Nat.zero_le ℓ) (Nat.sub_le ℓ ℓ) i z0 r₀
        (cast_heq _ _) w (wordCast (by omega) w) (cast_heq _ _)
    have hfun_eq : evalResAt F ℓ le_rfl (i, r₀) = F i := funext hev
    have havg_eq :
        avg (fun z : Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) ℓ =>
          evalResAt F ℓ le_rfl (i, r₀) (P_top.genAt ℓ le_rfl z)) =
        avg (fun z : Seed (Fin d) (extLab ℓ (P_top.toTower hd_pos).deg) ℓ =>
          F i ((P_top.toTower hd_pos).gen z)) := by
      rw [hfun_eq]
      congr 1; funext z; unfold INWGraphTower.gen
      exact congrArg (F i) (P_top.toTower_genAt hd_pos ℓ le_rfl z).symm
    have herr_le : err ℓ ≤ ε := by
      have hpow : ((2 ^ (ℓ - r) : ℕ) : ℝ) - 1 ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
        have : 2 ^ (ℓ - r) ≤ 2 ^ ℓ := two_pow_le_two_pow (Nat.sub_le ℓ r)
        linarith [show ((2 ^ (ℓ - r) : ℕ) : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) by exact_mod_cast this]
      have hδ_nn : 0 ≤ δ := div_nonneg hε0.le (by positivity)
      calc err ℓ ≤ δ * ((2 ^ ℓ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hpow hδ_nn
        _ = ε := by dsimp only [δ]; field_simp [show ((2 ^ ℓ : ℕ) : ℝ) ≠ 0 by positivity]
    have hfin := (hP_top (i, r₀)).trans herr_le
    rwa [havg_eq, hfun_eq] at hfin
  · unfold INWGraphTower.seedLen INWGraphTower.seedCard INWGraphTower.seedCardAt
    change Real.logb 2 (Fintype.card (Seed (Fin d) (extLab ℓ (degB1 d ℓ r)) ℓ) : ℝ) ≤ _
    rw [seedCard_degB1 d ℓ r ℓ le_rfl]
    have hle : d ^ (2 ^ min ℓ r) ≤ d ^ (2 ^ r) :=
      Nat.pow_le_pow_right hd_pos (two_pow_le_two_pow (min_le_right _ _))
    exact (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by exact_mod_cast hle)).trans hseed_bd

/-- **Explicit `[F-HPV24-6]` Witness (`hpv24_erratum_f6_log_d_witness`, `d = 2 ^ 100`):**
At `ℓ = 1`, `M = 2`, `ε = 1 / 4`, and `d = 2 ^ 100`, EVERY `T : INWGraphTower (2 ^ 100) 1` has
`100 ≤ T.seedLen`, whereas the printed *Algorithmica '24* / *COCOON '21* Theorem B.1 `log log d`
expression satisfies `log₂(log₂(M + 2) + 2) + log₂(n / ε) + log₂(log₂ d) < 12 < 100 ≤ T.seedLen`. -/
theorem hpv24_erratum_f6_log_d_witness (T : INWGraphTower (2 ^ 100) 1) :
    100 ≤ T.seedLen ∧
    Real.logb 2 (Real.logb 2 (4 : ℝ) + 2) + Real.logb 2 (8 : ℝ) +
      Real.logb 2 (Real.logb 2 ((2 ^ 100 : ℕ) : ℝ)) < 12 := by
  refine ⟨?_, ?_⟩
  · have hge : ((2 ^ 100 : ℕ) : ℝ) ≤ (T.seedCard : ℝ) := by
      exact_mod_cast T.d0_le_seedCardAt le_rfl
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hge
    rwa [logb2_two_pow_nat] at this
  · have h4 : Real.logb 2 (4 : ℝ) = 2 := by simpa using logb2_two_pow_nat 2
    have h8 : Real.logb 2 (8 : ℝ) = 3 := by simpa using logb2_two_pow_nat 3
    have h100 : Real.logb 2 ((2 ^ 100 : ℕ) : ℝ) = 100 := logb2_two_pow_nat 100
    have hl2 : Real.logb 2 (100 : ℝ) < 7 := by
      have : (100 : ℝ) < ((2 ^ 7 : ℕ) : ℝ) := by norm_num
      exact (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) this).trans_eq
        (logb2_two_pow_nat 7)
    rw [h4, h8, h100, show (2 + 2 : ℝ) = 4 by norm_num, h4]
    linarith

/-- **Corollary B.2 (`hpv24_corollary_B2`, Optimal Non-Explicit INW for Width-`w` ROBPs):**
For every `d ≥ 2`, `ℓ : ℕ` (`n = 2 ^ ℓ`), `w ≥ 1`, and `ε ∈ (0, 1]`, there exists an INW graph
tower `T : INWGraphTower d ℓ` that `ε`-fools ALL width-`w`, alphabet-`d`, length-`2 ^ ℓ` ROBPs
(over all start states and accept sets) with seed length
`T.seedLen ≤ 8 * log₂(n / ε) + 4 * log₂ w + 5 * log₂ d + 8` (`O(log(n w d / ε))`). -/
theorem hpv24_corollary_B2 {d ℓ w : ℕ} (hd : 2 ≤ d) (hw : 1 ≤ w)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : INWGraphTower d ℓ,
      (∀ (P : Prog w (Fin d) ℓ) (s : Fin w) (acc : Finset (Fin w)),
        |T.genAccept P s acc - uniAccept P s acc| ≤ ε) ∧
      T.seedLen ≤ 8 * Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / ε) +
        4 * Real.logb 2 (w : ℝ) + 5 * Real.logb 2 (d : ℝ) + 8 := by
  let I := Prog w (Fin d) ℓ × Fin w × Finset (Fin w)
  let M := Fintype.card I
  let eI : Fin M ≃ I := (Fintype.equivFin I).symm
  let F : Fin M → Word (Fin d) ℓ → ℝ := fun i x =>
    if run (eI i).1 (eI i).2.1 x ∈ (eI i).2.2 then 1 else 0
  have hF : ∀ i x, 0 ≤ F i x ∧ F i x ≤ 1 := fun i x => by dsimp only [F]; split_ifs <;> norm_num
  obtain ⟨T, hT, hseed⟩ := hpv24_theorem_B1 hd F hF hε0 hε1
  refine ⟨T, fun P s acc => ?_, ?_⟩
  · have hi := hT (eI.symm (P, s, acc))
    have hrew : eI (eI.symm (P, s, acc)) = (P, s, acc) := Equiv.apply_symm_apply _ _
    change |avg (fun z => if run (eI (eI.symm (P, s, acc))).1 _ (T.gen z) ∈ _ then 1 else 0) -
        avg (fun x => if run (eI (eI.symm (P, s, acc))).1 _ x ∈ _ then 1 else 0)| ≤ ε at hi
    rwa [hrew] at hi
  · have hM_bd : M ≤ 2 ^ (2 * w * w * d * 2 ^ ℓ) := by
      have hw2 : w ≤ 2 ^ w := Nat.lt_two_pow_self.le
      have hlayer : Fintype.card (Layer w (Fin d)) = w ^ (d * w) := by
        change Fintype.card (Fin w → Fin d → Fin w) = _
        simp [Fintype.card_fun, ← pow_mul]
      have hcardI : M = (w ^ (d * w)) ^ (2 ^ ℓ) * (w * 2 ^ w) := by
        dsimp only [M, I]; rw [Fintype.card_prod, Fintype.card_prod, card_word, hlayer,
          Fintype.card_fin, Fintype.card_finset, Fintype.card_fin]
      have h1 : (w ^ (d * w)) ^ (2 ^ ℓ) ≤ 2 ^ (w * w * d * 2 ^ ℓ) := by
        have hlay_le : w ^ (d * w) ≤ 2 ^ (w * (d * w)) :=
          calc w ^ (d * w) ≤ (2 ^ w) ^ (d * w) := Nat.pow_le_pow_left hw2 _
            _ = 2 ^ (w * (d * w)) := (pow_mul 2 w (d * w)).symm
        exact (Nat.pow_le_pow_left hlay_le _).trans_eq (by rw [← pow_mul]; ring_nf)
      have h2 : w * 2 ^ w ≤ 2 ^ (w * w * d * 2 ^ ℓ) := by
        have hw2_le : w * 2 ^ w ≤ 2 ^ (2 * w) := by
          rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ hw2
        have hexp : 2 * w ≤ w * w * d * 2 ^ ℓ := by
          have hwd : 2 * w ≤ w * w * d := by nlinarith
          exact hwd.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos ℓ))
        exact hw2_le.trans (two_pow_le_two_pow hexp)
      rw [hcardI]
      exact (Nat.mul_le_mul h1 h2).trans_eq (by rw [← pow_add, show w * w * d * 2 ^ ℓ + _ =
        2 * w * w * d * 2 ^ ℓ by ring])
    have hlogM : Real.logb 2 ((M : ℝ) + 2) + 2 ≤
        4 * (w : ℝ) ^ 2 * (d : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) := by
      have ha_pos : 1 ≤ 2 * w * w * d * 2 ^ ℓ := by
        have : 1 ≤ w * w * d := by nlinarith
        exact le_trans (by omega : 1 ≤ 2 * 1 * 1) (Nat.mul_le_mul (by nlinarith) (Nat.one_le_two_pow (n := ℓ)))
      have hM2 : M + 2 ≤ 2 ^ (2 * w * w * d * 2 ^ ℓ + 1) := by
        have hpow_ge2 : 2 ≤ 2 ^ (2 * w * w * d * 2 ^ ℓ) :=
          (by norm_num : 2 ≤ 2 ^ 1).trans (two_pow_le_two_pow ha_pos)
        rw [pow_succ', two_mul]; omega
      have h1 : Real.logb 2 ((M : ℝ) + 2) ≤ ((2 * w * w * d * 2 ^ ℓ + 1 : ℕ) : ℝ) :=
        (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
          (by exact_mod_cast hM2)).trans_eq (logb2_two_pow_nat _)
      have hge2 : (2 : ℝ) ≤ (w : ℝ) ^ 2 * (d : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) := by
        have hwd1 : 2 ≤ w * w * d := by nlinarith
        have hwdl : 2 ≤ w * w * d * 2 ^ ℓ := hwd1.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos ℓ))
        exact_mod_cast (by simpa [sq, mul_assoc] using hwdl)
      push_cast at h1 hge2 ⊢; linarith
    have hlog_bd : Real.logb 2 (Real.logb 2 ((M : ℝ) + 2) + 2) ≤
        2 + 2 * Real.logb 2 (w : ℝ) + Real.logb 2 (d : ℝ) +
          Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / ε) := by
      have h1 := (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by
        have : 0 ≤ Real.logb 2 ((M : ℝ) + 2) :=
          Real.logb_nonneg (by norm_num) (by linarith [show (0 : ℝ) ≤ M by positivity])
        linarith) hlogM)
      have hw_r : (w : ℝ) ≠ 0 := by positivity
      have hd_r : (d : ℝ) ≠ 0 := by positivity
      have hn_r : ((2 ^ ℓ : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Real.logb_mul (by positivity) hn_r, Real.logb_mul (by positivity) hd_r,
        Real.logb_mul (by norm_num) (by positivity), show (4 : ℝ) = ((2 ^ 2 : ℕ) : ℝ) by norm_num,
        logb2_two_pow_nat, Real.logb_pow, logb2_two_pow_nat] at h1
      have hn_eps : (ℓ : ℝ) ≤ Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) / ε) := by
        rw [← logb2_two_pow_nat ℓ]
        exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
          ((le_div_iff₀ hε0).mpr (by nlinarith))
      push_cast at h1 hn_eps ⊢; linarith
    linarith

end AppendixB

end PNP.HPV24WidthHSGAndOptimalINWExistence

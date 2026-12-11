/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CM14AlonNogaAndLovaszShifts
import PNP.CM14FiniteFieldShiftPDCore
import PNP.IteratedMatrixMultCore
import PNP.IdealProofSystemAndValiant
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Depth-3 Lower Bounds for `IMM_{n,n}` and `NW_{n,ε}` Over Small Finite Fields (`CM14` Theorems 2 & 3)

This module formalizes Sections 3, 5, and 6 of Chillara–Mukhopadhyay (`arXiv:1401.0189v1`,
*Inf. Comput.* 253(2):274–285, 2017, `doi:10.1016/j.ic.2017.04.007`), establishing
unconditional `2^{Ω(n log n)}` unrestricted `Depth3SPS` (`ΣΠΣ`) circuit lower bounds over every
fixed finite field `𝔽_q` (`q ≥ 2`, including `𝔽_2`):

1. **`IMM_{n,n}` Lower Bound & `InVP` (`Section 1`, Theorem 2):**
   - Connects directly to `PNP.IteratedMatrixMultCore.immPoly` (`n` layers of `n × n` generic
     matrices). Partitioning layers by parity (`immPathEvenVars` / `immPathOddVars`) works
     uniformly for **both even and odd** `n ≥ 1`, defining a downward-closed set `immDownwardSet n`
     with `n ^ (n - 1) ≤ (immDownwardSet n).card` whose multilinear monomials all lie in
     `pdSpaceLe F n (immPoly F n n)`.
   - Constructs a polynomial-size DAG `AlgCircuit` (`immCircuit R n`) via `AlgBuilder`, proving
     `immFamily_inVP : InVP R (immFamily R)` for every commutative ring `R`.
   - Proves `cm14_imm_depth3_lb`: for every finite field `F` (`q := Fintype.card F`) and
     `2 ^ cm14L0 q ≤ n`, any `C : Depth3SPS F (n * (n * n))` computing `immPoly F n n` has
     top fan-in `2 ^ ((n * Nat.log 2 n) / cm14DeltaDenom q) < C.size`.
2. **Global `0`-Padded `NW_{n,ε}` Family (`Section 2`, Theorem 3 & `InVNP`):**
   - Over dyadic sizes `n = 2 ^ k` (`k ≥ 2`) with degree parameter `d := n / 4` (`ε = 1/4 < 1/2`),
     evaluates univariate degree-`< d` polynomials over `GaloisField 2 k` to produce
     `nwPoly2k R k hk d` with `n ^ d` monomials and `nwDownwardSet k hk d` satisfying
     `n ^ d ≤ (nwDownwardSet k hk d).card` (when `1 ≤ d` and `2 * d ≤ 2 ^ k`) inside
     `pdSpaceLe F (2 ^ k) (nwPoly2k F k hk d)`.
   - Defines the global `0`-padded `nwFamily R : PolyFamily R` (equal to `nwPoly2k` at dyadic
     `n = 2 ^ k ≥ 4` and `0` elsewhere) and proves `nwFamily_inVNP` via an explicit `AlgBuilder`
     witness circuit of `O(n^4)` gates computing `GF(2^k)`-evaluation parity masks via
     `w₁ + w₂ - 2 * w₁ * w₂` XOR gates.
   - Proves `cm14_nw_depth3_lb`: for `n = 2 ^ k ≥ 2 ^ cm14L0 q`, any `C : Depth3SPS F (n * n)`
     computing `nwPoly2k F k hk (n / 4)` satisfies
     `2 ^ ((n * Nat.log 2 n) / cm14DeltaDenom q) < C.size`.
3. **Depth-3 Reduction Impossibility (`Section 3`, Corollary 3) & Concrete Witnesses:**
   - Defines `HasSubexpDepth3Reduction F` and proves `cm14_no_subexp_depth3_reduction` (`¬ HasSubexpDepth3Reduction F`).
   - Exhibits concrete finite witnesses for `IMM_4` (`64 ≤ (immDownwardSet 4).card`), dyadic
     `NW_4` (`4 ≤ (nwDownwardSet 2 _ 1).card`), and `ZMod 5` `NW_5` (`25 ≤ (nwDownwardSetZMod5 2).card`).
-/

set_option autoImplicit false

namespace PNP.CM14Depth3IMMNWLowerBound

open scoped BigOperators
open PNP.IteratedMatrixMultCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.AlgebraicNaturalProofsCore
open PNP.IdealProofSystem
open PNP.CM14AlonNogaAndLovaszShifts
open PNP.CM14FiniteFieldShiftPDCore
open PNP.PartialDerivMatrixRankBounds (subsetMono subsetMono_apply)

/-! ## Shared Multilinear `subsetPDeriv` & Exponential Counting Helpers -/

/-- Exact `subsetPDeriv` formula on a single multilinear monomial `monoPoly F T`:
returns `monoPoly F (T \ S)` if `S ⊆ T`, and `0` otherwise. -/
theorem subsetPDeriv_monoPoly (F : Type) [CommSemiring F] {N : Nat} (S T : Finset (Fin N)) :
    subsetPDeriv S (monoPoly F T) = if S ⊆ T then monoPoly F (T \ S) else 0 := by
  classical
  ext μ
  rw [subsetPDeriv_coeff]
  simp only [monoPoly, MvPolynomial.coeff_monomial]
  by_cases hsub : S ⊆ T
  · rw [ite_eq_left hsub, MvPolynomial.coeff_monomial]
    by_cases hμ : μ = subsetMono (T \ S)
    · subst hμ
      have hadd : subsetMono (T \ S) + subsetMono S = subsetMono T := by
        ext v
        simp only [Finsupp.add_apply, subsetMono_apply, Finset.mem_sdiff]
        by_cases hvS : v ∈ S
        · have hvT : v ∈ T := hsub hvS
          simp [hvS, hvT]
        · by_cases hvT : v ∈ T <;> simp [hvS, hvT]
      have hprod : (∏ i ∈ S, ((subsetMono (T \ S) i + 1 : Nat) : F)) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hi_not : i ∉ T \ S := fun h => (Finset.mem_sdiff.mp h).2 hi
        simp [subsetMono_apply, hi_not]
      rw [ite_eq_left hadd.symm, ite_eq_left rfl, hprod, mul_one]
    · have hadd_ne : subsetMono T ≠ μ + subsetMono S := by
        intro heq
        apply hμ
        ext v
        have hv := congrFun (congrArg DFunLike.coe heq) v
        simp only [Finsupp.add_apply, subsetMono_apply] at hv
        by_cases hvS : v ∈ S
        · have hvT : v ∈ T := hsub hvS
          simp only [hvT, hvS, ↓reduceIte] at hv
          have hz : μ v = 0 := by omega
          simp [subsetMono_apply, hvS, hz]
        · by_cases hvT : v ∈ T <;> simp only [hvT, hvS, ↓reduceIte, Nat.add_zero] at hv ⊢ <;>
            simp [subsetMono_apply, hvT, hvS, hv.symm]
      have hμ' : ¬ subsetMono (T \ S) = μ := Ne.symm hμ
      rw [ite_eq_right hadd_ne, ite_eq_right hμ', zero_mul]
  · rw [ite_eq_right hsub, AddMonoidAlgebra.coeff_zero]
    have hadd_ne : subsetMono T ≠ μ + subsetMono S := by
      intro heq
      apply hsub
      intro v hvS
      have hv := congrFun (congrArg DFunLike.coe heq) v
      simp only [Finsupp.add_apply, subsetMono_apply, hvS, ↓reduceIte] at hv
      by_cases hvT : v ∈ T
      · exact hvT
      · simp [hvT] at hv
    rw [ite_eq_right hadd_ne]
    simp

/-- Subset derivative `subsetPDeriv S (f + g)` linearity. -/
private theorem subsetPDeriv_mem_pdSpaceLe {F : Type} [Field F] {N k : Nat}
    {S : Finset (Fin N)} (hS : S.card ≤ k) (f : MvPolynomial (Fin N) F) :
    subsetPDeriv S f ∈ pdSpaceLe F k f := by
  have hmem : subsetPDeriv S f ∈ pdSpaceEq F S.card f := subsetPDeriv_mem_pdSpaceEq rfl f
  have hle : pdSpaceEq F S.card f ≤ pdSpaceLe F k f := by
    unfold pdSpaceLe
    exact le_iSup₂ (f := fun r _ => pdSpaceEq F r f) S.card (Finset.mem_range.mpr (by omega))
  exact hle hmem

/-- Numeric exponent comparison used in Theorems 2 and 3:
if `3 * (Nat.log 2 n + 1) + K ≤ (n * Nat.log 2 n) / 160`,
`N ≤ n ^ 3`, `q ≤ 2 ^ K`, `1 ≤ K`, `2 ≤ q`, `s ≤ 2 ^ ((n * l) / (80 * q * K))`,
and `n ^ d ≤ N * q * s * q ^ ((n * l) / (10 * K))` is contradicted whenever `(n * l) / 4 < d * l`. -/
private theorem cm14_size_lower_bound_arith {N q K n l d s : Nat}
    (hq : 2 ≤ q) (hK : 1 ≤ K) (hqK : q ≤ 2 ^ K)
    (hl : 320 * q * K ≤ l) (h2l : 2 ^ l ≤ n) (hn2l : n < 2 ^ (l + 1))
    (hN : N ≤ n ^ 3)
    (hs : s ≤ 2 ^ ((n * l) / (80 * q * K)))
    (hd : (n * l) / 8 < d * l)
    (hdim : n ^ d ≤ N * q * s * q ^ ((n * l) / (10 * K))) : False := by
  have hl_ge : 640 ≤ l := by
    have h640 : 640 ≤ 320 * q * K := by
      calc 640 = 320 * 2 * 1 := by decide
        _ ≤ 320 * q * K := Nat.mul_le_mul (Nat.mul_le_mul_left 320 hq) hK
    exact h640.trans hl
  have hn1000 : 1000 ≤ n :=
    (by decide : 1000 ≤ 2 ^ 10).trans
      ((Nat.pow_le_pow_right (by decide) (by omega : 10 ≤ l)).trans h2l)
  have hK_le_l : K ≤ l / 640 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    calc K * 640 = 320 * 2 * K := by ring
      _ ≤ 320 * q * K := Nat.mul_le_mul_right K (Nat.mul_le_mul_left 320 hq)
      _ ≤ l := hl
  have hNq_exp : 3 * (l + 1) + K ≤ (n * l) / 160 := by
    have h1 : 3 * (l + 1) + K ≤ 4 * l := by omega
    have hnl : 640 * l ≤ n * l := Nat.mul_le_mul_right l (by omega)
    omega
  have hNq_pow : N * q ≤ 2 ^ ((n * l) / 160) := by
    have hn_le : n ^ 3 ≤ (2 ^ (l + 1)) ^ 3 := Nat.pow_le_pow_left hn2l.le 3
    calc N * q ≤ n ^ 3 * 2 ^ K := Nat.mul_le_mul hN hqK
      _ ≤ (2 ^ (l + 1)) ^ 3 * 2 ^ K := Nat.mul_le_mul_right _ hn_le
      _ = 2 ^ (3 * (l + 1) + K) := by rw [← Nat.pow_mul, mul_comm (l + 1) 3, ← Nat.pow_add]
      _ ≤ 2 ^ ((n * l) / 160) := Nat.pow_le_pow_right (by decide) hNq_exp
  have hs_exp : (n * l) / (80 * q * K) ≤ (n * l) / 160 := by
    have h160 : 160 ≤ 80 * q * K := by
      calc 160 = 80 * 2 * 1 := by decide
        _ ≤ 80 * q * K := Nat.mul_le_mul (Nat.mul_le_mul_left 80 hq) hK
    exact Nat.div_le_div_left h160 (by decide)
  have hs_pow : s ≤ 2 ^ ((n * l) / 160) :=
    hs.trans (Nat.pow_le_pow_right (by decide) hs_exp)
  have hr0_exp : K * ((n * l) / (10 * K)) ≤ (n * l) / 10 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    calc K * ((n * l) / (10 * K)) * 10
        = ((n * l) / (10 * K)) * (10 * K) := by ring
      _ ≤ n * l := Nat.div_mul_le_self _ _
  have hr0_pow : q ^ ((n * l) / (10 * K)) ≤ 2 ^ ((n * l) / 10) := by
    calc q ^ ((n * l) / (10 * K))
        ≤ (2 ^ K) ^ ((n * l) / (10 * K)) := Nat.pow_le_pow_left hqK _
      _ = 2 ^ (K * ((n * l) / (10 * K))) := (Nat.pow_mul _ _ _).symm
      _ ≤ 2 ^ ((n * l) / 10) := Nat.pow_le_pow_right (by decide) hr0_exp
  have hRHS : N * q * s * q ^ ((n * l) / (10 * K)) ≤ 2 ^ ((n * l) / 8) := by
    have hsum : (n * l) / 160 + (n * l) / 160 + (n * l) / 10 ≤ (n * l) / 8 := by omega
    calc N * q * s * q ^ ((n * l) / (10 * K))
        ≤ 2 ^ ((n * l) / 160) * 2 ^ ((n * l) / 160) * 2 ^ ((n * l) / 10) :=
          Nat.mul_le_mul (Nat.mul_le_mul hNq_pow hs_pow) hr0_pow
      _ = 2 ^ ((n * l) / 160 + (n * l) / 160 + (n * l) / 10) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ ((n * l) / 8) := Nat.pow_le_pow_right (by decide) hsum
  have hLHS : 2 ^ ((n * l) / 8) < n ^ d := by
    calc 2 ^ ((n * l) / 8) < 2 ^ (d * l) := Nat.pow_lt_pow_right (by decide) hd
      _ = (2 ^ l) ^ d := by rw [mul_comm d l, Nat.pow_mul]
      _ ≤ n ^ d := Nat.pow_le_pow_left h2l d
  omega

/-! ## Section 1: `IMM_{n,n}` Derivative Space, `InVP`, and `2^{Ω(n log n)}` Depth-3 Lower Bound -/

/-- Even-layer path variables `{ pathVar π p | p.1 % 2 = 0 }` of a path `π : Fin (n + 1) → Fin n`. -/
noncomputable def immPathEvenVars (n : Nat) (π : Fin (n + 1) → Fin n) :
    Finset (Fin (n * (n * n))) := by
  classical
  exact (Finset.univ.filter fun p : Fin n => p.1 % 2 = 0).image (pathVar π)

/-- Odd-layer path variables `{ pathVar π p | p.1 % 2 = 1 }` of a path `π : Fin (n + 1) → Fin n`. -/
noncomputable def immPathOddVars (n : Nat) (π : Fin (n + 1) → Fin n) :
    Finset (Fin (n * (n * n))) := by
  classical
  exact (Finset.univ.filter fun p : Fin n => p.1 % 2 = 1).image (pathVar π)

/-- All `n` layer variables `{ pathVar π p | p : Fin n }` of a path `π : Fin (n + 1) → Fin n`. -/
noncomputable def immPathAllVars (n : Nat) (π : Fin (n + 1) → Fin n) :
    Finset (Fin (n * (n * n))) := by
  classical
  exact Finset.univ.image (pathVar π)

/-- Layer injectivity of `pathVar π`. -/
private theorem pathVar_injective {n d : Nat} (π : Fin (d + 1) → Fin n) :
    Function.Injective (pathVar π) := by
  intro p₁ p₂ h
  exact (immVar_inj.mp h).1

/-- `immPathEvenVars` and `immPathOddVars` are disjoint and cover `immPathAllVars`. -/
private theorem immPathEvenVars_disjoint_oddVars (n : Nat) (π : Fin (n + 1) → Fin n) :
    Disjoint (immPathEvenVars n π) (immPathOddVars n π) ∧
    immPathEvenVars n π ∪ immPathOddVars n π = immPathAllVars n π := by
  classical
  constructor
  · rw [Finset.disjoint_left]
    intro v hvE hvO
    simp only [immPathEvenVars, immPathOddVars, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hvE hvO
    obtain ⟨p₁, hp₁, rfl⟩ := hvE
    obtain ⟨p₂, hp₂, hp_eq⟩ := hvO
    have heq := pathVar_injective π hp_eq.symm
    subst heq
    omega
  · ext v
    simp only [Finset.mem_union, immPathEvenVars, immPathOddVars, immPathAllVars,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) <;> exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      by_cases hp : p.1 % 2 = 0
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inr ⟨p, by omega, rfl⟩

/-- `subsetMono (immPathAllVars n π) = pathExp π`. -/
private theorem subsetMono_immPathAllVars (n : Nat) (π : Fin (n + 1) → Fin n) :
    subsetMono (immPathAllVars n π) = pathExp π := by
  classical
  ext v
  obtain ⟨p, i, j, rfl⟩ := exists_immVar v
  rw [subsetMono_apply, pathExp_apply]
  have hmem : immVar p i j ∈ immPathAllVars n π ↔ π p.castSucc = i ∧ π p.succ = j := by
    simp only [immPathAllVars, Finset.mem_image, Finset.mem_univ, true_and, pathVar, immVar_inj]
    constructor
    · rintro ⟨p', rfl, hi, hj⟩; exact ⟨hi, hj⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨p, rfl, rfl, rfl⟩
  by_cases h : π p.castSucc = i ∧ π p.succ = j
  · simp [h, hmem.mpr h]
  · have hnot : immVar p i j ∉ immPathAllVars n π := fun hm => h (hmem.mp hm)
    simp [h, hnot]

/-- **Parity-Layer Uniqueness for ALL `n ≥ 1` (Even AND Odd):**
If `IsIMMPath π` and `IsIMMPath π'` and every even-layer variable of `π` occurs among all layer
variables of `π'`, then `π = π'`. -/
private theorem eq_of_isIMMPath_of_evenVars_subset {n : Nat} [NeZero n]
    {π π' : Fin (n + 1) → Fin n} (hπ : IsIMMPath π) (hπ' : IsIMMPath π')
    (hsub : immPathEvenVars n π ⊆ immPathAllVars n π') :
    π = π' := by
  classical
  have heven : ∀ p : Fin n, p.1 % 2 = 0 →
      π p.castSucc = π' p.castSucc ∧ π p.succ = π' p.succ := by
    intro p hp
    have hmem : pathVar π p ∈ immPathAllVars n π' := by
      apply hsub
      simp only [immPathEvenVars, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p, hp, rfl⟩
    simp only [immPathAllVars, Finset.mem_image, Finset.mem_univ, true_and, pathVar,
      immVar_inj] at hmem
    obtain ⟨p', rfl, h1, h2⟩ := hmem
    exact ⟨h1.symm, h2.symm⟩
  funext q
  induction q using Fin.inductionOn with
  | zero => exact hπ.1.trans hπ'.1.symm
  | succ k =>
      by_cases hk : k.1 % 2 = 0
      · exact (heven k hk).2
      · by_cases hlast : k.1 + 1 = n
        · have hq : k.succ = Fin.last n := Fin.ext hlast
          rw [hq]
          exact hπ.2.trans hπ'.2.symm
        · have hk1_lt : k.1 + 1 < n := by omega
          have hk1_even : (k.1 + 1) % 2 = 0 := by omega
          let p : Fin n := ⟨k.1 + 1, hk1_lt⟩
          have hcast : p.castSucc = k.succ := rfl
          simpa [hcast] using (heven p hk1_even).1

/-- Downward-closed set of multilinear monomials derived from `IMM_{n,n}` odd layers:
all subsets `T ⊆ immPathOddVars n π` over all `IsIMMPath π`. Works for both even and odd `n ≥ 1`. -/
noncomputable def immDownwardSet (n : Nat) [NeZero n] :
    Finset (Finset (Fin (n * (n * n)))) := by
  classical
  exact Finset.univ.filter fun T =>
    ∃ π : Fin (n + 1) → Fin n, IsIMMPath π ∧ T ⊆ immPathOddVars n π

/-- `immDownwardSet n` is downward closed. -/
theorem immDownwardSet_downwardClosed (n : Nat) [NeZero n] :
    DownwardClosed (immDownwardSet n) := by
  classical
  intro T₁ T₂ hT₂ hsub
  simp only [immDownwardSet, Finset.mem_filter, Finset.mem_univ, true_and] at hT₂ ⊢
  obtain ⟨π, hπ, hT₂_sub⟩ := hT₂
  exact ⟨π, hπ, hsub.trans hT₂_sub⟩

/-- Canonical `IsIMMPath` constructed from `n - 1` internal vertices `v : Fin (n - 1) → Fin n`. -/
def mkIMMPath {n : Nat} [NeZero n] (v : Fin (n - 1) → Fin n) : Fin (n + 1) → Fin n :=
  fun k =>
    if hk0 : k.1 = 0 then 0
    else if hkn : k.1 = n then 0
    else v ⟨k.1 - 1, by omega⟩

/-- `mkIMMPath v` always starts and ends at `0`. -/
theorem mkIMMPath_isIMMPath {n : Nat} [NeZero n] (v : Fin (n - 1) → Fin n) :
    IsIMMPath (mkIMMPath v) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  constructor
  · simp [mkIMMPath]
  · simp [mkIMMPath, Nat.ne_of_gt hn]

/-- Injectivity of `v ↦ immPathOddVars n (mkIMMPath v)` on internal vertices `Fin (n - 1) → Fin n`
for **every** `n ≥ 1` (even or odd). -/
private theorem immPathOddVars_mkIMMPath_injective (n : Nat) [NeZero n] :
    Function.Injective (fun v : Fin (n - 1) → Fin n => immPathOddVars n (mkIMMPath v)) := by
  classical
  have hget : ∀ (v : Fin (n - 1) → Fin n) (p : Fin n), p.1 % 2 = 1 →
      pathVar (mkIMMPath v) p ∈ immPathOddVars n (mkIMMPath v) := by
    intro v p hp
    simp only [immPathOddVars, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p, hp, rfl⟩
  intro v₁ v₂ heq
  funext idx
  by_cases hodd : (idx.1 + 1) % 2 = 1
  · let p : Fin n := ⟨idx.1 + 1, by omega⟩
    have hm : pathVar (mkIMMPath v₁) p ∈ immPathOddVars n (mkIMMPath v₂) := by
      have heq' : immPathOddVars n (mkIMMPath v₁) = immPathOddVars n (mkIMMPath v₂) := heq
      rw [← heq']; exact hget v₁ p hodd
    simp only [immPathOddVars, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      pathVar, immVar_inj] at hm
    obtain ⟨p', _, rfl, h1, _⟩ := hm
    have hp_val : p.castSucc.1 = idx.1 + 1 := rfl
    have hv1 : mkIMMPath v₁ p.castSucc = v₁ idx := by
      simp only [mkIMMPath, show p.castSucc.1 ≠ 0 by omega, show p.castSucc.1 ≠ n by omega,
        ↓reduceDIte]
      rfl
    have hv2 : mkIMMPath v₂ p.castSucc = v₂ idx := by
      simp only [mkIMMPath, show p.castSucc.1 ≠ 0 by omega, show p.castSucc.1 ≠ n by omega,
        ↓reduceDIte]
      rfl
    rw [← hv1, ← hv2, h1]
  · have hidx_odd : idx.1 % 2 = 1 := by omega
    let p : Fin n := ⟨idx.1, by omega⟩
    have hm : pathVar (mkIMMPath v₁) p ∈ immPathOddVars n (mkIMMPath v₂) := by
      have heq' : immPathOddVars n (mkIMMPath v₁) = immPathOddVars n (mkIMMPath v₂) := heq
      rw [← heq']; exact hget v₁ p hidx_odd
    simp only [immPathOddVars, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      pathVar, immVar_inj] at hm
    obtain ⟨p', _, rfl, _, h2⟩ := hm
    have hp_val : p.succ.1 = idx.1 + 1 := rfl
    have hv1 : mkIMMPath v₁ p.succ = v₁ idx := by
      simp only [mkIMMPath, show p.succ.1 ≠ 0 by omega, show p.succ.1 ≠ n by omega, ↓reduceDIte]
      rfl
    have hv2 : mkIMMPath v₂ p.succ = v₂ idx := by
      simp only [mkIMMPath, show p.succ.1 ≠ 0 by omega, show p.succ.1 ≠ n by omega, ↓reduceDIte]
      rfl
    rw [← hv1, ← hv2, h2]

/-- Cardinality lower bound `n ^ (n - 1) ≤ (immDownwardSet n).card` for **all** `n ≥ 1`. -/
theorem immDownwardSet_card_ge (n : Nat) [NeZero n] :
    n ^ (n - 1) ≤ (immDownwardSet n).card := by
  classical
  have hsub : (Finset.univ : Finset (Fin (n - 1) → Fin n)).image
      (fun v => immPathOddVars n (mkIMMPath v)) ⊆ immDownwardSet n := by
    intro T hT
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hT
    simp only [immDownwardSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨mkIMMPath v, mkIMMPath_isIMMPath v, Finset.Subset.refl _⟩
  calc n ^ (n - 1)
      = Fintype.card (Fin (n - 1) → Fin n) := by simp
    _ = ((Finset.univ : Finset (Fin (n - 1) → Fin n)).image
          (fun v => immPathOddVars n (mkIMMPath v))).card := by
        rw [Finset.card_image_of_injective _ (immPathOddVars_mkIMMPath_injective n),
          Finset.card_univ]
    _ ≤ (immDownwardSet n).card := Finset.card_le_card hsub

/-- Every monomial `T ∈ immDownwardSet n` is an exact partial derivative `subsetPDeriv D (immPoly F n n)`
of order `≤ n`, hence belongs to `pdSpaceLe F n (immPoly F n n)`. -/
theorem immDownwardSet_mem_pdSpaceLe (F : Type) [Field F] (n : Nat) [NeZero n] :
    ∀ T ∈ immDownwardSet n, monoPoly F T ∈ pdSpaceLe F n (immPoly F n n) := by
  classical
  intro T hT
  simp only [immDownwardSet, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  obtain ⟨π, hπ, hTsub⟩ := hT
  let D := immPathEvenVars n π ∪ (immPathOddVars n π \ T)
  obtain ⟨hdisj, hunion⟩ := immPathEvenVars_disjoint_oddVars n π
  have hDsub : D ⊆ immPathAllVars n π := by
    rw [← hunion]
    exact Finset.union_subset_union_right Finset.sdiff_subset
  have hDcard : D.card ≤ n := by
    calc D.card ≤ (immPathAllVars n π).card := Finset.card_le_card hDsub
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have hderiv : subsetPDeriv D (immPoly F n n) = monoPoly F T := by
    rw [immPoly_eq_sum_paths, subsetPDeriv_sum]
    rw [Finset.sum_eq_single π]
    · rw [ite_eq_left hπ, ← subsetMono_immPathAllVars n π]
      change subsetPDeriv D (monoPoly F (immPathAllVars n π)) = _
      rw [subsetPDeriv_monoPoly, ite_eq_left hDsub]
      congr 1
      ext v
      simp only [Finset.mem_sdiff, D, Finset.mem_union]
      rw [← hunion, Finset.mem_union]
      constructor
      · rintro ⟨hv_all, hv_notD⟩
        rcases hv_all with hvE | hvO
        · exact absurd (Or.inl hvE) hv_notD
        · by_contra hvT
          exact hv_notD (Or.inr ⟨hvO, hvT⟩)
      · intro hvT
        have hvO : v ∈ immPathOddVars n π := hTsub hvT
        refine ⟨Or.inr hvO, fun hmem => ?_⟩
        rcases hmem with hvE | hvS
        · exact (Finset.disjoint_left.mp hdisj hvE) hvO
        · exact hvS.2 hvT
    · intro π' _ hne
      by_cases hπ' : IsIMMPath π'
      · rw [ite_eq_left hπ', ← subsetMono_immPathAllVars n π']
        change subsetPDeriv D (monoPoly F (immPathAllVars n π')) = 0
        rw [subsetPDeriv_monoPoly]
        refine ite_eq_right fun hsub => ?_
        have heven : immPathEvenVars n π ⊆ immPathAllVars n π' :=
          Finset.Subset.trans Finset.subset_union_left hsub
        exact absurd (eq_of_isIMMPath_of_evenVars_subset hπ hπ' heven).symm hne
      · rw [ite_eq_right hπ']
        simp [subsetPDeriv, listPDeriv_eq_tuplePDeriv, tuplePDeriv_zero_poly]
    · intro hm; exact absurd (Finset.mem_univ π) hm
  rw [← hderiv]
  exact subsetPDeriv_mem_pdSpaceLe hDcard (immPoly F n n)

/-- **CM14 Theorem 2 (`cm14_imm_depth3_lb`):**
Over any fixed finite field `F` (`q := Fintype.card F ≥ 2`), for all `n ≥ 2 ^ cm14L0 q`, every
unrestricted `Depth3SPS` (`ΣΠΣ`) circuit `C` over `F` computing `immPoly F n n` has top fan-in
`2 ^ ((n * Nat.log 2 n) / cm14DeltaDenom q) < C.size`. -/
theorem cm14_imm_depth3_lb (F : Type) [Field F] [Fintype F] {n : Nat} [NeZero n]
    (hn : 2 ^ cm14L0 (Fintype.card F) ≤ n) (C : Depth3SPS F (n * (n * n)))
    (hC : C.toMvPoly = immPoly F n n) :
    2 ^ ((n * Nat.log 2 n) / cm14DeltaDenom (Fintype.card F)) < C.size := by
  let q := Fintype.card F
  let K := cm14K q
  have hq : 2 ≤ q := two_le_card_finiteField F
  have hK : 1 ≤ K := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hqK : q ≤ 2 ^ K := Nat.le_pow_clog (by decide : 1 < 2) q
  have h2L0 : 0 < 2 ^ cm14L0 q := Nat.pow_pos (by decide)
  have hn_pos : 0 < n := lt_of_lt_of_le h2L0 hn
  have hN1 : 1 ≤ n * (n * n) :=
    Nat.succ_le_of_lt (Nat.mul_pos hn_pos (Nat.mul_pos hn_pos hn_pos))
  by_contra hle
  push Not at hle
  have hdim := cm14_downwardClosed_depth3_dim_le F hN1 hn (immDownwardSet_downwardClosed n) C hle
    fun S hS => by
      rw [hC]
      exact immDownwardSet_mem_pdSpaceLe F n S hS
  have hcard := immDownwardSet_card_ge n
  have hcomb : n ^ (n - 1) ≤ (n * (n * n)) * q * C.size * q ^ cm14R0 q n := hcard.trans hdim
  let l := Nat.log 2 n
  have hl : 320 * q * K ≤ l :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn_pos.ne').mpr hn
  have h2l : 2 ^ l ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hn2l : n < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hn_ge8 : 8 ≤ n := by
    have h640 : 640 ≤ cm14L0 q := by
      calc 640 = 320 * 2 * 1 := by decide
        _ ≤ 320 * q * K := Nat.mul_le_mul (Nat.mul_le_mul_left 320 hq) hK
    have h1 : 2 ^ 10 ≤ 2 ^ cm14L0 q :=
      Nat.pow_le_pow_right (by decide) ((by decide : 10 ≤ 640).trans h640)
    exact (by decide : 8 ≤ 2 ^ 10).trans (h1.trans hn)
  have hl_pos : 0 < l := by
    have : 640 ≤ 320 * q * K := by
      calc 640 = 320 * 2 * 1 := by decide
        _ ≤ 320 * q * K := Nat.mul_le_mul (Nat.mul_le_mul_left 320 hq) hK
    exact lt_of_lt_of_le (by decide) (this.trans hl)
  have hd : (n * l) / 8 < (n - 1) * l := by
    have h8 : n < 8 * (n - 1) := by omega
    have h8l : n * l < (8 * (n - 1)) * l := Nat.mul_lt_mul_of_pos_right h8 hl_pos
    have hmul : (n * l) / 8 * 8 ≤ n * l := Nat.div_mul_le_self _ 8
    have hlt8 : (n * l) / 8 * 8 < ((n - 1) * l) * 8 := by
      calc (n * l) / 8 * 8 ≤ n * l := hmul
        _ < (8 * (n - 1)) * l := h8l
        _ = ((n - 1) * l) * 8 := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt8
  exact cm14_size_lower_bound_arith hq hK hqK hl h2l hn2l
    (le_of_eq (by ring)) hle hd hcomb

/-! ### Global `PolyFamily` and `InVP` Witness for `IMM_{n,n}` via `AlgBuilder` -/

/-- Compute dot-product wire `∑ i < m, prev i * var (immVar p i j)` on `AlgBuilder`. -/
private def buildIMMDot {R : Type} [CommRing R] (n : Nat) (p : Fin n) (j : Fin n) :
    (m : Nat) → (m ≤ n) → (Fin n → Nat) → AlgBuilder R (n * (n * n)) →
      AlgBuilder R (n * (n * n)) × Nat
  | 0, _, _, b => (b, 0)
  | m + 1, hm, prev, b =>
      let i : Fin n := ⟨m, hm⟩
      let s1 := buildIMMDot n p j m (by omega) prev b
      let s2 := s1.1.emitVar (immVar p i j)
      let s3 := s2.1.emitMul (prev i) s2.2
      s3.1.emitAdd s1.2 s3.2

private theorem buildIMMDot_spec {R S : Type} [CommRing R] [CommRing S] (n : Nat)
    (p j : Fin n) (ι : R →+* S) (x : Fin (n * (n * n)) → S) (prev : Fin n → Nat)
    (fprev : Fin n → S) (Dprev : Nat) :
    ∀ (m : Nat) (hm : m ≤ n) (b : AlgBuilder R (n * (n * n))),
      b.Seeded →
      (∀ i : Fin n, prev i < b.gates.length ∧ b.evalWire ι x (prev i) = fprev i ∧
        b.wireDeg (prev i) ≤ Dprev) →
      let res := buildIMMDot n p j m hm prev b
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + 3 * m ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 =
        ∑ t : Fin m, fprev ⟨t.1, by omega⟩ * x (immVar p ⟨t.1, by omega⟩ j) ∧
      res.1.wireDeg res.2 ≤ Dprev + 1
  | 0, _, b, hs, _ => by
      have hb := hs.base_wires ι x
      dsimp only [buildIMMDot]
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, by have := hb.1; omega, ?_, ?_⟩
      · simp [hb.2.1]
      · simp [hb.2.2.2.2.1]
  | m + 1, hm, b, hs, hprev => by
      dsimp only [buildIMMDot]
      let i : Fin n := ⟨m, hm⟩
      have hs1 := buildIMMDot_spec n p j ι x prev fprev Dprev m (by omega) b hs hprev
      let r1 := buildIMMDot n p j m (by omega) prev b
      have hs2 := r1.1.emitVar_spec (immVar p i j) ι x
      let r2 := r1.1.emitVar (immVar p i j)
      have hs3 := r2.1.emitMul_spec (prev i) r2.2 ι x
      let r3 := r2.1.emitMul (prev i) r2.2
      have hs4 := r3.1.emitAdd_spec r1.2 r3.2 ι x
      have hpref : b.IsPrefix (r3.1.emitAdd r1.2 r3.2).1 :=
        hs1.1.trans (hs2.1.trans (hs3.1.trans hs4.1))
      have hlen : (r3.1.emitAdd r1.2 r3.2).1.gates.length = b.gates.length + 3 * (m + 1) := by
        rw [hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1]; omega
      have hpre_lt : prev i < r1.1.gates.length := lt_of_lt_of_le (hprev i).1 hs1.1.length_le
      have hr23_pref : r1.1.IsPrefix r3.1 := hs2.1.trans hs3.1
      have heval : (r3.1.emitAdd r1.2 r3.2).1.evalWire ι x (r3.1.emitAdd r1.2 r3.2).2 =
          ∑ t : Fin (m + 1), fprev ⟨t.1, by omega⟩ * x (immVar p ⟨t.1, by omega⟩ j) := by
        rw [hs4.2.2.2.1, hr23_pref.evalWire_eq hs1.2.2.1, hs1.2.2.2.1, hs3.2.2.2.1,
          hs2.1.evalWire_eq hpre_lt, hs1.1.evalWire_eq (hprev i).1, (hprev i).2.1,
          hs2.2.2.2.1, Fin.sum_univ_castSucc]
        rfl
      have hdeg : (r3.1.emitAdd r1.2 r3.2).1.wireDeg (r3.1.emitAdd r1.2 r3.2).2 ≤ Dprev + 1 := by
        rw [hs4.2.2.2.2, hr23_pref.wireDeg_eq hs1.2.2.1, hs3.2.2.2.2,
          hs2.1.wireDeg_eq hpre_lt, hs1.1.wireDeg_eq (hprev i).1, hs2.2.2.2.2]
        exact Nat.max_le.mpr ⟨hs1.2.2.2.2, Nat.add_le_add (hprev i).2.2 le_rfl⟩
      exact ⟨hpref, hlen, hs4.2.2.1, heval, hdeg⟩

/-- Build one matrix-vector row update across `j < c` for layer `p`. -/
private def buildIMMCols {R : Type} [CommRing R] (n : Nat) (p : Fin n) :
    (c : Nat) → (c ≤ n) → (Fin n → Nat) → AlgBuilder R (n * (n * n)) →
      AlgBuilder R (n * (n * n)) × (Fin n → Nat)
  | 0, _, prev, b => (b, prev)
  | c + 1, hc, prev, b =>
      let j : Fin n := ⟨c, hc⟩
      let s1 := buildIMMCols n p c (by omega) prev b
      let s2 := buildIMMDot n p j n (le_refl n) prev s1.1
      (s2.1, fun col => if col = j then s2.2 else s1.2 col)

private theorem buildIMMCols_spec {R S : Type} [CommRing R] [CommRing S] (n : Nat)
    (p : Fin n) (ι : R →+* S) (x : Fin (n * (n * n)) → S) (prev : Fin n → Nat)
    (fprev : Fin n → S) (Dprev : Nat) :
    ∀ (c : Nat) (hc : c ≤ n) (b : AlgBuilder R (n * (n * n))),
      b.Seeded →
      (∀ i : Fin n, prev i < b.gates.length ∧ b.evalWire ι x (prev i) = fprev i ∧
        b.wireDeg (prev i) ≤ Dprev) →
      let res := buildIMMCols n p c hc prev b
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + 3 * n * c ∧
      (∀ col : Fin n, col.1 < c →
        res.2 col < res.1.gates.length ∧
        res.1.evalWire ι x (res.2 col) = ∑ i : Fin n, fprev i * x (immVar p i col) ∧
        res.1.wireDeg (res.2 col) ≤ Dprev + 1)
  | 0, _, b, _, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, by dsimp only [buildIMMCols]; simp, fun col hcol => by omega⟩
  | c + 1, hc, b, hs, hprev => by
      dsimp only [buildIMMCols]
      let j : Fin n := ⟨c, hc⟩
      have hs1 := buildIMMCols_spec n p ι x prev fprev Dprev c (by omega) b hs hprev
      let r1 := buildIMMCols n p c (by omega) prev b
      have hs1_seeded : r1.1.Seeded := hs.mono hs1.1
      have hprev1 : ∀ i : Fin n, r1.1.evalWire ι x (prev i) = fprev i ∧
          prev i < r1.1.gates.length ∧ r1.1.wireDeg (prev i) ≤ Dprev := fun i =>
        ⟨(hs1.1.evalWire_eq (hprev i).1 ι x).trans (hprev i).2.1,
         lt_of_lt_of_le (hprev i).1 hs1.1.length_le,
         (hs1.1.wireDeg_eq (hprev i).1).trans_le (hprev i).2.2⟩
      have hs2 := buildIMMDot_spec n p j ι x prev fprev Dprev n (le_refl n) r1.1 hs1_seeded
        (fun i => ⟨(hprev1 i).2.1, (hprev1 i).1, (hprev1 i).2.2⟩)
      let r2 := buildIMMDot n p j n (le_refl n) prev r1.1
      refine ⟨hs1.1.trans hs2.1, by change r2.1.gates.length = _; rw [hs2.2.1, hs1.2.1]; ring,
        fun col hcol => ?_⟩
      by_cases hcj : col = j
      · have hev : r2.1.evalWire ι x r2.2 = ∑ i : Fin n, fprev i * x (immVar p i j) := by
          simpa using hs2.2.2.2.1
        change (if col = j then r2.2 else r1.2 col) < r2.1.gates.length ∧
          r2.1.evalWire ι x (if col = j then r2.2 else r1.2 col) =
            ∑ i : Fin n, fprev i * x (immVar p i col) ∧
          r2.1.wireDeg (if col = j then r2.2 else r1.2 col) ≤ Dprev + 1
        rw [ite_eq_left hcj, hcj]
        exact ⟨hs2.2.2.1, hev, hs2.2.2.2.2⟩
      · have hlt : col.1 < c := by
          have : col.1 ≠ c := fun h => hcj (Fin.ext h)
          omega
        have hprevcol := hs1.2.2 col hlt
        change (if col = j then r2.2 else r1.2 col) < r2.1.gates.length ∧
          r2.1.evalWire ι x (if col = j then r2.2 else r1.2 col) =
            ∑ i : Fin n, fprev i * x (immVar p i col) ∧
          r2.1.wireDeg (if col = j then r2.2 else r1.2 col) ≤ Dprev + 1
        rw [ite_eq_right hcj]
        exact ⟨lt_of_lt_of_le hprevcol.1 hs2.1.length_le,
          (hs2.1.evalWire_eq hprevcol.1 ι x).trans hprevcol.2.1,
          (hs2.1.wireDeg_eq hprevcol.1).trans_le hprevcol.2.2⟩

/-- Build row `0` wires of layer `0`: `X (immVar 0 0 j)` for `j < c`. -/
private def buildIMMLayer0 {R : Type} (n : Nat) :
    (c : Nat) → (c ≤ n) → AlgBuilder R (n * (n * n)) →
      AlgBuilder R (n * (n * n)) × (Fin n → Nat)
  | 0, _, b => (b, fun _ => 0)
  | c + 1, hc, b =>
      if hn0 : 0 < n then
        let j : Fin n := ⟨c, hc⟩
        let s1 := buildIMMLayer0 n c (by omega) b
        let s2 := s1.1.emitVar (immVar ⟨0, hn0⟩ ⟨0, hn0⟩ j)
        (s2.1, fun col => if col = j then s2.2 else s1.2 col)
      else (b, fun _ => 0)

private theorem buildIMMLayer0_spec {R S : Type} [CommRing R] [CommRing S] (n : Nat)
    (hn0 : 0 < n) (ι : R →+* S) (x : Fin (n * (n * n)) → S) :
    ∀ (c : Nat) (hc : c ≤ n) (b : AlgBuilder R (n * (n * n))),
      let res := buildIMMLayer0 n c hc b
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + c ∧
      (∀ col : Fin n, col.1 < c →
        res.2 col < res.1.gates.length ∧
        res.1.evalWire ι x (res.2 col) = x (immVar ⟨0, hn0⟩ ⟨0, hn0⟩ col) ∧
        res.1.wireDeg (res.2 col) ≤ 1)
  | 0, _, b => ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, fun col hcol => by omega⟩
  | c + 1, hc, b => by
      dsimp only [buildIMMLayer0]
      simp only [hn0, ↓reduceDIte]
      let j : Fin n := ⟨c, hc⟩
      have hs1 := buildIMMLayer0_spec n hn0 ι x c (by omega) b
      let r1 := buildIMMLayer0 n c (by omega) b
      have hs2 := r1.1.emitVar_spec (immVar ⟨0, hn0⟩ ⟨0, hn0⟩ j) ι x
      let r2 := r1.1.emitVar (immVar ⟨0, hn0⟩ ⟨0, hn0⟩ j)
      refine ⟨hs1.1.trans hs2.1, by rw [hs2.2.1, hs1.2.1]; omega, fun col hcol => ?_⟩
      by_cases hcj : col = j
      · change (if col = j then r2.2 else r1.2 col) < r2.1.gates.length ∧
          r2.1.evalWire ι x (if col = j then r2.2 else r1.2 col) =
            x (immVar ⟨0, hn0⟩ ⟨0, hn0⟩ col) ∧
          r2.1.wireDeg (if col = j then r2.2 else r1.2 col) ≤ 1
        rw [ite_eq_left hcj, hcj]
        exact ⟨hs2.2.2.1, hs2.2.2.2.1, le_of_eq hs2.2.2.2.2⟩
      · have hlt : col.1 < c := by
          have : col.1 ≠ c := fun h => hcj (Fin.ext h)
          omega
        have hc1 := hs1.2.2 col hlt
        change (if col = j then r2.2 else r1.2 col) < r2.1.gates.length ∧
          r2.1.evalWire ι x (if col = j then r2.2 else r1.2 col) =
            x (immVar ⟨0, hn0⟩ ⟨0, hn0⟩ col) ∧
          r2.1.wireDeg (if col = j then r2.2 else r1.2 col) ≤ 1
        rw [ite_eq_right hcj]
        exact ⟨lt_of_lt_of_le hc1.1 hs2.1.length_le,
          (hs2.1.evalWire_eq hc1.1 ι x).trans hc1.2.1,
          (hs2.1.wireDeg_eq hc1.1).trans_le hc1.2.2⟩

/-- Build layers `0 .. d - 1` of the `n × n` matrix product for `1 ≤ d ≤ n`. -/
private def buildIMMLayers {R : Type} [CommRing R] (n : Nat) :
    (d : Nat) → (1 ≤ d) → (d ≤ n) → AlgBuilder R (n * (n * n)) →
      AlgBuilder R (n * (n * n)) × (Fin n → Nat)
  | 0, h, _, b => absurd h (by omega)
  | 1, _, hd, b => buildIMMLayer0 n n (le_refl n) b
  | d + 2, _, hd, b =>
      let s1 := buildIMMLayers n (d + 1) (by omega) (by omega) b
      buildIMMCols n ⟨d + 1, hd⟩ n (le_refl n) s1.2 s1.1

private theorem buildIMMLayers_spec {R S : Type} [CommRing R] [CommRing S] (n : Nat)
    (ι : R →+* S) (x : Fin (n * (n * n)) → S) :
    ∀ (d : Nat) (h1 : 1 ≤ d) (hd : d ≤ n) (b : AlgBuilder R (n * (n * n))),
      b.Seeded →
      let res := buildIMMLayers n d h1 hd b
      let mat (p : Fin d) : Matrix (Fin n) (Fin n) S :=
        Matrix.of fun i j => x (immVar ⟨p.1, by omega⟩ i j)
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + d * (3 * n * n) + n ∧
      (∀ j : Fin n,
        res.2 j < res.1.gates.length ∧
        res.1.evalWire ι x (res.2 j) = (List.ofFn mat).prod ⟨0, by omega⟩ j ∧
        res.1.wireDeg (res.2 j) ≤ d)
  | 0, h1, _, _, _ => absurd h1 (by omega)
  | 1, _, hd, b, _ => by
      dsimp only [buildIMMLayers]
      have hn0 : 0 < n := hd
      have h0 := buildIMMLayer0_spec n hn0 ι x n (le_refl n) b
      refine ⟨h0.1, by rw [h0.2.1]; omega, fun j => ?_⟩
      obtain ⟨hlt, heval, hdeg⟩ := h0.2.2 j j.isLt
      refine ⟨hlt, ?_, hdeg⟩
      rw [heval]
      simp [List.ofFn_succ, List.ofFn_zero]
  | d + 2, _, hd, b, hs => by
      dsimp only [buildIMMLayers]
      have hs1 := buildIMMLayers_spec n ι x (d + 1) (by omega) (by omega) b hs
      let r1 := buildIMMLayers n (d + 1) (by omega) (by omega) b
      let matPrev (p : Fin (d + 1)) : Matrix (Fin n) (Fin n) S :=
        Matrix.of fun i j => x (immVar ⟨p.1, by omega⟩ i j)
      have hs2 := buildIMMCols_spec n ⟨d + 1, hd⟩ ι x r1.2
        (fun i => (List.ofFn matPrev).prod ⟨0, by omega⟩ i) (d + 1) n (le_refl n) r1.1
        (hs.mono hs1.1) hs1.2.2
      let r2 := buildIMMCols n ⟨d + 1, hd⟩ n (le_refl n) r1.2 r1.1
      refine ⟨hs1.1.trans hs2.1, ?_, fun j => ?_⟩
      · have hlen2 : r2.1.gates.length = r1.1.gates.length + 3 * n * n := hs2.2.1
        have hlen1 : r1.1.gates.length ≤ b.gates.length + (d + 1) * (3 * n * n) + n := hs1.2.1
        change r2.1.gates.length ≤ _
        rw [hlen2]
        calc r1.1.gates.length + 3 * n * n
            ≤ b.gates.length + (d + 1) * (3 * n * n) + n + 3 * n * n :=
              Nat.add_le_add_right hlen1 _
          _ = b.gates.length + (d + 2) * (3 * n * n) + n := by ring
      · obtain ⟨hlt, heval, hdeg⟩ := hs2.2.2 j j.isLt
        refine ⟨hlt, ?_, hdeg⟩
        rw [heval]
        let matCur (p : Fin (d + 2)) : Matrix (Fin n) (Fin n) S :=
          Matrix.of fun i col => x (immVar ⟨p.1, by omega⟩ i col)
        have hprod_eq : (List.ofFn matCur).prod =
            (List.ofFn matPrev).prod * matCur ⟨d + 1, by omega⟩ := by
          let rev : List (Matrix (Fin n) (Fin n) S) :=
            List.ofFn fun p : Fin (d + 1) => matCur p.castSucc
          have hrev : List.ofFn matCur =
              List.ofFn (fun p : Fin (d + 1) => matCur p.castSucc) ++
                [matCur (Fin.last (d + 1))] := by
            refine List.ext_getElem (by simp) fun t ht₁ ht₂ => ?_
            simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
            split_ifs with hlt_t
            · rfl
            · have ht_eq : t = d + 1 := by simp only [List.length_ofFn] at ht₁; omega
              subst ht_eq
              simp [Fin.last]
          rw [hrev, List.prod_append, List.prod_singleton]
          rfl
        rw [hprod_eq, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rfl

/-- Explicit polynomial-size `AlgCircuit R (n * (n * n))` computing `immPoly R n n`
(and `0` at `n = 0`). -/
def immCircuit (R : Type) [CommRing R] (n : Nat) : AlgCircuit R (n * (n * n)) :=
  if hn : n = 0 then
    (AlgBuilder.init R (n * (n * n))).toCircuit 0
  else
    let res := buildIMMLayers n n (Nat.pos_of_ne_zero hn) (le_refl n)
      (AlgBuilder.init R (n * (n * n)))
    res.1.toCircuit (res.2 ⟨0, Nat.pos_of_ne_zero hn⟩)

/-- **Yoneda-Natural `IMM_{n,n}` Polynomial Family (`immFamily R`):**
Equal to `(List.ofFn (genMat n n)).prod 0 0` (`= immPoly R n n`) at every `n ≥ 1`, and `0` at
`n = 0`. -/
def immFamily (R : Type) [CommRing R] : PolyFamily R where
  numVars n := n * (n * n)
  evalHom := fun {_S} _ _ n x =>
    if hn : n = 0 then 0
    else
      (List.ofFn fun p : Fin n => Matrix.of fun i j : Fin n => x (immVar p i j)).prod
        ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, Nat.pos_of_ne_zero hn⟩
  map_evalHom := fun {_S _T} _ _ _ φ n x => by
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceDIte]
      have hmap : ∀ (K : Nat) (M : Fin K → Matrix (Fin n) (Fin n) _),
          φ ((List.ofFn M).prod ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, Nat.pos_of_ne_zero hn⟩) =
            (List.ofFn fun p => M p |>.map φ).prod ⟨0, Nat.pos_of_ne_zero hn⟩
              ⟨0, Nat.pos_of_ne_zero hn⟩ := by
        intro K M
        have hmat : ((List.ofFn M).prod).map φ = (List.ofFn fun p => (M p).map φ).prod := by
          have hl : (List.ofFn M).map (Matrix.map · φ) =
              List.ofFn (fun p => (M p).map φ) := by
            refine List.ext_getElem (by simp) fun t ht₁ ht₂ => by simp
          rw [← hl]
          induction (List.ofFn M) with
          | nil =>
              simp only [List.prod_nil, List.map_nil]
              ext i j; simp [Matrix.one_apply]
          | cons A tl ih =>
              simp only [List.prod_cons, List.map_cons, ← ih]
              ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
        exact congrArg (fun N : Matrix (Fin n) (Fin n) _ =>
          N ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, Nat.pos_of_ne_zero hn⟩) hmat
      exact hmap n _

/-- At every `n ≥ 1`, `(immFamily R).evalHom MvPolynomial.C n MvPolynomial.X = immPoly R n n`. -/
theorem immFamily_toMvPoly_eq_immPoly (R : Type) [CommRing R] (n : Nat) [NeZero n] :
    (immFamily R).evalHom MvPolynomial.C n MvPolynomial.X = immPoly R n n := by
  have hn : n ≠ 0 := NeZero.ne n
  dsimp only [immFamily]
  simp only [hn, ↓reduceDIte]
  rfl

/-- **`IMM ∈ VP` (`immFamily_inVP`):** over every commutative ring `R`, `immFamily R` lies in
Valiant's class `VP` (`InVP R`), witnessed by `immCircuit R n` of size `≤ 4 * (n + 2) ^ 3` and
formal degree `≤ n`. -/
theorem immFamily_inVP (R : Type) [CommRing R] : InVP R (immFamily R) := by
  refine ⟨⟨1, 3, fun n => by
      dsimp only [immFamily]
      have h3 : 1 * (n + 2) ^ 3 = n ^ 3 + 6 * n ^ 2 + 12 * n + 8 := by ring
      have hn3 : n * (n * n) = n ^ 3 := by ring
      omega⟩,
    immCircuit R, 4, 3, 1, 1, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · dsimp only [immCircuit]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceDIte, AlgCircuit.size, AlgBuilder.toCircuit, AlgBuilder.init]
      have h32 : 4 ≤ 4 * (0 + 2) ^ 3 := by decide
      exact h32
    · simp only [hn, ↓reduceDIte]
      have hspec := buildIMMLayers_spec n (RingHom.id R) (fun _ => 0) n
        (Nat.pos_of_ne_zero hn) (le_refl n) (AlgBuilder.init R (n * (n * n)))
        (AlgBuilder.init_seeded R _).1
      change (buildIMMLayers n n _ _ (AlgBuilder.init R (n * (n * n)))).1.gates.length + 1 ≤ _
      have hinit : (AlgBuilder.init R (n * (n * n))).gates.length = 3 := rfl
      have h1 := hspec.2.1
      rw [hinit] at h1
      have hpoly : 3 + n * (3 * n * n) + n + 1 ≤ 4 * (n + 2) ^ 3 := by
        have hx : 4 * (n + 2) ^ 3 = 4 * n ^ 3 + 24 * n ^ 2 + 48 * n + 32 := by ring
        have h3 : n * (3 * n * n) = 3 * n ^ 3 := by ring
        omega
      omega
  · dsimp only [immCircuit, immFamily]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceDIte]
      have hinit := (AlgBuilder.init_seeded R (n * (n * n))).1.base_wires (RingHom.id R) (fun _ => 0)
      rw [AlgBuilder.formalDegree_toCircuit, hinit.2.2.2.2.1]
      omega
    · simp only [hn, ↓reduceDIte]
      have hspec := buildIMMLayers_spec n (RingHom.id R) (fun _ => 0) n
        (Nat.pos_of_ne_zero hn) (le_refl n) (AlgBuilder.init R (n * (n * n)))
        (AlgBuilder.init_seeded R _).1
      rw [AlgBuilder.formalDegree_toCircuit]
      have hd := (hspec.2.2 ⟨0, Nat.pos_of_ne_zero hn⟩).2.2
      rw [Nat.one_mul, Nat.pow_one]
      omega
  · intro S _ ι x
    dsimp only [immCircuit, immFamily] at x ⊢
    by_cases hn : n = 0
    · simp only [hn, ↓reduceDIte, AlgBuilder.evalHom_toCircuit]
      exact (AlgBuilder.init_seeded R (n * (n * n))).1.base_wires ι x |>.2.1
    · simp only [hn, ↓reduceDIte, AlgBuilder.evalHom_toCircuit]
      have hspec := buildIMMLayers_spec n ι x n (Nat.pos_of_ne_zero hn) (le_refl n)
        (AlgBuilder.init R (n * (n * n))) (AlgBuilder.init_seeded R _).1
      exact (hspec.2.2 ⟨0, Nat.pos_of_ne_zero hn⟩).2.1

/-! ## Section 2: `0`-Padded `NW_{n, ε}` Polynomial Family, `InVNP`, and Theorem 3 -/

-- Scoped `Fintype` and `DecidableEq` instances on `GaloisField 2 k`.
private noncomputable instance instFintypeGaloisField (k : Nat) :
    Fintype (GaloisField 2 k) :=
  Fintype.ofFinite _

private noncomputable instance instDecidableEqGaloisField (k : Nat) :
    DecidableEq (GaloisField 2 k) :=
  Classical.decEq _

/-- Flattened matrix variable `nwVar i j : Fin (n * n)` for `NW`. -/
def nwVar {n : Nat} (i j : Fin n) : Fin (n * n) :=
  ⟨i.1 * n + j.1, by
    have hi : i.1 + 1 ≤ n := i.isLt
    have hj : j.1 < n := j.isLt
    nlinarith⟩

/-- Row index of `nwVar` variable. -/
def nwRow {n : Nat} (v : Fin (n * n)) : Fin n :=
  ⟨v.1 / n, Nat.div_lt_of_lt_mul v.isLt⟩

/-- Column index of `nwVar` variable. -/
def nwCol {n : Nat} (v : Fin (n * n)) : Fin n :=
  ⟨v.1 % n, Nat.mod_lt _ (by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd v.isLt (by simp)
    · exact hn)⟩

private theorem nwRow_nwVar {n : Nat} (i j : Fin n) : nwRow (nwVar i j) = i := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  apply Fin.ext
  change (i.1 * n + j.1) / n = i.1
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

private theorem nwCol_nwVar {n : Nat} (i j : Fin n) : nwCol (nwVar i j) = j := by
  apply Fin.ext
  change (i.1 * n + j.1) % n = j.1
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-- Joint injectivity of `nwVar`. -/
theorem nwVar_inj {n : Nat} {i₁ j₁ i₂ j₂ : Fin n} :
    nwVar i₁ j₁ = nwVar i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    exact ⟨by have := congrArg nwRow h; simpa [nwRow_nwVar] using this,
      by have := congrArg nwCol h; simpa [nwCol_nwVar] using this⟩
  · rintro ⟨rfl, rfl⟩; rfl

-- Cardinality of `GaloisField 2 k` for `1 ≤ k`.
private theorem galoisField2_card {k : Nat} (hk : 1 ≤ k) :
    Fintype.card (GaloisField 2 k) = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 k (by omega)]

/-- Canonical enumeration `Fin (2 ^ k) ≃ GaloisField 2 k` (`1 ≤ k`). -/
noncomputable def nwEnum (k : Nat) (hk : 1 ≤ k) : Fin (2 ^ k) ≃ GaloisField 2 k :=
  (Fintype.equivFinOfCardEq (galoisField2_card hk)).symm

/-- `ZMod 2`-linear coordinate isomorphism `GaloisField 2 k ≃ₗ[ZMod 2] (Fin k → ZMod 2)` (`1 ≤ k`). -/
noncomputable def nwCoord (k : Nat) (hk : 1 ≤ k) :
    GaloisField 2 k ≃ₗ[ZMod 2] (Fin k → ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrank : Module.finrank (ZMod 2) (GaloisField 2 k) = k :=
    GaloisField.finrank 2 (by omega)
  let B := Module.finBasis (ZMod 2) (GaloisField 2 k)
  let e : Fin k ≃ Fin (Module.finrank (ZMod 2) (GaloisField 2 k)) :=
    { toFun := Fin.cast hrank.symm
      invFun := Fin.cast hrank
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  exact B.equivFun.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e)

/-- Evaluate the univariate polynomial `∑ t : Fin d, c t * z ^ t` at `α : GaloisField 2 k`. -/
noncomputable def evalCoeffsPoly {k : Nat} {d : Nat} (c : Fin d → GaloisField 2 k)
    (α : GaloisField 2 k) : GaloisField 2 k :=
  ∑ t : Fin d, c t * α ^ t.1

-- `evalCoeffsPoly` matches `Polynomial.eval`.
private theorem evalCoeffsPoly_eq_polyEval {k d : Nat} (c : Fin d → GaloisField 2 k)
    (α : GaloisField 2 k) :
    evalCoeffsPoly c α =
      (∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ t.1).eval α := by
  simp only [evalCoeffsPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

-- Degree bound `(∑ t : Fin d, C (c t) * X ^ t).natDegree < d` for `1 ≤ d`.
private theorem polyOfCoeffs_natDegree_lt {k d : Nat} (hd : 1 ≤ d)
    (c : Fin d → GaloisField 2 k) :
    (∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ t.1).natDegree < d := by
  have h : ∀ s : Finset (Fin d),
      (∑ t ∈ s, Polynomial.C (c t) * Polynomial.X ^ t.1).natDegree ≤ d - 1 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert t s hts ih =>
        rw [Finset.sum_insert hts]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ih)
        exact (Polynomial.natDegree_C_mul_X_pow_le (c t) t.1).trans (by omega)
  exact (h Finset.univ).trans_lt (by omega)

-- Injectivity of `c ↦ ∑ t : Fin d, C (c t) * X ^ t`.
private theorem polyOfCoeffs_injective {k d : Nat} :
    Function.Injective (fun c : Fin d → GaloisField 2 k =>
      ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ t.1) := by
  intro c₁ c₂ heq
  funext t
  have h1 := congrArg (fun p : Polynomial (GaloisField 2 k) => p.coeff t.1) heq
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at h1
  have hsingle : ∀ c : Fin d → GaloisField 2 k,
      (∑ s : Fin d, if t.1 = s.1 then c s else 0) = c t := by
    intro c
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      have hne : t.1 ≠ s.1 := fun h => hst (Fin.ext h).symm
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ t) hm
  simpa [hsingle] using h1

/-- Two distinct degree-`< d` coefficient tuples cannot agree at `d` or more distinct evaluation
points of `GaloisField 2 k`. -/
private theorem eq_of_evalCoeffsPoly_agree_on_card_ge {k d : Nat} (hd : 1 ≤ d)
    {c₁ c₂ : Fin d → GaloisField 2 k} (S : Finset (GaloisField 2 k)) (hS : d ≤ S.card)
    (hagree : ∀ α ∈ S, evalCoeffsPoly c₁ α = evalCoeffsPoly c₂ α) :
    c₁ = c₂ := by
  classical
  by_contra hne
  let P₁ := ∑ t : Fin d, Polynomial.C (c₁ t) * Polynomial.X ^ t.1
  let P₂ := ∑ t : Fin d, Polynomial.C (c₂ t) * Polynomial.X ^ t.1
  have hPne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr fun h => hne (polyOfCoeffs_injective h)
  have hdeg : (P₁ - P₂).natDegree < d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le P₁ P₂) (max_lt ?_ ?_)
    · exact polyOfCoeffs_natDegree_lt hd c₁
    · exact polyOfCoeffs_natDegree_lt hd c₂
  have hsub : S ⊆ (P₁ - P₂).roots.toFinset := by
    intro α hα
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot, Polynomial.eval_sub,
      sub_eq_zero]
    rw [← evalCoeffsPoly_eq_polyEval, ← evalCoeffsPoly_eq_polyEval]
    exact hagree α hα
  have hcard : S.card ≤ (P₁ - P₂).roots.card :=
    (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
  have hroots := Polynomial.card_roots' (P₁ - P₂)
  omega

/-- Variable set `{ nwVar i (enum⁻¹ (eval c (enum i))) | i : Fin (2 ^ k) }` of one `NW` monomial. -/
noncomputable def nwAllVars (k : Nat) (hk : 1 ≤ k) {d : Nat}
    (c : Fin d → GaloisField 2 k) : Finset (Fin (2 ^ k * 2 ^ k)) := by
  classical
  exact Finset.univ.image fun i : Fin (2 ^ k) =>
    nwVar i ((nwEnum k hk).symm (evalCoeffsPoly c (nwEnum k hk i)))

/-- First `d` variables `{ i < d }` of an `NW` monomial. -/
noncomputable def nwFirstVars (k : Nat) (hk : 1 ≤ k) (d : Nat)
    (c : Fin d → GaloisField 2 k) : Finset (Fin (2 ^ k * 2 ^ k)) := by
  classical
  exact (Finset.univ.filter fun i : Fin (2 ^ k) => i.1 < d).image fun i =>
    nwVar i ((nwEnum k hk).symm (evalCoeffsPoly c (nwEnum k hk i)))

/-- Remaining `2^k - d` variables `{ d ≤ i }` of an `NW` monomial. -/
noncomputable def nwRestVars (k : Nat) (hk : 1 ≤ k) (d : Nat)
    (c : Fin d → GaloisField 2 k) : Finset (Fin (2 ^ k * 2 ^ k)) := by
  classical
  exact (Finset.univ.filter fun i : Fin (2 ^ k) => d ≤ i.1).image fun i =>
    nwVar i ((nwEnum k hk).symm (evalCoeffsPoly c (nwEnum k hk i)))

private theorem nwFirstVars_disjoint_restVars (k : Nat) (hk : 1 ≤ k) (d : Nat)
    (c : Fin d → GaloisField 2 k) :
    Disjoint (nwFirstVars k hk d c) (nwRestVars k hk d c) ∧
    nwFirstVars k hk d c ∪ nwRestVars k hk d c = nwAllVars k hk c := by
  classical
  constructor
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [nwFirstVars, nwRestVars, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv1 hv2
    obtain ⟨i₁, hi₁, rfl⟩ := hv1
    obtain ⟨i₂, hi₂, heq⟩ := hv2
    obtain ⟨rfl, _⟩ := nwVar_inj.mp heq
    omega
  · ext v
    simp only [Finset.mem_union, nwFirstVars, nwRestVars, nwAllVars, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 < d
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, by omega, rfl⟩

/-- Formal `NW_{2^k, d}` polynomial over any commutative semiring `R`. -/
noncomputable def nwPoly2k (R : Type) [CommSemiring R] (k : Nat) (hk : 1 ≤ k) (d : Nat) :
    MvPolynomial (Fin (2 ^ k * 2 ^ k)) R :=
  ∑ c : Fin d → GaloisField 2 k,
    monoPoly R (nwAllVars k hk c)

/-- Downward-closed set of multilinear monomials for `NW_{2^k, d}`:
all subsets `T ⊆ nwRestVars k hk d c` as `c` ranges over degree-`< d` polynomials. -/
noncomputable def nwDownwardSet (k : Nat) (hk : 1 ≤ k) (d : Nat) :
    Finset (Finset (Fin (2 ^ k * 2 ^ k))) := by
  classical
  exact Finset.univ.filter fun T => ∃ c : Fin d → GaloisField 2 k, T ⊆ nwRestVars k hk d c

/-- `nwDownwardSet k hk d` is downward closed. -/
theorem nwDownwardSet_downwardClosed (k : Nat) (hk : 1 ≤ k) (d : Nat) :
    DownwardClosed (nwDownwardSet k hk d) := by
  classical
  intro T₁ T₂ hT₂ hsub
  simp only [nwDownwardSet, Finset.mem_filter, Finset.mem_univ, true_and] at hT₂ ⊢
  obtain ⟨c, hc⟩ := hT₂
  exact ⟨c, hsub.trans hc⟩

/-- Whenever `1 ≤ d` and `2 * d ≤ 2 ^ k`, distinct polynomials produce distinct `nwRestVars`,
giving `(2 ^ k) ^ d ≤ (nwDownwardSet k hk d).card`. -/
theorem nwDownwardSet_card_ge (k : Nat) (hk : 1 ≤ k) {d : Nat} (hd1 : 1 ≤ d)
    (hd2 : 2 * d ≤ 2 ^ k) :
    (2 ^ k) ^ d ≤ (nwDownwardSet k hk d).card := by
  classical
  have hinj : Function.Injective (nwRestVars k hk d) := by
    intro c₁ c₂ heq
    let S := (Finset.univ.filter fun i : Fin (2 ^ k) => d ≤ i.1).image (nwEnum k hk)
    have hScard : d ≤ S.card := by
      rw [Finset.card_image_of_injective _ (nwEnum k hk).injective]
      have hcomp : d ≤ (Finset.univ.filter fun i : Fin (2 ^ k) => d ≤ i.1).card := by
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 ^ k) => d ≤ i.1)
            (Finset.univ.filter fun i : Fin (2 ^ k) => i.1 < d) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2
          omega
        have hunion : (Finset.univ.filter fun i : Fin (2 ^ k) => d ≤ i.1) ∪
            (Finset.univ.filter fun i : Fin (2 ^ k) => i.1 < d) = Finset.univ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        have hpart : (Finset.univ.filter fun i : Fin (2 ^ k) => d ≤ i.1).card +
            (Finset.univ.filter fun i : Fin (2 ^ k) => i.1 < d).card = 2 ^ k := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        have hlt : (Finset.univ.filter fun i : Fin (2 ^ k) => i.1 < d).card ≤ d := by
          let A := Finset.univ.filter fun i : Fin (2 ^ k) => i.1 < d
          let f : A → Fin d := fun i => ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
          have hf : Function.Injective f := fun a b h =>
            Subtype.ext (Fin.ext (congrArg (Fin.val : Fin d → Nat) h))
          have hc := Fintype.card_le_of_injective f hf
          rw [Fintype.card_coe, Fintype.card_fin] at hc
          exact hc
        omega
      exact hcomp
    refine eq_of_evalCoeffsPoly_agree_on_card_ge hd1 S hScard fun α hα => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hα
    have hmem : nwVar i ((nwEnum k hk).symm (evalCoeffsPoly c₁ (nwEnum k hk i))) ∈
        nwRestVars k hk d c₂ := by
      rw [← heq]
      exact Finset.mem_image_of_mem _ hi
    simp only [nwRestVars, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      nwVar_inj] at hmem
    obtain ⟨i', _, rfl, he⟩ := hmem
    exact (nwEnum k hk).symm.injective he.symm
  have hsub : (Finset.univ : Finset (Fin d → GaloisField 2 k)).image (nwRestVars k hk d) ⊆
      nwDownwardSet k hk d := by
    intro T hT
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hT
    simp only [nwDownwardSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨c, Finset.Subset.refl _⟩
  calc (2 ^ k) ^ d
      = Fintype.card (Fin d → GaloisField 2 k) := by simp [galoisField2_card hk]
    _ = ((Finset.univ : Finset (Fin d → GaloisField 2 k)).image (nwRestVars k hk d)).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (nwDownwardSet k hk d).card := Finset.card_le_card hsub

/-- Every monomial `T ∈ nwDownwardSet k hk d` (`1 ≤ d`, `d ≤ 2 ^ k`) lies in
`pdSpaceLe F (2 ^ k) (nwPoly2k F k hk d)`. -/
theorem nwDownwardSet_mem_pdSpaceLe (F : Type) [Field F] (k : Nat) (hk : 1 ≤ k)
    {d : Nat} (hd1 : 1 ≤ d) (hdn : d ≤ 2 ^ k) :
    ∀ T ∈ nwDownwardSet k hk d, monoPoly F T ∈ pdSpaceLe F (2 ^ k) (nwPoly2k F k hk d) := by
  classical
  intro T hT
  simp only [nwDownwardSet, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  obtain ⟨c, hTsub⟩ := hT
  let D := nwFirstVars k hk d c ∪ (nwRestVars k hk d c \ T)
  obtain ⟨hdisj, hunion⟩ := nwFirstVars_disjoint_restVars k hk d c
  have hDsub : D ⊆ nwAllVars k hk c := by
    rw [← hunion]
    exact Finset.union_subset_union_right Finset.sdiff_subset
  have hDcard : D.card ≤ 2 ^ k := by
    calc D.card ≤ (nwAllVars k hk c).card := Finset.card_le_card hDsub
      _ ≤ (Finset.univ : Finset (Fin (2 ^ k))).card := Finset.card_image_le
      _ = 2 ^ k := by simp
  have hderiv : subsetPDeriv D (nwPoly2k F k hk d) = monoPoly F T := by
    unfold nwPoly2k
    rw [subsetPDeriv_sum, Finset.sum_eq_single c]
    · rw [subsetPDeriv_monoPoly, ite_eq_left hDsub]
      congr 1
      ext v
      simp only [Finset.mem_sdiff, D, Finset.mem_union]
      rw [← hunion, Finset.mem_union]
      constructor
      · rintro ⟨hv_all, hv_notD⟩
        rcases hv_all with hv1 | hv2
        · exact absurd (Or.inl hv1) hv_notD
        · by_contra hvT
          exact hv_notD (Or.inr ⟨hv2, hvT⟩)
      · intro hvT
        have hv2 : v ∈ nwRestVars k hk d c := hTsub hvT
        refine ⟨Or.inr hv2, fun hmem => ?_⟩
        rcases hmem with hv1 | hvS
        · exact (Finset.disjoint_left.mp hdisj hv1) hv2
        · exact hvS.2 hvT
    · intro c' _ hne
      rw [subsetPDeriv_monoPoly]
      refine ite_eq_right fun hsub => ?_
      have hfirst : nwFirstVars k hk d c ⊆ nwAllVars k hk c' :=
        Finset.Subset.trans Finset.subset_union_left hsub
      let S := (Finset.univ.filter fun i : Fin (2 ^ k) => i.1 < d).image (nwEnum k hk)
      have hScard : S.card = d := by
        rw [Finset.card_image_of_injective _ (nwEnum k hk).injective]
        let A := Finset.univ.filter fun i : Fin (2 ^ k) => i.1 < d
        let e : Fin d ≃ A :=
          { toFun := fun i => ⟨⟨i.1, lt_of_lt_of_le i.isLt hdn⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
            invFun := fun i => ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
            left_inv := fun i => Fin.ext rfl
            right_inv := fun i => Subtype.ext (Fin.ext rfl) }
        rw [← Fintype.card_coe A]
        exact (Fintype.card_congr e.symm).trans (Fintype.card_fin d)
      have hc_eq : c = c' := by
        refine eq_of_evalCoeffsPoly_agree_on_card_ge hd1 S (le_of_eq hScard.symm) fun α hα => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hα
        have hm : nwVar i ((nwEnum k hk).symm (evalCoeffsPoly c (nwEnum k hk i))) ∈
            nwAllVars k hk c' :=
          hfirst (Finset.mem_image_of_mem _ hi)
        simp only [nwAllVars, Finset.mem_image, Finset.mem_univ, true_and, nwVar_inj] at hm
        obtain ⟨i', rfl, he⟩ := hm
        exact (nwEnum k hk).symm.injective he.symm
      exact absurd hc_eq.symm hne
    · intro hm; exact absurd (Finset.mem_univ c) hm
  rw [← hderiv]
  exact subsetPDeriv_mem_pdSpaceLe hDcard (nwPoly2k F k hk d)

/-- **CM14 Theorem 3 (`cm14_nw_depth3_lb`):**
Over any fixed finite field `F` (`q := Fintype.card F ≥ 2`), for dyadic `n = 2 ^ k ≥ 2 ^ cm14L0 q`,
every unrestricted `Depth3SPS` (`ΣΠΣ`) circuit `C` over `F` computing `nwPoly2k F k hk (n / 4)` has
top fan-in `2 ^ ((n * Nat.log 2 n) / cm14DeltaDenom q) < C.size`. -/
theorem cm14_nw_depth3_lb (F : Type) [Field F] [Fintype F] {k : Nat} (hk : 1 ≤ k)
    (hn : 2 ^ cm14L0 (Fintype.card F) ≤ 2 ^ k) (C : Depth3SPS F (2 ^ k * 2 ^ k))
    (hC : C.toMvPoly = nwPoly2k F k hk (2 ^ k / 4)) :
    2 ^ ((2 ^ k * Nat.log 2 (2 ^ k)) / cm14DeltaDenom (Fintype.card F)) < C.size := by
  let q := Fintype.card F
  let K := cm14K q
  let n := 2 ^ k
  have hq : 2 ≤ q := two_le_card_finiteField F
  have hK : 1 ≤ K := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hqK : q ≤ 2 ^ K := Nat.le_pow_clog (by decide : 1 < 2) q
  have hN1 : 1 ≤ n * n :=
    Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have hk_ge : cm14L0 q ≤ k := by
    rwa [Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hn
  have hn_ge8 : 8 ≤ n := by
    have h640 : 640 ≤ k := by
      have : 640 ≤ 320 * q * K := by
        calc 640 = 320 * 2 * 1 := by decide
          _ ≤ 320 * q * K := Nat.mul_le_mul (Nat.mul_le_mul_left 320 hq) hK
      exact this.trans hk_ge
    exact (by decide : 8 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right (by decide) (by omega : 10 ≤ k))
  have hd1 : 1 ≤ n / 4 := by omega
  have hd2 : 2 * (n / 4) ≤ n := by omega
  have hdn : n / 4 ≤ n := by omega
  by_contra hle
  push Not at hle
  have hdim := cm14_downwardClosed_depth3_dim_le F hN1 hn (nwDownwardSet_downwardClosed k hk (n / 4))
    C hle fun S hS => by
      rw [hC]
      exact nwDownwardSet_mem_pdSpaceLe F k hk hd1 hdn S hS
  have hcard := nwDownwardSet_card_ge k hk hd1 hd2
  have hcomb : n ^ (n / 4) ≤ (n * n) * q * C.size * q ^ cm14R0 q n := hcard.trans hdim
  have hl_eq : Nat.log 2 n = k := Nat.log_pow (by decide : 1 < 2) k
  have hk_pos : 0 < k := hk
  have hd : (n * Nat.log 2 n) / 8 < (n / 4) * Nat.log 2 n := by
    rw [hl_eq]
    have h8 : n < 8 * (n / 4) := by omega
    have h8k : n * k < (8 * (n / 4)) * k := Nat.mul_lt_mul_of_pos_right h8 hk_pos
    have hmul : (n * k) / 8 * 8 ≤ n * k := Nat.div_mul_le_self _ 8
    have hlt8 : (n * k) / 8 * 8 < ((n / 4) * k) * 8 := by
      calc (n * k) / 8 * 8 ≤ n * k := hmul
        _ < (8 * (n / 4)) * k := h8k
        _ = ((n / 4) * k) * 8 := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt8
  have hhl : 320 * q * K ≤ Nat.log 2 n := by
    rw [hl_eq]
    exact hk_ge
  exact cm14_size_lower_bound_arith hq hK hqK hhl
    (by rw [hl_eq])
    (by rw [hl_eq]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n |>.trans_eq (by rw [hl_eq]))
    (by calc n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
      _ = n ^ 3 := by ring)
    hle hd hcomb

/-! ### Global `0`-Padded `nwFamily` and `InVNP` via `AlgBuilder` XOR Circuits -/

/-- Global `0`-padded `NW` witness variable count: `Nat.log 2 n * (n / 4)` when `n = 2 ^ k ≥ 4`,
and `0` otherwise. -/
def nwWitnessVars (n : Nat) : Nat :=
  if 2 ≤ Nat.log 2 n ∧ 2 ^ Nat.log 2 n = n then Nat.log 2 n * (n / 4) else 0

/-- Polynomial upper bound `nwWitnessVars n ≤ 1 * (n + 2) ^ 2`. -/
theorem nwWitnessVars_poly_bounded : IsPolyBounded nwWitnessVars := by
  refine ⟨1, 2, fun n => ?_⟩
  dsimp only [nwWitnessVars]
  split_ifs with h
  · have hlog : Nat.log 2 n ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact Nat.le_trans (Nat.log_lt_self 2 hn.ne' |>.le) le_rfl
    have hd : n / 4 ≤ n := Nat.div_le_self n 4
    have hmul : Nat.log 2 n * (n / 4) ≤ n * n := Nat.mul_le_mul hlog hd
    have hsq : 1 * (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    omega
  · simp

/-- Flat witness index `t * k + b` in `Fin (k * d)`. -/
def nwWitnessIdx {k d : Nat} (t : Fin d) (b : Fin k) : Fin (k * d) :=
  ⟨t.1 * k + b.1, by
    have ht : t.1 + 1 ≤ d := t.isLt
    have hb : b.1 < k := b.isLt
    nlinarith⟩

/-- Slot coordinate `u.1 / k` in `Fin d`. -/
def nwWitnessSlot {k d : Nat} (_hk : 1 ≤ k) (u : Fin (k * d)) : Fin d :=
  ⟨u.1 / k, Nat.div_lt_of_lt_mul u.isLt⟩

/-- Bit coordinate `u.1 % k` in `Fin k`. -/
def nwWitnessBit {k d : Nat} (hk : 1 ≤ k) (u : Fin (k * d)) : Fin k :=
  ⟨u.1 % k, Nat.mod_lt _ hk⟩

private theorem nwWitnessSlot_idx {k d : Nat} (hk : 1 ≤ k) (t : Fin d) (b : Fin k) :
    nwWitnessSlot hk (nwWitnessIdx t b) = t := by
  apply Fin.ext
  change (t.1 * k + b.1) / k = t.1
  rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt b.isLt, Nat.add_zero]

private theorem nwWitnessBit_idx {k d : Nat} (hk : 1 ≤ k) (t : Fin d) (b : Fin k) :
    nwWitnessBit hk (nwWitnessIdx t b) = b := by
  apply Fin.ext
  change (t.1 * k + b.1) % k = b.1
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt]

private theorem nwWitnessIdx_slot_bit {k d : Nat} (hk : 1 ≤ k) (u : Fin (k * d)) :
    nwWitnessIdx (nwWitnessSlot hk u) (nwWitnessBit hk u) = u := by
  apply Fin.ext
  change (u.1 / k) * k + u.1 % k = u.1
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Bijection between Boolean witness assignments `Fin (k * d) → Bool` and degree-`< d`
polynomial coefficient tuples `Fin d → GaloisField 2 k`. -/
noncomputable def nwBoolEquiv (k d : Nat) (hk : 1 ≤ k) :
    (Fin (k * d) → Bool) ≃ (Fin d → GaloisField 2 k) where
  toFun e t := (nwCoord k hk).symm (fun b => if e (nwWitnessIdx t b) then 1 else 0)
  invFun c u := decide ((nwCoord k hk (c (nwWitnessSlot hk u))) (nwWitnessBit hk u) = 1)
  left_inv e := by
    funext u
    dsimp only
    rw [(nwCoord k hk).apply_symm_apply]
    rw [nwWitnessIdx_slot_bit hk u]
    cases e u <;> decide
  right_inv c := by
    funext t
    dsimp only
    apply (nwCoord k hk).injective
    rw [(nwCoord k hk).apply_symm_apply]
    funext b
    simp only [nwWitnessSlot_idx, nwWitnessBit_idx]
    have hz01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
      intro z
      have hv : z.val < 2 := ZMod.val_lt z
      rcases (by omega : z.val = 0 ∨ z.val = 1) with h | h
      · exact Or.inl (ZMod.val_injective 2 (by rw [h]; decide))
      · exact Or.inr (ZMod.val_injective 2 (by rw [h]; decide))
    rcases hz01 ((nwCoord k hk (c t)) b) with hz0 | hz1
    · rw [decide_eq_false (by rw [hz0]; decide), hz0]; simp
    · rw [decide_eq_true hz1, hz1]; simp

-- Completeness and duplicate-freeness of `IdealProofSystem.allAssignments w`.
private theorem allAssignments_mem_and_nodup :
    ∀ w : Nat, (∀ e : Fin w → Bool, e ∈ allAssignments w) ∧ (allAssignments w).Nodup
  | 0 => by
      refine ⟨fun e => ?_, List.nodup_singleton _⟩
      have he : e = fun i : Fin 0 => i.elim0 := by funext i; exact i.elim0
      rw [he]; simp [allAssignments]
  | w + 1 => by
      obtain ⟨hmem, hnd⟩ := allAssignments_mem_and_nodup w
      have hinj : ∀ b : Bool,
          Function.Injective (consAssign b : (Fin w → Bool) → (Fin (w + 1) → Bool)) := by
        intro b e₁ e₂ heq
        funext i
        exact congrFun heq i.succ
      constructor
      · intro e
        have he_eq : e = consAssign (e 0) (fun i => e i.succ) := by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        rw [he_eq]
        dsimp only [allAssignments]
        cases e 0
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hmem _, rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hmem _, rfl⟩)
      · dsimp only [allAssignments]
        rw [List.nodup_append]
        refine ⟨hnd.map (hinj false), hnd.map (hinj true), ?_⟩
        intro a haF b hbT hab
        obtain ⟨e₁, _, rfl⟩ := List.mem_map.mp haF
        obtain ⟨e₂, _, rfl⟩ := List.mem_map.mp hbT
        have h0 := congrFun hab 0
        simp [consAssign] at h0

private theorem list_map_sum_eq_finset_sum {α S : Type*} [DecidableEq α] [AddCommMonoid S] :
    ∀ (l : List α), l.Nodup → (g : α → S) → (l.map g).sum = ∑ x ∈ l.toFinset, g x
  | [], _, _ => by simp
  | a :: tl, hnd, g => by
      obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.sum_cons, list_map_sum_eq_finset_sum tl htl g,
        List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr ha)]

-- Converting a finite-sum over `allAssignments (k * d)` to a `Finset.sum` over
-- `Fin d → GaloisField 2 k` via `nwBoolEquiv`.
private theorem sum_allAssignments_eq_finset_sum_coeffs {S : Type} [AddCommMonoid S]
    (k d : Nat) (hk : 1 ≤ k) (f : (Fin d → GaloisField 2 k) → S) :
    ((allAssignments (k * d)).map fun e => f (nwBoolEquiv k d hk e)).sum =
      ∑ c : Fin d → GaloisField 2 k, f c := by
  classical
  obtain ⟨hmem, hnd⟩ := allAssignments_mem_and_nodup (k * d)
  rw [list_map_sum_eq_finset_sum _ hnd]
  have huniv : (allAssignments (k * d)).toFinset = Finset.univ := by
    ext e; simp [hmem e]
  rw [huniv]
  exact Fintype.sum_equiv (nwBoolEquiv k d hk) _ f fun _ => rfl

-- `ZMod 2`-linear bit functional extracting the `b`-th coordinate of `evalCoeffsPoly c (enum i)`
-- from the `k * d` Boolean witness bits `y : Fin (k * d) → ZMod 2`.
private noncomputable def nwBitFunctional (k : Nat) (hk : 1 ≤ k) (d : Nat)
    (i : Fin (2 ^ k)) (b : Fin k) : (Fin (k * d) → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun y :=
    (nwCoord k hk (evalCoeffsPoly
      (fun t => (nwCoord k hk).symm (fun b' => y (nwWitnessIdx t b')))
      (nwEnum k hk i))) b
  map_add' y₁ y₂ := by
    have hsum : (fun t : Fin d => (nwCoord k hk).symm (fun b' => (y₁ + y₂) (nwWitnessIdx t b'))) =
        fun t => (nwCoord k hk).symm (fun b' => y₁ (nwWitnessIdx t b')) +
          (nwCoord k hk).symm (fun b' => y₂ (nwWitnessIdx t b')) := by
      funext t
      exact (nwCoord k hk).symm.map_add _ _
    have hev : evalCoeffsPoly
        (fun t : Fin d => (nwCoord k hk).symm (fun b' => y₁ (nwWitnessIdx t b')) +
          (nwCoord k hk).symm (fun b' => y₂ (nwWitnessIdx t b'))) (nwEnum k hk i) =
        evalCoeffsPoly (fun t => (nwCoord k hk).symm (fun b' => y₁ (nwWitnessIdx t b')))
          (nwEnum k hk i) +
        evalCoeffsPoly (fun t => (nwCoord k hk).symm (fun b' => y₂ (nwWitnessIdx t b')))
          (nwEnum k hk i) := by
      simp only [evalCoeffsPoly, add_mul, Finset.sum_add_distrib]
    rw [hsum, hev, map_add]
    rfl
  map_smul' r y := by
    have hsm : (fun t : Fin d => (nwCoord k hk).symm (fun b' => (r • y) (nwWitnessIdx t b'))) =
        fun t => r • (nwCoord k hk).symm (fun b' => y (nwWitnessIdx t b')) := by
      funext t
      exact (nwCoord k hk).symm.map_smul r _
    have hev : evalCoeffsPoly
        (fun t : Fin d => r • (nwCoord k hk).symm (fun b' => y (nwWitnessIdx t b')))
          (nwEnum k hk i) =
        r • evalCoeffsPoly (fun t => (nwCoord k hk).symm (fun b' => y (nwWitnessIdx t b')))
          (nwEnum k hk i) := by
      simp only [evalCoeffsPoly, Algebra.smul_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsm, hev, map_smul]
    rfl

-- Subset of witness bit indices `u : Fin (k * d)` whose XOR equals `nwBitFunctional i b`.
private noncomputable def nwXorMask (k : Nat) (hk : 1 ≤ k) (d : Nat)
    (i : Fin (2 ^ k)) (b : Fin k) : Finset (Fin (k * d)) := by
  classical
  exact Finset.univ.filter fun u => nwBitFunctional k hk d i b (Pi.single u 1) = 1

-- Witness bit parity expansion over `ZMod 2`: `nwBitFunctional` equals the XOR parity
-- of `e` over `(nwXorMask k hk d i b).toList`.
private theorem nwBitFunctional_eq_xor_foldr (k : Nat) (hk : 1 ≤ k) (d : Nat)
    (i : Fin (2 ^ k)) (b : Fin k) (e : Fin (k * d) → Bool) :
    (nwCoord k hk (evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i))) b =
      if ((nwXorMask k hk d i b).toList.map e).foldr xor false then (1 : ZMod 2) else 0 := by
  classical
  let y : Fin (k * d) → ZMod 2 := fun u => if e u then 1 else 0
  have hy_eq : y = ∑ u : Fin (k * d), y u • Pi.single u (1 : ZMod 2) := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv; simp [Ne.symm huv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have h1 : (nwCoord k hk (evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i))) b =
      nwBitFunctional k hk d i b y := rfl
  rw [h1]
  conv_lhs => rw [hy_eq]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  have hmask : (∑ u : Fin (k * d), y u * nwBitFunctional k hk d i b (Pi.single u 1)) =
      ∑ u ∈ nwXorMask k hk d i b, y u := by
    have hite : (∑ u : Fin (k * d), y u * nwBitFunctional k hk d i b (Pi.single u 1)) =
        ∑ u : Fin (k * d), if u ∈ nwXorMask k hk d i b then y u else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [nwXorMask, Finset.mem_filter, Finset.mem_univ, true_and]
      have hz : nwBitFunctional k hk d i b (Pi.single u 1) = 0 ∨
          nwBitFunctional k hk d i b (Pi.single u 1) = 1 := by
        have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
          rintro ⟨m, hm⟩
          interval_cases m
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact h01 _
      rcases hz with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum := list_map_sum_eq_finset_sum (nwXorMask k hk d i b).toList (Finset.nodup_toList _) y
  rw [Finset.toList_toFinset] at hsum
  rw [hmask, ← hsum]
  have hxor_list : ∀ l : List (Fin (k * d)),
      (l.map y).sum = if (l.map e).foldr xor false then (1 : ZMod 2) else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.foldr_cons, ih, y]
        cases e a <;> cases (tl.map e).foldr xor false <;> decide
  exact hxor_list (nwXorMask k hk d i b).toList

-- Emit XOR gate `w₁ + w₂ - 2 * w₁ * w₂` in `6` gates on `AlgBuilder`.
private def emitXor {R : Type} [CommRing R] {M : Nat} (b : AlgBuilder R M) (w₁ w₂ : Nat) :
    AlgBuilder R M × Nat :=
  let s1 := b.emitAdd w₁ w₂
  let s2 := s1.1.emitConst 2
  let s3 := s2.1.emitMul s2.2 w₁
  let s4 := s3.1.emitMul s3.2 w₂
  s4.1.emitSub s1.2 s4.2

private theorem emitXor_spec {R S : Type} [CommRing R] [CommRing S] {M : Nat}
    {b : AlgBuilder R M} (hs : b.Seeded) {w₁ w₂ : Nat}
    (hw₁ : w₁ < b.gates.length) (hw₂ : w₂ < b.gates.length)
    (ι : R →+* S) (x : Fin M → S) :
    let res := emitXor b w₁ w₂
    b.IsPrefix res.1 ∧
    res.1.gates.length = b.gates.length + 6 ∧
    res.2 < res.1.gates.length ∧
    res.1.evalWire ι x res.2 =
      b.evalWire ι x w₁ + b.evalWire ι x w₂ - 2 * (b.evalWire ι x w₁ * b.evalWire ι x w₂) ∧
    res.1.wireDeg res.2 ≤ b.wireDeg w₁ + b.wireDeg w₂ := by
  dsimp only [emitXor]
  have h1 := b.emitAdd_spec w₁ w₂ ι x
  let r1 := b.emitAdd w₁ w₂
  have h2 := r1.1.emitConst_spec (2 : R) ι x
  let r2 := r1.1.emitConst 2
  have h3 := r2.1.emitMul_spec r2.2 w₁ ι x
  let r3 := r2.1.emitMul r2.2 w₁
  have h4 := r3.1.emitMul_spec r3.2 w₂ ι x
  let r4 := r3.1.emitMul r3.2 w₂
  have hs4 : r4.1.Seeded := hs.mono (h1.1.trans (h2.1.trans (h3.1.trans h4.1)))
  have hr1_lt : r1.2 < r4.1.gates.length :=
    lt_of_lt_of_le h1.2.2.1 (h2.1.trans (h3.1.trans h4.1)).length_le
  have h5 := AlgBuilder.emitSub_spec hs4 hr1_lt r4.2 ι x
  have hp13 : b.IsPrefix r3.1 := h1.1.trans (h2.1.trans h3.1)
  have hp14 : b.IsPrefix r4.1 := hp13.trans h4.1
  have hp24 : r1.1.IsPrefix r4.1 := h2.1.trans (h3.1.trans h4.1)
  refine ⟨hp14.trans h5.1, ?_, h5.2.2.1, ?_, ?_⟩
  · change (r4.1.emitSub r1.2 r4.2).1.gates.length = b.gates.length + 6
    rw [h5.2.1, h4.2.1, h3.2.1, h2.2.1, h1.2.1]
  · change (r4.1.emitSub r1.2 r4.2).1.evalWire ι x (r4.1.emitSub r1.2 r4.2).2 = _
    rw [h5.2.2.2.1, hp24.evalWire_eq h1.2.2.1, h1.2.2.2.1, h4.2.2.2.1,
      h3.2.2.2.1, h2.2.2.2.1, (h1.1.trans h2.1).evalWire_eq hw₁,
      hp13.evalWire_eq hw₂, map_ofNat, mul_assoc]
  · change (r4.1.emitSub r1.2 r4.2).1.wireDeg (r4.1.emitSub r1.2 r4.2).2 ≤ _
    rw [h5.2.2.2.2, hp24.wireDeg_eq h1.2.2.1, h1.2.2.2.2, h4.2.2.2.2,
      h3.2.2.2.2, h2.2.2.2.2, Nat.zero_add, (h1.1.trans h2.1).wireDeg_eq hw₁,
      hp13.wireDeg_eq hw₂]
    omega

-- Emit the iterated XOR over a list of Boolean-valued wires on `AlgBuilder`.
private def emitXorList {R : Type} [CommRing R] {M : Nat} (b : AlgBuilder R M) :
    List Nat → AlgBuilder R M × Nat
  | [] => (b, 0)
  | [w] => (b, w)
  | w :: w' :: ws =>
      let s1 := emitXorList b (w' :: ws)
      emitXor s1.1 w s1.2

private theorem emitXorList_spec {R S : Type} [CommRing R] [CommRing S] {M : Nat}
    (ι : R →+* S) (x : Fin M → S) (f : Nat → Bool) :
    ∀ (ws : List Nat) (b : AlgBuilder R M),
      b.Seeded →
      (∀ w ∈ ws, w < b.gates.length ∧ b.evalWire ι x w = (if f w then 1 else 0) ∧
        b.wireDeg w ≤ 1) →
      let res := emitXorList b ws
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 6 * ws.length ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 = (if (ws.map f).foldr xor false then 1 else 0) ∧
      res.1.wireDeg res.2 ≤ ws.length
  | [], b, hs, _ => by
      have hb := hs.base_wires ι x
      dsimp only [emitXorList]
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp, by have := hb.1; omega, ?_, ?_⟩
      · simp [hb.2.1]
      · simp [hb.2.2.2.2.1]
  | [w], b, _, hw => by
      have h0 := hw w List.mem_cons_self
      dsimp only [emitXorList]
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp, h0.1, ?_, ?_⟩
      · simp only [List.map_singleton, List.foldr_cons, List.foldr_nil, Bool.xor_false]
        exact h0.2.1
      · simpa using h0.2.2
  | w :: w' :: ws, b, hs, hw => by
      dsimp only [emitXorList]
      have hw_tail : ∀ u ∈ w' :: ws, u < b.gates.length ∧
          b.evalWire ι x u = (if f u then 1 else 0) ∧ b.wireDeg u ≤ 1 :=
        fun u hu => hw u (List.mem_cons_of_mem w hu)
      have hs1 := emitXorList_spec ι x f (w' :: ws) b hs hw_tail
      let r1 := emitXorList b (w' :: ws)
      have hw0 := hw w List.mem_cons_self
      have hw_r1 : w < r1.1.gates.length := lt_of_lt_of_le hw0.1 hs1.1.length_le
      have hx := emitXor_spec (hs.mono hs1.1) hw_r1 hs1.2.2.1 ι x
      have hxor_id : ∀ a b : Bool,
          (if a then (1 : S) else 0) + (if b then 1 else 0) -
            2 * ((if a then 1 else 0) * (if b then 1 else 0)) =
            if xor a b then 1 else 0 := by
        intro a b
        cases a <;> cases b <;> simp
        ring
      refine ⟨hs1.1.trans hx.1, ?_, hx.2.2.1, ?_, ?_⟩
      · change (emitXor r1.1 w r1.2).1.gates.length ≤ b.gates.length + 6 * (w :: w' :: ws).length
        have hlen1 : r1.1.gates.length ≤ b.gates.length + 6 * (w' :: ws).length := hs1.2.1
        have hlen2 : (emitXor r1.1 w r1.2).1.gates.length = r1.1.gates.length + 6 := hx.2.1
        simp only [List.length_cons] at hlen1 ⊢
        omega
      · change (emitXor r1.1 w r1.2).1.evalWire ι x (emitXor r1.1 w r1.2).2 = _
        rw [hx.2.2.2.1, hs1.1.evalWire_eq hw0.1, hw0.2.1, hs1.2.2.2.1]
        exact hxor_id _ _
      · change (emitXor r1.1 w r1.2).1.wireDeg (emitXor r1.1 w r1.2).2 ≤ (w :: w' :: ws).length
        have hdeg : (emitXor r1.1 w r1.2).1.wireDeg (emitXor r1.1 w r1.2).2 ≤
            r1.1.wireDeg w + r1.1.wireDeg r1.2 := hx.2.2.2.2
        have hd1 : r1.1.wireDeg w = b.wireDeg w := hs1.1.wireDeg_eq hw0.1
        have hd2 : r1.1.wireDeg r1.2 ≤ (w' :: ws).length := hs1.2.2.2.2
        have hw0d := hw0.2.2
        simp only [List.length_cons] at hd2 ⊢
        omega

-- Emit the `(k * d)` Boolean witness variable wires starting at gate `3`.
private def emitNWWitVars {R : Type} (n k d : Nat) :
    (m : Nat) → (m ≤ k * d) → AlgBuilder R (n * n + k * d) →
      AlgBuilder R (n * n + k * d)
  | 0, _, b => b
  | m + 1, hm, b =>
      let b1 := emitNWWitVars n k d m (by omega) b
      (b1.emitVar ⟨n * n + m, by omega⟩).1

private theorem emitNWWitVars_spec {R S : Type} [CommRing R] [CommRing S] (n k d : Nat)
    (ι : R →+* S) (x : Fin (n * n + k * d) → S) :
    ∀ (m : Nat) (hm : m ≤ k * d) (b : AlgBuilder R (n * n + k * d)),
      b.Seeded →
      b.IsPrefix (emitNWWitVars n k d m hm b) ∧
      (emitNWWitVars n k d m hm b).gates.length = b.gates.length + m ∧
      ∀ (u : Nat) (hu : u < m),
        b.gates.length + u < (emitNWWitVars n k d m hm b).gates.length ∧
        (emitNWWitVars n k d m hm b).evalWire ι x (b.gates.length + u) =
          x ⟨n * n + u, by omega⟩ ∧
        (emitNWWitVars n k d m hm b).wireDeg (b.gates.length + u) = 1
  | 0, _, b, _ => ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, fun _ hu => by omega⟩
  | m + 1, hm, b, hs => by
      have h1 := emitNWWitVars_spec n k d ι x m (by omega) b hs
      let b1 := emitNWWitVars n k d m (by omega) b
      have hv := b1.emitVar_spec ⟨n * n + m, by omega⟩ ι x
      refine ⟨h1.1.trans hv.1,
        by dsimp only [emitNWWitVars]; rw [hv.2.1, h1.2.1]; omega,
        fun u hu => ?_⟩
      dsimp only [emitNWWitVars]
      by_cases hum : u = m
      · subst hum
        have heq : b.gates.length + u = b1.gates.length := h1.2.1.symm
        have hw_eq : (b1.emitVar ⟨n * n + u, by omega⟩).2 = b1.gates.length := rfl
        rw [heq, ← hw_eq]
        exact ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩
      · have hlt : u < m := by omega
        obtain ⟨hult, huev, hudeg⟩ := h1.2.2 u hlt
        exact ⟨lt_of_lt_of_le hult hv.1.length_le,
          (hv.1.evalWire_eq hult ι x).trans huev,
          (hv.1.wireDeg_eq hult).trans hudeg⟩

-- Build `(bitWire b, negBitWire b)` pairs for row `i : Fin (2 ^ k)` over `b < m ≤ k`.
private noncomputable def buildNWRowBits {R : Type} [CommRing R] (k : Nat) (hk : 1 ≤ k) (d : Nat)
    (i : Fin (2 ^ k)) :
    (m : Nat) → (m ≤ k) → AlgBuilder R (2 ^ k * 2 ^ k + k * d) →
      AlgBuilder R (2 ^ k * 2 ^ k + k * d) × (Fin k → Nat × Nat)
  | 0, _, b => (b, fun _ => (0, 0))
  | m + 1, hm, b =>
      let bIdx : Fin k := ⟨m, hm⟩
      let s1 := buildNWRowBits k hk d i m (by omega) b
      let ws := (nwXorMask k hk d i bIdx).toList.map fun u => 3 + u.1
      let s2 := emitXorList s1.1 ws
      let s3 := s2.1.emitOneSub s2.2
      (s3.1, fun col => if col = bIdx then (s2.2, s3.2) else s1.2 col)

private theorem buildNWRowBits_spec {R S : Type} [CommRing R] [CommRing S]
    (k : Nat) (hk : 1 ≤ k) (d : Nat) (i : Fin (2 ^ k))
    (ι : R →+* S) (x : Fin (2 ^ k * 2 ^ k) → S) (e : Fin (k * d) → Bool) :
    ∀ (m : Nat) (hm : m ≤ k) (b : AlgBuilder R (2 ^ k * 2 ^ k + k * d)),
      b.Seeded →
      (∀ u : Fin (k * d), 3 + u.1 < b.gates.length ∧
        b.evalWire ι (concatBoolWitness x e) (3 + u.1) = (if e u then 1 else 0) ∧
        b.wireDeg (3 + u.1) ≤ 1) →
      let res := buildNWRowBits k hk d i m hm b
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + m * (6 * (k * d) + 2) ∧
      ∀ bIdx : Fin k, bIdx.1 < m →
        let bitVal : Bool := decide
          ((nwCoord k hk (evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i))) bIdx = 1)
        (res.2 bIdx).1 < res.1.gates.length ∧
        (res.2 bIdx).2 < res.1.gates.length ∧
        res.1.evalWire ι (concatBoolWitness x e) (res.2 bIdx).1 = (if bitVal then 1 else 0) ∧
        res.1.evalWire ι (concatBoolWitness x e) (res.2 bIdx).2 = (if bitVal then 0 else 1) ∧
        res.1.wireDeg (res.2 bIdx).1 ≤ k * d ∧
        res.1.wireDeg (res.2 bIdx).2 ≤ k * d
  | 0, _, b, _, _ => by
      dsimp only [buildNWRowBits]
      exact ⟨AlgBuilder.IsPrefix.refl b, by simp, fun _ h => by omega⟩
  | m + 1, hm, b, hs, hwit => by
      dsimp only [buildNWRowBits]
      have hs1 := buildNWRowBits_spec k hk d i ι x e m (by omega) b hs hwit
      let r1 := buildNWRowBits k hk d i m (by omega) b
      let bIdx : Fin k := ⟨m, hm⟩
      let ws := (nwXorMask k hk d i bIdx).toList.map fun u => 3 + u.1
      let f : Nat → Bool := fun w => if h : w - 3 < k * d then e ⟨w - 3, h⟩ else false
      have hws : ∀ w ∈ ws, w < r1.1.gates.length ∧
          r1.1.evalWire ι (concatBoolWitness x e) w = (if f w then 1 else 0) ∧
          r1.1.wireDeg w ≤ 1 := by
        intro w hw
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
        obtain ⟨hlt, hev, hdg⟩ := hwit u
        have hf : f (3 + u.1) = e u := by
          dsimp only [f]
          have hu_lt : (3 + u.1) - 3 < k * d := by omega
          simp only [hu_lt, ↓reduceDIte]
          congr 1
          apply Fin.ext
          change (3 + u.1) - 3 = u.1
          omega
        rw [hf]
        exact ⟨lt_of_lt_of_le hlt hs1.1.length_le,
          (hs1.1.evalWire_eq hlt ι _).trans hev,
          (hs1.1.wireDeg_eq hlt).trans_le hdg⟩
      have hs2 := emitXorList_spec ι (concatBoolWitness x e) f ws r1.1 (hs.mono hs1.1) hws
      let r2 := emitXorList r1.1 ws
      have hs3 := AlgBuilder.emitOneSub_spec (hs.mono (hs1.1.trans hs2.1)) r2.2 ι
        (concatBoolWitness x e)
      let r3 := r2.1.emitOneSub r2.2
      have hpref : b.IsPrefix r3.1 := hs1.1.trans (hs2.1.trans hs3.1)
      have hws_len : ws.length ≤ k * d := by
        dsimp only [ws]
        rw [List.length_map, Finset.length_toList]
        calc (nwXorMask k hk d i bIdx).card ≤ (Finset.univ : Finset (Fin (k * d))).card :=
              Finset.card_le_univ _
          _ = k * d := by simp
      refine ⟨hpref, ?_, fun col hcol => ?_⟩
      · have hlen3 : r3.1.gates.length = r2.1.gates.length + 2 := hs3.2.1
        have hlen2 : r2.1.gates.length ≤ r1.1.gates.length + 6 * ws.length := hs2.2.1
        have hlen1 : r1.1.gates.length ≤ b.gates.length + m * (6 * (k * d) + 2) := hs1.2.1
        rw [hlen3]
        have h1 : 6 * ws.length ≤ 6 * (k * d) := Nat.mul_le_mul_left 6 hws_len
        have hmul : (m + 1) * (6 * (k * d) + 2) = m * (6 * (k * d) + 2) + (6 * (k * d) + 2) := by
          ring
        omega
      · by_cases hc : col = bIdx
        · have hf_eq : (ws.map f).foldr xor false =
              ((nwXorMask k hk d i col).toList.map e).foldr xor false := by
            rw [hc]
            congr 1
            rw [List.map_map]
            refine List.map_congr_left fun u _ => ?_
            dsimp only [Function.comp_def, f]
            have hu_lt : (3 + u.1) - 3 < k * d := by omega
            simp only [hu_lt, ↓reduceDIte]
            congr 1; apply Fin.ext; change (3 + u.1) - 3 = u.1; omega
          have hbit : decide ((nwCoord k hk (evalCoeffsPoly (nwBoolEquiv k d hk e)
              (nwEnum k hk i))) col = 1) =
              ((nwXorMask k hk d i col).toList.map e).foldr xor false := by
            rw [nwBitFunctional_eq_xor_foldr]
            cases ((nwXorMask k hk d i col).toList.map e).foldr xor false <;> decide
          have hev2 : r3.1.evalWire ι (concatBoolWitness x e) r2.2 =
              if ((nwXorMask k hk d i col).toList.map e).foldr xor false then 1 else 0 := by
            rw [hs3.1.evalWire_eq hs2.2.2.1, hs2.2.2.2.1, hf_eq]
          have hev3 : r3.1.evalWire ι (concatBoolWitness x e) r3.2 =
              if ((nwXorMask k hk d i col).toList.map e).foldr xor false then 0 else 1 := by
            rw [hs3.2.2.2.1, hs2.2.2.2.1, hf_eq]
            cases ((nwXorMask k hk d i col).toList.map e).foldr xor false <;> simp
          have hdeg2 : r3.1.wireDeg r2.2 ≤ k * d := by
            rw [hs3.1.wireDeg_eq hs2.2.2.1]
            exact hs2.2.2.2.2.trans hws_len
          have hdeg3 : r3.1.wireDeg r3.2 ≤ k * d := by
            rw [hs3.2.2.2.2]
            exact hs2.2.2.2.2.trans hws_len
          rw [ite_eq_left hc, hbit]
          exact ⟨lt_of_lt_of_le hs2.2.2.1 hs3.1.length_le, hs3.2.2.1, hev2, hev3, hdeg2, hdeg3⟩
        · have hlt : col.1 < m := by
            have : col.1 ≠ m := fun h => hc (Fin.ext h)
            omega
          obtain ⟨h1, h2, hev1, hev2, hd1, hd2⟩ := hs1.2.2 col hlt
          rw [ite_eq_right hc]
          have hp23 : r1.1.IsPrefix r3.1 := hs2.1.trans hs3.1
          exact ⟨lt_of_lt_of_le h1 hp23.length_le, lt_of_lt_of_le h2 hp23.length_le,
            (hp23.evalWire_eq h1 ι _).trans hev1, (hp23.evalWire_eq h2 ι _).trans hev2,
            (hp23.wireDeg_eq h1).trans_le hd1, (hp23.wireDeg_eq h2).trans_le hd2⟩

-- Build column-matching indicator-times-variable wires for row `i` across `j < c ≤ 2 ^ k`.
private noncomputable def buildNWColTerms {R : Type} [CommRing R] (k : Nat) (hk : 1 ≤ k) (d : Nat)
    (i : Fin (2 ^ k)) (bitWires : Fin k → Nat × Nat) :
    (c : Nat) → (c ≤ 2 ^ k) → AlgBuilder R (2 ^ k * 2 ^ k + k * d) →
      AlgBuilder R (2 ^ k * 2 ^ k + k * d) × List Nat
  | 0, _, b => (b, [])
  | c + 1, hc, b =>
      let j : Fin (2 ^ k) := ⟨c, hc⟩
      let s1 := buildNWColTerms k hk d i bitWires c (by omega) b
      let target := nwCoord k hk (nwEnum k hk j)
      let bitList := (List.finRange k).map fun bIdx =>
        if target bIdx = 1 then (bitWires bIdx).1 else (bitWires bIdx).2
      let s2 := s1.1.emitProd bitList
      let s3 := s2.1.emitVar ⟨(nwVar i j).1, by omega⟩
      let s4 := s3.1.emitMul s2.2 s3.2
      (s4.1, s4.2 :: s1.2)

-- Specification of `buildNWColTerms`: computes the sum over `j < c` of
-- `𝟙[eval(c, enum i) = enum j] · x_{i, j}`.
private theorem buildNWColTerms_eval_spec {R S : Type} [CommRing R] [CommRing S]
    (k : Nat) (hk : 1 ≤ k) (d : Nat) (i : Fin (2 ^ k)) (bitWires : Fin k → Nat × Nat)
    (ι : R →+* S) (x : Fin (2 ^ k * 2 ^ k) → S) (e : Fin (k * d) → Bool) :
    ∀ (c : Nat) (hc : c ≤ 2 ^ k) (b : AlgBuilder R (2 ^ k * 2 ^ k + k * d)),
      b.Seeded →
      (∀ bIdx : Fin k,
        let bitVal : Bool := decide
          ((nwCoord k hk (evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i))) bIdx = 1)
        (bitWires bIdx).1 < b.gates.length ∧ (bitWires bIdx).2 < b.gates.length ∧
        b.evalWire ι (concatBoolWitness x e) (bitWires bIdx).1 = (if bitVal then 1 else 0) ∧
        b.evalWire ι (concatBoolWitness x e) (bitWires bIdx).2 = (if bitVal then 0 else 1) ∧
        b.wireDeg (bitWires bIdx).1 ≤ k * d ∧ b.wireDeg (bitWires bIdx).2 ≤ k * d) →
      let res := buildNWColTerms k hk d i bitWires c hc b
      b.IsPrefix res.1 ∧
      res.1.gates.length = b.gates.length + c * (k + 2) ∧
      res.2.length = c ∧
      (∀ w ∈ res.2, w < res.1.gates.length ∧ res.1.wireDeg w ≤ k * (k * d) + 1) ∧
      (res.2.map (res.1.evalWire ι (concatBoolWitness x e))).sum =
        ∑ t : Fin c,
          if evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i) =
              nwEnum k hk ⟨t.1, by omega⟩ then
            x (nwVar i ⟨t.1, by omega⟩)
          else 0
  | 0, _, b, _, _ => by
      dsimp only [buildNWColTerms]
      exact ⟨AlgBuilder.IsPrefix.refl b, by simp, rfl, fun _ h => by simp at h, by simp⟩
  | c + 1, hc, b, hs, hbits => by
      dsimp only [buildNWColTerms]
      have hs1 := buildNWColTerms_eval_spec k hk d i bitWires ι x e c (by omega) b hs hbits
      let r1 := buildNWColTerms k hk d i bitWires c (by omega) b
      let j : Fin (2 ^ k) := ⟨c, hc⟩
      let target := nwCoord k hk (nwEnum k hk j)
      let bitList := (List.finRange k).map fun bIdx =>
        if target bIdx = 1 then (bitWires bIdx).1 else (bitWires bIdx).2
      have hbl_mem : ∀ w ∈ bitList, w < r1.1.gates.length := by
        intro w hw
        obtain ⟨bIdx, _, rfl⟩ := List.mem_map.mp hw
        split_ifs
        · exact lt_of_lt_of_le (hbits bIdx).1 hs1.1.length_le
        · exact lt_of_lt_of_le (hbits bIdx).2.1 hs1.1.length_le
      have hs2 := AlgBuilder.emitProd_spec bitList (hs.mono hs1.1) hbl_mem ι
        (concatBoolWitness x e)
      let r2 := r1.1.emitProd bitList
      have hs3 := r2.1.emitVar_spec ⟨(nwVar i j).1, by omega⟩ ι (concatBoolWitness x e)
      let r3 := r2.1.emitVar ⟨(nwVar i j).1, by omega⟩
      have hs4 := r3.1.emitMul_spec r2.2 r3.2 ι (concatBoolWitness x e)
      let r4 := r3.1.emitMul r2.2 r3.2
      have hp14 : r1.1.IsPrefix r4.1 := hs2.1.trans (hs3.1.trans hs4.1)
      have hlen : r4.1.gates.length = b.gates.length + (c + 1) * (k + 2) := by
        have hbl_len : bitList.length = k := by simp [bitList]
        rw [hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1, hbl_len]
        ring
      have hr2_lt4 : r2.2 < r4.1.gates.length :=
        lt_of_lt_of_le hs2.2.2.1 (hs3.1.trans hs4.1).length_le
      have hdeg_r2 : r2.1.wireDeg r2.2 ≤ k * (k * d) := by
        have hbl_len : bitList.length = k := by simp [bitList]
        calc r2.1.wireDeg r2.2 ≤ bitList.length * (k * d) := by
              refine hs2.2.2.2.2 (k * d) fun w hw => ?_
              obtain ⟨bIdx, _, rfl⟩ := List.mem_map.mp hw
              split_ifs
              · exact (hs1.1.wireDeg_eq (hbits bIdx).1).trans_le (hbits bIdx).2.2.2.2.1
              · exact (hs1.1.wireDeg_eq (hbits bIdx).2.1).trans_le (hbits bIdx).2.2.2.2.2
          _ = k * (k * d) := by rw [hbl_len]
      have hdeg_r4 : r4.1.wireDeg r4.2 ≤ k * (k * d) + 1 := by
        rw [hs4.2.2.2.2, hs3.1.wireDeg_eq hs2.2.2.1, hs3.2.2.2.2]
        exact Nat.add_le_add_right hdeg_r2 1
      have hw_mem : ∀ w ∈ r4.2 :: r1.2,
          w < r4.1.gates.length ∧ r4.1.wireDeg w ≤ k * (k * d) + 1 := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hwt
        · exact ⟨hs4.2.2.1, hdeg_r4⟩
        · obtain ⟨hwlt, hwdg⟩ := hs1.2.2.2.1 w hwt
          exact ⟨lt_of_lt_of_le hwlt hp14.length_le, (hp14.wireDeg_eq hwlt).trans_le hwdg⟩
      have hind : r2.1.evalWire ι (concatBoolWitness x e) r2.2 =
          if evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i) = nwEnum k hk j then 1 else 0 := by
        rw [hs2.2.2.2.1]
        let evVec := nwCoord k hk (evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i))
        have hbit_map : bitList.map (r1.1.evalWire ι (concatBoolWitness x e)) =
            (List.finRange k).map fun bIdx : Fin k =>
              if evVec bIdx = target bIdx then (1 : S) else 0 := by
          dsimp only [bitList]
          rw [List.map_map]
          refine List.map_congr_left fun bIdx _ => ?_
          dsimp only [Function.comp_def]
          have hb1 := (hs1.1.evalWire_eq (hbits bIdx).1 ι _).trans (hbits bIdx).2.2.1
          have hb2 := (hs1.1.evalWire_eq (hbits bIdx).2.1 ι _).trans (hbits bIdx).2.2.2.1
          have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
            rintro ⟨m, hm⟩
            interval_cases m
            · exact Or.inl rfl
            · exact Or.inr rfl
          have h01_ne : (0 : ZMod 2) ≠ 1 := by decide
          have h10_ne : (1 : ZMod 2) ≠ 0 := by decide
          by_cases ht : target bIdx = 1
          · rw [ite_eq_left ht, hb1, ht]
            rcases hz2 (evVec bIdx) with h0 | h1
            · have hne : evVec bIdx ≠ 1 := by rw [h0]; exact h01_ne
              rw [decide_eq_false hne, ite_eq_right (by decide : ¬ (false = true)), ite_eq_right hne]
            · rw [decide_eq_true h1, ite_eq_left rfl, ite_eq_left h1]
          · rw [ite_eq_right ht, hb2]
            have ht0 : target bIdx = 0 := (hz2 (target bIdx)).resolve_right ht
            rw [ht0]
            rcases hz2 (evVec bIdx) with h0 | h1
            · have hne : evVec bIdx ≠ 1 := by rw [h0]; exact h01_ne
              rw [decide_eq_false hne, ite_eq_right (by decide : ¬ (false = true)), ite_eq_left h0]
            · have hne : evVec bIdx ≠ 0 := by rw [h1]; exact h10_ne
              rw [decide_eq_true h1, ite_eq_left rfl, ite_eq_right hne]
        rw [hbit_map]
        by_cases heq : evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i) = nwEnum k hk j
        · rw [ite_eq_left heq]
          refine List.prod_eq_one fun s hs => ?_
          obtain ⟨bIdx, _, rfl⟩ := List.mem_map.mp hs
          have hbv : evVec bIdx = target bIdx := congrFun (congrArg (nwCoord k hk) heq) bIdx
          exact ite_eq_left hbv
        · rw [ite_eq_right heq]
          have hne_vec : ∃ bIdx : Fin k, evVec bIdx ≠ target bIdx := by
            by_contra hall
            push Not at hall
            exact heq ((nwCoord k hk).injective (funext hall))
          obtain ⟨bIdx, hbv⟩ := hne_vec
          refine List.prod_eq_zero (List.mem_map.mpr ⟨bIdx, List.mem_finRange bIdx, ?_⟩)
          exact ite_eq_right hbv
      have hvar_x : concatBoolWitness x e ⟨(nwVar i j).1, by omega⟩ = x (nwVar i j) := by
        dsimp only [concatBoolWitness]
        simp only [(nwVar i j).isLt, ↓reduceDIte]
      have hr4_eval : r4.1.evalWire ι (concatBoolWitness x e) r4.2 =
          if evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i) = nwEnum k hk j then
            x (nwVar i j)
          else 0 := by
        rw [hs4.2.2.2.1, hs3.1.evalWire_eq hs2.2.2.1, hind, hs3.2.2.2.1, hvar_x]
        split_ifs <;> simp
      have htl_eval : (r1.2.map (r4.1.evalWire ι (concatBoolWitness x e))).sum =
          (r1.2.map (r1.1.evalWire ι (concatBoolWitness x e))).sum := by
        congr 1
        refine List.map_congr_left fun w hw => ?_
        exact hp14.evalWire_eq (hs1.2.2.2.1 w hw).1 ι _
      refine ⟨hs1.1.trans hp14, hlen, by simpa using hs1.2.2.1, hw_mem, ?_⟩
      rw [List.map_cons, List.sum_cons, hr4_eval, htl_eval, hs1.2.2.2.2,
        Fin.sum_univ_castSucc, add_comm]
      rfl

-- Build row product wires for rows `0 .. r - 1` of `NW_{2^k, d}`.
private noncomputable def buildNWRows {R : Type} [CommRing R] (k : Nat) (hk : 1 ≤ k) (d : Nat) :
    (r : Nat) → (r ≤ 2 ^ k) → AlgBuilder R (2 ^ k * 2 ^ k + k * d) →
      AlgBuilder R (2 ^ k * 2 ^ k + k * d) × List Nat
  | 0, _, b => (b, [])
  | r + 1, hr, b =>
      let i : Fin (2 ^ k) := ⟨r, hr⟩
      let s0 := buildNWRows k hk d r (by omega) b
      let s1 := buildNWRowBits k hk d i k (le_refl k) s0.1
      let s2 := buildNWColTerms k hk d i s1.2 (2 ^ k) (le_refl (2 ^ k)) s1.1
      let s3 := s2.1.emitSum s2.2
      (s3.1, s3.2 :: s0.2)

private theorem buildNWRows_spec {R S : Type} [CommRing R] [CommRing S]
    (k : Nat) (hk : 1 ≤ k) (d : Nat) (ι : R →+* S) (x : Fin (2 ^ k * 2 ^ k) → S)
    (e : Fin (k * d) → Bool) :
    ∀ (r : Nat) (hr : r ≤ 2 ^ k) (b : AlgBuilder R (2 ^ k * 2 ^ k + k * d)),
      b.Seeded →
      (∀ u : Fin (k * d), 3 + u.1 < b.gates.length ∧
        b.evalWire ι (concatBoolWitness x e) (3 + u.1) = (if e u then 1 else 0) ∧
        b.wireDeg (3 + u.1) ≤ 1) →
      let res := buildNWRows k hk d r hr b
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + r * (k * (6 * (k * d) + 2) + 2 ^ k * (k + 3)) ∧
      res.2.length = r ∧
      (∀ w ∈ res.2, w < res.1.gates.length ∧ res.1.wireDeg w ≤ k * (k * d) + 1) ∧
      (res.2.map (res.1.evalWire ι (concatBoolWitness x e))).prod =
        ∏ t : Fin r,
          x (nwVar ⟨t.1, by omega⟩ ((nwEnum k hk).symm
            (evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk ⟨t.1, by omega⟩))))
  | 0, _, b, _, _ => by
      dsimp only [buildNWRows]
      exact ⟨AlgBuilder.IsPrefix.refl b, by simp, rfl, fun _ h => by simp at h, by simp⟩
  | r + 1, hr, b, hs, hwit => by
      dsimp only [buildNWRows]
      have hs0 := buildNWRows_spec k hk d ι x e r (by omega) b hs hwit
      let r0 := buildNWRows k hk d r (by omega) b
      let i : Fin (2 ^ k) := ⟨r, hr⟩
      have hwit0 : ∀ u : Fin (k * d), 3 + u.1 < r0.1.gates.length ∧
          r0.1.evalWire ι (concatBoolWitness x e) (3 + u.1) = (if e u then 1 else 0) ∧
          r0.1.wireDeg (3 + u.1) ≤ 1 := fun u =>
        ⟨lt_of_lt_of_le (hwit u).1 hs0.1.length_le,
         (hs0.1.evalWire_eq (hwit u).1 ι _).trans (hwit u).2.1,
         (hs0.1.wireDeg_eq (hwit u).1).trans_le (hwit u).2.2⟩
      have hs1 := buildNWRowBits_spec k hk d i ι x e k (le_refl k) r0.1 (hs.mono hs0.1) hwit0
      let r1 := buildNWRowBits k hk d i k (le_refl k) r0.1
      have hbits1 : ∀ bIdx : Fin k,
          let bitVal : Bool := decide
            ((nwCoord k hk (evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i))) bIdx = 1)
          (r1.2 bIdx).1 < r1.1.gates.length ∧ (r1.2 bIdx).2 < r1.1.gates.length ∧
          r1.1.evalWire ι (concatBoolWitness x e) (r1.2 bIdx).1 = (if bitVal then 1 else 0) ∧
          r1.1.evalWire ι (concatBoolWitness x e) (r1.2 bIdx).2 = (if bitVal then 0 else 1) ∧
          r1.1.wireDeg (r1.2 bIdx).1 ≤ k * d ∧ r1.1.wireDeg (r1.2 bIdx).2 ≤ k * d :=
        fun bIdx => hs1.2.2 bIdx bIdx.isLt
      have hs2 := buildNWColTerms_eval_spec k hk d i r1.2 ι x e (2 ^ k) (le_refl (2 ^ k)) r1.1
        (hs.mono (hs0.1.trans hs1.1)) hbits1
      let r2 := buildNWColTerms k hk d i r1.2 (2 ^ k) (le_refl (2 ^ k)) r1.1
      have hs3 := AlgBuilder.emitSum_spec r2.2 (hs.mono (hs0.1.trans (hs1.1.trans hs2.1)))
        (fun w hw => (hs2.2.2.2.1 w hw).1) ι (concatBoolWitness x e)
      let r3 := r2.1.emitSum r2.2
      have hp03 : r0.1.IsPrefix r3.1 := hs1.1.trans (hs2.1.trans hs3.1)
      have hlen : r3.1.gates.length ≤
          b.gates.length + (r + 1) * (k * (6 * (k * d) + 2) + 2 ^ k * (k + 3)) := by
        have hlen3 : r3.1.gates.length = r2.1.gates.length + r2.2.length := hs3.2.1
        have hlen2 : r2.1.gates.length = r1.1.gates.length + 2 ^ k * (k + 2) := hs2.2.1
        have hlen1 : r1.1.gates.length ≤ r0.1.gates.length + k * (6 * (k * d) + 2) := hs1.2.1
        have hlen0 := hs0.2.1
        have hr2len : r2.2.length = 2 ^ k := hs2.2.2.1
        have hexp : (r + 1) * (k * (6 * (k * d) + 2) + 2 ^ k * (k + 3)) =
            r * (k * (6 * (k * d) + 2) + 2 ^ k * (k + 3)) +
              (k * (6 * (k * d) + 2) + 2 ^ k * (k + 2) + 2 ^ k) := by ring
        calc r3.1.gates.length
            = r2.1.gates.length + r2.2.length := hlen3
          _ = r1.1.gates.length + 2 ^ k * (k + 2) + 2 ^ k := by rw [hlen2, hr2len]
          _ ≤ (r0.1.gates.length + k * (6 * (k * d) + 2)) + 2 ^ k * (k + 2) + 2 ^ k :=
              Nat.add_le_add_right (Nat.add_le_add_right hlen1 _) _
          _ ≤ (b.gates.length + r * (k * (6 * (k * d) + 2) + 2 ^ k * (k + 3))) +
                k * (6 * (k * d) + 2) + 2 ^ k * (k + 2) + 2 ^ k :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hlen0 _) _) _
          _ = b.gates.length + (r + 1) * (k * (6 * (k * d) + 2) + 2 ^ k * (k + 3)) := by
              rw [hexp]; ring
      have hdeg_sum : r3.1.wireDeg r3.2 ≤ k * (k * d) + 1 :=
        hs3.2.2.2.2 (k * (k * d) + 1) fun w hw => (hs2.2.2.2.1 w hw).2
      have hw_mem : ∀ w ∈ r3.2 :: r0.2,
          w < r3.1.gates.length ∧ r3.1.wireDeg w ≤ k * (k * d) + 1 := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hwt
        · exact ⟨hs3.2.2.1, hdeg_sum⟩
        · obtain ⟨hwlt, hwdg⟩ := hs0.2.2.2.1 w hwt
          exact ⟨lt_of_lt_of_le hwlt hp03.length_le, (hp03.wireDeg_eq hwlt).trans_le hwdg⟩
      have hev_row : r3.1.evalWire ι (concatBoolWitness x e) r3.2 =
          x (nwVar i ((nwEnum k hk).symm (evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i)))) := by
        rw [hs3.2.2.2.1, hs2.2.2.2.2]
        let t₀ : Fin (2 ^ k) := (nwEnum k hk).symm (evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i))
        rw [Finset.sum_eq_single t₀]
        · simp [t₀]
        · intro t _ ht
          refine ite_eq_right fun heq => ?_
          exfalso; apply ht
          apply Fin.ext
          exact congrArg Fin.val ((nwEnum k hk).symm_apply_eq.mpr heq).symm
        · intro hm; exact absurd (Finset.mem_univ t₀) hm
      have htl_eval : (r0.2.map (r3.1.evalWire ι (concatBoolWitness x e))).prod =
          (r0.2.map (r0.1.evalWire ι (concatBoolWitness x e))).prod := by
        congr 1
        refine List.map_congr_left fun w hw => ?_
        exact hp03.evalWire_eq (hs0.2.2.2.1 w hw).1 ι _
      refine ⟨hs0.1.trans hp03, hlen, by simpa using hs0.2.2.1, hw_mem, ?_⟩
      rw [List.map_cons, List.prod_cons, hev_row, htl_eval, hs0.2.2.2.2,
        Fin.prod_univ_castSucc, mul_comm]
      rfl

-- Explicit `AlgCircuit` computing one monomial term `∏ i, x_{i, a(i)}` of `NW_{2^k, d}` from
-- Boolean witness `e : Fin (k * d) → Bool`.
private noncomputable def nwCircuit2k (R : Type) [CommRing R] (k : Nat) (hk : 1 ≤ k) (d : Nat) :
    AlgCircuit R (2 ^ k * 2 ^ k + k * d) :=
  let b0 := AlgBuilder.init R (2 ^ k * 2 ^ k + k * d)
  let bW := emitNWWitVars (2 ^ k) k d (k * d) (le_refl _) b0
  let sRows := buildNWRows k hk d (2 ^ k) (le_refl (2 ^ k)) bW
  let sProd := sRows.1.emitProd sRows.2
  sProd.1.toCircuit sProd.2

private theorem nwCircuit2k_spec (R : Type) [CommRing R] (k : Nat) (hk : 1 ≤ k) (d : Nat)
    (hd : d ≤ 2 ^ k) :
    (nwCircuit2k R k hk d).size ≤ 10 * (2 ^ k + 2) ^ 4 ∧
    (nwCircuit2k R k hk d).formalDegree ≤ 2 * (2 ^ k + 2) ^ 4 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (2 ^ k * 2 ^ k) → S)
      (e : Fin (k * d) → Bool),
      (nwCircuit2k R k hk d).evalHom ι (concatBoolWitness x e) =
        ∏ i : Fin (2 ^ k),
          x (nwVar i ((nwEnum k hk).symm (evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i)))) := by
  let N := 2 ^ k * 2 ^ k + k * d
  have hspec : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (2 ^ k * 2 ^ k) → S)
      (e : Fin (k * d) → Bool),
      (nwCircuit2k R k hk d).size ≤ 10 * (2 ^ k + 2) ^ 4 ∧
      (nwCircuit2k R k hk d).formalDegree ≤ 2 * (2 ^ k + 2) ^ 4 ∧
      (nwCircuit2k R k hk d).evalHom ι (concatBoolWitness x e) =
        ∏ i : Fin (2 ^ k),
          x (nwVar i ((nwEnum k hk).symm (evalCoeffsPoly (nwBoolEquiv k d hk e) (nwEnum k hk i)))) := by
    intro S _ ι x e
    let b0 := AlgBuilder.init R N
    have hinit := (AlgBuilder.init_seeded R N).1
    have hb0_len : b0.gates.length = 3 := rfl
    have hbw := emitNWWitVars_spec (2 ^ k) k d ι (concatBoolWitness x e) (k * d) (le_refl _) b0 hinit
    let bW := emitNWWitVars (2 ^ k) k d (k * d) (le_refl _) b0
    have hwit : ∀ u : Fin (k * d), 3 + u.1 < bW.gates.length ∧
        bW.evalWire ι (concatBoolWitness x e) (3 + u.1) = (if e u then 1 else 0) ∧
        bW.wireDeg (3 + u.1) ≤ 1 := by
      intro u
      obtain ⟨hlt, hev, hdg⟩ := hbw.2.2 u.1 u.isLt
      rw [hb0_len] at hlt hev hdg
      have hc : concatBoolWitness x e ⟨2 ^ k * 2 ^ k + u.1, by omega⟩ =
          if e u then 1 else 0 := by
        dsimp only [concatBoolWitness]
        have hnot : ¬ (2 ^ k * 2 ^ k + u.1 < 2 ^ k * 2 ^ k) := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : (⟨(2 ^ k * 2 ^ k + u.1) - 2 ^ k * 2 ^ k, by omega⟩ : Fin (k * d)) = u := by
          apply Fin.ext
          change (2 ^ k * 2 ^ k + u.1) - 2 ^ k * 2 ^ k = u.1
          omega
        rw [hsub]
      exact ⟨hlt, hev.trans hc, le_of_eq hdg⟩
    have hrows := buildNWRows_spec k hk d ι x e (2 ^ k) (le_refl (2 ^ k)) bW (hinit.mono hbw.1) hwit
    let sRows := buildNWRows k hk d (2 ^ k) (le_refl (2 ^ k)) bW
    have hprod := AlgBuilder.emitProd_spec sRows.2 (hinit.mono (hbw.1.trans hrows.1))
      (fun w hw => (hrows.2.2.2.1 w hw).1) ι (concatBoolWitness x e)
    let sProd := sRows.1.emitProd sRows.2
    have hn_ge2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hk_le_n : k ≤ 2 ^ k := by
      have : ∀ t : Nat, t ≤ 2 ^ t := fun t => by
        induction t with
        | zero => simp
        | succ t iht =>
            have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
            rw [Nat.pow_succ]
            omega
      exact this k
    refine ⟨?_, ?_, ?_⟩
    · have hp_len : sProd.1.gates.length = sRows.1.gates.length + sRows.2.length := hprod.2.1
      have hbw_len : bW.gates.length = 3 + k * d := by rw [hbw.2.1, hb0_len]
      have hrows_len := hrows.2.1
      have hr2_len : sRows.2.length = 2 ^ k := hrows.2.2.1
      let n := 2 ^ k
      have hk_n : k ≤ n := hk_le_n
      have hd_n : d ≤ n := hd
      have hkd : k * d ≤ n * n := Nat.mul_le_mul hk_n hd_n
      have hstep1 : k * (6 * (k * d) + 2) ≤ n * (6 * (n * n) + 2) :=
        Nat.mul_le_mul hk_n (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hkd) 2)
      have hstep2 : n * (k + 3) ≤ n * (n + 3) :=
        Nat.mul_le_mul_left n (Nat.add_le_add_right hk_n 3)
      have hstep3 : n * (k * (6 * (k * d) + 2) + n * (k + 3)) ≤
          n * (n * (6 * (n * n) + 2) + n * (n + 3)) :=
        Nat.mul_le_mul_left n (Nat.add_le_add hstep1 hstep2)
      have hexp : 10 * (n + 2) ^ 4 =
          10 * n ^ 4 + 80 * n ^ 3 + 240 * n ^ 2 + 320 * n + 160 := by ring
      have hexp2 : n * (n * (6 * (n * n) + 2) + n * (n + 3)) =
          6 * n ^ 4 + n ^ 3 + 5 * n ^ 2 := by ring
      calc (nwCircuit2k R k hk d).size
          = sProd.1.gates.length + 1 := rfl
        _ = sRows.1.gates.length + sRows.2.length + 1 := by rw [hp_len]
        _ ≤ bW.gates.length + n * (k * (6 * (k * d) + 2) + n * (k + 3)) + n + 1 := by
            rw [hr2_len]; exact Nat.add_le_add_right (Nat.add_le_add_right hrows_len _) 1
        _ ≤ 3 + n * n + n * (n * (6 * (n * n) + 2) + n * (n + 3)) + n + 1 := by
            rw [hbw_len]
            have h1 : 3 + k * d ≤ 3 + n * n := Nat.add_le_add_left hkd 3
            exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h1 hstep3) n) 1
        _ ≤ 10 * (n + 2) ^ 4 := by
            have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
            have hsum : 3 + n ^ 2 + (6 * n ^ 4 + n ^ 3 + 5 * n ^ 2) + n + 1 ≤
                10 * n ^ 4 + 80 * n ^ 3 + 240 * n ^ 2 + 320 * n + 160 := by omega
            calc 3 + n * n + n * (n * (6 * (n * n) + 2) + n * (n + 3)) + n + 1
                = 3 + n ^ 2 + (6 * n ^ 4 + n ^ 3 + 5 * n ^ 2) + n + 1 := by ring
              _ ≤ 10 * n ^ 4 + 80 * n ^ 3 + 240 * n ^ 2 + 320 * n + 160 := hsum
              _ = 10 * (n + 2) ^ 4 := hexp.symm
    · dsimp only [nwCircuit2k]
      rw [AlgBuilder.formalDegree_toCircuit]
      have hdeg := hprod.2.2.2.2 (k * (k * d) + 1) fun w hw => (hrows.2.2.2.1 w hw).2
      rw [hrows.2.2.1] at hdeg
      let n := 2 ^ k
      have hk_n : k ≤ n := hk_le_n
      have hd_n : d ≤ n := hd
      have hkd : k * d ≤ n * n := Nat.mul_le_mul hk_n hd_n
      have hkkd : k * (k * d) ≤ n * (n * n) := Nat.mul_le_mul hk_n hkd
      have hm : n * (k * (k * d) + 1) ≤ n * (n * (n * n) + 1) :=
        Nat.mul_le_mul_left n (Nat.add_le_add_right hkkd 1)
      have hexp : 2 * (n + 2) ^ 4 =
          2 * n ^ 4 + 16 * n ^ 3 + 48 * n ^ 2 + 64 * n + 32 := by ring
      have hexp2 : n * (n * (n * n) + 1) = n ^ 4 + n := by ring
      calc sProd.1.wireDeg sProd.2
          ≤ n * (k * (k * d) + 1) := hdeg
        _ ≤ n * (n * (n * n) + 1) := hm
        _ = n ^ 4 + n := hexp2
        _ ≤ 2 * n ^ 4 + 16 * n ^ 3 + 48 * n ^ 2 + 64 * n + 32 := by omega
        _ = 2 * (n + 2) ^ 4 := hexp.symm
    · dsimp only [nwCircuit2k]
      rw [AlgBuilder.evalHom_toCircuit, hprod.2.2.2.1, hrows.2.2.2.2]
  exact ⟨(hspec (RingHom.id R) (fun _ => 0) (fun _ => false)).1,
    (hspec (RingHom.id R) (fun _ => 0) (fun _ => false)).2.1,
    fun {S} _ ι x e => (hspec ι x e).2.2⟩

-- Reindex input variables of an `AlgCircuit` along a function `f : Fin v₁ → Fin v₂`.
private def reindexAlgCircuit {R : Type} {v₁ v₂ : Nat} (f : Fin v₁ → Fin v₂)
    (C : AlgCircuit R v₁) : AlgCircuit R v₂ where
  gates := C.gates.map fun g => match g with
    | .const c => .const c
    | .var v => .var (f v)
    | .add a b => .add a b
    | .mul a b => .mul a b
  out := C.out

private theorem reindexAlgCircuit_spec {R : Type} [CommRing R] {v₁ v₂ : Nat}
    (f : Fin v₁ → Fin v₂) (C : AlgCircuit R v₁) :
    (reindexAlgCircuit f C).size = C.size ∧
    (reindexAlgCircuit f C).formalDegree = C.formalDegree ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (y : Fin v₂ → S),
      (reindexAlgCircuit f C).evalHom ι y = C.evalHom ι (fun v => y (f v)) := by
  let mapG : AlgGate R v₁ → AlgGate R v₂ := fun g => match g with
    | .const c => .const c
    | .var v => .var (f v)
    | .add a b => .add a b
    | .mul a b => .mul a b
  have hdeg : ∀ (gs : List (AlgGate R v₁)) (degs : List Nat),
      evalGateDegs degs (gs.map mapG) = evalGateDegs degs gs := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g tl ih =>
        intro degs
        simp only [List.map_cons, evalGateDegs]
        have hg : evalGateDeg degs (mapG g) = evalGateDeg degs g := by
          cases g <;> rfl
        rw [hg, ih]
  have heval : ∀ {S : Type} [CommRing S] (ι : R →+* S) (y : Fin v₂ → S)
      (gs : List (AlgGate R v₁)) (vals : List S),
      evalAlgGates ι y vals (gs.map mapG) = evalAlgGates ι (fun v => y (f v)) vals gs := by
    intro S _ ι y gs
    induction gs with
    | nil => intro _; rfl
    | cons g tl ih =>
        intro vals
        simp only [List.map_cons, evalAlgGates]
        have hg : evalAlgGate ι y vals (mapG g) = evalAlgGate ι (fun v => y (f v)) vals g := by
          cases g <;> rfl
        rw [hg, ih]
  refine ⟨?_, ?_, fun {S} _ ι y => ?_⟩
  · simp [reindexAlgCircuit, AlgCircuit.size]
  · dsimp only [reindexAlgCircuit, AlgCircuit.formalDegree]
    rw [hdeg C.gates []]
  · dsimp only [reindexAlgCircuit, AlgCircuit.evalHom]
    rw [heval ι y C.gates []]

/-- **Global `0`-Padded `NW` Polynomial Family (`nwFamily R`):**
Equal to `nwPoly2k R k hk (2 ^ k / 4)` at every dyadic size `n = 2 ^ k` (`k ≥ 2`), and
identically `0` at all non-dyadic or `< 4` sizes `n`. -/
noncomputable def nwFamily (R : Type) [CommRing R] : PolyFamily R where
  numVars n := n * n
  evalHom := fun {_S} _ _ n x =>
    if h : 2 ≤ Nat.log 2 n ∧ 2 ^ Nat.log 2 n = n then
      ∑ c : Fin (n / 4) → GaloisField 2 (Nat.log 2 n),
        ∏ i : Fin (2 ^ Nat.log 2 n),
          x (Fin.cast (by rw [h.2]) (nwVar i ((nwEnum (Nat.log 2 n) (by omega)).symm
            (evalCoeffsPoly c (nwEnum (Nat.log 2 n) (by omega) i)))))
    else 0
  map_evalHom := fun {_S _T} _ _ _ φ n x => by
    split_ifs with h
    · rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_prod]
    · exact map_zero φ

private theorem nwFamily_toMvPoly_aux (R : Type) [CommRing R] {k k' : Nat}
    (hkk' : k' = k) (hk : 2 ≤ k) (_hk' : 2 ≤ k') (hn' : 2 ^ k' = 2 ^ k) :
    (∑ c : Fin (2 ^ k / 4) → GaloisField 2 k',
      ∏ i : Fin (2 ^ k'),
        (MvPolynomial.X (Fin.cast (by rw [hn']) (nwVar i ((nwEnum k' (by omega)).symm
          (evalCoeffsPoly c (nwEnum k' (by omega) i))))) :
          MvPolynomial (Fin (2 ^ k * 2 ^ k)) R)) =
      nwPoly2k R k (by omega) (2 ^ k / 4) := by
  subst hkk'
  unfold nwPoly2k
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [monoPoly_eq_prod]
  unfold nwAllVars
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl fun i _ => rfl
  · intro i₁ _ i₂ _ heq
    exact (nwVar_inj.mp heq).1

/-- At every dyadic `n = 2 ^ k` with `2 ≤ k`, `nwFamily R` evaluates formally to `nwPoly2k`. -/
theorem nwFamily_toMvPoly_eq_nwPoly2k (R : Type) [CommRing R] {k : Nat} (hk : 2 ≤ k) :
    (nwFamily R).evalHom MvPolynomial.C (2 ^ k) MvPolynomial.X =
      nwPoly2k R k (by omega) (2 ^ k / 4) := by
  have hlog : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by decide : 1 < 2) k
  have hcond : 2 ≤ Nat.log 2 (2 ^ k) ∧ 2 ^ Nat.log 2 (2 ^ k) = 2 ^ k := ⟨by omega, by rw [hlog]⟩
  dsimp only [nwFamily]
  split_ifs
  exact nwFamily_toMvPoly_aux R hlog hk (by omega) hcond.2

/-- **`NW ∈ VNP` (`nwFamily_inVNP`):**
Over every commutative ring `R`, the `0`-padded `nwFamily R` belongs to Valiant's class `VNP`
(`InVNP R`), witnessed by `nwWitnessVars n ≤ (n + 2) ^ 2` Boolean witness bits and explicit
`O(n^4)` XOR/indicator circuits `nwCircuit2k`. -/
theorem nwFamily_inVNP (R : Type) [CommRing R] : InVNP R (nwFamily R) := by
  let C : (n : Nat) → AlgCircuit R (n * n + nwWitnessVars n) := fun n =>
    if h : 2 ≤ Nat.log 2 n ∧ 2 ^ Nat.log 2 n = n then
      let k := Nat.log 2 n
      have hvw : 2 ^ k * 2 ^ k + k * (n / 4) = n * n + nwWitnessVars n := by
        dsimp only [k, nwWitnessVars]
        rw [ite_eq_left h, h.2]
      reindexAlgCircuit (Fin.cast hvw) (nwCircuit2k R k (by omega) (n / 4))
    else
      (AlgBuilder.init R (n * n + nwWitnessVars n)).toCircuit 0
  refine ⟨⟨1, 2, fun n => by
      dsimp only [nwFamily]
      have hsq : 1 * (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
      omega⟩,
    nwWitnessVars, C, 10, 4, 2, 4, nwWitnessVars_poly_bounded, fun n => ?_, fun n => ?_, ?_⟩
  · dsimp only [C, nwFamily]
    split_ifs with h
    · rw [(reindexAlgCircuit_spec _ _).1]
      have hd : n / 4 ≤ 2 ^ Nat.log 2 n := by rw [h.2]; exact Nat.div_le_self n 4
      have hsz := (nwCircuit2k_spec R (Nat.log 2 n) (by omega) (n / 4) hd).1
      exact hsz.trans (by rw [h.2])
    · have h4 : ((AlgBuilder.init R (n * n + nwWitnessVars n)).toCircuit 0).size ≤
          10 * (n + 2) ^ 4 := by
        calc ((AlgBuilder.init R (n * n + nwWitnessVars n)).toCircuit 0).size = 4 := rfl
          _ ≤ 10 * 2 ^ 4 := by decide
          _ ≤ 10 * (n + 2) ^ 4 := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 4)
      exact h4
  · dsimp only [C, nwFamily]
    split_ifs with h
    · rw [(reindexAlgCircuit_spec _ _).2.1]
      have hd : n / 4 ≤ 2 ^ Nat.log 2 n := by rw [h.2]; exact Nat.div_le_self n 4
      have hdg := (nwCircuit2k_spec R (Nat.log 2 n) (by omega) (n / 4) hd).2.1
      exact hdg.trans (by rw [h.2])
    · have hinit := (AlgBuilder.init_seeded R (n * n + nwWitnessVars n)).1.base_wires
        (RingHom.id R) (fun _ => 0)
      rw [AlgBuilder.formalDegree_toCircuit, hinit.2.2.2.2.1]
      exact Nat.zero_le _
  · intro S _ ι n x
    dsimp only [C, nwFamily] at x ⊢
    split_ifs with h
    · let k := Nat.log 2 n
      have hnw : nwWitnessVars n = k * (n / 4) := ite_eq_left h
      have hvw : 2 ^ k * 2 ^ k + k * (n / 4) = n * n + nwWitnessVars n := by
        dsimp only [k]; rw [hnw, h.2]
      have hsum_cast : ∀ (w1 w2 : Nat) (hw : w1 = w2)
          (f : (Fin w1 → Bool) → S) (g : (Fin w2 → Bool) → S),
          (∀ e : Fin w1 → Bool, f e = g (e ∘ Fin.cast hw.symm)) →
          ((allAssignments w1).map f).sum = ((allAssignments w2).map g).sum := by
        intro w1 w2 hw f g hfg
        subst hw
        congr 1
        refine List.map_congr_left fun e _ => hfg e
      have hd : n / 4 ≤ 2 ^ k := by dsimp only [k]; rw [h.2]; exact Nat.div_le_self n 4
      have h2k_eval := fun e =>
        (nwCircuit2k_spec R k (by omega) (n / 4) hd).2.2 ι
          (fun v => x (Fin.cast (by dsimp only [k]; rw [h.2]) v)) e
      symm
      calc ((allAssignments (nwWitnessVars n)).map fun e =>
              (reindexAlgCircuit (Fin.cast hvw) (nwCircuit2k R k (by omega) (n / 4))).evalHom ι
                (concatBoolWitness x e)).sum
          = ((allAssignments (k * (n / 4))).map fun e =>
              (nwCircuit2k R k (by omega) (n / 4)).evalHom ι
                (fun idx => concatBoolWitness x (e ∘ Fin.cast hnw) (Fin.cast hvw idx))).sum := by
            symm
            refine hsum_cast (k * (n / 4)) (nwWitnessVars n) hnw.symm _ _ fun e => ?_
            rw [(reindexAlgCircuit_spec (Fin.cast hvw) _).2.2]
        _ = ((allAssignments (k * (n / 4))).map fun e =>
              (nwCircuit2k R k (by omega) (n / 4)).evalHom ι
                (concatBoolWitness (fun v => x (Fin.cast (by dsimp only [k]; rw [h.2]) v)) e)).sum := by
            congr 1
            refine List.map_congr_left fun e _ => ?_
            congr 1
            funext idx
            dsimp only [concatBoolWitness, Fin.cast]
            have hn_sq : 2 ^ k * 2 ^ k = n * n := by dsimp only [k]; rw [h.2]
            by_cases hlt : idx.1 < 2 ^ k * 2 ^ k
            · have hlt2 : idx.1 < n * n := by omega
              simp only [hlt, hlt2, ↓reduceDIte]
            · have hnot2 : ¬ (idx.1 < n * n) := by omega
              simp only [hlt, hnot2, ↓reduceDIte]
              have hidx_eq : idx.1 - n * n = idx.1 - 2 ^ k * 2 ^ k := by omega
              simp only [Function.comp_apply, Fin.cast, hidx_eq]
        _ = ((allAssignments (k * (n / 4))).map fun e =>
              ∏ i : Fin (2 ^ k), x (Fin.cast (by dsimp only [k]; rw [h.2])
                (nwVar i ((nwEnum k (by omega)).symm
                  (evalCoeffsPoly (nwBoolEquiv k (n / 4) (by omega) e)
                    (nwEnum k (by omega) i)))))).sum := by
            congr 1
            refine List.map_congr_left fun e _ => h2k_eval e
        _ = ∑ c : Fin (n / 4) → GaloisField 2 k,
              ∏ i : Fin (2 ^ k), x (Fin.cast (by dsimp only [k]; rw [h.2])
                (nwVar i ((nwEnum k (by omega)).symm (evalCoeffsPoly c (nwEnum k (by omega) i))))) :=
            sum_allAssignments_eq_finset_sum_coeffs (S := S) k (n / 4) (by omega)
              (fun c => ∏ i : Fin (2 ^ k), x (Fin.cast (by dsimp only [k]; rw [h.2])
                (nwVar i ((nwEnum k (by omega)).symm
                  (evalCoeffsPoly c (nwEnum k (by omega) i))))))
    · have hnw0 : nwWitnessVars n = 0 := ite_eq_right h
      rw [hnw0]
      simp only [allAssignments, List.map_singleton, List.sum_singleton]
      exact ((AlgBuilder.init_seeded R (n * n + 0)).1.base_wires ι _).2.1.symm

/-! ## Section 3: Impossibility of `2^{o(n log n)}` Depth-3 Reductions & Concrete Witnesses -/

/-- Property that every polynomial family in `VP` admits `Depth3SPS` circuits over finite field `F`
of subexponential top fan-in `≤ 2 ^ ((n * Nat.log 2 n) / cm14DeltaDenom (Fintype.card F))`. -/
def HasSubexpDepth3Reduction (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ P : PolyFamily F, InVP F P →
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      ∃ C : Depth3SPS F (P.numVars n),
        C.size ≤ 2 ^ ((n * Nat.log 2 n) / cm14DeltaDenom (Fintype.card F)) ∧
        C.toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X

/-- **CM14 Corollary 3 (`cm14_no_subexp_depth3_reduction`):**
Over every fixed finite field `F` (`q := Fintype.card F ≥ 2`, including `𝔽_2` and `𝔽_3`), there
is no depth reduction from `InVP F` to `Depth3SPS` circuits of size `2^{o(n log n)}`. -/
theorem cm14_no_subexp_depth3_reduction (F : Type) [Field F] [Fintype F] :
    ¬ HasSubexpDepth3Reduction F := by
  intro hred
  obtain ⟨n₀, hn₀⟩ := hred (immFamily F) (immFamily_inVP F)
  let n := max n₀ (2 ^ cm14L0 (Fintype.card F))
  have hn_ge_L0 : 2 ^ cm14L0 (Fintype.card F) ≤ n := le_max_right _ _
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_ge_L0
  have : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨C, hC_sz, hC_eq⟩ := hn₀ n (le_max_left _ _)
  change C.toMvPoly = (immFamily F).evalHom MvPolynomial.C n MvPolynomial.X at hC_eq
  rw [immFamily_toMvPoly_eq_immPoly] at hC_eq
  exact absurd hC_sz (not_le_of_gt (cm14_imm_depth3_lb F hn_ge_L0 C hC_eq))

/-- Concrete `IMM_4` downward-closed derivative witness over any finite field `F`:
`64 ≤ (immDownwardSet 4).card` inside `pdSpaceLe F 4 (immPoly F 4 4)`. -/
theorem imm4_downwardSet_witness (F : Type) [Field F] :
    64 ≤ (immDownwardSet 4).card ∧
    ∀ T ∈ immDownwardSet 4, monoPoly F T ∈ pdSpaceLe F 4 (immPoly F 4 4) :=
  ⟨by simpa using immDownwardSet_card_ge 4, fun T hT => immDownwardSet_mem_pdSpaceLe F 4 T hT⟩

/-- Concrete dyadic `NW_4` witness over `GF(4)` (`k = 2`, `d = 1`):
`4 ≤ (nwDownwardSet 2 (by decide) 1).card` inside `pdSpaceLe F 4 (nwPoly2k F 2 (by decide) 1)`. -/
theorem nw4_gf4_downwardSet_witness (F : Type) [Field F] :
    4 ≤ (nwDownwardSet 2 (by decide) 1).card ∧
    ∀ T ∈ nwDownwardSet 2 (by decide) 1,
      monoPoly F T ∈ pdSpaceLe F 4 (nwPoly2k F 2 (by decide) 1) :=
  ⟨by simpa using nwDownwardSet_card_ge (d := 1) 2 (by decide) (by decide) (by decide),
    fun T hT => nwDownwardSet_mem_pdSpaceLe F 2 (by decide) (by decide) (by decide) T hT⟩

/-- Concrete `5 × 5` prime-field `NW_5` polynomial over `ZMod 5` with degree `< 2` univariate
evaluations: `25` distinct monomials in `pdSpaceLe F 5`. -/
noncomputable def nw5Poly (F : Type) [CommSemiring F] : MvPolynomial (Fin (5 * 5)) F :=
  ∑ c : ZMod 5 × ZMod 5,
    monoPoly F (Finset.univ.image fun i : Fin 5 =>
      nwVar i ⟨(c.1 + c.2 * (i.1 : ZMod 5)).val, ZMod.val_lt _⟩)

/-- Concrete `NW_5` downward-closed monomial set over `ZMod 5` (`25 ≤ card`). -/
noncomputable def nw5DownwardSet : Finset (Finset (Fin (5 * 5))) := by
  classical
  exact Finset.univ.filter fun T => ∃ c : ZMod 5 × ZMod 5,
    T ⊆ (Finset.univ.filter fun i : Fin 5 => 2 ≤ i.1).image fun i =>
      nwVar i ⟨(c.1 + c.2 * (i.1 : ZMod 5)).val, ZMod.val_lt _⟩

/-- Concrete `NW_5` witness verification (`DownwardClosed`, `25 ≤ card`, membership in `pdSpaceLe`). -/
theorem nw5_downwardSet_witness (F : Type) [Field F] :
    DownwardClosed nw5DownwardSet ∧
    25 ≤ nw5DownwardSet.card ∧
    ∀ T ∈ nw5DownwardSet, monoPoly F T ∈ pdSpaceLe F 5 (nw5Poly F) := by
  classical
  let allV (c : ZMod 5 × ZMod 5) : Finset (Fin (5 * 5)) :=
    Finset.univ.image fun i : Fin 5 =>
      nwVar i ⟨(c.1 + c.2 * (i.1 : ZMod 5)).val, ZMod.val_lt _⟩
  let fstV (c : ZMod 5 × ZMod 5) : Finset (Fin (5 * 5)) :=
    (Finset.univ.filter fun i : Fin 5 => i.1 < 2).image fun i =>
      nwVar i ⟨(c.1 + c.2 * (i.1 : ZMod 5)).val, ZMod.val_lt _⟩
  let rstV (c : ZMod 5 × ZMod 5) : Finset (Fin (5 * 5)) :=
    (Finset.univ.filter fun i : Fin 5 => 2 ≤ i.1).image fun i =>
      nwVar i ⟨(c.1 + c.2 * (i.1 : ZMod 5)).val, ZMod.val_lt _⟩
  have huniq_fst : ∀ c c' : ZMod 5 × ZMod 5, fstV c ⊆ allV c' → c = c' := by
    intro c c' hsub
    have hat : ∀ i : Fin 5, i.1 < 2 →
        c.1 + c.2 * (i.1 : ZMod 5) = c'.1 + c'.2 * (i.1 : ZMod 5) := by
      intro i hi
      have hm : nwVar i ⟨(c.1 + c.2 * (i.1 : ZMod 5)).val, ZMod.val_lt _⟩ ∈ allV c' :=
        hsub (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      simp only [allV, Finset.mem_image, Finset.mem_univ, true_and, nwVar_inj] at hm
      obtain ⟨i', rfl, he⟩ := hm
      have hval := congrArg Fin.val he
      have hz := congrArg (Nat.cast (R := ZMod 5)) hval
      simpa using hz.symm
    have h0 := hat 0 (by decide)
    have h1 := hat 1 (by decide)
    have hc1 : c.1 = c'.1 := by simpa using h0
    have hc2 : c.2 = c'.2 := by rw [hc1] at h1; simpa using h1
    exact Prod.ext hc1 hc2
  have huniq_rst : Function.Injective rstV := by
    intro c c' heq
    have hat : ∀ i : Fin 5, 2 ≤ i.1 →
        c.1 + c.2 * (i.1 : ZMod 5) = c'.1 + c'.2 * (i.1 : ZMod 5) := by
      intro i hi
      have hm : nwVar i ⟨(c.1 + c.2 * (i.1 : ZMod 5)).val, ZMod.val_lt _⟩ ∈ rstV c' := by
        rw [← heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      simp only [rstV, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        nwVar_inj] at hm
      obtain ⟨i', _, rfl, he⟩ := hm
      have hval := congrArg Fin.val he
      have hz := congrArg (Nat.cast (R := ZMod 5)) hval
      simpa using hz.symm
    have h2 := hat 2 (by decide)
    have h3 := hat 3 (by decide)
    change c.1 + c.2 * (2 : ZMod 5) = c'.1 + c'.2 * (2 : ZMod 5) at h2
    change c.1 + c.2 * (3 : ZMod 5) = c'.1 + c'.2 * (3 : ZMod 5) at h3
    have hc2 : c.2 = c'.2 := by linear_combination h3 - h2
    have hc1 : c.1 = c'.1 := by linear_combination h2 - 2 * hc2
    exact Prod.ext hc1 hc2
  refine ⟨?_, ?_, ?_⟩
  · intro T₁ T₂ hT₂ hsub
    simp only [nw5DownwardSet, Finset.mem_filter, Finset.mem_univ, true_and] at hT₂ ⊢
    obtain ⟨c, hc⟩ := hT₂
    exact ⟨c, hsub.trans hc⟩
  · have hsub : (Finset.univ : Finset (ZMod 5 × ZMod 5)).image rstV ⊆ nw5DownwardSet := by
      intro T hT
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hT
      simp only [nw5DownwardSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨c, Finset.Subset.refl _⟩
    calc 25 = Fintype.card (ZMod 5 × ZMod 5) := by decide
      _ = ((Finset.univ : Finset (ZMod 5 × ZMod 5)).image rstV).card := by
          rw [Finset.card_image_of_injective _ huniq_rst, Finset.card_univ]
      _ ≤ nw5DownwardSet.card := Finset.card_le_card hsub
  · intro T hT
    simp only [nw5DownwardSet, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨c, hTsub⟩ := hT
    let D := fstV c ∪ (rstV c \ T)
    have hdisj : Disjoint (fstV c) (rstV c) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [fstV, rstV, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv1 hv2
      obtain ⟨i₁, hi₁, rfl⟩ := hv1
      obtain ⟨i₂, hi₂, heq⟩ := hv2
      obtain ⟨rfl, _⟩ := nwVar_inj.mp heq
      omega
    have hunion : fstV c ∪ rstV c = allV c := by
      ext v
      simp only [Finset.mem_union, fstV, rstV, allV, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        by_cases hi : i.1 < 2
        · exact Or.inl ⟨i, hi, rfl⟩
        · exact Or.inr ⟨i, by omega, rfl⟩
    have hDsub : D ⊆ allV c := by
      rw [← hunion]; exact Finset.union_subset_union_right Finset.sdiff_subset
    have hDcard : D.card ≤ 5 := by
      calc D.card ≤ (allV c).card := Finset.card_le_card hDsub
        _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_image_le
        _ = 5 := by simp
    have hderiv : subsetPDeriv D (nw5Poly F) = monoPoly F T := by
      unfold nw5Poly
      rw [subsetPDeriv_sum, Finset.sum_eq_single c]
      · change subsetPDeriv D (monoPoly F (allV c)) = _
        rw [subsetPDeriv_monoPoly, ite_eq_left hDsub]
        congr 1
        ext v
        simp only [Finset.mem_sdiff, D, Finset.mem_union]
        rw [← hunion, Finset.mem_union]
        constructor
        · rintro ⟨hva, hnd⟩
          rcases hva with hv1 | hv2
          · exact absurd (Or.inl hv1) hnd
          · by_contra hvT; exact hnd (Or.inr ⟨hv2, hvT⟩)
        · intro hvT
          have hv2 : v ∈ rstV c := hTsub hvT
          refine ⟨Or.inr hv2, fun hm => ?_⟩
          rcases hm with hv1 | hvS
          · exact (Finset.disjoint_left.mp hdisj hv1) hv2
          · exact hvS.2 hvT
      · intro c' _ hne
        change subsetPDeriv D (monoPoly F (allV c')) = 0
        rw [subsetPDeriv_monoPoly]
        refine ite_eq_right fun hsub => ?_
        exact absurd (huniq_fst c c' (Finset.Subset.trans Finset.subset_union_left hsub)).symm hne
      · intro hm; exact absurd (Finset.mem_univ c) hm
    rw [← hderiv]
    exact subsetPDeriv_mem_pdSpaceLe hDcard (nw5Poly F)

end PNP.CM14Depth3IMMNWLowerBound

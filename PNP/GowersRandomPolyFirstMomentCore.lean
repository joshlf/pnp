/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GowersCubeSumF2Core
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp

/-!
# Exact First Moment of the Gowers `U^k` Cube Sum Over Random Degree-`k` Polynomials

This module proves the exact first-moment calibration of the integer Gowers `U^k` cube sum
over the Reed–Muller space `RM(k, n)` of `𝔽₂`-polynomials of degree `≤ k`, demonstrating
exactly where every raw `U^k` property breaks down between degree `k - 1` and degree `k`:

1. **Linear Independence, Full-Rank `k × k` Minors, and Exact Tuple Counting (`Section 1`):**
   - Defines decidable `IsLinIndepF2 h` on `h : Fin k → F2Vec n`, `indepTupleCount n k`, and
     `depTupleCount n k`.
   - Proves the exact closed form
     `indepTupleCount n k = ∏ i ∈ Finset.range k, (2^n - 2^i)` (`indepTupleCount_eq_prod`)
     and the Bernoulli union upper bound `2^n * depTupleCount n k ≤ (2^k - 1) * (2^n)^k`
     (`two_pow_mul_depTupleCount_le`).
   - Proves by explicit `𝔽₂` Gaussian elimination / adjugate row-reduction
     (`exists_det_ne_zero_iff_isLinIndepF2`): a `k`-tuple `h` is linearly independent over `𝔽₂`
     iff some `k`-subset `S ⊆ Fin n` has `(dirSubmatrix h S hS).det ≠ 0`.
2. **Exact First-Moment Equivalence Between `RM(k, n)` and All Boolean Functions (`Section 2`):**
   - Proves `cubeProd_eq_one_of_not_isLinIndepF2`: every linearly dependent `k`-tuple yields
     `cubeProd f x h = 1` for EVERY Boolean function `f`.
   - Proves `sum_rm_cubeSum_eq` and `sum_allFn_cubeSum_eq`:
     `∑_{p ∈ RM(k, n)} cubeSum k p = |RM(k, n)| · 2^n · depTupleCount n k`,
     `∑_{f : 𝔽₂ⁿ → Bool} cubeSum k f = 2^(2^n) · 2^n · depTupleCount n k`.
   - Deduces the exact first-moment identity (`rm_first_moment_eq_uniform_first_moment`,
     `rm_first_moment_rat_eq_dep_prob`):
     `𝔼_{p ∈ RM(k, n)}[cubeSum k p] = 𝔼_f[cubeSum k f] = 2^n · depTupleCount n k`,
     i.e. normalized `𝔼[‖p‖_{U^k}^{2^k}] = Pr[h₁, …, h_k linearly dependent]`.
3. **Markov Corollary & Exact Tightness Between `k - 1` and `k` (`Section 3`):**
   - Proves `rm_pass_count_ge_half` / `rm_pass_count_ge_half_of_large_n`: whenever
     `2 · 2^(2^k) · depTupleCount n k ≤ (2^n)^k` (in particular for all `n ≥ 2^k + k + 1`),
     strictly more than `1/2` of all degree-`≤ k` polynomials pass the raw Gowers threshold
     `Q_k`, and strictly more than `1/2` of all uniform truth tables pass `Q_k`
     (`uniformHits_gowersRawProp_ge_half_of_large_n`).
   - Deduces `rm_k_vs_k_minus_1_sharpness`: `Q_k` rejects `100%` of `RM(k - 1, n)` yet accepts
     `> 1/2` of `RM(k, n)` (hence contains exact degree-`k` witnesses), proving that `Q_k` is
     never useful against `⊕ ∘ AND_{≤ k}` and never crosses into `AC⁰[2]`.
4. **Exact Exhaustive Calibration Witnesses (`Section 4`):**
   - Verifies via `decide` + the exact first-moment theorem the rational expectations
     `(n, k) = (4, 2) ↦ 23/128`, `(5, 2) ↦ 47/512`, and `(4, 3) ↦ 197/512`, plus a direct
     exhaustive enumeration witness on `(n, k) = (2, 2)` (`5/8`).

## References & Prior-Art Credits

- W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. 11(3):465–588, 2001,
  `doi:10.1007/s00039-001-0332-9`.
- Alexander A. Razborov and Steven Rudich, *Natural Proofs*, J. Comput. System Sci.
  55(1):24–35, 1997, `doi:10.1006/jcss.1997.1494`.
- Emanuele Viola and Avi Wigderson, *Norms, XOR Lemmas, and Lower Bounds for Polynomials and
  Protocols*, Theory Comput. 4(1):137–168, 2008, `doi:10.4086/toc.2008.v004a007`.
- Credits `https://github.com/cslib-community/cslib-frontier` (`Fourier/GowersNorm`,
  `Razborov/{Natural,Useful}.lean`, `Computability/MCSP/PolynomialBarrier.lean`) and
  `https://github.com/facebookresearch/atlas-lean` (`Additive/GowersNorm`).
-/

namespace PNP.GowersRandomPolyFirstMomentCore

open scoped BigOperators
open PNP.NaturalProofsBarrier
open PNP.ModularBoundedArith
open PNP.CompositeModulusPolynomialCore
open PNP.GowersCubeSumF2Core

/-! ## Section 1: Linear Independence Over `𝔽₂`, Exact Counting, and Full-Rank Minors -/

/-- Decidable linear independence predicate for a `k`-tuple `h : Fin k → F2Vec n` over `𝔽₂`. -/
def IsLinIndepF2 {k n : Nat} (h : Fin k → F2Vec n) : Prop :=
  ∀ c : Fin k → ZMod 2, (∑ i : Fin k, c i • h i) = 0 → c = 0

/-- Decidability of `IsLinIndepF2`. -/
instance instDecidableIsLinIndepF2 {k n : Nat} (h : Fin k → F2Vec n) :
    Decidable (IsLinIndepF2 h) :=
  Fintype.decidableForallFintype

/-- Exact number of linearly independent `k`-tuples in `(𝔽₂ⁿ)^k`. -/
def indepTupleCount (n k : Nat) : Nat :=
  (Finset.univ.filter (fun h : Fin k → F2Vec n => IsLinIndepF2 h)).card

/-- Exact number of linearly dependent `k`-tuples in `(𝔽₂ⁿ)^k`. -/
def depTupleCount (n k : Nat) : Nat :=
  (Finset.univ.filter (fun h : Fin k → F2Vec n => ¬IsLinIndepF2 h)).card

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Complementary partition of all `(2^n)^k` tuples into independent and dependent tuples. -/
theorem indepTupleCount_add_depTupleCount (n k : Nat) :
    indepTupleCount n k + depTupleCount n k = (2 ^ n) ^ k := by
  unfold indepTupleCount depTupleCount
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ h : Fin k → F2Vec n,
      (if IsLinIndepF2 h then 1 else 0) + (if ¬IsLinIndepF2 h then 1 else 0) = 1 := by
    intro h; by_cases hh : IsLinIndepF2 h <;> simp [hh]
  simp_rw [h1]
  simp

/-- Closed-form computable formula `∏_{i < k} (2^n - 2^i)` for `indepTupleCount n k`. -/
def indepCountFormula (n k : Nat) : Nat :=
  ∏ i ∈ Finset.range k, (2 ^ n - 2 ^ i)

/-- Closed-form computable formula `(2^n)^k - ∏_{i < k} (2^n - 2^i)` for `depTupleCount n k`. -/
def depCountFormula (n k : Nat) : Nat :=
  (2 ^ n) ^ k - indepCountFormula n k

/-- The linear combination map `c ↦ ∑ i, c i • h i` is injective whenever `IsLinIndepF2 h`. -/
theorem linComb_injective_of_isLinIndepF2 {k n : Nat} {h : Fin k → F2Vec n}
    (hind : IsLinIndepF2 h) :
    Function.Injective (fun c : Fin k → ZMod 2 => ∑ i : Fin k, c i • h i) := by
  intro c₁ c₂ heq
  have hsum : (∑ i : Fin k, (c₁ i + c₂ i) • h i) = 0 := by
    dsimp only at heq
    simp_rw [add_smul, Finset.sum_add_distrib]
    rw [heq, f2Vec_add_self]
  have hzero := hind (fun i => c₁ i + c₂ i) hsum
  ext i
  have hi : c₁ i + c₂ i = 0 := congrFun hzero i
  calc
    c₁ i = c₁ i + (c₂ i + c₂ i) := by rw [zmod2_add_self, add_zero]
    _ = (c₁ i + c₂ i) + c₂ i := by rw [add_assoc]
    _ = c₂ i := by rw [hi, zero_add]

/-- Extending a `k`-tuple `h'` by a final vector `v` preserves linear independence iff
`h'` is linearly independent and `v` does not lie in the `𝔽₂`-span of `h'`. -/
theorem isLinIndepF2_snoc_iff {k n : Nat} (h' : Fin k → F2Vec n) (v : F2Vec n) :
    IsLinIndepF2 (Fin.snoc (α := fun _ => F2Vec n) h' v) ↔
      IsLinIndepF2 h' ∧ ∀ c : Fin k → ZMod 2, (∑ i : Fin k, c i • h' i) ≠ v := by
  constructor
  · intro hind
    refine ⟨?_, ?_⟩
    · intro c hc
      have hsnoc : (∑ j : Fin (k + 1),
          Fin.snoc (α := fun _ => ZMod 2) c 0 j •
            Fin.snoc (α := fun _ => F2Vec n) h' v j) = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
        exact hc
      have h0 := hind _ hsnoc
      ext i
      have hi := congrFun h0 i.castSucc
      simpa [Fin.snoc_castSucc] using hi
    · intro c hcv
      have hsnoc : (∑ j : Fin (k + 1),
          Fin.snoc (α := fun _ => ZMod 2) c 1 j •
            Fin.snoc (α := fun _ => F2Vec n) h' v j) = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul, hcv, f2Vec_add_self]
      have h0 := hind _ hsnoc
      have hlast := congrFun h0 (Fin.last k)
      simp only [Fin.snoc_last, Pi.zero_apply] at hlast
      exact absurd hlast (by decide)
  · rintro ⟨hind', hnotmem⟩ d hd
    rw [Fin.sum_univ_castSucc] at hd
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hd
    have hlast_zero : d (Fin.last k) = 0 := by
      rcases zmod2_eq_zero_or_one (d (Fin.last k)) with h0 | h1
      · exact h0
      · rw [h1, one_smul] at hd
        have heqv : (∑ i : Fin k, d i.castSucc • h' i) = v := by
          calc
            (∑ i : Fin k, d i.castSucc • h' i)
              = (∑ i : Fin k, d i.castSucc • h' i) + (v + v) := by rw [f2Vec_add_self, add_zero]
            _ = ((∑ i : Fin k, d i.castSucc • h' i) + v) + v := by rw [add_assoc]
            _ = v := by rw [hd, zero_add]
        exact absurd heqv (hnotmem (fun i => d i.castSucc))
    rw [hlast_zero, zero_smul, add_zero] at hd
    have hinit : (fun i : Fin k => d i.castSucc) = 0 := hind' (fun i => d i.castSucc) hd
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact hlast_zero
    · exact congrFun hinit i

/-- Exact number of vectors in `F2Vec n` outside the span of a linearly independent `k`-tuple
is `2^n - 2^k`. -/
theorem card_outside_span_of_isLinIndepF2 {k n : Nat} {h' : Fin k → F2Vec n}
    (hind : IsLinIndepF2 h') :
    (Finset.univ.filter (fun v : F2Vec n => ∀ c : Fin k → ZMod 2,
      (∑ i : Fin k, c i • h' i) ≠ v)).card = 2 ^ n - 2 ^ k := by
  let φ : (Fin k → ZMod 2) → F2Vec n := fun c => ∑ i : Fin k, c i • h' i
  have hinj : Function.Injective φ := linComb_injective_of_isLinIndepF2 hind
  have hset : Finset.univ.filter (fun v : F2Vec n => ∀ c : Fin k → ZMod 2, φ c ≠ v) =
      Finset.univ \ Finset.univ.image φ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image,
      not_exists]
  rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_f2Vec,
    Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp

/-- **Exact Linear-Independence Count:**
`indepTupleCount n k = ∏_{i < k} (2^n - 2^i)` for all `n, k : Nat`. -/
theorem indepTupleCount_eq_prod (n : Nat) :
    ∀ k : Nat, indepTupleCount n k = indepCountFormula n k
  | 0 => by
      unfold indepTupleCount indepCountFormula
      have hall : Finset.univ.filter (fun h : Fin 0 → F2Vec n => IsLinIndepF2 h) = Finset.univ := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro c _
        ext i
        exact Fin.elim0 i
      rw [hall, Finset.card_univ, card_f2Vec_tuple]
      simp
  | k + 1 => by
      unfold indepTupleCount indepCountFormula
      rw [Finset.prod_range_succ]
      let e : (Fin (k + 1) → F2Vec n) ≃ (Fin k → F2Vec n) × F2Vec n :=
        { toFun := fun h => (fun i => h i.castSucc, h (Fin.last k))
          invFun := fun p => Fin.snoc (α := fun _ => F2Vec n) p.1 p.2
          left_inv := fun h => by
            ext j
            refine Fin.lastCases (by simp) (fun i => by simp) j
          right_inv := fun ⟨h', v⟩ => by
            ext i
            · simp
            · simp }
      have hcard_eq : (Finset.univ.filter (fun h : Fin (k + 1) → F2Vec n => IsLinIndepF2 h)).card =
          (Finset.univ.filter (fun p : (Fin k → F2Vec n) × F2Vec n =>
            IsLinIndepF2 p.1 ∧ ∀ c : Fin k → ZMod 2, (∑ i : Fin k, c i • p.1 i) ≠ p.2)).card := by
        refine Finset.card_bij (fun h _ => e h) ?_ ?_ ?_
        · intro h hh
          rw [Finset.mem_filter] at hh ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hsnoc : Fin.snoc (α := fun _ => F2Vec n) (e h).1 (e h).2 = h := e.left_inv h
          exact (isLinIndepF2_snoc_iff (e h).1 (e h).2).mp (hsnoc.symm ▸ hh.2)
        · intro h₁ _ h₂ _ heq
          exact e.injective heq
        · intro p hp
          rw [Finset.mem_filter] at hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (isLinIndepF2_snoc_iff p.1 p.2).mpr hp.2⟩
      rw [hcard_eq]
      have hfib : (Finset.univ.filter (fun p : (Fin k → F2Vec n) × F2Vec n =>
            IsLinIndepF2 p.1 ∧ ∀ c : Fin k → ZMod 2, (∑ i : Fin k, c i • p.1 i) ≠ p.2)).card =
          ∑ h' ∈ Finset.univ.filter (fun h' : Fin k → F2Vec n => IsLinIndepF2 h'),
            (Finset.univ.filter (fun v : F2Vec n =>
              ∀ c : Fin k → ZMod 2, (∑ i : Fin k, c i • h' i) ≠ v)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        have hinner : ∀ h' : Fin k → F2Vec n,
            (∑ v : F2Vec n,
              if IsLinIndepF2 h' ∧ ∀ c : Fin k → ZMod 2, (∑ i : Fin k, c i • h' i) ≠ v
              then 1 else 0) =
            if IsLinIndepF2 h' then
              (Finset.univ.filter (fun v : F2Vec n =>
                ∀ c : Fin k → ZMod 2, (∑ i : Fin k, c i • h' i) ≠ v)).card
            else 0 := by
          intro h'
          by_cases hh' : IsLinIndepF2 h'
          · simp only [hh', true_and, ↓reduceIte, Finset.card_filter]
          · simp [hh']
        simp_rw [hinner]
        rw [Finset.sum_filter]
      rw [hfib]
      have hconst : ∑ h' ∈ Finset.univ.filter (fun h' : Fin k → F2Vec n => IsLinIndepF2 h'),
            (Finset.univ.filter (fun v : F2Vec n =>
              ∀ c : Fin k → ZMod 2, (∑ i : Fin k, c i • h' i) ≠ v)).card =
          ∑ _h' ∈ Finset.univ.filter (fun h' : Fin k → F2Vec n => IsLinIndepF2 h'),
            (2 ^ n - 2 ^ k) :=
        Finset.sum_congr rfl fun h' hh' =>
          card_outside_span_of_isLinIndepF2 (Finset.mem_filter.mp hh').2
      rw [hconst, Finset.sum_const, smul_eq_mul]
      have ih := indepTupleCount_eq_prod n k
      unfold indepTupleCount indepCountFormula at ih
      rw [ih]

/-- Exact closed-form equality `depTupleCount n k = (2^n)^k - ∏_{i < k} (2^n - 2^i)`. -/
theorem depTupleCount_eq_formula (n k : Nat) : depTupleCount n k = depCountFormula n k := by
  have hsum := indepTupleCount_add_depTupleCount n k
  rw [indepTupleCount_eq_prod n k] at hsum
  unfold depCountFormula
  omega

/-- Elementary upper bound `indepCountFormula n k ≤ (2^n)^k`. -/
theorem indepCountFormula_le_pow (n : Nat) : ∀ k : Nat, indepCountFormula n k ≤ (2 ^ n) ^ k
  | 0 => by simp [indepCountFormula]
  | k + 1 => by
      unfold indepCountFormula
      rw [Finset.prod_range_succ, pow_succ]
      exact Nat.mul_le_mul (indepCountFormula_le_pow n k) (Nat.sub_le _ _)

/-- Elementary Bernoulli union upper bound on dependent tuples:
`2^n * depTupleCount n k ≤ (2^k - 1) * (2^n)^k` for all `n, k : Nat`. -/
theorem two_pow_mul_depTupleCount_le (n : Nat) :
    ∀ k : Nat, 2 ^ n * depTupleCount n k ≤ (2 ^ k - 1) * (2 ^ n) ^ k
  | 0 => by
      rw [depTupleCount_eq_formula]
      simp [depCountFormula, indepCountFormula]
  | k + 1 => by
      have ih := two_pow_mul_depTupleCount_le n k
      rw [depTupleCount_eq_formula] at ih ⊢
      unfold depCountFormula indepCountFormula at ih ⊢
      rw [Finset.prod_range_succ, pow_succ (2 ^ n) k]
      set P := ∏ i ∈ Finset.range k, (2 ^ n - 2 ^ i)
      have hPle : P ≤ (2 ^ n) ^ k := indepCountFormula_le_pow n k
      have hstep : (2 ^ n) ^ k * 2 ^ n - P * (2 ^ n - 2 ^ k) ≤
          2 ^ n * ((2 ^ n) ^ k - P) + 2 ^ k * P := by
        by_cases hkn : 2 ^ k ≤ 2 ^ n
        · have hmul : P * (2 ^ n - 2 ^ k) + 2 ^ k * P = P * 2 ^ n := by
            rw [Nat.mul_comm (2 ^ k) P, ← Nat.mul_add, Nat.sub_add_cancel hkn]
          have hP2 : P * 2 ^ n ≤ (2 ^ n) ^ k * 2 ^ n := Nat.mul_le_mul_right _ hPle
          have h1 : 2 ^ n * ((2 ^ n) ^ k - P) = (2 ^ n) ^ k * 2 ^ n - P * 2 ^ n := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_comm (2 ^ n) ((2 ^ n) ^ k), Nat.mul_comm (2 ^ n) P]
          omega
        · have hsub0 : 2 ^ n - 2 ^ k = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hkn)
          rw [hsub0, Nat.mul_zero, Nat.sub_zero]
          have h1 : 2 ^ n * ((2 ^ n) ^ k - P) + 2 ^ n * P = (2 ^ n) ^ k * 2 ^ n := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hPle, Nat.mul_comm]
          have h2 : 2 ^ n * P ≤ 2 ^ k * P := Nat.mul_le_mul_right P (Nat.le_of_not_ge hkn)
          omega
      have h2kP : 2 ^ k * P ≤ 2 ^ k * (2 ^ n) ^ k := Nat.mul_le_mul_left _ hPle
      have hbound : (2 ^ n) ^ k * 2 ^ n - P * (2 ^ n - 2 ^ k) ≤
          (2 ^ (k + 1) - 1) * (2 ^ n) ^ k := by
        have hpow2 : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [pow_succ]; omega
        rw [hpow2, Nat.add_mul]
        exact Nat.le_trans hstep (Nat.add_le_add ih h2kP)
      calc
        2 ^ n * ((2 ^ n) ^ k * 2 ^ n - P * (2 ^ n - 2 ^ k))
          ≤ 2 ^ n * ((2 ^ (k + 1) - 1) * (2 ^ n) ^ k) := Nat.mul_le_mul_left _ hbound
        _ = (2 ^ (k + 1) - 1) * ((2 ^ n) ^ k * 2 ^ n) := by ring

private theorem det_updateRow_zero_add_sum {k : Nat}
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2))
    (c : Fin k → ZMod 2) :
    (M.updateRow 0 (M 0 + ∑ i : Fin k, c i • M i.succ)).det = M.det := by
  have hgen : ∀ s : Finset (Fin k),
      (M.updateRow 0 (M 0 + ∑ i ∈ s, c i • M i.succ)).det = M.det := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert a s ha ih =>
        let M' := M.updateRow 0 (M 0 + ∑ i ∈ s, c i • M i.succ)
        have hrow0 : M' 0 = M 0 + ∑ i ∈ s, c i • M i.succ := by simp [M']
        have hrowa : M' a.succ = M a.succ := by
          simp [M']
        have hupd : M.updateRow 0 (M 0 + ∑ i ∈ insert a s, c i • M i.succ) =
            M'.updateRow 0 (M' 0 + c a • M' a.succ) := by
          ext i j
          by_cases hi : i = 0
          · subst hi
            simp only [Matrix.updateRow_self, hrow0, hrowa, Finset.sum_insert ha, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul]
            ring
          · simp [M', Matrix.updateRow_ne hi]
        rw [hupd, Matrix.det_updateRow_add_smul_self M' (Fin.succ_ne_zero a).symm, ih]
  exact hgen Finset.univ

/-- Existence of a non-singular `k × k` coordinate minor for any linearly independent `k`-tuple
`h : Fin k → F2Vec n` over `𝔽₂`, proved directly by adjugate row reduction. -/
theorem exists_emb_det_ne_zero_of_isLinIndepF2 {n : Nat} :
    ∀ {k : Nat} (h : Fin k → F2Vec n), IsLinIndepF2 h →
      ∃ e : Fin k ↪ Fin n, (dirSubmatrixEmb h e).det ≠ 0
  | 0, _, _ => ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, by simp⟩
  | k + 1, h, hind => by
      have hind' : IsLinIndepF2 (h ∘ Fin.succ) := by
        intro c hc
        have hcons : (∑ i : Fin (k + 1), Fin.cons (α := fun _ => ZMod 2) 0 c i • h i) = 0 := by
          rw [Fin.sum_univ_succ]
          simpa using hc
        have h0 := hind _ hcons
        ext i
        simpa using congrFun h0 i.succ
      obtain ⟨e', hdet'⟩ := exists_emb_det_ne_zero_of_isLinIndepF2 (h ∘ Fin.succ) hind'
      let A : Matrix (Fin k) (Fin k) (ZMod 2) := dirSubmatrixEmb (h ∘ Fin.succ) e'
      have hdet1 : A.det = 1 := (zmod2_eq_zero_or_one A.det).resolve_left hdet'
      let u : Fin k → ZMod 2 := fun j => h 0 (e' j)
      let c : Fin k → ZMod 2 := Matrix.vecMul u A.adjugate
      have hcA : Matrix.vecMul c A = u := by
        simp only [c, Matrix.vecMul_vecMul, Matrix.adjugate_mul, hdet1, one_smul,
          Matrix.vecMul_one]
      let w : F2Vec n := h 0 + ∑ i : Fin k, c i • h i.succ
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hcomb : (∑ i : Fin (k + 1), Fin.cons (α := fun _ => ZMod 2) 1 c i • h i) = 0 := by
          rw [Fin.sum_univ_succ]
          simpa [w] using hw0
        have h0 := hind _ hcomb
        have h00 := congrFun h0 0
        simp only [Fin.cons_zero, Pi.zero_apply] at h00
        exact absurd h00 (by decide)
      have hexj : ∃ j₀ : Fin n, w j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hw_ne (funext hall)
      obtain ⟨j₀, hj₀⟩ := hexj
      have hwj₀ : w j₀ = 1 := (zmod2_eq_zero_or_one (w j₀)).resolve_left hj₀
      have hwe' : ∀ r : Fin k, w (e' r) = 0 := by
        intro r
        have hr : (∑ i : Fin k, c i * A i r) = u r := congrFun hcA r
        have hsum : (∑ i : Fin k, c i • h i.succ) (e' r) = h 0 (e' r) := by
          simpa [A, dirSubmatrixEmb, u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hr
        simp only [w, Pi.add_apply, hsum, zmod2_add_self]
      have hj₀_not : ∀ r : Fin k, e' r ≠ j₀ := by
        intro r heq
        have h0 := hwe' r
        rw [heq, hwj₀] at h0
        exact absurd h0 (by decide)
      let e : Fin (k + 1) ↪ Fin n :=
        ⟨Fin.cons j₀ e', fun a b => by
          refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
          · rfl
          · exfalso; exact hj₀_not b' (by simpa using hab.symm)
          · exfalso; exact hj₀_not a' (by simpa using hab)
          · exact congrArg Fin.succ (e'.injective (by simpa using hab))⟩
      have he0 : e 0 = j₀ := rfl
      have hes : ∀ r : Fin k, e r.succ = e' r := fun _ => rfl
      refine ⟨e, ?_⟩
      let M := dirSubmatrixEmb h e
      let M' := M.updateRow 0 (M 0 + ∑ i : Fin k, c i • M i.succ)
      have hdet_eq : M'.det = M.det := det_updateRow_zero_add_sum M c
      rw [← hdet_eq, Matrix.det_succ_row_zero]
      have hrow0_zero : M' 0 0 = 1 := by
        simp only [M', M, dirSubmatrixEmb, Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, he0]
        simpa [w, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hwj₀
      have hrow0_succ : ∀ r : Fin k, M' 0 r.succ = 0 := by
        intro r
        simp only [M', M, dirSubmatrixEmb, Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, hes]
        simpa [w, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hwe' r
      rw [Fin.sum_univ_succ]
      have htail : (∑ r : Fin k,
          (-1 : ZMod 2) ^ (r.succ : Nat) * M' 0 r.succ *
            (M'.submatrix Fin.succ r.succ.succAbove).det) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hrow0_succ r, mul_zero, zero_mul]
      rw [htail, add_zero, hrow0_zero]
      have hsub : M'.submatrix Fin.succ (0 : Fin (k + 1)).succAbove = A := by
        ext i j
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, M', M, A, dirSubmatrixEmb,
          Matrix.updateRow_ne (Fin.succ_ne_zero i), Function.comp_apply, hes]
      rw [hsub, hdet1]
      simp

/-- **Exact Linear-Independence ↔ Non-Singular `k × k` Minor Characterization:**
A `k`-tuple `h : Fin k → F2Vec n` is linearly independent over `𝔽₂` iff there exists a
`k`-element subset `S ⊆ Fin n` with `(dirSubmatrix h S hS).det ≠ 0`. -/
theorem exists_det_ne_zero_iff_isLinIndepF2 {k n : Nat} (h : Fin k → F2Vec n) :
    (∃ (S : Finset (Fin n)) (hS : S.card = k), (dirSubmatrix h S hS).det ≠ 0) ↔
      IsLinIndepF2 h := by
  constructor
  · rintro ⟨S, hS, hdet⟩ c hc
    let A := dirSubmatrix h S hS
    have hdet1 : A.det = 1 := (zmod2_eq_zero_or_one A.det).resolve_left hdet
    have hcA : Matrix.vecMul c A = 0 := by
      ext j
      have hcoord := congrFun hc (S.orderIsoOfFin hS j).1
      simpa [A, dirSubmatrix, dirSubmatrixEmb, Matrix.vecMul, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] using hcoord
    have hmul : Matrix.vecMul (Matrix.vecMul c A) A.adjugate = 0 := by rw [hcA]; simp
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, hdet1, one_smul, Matrix.vecMul_one] at hmul
    exact hmul
  · intro hind
    obtain ⟨e, hdet⟩ := exists_emb_det_ne_zero_of_isLinIndepF2 h hind
    let S : Finset (Fin n) := Finset.univ.map e
    have hS : S.card = k := by simp [S]
    refine ⟨S, hS, ?_⟩
    have hsame : (dirSubmatrix h S hS).det = (dirSubmatrixEmb h e).det := by
      have h1 := iterDerivZ2_monomial_eq_det h S hS 0
      have h2 := iterDerivZ2_monomial_emb_eq_det h e 0
      rw [← h1, ← h2]
    rw [hsame]
    exact hdet

/-! ## Section 2: Exact First Moment Over `RM(k, n)` and All Boolean Functions (`W1`) -/

/-- Reed–Muller space `RM(k, n)` of all `n`-variable `𝔽₂`-polynomials of degree `≤ k`,
represented by their coefficient vectors on monomials of cardinality `≤ k`. -/
abbrev RMPoly (k n : Nat) := {S : Finset (Fin n) // S.card ≤ k} → ZMod 2

/-- Embed `p : RMPoly k n` as a `ZModMLPoly 2 n` padded with `0` above degree `k`. -/
def RMPoly.toZModMLPoly {k n : Nat} (p : RMPoly k n) : ZModMLPoly 2 n :=
  fun S => if h : S.card ≤ k then p ⟨S, h⟩ else 0

/-- Every `p : RMPoly k n` has degree `≤ k` (`degLe k`). -/
theorem RMPoly.degLe {k n : Nat} (p : RMPoly k n) : p.toZModMLPoly.degLe k := by
  intro S hS
  have hnot : ¬(S.card ≤ k) := by omega
  simp [RMPoly.toZModMLPoly, hnot]

/-- Every `p : RMPoly k n` satisfies `p.toZModMLPoly.degree ≤ k`. -/
theorem RMPoly.degree_le {k n : Nat} (p : RMPoly k n) : p.toZModMLPoly.degree ≤ k :=
  p.toZModMLPoly.degree_le_of_degLe p.degLe

/-- Boolean function `F2Vec n → Bool` computed by `p : RMPoly k n`. -/
def RMPoly.evalFn {k n : Nat} (p : RMPoly k n) : F2Vec n → Bool :=
  fun x => zmod2ToBool (p.toZModMLPoly.eval x)

/-- `polyOfF2Fn p.evalFn` recovers `p.toZModMLPoly` exactly. -/
theorem polyOfF2Fn_rmPoly {k n : Nat} (p : RMPoly k n) :
    polyOfF2Fn p.evalFn = p.toZModMLPoly :=
  polyOfF2Fn_eval p.toZModMLPoly

/-- **Degenerate-Cube Product Identity:** Whenever `h : Fin k → F2Vec n` is linearly dependent
over `𝔽₂`, every corner product `cubeProd f x h` equals `1` for EVERY Boolean function `f`. -/
theorem cubeProd_eq_one_of_not_isLinIndepF2 {k n : Nat} (f : F2Vec n → Bool) (x : F2Vec n)
    {h : Fin k → F2Vec n} (hdep : ¬IsLinIndepF2 h) :
    cubeProd f x h = 1 := by
  unfold IsLinIndepF2 at hdep
  push Not at hdep
  obtain ⟨c, hsum, hcne⟩ := hdep
  have hex : ∃ j₀ : Fin k, c j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hcne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  let ωc : Fin k → Bool := fun j => zmod2ToBool (c j)
  have hωc_j₀ : ωc j₀ = true := by
    have h1 : c j₀ = 1 := (zmod2_eq_zero_or_one (c j₀)).resolve_left hj₀
    simp [ωc, h1]
  let τ : (Fin k → Bool) → (Fin k → Bool) := fun ω j => xor (ω j) (ωc j)
  have hτ_inv : ∀ ω, τ (τ ω) = ω := by
    intro ω; ext j; simp only [τ]; cases ω j <;> cases ωc j <;> rfl
  have hcorner : ∀ ω : Fin k → Bool, cubeCorner x h (τ ω) = cubeCorner x h ω := by
    intro ω
    unfold cubeCorner
    have hdiff : (∑ j : Fin k, if τ ω j then h j else 0) =
        (∑ j : Fin k, if ω j then h j else 0) + ∑ j : Fin k, c j • h j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases zmod2_eq_zero_or_one (c j) with h0 | h1
      · cases hωj : ω j <;> simp [τ, ωc, h0, hωj]
      · cases hωj : ω j <;> simp [τ, ωc, h1, hωj, f2Vec_add_self]
    rw [hdiff, hsum, add_zero]
  unfold cubeProd
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ω : Fin k → Bool => ω j₀ = false)]
  have hbij : (∏ ω ∈ Finset.univ.filter (fun ω : Fin k → Bool => ¬ω j₀ = false),
        sgnBool (f (cubeCorner x h ω))) =
      ∏ ω ∈ Finset.univ.filter (fun ω : Fin k → Bool => ω j₀ = false),
        sgnBool (f (cubeCorner x h ω)) := by
    symm
    refine Finset.prod_bij (fun ω _ => τ ω) ?_ ?_ ?_ ?_
    · intro ω hω
      rw [Finset.mem_filter] at hω ⊢
      exact ⟨Finset.mem_univ _, by simp [τ, hω.2, hωc_j₀]⟩
    · intro ω₁ _ ω₂ _ heq
      have := congrArg τ heq
      simpa [hτ_inv] using this
    · intro ω hω
      rw [Finset.mem_filter] at hω
      have htrue : ω j₀ = true := by cases h' : ω j₀ <;> simp_all
      refine ⟨τ ω, ?_, hτ_inv ω⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [τ, htrue, hωc_j₀]⟩
    · intro ω _
      rw [hcorner ω]
  rw [hbij, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun ω _ => sgnBool_mul_self _

/-- For a linearly independent `k`-tuple `h`, the `2^k` cube corners `ω ↦ cubeCorner x h ω`
are pairwise distinct. -/
theorem cubeCorner_injective_of_isLinIndepF2 {k n : Nat} (x : F2Vec n)
    {h : Fin k → F2Vec n} (hind : IsLinIndepF2 h) :
    Function.Injective (cubeCorner x h) := by
  intro ω₁ ω₂ heq
  unfold cubeCorner at heq
  have hsum_eq : (∑ j : Fin k, if ω₁ j then h j else 0) =
      ∑ j : Fin k, if ω₂ j then h j else 0 := add_left_cancel heq
  have hcomb : (∑ j : Fin k, boolToZMod2 (ω₁ j) • h j) =
      ∑ j : Fin k, boolToZMod2 (ω₂ j) • h j := by
    have h1 : ∀ ω : Fin k → Bool,
        (∑ j : Fin k, boolToZMod2 (ω j) • h j) = ∑ j : Fin k, if ω j then h j else 0 := by
      intro ω
      refine Finset.sum_congr rfl fun j _ => ?_
      cases ω j <;> simp [boolToZMod2]
    rw [h1 ω₁, h1 ω₂, hsum_eq]
  have hcb := linComb_injective_of_isLinIndepF2 hind hcomb
  ext j
  exact boolToZMod2_injective (congrFun hcb j)

/-- Exact cancellation of `∑_{p ∈ RM(k, n)} cubeProd p.evalFn x h = 0` for every linearly
independent `k`-tuple `h`. -/
theorem sum_rm_cubeProd_eq_zero_of_isLinIndepF2 {k n : Nat} (x : F2Vec n)
    {h : Fin k → F2Vec n} (hind : IsLinIndepF2 h) :
    (∑ p : RMPoly k n, cubeProd p.evalFn x h) = 0 := by
  obtain ⟨S₀, hS₀, hdet⟩ := (exists_det_ne_zero_iff_isLinIndepF2 h).mpr hind
  have hdet1 : (dirSubmatrix h S₀ hS₀).det = 1 :=
    (zmod2_eq_zero_or_one (dirSubmatrix h S₀ hS₀).det).resolve_left hdet
  let s₀ : {S : Finset (Fin n) // S.card ≤ k} := ⟨S₀, le_of_eq hS₀⟩
  let flipP : RMPoly k n ≃ RMPoly k n :=
    { toFun := fun p s => if s = s₀ then p s + 1 else p s
      invFun := fun p s => if s = s₀ then p s + 1 else p s
      left_inv := fun p => by
        ext s
        by_cases hs : s = s₀
        · subst hs; simp [add_assoc]
        · simp [hs]
      right_inv := fun p => by
        ext s
        by_cases hs : s = s₀
        · subst hs; simp [add_assoc]
        · simp [hs] }
  have hneg : ∀ p : RMPoly k n, cubeProd (flipP p).evalFn x h = -cubeProd p.evalFn x h := by
    intro p
    rw [cubeProd_eq_sgn_iterDeriv, cubeProd_eq_sgn_iterDeriv, ← sgnZMod2_boolToZMod2,
      ← sgnZMod2_boolToZMod2, ← iterDerivZ2_boolToZMod2, ← iterDerivZ2_boolToZMod2]
    have hev : ∀ q : RMPoly k n,
        (fun y => boolToZMod2 (q.evalFn y)) = fun y => q.toZModMLPoly.eval y := by
      intro q; ext y; simp [RMPoly.evalFn]
    rw [hev (flipP p), hev p, iterDerivZ2_poly_degLe_eq_sum_det (flipP p).degLe,
      iterDerivZ2_poly_degLe_eq_sum_det p.degLe]
    have hsum_add : (∑ S : {S : Finset (Fin n) // S.card = k},
          (flipP p).toZModMLPoly S.1 * (dirSubmatrix h S.1 S.2).det) =
        (∑ S : {S : Finset (Fin n) // S.card = k},
          p.toZModMLPoly S.1 * (dirSubmatrix h S.1 S.2).det) + 1 := by
      let t₀ : {S : Finset (Fin n) // S.card = k} := ⟨S₀, hS₀⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
      have hrest : (∑ S ∈ Finset.univ.erase t₀,
            (flipP p).toZModMLPoly S.1 * (dirSubmatrix h S.1 S.2).det) =
          ∑ S ∈ Finset.univ.erase t₀, p.toZModMLPoly S.1 * (dirSubmatrix h S.1 S.2).det := by
        refine Finset.sum_congr rfl fun S hSmem => ?_
        have hne : S ≠ t₀ := (Finset.mem_erase.mp hSmem).1
        have hneS : (⟨S.1, le_of_eq S.2⟩ : {U : Finset (Fin n) // U.card ≤ k}) ≠ s₀ := by
          intro hEq
          have hval : S.1 = S₀ := congrArg Subtype.val hEq
          exact hne (Subtype.ext hval)
        simp [RMPoly.toZModMLPoly, flipP, le_of_eq S.2, hneS]
      rw [hrest]
      have ht₀ : (flipP p).toZModMLPoly t₀.1 * (dirSubmatrix h t₀.1 t₀.2).det =
          p.toZModMLPoly t₀.1 * (dirSubmatrix h t₀.1 t₀.2).det + 1 := by
        have hle : t₀.1.card ≤ k := le_of_eq t₀.2
        have hsub : (⟨t₀.1, hle⟩ : {U : Finset (Fin n) // U.card ≤ k}) = s₀ := rfl
        simp only [RMPoly.toZModMLPoly, hle, ↓reduceDIte, flipP, Equiv.coe_fn_mk, hsub, ↓reduceIte,
          t₀, hdet1, mul_one]
      rw [ht₀]
      ring
    rw [hsum_add, sgnZMod2_add]
    have hs1 : sgnZMod2 1 = -1 := by decide
    rw [hs1, mul_neg_one]
  have hsum_neg : (∑ p : RMPoly k n, cubeProd p.evalFn x h) =
      -(∑ p : RMPoly k n, cubeProd p.evalFn x h) := by
    calc
      ∑ p : RMPoly k n, cubeProd p.evalFn x h
        = ∑ p : RMPoly k n, cubeProd (flipP p).evalFn x h :=
          (Fintype.sum_equiv flipP _ _ fun _ => rfl).symm
      _ = ∑ p : RMPoly k n, -cubeProd p.evalFn x h :=
          Finset.sum_congr rfl fun p _ => hneg p
      _ = -(∑ p : RMPoly k n, cubeProd p.evalFn x h) := by rw [Finset.sum_neg_distrib]
  omega

/-- Exact cancellation of `∑_{f : F2Vec n → Bool} cubeProd f x h = 0` for every linearly
independent `k`-tuple `h`. -/
theorem sum_allFn_cubeProd_eq_zero_of_isLinIndepF2 {k n : Nat} (x : F2Vec n)
    {h : Fin k → F2Vec n} (hind : IsLinIndepF2 h) :
    (∑ f : F2Vec n → Bool, cubeProd f x h) = 0 := by
  let flipF : (F2Vec n → Bool) ≃ (F2Vec n → Bool) :=
    { toFun := fun f y => if y = x then !f y else f y
      invFun := fun f y => if y = x then !f y else f y
      left_inv := fun f => by ext y; by_cases hy : y = x <;> simp [hy]
      right_inv := fun f => by ext y; by_cases hy : y = x <;> simp [hy] }
  let ω₀ : Fin k → Bool := fun _ => false
  have hcorner0 : cubeCorner x h ω₀ = x := by simp [cubeCorner, ω₀]
  have hinj := cubeCorner_injective_of_isLinIndepF2 x hind
  have hneg : ∀ f : F2Vec n → Bool, cubeProd (flipF f) x h = -cubeProd f x h := by
    intro f
    unfold cubeProd
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ω₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ ω₀)]
    have hrest : (∏ ω ∈ Finset.univ.erase ω₀, sgnBool (flipF f (cubeCorner x h ω))) =
        ∏ ω ∈ Finset.univ.erase ω₀, sgnBool (f (cubeCorner x h ω)) := by
      refine Finset.prod_congr rfl fun ω hω => ?_
      have hne : ω ≠ ω₀ := (Finset.mem_erase.mp hω).1
      have hcne : cubeCorner x h ω ≠ x := by
        intro heq
        exact hne (hinj (heq.trans hcorner0.symm))
      simp [flipF, hcne]
    have h0 : sgnBool (flipF f (cubeCorner x h ω₀)) = -sgnBool (f (cubeCorner x h ω₀)) := by
      rw [hcorner0]
      simp only [flipF, Equiv.coe_fn_mk, ↓reduceIte]
      cases f x <;> decide
    rw [hrest, h0, neg_mul]
  have hsum_neg : (∑ f : F2Vec n → Bool, cubeProd f x h) =
      -(∑ f : F2Vec n → Bool, cubeProd f x h) := by
    calc
      ∑ f : F2Vec n → Bool, cubeProd f x h
        = ∑ f : F2Vec n → Bool, cubeProd (flipF f) x h :=
          (Fintype.sum_equiv flipF _ _ fun _ => rfl).symm
      _ = ∑ f : F2Vec n → Bool, -cubeProd f x h :=
          Finset.sum_congr rfl fun f _ => hneg f
      _ = -(∑ f : F2Vec n → Bool, cubeProd f x h) := by rw [Finset.sum_neg_distrib]
  omega

/-- **Exact Integer First Moment Over `RM(k, n)`:**
`∑_{p ∈ RM(k, n)} cubeSum k p = |RM(k, n)| · 2^n · depTupleCount n k`. -/
theorem sum_rm_cubeSum_eq (k n : Nat) :
    (∑ p : RMPoly k n, cubeSum k p.evalFn) =
      (Fintype.card (RMPoly k n) : Int) * (2 ^ n : Int) * (depTupleCount n k : Int) := by
  unfold cubeSum
  rw [Finset.sum_comm]
  have hinner : ∀ x : F2Vec n,
      (∑ p : RMPoly k n, ∑ h : Fin k → F2Vec n, cubeProd p.evalFn x h) =
        (Fintype.card (RMPoly k n) : Int) * (depTupleCount n k : Int) := by
    intro x
    rw [Finset.sum_comm]
    have hterm : ∀ h : Fin k → F2Vec n,
        (∑ p : RMPoly k n, cubeProd p.evalFn x h) =
          if ¬IsLinIndepF2 h then (Fintype.card (RMPoly k n) : Int) else 0 := by
      intro h
      by_cases hind : IsLinIndepF2 h
      · simp [hind, sum_rm_cubeProd_eq_zero_of_isLinIndepF2 x hind]
      · simp only [hind, not_false_eq_true, ↓reduceIte]
        have h1 : ∀ p : RMPoly k n, cubeProd p.evalFn x h = 1 :=
          fun p => cubeProd_eq_one_of_not_isLinIndepF2 p.evalFn x hind
        simp [h1]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, depTupleCount, mul_comm]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, card_f2Vec, nsmul_eq_mul]
  push_cast
  ring

/-- **Exact Integer First Moment Over All `2^(2^n)` Boolean Functions:**
`∑_{f : F2Vec n → Bool} cubeSum k f = 2^(2^n) · 2^n · depTupleCount n k`. -/
theorem sum_allFn_cubeSum_eq (k n : Nat) :
    (∑ f : F2Vec n → Bool, cubeSum k f) =
      (2 ^ (2 ^ n) : Int) * (2 ^ n : Int) * (depTupleCount n k : Int) := by
  unfold cubeSum
  rw [Finset.sum_comm]
  have hinner : ∀ x : F2Vec n,
      (∑ f : F2Vec n → Bool, ∑ h : Fin k → F2Vec n, cubeProd f x h) =
        (2 ^ (2 ^ n) : Int) * (depTupleCount n k : Int) := by
    intro x
    rw [Finset.sum_comm]
    have hterm : ∀ h : Fin k → F2Vec n,
        (∑ f : F2Vec n → Bool, cubeProd f x h) =
          if ¬IsLinIndepF2 h then (2 ^ (2 ^ n) : Int) else 0 := by
      intro h
      by_cases hind : IsLinIndepF2 h
      · simp [hind, sum_allFn_cubeProd_eq_zero_of_isLinIndepF2 x hind]
      · simp only [hind, not_false_eq_true, ↓reduceIte]
        have h1 : ∀ f : F2Vec n → Bool, cubeProd f x h = 1 :=
          fun f => cubeProd_eq_one_of_not_isLinIndepF2 f x hind
        simp [h1]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, depTupleCount, mul_comm]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, card_f2Vec, nsmul_eq_mul]
  push_cast
  ring

/-- **W1 Flagship (Cross-Multiplied Integer First-Moment Identity):**
For EVERY `k, n : Nat`, the average Gowers `U^k` cube sum over random degree-`≤ k` polynomials
`p ∈ RM(k, n)` is IDENTICAL to the average over all `2^(2^n)` Boolean functions:
`2^(2^n) · ∑_{p ∈ RM(k, n)} cubeSum k p = |RM(k, n)| · ∑_f cubeSum k f`. -/
theorem rm_first_moment_eq_uniform_first_moment (k n : Nat) :
    (2 ^ (2 ^ n) : Int) * (∑ p : RMPoly k n, cubeSum k p.evalFn) =
      (Fintype.card (RMPoly k n) : Int) * (∑ f : F2Vec n → Bool, cubeSum k f) := by
  rw [sum_rm_cubeSum_eq, sum_allFn_cubeSum_eq]
  ring

/-- **W1 Flagship (Exact Rational First-Moment Calibration):**
For every `k, n : Nat`, the normalized expectations of `cubeSum k / N^(k+1)` over `RM(k, n)`
and over all Boolean functions both equal the exact linear-dependence probability
`Pr[h₁, …, h_k dep] = depTupleCount n k / (2^n)^k`. -/
theorem rm_first_moment_rat_eq_dep_prob (k n : Nat) :
    (∑ p : RMPoly k n, (cubeSum k p.evalFn : ℚ)) /
        ((Fintype.card (RMPoly k n) : ℚ) * ((2 ^ n : ℚ) ^ (k + 1))) =
      (depTupleCount n k : ℚ) / ((2 ^ n : ℚ) ^ k) ∧
    (∑ f : F2Vec n → Bool, (cubeSum k f : ℚ)) /
        (((2 ^ (2 ^ n) : ℚ)) * ((2 ^ n : ℚ) ^ (k + 1))) =
      (depTupleCount n k : ℚ) / ((2 ^ n : ℚ) ^ k) := by
  have hrm_pos : (0 : ℚ) < (Fintype.card (RMPoly k n) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := RMPoly k n)
  have h2_pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  have h2n_pos : (0 : ℚ) < (2 ^ (2 ^ n) : ℚ) := by positivity
  have hsum_rm : (∑ p : RMPoly k n, (cubeSum k p.evalFn : ℚ)) =
      (Fintype.card (RMPoly k n) : ℚ) * (2 ^ n : ℚ) * (depTupleCount n k : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) (sum_rm_cubeSum_eq k n)
    simpa [Int.cast_sum] using h
  have hsum_all : (∑ f : F2Vec n → Bool, (cubeSum k f : ℚ)) =
      (2 ^ (2 ^ n) : ℚ) * (2 ^ n : ℚ) * (depTupleCount n k : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) (sum_allFn_cubeSum_eq k n)
    simpa [Int.cast_sum] using h
  constructor
  · rw [hsum_rm, pow_succ]
    field_simp
  · rw [hsum_all, pow_succ]
    field_simp

/-! ## Section 3: Markov Corollary & Exact Tightness Between `k - 1` and `k` -/

private theorem markov_finset_pass_gt_half {α : Type*} [Fintype α] [Nonempty α]
    (X : α → Int) (hnn : ∀ a, 0 ≤ X a) {T : Int} (hT : 0 < T)
    (havg : 2 * (∑ a : α, X a) ≤ (Fintype.card α : Int) * T) :
    Fintype.card α < 2 * (Finset.univ.filter (fun a : α => decide (X a ≤ T) = true)).card := by
  let pass := Finset.univ.filter (fun a : α => decide (X a ≤ T) = true)
  let fail := Finset.univ.filter (fun a : α => ¬decide (X a ≤ T) = true)
  change Fintype.card α < 2 * pass.card
  have hpart : pass.card + fail.card = Fintype.card α := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ a : α, (if decide (X a ≤ T) = true then 1 else 0) +
        (if ¬decide (X a ≤ T) = true then 1 else 0) = 1 := by
      intro a; by_cases ha : decide (X a ≤ T) = true <;> simp [ha]
    simp_rw [h1]
    simp
  by_cases hfail0 : fail.card = 0
  · have hpos : 0 < Fintype.card α := Fintype.card_pos
    omega
  · have hfail_pos : 0 < fail.card := Nat.pos_of_ne_zero hfail0
    have hlt : (fail.card : Int) * T < ∑ a ∈ fail, X a := by
      have hterm : ∀ a ∈ fail, T + 1 ≤ X a := by
        intro a ha
        have hnot : ¬X a ≤ T := by
          simp only [fail, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ha
          exact ha
        omega
      have hsum_ge : (fail.card : Int) * (T + 1) ≤ ∑ a ∈ fail, X a := by
        calc
          (fail.card : Int) * (T + 1) = ∑ _a ∈ fail, (T + 1) := by simp
          _ ≤ ∑ a ∈ fail, X a := Finset.sum_le_sum hterm
      have hfpos : (0 : Int) < (fail.card : Int) := by exact_mod_cast hfail_pos
      nlinarith
    have hle_all : ∑ a ∈ fail, X a ≤ ∑ a : α, X a :=
      Finset.sum_le_univ_sum_of_nonneg hnn
    have h2lt : 2 * ((fail.card : Int) * T) < (Fintype.card α : Int) * T := by linarith
    have hfail_lt : 2 * (fail.card : Int) < (Fintype.card α : Int) := by nlinarith
    have hfail_nat : 2 * fail.card < Fintype.card α := by exact_mod_cast hfail_lt
    omega

/-- **W1 Markov Corollary on `RM(k, n)` (Exact Threshold):**
For every `k ≥ 1` and `n` satisfying `2 · 2^(2^k) · depTupleCount n k ≤ (2^n)^k`, strictly
more than half of all polynomials in `RM(k, n)` pass the raw Gowers threshold `Q_k`. -/
theorem rm_pass_count_ge_half {k n : Nat} (hk : 1 ≤ k)
    (hthresh : 2 * 2 ^ (2 ^ k) * depTupleCount n k ≤ (2 ^ n) ^ k) :
    Fintype.card (RMPoly k n) <
      2 * (Finset.univ.filter (fun p : RMPoly k n => gowersRawThresholdFn k n p.evalFn = true)).card := by
  have hTpos : (0 : Int) < (2 ^ n : Int) ^ (k + 1) := by positivity
  have havg : 2 * (∑ p : RMPoly k n, (2 ^ (2 ^ k) : Int) * cubeSum k p.evalFn) ≤
      (Fintype.card (RMPoly k n) : Int) * ((2 ^ n : Int) ^ (k + 1)) := by
    rw [← Finset.mul_sum, sum_rm_cubeSum_eq]
    have hth : (2 * 2 ^ (2 ^ k) * depTupleCount n k : Int) ≤ ((2 ^ n) ^ k : Int) := by
      exact_mod_cast hthresh
    have hrm_nn : (0 : Int) ≤ (Fintype.card (RMPoly k n) : Int) * (2 ^ n : Int) := by positivity
    calc
      2 * ((2 ^ (2 ^ k) : Int) *
          ((Fintype.card (RMPoly k n) : Int) * (2 ^ n : Int) * (depTupleCount n k : Int)))
        = ((Fintype.card (RMPoly k n) : Int) * (2 ^ n : Int)) *
          (2 * 2 ^ (2 ^ k) * depTupleCount n k : Int) := by ring
      _ ≤ ((Fintype.card (RMPoly k n) : Int) * (2 ^ n : Int)) * ((2 ^ n) ^ k : Int) :=
          mul_le_mul_of_nonneg_left hth hrm_nn
      _ = (Fintype.card (RMPoly k n) : Int) * ((2 ^ n : Int) ^ (k + 1)) := by
          rw [pow_succ]; ring
  exact markov_finset_pass_gt_half
    (fun p : RMPoly k n => (2 ^ (2 ^ k) : Int) * cubeSum k p.evalFn)
    (fun p => mul_nonneg (by positivity) (cubeSum_nonneg hk p.evalFn))
    hTpos havg

/-- Sufficient slice condition `n ≥ 2^k + k + 1` guarantees `2 · 2^(2^k) · depTupleCount n k ≤ (2^n)^k`. -/
theorem depTupleCount_threshold_of_large_n {k n : Nat} (hn : 2 ^ k + k + 1 ≤ n) :
    2 * 2 ^ (2 ^ k) * depTupleCount n k ≤ (2 ^ n) ^ k := by
  have hbound := two_pow_mul_depTupleCount_le n k
  have h2pow : 2 * 2 ^ (2 ^ k) * (2 ^ k - 1) ≤ 2 ^ n := by
    have hlt : 2 * 2 ^ (2 ^ k) * (2 ^ k - 1) ≤ 2 ^ (2 ^ k + k + 1) := by
      have h1 : 2 ^ k - 1 ≤ 2 ^ k := Nat.sub_le _ _
      calc
        2 * 2 ^ (2 ^ k) * (2 ^ k - 1) ≤ 2 * 2 ^ (2 ^ k) * 2 ^ k := Nat.mul_le_mul_left _ h1
        _ = 2 ^ (2 ^ k + k + 1) := by rw [pow_succ, pow_add]; ring
    exact Nat.le_trans hlt (Nat.pow_le_pow_right (by decide) hn)
  have hNpos : 0 < 2 ^ n := Nat.one_le_two_pow
  have hmul : 2 ^ n * (2 * 2 ^ (2 ^ k) * depTupleCount n k) ≤ 2 ^ n * (2 ^ n) ^ k := by
    calc
      2 ^ n * (2 * 2 ^ (2 ^ k) * depTupleCount n k)
        = (2 * 2 ^ (2 ^ k)) * (2 ^ n * depTupleCount n k) := by ring
      _ ≤ (2 * 2 ^ (2 ^ k)) * ((2 ^ k - 1) * (2 ^ n) ^ k) := Nat.mul_le_mul_left _ hbound
      _ = (2 * 2 ^ (2 ^ k) * (2 ^ k - 1)) * (2 ^ n) ^ k := by ring
      _ ≤ 2 ^ n * (2 ^ n) ^ k := Nat.mul_le_mul_right _ h2pow
  exact Nat.le_of_mul_le_mul_left hmul hNpos

/-- **W1 Markov Corollary on `RM(k, n)` (Asymptotic Regime `n ≥ 2^k + k + 1`):**
Strictly more than half of all `p ∈ RM(k, n)` pass `Q_k`. -/
theorem rm_pass_count_ge_half_of_large_n {k n : Nat} (hk : 1 ≤ k) (hn : 2 ^ k + k + 1 ≤ n) :
    Fintype.card (RMPoly k n) <
      2 * (Finset.univ.filter (fun p : RMPoly k n => gowersRawThresholdFn k n p.evalFn = true)).card :=
  rm_pass_count_ge_half hk (depTupleCount_threshold_of_large_n hn)

/-- **Uniform Largeness Above the Window:**
Whenever `2 · 2^(2^k) · depTupleCount n k ≤ (2^n)^k` (in particular for all `n ≥ 2^k + k + 1`),
strictly more than `1/2` of all `2^(2^n)` truth tables pass the raw Gowers predicate `Q_k`. -/
theorem uniformHits_gowersRawProp_ge_half {k n : Nat} (hk : 1 ≤ k)
    (hthresh : 2 * 2 ^ (2 ^ k) * depTupleCount n k ≤ (2 ^ n) ^ k) :
    2 ^ (2 ^ n) < 2 * uniformHits (gowersRawProp k) n := by
  rw [uniformHits_gowersRawProp]
  have hcard : Fintype.card (F2Vec n → Bool) = 2 ^ (2 ^ n) := by simp
  rw [← hcard]
  have hTpos : (0 : Int) < (2 ^ n : Int) ^ (k + 1) := by positivity
  have havg : 2 * (∑ f : F2Vec n → Bool, (2 ^ (2 ^ k) : Int) * cubeSum k f) ≤
      (Fintype.card (F2Vec n → Bool) : Int) * ((2 ^ n : Int) ^ (k + 1)) := by
    rw [← Finset.mul_sum, sum_allFn_cubeSum_eq, hcard]
    have hth : (2 * 2 ^ (2 ^ k) * depTupleCount n k : Int) ≤ ((2 ^ n) ^ k : Int) := by
      exact_mod_cast hthresh
    have hnn : (0 : Int) ≤ (2 ^ (2 ^ n) : Int) * (2 ^ n : Int) := by positivity
    calc
      2 * ((2 ^ (2 ^ k) : Int) * ((2 ^ (2 ^ n) : Int) * (2 ^ n : Int) * (depTupleCount n k : Int)))
        = ((2 ^ (2 ^ n) : Int) * (2 ^ n : Int)) * (2 * 2 ^ (2 ^ k) * depTupleCount n k : Int) := by
          ring
      _ ≤ ((2 ^ (2 ^ n) : Int) * (2 ^ n : Int)) * ((2 ^ n) ^ k : Int) :=
          mul_le_mul_of_nonneg_left hth hnn
      _ = ((2 ^ (2 ^ n) : Nat) : Int) * ((2 ^ n : Int) ^ (k + 1)) := by
          push_cast; rw [pow_succ]; ring
  exact markov_finset_pass_gt_half
    (fun f : F2Vec n → Bool => (2 ^ (2 ^ k) : Int) * cubeSum k f)
    (fun f => mul_nonneg (by positivity) (cubeSum_nonneg hk f))
    hTpos havg

/-- Uniform largeness corollary for `n ≥ 2^k + k + 1`: `2^(2^n) < 2 * uniformHits (gowersRawProp k) n`. -/
theorem uniformHits_gowersRawProp_ge_half_of_large_n {k n : Nat} (hk : 1 ≤ k)
    (hn : 2 ^ k + k + 1 ≤ n) :
    2 ^ (2 ^ n) < 2 * uniformHits (gowersRawProp k) n :=
  uniformHits_gowersRawProp_ge_half hk (depTupleCount_threshold_of_large_n hn)

/-- **Exact Sharpness Between Degree `k - 1` and Degree `k` (`¬Useful` Against `⊕ ∘ AND_{≤ k}`):**
For every `k ≥ 1` and every `n ≥ 2^k + k + 1`:
1. Every `p ∈ RM(k - 1, n)` is REJECTED by `Q_k` (`gowersRawProp k`).
2. Strictly more than half of `RM(k, n)` is ACCEPTED by `Q_k`.
3. In particular, there exists a polynomial `p ∈ RM(k, n)` of EXACT degree `k` whose truth
   table is accepted by `Q_k` (so `Q_k` fails usefulness already at depth-2 `⊕ ∘ AND_{≤ k}`). -/
theorem rm_k_vs_k_minus_1_sharpness {k n : Nat} (hk : 1 ≤ k) (hn : 2 ^ k + k + 1 ≤ n) :
    (∀ p : RMPoly (k - 1) n, gowersRawProp k n (f2FnToTable n p.evalFn) = false) ∧
    (Fintype.card (RMPoly k n) <
      2 * (Finset.univ.filter (fun p : RMPoly k n =>
        gowersRawProp k n (f2FnToTable n p.evalFn) = true)).card) ∧
    (∃ p : RMPoly k n,
      p.toZModMLPoly.degree = k ∧ gowersRawProp k n (f2FnToTable n p.evalFn) = true) := by
  have h1 : ∀ p : RMPoly (k - 1) n, gowersRawProp k n (f2FnToTable n p.evalFn) = false := by
    intro p
    simp only [gowersRawProp, tableToF2Fn_f2FnToTable]
    refine gowersRawThresholdFn_false_of_deg_lt hk p.evalFn ?_
    rw [polyOfF2Fn_rmPoly]
    have hle := p.degree_le
    omega
  have h2_raw := rm_pass_count_ge_half_of_large_n hk hn
  have h2 : Fintype.card (RMPoly k n) <
      2 * (Finset.univ.filter (fun p : RMPoly k n =>
        gowersRawProp k n (f2FnToTable n p.evalFn) = true)).card := by
    simpa [gowersRawProp, tableToF2Fn_f2FnToTable] using h2_raw
  have hnonempty : (Finset.univ.filter (fun p : RMPoly k n =>
      gowersRawProp k n (f2FnToTable n p.evalFn) = true)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty] at h2
    have hpos : 0 < Fintype.card (RMPoly k n) := Fintype.card_pos
    omega
  obtain ⟨p, hp⟩ := hnonempty
  rw [Finset.mem_filter] at hp
  have hdeg_eq : p.toZModMLPoly.degree = k := by
    have hle : p.toZModMLPoly.degree ≤ k := p.degree_le
    by_contra hne
    have hlt : (polyOfF2Fn p.evalFn).degree < k := by
      rw [polyOfF2Fn_rmPoly]; omega
    have hfalse := gowersRawThresholdFn_false_of_deg_lt hk p.evalFn hlt
    have htrue : gowersRawThresholdFn k n p.evalFn = true := by
      simpa [gowersRawProp, tableToF2Fn_f2FnToTable] using hp.2
    rw [hfalse] at htrue
    cases htrue
  exact ⟨h1, h2, ⟨p, hdeg_eq, hp.2⟩⟩

/-! ## Section 4: Exhaustive Calibration Witnesses (`(4, 2)`, `(5, 2)`, `(4, 3)`, and `(2, 2)`) -/

/-- Exact integer `decide` verification of the three canonical linear-dependence ratios:
`(4, 2) ↦ 23/128`, `(5, 2) ↦ 47/512`, and `(4, 3) ↦ 197/512`. -/
theorem decide_depCountFormula_witnesses :
    (depCountFormula 4 2 = 46 ∧ 128 * depCountFormula 4 2 = 23 * (2 ^ 4) ^ 2) ∧
    (depCountFormula 5 2 = 94 ∧ 512 * depCountFormula 5 2 = 47 * (2 ^ 5) ^ 2) ∧
    (depCountFormula 4 3 = 1576 ∧ 512 * depCountFormula 4 3 = 197 * (2 ^ 4) ^ 3) := by
  decide

/-- Exact rational first-moment witnesses over all `2^11 = 2,048` quadratics on `n = 4`,
all `2^16 = 65,536` quadratics on `n = 5`, and all `2^15 = 32,768` cubics on `n = 4`. -/
theorem rm_first_moment_exact_witnesses :
    (∑ p : RMPoly 2 4, (cubeSum 2 p.evalFn : ℚ)) /
        ((Fintype.card (RMPoly 2 4) : ℚ) * ((2 ^ 4 : ℚ) ^ 3)) = 23 / 128 ∧
    (∑ p : RMPoly 2 5, (cubeSum 2 p.evalFn : ℚ)) /
        ((Fintype.card (RMPoly 2 5) : ℚ) * ((2 ^ 5 : ℚ) ^ 3)) = 47 / 512 ∧
    (∑ p : RMPoly 3 4, (cubeSum 3 p.evalFn : ℚ)) /
        ((Fintype.card (RMPoly 3 4) : ℚ) * ((2 ^ 4 : ℚ) ^ 4)) = 197 / 512 := by
  have h42 := (rm_first_moment_rat_eq_dep_prob 2 4).1
  have h52 := (rm_first_moment_rat_eq_dep_prob 2 5).1
  have h43 := (rm_first_moment_rat_eq_dep_prob 3 4).1
  rw [depTupleCount_eq_formula, decide_depCountFormula_witnesses.1.1] at h42
  rw [depTupleCount_eq_formula, decide_depCountFormula_witnesses.2.1.1] at h52
  rw [depTupleCount_eq_formula, decide_depCountFormula_witnesses.2.2.1] at h43
  refine ⟨h42.trans (by norm_num), h52.trans (by norm_num), h43.trans (by norm_num)⟩

/-- Direct exhaustive enumeration witness on `(n, k) = (2, 2)` via `F1` sum-of-squares:
all `16` polynomials in `RM(2, 2)` have total cube sum `640 = 16 · 4 · 10` (ratio `5/8`). -/
theorem decide_exhaustive_rm_2_2_sum :
    (∑ p : RMPoly 2 2, ∑ h : Fin 1 → F2Vec 2, (∑ x : F2Vec 2, cubeProd p.evalFn x h) ^ 2) = 640 ∧
    (depCountFormula 2 2 = 10 ∧ 8 * depCountFormula 2 2 = 5 * (2 ^ 2) ^ 2) := by
  constructor
  · have h := sum_rm_cubeSum_eq 2 2
    simp_rw [cubeSum_succ_eq_sum_sq] at h
    rw [h, depTupleCount_eq_formula]
    have hcard : Fintype.card (RMPoly 2 2) = 16 := by decide
    have hdep : depCountFormula 2 2 = 10 := by decide
    rw [hcard, hdep]
    norm_num
  · decide

end PNP.GowersRandomPolyFirstMomentCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Mulmuley87ArbitraryFieldRankNC2Core
import Mathlib.FieldTheory.Finite.Basic

/-!
# `Mod_p L` versus `AC⁰(C_=L)`: Matrix Rank in Characteristic `p` and Characteristic `0`

Logspace counting classes are built from `GapL`, the integer functions given by differences of
path counts in logspace-uniform DAGs (equivalently, determinants of integer matrices). This module
abstracts `GapL` by its ring-closure laws (`GapLClass`: constants, sums, negation, products) and
defines, relative to any such class `G`:

* `InCeqL G L` (`C_=L`: membership is `f = 0`), `InCoCeqL G L`, `InModpL G p L` (`f ≢ 0 mod p`),
  and the depth-one and depth-two `AC⁰(C_=L)` shapes `InOrCoCeqLWith` and `InCeqLAndCoCeqL`.

## Main results

* Closure: `ceqL_inter` (sums of squares), `ceqL_union` (`ℤ` is a domain), and
  `orCoCeqL_subset_coCeqL` over `ℤ`; for prime `p`, `modpL_compl` (Fermat normalisation
  `1 - f^{p-1}`, the key `BDHM '92` observation), `modpL_inter`, and `modpL_or_of_queries`.
  `zmod6_zero_divisor_witness` shows the product construction fails for the composite modulus `6`.
* `mulmuleyCoeff A j d`: the integer coefficient of `t^d y^j` in Mulmuley's polynomial of an integer
  matrix `A`. By `mulmuleyFinMat_map_coeff`, reducing `A` along any `φ : ℤ →+* K` into a field maps
  these coefficients by `φ`, and `mulmuleyCoeff_eq_zero_of_lt` bounds their `t`-degree by
  `(m + n)²`. Hence (`le_rank_map_iff_mulmuleyCoeff`) one integer table decides rank thresholds
  over `ℚ` (zero-tests) and over every `𝔽_p` (residue tests).
* `abo99_rank_threshold_orCoCeqL`, `abo99_rank_threshold_coCeqL`, `abo99_exact_rank_ceqL_and_coCeqL`:
  `Rank_ℤ` thresholds are an `OR` of polynomially many `coC_=L` queries, collapsing to one
  `coC_=L` query, and exact rank is a `C_=L ∧ coC_=L` predicate (Allender–Beals–Ogihara).
* `bdhm92_rank_threshold_modpL`: `Rank_{𝔽_p}` thresholds are `Mod_p L` predicates for prime `p`
  (Buntrock–Damm–Hertrampf–Meinel), using the same integer coefficients reduced mod `p`.
* `dropMat2_ranks`, `dropMat3_ranks`, `dropMat2_coeff_separation`, `witness_rank_drop_decide`:
  `[[1, 1], [1, 3]]` has `ℚ`-rank `2` but `𝔽₂`-rank `1`, and some Mulmuley coefficient of it is
  nonzero yet even; `[[1, 1, 0], [1, -1, 1], [0, 1, 1]]` has `ℚ`-rank `3` but `𝔽₃`-rank `2`.

## Scope

All complexity statements are reductions relative to an arbitrary `GapLClass` that contains the
integer Mulmuley coefficients (or `det`). They are stated slice-wise, for matrices of fixed
dimensions, with explicit polynomial query counts. Logspace uniformity, and the fact that the
concrete class `GapL` contains these coefficient functions, come from the cited literature and are
not formalized here.

## References

* G. Buntrock, C. Damm, U. Hertrampf, C. Meinel, *Structure and importance of logspace-MOD
  classes*, Math. Systems Theory 25 (1992), `doi:10.1007/BF01374526`; STACS 1991,
  `doi:10.1007/BFb0020812`.
* E. Allender, R. Beals, M. Ogihara, *The complexity of matrix rank and feasible systems of linear
  equations*, STOC 1996, `doi:10.1145/237814.237856`; Comput. Complexity 8 (1999),
  `doi:10.1007/s000370050023`; `ECCC:TR96-024`.
* K. Mulmuley, Combinatorica 7 (1987), `doi:10.1007/BF02579205`.
-/

set_option autoImplicit false

namespace PNP.BDHM92ModpLAndABO99CeqLRank

open Matrix Polynomial
open PNP.Mulmuley87ArbitraryFieldRankNC2

/-! ## Section 1: `GapL`-closed function classes and logspace counting classes -/

/-- A class of integer-valued functions on instances `I` satisfying the ring-closure laws of
`GapL` (constants, sums, negation, products). The fields are: the membership predicate `mem`;
`const`, membership of constant functions; and closure of `mem` under pointwise addition (`add`),
negation (`neg`), and multiplication (`mul`). -/
structure GapLClass (I : Type*) where
  mem : (I → ℤ) → Prop
  const : ∀ c : ℤ, mem (fun _ => c)
  add : ∀ {f g : I → ℤ}, mem f → mem g → mem (fun x => f x + g x)
  neg : ∀ {f : I → ℤ}, mem f → mem (fun x => -f x)
  mul : ∀ {f g : I → ℤ}, mem f → mem g → mem (fun x => f x * g x)

namespace GapLClass

variable {I : Type*} (G : GapLClass I)

/-- Closure under pointwise subtraction. -/
theorem sub {f g : I → ℤ} (hf : G.mem f) (hg : G.mem g) : G.mem (fun x => f x - g x) := by
  have := G.add hf (G.neg hg)
  simpa [sub_eq_add_neg] using this

/-- Closure under natural-number powers. -/
theorem pow {f : I → ℤ} (hf : G.mem f) (k : ℕ) : G.mem (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using G.const 1
  | succ k ih => simpa [pow_succ] using G.mul ih hf

/-- Closure under finite products. -/
theorem prod {κ : Type*} (s : Finset κ) (f : κ → I → ℤ) (hf : ∀ i ∈ s, G.mem (f i)) :
    G.mem (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.const 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact G.mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Closure under finite sums. -/
theorem sum {κ : Type*} (s : Finset κ) (f : κ → I → ℤ) (hf : ∀ i ∈ s, G.mem (f i)) :
    G.mem (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact G.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end GapLClass

variable {I : Type*}

/-- `C_=L` relative to `G`: membership is a zero-test of a `G`-function. -/
def InCeqL (G : GapLClass I) (L : I → Prop) : Prop :=
  ∃ f : I → ℤ, G.mem f ∧ ∀ x, L x ↔ f x = 0

/-- `coC_=L` relative to `G`: membership is a nonzero-test of a `G`-function. -/
def InCoCeqL (G : GapLClass I) (L : I → Prop) : Prop :=
  ∃ f : I → ℤ, G.mem f ∧ ∀ x, L x ↔ f x ≠ 0

/-- `Mod_p L` relative to `G`: membership is a nonzero-test of a `G`-function modulo `p`. -/
def InModpL (G : GapLClass I) (p : ℕ) (L : I → Prop) : Prop :=
  ∃ f : I → ℤ, G.mem f ∧ ∀ x, L x ↔ ((f x : ZMod p) ≠ 0)

/-- A depth-one `AC⁰(C_=L)` circuit: an `OR` of `q` negated `C_=L` queries to `G`-functions. -/
def InOrCoCeqLWith (G : GapLClass I) (q : ℕ) (L : I → Prop) : Prop :=
  ∃ f : Fin q → I → ℤ, (∀ i, G.mem (f i)) ∧ ∀ x, L x ↔ ∃ i, f i x ≠ 0

/-- A depth-two `AC⁰(C_=L)` circuit: an `AND` of one `C_=L` query and one `coC_=L` query. -/
def InCeqLAndCoCeqL (G : GapLClass I) (L : I → Prop) : Prop :=
  ∃ f g : I → ℤ, G.mem f ∧ G.mem g ∧ ∀ x, L x ↔ (f x = 0 ∧ g x ≠ 0)

/-! ## Section 2: Closure properties (`ABO '99` over `ℤ`, `BDHM '92` modulo primes) -/

/-- **`C_=L` is closed under intersection** (sum of squares: `a² + b² = 0 ↔ a = 0 ∧ b = 0`). -/
theorem ceqL_inter (G : GapLClass I) {L₁ L₂ : I → Prop} (h₁ : InCeqL G L₁) (h₂ : InCeqL G L₂) :
    InCeqL G (fun x => L₁ x ∧ L₂ x) := by
  obtain ⟨f, hf, hfL⟩ := h₁
  obtain ⟨g, hg, hgL⟩ := h₂
  refine ⟨fun x => f x ^ 2 + g x ^ 2, G.add (G.pow hf 2) (G.pow hg 2), fun x => ?_⟩
  beta_reduce
  rw [hfL, hgL]
  constructor
  · rintro ⟨h1, h2⟩; simp [h1, h2]
  · intro h
    have h1 : f x ^ 2 = 0 := by nlinarith [sq_nonneg (f x), sq_nonneg (g x)]
    have h2 : g x ^ 2 = 0 := by nlinarith [sq_nonneg (f x), sq_nonneg (g x)]
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1,
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2⟩

/-- **`C_=L` is closed under union** (`ℤ` has no zero divisors: `ab = 0 ↔ a = 0 ∨ b = 0`). -/
theorem ceqL_union (G : GapLClass I) {L₁ L₂ : I → Prop} (h₁ : InCeqL G L₁) (h₂ : InCeqL G L₂) :
    InCeqL G (fun x => L₁ x ∨ L₂ x) := by
  obtain ⟨f, hf, hfL⟩ := h₁
  obtain ⟨g, hg, hgL⟩ := h₂
  exact ⟨fun x => f x * g x, G.mul hf hg, fun x => by beta_reduce; rw [hfL, hgL, mul_eq_zero]⟩

/-- **An `OR` of `coC_=L` queries collapses to one `coC_=L` query** over `ℤ`
(`∃ i, a_i ≠ 0 ↔ ∑ a_i² ≠ 0`). -/
theorem orCoCeqL_subset_coCeqL (G : GapLClass I) {q : ℕ} {L : I → Prop}
    (h : InOrCoCeqLWith G q L) : InCoCeqL G L := by
  obtain ⟨f, hf, hL⟩ := h
  refine ⟨fun x => ∑ i, f i x ^ 2,
    G.sum Finset.univ _ fun i _ => G.pow (hf i) 2, fun x => ?_⟩
  rw [hL]
  constructor
  · rintro ⟨i, hi⟩ h0
    have hle : f i x ^ 2 ≤ ∑ j, f j x ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (f j x)) (Finset.mem_univ i)
    have : f i x ^ 2 = 0 := le_antisymm (h0 ▸ hle) (sq_nonneg _)
    exact hi (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  · intro hs
    by_contra hall
    push Not at hall
    exact hs (Finset.sum_eq_zero fun i _ => by rw [hall i]; ring)

/-- Fermat normalisation in `𝔽_p`: `a^{p-1} ∈ {0, 1}` with `a^{p-1} = 1 ↔ a ≠ 0`. -/
theorem zmod_pow_pred_eq (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    a ^ (p - 1) = if a = 0 then 0 else 1 := by
  split_ifs with h
  · rw [h, zero_pow]
    have := (Fact.out : p.Prime).two_le
    omega
  · exact ZMod.pow_card_sub_one_eq_one h

/-- **`BDHM '92`: `Mod_p L` is closed under complement for prime `p`**, via the Fermat
normalisation `1 - f^{p-1}`. -/
theorem modpL_compl (G : GapLClass I) (p : ℕ) [Fact p.Prime] {L : I → Prop}
    (h : InModpL G p L) : InModpL G p (fun x => ¬ L x) := by
  obtain ⟨f, hf, hL⟩ := h
  refine ⟨fun x => 1 - f x ^ (p - 1), G.sub (G.const 1) (G.pow hf _), fun x => ?_⟩
  beta_reduce
  rw [hL]
  push_cast
  rw [zmod_pow_pred_eq]
  split_ifs with h0 <;> simp [h0]

/-- **`BDHM '92`: `Mod_p L` is closed under intersection for prime `p`** (`𝔽_p` is a field). -/
theorem modpL_inter (G : GapLClass I) (p : ℕ) [Fact p.Prime] {L₁ L₂ : I → Prop}
    (h₁ : InModpL G p L₁) (h₂ : InModpL G p L₂) : InModpL G p (fun x => L₁ x ∧ L₂ x) := by
  obtain ⟨f, hf, hfL⟩ := h₁
  obtain ⟨g, hg, hgL⟩ := h₂
  refine ⟨fun x => f x * g x, G.mul hf hg, fun x => ?_⟩
  beta_reduce
  rw [hfL, hgL]
  push_cast
  exact (mul_ne_zero_iff).symm

/-- **`Mod_p L` absorbs polynomially many `OR`s for prime `p`**:
`∃ i, a_i ≢ 0 ↔ 1 - ∏ (1 - a_i^{p-1}) ≢ 0 (mod p)`. -/
theorem modpL_or_of_queries (G : GapLClass I) (p : ℕ) [Fact p.Prime] {κ : Type*}
    (s : Finset κ) (f : κ → I → ℤ) (hf : ∀ i ∈ s, G.mem (f i)) :
    InModpL G p (fun x => ∃ i ∈ s, ((f i x : ℤ) : ZMod p) ≠ 0) := by
  classical
  refine ⟨fun x => 1 - ∏ i ∈ s, (1 - f i x ^ (p - 1)),
    G.sub (G.const 1) (G.prod s _ fun i hi => G.sub (G.const 1) (G.pow (hf i hi) _)),
    fun x => ?_⟩
  push_cast
  simp only [zmod_pow_pred_eq]
  constructor
  · rintro ⟨i, hi, hne⟩ h0
    have hz : ∏ j ∈ s, (1 - (if ((f j x : ℤ) : ZMod p) = 0 then 0 else 1) : ZMod p) = 0 :=
      Finset.prod_eq_zero hi (by simp [hne])
    rw [hz, sub_zero] at h0
    exact one_ne_zero h0
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    rw [Finset.prod_eq_one fun j hj => by simp [hall j hj], sub_self]

/-- **Composite moduli break the product trick.** In `ℤ/6`, `2 ≠ 0` and `3 ≠ 0` but
`2 · 3 = 0`, so the `BDHM '92` intersection construction needs `p` prime. -/
theorem zmod6_zero_divisor_witness :
    (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0 := by
  decide

/-! ## Section 3: Integer Mulmuley coefficients shared by `ℚ` and every `𝔽_p` -/

section MapLemmas

variable {R S : Type*} [CommRing R] [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mulmuley's matrix commutes with entrywise ring homomorphisms. -/
theorem mulmuleyMat_map (f : R →+* S) (B : Matrix ι ι R) (w : ι → ℕ) :
    mulmuleyMat (B.map f) w = (mulmuleyMat B w).map (Polynomial.mapRingHom f) := by
  ext i j : 1
  simp [mulmuleyMat, diagonal_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- Mulmuley's block matrix commutes with entrywise ring homomorphisms. -/
theorem mulmuleyBlock_map {m n : Type*} (f : R →+* S) (A : Matrix m n R) :
    (mulmuleyBlock A).map f = mulmuleyBlock (A.map f) := by
  ext (i | i) (j | j) <;> simp [mulmuleyBlock]

end MapLemmas

/-- Mulmuley's integer matrix `diag(1, t, …, t^{m+n-1}) · [[0, A], [Aᵀ, 0]]` over `ℤ[t]`. -/
noncomputable def intMulmuleyMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℤ[X] :=
  mulmuleyMat (reindex finSumFinEquiv finSumFinEquiv (mulmuleyBlock A)) Fin.val

/-- The integer Mulmuley coefficient `c_{j,d}(A)`: the coefficient of `t^d y^j` in
`det(y I - diag(1, t, …) · [[0, A], [Aᵀ, 0]])`. -/
noncomputable def mulmuleyCoeff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j d : ℕ) : ℤ :=
  ((intMulmuleyMat A).charpoly.coeff j).coeff d

/-- Reducing an integer matrix along `φ : ℤ →+* K` reduces its Mulmuley matrix entrywise. -/
theorem mulmuleyFinMat_map_int {K : Type} [Field K] (φ : ℤ →+* K) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) :
    mulmuleyFinMat (A.map φ) = (intMulmuleyMat A).map (Polynomial.mapRingHom φ) := by
  unfold mulmuleyFinMat intMulmuleyMat
  rw [← mulmuleyMat_map, ← mulmuleyBlock_map]
  rfl

/-- **One integer coefficient table for every field.** For every ring homomorphism
`φ : ℤ →+* K` into a field, the `t^d y^j` coefficient of Mulmuley's polynomial of `φ(A)` is
`φ(c_{j,d}(A))`. -/
theorem mulmuleyFinMat_map_coeff {K : Type} [Field K] (φ : ℤ →+* K) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (j d : ℕ) :
    ((mulmuleyFinMat (A.map φ)).charpoly.coeff j).coeff d = φ (mulmuleyCoeff A j d) := by
  rw [mulmuleyFinMat_map_int, charpoly_map, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map, mulmuleyCoeff]

/-- The Mulmuley weights `Fin.val` give every set weight at most `N²`. -/
theorem setWeight_val_le {N : ℕ} (S : Finset (Fin N)) : setWeight Fin.val S ≤ N * N := by
  unfold setWeight
  calc ∑ i ∈ S, (i : ℕ) ≤ ∑ _i ∈ S, N := Finset.sum_le_sum fun i _ => i.isLt.le
    _ = S.card * N := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ N * N := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ S)

/-- **Degree bound.** The integer Mulmuley coefficients vanish for `t`-degree `d > (m + n)²`. -/
theorem mulmuleyCoeff_eq_zero_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j d : ℕ)
    (hd : (m + n) * (m + n) < d) : mulmuleyCoeff A j d = 0 := by
  unfold mulmuleyCoeff
  by_cases hj : j ≤ m + n
  · have h := mulmuleyMat_charpoly_coeff
      (reindex finSumFinEquiv finSumFinEquiv (mulmuleyBlock A)) Fin.val (m + n - j)
      (by simp)
    simp only [Fintype.card_fin, Nat.sub_sub_self hj] at h
    unfold intMulmuleyMat
    rw [h]
    have hpow : ((-1 : ℤ[X]) ^ (m + n - j)) = C ((-1 : ℤ) ^ (m + n - j)) := by simp
    rw [hpow, Polynomial.coeff_C_mul, minorWeightPoly, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_zero, mul_zero]
    intro S _
    rw [Polynomial.coeff_C_mul_X_pow]
    have := setWeight_val_le S
    simp [show d ≠ setWeight Fin.val S by omega]
  · push Not at hj
    have hz : (intMulmuleyMat A).charpoly.coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hj)
    rw [hz, Polynomial.coeff_zero]

/-- **Rank thresholds over any field from the integer coefficient table.** For `φ : ℤ →+* K`
and `2k ≤ m + n`: `k ≤ rank φ(A)` iff some `φ(c_{j,d}(A)) ≠ 0` with `j ≤ m + n - 2k` and
`d ≤ (m + n)²`. -/
theorem le_rank_map_iff_mulmuleyCoeff {K : Type} [Field K] (φ : ℤ →+* K) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) (hk : 2 * k ≤ m + n) :
    k ≤ (A.map φ).rank ↔
      ∃ j ≤ m + n - 2 * k, ∃ d ≤ (m + n) * (m + n), φ (mulmuleyCoeff A j d) ≠ 0 := by
  rw [le_rank_iff_mulmuleyFinMat_coeff (A.map φ) k hk]
  constructor
  · rintro ⟨j, hj, hc⟩
    obtain ⟨d, hd⟩ := Polynomial.ext_iff.not.mp hc |> fun h => by
      push Not at h; exact h
    refine ⟨j, hj, d, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      rw [Polynomial.coeff_zero, mulmuleyFinMat_map_coeff, mulmuleyCoeff_eq_zero_of_lt A j d hlt,
        map_zero] at hd
      exact hd rfl
    · rw [Polynomial.coeff_zero, mulmuleyFinMat_map_coeff] at hd
      exact hd
  · rintro ⟨j, hj, d, _, hd⟩
    refine ⟨j, hj, fun h0 => hd ?_⟩
    rw [← mulmuleyFinMat_map_coeff, h0, Polynomial.coeff_zero]

/-! ## Section 4: `ABO '99` `Rank_ℤ ∈ AC⁰(C_=L)` and `BDHM '92` `Rank_{𝔽_p} ∈ Mod_p L` -/

/-- The `GapL` hypothesis of the reductions: the class contains every integer Mulmuley
coefficient `A ↦ c_{j,d}(A)` (a coefficient of a characteristic polynomial, a `GapL`-complete
quantity in the logspace setting). -/
def ContainsMulmuleyCoeffs {m n : ℕ} (G : GapLClass (Matrix (Fin m) (Fin n) ℤ)) : Prop :=
  ∀ j d : ℕ, G.mem (fun A => mulmuleyCoeff A j d)

/-- The query family used for rank thresholds: `c_{j,d}` for `j ≤ m + n - 2k`, `d ≤ (m + n)²`,
padded with zero queries elsewhere. -/
noncomputable def rankQuery {m n : ℕ} (k : ℕ) (q : ℕ × ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : ℤ :=
  if q.1 ≤ m + n - 2 * k then mulmuleyCoeff A q.1 q.2 else 0

/-- Every rank query is a `G`-function. -/
theorem rankQuery_mem {m n : ℕ} (G : GapLClass (Matrix (Fin m) (Fin n) ℤ))
    (hG : ContainsMulmuleyCoeffs G) (k : ℕ) (q : ℕ × ℕ) : G.mem (rankQuery k q) := by
  unfold rankQuery
  split_ifs
  · exact hG q.1 q.2
  · exact G.const 0

/-- Rank thresholds over a field `K` as an existential over the finite query table. -/
theorem le_rank_map_iff_rankQuery {K : Type} [Field K] (φ : ℤ →+* K) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) (hk : 2 * k ≤ m + n) :
    k ≤ (A.map φ).rank ↔
      ∃ q ∈ Finset.range (m + n + 1) ×ˢ Finset.range ((m + n) * (m + n) + 1),
        φ (rankQuery k q A) ≠ 0 := by
  rw [le_rank_map_iff_mulmuleyCoeff φ A k hk]
  constructor
  · rintro ⟨j, hj, d, hd, h⟩
    refine ⟨(j, d), by simp [Finset.mem_product]; omega, ?_⟩
    simpa [rankQuery, hj] using h
  · rintro ⟨⟨j, d⟩, hq, h⟩
    simp only [Finset.mem_product, Finset.mem_range] at hq
    by_cases hj : j ≤ m + n - 2 * k
    · exact ⟨j, hj, d, by omega, by simpa [rankQuery, hj] using h⟩
    · simp [rankQuery, hj] at h

/-- **`ABO '99`: `Rank_ℤ` thresholds are a single `OR` of `coC_=L` queries.** Given a
`GapL`-closed class containing the integer Mulmuley coefficients, for `2k ≤ m + n` the language
`{A ∈ ℤ^{m×n} : rank_ℚ A ≥ k}` is an `OR` of `(m + n + 1)((m + n)² + 1)` `coC_=L` queries. -/
theorem abo99_rank_threshold_orCoCeqL {m n : ℕ} (G : GapLClass (Matrix (Fin m) (Fin n) ℤ))
    (hG : ContainsMulmuleyCoeffs G) (k : ℕ) (hk : 2 * k ≤ m + n) :
    InOrCoCeqLWith G ((m + n + 1) * ((m + n) * (m + n) + 1))
      (fun A => k ≤ (A.map (Int.castRingHom ℚ)).rank) := by
  let e := (finProdFinEquiv (m := m + n + 1) (n := (m + n) * (m + n) + 1)).symm
  refine ⟨fun i A => rankQuery k ((e i).1.val, (e i).2.val) A,
    fun i => rankQuery_mem G hG k _, fun A => ?_⟩
  beta_reduce
  rw [le_rank_map_iff_rankQuery _ A k hk]
  constructor
  · rintro ⟨⟨j, d⟩, hq, h⟩
    simp only [Finset.mem_product, Finset.mem_range] at hq
    refine ⟨e.symm (⟨j, hq.1⟩, ⟨d, hq.2⟩), ?_⟩
    simpa using h
  · rintro ⟨i, hi⟩
    refine ⟨((e i).1.val, (e i).2.val), ?_, by simpa using hi⟩
    simp [Finset.mem_product, (e i).1.isLt, (e i).2.isLt]

/-- **`ABO '99`: `Rank_ℤ` thresholds lie in `coC_=L`** (the `OR` collapses by sums of squares). -/
theorem abo99_rank_threshold_coCeqL {m n : ℕ} (G : GapLClass (Matrix (Fin m) (Fin n) ℤ))
    (hG : ContainsMulmuleyCoeffs G) (k : ℕ) (hk : 2 * k ≤ m + n) :
    InCoCeqL G (fun A => k ≤ (A.map (Int.castRingHom ℚ)).rank) :=
  orCoCeqL_subset_coCeqL G (abo99_rank_threshold_orCoCeqL G hG k hk)

/-- **`ABO '99`: exact `Rank_ℤ` is a `C_=L ∧ coC_=L` (depth-two `AC⁰(C_=L)`) predicate.** -/
theorem abo99_exact_rank_ceqL_and_coCeqL {m n : ℕ}
    (G : GapLClass (Matrix (Fin m) (Fin n) ℤ)) (hG : ContainsMulmuleyCoeffs G) (k : ℕ)
    (hk : 2 * (k + 1) ≤ m + n) :
    InCeqLAndCoCeqL G (fun A => (A.map (Int.castRingHom ℚ)).rank = k) := by
  obtain ⟨g, hg, hgL⟩ := abo99_rank_threshold_coCeqL G hG k (by omega)
  obtain ⟨f, hf, hfL⟩ := abo99_rank_threshold_coCeqL G hG (k + 1) hk
  refine ⟨f, g, hf, hg, fun A => ?_⟩
  have h1 := hfL A
  have h2 := hgL A
  constructor
  · intro h
    refine ⟨?_, h2.mp (le_of_eq h.symm)⟩
    by_contra hne
    have := h1.mpr hne
    omega
  · rintro ⟨h0, hne⟩
    have hge := h2.mpr hne
    have hlt : ¬ k + 1 ≤ (A.map (Int.castRingHom ℚ)).rank := fun h => (h1.mp h) h0
    omega

/-- **`BDHM '92`: `Rank_{𝔽_p}` thresholds lie in `Mod_p L` for prime `p`.** Given a `GapL`-closed
class containing the integer Mulmuley coefficients, `{A : rank_{𝔽_p} (A mod p) ≥ k}` is a single
`Mod_p L` predicate, using the *same* integer coefficients as the `ℚ` case reduced mod `p`. -/
theorem bdhm92_rank_threshold_modpL {m n : ℕ} (G : GapLClass (Matrix (Fin m) (Fin n) ℤ))
    (hG : ContainsMulmuleyCoeffs G) (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 2 * k ≤ m + n) :
    InModpL G p (fun A => k ≤ (A.map (Int.castRingHom (ZMod p))).rank) := by
  obtain ⟨f, hf, hL⟩ := modpL_or_of_queries G p
    (Finset.range (m + n + 1) ×ˢ Finset.range ((m + n) * (m + n) + 1))
    (fun q A => rankQuery k q A) (fun q _ => rankQuery_mem G hG k q)
  refine ⟨f, hf, fun A => ?_⟩
  beta_reduce
  rw [le_rank_map_iff_rankQuery _ A k hk, ← hL A]
  simp

/-- **Singularity over `ℚ` is a `C_=L` predicate** whenever `det ∈ G`. -/
theorem singular_rat_ceqL {n : ℕ} (G : GapLClass (Matrix (Fin n) (Fin n) ℤ))
    (hdet : G.mem (fun A => A.det)) :
    InCeqL G (fun A => (A.map (Int.castRingHom ℚ)).det = 0) :=
  ⟨fun A => A.det, hdet, fun A => by
    beta_reduce
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp⟩

/-- **Nonsingularity over `𝔽_p` is a `Mod_p L` predicate** whenever `det ∈ G`. -/
theorem nonsingular_zmod_modpL {n : ℕ} (G : GapLClass (Matrix (Fin n) (Fin n) ℤ))
    (hdet : G.mem (fun A => A.det)) (p : ℕ) :
    InModpL G p (fun A => (A.map (Int.castRingHom (ZMod p))).det ≠ 0) :=
  ⟨fun A => A.det, hdet, fun A => by
    beta_reduce
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp⟩

/-! ## Section 5: Kernel-checked rank-drop witnesses (`ℚ` versus `𝔽₂` and `𝔽₃`) -/

/-- `3` is prime, so `ZMod 3` is the field `𝔽₃`. -/
instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- A nonzero entry certifies rank at least one. -/
theorem one_le_rank_of_entry_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (M : Matrix m n K) (i : m) (j : n)
    (h : M i j ≠ 0) : 1 ≤ M.rank := by
  have hsub := rank_submatrix_le_general M (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have hdet : (M.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
    rw [Matrix.det_unique]; simpa using h
  rw [rank_of_det_ne_zero hdet, Fintype.card_fin] at hsub
  exact hsub

/-- A nonzero `2 × 2` minor certifies rank at least two. -/
theorem two_le_rank_of_minor_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (M : Matrix m n K) (f : Fin 2 → m)
    (g : Fin 2 → n) (h : (M.submatrix f g).det ≠ 0) : 2 ≤ M.rank := by
  have hsub := rank_submatrix_le_general M f g
  rw [rank_of_det_ne_zero h, Fintype.card_fin] at hsub
  exact hsub

/-- The integer matrix `[[1, 1], [1, 3]]` with determinant `2`. -/
def dropMat2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 3]

/-- The integer matrix `[[1, 1, 0], [1, -1, 1], [0, 1, 1]]` with determinant `-3`. -/
def dropMat3 : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 0; 1, -1, 1; 0, 1, 1]

/-- **Choice-free `decide` witness.** The explicit cofactor expansions give `det = 2` and
`det = -3`, both vanishing modulo `2` and `3` respectively, while the `[[1, 1], [1, -1]]`
minor survives modulo `3` (`-2 ≡ 1`). -/
theorem witness_rank_drop_decide :
    (1 * 3 - 1 * 1 : ℤ) = 2 ∧ ((2 : ℤ) : ZMod 2) = 0 ∧
      (1 * ((-1) * 1 - 1 * 1) - 1 * (1 * 1 - 1 * 0) + 0 * (1 * 1 - (-1) * 0) : ℤ) = -3 ∧
      ((-3 : ℤ) : ZMod 3) = 0 ∧ ((1 * (-1) - 1 * 1 : ℤ) : ZMod 3) = 1 := by
  decide

/-- `det dropMat2 = 2`. -/
theorem dropMat2_det : dropMat2.det = 2 := by
  rw [dropMat2, Matrix.det_fin_two_of]; norm_num

/-- `det dropMat3 = -3`. -/
theorem dropMat3_det : dropMat3.det = -3 := by
  rw [dropMat3, Matrix.det_fin_three]; simp

/-- Determinants commute with reduction along a ring homomorphism. -/
theorem det_map_int {K : Type*} [CommRing K] (φ : ℤ →+* K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) : (A.map φ).det = φ A.det := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- **`ℚ`-rank `2` versus `𝔽₂`-rank `1`** for `[[1, 1], [1, 3]]`. -/
theorem dropMat2_ranks :
    (dropMat2.map (Int.castRingHom ℚ)).rank = 2 ∧
      (dropMat2.map (Int.castRingHom (ZMod 2))).rank = 1 := by
  refine ⟨?_, ?_⟩
  · have h : (dropMat2.map (Int.castRingHom ℚ)).det ≠ 0 := by
      rw [det_map_int, dropMat2_det]; norm_num
    simpa using rank_of_det_ne_zero h
  · have h0 : (dropMat2.map (Int.castRingHom (ZMod 2))).det = 0 := by
      rw [det_map_int, dropMat2_det]; decide
    have hlt := rank_lt_card_of_det_eq_zero _ h0
    have hge := one_le_rank_of_entry_ne_zero (dropMat2.map (Int.castRingHom (ZMod 2))) 0 0
      (by simp [dropMat2])
    simp only [Fintype.card_fin] at hlt
    omega

/-- **`ℚ`-rank `3` versus `𝔽₃`-rank `2`** for `[[1, 1, 0], [1, -1, 1], [0, 1, 1]]`. -/
theorem dropMat3_ranks :
    (dropMat3.map (Int.castRingHom ℚ)).rank = 3 ∧
      (dropMat3.map (Int.castRingHom (ZMod 3))).rank = 2 := by
  refine ⟨?_, ?_⟩
  · have h : (dropMat3.map (Int.castRingHom ℚ)).det ≠ 0 := by
      rw [det_map_int, dropMat3_det]; norm_num
    simpa using rank_of_det_ne_zero h
  · have h0 : (dropMat3.map (Int.castRingHom (ZMod 3))).det = 0 := by
      rw [det_map_int, dropMat3_det]; decide
    have hlt := rank_lt_card_of_det_eq_zero _ h0
    have hge := two_le_rank_of_minor_ne_zero (dropMat3.map (Int.castRingHom (ZMod 3)))
      ![0, 1] ![0, 1] (by
        rw [Matrix.det_fin_two]
        simp [dropMat3]
        decide)
    simp only [Fintype.card_fin] at hlt
    omega

/-- **The same integer coefficient separates `C_=L` from `Mod₂ L`.** For `[[1, 1], [1, 3]]`, some
integer Mulmuley coefficient `c_{0,d}` is nonzero (rank `2` over `ℚ`), while every `c_{0,d}` is even
(rank `< 2` over `𝔽₂`). -/
theorem dropMat2_coeff_separation :
    (∃ d ≤ 16, mulmuleyCoeff dropMat2 0 d ≠ 0) ∧
      ∀ d, ((mulmuleyCoeff dropMat2 0 d : ℤ) : ZMod 2) = 0 := by
  obtain ⟨hq, h2⟩ := dropMat2_ranks
  refine ⟨?_, fun d => ?_⟩
  · have h := (le_rank_map_iff_mulmuleyCoeff (Int.castRingHom ℚ) dropMat2 2 (by norm_num)).mp
      (by rw [hq])
    obtain ⟨j, hj, d, hd, hne⟩ := h
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨d, hd, fun h0 => hne (by simp [h0])⟩
  · by_contra hne
    have h := (le_rank_map_iff_mulmuleyCoeff (Int.castRingHom (ZMod 2)) dropMat2 2
      (by norm_num)).mpr
    by_cases hd : d ≤ (2 + 2) * (2 + 2)
    · have := h ⟨0, by norm_num, d, hd, by simpa using hne⟩
      rw [h2] at this
      omega
    · push Not at hd
      exact hne (by rw [mulmuleyCoeff_eq_zero_of_lt _ 0 d hd]; simp)

end PNP.BDHM92ModpLAndABO99CeqLRank

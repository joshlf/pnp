/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Nth

/-!
# Ben-Or–Tiwari (STOC 1988) Prime-Power Evaluation Core & Monomial Encoding

This module builds the arithmetic and multivariate-polynomial foundation for the deterministic
black-box sparse polynomial interpolation algorithm of Michael Ben-Or and Prasoon Tiwari,
*"A deterministic algorithm for sparse multivariate polynomial interpolation"*, *Proceedings of
the Twentieth Annual ACM Symposium on Theory of Computing (STOC 1988)*, pp. 301–309, 1988,
`doi:10.1145/62212.62241`:

1. **Sparsity of Multivariate Polynomials (`Section 1`):**
   - Defines `sparsity P := P.support.card` and `IsSparse P T := sparsity P ≤ T` for
     `P : MvPolynomial (Fin n) F`, together with closure and basic structural properties.

2. **Distinct Prime Tuples & Prime-Power Monomial Values (`Section 2`):**
   - Defines `IsPrimeTuple p` (an injective `Fin n → ℕ` tuple of prime numbers) and instantiates
     the canonical strictly increasing sequence `bt88Prime i := Nat.nth Nat.Prime i` and
     `bt88Primes n : Fin n → ℕ` (`2, 3, 5, 7, 11, …`), proving `bt88Primes_strictMono` and
     `bt88Primes_isPrimeTuple`.
   - Defines the monomial-value map `monVal p m := ∏ i : Fin n, (p i) ^ (m i)` and its field cast
     `monValCast F p m := (monVal p m : F)`.

3. **Fundamental Theorem of Arithmetic Injectivity & Computable Exponent Decoder (`Section 3`):**
   - Proves `(monVal p m).factorization (p i) = m i` (`factorization_monVal_apply`) and zero
     valuation outside the range of `p`.
   - Constructs a genuinely computable prime-valuation function `primeVal p v` and computable
     exponent decoder `decodeMonomial p v : Fin n →₀ ℕ` via bounded repeated division, proving
     `primeVal_eq_factorization` and the exact left-inverse identity
     `decodeMonomial_monVal : decodeMonomial p (monVal p m) = m`.
   - Derives the Fundamental Theorem of Arithmetic monomial injectivity theorems
     `bt88_monVal_injective`, `bt88_monVal_eq_iff`, and characteristic-zero cast injectivity
     `bt88_monValCast_injective`.

4. **Prime-Power Evaluation Map & Power-Sum Identity (`Section 4`):**
   - Defines evaluation points `primePowPoint F p k := fun i => (p i : F) ^ k`, single evaluations
     `evalPrimePow p P k`, and finite black-box evaluation traces `evalSeq p P m : Fin m → F`.
   - Proves the exact **Power-Sum Evaluation Identity (`bt88_eval_prime_powers`)**:
     `evalPrimePow p P k = ∑ m ∈ P.support, P.coeff m * (monVal p m : F) ^ k`, together with its
     indexed `Fin (sparsity P)` form (`bt88_eval_prime_powers_fin`) ready for Hankel factorization.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BT88PrimeEvaluationCore

open scoped BigOperators

/-! ## Section 1: Sparsity of Multivariate Polynomials -/

section Sparsity

/-- The exact sparsity (number of nonzero monomial terms) of a multivariate polynomial `P`. -/
noncomputable def sparsity {F : Type*} [CommSemiring F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) : ℕ :=
  P.support.card

/-- Predicate stating that `P` is `T`-sparse, i.e., has at most `T` nonzero monomials. -/
def IsSparse {F : Type*} [CommSemiring F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (T : ℕ) : Prop :=
  sparsity P ≤ T

/-- The zero polynomial has sparsity `0`. -/
@[simp] theorem sparsity_zero {F : Type*} [CommSemiring F] {n : ℕ} :
    sparsity (0 : MvPolynomial (Fin n) F) = 0 := by
  simp [sparsity]

/-- A polynomial has sparsity `0` if and only if it is the zero polynomial. -/
theorem sparsity_eq_zero_iff {F : Type*} [CommSemiring F] {n : ℕ}
    {P : MvPolynomial (Fin n) F} : sparsity P = 0 ↔ P = 0 := by
  simp [sparsity, Finset.card_eq_zero, MvPolynomial.support_eq_empty]

/-- The zero polynomial is `T`-sparse for every bound `T`. -/
theorem isSparse_zero {F : Type*} [CommSemiring F] {n : ℕ} (T : ℕ) :
    IsSparse (0 : MvPolynomial (Fin n) F) T := by
  simp [IsSparse]

/-- Monotonicity of `IsSparse` in the sparsity bound `T`. -/
theorem isSparse_mono {F : Type*} [CommSemiring F] {n : ℕ}
    {P : MvPolynomial (Fin n) F} {T₁ T₂ : ℕ} (h : IsSparse P T₁) (hle : T₁ ≤ T₂) :
    IsSparse P T₂ :=
  le_trans h hle

/-- Every single monomial `MvPolynomial.monomial m c` is `1`-sparse. -/
theorem isSparse_monomial {F : Type*} [CommSemiring F] {n : ℕ}
    (m : Fin n →₀ ℕ) (c : F) : IsSparse (MvPolynomial.monomial m c) 1 := by
  classical
  unfold IsSparse sparsity
  exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)

/-- The sum of a `T₁`-sparse and a `T₂`-sparse polynomial is `(T₁ + T₂)`-sparse. -/
theorem isSparse_add {F : Type*} [CommSemiring F] {n : ℕ}
    {P Q : MvPolynomial (Fin n) F} {T₁ T₂ : ℕ} (hP : IsSparse P T₁) (hQ : IsSparse Q T₂) :
    IsSparse (P + Q) (T₁ + T₂) := by
  classical
  unfold IsSparse sparsity at *
  calc
    (P + Q).support.card ≤ (P.support ∪ Q.support).card :=
      Finset.card_le_card MvPolynomial.support_add
    _ ≤ P.support.card + Q.support.card := Finset.card_union_le _ _
    _ ≤ T₁ + T₂ := Nat.add_le_add hP hQ

/-- Negating a polynomial preserves its sparsity. -/
@[simp] theorem sparsity_neg {F : Type*} [CommRing F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) : sparsity (-P) = sparsity P := by
  unfold sparsity
  congr 1
  ext m
  simp [MvPolynomial.mem_support_iff]

/-- The difference of a `T₁`-sparse and a `T₂`-sparse polynomial is `(T₁ + T₂)`-sparse. -/
theorem isSparse_sub {F : Type*} [CommRing F] {n : ℕ}
    {P Q : MvPolynomial (Fin n) F} {T₁ T₂ : ℕ} (hP : IsSparse P T₁) (hQ : IsSparse Q T₂) :
    IsSparse (P - Q) (T₁ + T₂) := by
  rw [sub_eq_add_neg]
  apply isSparse_add hP
  simpa [IsSparse] using hQ

/-- Every polynomial supported inside a finset `S` of cardinality `≤ T` is `T`-sparse. -/
theorem isSparse_of_support_subset {F : Type*} [CommSemiring F] {n : ℕ}
    {P : MvPolynomial (Fin n) F} {S : Finset (Fin n →₀ ℕ)} {T : ℕ}
    (hsub : P.support ⊆ S) (hcard : S.card ≤ T) : IsSparse P T :=
  le_trans (Finset.card_le_card hsub) hcard

end Sparsity

/-! ## Section 2: Distinct Prime Tuples & Prime-Power Monomial Values -/

section PrimeTuples

/-- A tuple `p : Fin n → ℕ` of pairwise distinct prime numbers. -/
def IsPrimeTuple {n : ℕ} (p : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, (p i).Prime) ∧ Function.Injective p

/-- The `i`-th prime number (`0`-indexed: `2, 3, 5, 7, 11, …`). -/
noncomputable def bt88Prime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

/-- Canonical tuple of the first `n` prime numbers `p_0 < p_1 < … < p_{n-1}`. -/
noncomputable def bt88Primes (n : ℕ) : Fin n → ℕ :=
  fun i => bt88Prime i.val

/-- Every entry `bt88Prime i` is prime. -/
theorem bt88Prime_prime (i : ℕ) : (bt88Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

/-- `bt88Prime` is strictly increasing. -/
theorem bt88Prime_strictMono : StrictMono bt88Prime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Every entry `bt88Prime i` is at least `2`. -/
theorem bt88Prime_two_le (i : ℕ) : 2 ≤ bt88Prime i :=
  (bt88Prime_prime i).two_le

/-- Every entry `bt88Prime i` is strictly positive. -/
theorem bt88Prime_pos (i : ℕ) : 0 < bt88Prime i :=
  (bt88Prime_prime i).pos

/-- The canonical prime tuple `bt88Primes n` is strictly increasing. -/
theorem bt88Primes_strictMono (n : ℕ) : StrictMono (bt88Primes n) :=
  fun _ _ h => bt88Prime_strictMono h

/-- The canonical prime tuple `bt88Primes n` satisfies `IsPrimeTuple`. -/
theorem bt88Primes_isPrimeTuple (n : ℕ) : IsPrimeTuple (bt88Primes n) :=
  ⟨fun i => bt88Prime_prime i.val, (bt88Primes_strictMono n).injective⟩

/-- Concrete value: the `0`-th canonical prime is `2`. -/
@[simp] theorem bt88Prime_zero : bt88Prime 0 = 2 :=
  Nat.nth_prime_zero_eq_two

/-- Concrete value: the `1`-st canonical prime is `3`. -/
@[simp] theorem bt88Prime_one : bt88Prime 1 = 3 :=
  Nat.nth_prime_one_eq_three

/-- Concrete value: the `2`-nd canonical prime is `5`. -/
@[simp] theorem bt88Prime_two : bt88Prime 2 = 5 :=
  Nat.nth_prime_two_eq_five

/-- Concrete value: the `3`-rd canonical prime is `7`. -/
@[simp] theorem bt88Prime_three : bt88Prime 3 = 7 :=
  Nat.nth_prime_three_eq_seven

/-- Every prime tuple has strictly positive entries. -/
theorem IsPrimeTuple.pos {n : ℕ} {p : Fin n → ℕ} (hp : IsPrimeTuple p) (i : Fin n) :
    0 < p i :=
  (hp.1 i).pos

/-- Every prime tuple has entries `≥ 2`. -/
theorem IsPrimeTuple.two_le {n : ℕ} {p : Fin n → ℕ} (hp : IsPrimeTuple p) (i : Fin n) :
    2 ≤ p i :=
  (hp.1 i).two_le

/-- The natural-number **monomial value** `∏ i, (p i) ^ (m i)` assigned to exponent vector
`m : Fin n →₀ ℕ` under prime tuple `p : Fin n → ℕ`. -/
def monVal {n : ℕ} (p : Fin n → ℕ) (m : Fin n →₀ ℕ) : ℕ :=
  ∏ i : Fin n, (p i) ^ (m i)

/-- The cast of `monVal p m` into an arbitrary semiring `F`. -/
def monValCast (F : Type*) [Semiring F] {n : ℕ} (p : Fin n → ℕ) (m : Fin n →₀ ℕ) : F :=
  (monVal p m : F)

/-- The constant monomial `0` maps to monomial value `1`. -/
@[simp] theorem monVal_zero {n : ℕ} (p : Fin n → ℕ) : monVal p 0 = 1 := by
  simp [monVal]

/-- Monomial values multiply when exponent vectors add (`monVal p (m₁ + m₂) = monVal p m₁ * monVal p m₂`). -/
theorem monVal_add {n : ℕ} (p : Fin n → ℕ) (m₁ m₂ : Fin n →₀ ℕ) :
    monVal p (m₁ + m₂) = monVal p m₁ * monVal p m₂ := by
  simp only [monVal, Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Single-variable monomial `X_i^e` maps to `(p i)^e`. -/
theorem monVal_single {n : ℕ} (p : Fin n → ℕ) (i : Fin n) (e : ℕ) :
    monVal p (Finsupp.single i e) = (p i) ^ e := by
  unfold monVal
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_eq_of_ne hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- For any positive tuple `p`, every monomial value `monVal p m` is strictly positive. -/
theorem monVal_pos {n : ℕ} {p : Fin n → ℕ} (hpos : ∀ i, 0 < p i) (m : Fin n →₀ ℕ) :
    0 < monVal p m := by
  unfold monVal
  exact Finset.prod_pos fun i _ => pow_pos (hpos i) (m i)

/-- For any prime tuple `p`, every monomial value `monVal p m` is nonzero. -/
theorem monVal_ne_zero {n : ℕ} {p : Fin n → ℕ} (hp : IsPrimeTuple p) (m : Fin n →₀ ℕ) :
    monVal p m ≠ 0 :=
  Nat.ne_of_gt (monVal_pos hp.pos m)

/-- Over a characteristic-zero nontrivial semiring `F`, `monValCast F p m ≠ 0`. -/
theorem monValCast_ne_zero {F : Type*} [Semiring F] [CharZero F] {n : ℕ}
    {p : Fin n → ℕ} (hp : IsPrimeTuple p) (m : Fin n →₀ ℕ) :
    monValCast F p m ≠ 0 := by
  unfold monValCast
  exact Nat.cast_ne_zero.mpr (monVal_ne_zero hp m)

end PrimeTuples

/-! ## Section 3: Fundamental Theorem of Arithmetic Injectivity & Computable Exponent Decoder -/

section FundamentalTheoremOfArithmetic

/-- Exact prime-factorization formula for `monVal p m`: for every `i : Fin n`, the exponent of
`p i` in the prime factorization of `monVal p m` is precisely `m i`. -/
theorem factorization_monVal_apply {n : ℕ} {p : Fin n → ℕ} (hp : IsPrimeTuple p)
    (m : Fin n →₀ ℕ) (i : Fin n) :
    (monVal p m).factorization (p i) = m i := by
  unfold monVal
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin n)), (p j) ^ (m j) ≠ 0 :=
    fun j _ => pow_ne_zero _ (Nat.ne_of_gt (hp.pos j))
  rw [Nat.factorization_prod hne]
  simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [(hp.1 i).factorization_self, mul_one]
  · intro j _ hji
    have hpne : p i ≠ p j := fun h => hji (hp.2 h).symm
    rw [(hp.1 j).factorization, Finsupp.single_eq_of_ne hpne, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Any prime `q` not appearing in the tuple `p` has exponent `0` in `monVal p m`. -/
theorem factorization_monVal_apply_of_not_mem {n : ℕ} {p : Fin n → ℕ} (hp : IsPrimeTuple p)
    (m : Fin n →₀ ℕ) {q : ℕ} (hq : ∀ j : Fin n, p j ≠ q) :
    (monVal p m).factorization q = 0 := by
  unfold monVal
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin n)), (p j) ^ (m j) ≠ 0 :=
    fun j _ => pow_ne_zero _ (Nat.ne_of_gt (hp.pos j))
  rw [Nat.factorization_prod hne]
  simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(hp.1 j).factorization, Finsupp.single_eq_of_ne (hq j).symm, mul_zero]

/-- Bounded repeated division extracting the exponent of `p` dividing `v` using `fuel` steps. -/
def primeValAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, v => if 2 ≤ p ∧ p ∣ v then 1 + primeValAux p fuel (v / p) else 0

/-- Computable `p`-adic valuation on `ℕ`: returns the exact exponent of prime `p` dividing `v`
for `v > 0` (and `0` when `v = 0` or `p < 2`). -/
def primeVal (p v : ℕ) : ℕ :=
  primeValAux p v v

/-- Whenever `fuel ≥ v` and `v > 0`, `primeValAux p fuel v` equals `v.factorization p` for prime `p`. -/
theorem primeValAux_eq_factorization {p : ℕ} (hp : p.Prime) :
    ∀ (v fuel : ℕ), 0 < v → v ≤ fuel → primeValAux p fuel v = v.factorization p := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro fuel hv hle
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le hv hle))
    unfold primeValAux
    by_cases hdvd : p ∣ v
    · have h2 : 2 ≤ p := hp.two_le
      simp only [h2, hdvd, and_self, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hdvd
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hv
        · exact hk
      have hk_lt : k < p * k := by
        have h1 : 1 < p := hp.one_lt
        simpa using Nat.mul_lt_mul_of_pos_right h1 hk_pos
      have hk_le : k ≤ fuel' := Nat.le_of_lt_succ (lt_of_lt_of_le hk_lt hle)
      have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp.pos
      rw [hdiv, ih k hk_lt fuel' hk_pos hk_le]
      rw [Nat.factorization_mul hp.ne_zero (Nat.ne_of_gt hk_pos), Finsupp.add_apply,
        hp.factorization_self]
    · simp only [hdvd, and_false, ↓reduceIte]
      exact (Nat.factorization_eq_zero_of_not_dvd hdvd).symm

/-- For every prime `p` and positive natural number `v`, the computable function `primeVal p v`
agrees with `v.factorization p`. -/
theorem primeVal_eq_factorization {p v : ℕ} (hp : p.Prime) (hv : 0 < v) :
    primeVal p v = v.factorization p :=
  primeValAux_eq_factorization hp v v hv (le_refl v)

/-- Computable exponent decoder: given prime tuple `p : Fin n → ℕ` and positive integer `v : ℕ`,
extracts the monomial exponent vector `i ↦ primeVal (p i) v : Fin n →₀ ℕ`. -/
def decodeMonomial {n : ℕ} (p : Fin n → ℕ) (v : ℕ) : Fin n →₀ ℕ where
  support := Finset.univ.filter fun i => primeVal (p i) v ≠ 0
  toFun := fun i => primeVal (p i) v
  mem_support_toFun := by
    intro i
    simp

/-- Pointwise evaluation of `decodeMonomial p v`. -/
@[simp] theorem decodeMonomial_apply {n : ℕ} (p : Fin n → ℕ) (v : ℕ) (i : Fin n) :
    decodeMonomial p v i = primeVal (p i) v :=
  rfl

/-- **Exact Computable Decoder Left-Inverse (`decodeMonomial_monVal`):**
For any distinct prime tuple `p` and any exponent vector `m : Fin n →₀ ℕ`, `decodeMonomial p`
recovers `m` identically from `monVal p m`. -/
theorem decodeMonomial_monVal {n : ℕ} {p : Fin n → ℕ} (hp : IsPrimeTuple p)
    (m : Fin n →₀ ℕ) : decodeMonomial p (monVal p m) = m := by
  ext i
  rw [decodeMonomial_apply, primeVal_eq_factorization (hp.1 i) (monVal_pos hp.pos m)]
  exact factorization_monVal_apply hp m i

/-- **Fundamental Theorem of Arithmetic Monomial Injectivity (`bt88_monVal_injective`):**
For any tuple `p : Fin n → ℕ` of distinct primes, `m ↦ ∏ i, (p i) ^ (m i)` is injective on
`Fin n →₀ ℕ`. -/
theorem bt88_monVal_injective {n : ℕ} {p : Fin n → ℕ} (hp : IsPrimeTuple p) :
    Function.Injective (monVal p) := by
  intro m₁ m₂ h
  have h' := congrArg (decodeMonomial p) h
  rwa [decodeMonomial_monVal hp, decodeMonomial_monVal hp] at h'

/-- Bi-implication form of Fundamental Theorem of Arithmetic monomial injectivity. -/
theorem bt88_monVal_eq_iff {n : ℕ} {p : Fin n → ℕ} (hp : IsPrimeTuple p)
    (m₁ m₂ : Fin n →₀ ℕ) : monVal p m₁ = monVal p m₂ ↔ m₁ = m₂ :=
  (bt88_monVal_injective hp).eq_iff

/-- Over any characteristic-zero semiring `F`, the cast monomial value map `monValCast F p` is
injective on `Fin n →₀ ℕ`. -/
theorem bt88_monValCast_injective {F : Type*} [Semiring F] [CharZero F] {n : ℕ}
    {p : Fin n → ℕ} (hp : IsPrimeTuple p) : Function.Injective (monValCast F p) := by
  intro m₁ m₂ h
  exact bt88_monVal_injective hp (Nat.cast_injective h)

/-- A natural number `v` is `p`-smooth (lies in the image of `monVal p`) if and only if
`0 < v` and re-encoding `decodeMonomial p v` returns `v`. -/
theorem exists_monVal_eq_iff {n : ℕ} {p : Fin n → ℕ} (hp : IsPrimeTuple p) (v : ℕ) :
    (∃ m : Fin n →₀ ℕ, monVal p m = v) ↔ 0 < v ∧ monVal p (decodeMonomial p v) = v := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨monVal_pos hp.pos m, by rw [decodeMonomial_monVal hp]⟩
  · rintro ⟨_, h⟩
    exact ⟨decodeMonomial p v, h⟩

end FundamentalTheoremOfArithmetic

/-! ## Section 4: Prime-Power Evaluation Map & Power-Sum Evaluation Identity -/

section PrimePowerEvaluation

/-- The `k`-th prime-power evaluation point `(p_0^k, …, p_{n-1}^k) : Fin n → F`. -/
def primePowPoint (F : Type*) [Semiring F] {n : ℕ} (p : Fin n → ℕ) (k : ℕ) : Fin n → F :=
  fun i => (p i : F) ^ k

/-- Black-box evaluation of `P : MvPolynomial (Fin n) F` at `(p_0^k, …, p_{n-1}^k)`. -/
noncomputable def evalPrimePow {F : Type*} [CommSemiring F] {n : ℕ}
    (p : Fin n → ℕ) (P : MvPolynomial (Fin n) F) (k : ℕ) : F :=
  MvPolynomial.eval (primePowPoint F p k) P

/-- The finite sequence `(a_0, …, a_{m-1})` of the first `m` prime-power evaluations of `P`. -/
noncomputable def evalSeq {F : Type*} [CommSemiring F] {n : ℕ}
    (p : Fin n → ℕ) (P : MvPolynomial (Fin n) F) (m : ℕ) : Fin m → F :=
  fun k => evalPrimePow p P k.val

/-- Evaluating a single monomial `c · X^m` at `(p_0^k, …, p_{n-1}^k)` yields
`c · (monVal p m : F)^k`. -/
theorem evalPrimePow_monomial {F : Type*} [CommSemiring F] {n : ℕ}
    (p : Fin n → ℕ) (m : Fin n →₀ ℕ) (c : F) (k : ℕ) :
    evalPrimePow p (MvPolynomial.monomial m c) k = c * (monVal p m : F) ^ k := by
  unfold evalPrimePow primePowPoint monVal
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype m (fun i e => ((p i : F) ^ k) ^ e) (fun _ => pow_zero _)]
  rw [Nat.cast_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, pow_right_comm]

/-- `evalPrimePow p · k` vanishes on the zero polynomial. -/
@[simp] theorem evalPrimePow_zero {F : Type*} [CommSemiring F] {n : ℕ}
    (p : Fin n → ℕ) (k : ℕ) : evalPrimePow p (0 : MvPolynomial (Fin n) F) k = 0 := by
  simp [evalPrimePow]

/-- `evalPrimePow p · k` is additive in the polynomial `P`. -/
theorem evalPrimePow_add {F : Type*} [CommSemiring F] {n : ℕ}
    (p : Fin n → ℕ) (P Q : MvPolynomial (Fin n) F) (k : ℕ) :
    evalPrimePow p (P + Q) k = evalPrimePow p P k + evalPrimePow p Q k := by
  simp [evalPrimePow]

/-- `evalPrimePow p · k` preserves subtraction. -/
theorem evalPrimePow_sub {F : Type*} [CommRing F] {n : ℕ}
    (p : Fin n → ℕ) (P Q : MvPolynomial (Fin n) F) (k : ℕ) :
    evalPrimePow p (P - Q) k = evalPrimePow p P k - evalPrimePow p Q k := by
  simp [evalPrimePow]

/-- **Power-Sum Evaluation Identity (`bt88_eval_prime_powers`):**
For every multivariate polynomial `P : MvPolynomial (Fin n) F`, tuple `p : Fin n → ℕ`, and
exponent `k : ℕ`, evaluating `P` at `(p_0^k, …, p_{n-1}^k)` produces the exact generalized power sum
`∑ m ∈ P.support, P.coeff m * (monVal p m : F) ^ k`. -/
theorem bt88_eval_prime_powers {F : Type*} [CommSemiring F] {n : ℕ}
    (p : Fin n → ℕ) (P : MvPolynomial (Fin n) F) (k : ℕ) :
    evalPrimePow p P k = ∑ m ∈ P.support, P.coeff m * (monVal p m : F) ^ k := by
  conv_lhs => rw [P.as_sum]
  unfold evalPrimePow
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact evalPrimePow_monomial p m (P.coeff m) k

/-- **Indexed Power-Sum Representation (`bt88_eval_prime_powers_fin`):**
Given any `P : MvPolynomial (Fin n) F` over a characteristic-zero semiring `F` and a prime tuple
`p`, there exist an explicit bijection `e : Fin (sparsity P) ≃ P.support`, nonzero coefficients
`c j := P.coeff (e j).val`, and pairwise distinct nonzero monomial values
`v j := monValCast F p (e j).val` representing every prime-power evaluation as
`evalPrimePow p P k = ∑ j : Fin (sparsity P), c j * (v j) ^ k`. -/
theorem bt88_eval_prime_powers_fin {F : Type*} [CommSemiring F] [CharZero F] {n : ℕ}
    {p : Fin n → ℕ} (hp : IsPrimeTuple p) (P : MvPolynomial (Fin n) F) :
    ∃ (e : Fin (sparsity P) ≃ P.support),
      let c : Fin (sparsity P) → F := fun j => P.coeff (e j).val
      let v : Fin (sparsity P) → F := fun j => monValCast F p (e j).val
      (∀ j, c j ≠ 0) ∧
      Function.Injective v ∧
      (∀ j, v j ≠ 0) ∧
      (∀ k : ℕ, evalPrimePow p P k = ∑ j : Fin (sparsity P), c j * (v j) ^ k) := by
  refine ⟨P.support.equivFin.symm, ?_, ?_, ?_, ?_⟩
  · intro j
    exact MvPolynomial.mem_support_iff.mp (P.support.equivFin.symm j).property
  · intro j₁ j₂ h
    have hm : (P.support.equivFin.symm j₁).val = (P.support.equivFin.symm j₂).val :=
      bt88_monValCast_injective hp h
    exact (P.support.equivFin.symm).injective (Subtype.ext hm)
  · intro j
    exact monValCast_ne_zero hp (P.support.equivFin.symm j).val
  · intro k
    rw [bt88_eval_prime_powers]
    rw [← Finset.sum_attach P.support (fun m => P.coeff m * (monVal p m : F) ^ k)]
    exact (Equiv.sum_comp P.support.equivFin.symm
      (fun x : P.support => P.coeff x.val * (monVal p x.val : F) ^ k)).symm

end PrimePowerEvaluation

end PNP.BT88PrimeEvaluationCore

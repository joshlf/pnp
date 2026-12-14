/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Raskin18TournamentAndChebyshevCore

/-!
# Raskin (2018) Core II: Base-b Moduli, Acceptable Remainders, Unambiguity, and CRT Counting

Modular-arithmetic and Chinese-Remainder-Theorem core for Mikhail Raskin,
*"A Superpolynomial Lower Bound for the Size of Non-Deterministic Complement of an Unambiguous
Automaton"* (*ICALP 2018*, LIPIcs Vol. 107, Art. 138, pp. 138:1-138:11,
`https://doi.org/10.4230/LIPIcs.ICALP.2018.138`; `https://arxiv.org/abs/1711.03993`),
built over `PNP.Raskin18TournamentAndChebyshevCore`:

1. **Base-`b` Digit Prime Moduli (`Section 1`):**
   - `RaskinParams` bundles `n >= 1`, `b >= 2`, a tournament `T : Tournament n`, and an injective
     prime family `P : (Fin n -> Fin b) -> Nat` satisfying the explicit guard `forall v, n < P v`.
   - `modulus p i` is the product of all primes `P v` with `i`-th base-`b` digit `v i = 0`.
   - Proves exact prime-divisibility equivalence `P v | modulus p i <-> v i = 0`, exact gcd
     factorization `Nat.gcd (modulus p i) (modulus p j) = prod_{v i = 0 /\ v j = 0} P v`, exact
     factor count `b ^ (n - 1)`, and Chebyshev parameter instantiation.
2. **1-Indexed Acceptable Remainders and Unambiguity (`Section 2`):**
   - `AcceptableRem p i r` uses 1-indexed vertex labels `i.val + 1 in {1, ..., n}` together with
     `n < P v`, proving invariance modulo `modulus p i`, rejection of `0` and multiples of
     `allPrimesProd`, and uniqueness (`ICALP Lemma 5` / `arXiv Lemma 8`).
3. **Controlled-Edge CRT Witness and Prime-Divisor Counting (`Section 3`):**
   - `controlled_edge_exists`: CRT strictly over distinct primes `S_x = {v | not (P v | x)}` with
     `s = t + 1` proves every vertex has an outgoing controlled edge `gcd(m_i, m_j) | x`.
   - `avoiding_tuples_card`: exact bijection counting tuples avoiding `r` vertex-disjoint pairs,
     yielding `(b ^ 2 - 1) ^ r * b ^ (n - 2 * r)`.
   - `lemma12_prime_divisors_card` and `lemma12_pow_lower_bound` (`ICALP Lemma 12` / `arXiv Lemma 9`):
     combines greedy matching and the pure-`Nat` `2/5` binomial inequality to prove
     `3 * b ^ n < 5 * |{v | P v | x}|` and `M ^ (3 * b ^ n) < x ^ 5`.
4. **Explicit Boundary Controls (`Section 4`):**
   - Concrete witnesses proving both `n < min P` (`q = 2 <= n = 3` collision) and 1-indexing
     (`i = 0` empty-set collapse) are strictly required for `ICALP Lemma 5`.
-/

set_option autoImplicit false

namespace PNP.Raskin18ModularRemainderCore

open PNP.Raskin18TournamentAndChebyshevCore

/-! ## Section 1: Parameters and Base-b Digit Prime Moduli -/

/-- Parameter bundle for Raskin's unary modular construction, enforcing `1 <= n`, `2 <= b`,
injective prime values `P`, and the strict lower guard `n < P v` required for 1-indexed
remainder unambiguity. -/
structure RaskinParams where
  -- Number of cycles (vertices of the tournament).
  n : ℕ
  -- Base for indexing the `N = b ^ n` primes.
  b : ℕ
  -- At least one cycle.
  hn : 1 ≤ n
  -- Base at least `2`.
  hb : 2 ≤ b
  -- Tournament orientation on `Fin n`.
  T : Tournament n
  -- Family of `b ^ n` distinct primes indexed by `n`-digit base-`b` tuples.
  P : (Fin n → Fin b) → ℕ
  -- Every entry `P v` is prime.
  P_prime : ∀ v, (P v).Prime
  -- Distinct tuples receive distinct primes.
  P_inj : Function.Injective P
  -- Strict guard `n < min P` so 1-indexed residues `1, ..., n` are nonzero and pairwise distinct.
  n_lt_P : ∀ v, n < P v

namespace RaskinParams

/-- Zero digit `0 : Fin p.b`. -/
def zeroDigit (p : RaskinParams) : Fin p.b :=
  ⟨0, by have := p.hb; omega⟩

/-- Set of base-`b` digit tuples whose `i`-th coordinate is `0`. -/
def primeSet (p : RaskinParams) (i : Fin p.n) : Finset (Fin p.n → Fin p.b) :=
  Finset.univ.filter (fun v => v i = p.zeroDigit)

/-- Set of base-`b` digit tuples whose `i`-th and `j`-th coordinates are both `0`. -/
def commonPrimeSet (p : RaskinParams) (i j : Fin p.n) : Finset (Fin p.n → Fin p.b) :=
  Finset.univ.filter (fun v => v i = p.zeroDigit ∧ v j = p.zeroDigit)

/-- Modulus `m_i`: the product of all primes `P v` with `v i = 0`. -/
def modulus (p : RaskinParams) (i : Fin p.n) : ℕ :=
  ∏ v ∈ p.primeSet i, p.P v

/-- Product of all `N = b ^ n` primes in `p.P`. -/
def allPrimesProd (p : RaskinParams) : ℕ :=
  ∏ v : Fin p.n → Fin p.b, p.P v

/-- Every prime `p.P v` is positive. -/
theorem P_pos (p : RaskinParams) (v : Fin p.n → Fin p.b) : 0 < p.P v :=
  (p.P_prime v).pos

/-- Every prime `p.P v` is nonzero. -/
theorem P_ne_zero (p : RaskinParams) (v : Fin p.n → Fin p.b) : p.P v ≠ 0 :=
  (p.P_prime v).ne_zero

/-- Distinct tuples yield coprime primes. -/
theorem P_coprime_of_ne (p : RaskinParams) {v w : Fin p.n → Fin p.b} (h : v ≠ w) :
    Nat.Coprime (p.P v) (p.P w) :=
  (Nat.coprime_primes (p.P_prime v) (p.P_prime w)).mpr (fun heq => h (p.P_inj heq))

/-- Any subproduct of primes from `p.P` is positive. -/
theorem prod_P_pos (p : RaskinParams) (S : Finset (Fin p.n → Fin p.b)) :
    0 < ∏ v ∈ S, p.P v :=
  Finset.prod_pos fun v _ => p.P_pos v

/-- Every modulus `p.modulus i` is positive. -/
theorem modulus_pos (p : RaskinParams) (i : Fin p.n) : 0 < p.modulus i :=
  p.prod_P_pos (p.primeSet i)

/-- The product of all primes `p.allPrimesProd` is positive. -/
theorem allPrimesProd_pos (p : RaskinParams) : 0 < p.allPrimesProd :=
  p.prod_P_pos Finset.univ

/-- A prime `p.P v` divides a subproduct `prod_{w in S} p.P w` iff `v in S`. -/
theorem P_dvd_prod_iff (p : RaskinParams) (S : Finset (Fin p.n → Fin p.b))
    (v : Fin p.n → Fin p.b) :
    p.P v ∣ ∏ w ∈ S, p.P w ↔ v ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.notMem_empty, iff_false]
      exact (p.P_prime v).not_dvd_one
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, (p.P_prime v).dvd_mul, ih, Finset.mem_insert]
      rw [Nat.prime_dvd_prime_iff_eq (p.P_prime v) (p.P_prime a), p.P_inj.eq_iff]

/-- A subproduct `prod_{v in S} p.P v` divides `x` iff every `p.P v` (`v in S`) divides `x`. -/
theorem prod_P_dvd_iff (p : RaskinParams) (S : Finset (Fin p.n → Fin p.b)) (x : ℕ) :
    (∏ v ∈ S, p.P v) ∣ x ↔ ∀ v ∈ S, p.P v ∣ x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : Nat.Coprime (p.P a) (∏ w ∈ s, p.P w) :=
        Nat.coprime_prod_right_iff.mpr fun w hw =>
          p.P_coprime_of_ne (fun heq => ha (heq ▸ hw))
      constructor
      · intro h v hv
        rw [Finset.mem_insert] at hv
        rcases hv with rfl | hvs
        · exact dvd_trans (dvd_mul_right _ _) h
        · exact (ih.mp (dvd_trans (dvd_mul_left _ _) h)) v hvs
      · intro h
        exact hcop.mul_dvd_of_dvd_of_dvd
          (h a (Finset.mem_insert_self a s))
          (ih.mpr fun w hw => h w (Finset.mem_insert_of_mem hw))

/-- `p.P v` divides `p.modulus i` iff the `i`-th base-`b` digit of `v` is `0`. -/
theorem P_dvd_modulus_iff (p : RaskinParams) (i : Fin p.n) (v : Fin p.n → Fin p.b) :
    p.P v ∣ p.modulus i ↔ v i = p.zeroDigit := by
  rw [modulus, p.P_dvd_prod_iff, primeSet, Finset.mem_filter]
  simp

/-- Every prime `p.P v` divides `p.allPrimesProd`. -/
theorem P_dvd_allPrimesProd (p : RaskinParams) (v : Fin p.n → Fin p.b) :
    p.P v ∣ p.allPrimesProd :=
  (p.P_dvd_prod_iff Finset.univ v).mpr (Finset.mem_univ v)

/-- Every modulus `p.modulus i` divides `p.allPrimesProd`. -/
theorem modulus_dvd_allPrimesProd (p : RaskinParams) (i : Fin p.n) :
    p.modulus i ∣ p.allPrimesProd :=
  (p.prod_P_dvd_iff (p.primeSet i) p.allPrimesProd).mpr fun v _ => p.P_dvd_allPrimesProd v

/-- Exact prime factorization of `Nat.gcd (p.modulus i) (p.modulus j)` as the product over
`p.commonPrimeSet i j`. -/
theorem gcd_modulus_eq_commonProd (p : RaskinParams) (i j : Fin p.n) :
    Nat.gcd (p.modulus i) (p.modulus j) = ∏ v ∈ p.commonPrimeSet i j, p.P v := by
  classical
  have hsub_i : p.commonPrimeSet i j ⊆ p.primeSet i := by
    intro v hv
    simp only [commonPrimeSet, primeSet, Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ _, hv.2.1⟩
  have hsub_j : p.commonPrimeSet i j ⊆ p.primeSet j := by
    intro v hv
    simp only [commonPrimeSet, primeSet, Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ _, hv.2.2⟩
  have hmi : p.modulus i =
      (∏ v ∈ p.commonPrimeSet i j, p.P v) * (∏ v ∈ p.primeSet i \ p.commonPrimeSet i j, p.P v) := by
    rw [modulus, mul_comm, Finset.prod_sdiff hsub_i]
  have hmj : p.modulus j =
      (∏ v ∈ p.commonPrimeSet i j, p.P v) * (∏ v ∈ p.primeSet j \ p.commonPrimeSet i j, p.P v) := by
    rw [modulus, mul_comm, Finset.prod_sdiff hsub_j]
  have hcop :
      Nat.Coprime (∏ v ∈ p.primeSet i \ p.commonPrimeSet i j, p.P v)
        (∏ w ∈ p.primeSet j \ p.commonPrimeSet i j, p.P w) := by
    rw [Nat.coprime_prod_left_iff]
    intro v hv
    rw [Nat.coprime_prod_right_iff]
    intro w hw
    apply p.P_coprime_of_ne
    intro heq
    subst heq
    rw [Finset.mem_sdiff] at hv hw
    simp only [primeSet, commonPrimeSet, Finset.mem_filter] at hv hw
    exact hv.2 ⟨Finset.mem_univ _, hv.1.2, hw.1.2⟩
  rw [hmi, hmj, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

/-- `Nat.gcd (p.modulus i) (p.modulus j)` divides `x` iff every common prime `p.P v`
(`v i = 0` and `v j = 0`) divides `x`. -/
theorem gcd_modulus_dvd_iff (p : RaskinParams) (i j : Fin p.n) (x : ℕ) :
    Nat.gcd (p.modulus i) (p.modulus j) ∣ x ↔
      ∀ v : Fin p.n → Fin p.b, v i = p.zeroDigit → v j = p.zeroDigit → p.P v ∣ x := by
  rw [p.gcd_modulus_eq_commonProd i j, p.prod_P_dvd_iff]
  simp only [commonPrimeSet, Finset.mem_filter, Finset.mem_univ, true_and, and_imp]

/-- Exact cardinality of `p.primeSet i`: each modulus is a product of `b ^ (n - 1)` primes. -/
theorem card_primeSet (p : RaskinParams) (i : Fin p.n) :
    (p.primeSet i).card = p.b ^ (p.n - 1) := by
  classical
  let e : { v : Fin p.n → Fin p.b // v i = p.zeroDigit } ≃
      ({ k : Fin p.n // k ≠ i } → Fin p.b) :=
    { toFun := fun v k => v.1 k.1
      invFun := fun f =>
        ⟨fun k => if h : k = i then p.zeroDigit else f ⟨k, h⟩, by simp⟩
      left_inv := fun v => Subtype.ext (funext fun k => by
        dsimp
        split_ifs with h
        · subst h; exact v.2.symm
        · rfl)
      right_inv := fun f => by
        ext k
        simp [k.2] }
  have hcard_ne : Fintype.card { k : Fin p.n // k ≠ i } = p.n - 1 := by
    have h := Fintype.card_subtype_compl (fun k : Fin p.n => k = i)
    have h1 : Fintype.card { k : Fin p.n // k = i } = 1 := Fintype.card_unique
    rw [Fintype.card_fin, h1] at h
    exact h
  rw [primeSet, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_fin, hcard_ne]

/-- Upper bound on each modulus when all primes are at most `U`. -/
theorem modulus_le_pow (p : RaskinParams) {U : ℕ} (hU : ∀ v, p.P v ≤ U) (i : Fin p.n) :
    p.modulus i ≤ U ^ (p.b ^ (p.n - 1)) := by
  rw [modulus, ← p.card_primeSet i, ← Finset.prod_const]
  exact Finset.prod_le_prod fun v _ => hU v

/-- Lower bound on each modulus when all primes are at least `L`. -/
theorem pow_le_modulus (p : RaskinParams) {L : ℕ} (hL : ∀ v, L ≤ p.P v) (i : Fin p.n) :
    L ^ (p.b ^ (p.n - 1)) ≤ p.modulus i := by
  rw [modulus, ← p.card_primeSet i, ← Finset.prod_const]
  exact Finset.prod_le_prod fun v _ => hL v

/-- Instantiates `RaskinParams` for any `n >= 1`, `b >= 2`, and tournament `T : Tournament n`
using the elementary `[M, 8M]` Chebyshev prime supply (`M = max (2 ^ 16) ((b ^ n) ^ 2)`). -/
theorem exists_of_chebyshev {n b : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b) (T : Tournament n) :
    let M := max (2 ^ 16) ((b ^ n) ^ 2)
    ∃ p : RaskinParams,
      p.n = n ∧ p.b = b ∧ HEq p.T T ∧ ∀ v, M ≤ p.P v ∧ p.P v ≤ 8 * M := by
  intro M
  have hN_pos : 1 ≤ b ^ n := Nat.one_le_pow n b (by omega)
  obtain ⟨Q, hQ_inj, hQ_prop⟩ := exists_chebyshev_primes hN_pos
  let e : (Fin n → Fin b) ≃ Fin (b ^ n) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])
  have hn_lt_M : n < M := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ b ^ n := Nat.pow_le_pow_left hb n
    have h3 : b ^ n ≤ (b ^ n) ^ 2 := by nlinarith
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (le_trans h3 (le_max_right _ _))
  refine ⟨{
    n := n
    b := b
    hn := hn
    hb := hb
    T := T
    P := fun v => Q (e v)
    P_prime := fun v => (hQ_prop (e v)).1
    P_inj := fun _ _ h => e.injective (hQ_inj h)
    n_lt_P := fun v => lt_of_lt_of_le hn_lt_M (hQ_prop (e v)).2.1
  }, rfl, rfl, HEq.rfl, fun v => (hQ_prop (e v)).2⟩

/-! ## Section 2: 1-Indexed Acceptable Remainders and Unambiguity (ICALP Lemma 5) -/

/-- Acceptable remainder predicate for cycle `i` (`ICALP Section 3` / `arXiv Section 5`), using
1-indexed vertex labels `i.val + 1 in {1, ..., n}`:
1. `r` is not divisible by `m_i`;
2. for every prime `P v` dividing `m_i`, `r mod P v in {0, i + 1}`;
3. for every outgoing tournament edge `i -> j`, some common prime `P v` of `m_i` and `m_j`
   satisfies `r mod P v = i + 1`. -/
def AcceptableRem (p : RaskinParams) (i : Fin p.n) (r : ℕ) : Prop :=
  (¬ p.modulus i ∣ r) ∧
  (∀ v ∈ p.primeSet i, r % p.P v = 0 ∨ r % p.P v = i.val + 1) ∧
  (∀ j : Fin p.n, p.T.edge i j = true →
    ∃ v : Fin p.n → Fin p.b, v i = p.zeroDigit ∧ v j = p.zeroDigit ∧ r % p.P v = i.val + 1)

instance decidableAcceptableRem (p : RaskinParams) (i : Fin p.n) (r : ℕ) :
    Decidable (p.AcceptableRem i r) := by
  unfold AcceptableRem
  infer_instance

/-- Reducing `r` modulo `p.modulus i` preserves `AcceptableRem p i`. -/
theorem acceptableRem_mod_iff (p : RaskinParams) (i : Fin p.n) (r : ℕ) :
    p.AcceptableRem i (r % p.modulus i) ↔ p.AcceptableRem i r := by
  have hmod_dvd : p.modulus i ∣ r % p.modulus i ↔ p.modulus i ∣ r := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
  have hmod_P : ∀ v : Fin p.n → Fin p.b, v i = p.zeroDigit →
      (r % p.modulus i) % p.P v = r % p.P v := fun v hv =>
    Nat.mod_mod_of_dvd r ((p.P_dvd_modulus_iff i v).mpr hv)
  unfold AcceptableRem
  refine and_congr (not_congr hmod_dvd) (and_congr ?_ ?_)
  · refine forall₂_congr fun v hv => ?_
    rw [hmod_P v (Finset.mem_filter.mp hv).2]
  · refine forall₂_congr fun j _ => exists_congr fun v => ?_
    constructor
    · rintro ⟨hvi, hvj, hrem⟩
      exact ⟨hvi, hvj, by rwa [hmod_P v hvi] at hrem⟩
    · rintro ⟨hvi, hvj, hrem⟩
      exact ⟨hvi, hvj, by rwa [hmod_P v hvi]⟩

/-- Zero is never an acceptable remainder modulo any cycle `i`. -/
theorem not_acceptableRem_zero (p : RaskinParams) (i : Fin p.n) :
    ¬ p.AcceptableRem i 0 := fun h => h.1 (dvd_zero _)

/-- Any multiple of `p.allPrimesProd` is rejected by every cycle `i`. -/
theorem not_acceptableRem_of_allPrimesProd_dvd (p : RaskinParams) (i : Fin p.n) {r : ℕ}
    (hr : p.allPrimesProd ∣ r) : ¬ p.AcceptableRem i r :=
  fun h => h.1 (dvd_trans (p.modulus_dvd_allPrimesProd i) hr)

/-- **ICALP Lemma 5 / arXiv Lemma 8 (Unambiguity of Acceptable Remainders):**
For every length `r : Nat`, at most one cycle index `i : Fin p.n` accepts `r`. -/
theorem acceptableRem_unique (p : RaskinParams) {i j : Fin p.n} {r : ℕ}
    (hi : p.AcceptableRem i r) (hj : p.AcceptableRem j r) : i = j := by
  by_contra hne
  have hdir : p.T.edge i j = true ∨ p.T.edge j i = true := by
    cases hij : p.T.edge i j
    · exact Or.inr ((p.T.edge_eq_false_iff_rev hne).mp hij)
    · exact Or.inl rfl
  rcases hdir with hij | hji
  · obtain ⟨v, _, hvj, hrem⟩ := hi.2.2 j hij
    have hv_mem : v ∈ p.primeSet j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
    rcases hj.2.1 v hv_mem with h0 | hjeq
    · omega
    · rw [hrem] at hjeq
      exact hne (Fin.ext (by omega))
  · obtain ⟨v, _, hvi, hrem⟩ := hj.2.2 i hji
    have hv_mem : v ∈ p.primeSet i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩
    rcases hi.2.1 v hv_mem with h0 | hieq
    · omega
    · rw [hrem] at hieq
      exact hne (Fin.ext (by omega))

/-! ## Section 3: Controlled-Edge CRT Witness and Prime-Divisor Counting (ICALP Lemma 12) -/

/-- Modular multiplicative inverse in `Nat`: if `Nat.Coprime x q` and `1 < q`, then there exists
`inv : Nat` with `x * inv == 1 [MOD q]`. -/
theorem exists_mul_modEq_one_of_coprime {x q : ℕ} (hq : 1 < q) (hcop : Nat.Coprime x q) :
    ∃ inv : ℕ, x * inv ≡ 1 [MOD q] := by
  have hbez : (1 : ℤ) = (x : ℤ) * Nat.gcdA x q + (q : ℤ) * Nat.gcdB x q := by
    have h := Nat.gcd_eq_gcd_ab x q
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
  let aMod : ℤ := Nat.gcdA x q % (q : ℤ)
  have ha_nonneg : 0 ≤ aMod := Int.emod_nonneg _ (ne_of_gt hq_pos)
  refine ⟨aMod.toNat, ?_⟩
  change (x * aMod.toNat) % q = 1 % q
  have hz : (((x * aMod.toNat) % q : ℕ) : ℤ) = ((1 % q : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg ha_nonneg]
    calc
      ((x : ℤ) * aMod) % (q : ℤ)
          = ((x : ℤ) * (Nat.gcdA x q % (q : ℤ))) % (q : ℤ) := rfl
      _ = ((x : ℤ) * Nat.gcdA x q) % (q : ℤ) := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      _ = ((x : ℤ) * Nat.gcdA x q + (q : ℤ) * Nat.gcdB x q) % (q : ℤ) := by
            rw [Int.add_mul_emod_self_left]
      _ = (1 : ℤ) % (q : ℤ) := by rw [← hbez]
  exact Int.ofNat.inj hz

/-- **Step 1 of ICALP Lemma 12 / arXiv Lemma 9 (Controlled-Edge CRT Witness):**
If `p.T` has no inbound-covering set of size `<= 1`, `p.allPrimesProd | x + y`, and no `x * s + y`
is acceptable for any cycle `i`, then every vertex `i` has an outgoing controlled edge `i -> j`
with `Nat.gcd (p.modulus i) (p.modulus j) | x`. -/
theorem controlled_edge_exists (p : RaskinParams)
    (hno1 : p.T.NoSmallInboundCovering 1) {x y : ℕ}
    (hxy : p.allPrimesProd ∣ x + y)
    (hnone : ∀ (s : ℕ) (i : Fin p.n), ¬ p.AcceptableRem i (x * s + y))
    (i : Fin p.n) :
    ∃ j : Fin p.n, p.T.edge i j = true ∧ Nat.gcd (p.modulus i) (p.modulus j) ∣ x := by
  classical
  by_contra hno_ctrl
  push Not at hno_ctrl
  let Sx : Finset (Fin p.n → Fin p.b) := Finset.univ.filter (fun v => ¬ p.P v ∣ x)
  have hinv_ex : ∀ v : Fin p.n → Fin p.b,
      ∃ t : ℕ, (¬ p.P v ∣ x) → x * t ≡ i.val + 1 [MOD p.P v] := by
    intro v
    by_cases hdvd : p.P v ∣ x
    · exact ⟨0, fun h => absurd hdvd h⟩
    · have hcop : Nat.Coprime x (p.P v) :=
        ((p.P_prime v).coprime_iff_not_dvd.mpr hdvd).symm
      obtain ⟨inv, hinv⟩ := exists_mul_modEq_one_of_coprime (p.P_prime v).one_lt hcop
      refine ⟨inv * (i.val + 1), fun _ => ?_⟩
      calc
        x * (inv * (i.val + 1)) = (x * inv) * (i.val + 1) := by ring
        _ ≡ 1 * (i.val + 1) [MOD p.P v] := hinv.mul_right (i.val + 1)
        _ = i.val + 1 := one_mul _
  choose target htarget using hinv_ex
  have hs_nz : ∀ v ∈ Sx, p.P v ≠ 0 := fun v _ => p.P_ne_zero v
  have hs_pair : Set.Pairwise (Sx : Set (Fin p.n → Fin p.b)) (Function.onFun Nat.Coprime p.P) :=
    fun v _ w _ hne => p.P_coprime_of_ne hne
  let crt := Nat.chineseRemainderOfFinset target p.P Sx hs_nz hs_pair
  let t : ℕ := crt.1
  let r : ℕ := x * (t + 1) + y
  have hr_mod : ∀ v : Fin p.n → Fin p.b, r % p.P v = (x * t) % p.P v := by
    intro v
    have hsplit : r = x * t + (x + y) := by dsimp [r]; ring
    have hdvd_xy : p.P v ∣ x + y := dvd_trans (p.P_dvd_allPrimesProd v) hxy
    rw [hsplit, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd_xy, add_zero, Nat.mod_mod]
  have hr_zero : ∀ v : Fin p.n → Fin p.b, p.P v ∣ x → r % p.P v = 0 := by
    intro v hv
    rw [hr_mod v]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hv t)
  have hr_i : ∀ v : Fin p.n → Fin p.b, ¬ p.P v ∣ x → r % p.P v = i.val + 1 := by
    intro v hv
    have hv_mem : v ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hmod_t : t ≡ target v [MOD p.P v] := crt.2 v hv_mem
    have hmul : x * t ≡ i.val + 1 [MOD p.P v] :=
      (hmod_t.mul_left x).trans (htarget v hv)
    have hlt : i.val + 1 < p.P v := lt_of_le_of_lt i.isLt (p.n_lt_P v)
    rw [hr_mod v]
    exact Eq.trans hmul (Nat.mod_eq_of_lt hlt)
  have hcond3 : ∀ j : Fin p.n, p.T.edge i j = true →
      ∃ v : Fin p.n → Fin p.b, v i = p.zeroDigit ∧ v j = p.zeroDigit ∧ r % p.P v = i.val + 1 := by
    intro j hij
    have hndvd : ¬ Nat.gcd (p.modulus i) (p.modulus j) ∣ x := hno_ctrl j hij
    rw [p.gcd_modulus_dvd_iff] at hndvd
    push Not at hndvd
    obtain ⟨v, hvi, hvj, hvx⟩ := hndvd
    exact ⟨v, hvi, hvj, hr_i v hvx⟩
  have hcond1 : ¬ p.modulus i ∣ r := by
    obtain ⟨j, hij⟩ := p.T.out_edge_exists_of_noSmallInboundCovering (le_refl 1) hno1 i
    obtain ⟨v, hvi, _, hrem⟩ := hcond3 j hij
    intro hdvd
    have hPv_dvd : p.P v ∣ r := dvd_trans ((p.P_dvd_modulus_iff i v).mpr hvi) hdvd
    rw [Nat.dvd_iff_mod_eq_zero] at hPv_dvd
    omega
  have hcond2 : ∀ v ∈ p.primeSet i, r % p.P v = 0 ∨ r % p.P v = i.val + 1 := by
    intro v _
    by_cases hv : p.P v ∣ x
    · exact Or.inl (hr_zero v hv)
    · exact Or.inr (hr_i v hv)
  exact hnone (t + 1) i ⟨hcond1, hcond2, hcond3⟩

/-- **Step 2 of ICALP Lemma 12 / arXiv Lemma 9 (Exact Avoiding-Tuple Count):**
Given `r` vertex-disjoint directed edges `(u t, v t)` (`Sum.elim u v` injective), the number of
base-`b` digit tuples `w : Fin n -> Fin b` avoiding `(w (u t) = 0 /\ w (v t) = 0)` for every
`t : Fin r` is exactly `(b ^ 2 - 1) ^ r * b ^ (n - 2 * r)`. -/
theorem avoiding_tuples_card (p : RaskinParams) {r : ℕ} (u v : Fin r → Fin p.n)
    (hinj : Function.Injective (Sum.elim u v)) :
    (Finset.univ.filter (fun w : Fin p.n → Fin p.b =>
      ∀ t : Fin r, ¬ (w (u t) = p.zeroDigit ∧ w (v t) = p.zeroDigit))).card =
      (p.b ^ 2 - 1) ^ r * p.b ^ (p.n - 2 * r) := by
  classical
  let used : Finset (Fin p.n) := Finset.univ.image (Sum.elim u v)
  have hused_card : used.card = 2 * r := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin]
    omega
  let NonZeroPair := { q : Fin p.b × Fin p.b // q ≠ (p.zeroDigit, p.zeroDigit) }
  let RestCoord := { c : Fin p.n // c ∉ used }
  have hmem_u : ∀ t : Fin r, u t ∈ used := fun t =>
    Finset.mem_image.mpr ⟨Sum.inl t, Finset.mem_univ _, rfl⟩
  have hmem_v : ∀ t : Fin r, v t ∈ used := fun t =>
    Finset.mem_image.mpr ⟨Sum.inr t, Finset.mem_univ _, rfl⟩
  let e :
      { w : Fin p.n → Fin p.b //
          ∀ t : Fin r, ¬ (w (u t) = p.zeroDigit ∧ w (v t) = p.zeroDigit) } ≃
        (Fin r → NonZeroPair) × (RestCoord → Fin p.b) :=
    { toFun := fun w =>
        (fun t => ⟨(w.1 (u t), w.1 (v t)), fun hEq =>
            w.2 t ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩⟩,
         fun c => w.1 c.1)
      invFun := fun pr =>
        ⟨fun c =>
          if hu : ∃ t : Fin r, u t = c then
            (pr.1 (Classical.choose hu)).1.1
          else if hv : ∃ t : Fin r, v t = c then
            (pr.1 (Classical.choose hv)).1.2
          else
            pr.2 ⟨c, by
              intro hmem
              obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
              cases s with
              | inl t => exact hu ⟨t, hs⟩
              | inr t => exact hv ⟨t, hs⟩⟩, by
          intro t hboth
          have hu : ∃ t' : Fin r, u t' = u t := ⟨t, rfl⟩
          have htu : Classical.choose hu = t := by
            have h := hinj (show Sum.elim u v (Sum.inl (Classical.choose hu)) =
              Sum.elim u v (Sum.inl t) from Classical.choose_spec hu)
            exact Sum.inl.inj h
          have hu_not_v : ¬ ∃ t' : Fin r, u t' = v t := by
            rintro ⟨t', ht'⟩
            have h := hinj (show Sum.elim u v (Sum.inl t') = Sum.elim u v (Sum.inr t) from ht')
            cases h
          have hv : ∃ t' : Fin r, v t' = v t := ⟨t, rfl⟩
          have htv : Classical.choose hv = t := by
            have h := hinj (show Sum.elim u v (Sum.inr (Classical.choose hv)) =
              Sum.elim u v (Sum.inr t) from Classical.choose_spec hv)
            exact Sum.inr.inj h
          have h1 : (pr.1 t).1.1 = p.zeroDigit := by
            have h := hboth.1
            simp only [hu, ↓reduceDIte, htu] at h
            exact h
          have h2 : (pr.1 t).1.2 = p.zeroDigit := by
            have h := hboth.2
            simp only [hu_not_v, ↓reduceDIte, hv, htv] at h
            exact h
          exact (pr.1 t).2 (Prod.ext h1 h2)⟩
      left_inv := fun w => by
        ext c
        dsimp
        split_ifs with hu hv
        · rw [Classical.choose_spec hu]
        · rw [Classical.choose_spec hv]
        · rfl
      right_inv := fun pr => by
        refine Prod.ext (funext fun t => Subtype.ext (Prod.ext ?_ ?_)) (funext fun c => ?_)
        · dsimp
          have hu : ∃ t' : Fin r, u t' = u t := ⟨t, rfl⟩
          have htu : Classical.choose hu = t :=
            Sum.inl.inj (hinj (show Sum.elim u v (Sum.inl (Classical.choose hu)) =
              Sum.elim u v (Sum.inl t) from Classical.choose_spec hu))
          simp [hu, htu]
        · dsimp
          have hu_not_v : ¬ ∃ t' : Fin r, u t' = v t := fun ⟨t', ht'⟩ => by
            have h := hinj (show Sum.elim u v (Sum.inl t') = Sum.elim u v (Sum.inr t) from ht')
            cases h
          have hv : ∃ t' : Fin r, v t' = v t := ⟨t, rfl⟩
          have htv : Classical.choose hv = t :=
            Sum.inr.inj (hinj (show Sum.elim u v (Sum.inr (Classical.choose hv)) =
              Sum.elim u v (Sum.inr t) from Classical.choose_spec hv))
          simp [hu_not_v, hv, htv]
        · dsimp
          have hnu : ¬ ∃ t : Fin r, u t = c.1 := fun ⟨t, ht⟩ => c.2 (ht ▸ hmem_u t)
          have hnv : ¬ ∃ t : Fin r, v t = c.1 := fun ⟨t, ht⟩ => c.2 (ht ▸ hmem_v t)
          simp [hnu, hnv] }
  have hpair_card : Fintype.card NonZeroPair = p.b ^ 2 - 1 := by
    have h := Fintype.card_subtype_compl (fun q : Fin p.b × Fin p.b => q = (p.zeroDigit, p.zeroDigit))
    have h1 : Fintype.card { q : Fin p.b × Fin p.b // q = (p.zeroDigit, p.zeroDigit) } = 1 :=
      Fintype.card_unique
    rw [Fintype.card_prod, Fintype.card_fin, ← sq, h1] at h
    exact h
  have hrest_card : Fintype.card RestCoord = p.n - 2 * r := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hused_card]
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hpair_card, hrest_card]

/-- **ICALP Lemma 12 / arXiv Lemma 9 (Exact Prime-Divisor Count):**
If `p.T` has no inbound-covering set of size `<= 2 * r` (`1 <= r`), `p.allPrimesProd | x + y`,
and no `x * s + y` is acceptable for any cycle `i`, then `x` is divisible by at least
`b ^ n - (b ^ 2 - 1) ^ r * b ^ (n - 2 * r)` primes from `p.P`. -/
theorem lemma12_prime_divisors_card (p : RaskinParams) {r x y : ℕ} (hr : 1 ≤ r)
    (hno : p.T.NoSmallInboundCovering (2 * r))
    (hxy : p.allPrimesProd ∣ x + y)
    (hnone : ∀ (s : ℕ) (i : Fin p.n), ¬ p.AcceptableRem i (x * s + y)) :
    p.b ^ p.n - (p.b ^ 2 - 1) ^ r * p.b ^ (p.n - 2 * r) ≤
      (Finset.univ.filter (fun v : Fin p.n → Fin p.b => p.P v ∣ x)).card := by
  classical
  have hno1 : p.T.NoSmallInboundCovering 1 := fun S hS => hno S (by omega)
  let E : Fin p.n → Fin p.n → Prop := fun i j =>
    p.T.edge i j = true ∧ Nat.gcd (p.modulus i) (p.modulus j) ∣ x
  obtain ⟨u, v, hinj, hE⟩ :=
    p.T.greedy_vertex_disjoint_matching hno E (fun _ _ h => h.1)
      (fun i => p.controlled_edge_exists hno1 hxy hnone i) r (by omega)
  let D : Finset (Fin p.n → Fin p.b) := Finset.univ.filter (fun w => p.P w ∣ x)
  let A : Finset (Fin p.n → Fin p.b) := Finset.univ.filter (fun w =>
    ∀ t : Fin r, ¬ (w (u t) = p.zeroDigit ∧ w (v t) = p.zeroDigit))
  have hcompl_sub : Finset.univ \ D ⊆ A := by
    intro w hw
    rw [Finset.mem_sdiff] at hw
    have hndvd : ¬ p.P w ∣ x := by
      intro hdvd
      exact hw.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t hboth => hndvd ?_⟩
    exact (p.gcd_modulus_dvd_iff (u t) (v t) x).mp (hE t).2 w hboth.1 hboth.2
  have hcard_univ : (Finset.univ : Finset (Fin p.n → Fin p.b)).card = p.b ^ p.n := by
    simp [Fintype.card_fin]
  have hsdiff_card : (Finset.univ \ D).card = p.b ^ p.n - D.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, hcard_univ]
  have hle_A : p.b ^ p.n - D.card ≤ (p.b ^ 2 - 1) ^ r * p.b ^ (p.n - 2 * r) := by
    rw [← hsdiff_card, ← p.avoiding_tuples_card u v hinj]
    exact Finset.card_le_card hcompl_sub
  have hD_le : D.card ≤ p.b ^ p.n := by
    rw [← hcard_univ]
    exact Finset.card_le_card (Finset.subset_univ D)
  change p.b ^ p.n - (p.b ^ 2 - 1) ^ r * p.b ^ (p.n - 2 * r) ≤ D.card
  omega

/-- Pure-`Nat` `3/5` prime-divisor lower bound: when `p.T` has no inbound-covering set of size
at most `2 * b ^ 2`, every cycle length `x` with `allPrimesProd | x + y` and no acceptable
`x * s + y` is divisible by strictly more than `(3/5) * b ^ n` primes from `p.P`. -/
theorem lemma12_three_fifths_card (p : RaskinParams) {x y : ℕ}
    (hno : p.T.NoSmallInboundCovering (2 * p.b ^ 2))
    (hxy : p.allPrimesProd ∣ x + y)
    (hnone : ∀ (s : ℕ) (i : Fin p.n), ¬ p.AcceptableRem i (x * s + y)) :
    3 * p.b ^ p.n <
      5 * (Finset.univ.filter (fun v : Fin p.n → Fin p.b => p.P v ∣ x)).card := by
  have hb2 : 2 ≤ p.b := p.hb
  have hr_ge4 : 4 ≤ p.b ^ 2 := by nlinarith
  have hr_pos : 1 ≤ p.b ^ 2 := by omega
  have h2r_le_n : 2 * p.b ^ 2 ≤ p.n := by
    by_contra hgt
    have hlt : p.n ≤ 2 * p.b ^ 2 := by omega
    have hcov : p.T.IsInboundCovering (Finset.univ : Finset (Fin p.n)) := fun v hv =>
      absurd (Finset.mem_univ v) hv
    exact hno Finset.univ (by simpa [Fintype.card_fin] using hlt) hcov
  have hcard := p.lemma12_prime_divisors_card hr_pos hno hxy hnone
  have hbinom : 5 * (p.b ^ 2 - 1) ^ (p.b ^ 2) < 2 * (p.b ^ 2) ^ (p.b ^ 2) :=
    five_mul_pred_pow_lt_two_mul_pow (by omega)
  have hpow_pos : 0 < p.b ^ (p.n - 2 * p.b ^ 2) := pow_pos (by omega) _
  have hmul :
      5 * ((p.b ^ 2 - 1) ^ (p.b ^ 2) * p.b ^ (p.n - 2 * p.b ^ 2)) <
        2 * p.b ^ p.n := by
    have hbn : (p.b ^ 2) ^ (p.b ^ 2) * p.b ^ (p.n - 2 * p.b ^ 2) = p.b ^ p.n := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le h2r_le_n]
    calc
      5 * ((p.b ^ 2 - 1) ^ (p.b ^ 2) * p.b ^ (p.n - 2 * p.b ^ 2))
          = (5 * (p.b ^ 2 - 1) ^ (p.b ^ 2)) * p.b ^ (p.n - 2 * p.b ^ 2) := by ring
      _ < (2 * (p.b ^ 2) ^ (p.b ^ 2)) * p.b ^ (p.n - 2 * p.b ^ 2) :=
            Nat.mul_lt_mul_of_pos_right hbinom hpow_pos
      _ = 2 * ((p.b ^ 2) ^ (p.b ^ 2) * p.b ^ (p.n - 2 * p.b ^ 2)) := by ring
      _ = 2 * p.b ^ p.n := by rw [hbn]
  omega

/-- Product-of-prime-divisors bound (`M ^ (3 * b ^ n) < x ^ 5`): if `0 < x`, `allPrimesProd | x + y`,
all primes are at least `M >= 2`, and no `x * s + y` is acceptable, then `M ^ (3 * b ^ n) < x ^ 5`. -/
theorem lemma12_pow_lower_bound (p : RaskinParams) {M x y : ℕ}
    (hM2 : 2 ≤ M) (hM : ∀ v, M ≤ p.P v) (hx : 0 < x)
    (hno : p.T.NoSmallInboundCovering (2 * p.b ^ 2))
    (hxy : p.allPrimesProd ∣ x + y)
    (hnone : ∀ (s : ℕ) (i : Fin p.n), ¬ p.AcceptableRem i (x * s + y)) :
    M ^ (3 * p.b ^ p.n) < x ^ 5 := by
  classical
  let D : Finset (Fin p.n → Fin p.b) := Finset.univ.filter (fun v => p.P v ∣ x)
  have hdvd : (∏ v ∈ D, p.P v) ∣ x :=
    (p.prod_P_dvd_iff D x).mpr fun v hv => (Finset.mem_filter.mp hv).2
  have hle_x : M ^ D.card ≤ x := by
    calc
      M ^ D.card = ∏ _v ∈ D, M := (Finset.prod_const M).symm
      _ ≤ ∏ v ∈ D, p.P v := Finset.prod_le_prod fun v _ => hM v
      _ ≤ x := Nat.le_of_dvd hx hdvd
  have h35 : 3 * p.b ^ p.n < 5 * D.card := p.lemma12_three_fifths_card hno hxy hnone
  calc
    M ^ (3 * p.b ^ p.n) < M ^ (5 * D.card) := Nat.pow_lt_pow_right (by omega) h35
    _ = (M ^ D.card) ^ 5 := by rw [Nat.mul_comm, pow_mul]
    _ ≤ x ^ 5 := Nat.pow_le_pow_left hle_x 5

end RaskinParams

/-! ## Section 4: Explicit Boundary Controls (`n < min P` and 1-Indexing) -/

/-- Boundary control (`n < min P` necessity): when `q = 2 <= n = 3`, distinct 1-indexed labels
`i = 1` and `j = 3` collide modulo `q = 2`, allowing `t = 1` to satisfy both `t % 2 = 1 % 2`
and `t % 2 = 3 % 2` simultaneously. -/
theorem guard_n_lt_min_P_counterexample :
    ∃ (q i j t : ℕ), q.Prime ∧ 1 ≤ i ∧ i < j ∧ j ≤ 3 ∧ q ≤ 3 ∧
      t % q = i % q ∧ t % q = j % q ∧ t % q ≠ 0 :=
  ⟨2, 1, 3, 1, Nat.prime_two, by omega, by omega, by omega, by omega, rfl, rfl, by decide⟩

/-- Boundary control (1-indexing necessity): if a cycle used label `0` instead of `i + 1 >= 1`,
the condition `forall v in primeSet i, r % P v in {0, 0}` forces `modulus p i | r`, making the
acceptable remainder set strictly empty. -/
theorem zero_indexing_collapse_counterexample (p : RaskinParams) (i : Fin p.n) (r : ℕ)
    (h0 : ∀ v ∈ p.primeSet i, r % p.P v = 0 ∨ r % p.P v = 0) :
    p.modulus i ∣ r := by
  rw [RaskinParams.modulus, p.prod_P_dvd_iff]
  intro v hv
  have hrem : r % p.P v = 0 := by rcases h0 v hv with h | h <;> exact h
  exact Nat.dvd_of_mod_eq_zero hrem

end PNP.Raskin18ModularRemainderCore

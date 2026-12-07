/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.HardnessVsRandomnessNW
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Subexponential Derandomization from Infinitely-Often Average-Case Hardness

This module formalizes the derandomization half of Babai, Fortnow, Nisan, and Wigderson,
*BPP has subexponential time simulations unless EXPTIME has publishable proofs*
(Computational Complexity 3(4), 1993): if a family of Boolean functions is average-case hard
for circuits on infinitely many input lengths, then the Nisan–Wigderson generator built from
it stretches a seed of length `m^{1/k}` to `m` pseudorandom bits, and every randomized circuit
of bounded size using at most `m` coins is simulated deterministically by enumerating the
`2^{m^{1/k}}` seeds — infinitely often, for every fixed `k`.

The module builds on the finite Nisan–Wigderson development in `PNP.HardnessVsRandomnessNW`
(`IsNWDesign`, `polyNWDesign`, `nwGen`, `IsAvgCaseHardB2`, `FoolsB2Circuits`,
`IsPromiseBPPCircuit`, `derandBPP`), and adds the parameter bookkeeping that turns it into the
infinitely-often subexponential statement.

## Main results

1. **Design truncation (`truncDesign`, `isNWDesign_truncDesign`).** The first `m'` sets of an
   `(ℓ, a)`-design form an `(ℓ, a)`-design, so one generator serves every coin length
   `m' ≤ m`.
2. **Monotonicity of hardness (`isAvgCaseHardB2_mono`).** Hardness against larger circuits
   with a smaller advantage threshold implies hardness against smaller circuits with a larger
   advantage threshold.
3. **The BFNW generator (`bfnwGen`, `bfnwGen_fools`, `bfnw_derandomizes_bpp`).** For a prime
   `q` and a function `g` on `q` bits, the polynomial-graph design over `ZMod q` gives a
   generator `{0,1}^{q^2} → {0,1}^{m'}` for every `m' ≤ q^{a+1}`; if `g` has no
   `(1/2 + 1/(6 m'))`-approximating circuit of size `s + 3 m' 2^a`, it fools all circuits of
   size `s` and derandomizes every size-`s` promise-`BPP` circuit with `m'` coins.
4. **Seed length (`bfnw_seed_pow`).** With `a + 1 = 2k`, the seed length `d = q^2` and the
   output length `m = q^{2k}` satisfy `d^k = m`: the seed is the `k`-th root of the output.
5. **Infinitely-often subexponential simulation (`bfnw_io_subexp_derandomization`).** If for
   infinitely many primes `q` the function `g q` is average-case hard at the required
   parameters, then `IoSubexpDerandomizes k sz` holds: for infinitely many block lengths
   `q^{2k}`, every promise-`BPP` circuit of size at most `sz (q^{2k})` with at most `q^{2k}`
   coins is decided correctly by enumerating `2^{q^2}` seeds.
6. **Enumeration cost (`derandBPP_seed_count`).** The deterministic simulator queries the
   randomized circuit exactly once per seed, i.e. `2^d` times.

**Scope.** All statements are about explicit finite circuits (`B2Circuit`) and explicit
counting. Uniform running-time bounds (that `g` is computable in exponential time, and the
resulting `2^{O(m^{1/k})}` machine bound) are recorded as parameter relations rather than
derived from a machine model.
-/

namespace PNP.BFNWSubexpDerandomizationCore

open PNP.HardnessVsRandomnessNW
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)

/-! ## Section 1: Design truncation and hardness monotonicity -/

section Preliminaries

/-- The first `m'` sets of a design indexed by `Fin m` (for `m' ≤ m`). -/
def truncDesign {m d : ℕ} (S : Fin m → Finset (Fin d)) {m' : ℕ} (h : m' ≤ m) :
    Fin m' → Finset (Fin d) :=
  fun i => S (Fin.castLE h i)

/-- Truncating an `(ℓ, a)`-design yields an `(ℓ, a)`-design. -/
theorem isNWDesign_truncDesign {m d ℓ a : ℕ} {S : Fin m → Finset (Fin d)}
    (hS : IsNWDesign m d ℓ a S) {m' : ℕ} (h : m' ≤ m) :
    IsNWDesign m' d ℓ a (truncDesign S h) := by
  refine ⟨fun i => hS.1 _, fun i j hij => hS.2 _ _ ?_⟩
  intro heq
  exact hij (Fin.castLE_injective h heq)

/-- **Monotonicity of average-case hardness.** If no circuit of size `≤ s` reaches agreement
`1/2 + 1/i`, then no circuit of size `≤ s' ≤ s` reaches agreement `1/2 + 1/i'` for any
`0 < i' ≤ i`. -/
theorem isAvgCaseHardB2_mono {ℓ s s' i i' : ℕ} {f : (Fin ℓ → Bool) → Bool}
    (hHard : IsAvgCaseHardB2 ℓ s i f) (hs : s' ≤ s) (hi : i' ≤ i) (hi' : 0 < i') :
    IsAvgCaseHardB2 ℓ s' i' f := by
  intro C hCwf hCvc hCsz hagree
  refine hHard C hCwf hCvc (le_trans hCsz hs) ?_
  set N := 2 ^ ℓ
  set A := agreeCount ℓ (evalB2Fin C) f
  -- From `(i' + 2) N ≤ 2 i' A` derive `(i + 2) N ≤ 2 i A` by cross-multiplying with `i'`.
  have h1 : i * (i' * N + 2 * N) ≤ i * (2 * i' * A) := Nat.mul_le_mul_left i hagree
  have h2 : i' * (i * N + 2 * N) ≤ i * (i' * N + 2 * N) := by
    have : i' * (2 * N) ≤ i * (2 * N) := Nat.mul_le_mul_right _ hi
    nlinarith
  have h3 : i' * (i * N + 2 * N) ≤ i' * (2 * i * A) := by
    calc i' * (i * N + 2 * N) ≤ i * (i' * N + 2 * N) := h2
      _ ≤ i * (2 * i' * A) := h1
      _ = i' * (2 * i * A) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hi'

end Preliminaries

/-! ## Section 2: The BFNW generator over a prime field -/

section Generator

/-- The polynomial-graph design over `ZMod q` with set size `ℓ = q`: `q^{a+1}` subsets of a
universe of size `q^2`, pairwise intersecting in at most `a` points. -/
def bfnwDesign (q a : ℕ) (hq : q.Prime) : Fin (q ^ (a + 1)) → Finset (Fin (q ^ 2)) :=
  polyNWDesign q q a le_rfl hq.pos

/-- The BFNW design is a `(q, a)`-design. -/
theorem isNWDesign_bfnwDesign (q a : ℕ) (hq : q.Prime) :
    IsNWDesign (q ^ (a + 1)) (q ^ 2) q a (bfnwDesign q a hq) :=
  polyNWDesign_isNWDesign hq le_rfl

/-- **The BFNW generator.** From a function `g` on `q` bits, stretch a seed of `q^2` bits to
`m'` output bits (`m' ≤ q^{a+1}`), the `i`-th output bit being `g` applied to the seed
restricted to the `i`-th design set. -/
def bfnwGen (q a : ℕ) (hq : q.Prime) (g : (Fin q → Bool) → Bool) {m' : ℕ}
    (h : m' ≤ q ^ (a + 1)) : (Fin (q ^ 2) → Bool) → (Fin m' → Bool) :=
  nwGen (truncDesign (bfnwDesign q a hq) h) g

/-- **The BFNW generator fools small circuits.** If `g` cannot be approximated to within
`1/2 + 1/(6 m')` by circuits of size `s + 3 m' 2^a`, then `bfnwGen` fools every circuit of
size `≤ s` on `m'` inputs to within advantage `1/6`. -/
theorem bfnwGen_fools {q a s m' : ℕ} (hq : q.Prime) {g : (Fin q → Bool) → Bool}
    (hm' : 1 ≤ m') (h : m' ≤ q ^ (a + 1))
    (hHard : IsAvgCaseHardB2 q (s + 3 * m' * 2 ^ a) (6 * m') g) :
    FoolsB2Circuits (q ^ 2) m' (bfnwGen q a hq g h) s 6 :=
  nw_average_case_hardness_implies_prg hm'
    (isNWDesign_truncDesign (isNWDesign_bfnwDesign q a hq) h) hHard

/-- **Derandomization by the BFNW generator.** Under the hardness hypothesis of
`bfnwGen_fools`, enumerating all `2^{q^2}` seeds decides every promise-`BPP` circuit of size
`≤ s` with `m'` coins correctly on its promise. -/
theorem bfnw_derandomizes_bpp {q a s m' : ℕ} (hq : q.Prime) {g : (Fin q → Bool) → Bool}
    (hm' : 1 ≤ m') (h : m' ≤ q ^ (a + 1))
    (hHard : IsAvgCaseHardB2 q (s + 3 * m' * 2 ^ a) (6 * m') g)
    {n : ℕ} {C : B2Circuit} (hCsz : C.size ≤ s) {prom : (Fin n → Bool) → Prop}
    {L : (Fin n → Bool) → Bool} (hBPP : IsPromiseBPPCircuit n m' C prom L) :
    ∀ x, prom x → derandBPP n (q ^ 2) m' (bfnwGen q a hq g h) C x = L x :=
  prg_derandomizes_circuit_bpp (bfnwGen_fools hq hm' h hHard) hCsz hBPP

/-- A single hardness hypothesis at the maximal output length `q^{a+1}` covers every coin
length `1 ≤ m' ≤ q^{a+1}`. -/
theorem bfnw_derandomizes_bpp_of_max {q a s m' : ℕ} (hq : q.Prime) {g : (Fin q → Bool) → Bool}
    (hm' : 1 ≤ m') (h : m' ≤ q ^ (a + 1))
    (hHard : IsAvgCaseHardB2 q (s + 3 * q ^ (a + 1) * 2 ^ a) (6 * q ^ (a + 1)) g)
    {n : ℕ} {C : B2Circuit} (hCsz : C.size ≤ s) {prom : (Fin n → Bool) → Prop}
    {L : (Fin n → Bool) → Bool} (hBPP : IsPromiseBPPCircuit n m' C prom L) :
    ∀ x, prom x → derandBPP n (q ^ 2) m' (bfnwGen q a hq g h) C x = L x := by
  have hHard' : IsAvgCaseHardB2 q (s + 3 * m' * 2 ^ a) (6 * m') g :=
    isAvgCaseHardB2_mono hHard
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h)) s)
      (Nat.mul_le_mul_left 6 h) (by omega)
  exact bfnw_derandomizes_bpp hq hm' h hHard' hCsz hBPP

/-- **Seed length is the `k`-th root of the output length.** For the design with
`a + 1 = 2k`, the seed length `q^2` satisfies `(q^2)^k = q^{2k}`. -/
theorem bfnw_seed_pow (q k : ℕ) : (q ^ 2) ^ k = q ^ (2 * k) := by
  rw [← pow_mul]

/-- The deterministic simulator evaluates the randomized circuit once per seed: the seed
enumeration has exactly `2^d` entries. -/
theorem derandBPP_seed_count (d : ℕ) : (allFinVecs d).length = 2 ^ d :=
  allFinVecs_length d

end Generator

/-! ## Section 3: Infinitely-often subexponential derandomization -/

section InfinitelyOften

/-- **Infinitely-often subexponential derandomization with root parameter `k`.** For
infinitely many `q`, every promise-`BPP` circuit of size at most `sz (q^{2k})` that uses
`1 ≤ m ≤ q^{2k}` coins is decided on its promise by enumerating the `2^{q^2}` seeds of a
single generator, where the seed length satisfies `(q^2)^k = q^{2k}`. -/
def IoSubexpDerandomizes (k : ℕ) (sz : ℕ → ℕ) : Prop :=
  ∀ q₀ : ℕ, ∃ q : ℕ, q₀ ≤ q ∧ (q ^ 2) ^ k = q ^ (2 * k) ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ q ^ (2 * k) →
      ∃ G : (Fin (q ^ 2) → Bool) → (Fin m → Bool),
        ∀ (n : ℕ) (C : B2Circuit) (prom : (Fin n → Bool) → Prop) (L : (Fin n → Bool) → Bool),
          C.size ≤ sz (q ^ (2 * k)) → IsPromiseBPPCircuit n m C prom L →
            ∀ x, prom x → derandBPP n (q ^ 2) m G C x = L x

/-- The hardness parameters required at prime `q` for root parameter `k` and size bound
`sz`: no circuit of size `sz (q^{2k}) + 3 q^{2k} 2^{2k-1}` approximates `g` to within
`1/2 + 1/(6 q^{2k})`. -/
def BFNWHardAt (k : ℕ) (sz : ℕ → ℕ) (q : ℕ) (g : (Fin q → Bool) → Bool) : Prop :=
  IsAvgCaseHardB2 q (sz (q ^ (2 * k)) + 3 * q ^ (2 * k) * 2 ^ (2 * k - 1)) (6 * q ^ (2 * k)) g

/-- **BFNW infinitely-often subexponential derandomization.** Fix `k ≥ 1`. If for infinitely
many primes `q` the function `g q` satisfies `BFNWHardAt k sz q (g q)`, then
`IoSubexpDerandomizes k sz`: infinitely often, randomized circuits are simulated with seed
length equal to the `k`-th root of the block length. -/
theorem bfnw_io_subexp_derandomization (k : ℕ) (hk : 1 ≤ k) (sz : ℕ → ℕ)
    (g : (q : ℕ) → (Fin q → Bool) → Bool)
    (hHard : ∀ q₀ : ℕ, ∃ q : ℕ, q₀ ≤ q ∧ q.Prime ∧ BFNWHardAt k sz q (g q)) :
    IoSubexpDerandomizes k sz := by
  intro q₀
  obtain ⟨q, hq₀, hq, hHq⟩ := hHard q₀
  refine ⟨q, hq₀, bfnw_seed_pow q k, fun m hm1 hm => ?_⟩
  have ha : 2 * k - 1 + 1 = 2 * k := by omega
  have hm' : m ≤ q ^ (2 * k - 1 + 1) := by rw [ha]; exact hm
  refine ⟨bfnwGen q (2 * k - 1) hq (g q) hm', fun n C prom L hCsz hBPP => ?_⟩
  have hHq' : IsAvgCaseHardB2 q (sz (q ^ (2 * k)) + 3 * q ^ (2 * k - 1 + 1) * 2 ^ (2 * k - 1))
      (6 * q ^ (2 * k - 1 + 1)) (g q) := by
    rw [ha]; exact hHq
  exact bfnw_derandomizes_bpp_of_max hq hm1 hm' hHq' hCsz hBPP

/-- Infinitely-often derandomization for root parameter `k` is witnessed at block lengths
`q^{2k}` that are unbounded: every `q₀` is exceeded by some block length. -/
theorem IoSubexpDerandomizes.unbounded {k : ℕ} (hk : 1 ≤ k) {sz : ℕ → ℕ}
    (h : IoSubexpDerandomizes k sz) (m₀ : ℕ) :
    ∃ q, m₀ ≤ q ^ (2 * k) ∧ (q ^ 2) ^ k = q ^ (2 * k) := by
  obtain ⟨q, hq₀, hpow, _⟩ := h m₀
  refine ⟨q, ?_, hpow⟩
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · simp at hq₀; subst hq₀; exact Nat.zero_le _
  · exact le_trans hq₀ (Nat.le_self_pow (by omega) q)

/-- Derandomization for a larger size bound implies derandomization for a smaller one. -/
theorem IoSubexpDerandomizes.mono {k : ℕ} {sz sz' : ℕ → ℕ} (hle : ∀ m, sz' m ≤ sz m)
    (h : IoSubexpDerandomizes k sz) : IoSubexpDerandomizes k sz' := by
  intro q₀
  obtain ⟨q, hq₀, hpow, hG⟩ := h q₀
  refine ⟨q, hq₀, hpow, fun m hm1 hm => ?_⟩
  obtain ⟨G, hGspec⟩ := hG m hm1 hm
  exact ⟨G, fun n C prom L hCsz hBPP => hGspec n C prom L (le_trans hCsz (hle _)) hBPP⟩

/-- **All roots at once.** If the hardness hypothesis holds for every `k ≥ 1`, then
`IoSubexpDerandomizes k sz` holds for every `k ≥ 1`: for every `ε = 1/k > 0`, randomized
circuits have infinitely-often simulations with seed length `m^ε`. -/
theorem bfnw_io_subexp_all_roots (sz : ℕ → ℕ) (g : (q : ℕ) → (Fin q → Bool) → Bool)
    (hHard : ∀ k, 1 ≤ k → ∀ q₀ : ℕ, ∃ q : ℕ, q₀ ≤ q ∧ q.Prime ∧ BFNWHardAt k sz q (g q)) :
    ∀ k, 1 ≤ k → IoSubexpDerandomizes k sz :=
  fun k hk => bfnw_io_subexp_derandomization k hk sz g (hHard k hk)

/-- **Summary of the derandomization core.** Truncated polynomial designs are designs, the
seed length is the `k`-th root of the block length, and infinitely-often average-case
hardness at the `BFNWHardAt` parameters yields infinitely-often subexponential
derandomization of size-bounded promise-`BPP` circuits. -/
theorem bfnw_subexp_core_summary (k : ℕ) (hk : 1 ≤ k) (sz : ℕ → ℕ)
    (g : (q : ℕ) → (Fin q → Bool) → Bool) :
    (∀ q a (hq : q.Prime) m' (h : m' ≤ q ^ (a + 1)),
      IsNWDesign m' (q ^ 2) q a (truncDesign (bfnwDesign q a hq) h)) ∧
    (∀ q : ℕ, (q ^ 2) ^ k = q ^ (2 * k)) ∧
    ((∀ q₀ : ℕ, ∃ q : ℕ, q₀ ≤ q ∧ q.Prime ∧ BFNWHardAt k sz q (g q)) →
      IoSubexpDerandomizes k sz) :=
  ⟨fun q a hq _ h => isNWDesign_truncDesign (isNWDesign_bfnwDesign q a hq) h,
    fun q => bfnw_seed_pow q k, bfnw_io_subexp_derandomization k hk sz g⟩

end InfinitelyOften

end PNP.BFNWSubexpDerandomizationCore

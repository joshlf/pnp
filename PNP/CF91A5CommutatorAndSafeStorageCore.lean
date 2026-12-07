/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-!
# Cai–Furst (1991) Core: `A₅` Five-Cycle Commutator Algebra, `S₃`/`S₄` Solvability, and Safe-Storage Bottleneck Machines

This module develops the algebraic and complexity-theoretic foundation for Cai and Furst's
characterization of `PSPACE` via constant-width safe-storage bottleneck machines
(Jin-Yi Cai and Merrick Furst, *"PSPACE Survives Constant-Width Bottlenecks"*,
*International Journal of Foundations of Computer Science* 2(1):67–76, 1991,
`doi:10.1142/s0129054191000054`; conference version *"PSPACE Survives Three-Bit Bottlenecks"*,
*2nd IEEE Structure in Complexity Theory Conference (SCT '87)*, pp. 94–102,
`doi:10.1109/psct.1987.10319258`).

## Contents

1. **Polynomial Bounds and Fixed-Width Bit Codecs (`PolyBounded`, `natToBits`, `bitsToNat`):**
   Closure properties of polynomial resource bounds (`PolyBounded`) and injective fixed-width
   least-significant-first binary encoders for finite configurations and counters.
2. **Explicit `S₅` / `A₅` Five-Cycle Commutator Algebra (`alpha5`, `beta5`, `gamma5`, `IsFiveCycle`):**
   Constructive `5`-cycles `α, β, γ ∈ Equiv.Perm (Fin 5)` satisfying `α * β * α⁻¹ * β⁻¹ = γ`
   with `γ 0 = 3 ≠ 0`, computable conjugation (`fiveCycleConjFromGamma`), and computable
   commutator factorization (`fiveCycleCommLeft`, `fiveCycleCommRight`) showing that the set of
   `24` five-cycles in `A₅` is closed under conjugation and self-reproducing under commutators,
   together with the injective width embedding
   `embedPerm5ToW : Equiv.Perm (Fin 5) →* Equiv.Perm (Fin W)` for every `W ≥ 5`.
3. **Derived-Series Solvability of `S₃` and `S₄` versus Perfection of `A₅`:**
   Explicit proofs that `derivedSeries (Equiv.Perm (Fin 3)) 2 = ⊥` (derived length `2`) and
   `derivedSeries (Equiv.Perm (Fin 4)) 3 = ⊥` (derived length `3`, via the explicit Klein-four
   conjugation homomorphism `s4ToS3 : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3)`), yielding the
   universal depth-`3` commutator collapse identity on `S₄`, contrasted with
   `derivedSeries (alternatingGroup (Fin 5)) n = ⊤` and `¬ Group.IsSolvable (Equiv.Perm (Fin 5))`.
4. **Uniform `W`-State Safe-Storage Bottleneck Machines and Clocked `PSPACE`:**
   Concrete definitions of `PassEvaluator W`, `UniformBottleneckMachine W`,
   `UniformPermBottleneckMachine W`, `InUniformBottleneck W`, `InUniformPermBottleneck W`,
   `ClockedSpaceMachine`, and `InPSPACE`, followed by Direction 1 of Cai–Furst
   (`cf91_uniform_bottleneck_subset_pspace`): for every `W ≥ 1`, `InUniformBottleneck W L → InPSPACE L`.
-/

namespace PNP.CF91A5CommutatorAndSafeStorageCore

open scoped commutatorElement

/-! ## Section 1: Polynomial Resource Bounds and Fixed-Width Binary Codecs -/

/-- A resource function `f : ℕ → ℕ` is polynomially bounded when there exist constants `c, k : ℕ`
such that `f n ≤ c * (n + 1) ^ k` for every input length `n`. -/
def PolyBounded (f : ℕ → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ n : ℕ, f n ≤ c * (n + 1) ^ k

/-- Every constant function is polynomially bounded. -/
theorem polyBounded_const (c : ℕ) : PolyBounded (fun _ => c) :=
  ⟨c, 0, fun n => by simp⟩

/-- The identity function `n ↦ n` is polynomially bounded. -/
theorem polyBounded_id : PolyBounded (fun n => n) :=
  ⟨1, 1, fun n => by simp⟩

/-- Pointwise dominance preserves polynomial bounds. -/
theorem polyBounded_mono {f g : ℕ → ℕ} (hg : PolyBounded g) (hfg : ∀ n, f n ≤ g n) :
    PolyBounded f := by
  obtain ⟨c, k, hck⟩ := hg
  exact ⟨c, k, fun n => le_trans (hfg n) (hck n)⟩

private theorem pow_le_pow_max_left (n a b : ℕ) : (n + 1) ^ a ≤ (n + 1) ^ max a b :=
  Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left a b)

private theorem pow_le_pow_max_right (n a b : ℕ) : (n + 1) ^ b ≤ (n + 1) ^ max a b :=
  Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right a b)

/-- Pointwise addition preserves polynomial bounds. -/
theorem polyBounded_add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n + g n) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf
  obtain ⟨c₂, k₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, max k₁ k₂, fun n => ?_⟩
  have ha : f n ≤ c₁ * (n + 1) ^ max k₁ k₂ :=
    le_trans (h₁ n) (Nat.mul_le_mul_left c₁ (pow_le_pow_max_left n k₁ k₂))
  have hb : g n ≤ c₂ * (n + 1) ^ max k₁ k₂ :=
    le_trans (h₂ n) (Nat.mul_le_mul_left c₂ (pow_le_pow_max_right n k₁ k₂))
  rw [Nat.add_mul]
  exact Nat.add_le_add ha hb

/-- Pointwise multiplication preserves polynomial bounds. -/
theorem polyBounded_mul {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n * g n) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf
  obtain ⟨c₂, k₂, h₂⟩ := hg
  refine ⟨c₁ * c₂, k₁ + k₂, fun n => ?_⟩
  calc
    f n * g n ≤ (c₁ * (n + 1) ^ k₁) * (c₂ * (n + 1) ^ k₂) := Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = c₁ * c₂ * (n + 1) ^ (k₁ + k₂) := by rw [pow_add]; ring

/-- Scaling by a constant on the left preserves polynomial bounds. -/
theorem polyBounded_const_mul {f : ℕ → ℕ} (a : ℕ) (hf : PolyBounded f) :
    PolyBounded (fun n => a * f n) :=
  polyBounded_mul (polyBounded_const a) hf

/-- Adding a constant preserves polynomial bounds. -/
theorem polyBounded_add_const {f : ℕ → ℕ} (hf : PolyBounded f) (a : ℕ) :
    PolyBounded (fun n => f n + a) :=
  polyBounded_add hf (polyBounded_const a)

/-- Pointwise maximum preserves polynomial bounds. -/
theorem polyBounded_max {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => max (f n) (g n)) :=
  polyBounded_mono (polyBounded_add hf hg) (fun n => by omega)

/-- Fixed constant powers preserve polynomial bounds. -/
theorem polyBounded_pow {f : ℕ → ℕ} (hf : PolyBounded f) (m : ℕ) :
    PolyBounded (fun n => (f n) ^ m) := by
  induction m with
  | zero => simpa using polyBounded_const 1
  | succ m ih =>
    simpa [pow_succ] using polyBounded_mul ih hf

/-- For every natural number `n`, its binary bit length `Nat.size n` is at most `n`. -/
theorem nat_size_le_self (n : ℕ) : Nat.size n ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

/-- Binary bit-length (`Nat.size`) of a polynomially bounded function is polynomially bounded. -/
theorem polyBounded_size {f : ℕ → ℕ} (hf : PolyBounded f) :
    PolyBounded (fun n => Nat.size (f n)) :=
  polyBounded_mono hf (fun n => nat_size_le_self (f n))

/-- Composition of two polynomially bounded functions is polynomially bounded. -/
theorem polyBounded_comp {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f (g n)) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf
  have hbase : PolyBounded (fun n => g n + 1) := polyBounded_add_const hg 1
  have hpow : PolyBounded (fun n => (g n + 1) ^ k₁) := polyBounded_pow hbase k₁
  exact polyBounded_mono (polyBounded_const_mul c₁ hpow) (fun n => h₁ (g n))

/-- Encodes a natural number `n` into its `w` least-significant binary digits. -/
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, n => (n % 2 == 1) :: natToBits w (n / 2)

/-- Decodes a least-significant-first bit-list back into a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `natToBits w n` always has exact length `w`. -/
@[simp] theorem natToBits_length : ∀ (w n : ℕ), (natToBits w n).length = w
  | 0, _ => rfl
  | w + 1, n => by simp [natToBits, natToBits_length w]

/-- Decoding `natToBits w n` recovers `n % 2 ^ w`. -/
theorem bitsToNat_natToBits : ∀ (w n : ℕ), bitsToNat (natToBits w n) = n % 2 ^ w
  | 0, n => by simp [natToBits, bitsToNat, Nat.mod_one]
  | w + 1, n => by
    simp only [natToBits, bitsToNat, bitsToNat_natToBits w]
    rw [pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- On values `n < 2 ^ w`, `bitsToNat` is an exact left inverse of `natToBits w`. -/
theorem bitsToNat_natToBits_of_lt {w n : ℕ} (hn : n < 2 ^ w) :
    bitsToNat (natToBits w n) = n := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hn]

/-- Every bit-list `bs` decodes to a value strictly below `2 ^ bs.length`. -/
theorem bitsToNat_lt_two_pow : ∀ (bs : List Bool), bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt_two_pow bs
    simp only [bitsToNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- Re-encoding `bitsToNat bs` at width `bs.length` recovers `bs` identically. -/
theorem natToBits_bitsToNat : ∀ (bs : List Bool), natToBits bs.length (bitsToNat bs) = bs
  | [] => rfl
  | b :: bs => by
    simp only [List.length_cons, natToBits, bitsToNat]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have hm : (2 * bitsToNat bs) % 2 = 0 := by omega
      have hd : (2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
      simp [hm, hd, natToBits_bitsToNat bs]
    · simp only [↓reduceIte]
      have hm : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
      have hd : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
      simp [hm, hd, natToBits_bitsToNat bs]

/-- Every natural number `n` lies strictly below `2 ^ Nat.size n`. -/
theorem lt_two_pow_size (n : ℕ) : n < 2 ^ Nat.size n :=
  Nat.lt_size_self n

/-- Pads a bit-list `bs` on the right with `false` bits to reach target length `w`. -/
def padBitsRight (w : ℕ) (bs : List Bool) : List Bool :=
  bs ++ List.replicate (w - bs.length) false

/-- When `bs.length ≤ w`, `padBitsRight w bs` has exact length `w`. -/
theorem padBitsRight_length {w : ℕ} {bs : List Bool} (h : bs.length ≤ w) :
    (padBitsRight w bs).length = w := by
  simp [padBitsRight, h]

/-- Taking the original prefix of `padBitsRight w bs` recovers `bs`. -/
theorem take_padBitsRight {w : ℕ} {bs : List Bool} :
    (padBitsRight w bs).take bs.length = bs := by
  simp [padBitsRight]

/-- Splits a bit-list at position `k`, returning `(bs.take k, bs.drop k)` when `k ≤ bs.length`. -/
def splitBitsAt (k : ℕ) (bs : List Bool) : Option (List Bool × List Bool) :=
  if k ≤ bs.length then some (bs.take k, bs.drop k) else none

/-- Splitting `a ++ b` at `a.length` returns `some (a, b)`. -/
@[simp] theorem splitBitsAt_append (a b : List Bool) :
    splitBitsAt a.length (a ++ b) = some (a, b) := by
  simp [splitBitsAt]

/-- Splitting `a ++ b` at `k = a.length` returns `some (a, b)`. -/
theorem splitBitsAt_append_eq {k : ℕ} {a b : List Bool} (h : a.length = k) :
    splitBitsAt k (a ++ b) = some (a, b) := by
  rw [← h, splitBitsAt_append]

/-! ## Section 2: Explicit `S₅` / `A₅` Five-Cycle Commutator Algebra -/

/-- Explicit group commutator `[a, b] = a * b * a⁻¹ * b⁻¹`. -/
def gcomm {G : Type*} [Group G] (a b : G) : G :=
  a * b * a⁻¹ * b⁻¹

/-- The commutator with `1` on the left vanishes. -/
@[simp] theorem gcomm_one_left {G : Type*} [Group G] (b : G) : gcomm (1 : G) b = 1 := by
  simp [gcomm]

/-- The commutator with `1` on the right vanishes. -/
@[simp] theorem gcomm_one_right {G : Type*} [Group G] (a : G) : gcomm a (1 : G) = 1 := by
  simp [gcomm]

/-- Conjugation distributes over group commutators: `g * [a, b] * g⁻¹ = [g * a * g⁻¹, g * b * g⁻¹]`. -/
theorem gcomm_conj {G : Type*} [Group G] (g a b : G) :
    g * gcomm a b * g⁻¹ = gcomm (g * a * g⁻¹) (g * b * g⁻¹) := by
  simp only [gcomm]
  group

/-- The explicit commutator `gcomm a b` equals Mathlib's `⁅a, b⁆`. -/
theorem gcomm_eq_commutatorElement {G : Type*} [Group G] (a b : G) :
    gcomm a b = ⁅a, b⁆ := rfl

/-- If `a` and `b` lie in `derivedSeries G n`, then `gcomm a b` lies in `derivedSeries G (n + 1)`. -/
theorem gcomm_mem_derivedSeries {G : Type*} [Group G] {n : ℕ} {a b : G}
    (ha : a ∈ derivedSeries G n) (hb : b ∈ derivedSeries G n) :
    gcomm a b ∈ derivedSeries G (n + 1) := by
  rw [derivedSeries_succ, gcomm_eq_commutatorElement]
  exact Subgroup.commutator_mem_commutator ha hb

/-- Builds a permutation of `Fin 5` from an explicit forward table `f` and inverse table `g`
satisfying mutual inverse identities. -/
def mkPerm5 (f g : Fin 5 → Fin 5) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) :
    Equiv.Perm (Fin 5) :=
  ⟨f, g, hgf, hfg⟩

/-- First canonical `5`-cycle witness `α = (0 1 2 3 4) ∈ S₅`. -/
def alpha5 : Equiv.Perm (Fin 5) :=
  mkPerm5
    (fun i => match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0)
    (fun i => match i with | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3)
    (by decide)
    (by decide)

/-- Second canonical `5`-cycle witness `β = (0 2 4 3 1) ∈ S₅`. -/
def beta5 : Equiv.Perm (Fin 5) :=
  mkPerm5
    (fun i => match i with | 0 => 2 | 1 => 0 | 2 => 4 | 3 => 1 | 4 => 3)
    (fun i => match i with | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 4 | 4 => 2)
    (by decide)
    (by decide)

/-- Resultant `5`-cycle commutator witness `γ = (0 3 2 4 1) = [α, β] ∈ A₅`. -/
def gamma5 : Equiv.Perm (Fin 5) :=
  mkPerm5
    (fun i => match i with | 0 => 3 | 1 => 0 | 2 => 4 | 3 => 2 | 4 => 1)
    (fun i => match i with | 0 => 1 | 1 => 4 | 2 => 3 | 3 => 0 | 4 => 2)
    (by decide)
    (by decide)

/-- **Barrington / Cai–Furst `A₅` Commutator Identity:** `α * β * α⁻¹ * β⁻¹ = γ`. -/
theorem alpha5_beta5_comm_eq_gamma5 : gcomm alpha5 beta5 = gamma5 := by
  decide

/-- The witness `5`-cycle `γ` is nontrivial (`γ ≠ 1`). -/
theorem gamma5_ne_one : gamma5 ≠ 1 := by
  decide

/-- On state `0 : Fin 5`, the witness `5`-cycle outputs `3`. -/
theorem gamma5_zero_eq : gamma5 0 = 3 := by
  decide

/-- The witness `5`-cycle moves state `0` (`γ 0 ≠ 0`), separating accepting from rejecting outputs. -/
theorem gamma5_zero_ne_zero : gamma5 0 ≠ 0 := by
  decide

/-- `α` has order dividing `5` (`α ^ 5 = 1`). -/
theorem alpha5_pow_five : alpha5 ^ 5 = 1 := by
  decide

/-- `β` has order dividing `5` (`β ^ 5 = 1`). -/
theorem beta5_pow_five : beta5 ^ 5 = 1 := by
  decide

/-- `γ` has order dividing `5` (`γ ^ 5 = 1`). -/
theorem gamma5_pow_five : gamma5 ^ 5 = 1 := by
  decide

/-- `α` is an even permutation (`sign α = 1`, hence `α ∈ A₅`). -/
theorem sign_alpha5 : Equiv.Perm.sign alpha5 = 1 := by
  decide

/-- `β` is an even permutation (`sign β = 1`, hence `β ∈ A₅`). -/
theorem sign_beta5 : Equiv.Perm.sign beta5 = 1 := by
  decide

/-- `γ` is an even permutation (`sign γ = 1`, hence `γ ∈ A₅`). -/
theorem sign_gamma5 : Equiv.Perm.sign gamma5 = 1 := by
  decide

/-- A permutation `σ ∈ Equiv.Perm (Fin 5)` is a `5`-cycle iff `σ ^ 5 = 1` and `σ ≠ 1`.
Because `5` is prime, every non-identity permutation in `S₅` whose `5`-th power is `1` has a
single cycle of length `5`. -/
def IsFiveCycle (σ : Equiv.Perm (Fin 5)) : Prop :=
  σ ^ 5 = 1 ∧ σ ≠ 1

instance : DecidablePred IsFiveCycle := fun σ => by
  unfold IsFiveCycle
  infer_instance

/-- `α` is a `5`-cycle. -/
theorem isFiveCycle_alpha5 : IsFiveCycle alpha5 := by
  decide

/-- `β` is a `5`-cycle. -/
theorem isFiveCycle_beta5 : IsFiveCycle beta5 := by
  decide

/-- `γ` is a `5`-cycle. -/
theorem isFiveCycle_gamma5 : IsFiveCycle gamma5 := by
  decide

/-- The inverse of any `5`-cycle is a `5`-cycle. -/
theorem isFiveCycle_inv {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) :
    IsFiveCycle c⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [inv_pow, hc.1, inv_one]
  · intro h
    exact hc.2 (inv_eq_one.mp h)

/-- Conjugation in `S₅` preserves the property of being a `5`-cycle. -/
theorem isFiveCycle_conj (g : Equiv.Perm (Fin 5)) {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) :
    IsFiveCycle (g * c * g⁻¹) := by
  refine ⟨?_, ?_⟩
  · rw [conj_pow, hc.1, mul_one, mul_inv_cancel]
  · intro h
    apply hc.2
    calc
      c = g⁻¹ * (g * c * g⁻¹) * g := by group
      _ = g⁻¹ * 1 * g := by rw [h]
      _ = 1 := by group

/-- Every `5`-cycle in `S₅` is an even permutation (`sign c = 1`). -/
theorem isFiveCycle_sign_eq_one {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) :
    Equiv.Perm.sign c = 1 := by
  have h5 : (Equiv.Perm.sign c) ^ 5 = 1 := by
    rw [← map_pow, hc.1, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign c) with h | h
  · exact h
  · rw [h] at h5
    exact absurd h5 (by decide)

/-- Every `5`-cycle lies in the alternating group `A₅ = alternatingGroup (Fin 5)`. -/
theorem isFiveCycle_mem_alternatingGroup {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) :
    c ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  exact isFiveCycle_sign_eq_one hc

/-- Orbit map `k ↦ (c ^ k.val) 0` of a permutation `c : Equiv.Perm (Fin 5)` starting at `0`. -/
def orbit5 (c : Equiv.Perm (Fin 5)) (k : Fin 5) : Fin 5 :=
  (c ^ k.val) 0

private theorem perm_pow_add_apply {α : Type*} (c : Equiv.Perm α) (m n : ℕ) (y : α) :
    (c ^ (m + n)) y = (c ^ m) ((c ^ n) y) := by
  rw [pow_add, Equiv.Perm.mul_apply]

private theorem perm_pow_fixed_of_lt5 {c : Equiv.Perm (Fin 5)} (h5 : c ^ 5 = 1) {y : Fin 5}
    (hy : c y ≠ y) : ∀ k : Fin 5, k.val ≠ 0 → (c ^ k.val) y ≠ y := by
  intro k hk hfix
  have hpow : ∀ m : ℕ, (c ^ (m * k.val)) y = y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hfix, ih]
  fin_cases k
  · exact hk rfl
  · exact hy (by simpa using hfix)
  · have h4 : (c ^ 4) y = y := by simpa using hpow 2
    have h1 : c y = y := by
      have : (c ^ 5) y = c ((c ^ 4) y) := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [h5, Equiv.Perm.one_apply, h4] at this
      exact this.symm
    exact hy h1
  · have h6 : (c ^ 6) y = y := by simpa using hpow 2
    have h1 : c y = y := by
      have : (c ^ 6) y = c ((c ^ 5) y) := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [h5, Equiv.Perm.one_apply] at this
      rw [← this, h6]
    exact hy h1
  · have h1 : c y = y := by
      have : (c ^ 5) y = c ((c ^ 4) y) := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [h5, Equiv.Perm.one_apply, hfix] at this
      exact this.symm
    exact hy h1

private theorem orbit_bijective_of_moved {c : Equiv.Perm (Fin 5)} (h5 : c ^ 5 = 1) {y : Fin 5}
    (hy : c y ≠ y) : Function.Bijective (fun k : Fin 5 => (c ^ k.val) y) := by
  rw [← Finite.injective_iff_bijective]
  intro i j hij
  have hlt_case : ∀ a b : Fin 5, (c ^ a.val) y = (c ^ b.val) y → a.val < b.val → False := by
    intro a b hab hlt
    let d : Fin 5 := ⟨b.val - a.val, by omega⟩
    have hd0 : d.val ≠ 0 := by dsimp [d]; omega
    have hsum : d.val + a.val = b.val := by dsimp [d]; omega
    have hfix : (c ^ d.val) y = y := by
      apply (c ^ a.val).injective
      calc
        (c ^ a.val) ((c ^ d.val) y) = (c ^ (a.val + d.val)) y :=
          (perm_pow_add_apply c a.val d.val y).symm
        _ = (c ^ b.val) y := by rw [Nat.add_comm, hsum]
        _ = (c ^ a.val) y := hab.symm
    exact perm_pow_fixed_of_lt5 h5 hy d hd0 hfix
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact absurd hlt (fun h => hlt_case i j hij h)
  · exact Fin.ext heq
  · exact absurd hgt (fun h => hlt_case j i hij.symm h)

/-- Every `5`-cycle has no fixed points, and its orbit starting at `0` is a bijection on `Fin 5`. -/
theorem isFiveCycle_orbit_bijective_and_no_fix (c : Equiv.Perm (Fin 5)) (hc : IsFiveCycle c) :
    Function.Bijective (orbit5 c) ∧ ∀ x : Fin 5, c x ≠ x := by
  have hex : ∃ y : Fin 5, c y ≠ y := by
    by_contra hall
    push Not at hall
    apply hc.2
    ext x
    exact congrArg Fin.val (hall x)
  obtain ⟨y, hy⟩ := hex
  have hbijy := orbit_bijective_of_moved hc.1 hy
  have hnofix : ∀ x : Fin 5, c x ≠ x := by
    intro x hcx
    obtain ⟨k, rfl⟩ := hbijy.2 x
    have hcy : c y = y := by
      apply (c ^ k.val).injective
      calc
        (c ^ k.val) (c y) = (c ^ (k.val + 1)) y := by rw [pow_succ, Equiv.Perm.mul_apply]
        _ = c ((c ^ k.val) y) := by rw [pow_succ', Equiv.Perm.mul_apply]
        _ = (c ^ k.val) y := hcx
    exact hy hcy
  exact ⟨orbit_bijective_of_moved hc.1 (hnofix 0), hnofix⟩

/-- A permutation in `S₅` is a `5`-cycle iff the `5`-step orbit of `0` is a bijection on `Fin 5`. -/
theorem isFiveCycle_iff_orbit_bijective (c : Equiv.Perm (Fin 5)) :
    IsFiveCycle c ↔ Function.Bijective (orbit5 c) := by
  constructor
  · exact fun hc => (isFiveCycle_orbit_bijective_and_no_fix c hc).1
  · intro hbij
    have h5 : c ^ 5 = 1 := by
      have h0 : (c ^ 5) 0 = 0 := by
        have hsurj := hbij.2 ((c ^ 5) 0)
        obtain ⟨k, hk⟩ := hsurj
        by_contra hne
        have hk0 : k.val ≠ 0 := by
          intro hz
          apply hne
          rw [← hk]; simp [orbit5, hz]
        have hlt : 5 - k.val < 5 := by omega
        have heq : orbit5 c ⟨5 - k.val, hlt⟩ = 0 := by
          apply (c ^ k.val).injective
          calc
            (c ^ k.val) (orbit5 c ⟨5 - k.val, hlt⟩)
                = (c ^ (k.val + (5 - k.val))) 0 := (perm_pow_add_apply c k.val (5 - k.val) 0).symm
            _ = (c ^ 5) 0 := by rw [Nat.add_sub_of_le (Nat.le_of_lt k.isLt)]
            _ = (c ^ k.val) 0 := hk.symm
        have h0eq : orbit5 c 0 = 0 := rfl
        have hk' := hbij.1 (heq.trans h0eq.symm)
        have : (5 - k.val : ℕ) = 0 := congrArg Fin.val hk'
        omega
      ext x
      obtain ⟨k, rfl⟩ := hbij.2 x
      change ((c ^ 5) ((c ^ k.val) 0)).val = ((c ^ k.val) 0).val
      have : (c ^ 5) ((c ^ k.val) 0) = (c ^ k.val) ((c ^ 5) 0) := by
        rw [← perm_pow_add_apply, Nat.add_comm, perm_pow_add_apply]
      rw [this, h0]
    have hne : c ≠ 1 := by
      intro h1
      have h01 : orbit5 c 0 = orbit5 c 1 := by simp [orbit5, h1]
      exact absurd (hbij.1 h01) (by decide)
    exact ⟨h5, hne⟩

/-- A permutation in `S₅` is a `5`-cycle iff `c ^ 5 = 1` and `c` has no fixed point. -/
theorem isFiveCycle_iff_no_fixed_point (c : Equiv.Perm (Fin 5)) :
    IsFiveCycle c ↔ c ^ 5 = 1 ∧ ∀ x : Fin 5, c x ≠ x := by
  constructor
  · intro hc
    exact ⟨hc.1, (isFiveCycle_orbit_bijective_and_no_fix c hc).2⟩
  · rintro ⟨h5, hnofix⟩
    refine ⟨h5, fun h1 => hnofix 0 ?_⟩
    simp [h1]

/-- Orbit index of each point of `Fin 5` along the witness `5`-cycle `γ = (0 3 2 4 1)`:
`0 ↦ 0`, `3 ↦ 1`, `2 ↦ 2`, `4 ↦ 3`, `1 ↦ 4`. -/
def gamma5Index : Fin 5 → Fin 5
  | 0 => 0
  | 3 => 1
  | 2 => 2
  | 4 => 3
  | 1 => 4

/-- `gamma5Index` is the exact inverse of `orbit5 gamma5`. -/
theorem gamma5Index_orbit5 (k : Fin 5) : gamma5Index (orbit5 gamma5 k) = k := by
  revert k
  decide

/-- `orbit5 gamma5` is the exact inverse of `gamma5Index`. -/
theorem orbit5_gamma5Index (x : Fin 5) : orbit5 gamma5 (gamma5Index x) = x := by
  revert x
  decide

/-- Stepping by `gamma5` advances `gamma5Index` by `+ 1 (mod 5)`. -/
theorem gamma5Index_gamma5 (x : Fin 5) :
    gamma5Index (gamma5 x) = ⟨(gamma5Index x).val + 1 - if (gamma5Index x).val = 4 then 5 else 0, by
      fin_cases x <;> decide⟩ := by
  revert x
  decide

/-- Forward map of the computable conjugator sending the orbit of `γ` to the orbit of `c`. -/
def conjFwd (c : Equiv.Perm (Fin 5)) (x : Fin 5) : Fin 5 :=
  orbit5 c (gamma5Index x)

/-- Inverse lookup map for `conjFwd c` (searches `Fin 5` exhaustively in `O(1)` time,
yielding a purely computable inverse whenever `IsFiveCycle c`). -/
def conjInv (c : Equiv.Perm (Fin 5)) (y : Fin 5) : Fin 5 :=
  if conjFwd c 0 = y then 0
  else if conjFwd c 1 = y then 1
  else if conjFwd c 2 = y then 2
  else if conjFwd c 3 = y then 3
  else 4

/-- When `c` is a `5`-cycle, `conjFwd c` is bijective on `Fin 5`. -/
theorem conjFwd_bijective {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) :
    Function.Bijective (conjFwd c) := by
  have h1 : Function.Bijective (orbit5 c) := (isFiveCycle_iff_orbit_bijective c).mp hc
  have h2 : Function.Bijective gamma5Index :=
    Function.bijective_iff_has_inverse.mpr ⟨orbit5 gamma5, orbit5_gamma5Index, gamma5Index_orbit5⟩
  exact h1.comp h2

/-- When `c` is a `5`-cycle, `conjFwd c` and `conjInv c` are mutual inverses. -/
theorem conjFwd_conjInv_spec (c : Equiv.Perm (Fin 5)) (hc : IsFiveCycle c) :
    (∀ x : Fin 5, conjInv c (conjFwd c x) = x) ∧
    (∀ y : Fin 5, conjFwd c (conjInv c y) = y) := by
  have hbij := conjFwd_bijective hc
  have hright : ∀ y : Fin 5, conjFwd c (conjInv c y) = y := by
    intro y
    obtain ⟨x, rfl⟩ := hbij.2 y
    unfold conjInv
    split_ifs with h0 h1 h2 h3
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · fin_cases x
      · exact absurd rfl h0
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact absurd rfl h3
      · rfl
  refine ⟨fun x => hbij.1 (hright (conjFwd c x)), hright⟩

/-- Purely computable conjugator `g ∈ S₅` satisfying `g * γ * g⁻¹ = c` whenever `IsFiveCycle c`
(defaults to `1` on non-`5`-cycles). -/
def fiveCycleConjFromGamma (c : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 5) :=
  if hc : IsFiveCycle c then
    mkPerm5 (conjFwd c) (conjInv c)
      (conjFwd_conjInv_spec c hc).2
      (conjFwd_conjInv_spec c hc).1
  else
    1

/-- Applying `fiveCycleConjFromGamma c` on a `5`-cycle equals `conjFwd c`. -/
theorem fiveCycleConjFromGamma_apply {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) (x : Fin 5) :
    fiveCycleConjFromGamma c x = conjFwd c x := by
  simp [fiveCycleConjFromGamma, hc, mkPerm5]

/-- For every `5`-cycle `c`, `fiveCycleConjFromGamma c` conjugates `γ` onto `c`. -/
theorem fiveCycleConjFromGamma_spec (c : Equiv.Perm (Fin 5)) (hc : IsFiveCycle c) :
    fiveCycleConjFromGamma c * gamma5 * (fiveCycleConjFromGamma c)⁻¹ = c := by
  rw [mul_inv_eq_iff_eq_mul]
  ext x
  simp only [Equiv.Perm.mul_apply, fiveCycleConjFromGamma_apply hc]
  unfold conjFwd orbit5
  fin_cases x
  · change ((c ^ 1) 0).val = (c ((c ^ 0) 0)).val; simp
  · have h5 : (c ^ 5) 0 = 0 := by rw [hc.1]; rfl
    change ((c ^ 0) 0).val = (c ((c ^ 4) 0)).val
    have : c ((c ^ 4) 0) = (c ^ 5) 0 := by
      change (c * c ^ 4) 0 = (c ^ 5) 0
      rw [← pow_succ']
    rw [this, h5]; rfl
  · change ((c ^ 3) 0).val = (c ((c ^ 2) 0)).val
    exact congrArg Fin.val (by change (c ^ 3) 0 = (c * c ^ 2) 0; rw [← pow_succ'])
  · change ((c ^ 2) 0).val = (c ((c ^ 1) 0)).val
    exact congrArg Fin.val (by change (c ^ 2) 0 = (c * c ^ 1) 0; rw [← pow_succ'])
  · change ((c ^ 4) 0).val = (c ((c ^ 3) 0)).val
    exact congrArg Fin.val (by change (c ^ 4) 0 = (c * c ^ 3) 0; rw [← pow_succ'])

/-- Builds the unique `5`-cycle sending `0 ↦ σ 0 + 1 ↦ σ 1 + 1 ↦ σ 2 + 1 ↦ σ 3 + 1 ↦ 0` from any
permutation `σ ∈ Equiv.Perm (Fin 4)`. -/
def fiveCycleOfPerm4 (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 5) :=
  let g : Equiv.Perm (Fin 5) :=
    { toFun := fun i =>
        match i with
        | 0 => 0
        | ⟨k + 1, hk⟩ => ⟨(σ ⟨k, by omega⟩).val + 1, by omega⟩
      invFun := fun i =>
        match i with
        | 0 => 0
        | ⟨k + 1, hk⟩ => ⟨(σ⁻¹ ⟨k, by omega⟩).val + 1, by omega⟩
      left_inv := fun i => by
        rcases i with ⟨_ | k, hk⟩
        · rfl
        · ext; simp
      right_inv := fun i => by
        rcases i with ⟨_ | k, hk⟩
        · rfl
        · ext; simp }
  g * alpha5 * g⁻¹

/-- `fiveCycleOfPerm4 σ` is always a `5`-cycle. -/
theorem fiveCycleOfPerm4_isFiveCycle (σ : Equiv.Perm (Fin 4)) :
    IsFiveCycle (fiveCycleOfPerm4 σ) :=
  isFiveCycle_conj _ isFiveCycle_alpha5

private theorem fiveCycleOfPerm4_orbit (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :
    orbit5 (fiveCycleOfPerm4 σ) ⟨j.val + 1, by omega⟩ = ⟨(σ j).val + 1, by omega⟩ := by
  unfold orbit5 fiveCycleOfPerm4
  rw [conj_pow]
  fin_cases j <;> simp [alpha5, mkPerm5, Equiv.Perm.mul_apply, pow_succ]

/-- `fiveCycleOfPerm4` is injective on `Equiv.Perm (Fin 4)`. -/
theorem fiveCycleOfPerm4_injective : Function.Injective fiveCycleOfPerm4 := by
  intro σ τ h
  ext j
  have h1 := congrArg (fun p => (orbit5 p ⟨j.val + 1, by omega⟩).val) h
  rw [fiveCycleOfPerm4_orbit σ j, fiveCycleOfPerm4_orbit τ j] at h1
  dsimp only at h1
  omega

/-- Every `5`-cycle in `S₅` arises as `fiveCycleOfPerm4 σ` for a unique `σ ∈ Equiv.Perm (Fin 4)`. -/
theorem fiveCycleOfPerm4_surjective {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) :
    ∃ σ : Equiv.Perm (Fin 4), fiveCycleOfPerm4 σ = c := by
  have hbij := (isFiveCycle_iff_orbit_bijective c).mp hc
  have hnz : ∀ j : Fin 4, (orbit5 c ⟨j.val + 1, by omega⟩).val ≠ 0 := by
    intro j hz
    have h0 : orbit5 c ⟨j.val + 1, by omega⟩ = orbit5 c 0 := Fin.ext hz
    have heq := hbij.1 h0
    have : j.val + 1 = 0 := congrArg Fin.val heq
    omega
  let fwd : Fin 4 → Fin 4 := fun j => ⟨(orbit5 c ⟨j.val + 1, by omega⟩).val - 1, by
    have := (orbit5 c ⟨j.val + 1, by omega⟩).isLt; omega⟩
  have hfwd_inj : Function.Injective fwd := by
    intro j₁ j₂ h
    have h1 : (orbit5 c ⟨j₁.val + 1, by omega⟩).val - 1 =
        (orbit5 c ⟨j₂.val + 1, by omega⟩).val - 1 := congrArg Fin.val h
    have hnz1 := hnz j₁
    have hnz2 := hnz j₂
    have heq : orbit5 c ⟨j₁.val + 1, by omega⟩ = orbit5 c ⟨j₂.val + 1, by omega⟩ :=
      Fin.ext (by omega)
    have hidx := hbij.1 heq
    ext
    have : j₁.val + 1 = j₂.val + 1 := congrArg Fin.val hidx
    omega
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfwd_inj)
  refine ⟨σ, ?_⟩
  have horb : ∀ k : Fin 5, orbit5 (fiveCycleOfPerm4 σ) k = orbit5 c k := by
    intro k
    rcases k with ⟨_ | j, hk⟩
    · rfl
    · rw [fiveCycleOfPerm4_orbit σ ⟨j, by omega⟩]
      ext
      simp only [σ, Equiv.ofBijective_apply, fwd]
      have hnzj := hnz ⟨j, by omega⟩
      dsimp only at hnzj ⊢
      omega
  have hc' := fiveCycleOfPerm4_isFiveCycle σ
  ext x
  obtain ⟨k, rfl⟩ := hbij.2 x
  have hstep : ∀ (p : Equiv.Perm (Fin 5)), p ^ 5 = 1 →
      p (orbit5 p k) = orbit5 p ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by
    intro p hp
    unfold orbit5
    fin_cases k
    · change p ((p ^ 0) 0) = (p ^ 1) 0; simp
    · change (p * p ^ 1) 0 = (p ^ 2) 0; rw [← pow_succ']
    · change (p * p ^ 2) 0 = (p ^ 3) 0; rw [← pow_succ']
    · change (p * p ^ 3) 0 = (p ^ 4) 0; rw [← pow_succ']
    · change (p * p ^ 4) 0 = (p ^ 0) 0
      rw [← pow_succ', hp]; rfl
  apply congrArg Fin.val
  calc
    (fiveCycleOfPerm4 σ) (orbit5 c k)
        = (fiveCycleOfPerm4 σ) (orbit5 (fiveCycleOfPerm4 σ) k) := by rw [horb k]
    _ = orbit5 (fiveCycleOfPerm4 σ) ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := hstep _ hc'.1
    _ = orbit5 c ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := horb _
    _ = c (orbit5 c k) := (hstep _ hc.1).symm

/-- There are exactly `4! = 24` five-cycles in `S₅`. -/
theorem isFiveCycle_card_eq_24 :
    (Finset.univ.filter IsFiveCycle).card = 24 := by
  have heq : (Finset.univ.filter IsFiveCycle).card = Fintype.card { c : Equiv.Perm (Fin 5) // IsFiveCycle c } := by
    rw [Fintype.card_subtype]
  rw [heq]
  let e : Equiv.Perm (Fin 4) ≃ { c : Equiv.Perm (Fin 5) // IsFiveCycle c } :=
    Equiv.ofBijective (fun σ => ⟨fiveCycleOfPerm4 σ, fiveCycleOfPerm4_isFiveCycle σ⟩)
      ⟨fun σ τ h => fiveCycleOfPerm4_injective (congrArg Subtype.val h),
       fun ⟨c, hc⟩ => let ⟨σ, hσ⟩ := fiveCycleOfPerm4_surjective hc; ⟨σ, Subtype.ext hσ⟩⟩
  rw [← Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
  decide

/-- Any two `5`-cycles in `S₅` are conjugate in `S₅`. -/
theorem exists_conj_eq_of_isFiveCycle {c₁ c₂ : Equiv.Perm (Fin 5)}
    (h₁ : IsFiveCycle c₁) (h₂ : IsFiveCycle c₂) :
    ∃ g : Equiv.Perm (Fin 5), g * c₁ * g⁻¹ = c₂ := by
  let g₁ := fiveCycleConjFromGamma c₁
  let g₂ := fiveCycleConjFromGamma c₂
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  have hc₁ : g₁ * gamma5 * g₁⁻¹ = c₁ := fiveCycleConjFromGamma_spec c₁ h₁
  have hc₂ : g₂ * gamma5 * g₂⁻¹ = c₂ := fiveCycleConjFromGamma_spec c₂ h₂
  have hγ : gamma5 = g₁⁻¹ * c₁ * g₁ := by
    calc
      gamma5 = g₁⁻¹ * (g₁ * gamma5 * g₁⁻¹) * g₁ := by group
      _ = g₁⁻¹ * c₁ * g₁ := by rw [hc₁]
  calc
    (g₂ * g₁⁻¹) * c₁ * (g₂ * g₁⁻¹)⁻¹ = g₂ * (g₁⁻¹ * c₁ * g₁) * g₂⁻¹ := by group
    _ = g₂ * gamma5 * g₂⁻¹ := by rw [← hγ]
    _ = c₂ := hc₂

/-- Fast single-scrutiny forward table for the explicit `5`-cycle `(0 x₁ x₂ x₃ x₄)` on `Fin 5`. -/
def cycle5Fwd (x1 x2 x3 x4 y : Fin 5) : Fin 5 :=
  match y with
  | 0 => x1
  | 1 => if x1 = 1 then x2 else if x2 = 1 then x3 else if x3 = 1 then x4 else 0
  | 2 => if x1 = 2 then x2 else if x2 = 2 then x3 else if x3 = 2 then x4 else 0
  | 3 => if x1 = 3 then x2 else if x2 = 3 then x3 else if x3 = 3 then x4 else 0
  | 4 => if x1 = 4 then x2 else if x2 = 4 then x3 else if x3 = 4 then x4 else 0

/-- Fast single-scrutiny inverse table for the explicit `5`-cycle `(0 x₁ x₂ x₃ x₄)` on `Fin 5`. -/
def cycle5Inv (x1 x2 x3 x4 y : Fin 5) : Fin 5 :=
  match y with
  | 0 => x4
  | 1 => if x4 = 1 then x3 else if x3 = 1 then x2 else if x2 = 1 then x1 else 0
  | 2 => if x4 = 2 then x3 else if x3 = 2 then x2 else if x2 = 2 then x1 else 0
  | 3 => if x4 = 3 then x3 else if x3 = 3 then x2 else if x2 = 3 then x1 else 0
  | 4 => if x4 = 4 then x3 else if x3 = 4 then x2 else if x2 = 4 then x1 else 0

private theorem cycle5Fwd_eq_ite (x1 x2 x3 x4 y : Fin 5) :
    cycle5Fwd x1 x2 x3 x4 y =
      if y = 0 then x1
      else if x1 = y then x2
      else if x2 = y then x3
      else if x3 = y then x4
      else 0 := by
  fin_cases y <;> rfl

private theorem cycle5Inv_eq_ite (x1 x2 x3 x4 y : Fin 5) :
    cycle5Inv x1 x2 x3 x4 y =
      if y = 0 then x4
      else if x4 = y then x3
      else if x3 = y then x2
      else if x2 = y then x1
      else 0 := by
  fin_cases y <;> rfl

private theorem fin5_mem_of_distinct {x1 x2 x3 x4 : Fin 5}
    (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) (h4 : x4 ≠ 0)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) (y : Fin 5) :
    y = 0 ∨ y = x1 ∨ y = x2 ∨ y = x3 ∨ y = x4 := by
  let f : Fin 5 → Fin 5 := fun k =>
    match k with | 0 => 0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab h1 | exact absurd hab h2 | exact absurd hab h3 |
        exact absurd hab h4 | exact absurd hab.symm h1 | exact absurd hab.symm h2 |
        exact absurd hab.symm h3 | exact absurd hab.symm h4 | exact absurd hab h12 |
        exact absurd hab.symm h12 | exact absurd hab h13 | exact absurd hab.symm h13 |
        exact absurd hab h14 | exact absurd hab.symm h14 | exact absurd hab h23 |
        exact absurd hab.symm h23 | exact absurd hab h24 | exact absurd hab.symm h24 |
        exact absurd hab h34 | exact absurd hab.symm h34
  have hsurj : Function.Surjective f := (Finite.injective_iff_bijective.mp hinj).2
  obtain ⟨k, rfl⟩ := hsurj y
  fin_cases k <;> simp [f]

private theorem cycle5_inv_spec {x1 x2 x3 x4 : Fin 5}
    (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) (h4 : x4 ≠ 0)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) :
    (∀ y : Fin 5, cycle5Fwd x1 x2 x3 x4 (cycle5Inv x1 x2 x3 x4 y) = y) ∧
    (∀ y : Fin 5, cycle5Inv x1 x2 x3 x4 (cycle5Fwd x1 x2 x3 x4 y) = y) := by
  have hmem := fin5_mem_of_distinct h1 h2 h3 h4 h12 h13 h14 h23 h24 h34
  constructor
  · intro y
    rcases hmem y with rfl | rfl | rfl | rfl | rfl <;>
      simp [cycle5Fwd_eq_ite, cycle5Inv_eq_ite, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34,
        Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]
  · intro y
    rcases hmem y with rfl | rfl | rfl | rfl | rfl <;>
      simp [cycle5Fwd_eq_ite, cycle5Inv_eq_ite, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34,
        Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]

private theorem fiveCycle_orbit_distinct {c : Equiv.Perm (Fin 5)}
    (h : let x1 := c 0; let x2 := c x1; let x3 := c x2; let x4 := c x3
      x1 ≠ 0 ∧ x2 ≠ 0 ∧ x3 ≠ 0 ∧ x4 ≠ 0 ∧ c x4 = 0) :
    let x1 := c 0; let x2 := c x1; let x3 := c x2; let x4 := c x3
    (x1 ≠ 0 ∧ x2 ≠ 0 ∧ x3 ≠ 0 ∧ x4 ≠ 0) ∧
    (x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x4) := by
  rcases h with ⟨h1, h2, h3, h4, _⟩
  refine ⟨⟨h1, h2, h3, h4⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; exact h1 (c.injective heq).symm
  · intro heq; exact h2 (c.injective heq).symm
  · intro heq; exact h3 (c.injective heq).symm
  · intro heq; exact h1 (c.injective (c.injective heq)).symm
  · intro heq; exact h2 (c.injective (c.injective heq)).symm
  · intro heq; exact h1 (c.injective (c.injective (c.injective heq))).symm

private theorem isFiveCycle_iff_orbit5_step (c : Equiv.Perm (Fin 5)) :
    IsFiveCycle c ↔
      let x1 := c 0; let x2 := c x1; let x3 := c x2; let x4 := c x3
      x1 ≠ 0 ∧ x2 ≠ 0 ∧ x3 ≠ 0 ∧ x4 ≠ 0 ∧ c x4 = 0 := by
  have hpow : ∀ k : ℕ, (c ^ (k + 1)) 0 = c ((c ^ k) 0) := fun k => by
    change (c ^ (k + 1)) 0 = (c * c ^ k) 0; rw [pow_succ']
  have ho0 : orbit5 c 0 = 0 := rfl
  have ho1 : orbit5 c 1 = c 0 := by simp [orbit5]
  have ho2 : orbit5 c 2 = c (c 0) := by
    calc orbit5 c 2 = (c ^ 2) 0 := rfl
      _ = c ((c ^ 1) 0) := hpow 1
      _ = c (c 0) := by simp
  have ho3 : orbit5 c 3 = c (c (c 0)) := by
    calc orbit5 c 3 = (c ^ 3) 0 := rfl
      _ = c ((c ^ 2) 0) := hpow 2
      _ = c (c (c 0)) := congrArg c ho2
  have ho4 : orbit5 c 4 = c (c (c (c 0))) := by
    calc orbit5 c 4 = (c ^ 4) 0 := rfl
      _ = c ((c ^ 3) 0) := hpow 3
      _ = c (c (c (c 0))) := congrArg c ho3
  constructor
  · intro hc
    have hbij := (isFiveCycle_iff_orbit_bijective c).mp hc
    have hx5 : c (c (c (c (c 0)))) = (c ^ 5) 0 := by
      calc c (c (c (c (c 0)))) = c ((c ^ 4) 0) := (congrArg c ho4).symm
        _ = (c ^ 5) 0 := (hpow 4).symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0; exact absurd (hbij.1 (ho1.trans (h0.trans ho0.symm))) (by decide)
    · intro h0; exact absurd (hbij.1 (ho2.trans (h0.trans ho0.symm))) (by decide)
    · intro h0; exact absurd (hbij.1 (ho3.trans (h0.trans ho0.symm))) (by decide)
    · intro h0; exact absurd (hbij.1 (ho4.trans (h0.trans ho0.symm))) (by decide)
    · rw [hx5, hc.1]; rfl
  · intro h
    have hdist := fiveCycle_orbit_distinct h
    rcases hdist with ⟨⟨h1, h2, h3, h4⟩, ⟨h12, h13, h14, h23, h24, h34⟩⟩
    rw [isFiveCycle_iff_orbit_bijective, ← Finite.injective_iff_bijective]
    have horb_val : ∀ k : Fin 5, orbit5 c k =
        match k with
        | 0 => 0
        | 1 => c 0
        | 2 => c (c 0)
        | 3 => c (c (c 0))
        | 4 => c (c (c (c 0))) := by
      intro k
      fin_cases k
      · exact ho0
      · exact ho1
      · exact ho2
      · exact ho3
      · exact ho4
    intro a b hab
    rw [horb_val a, horb_val b] at hab
    fin_cases a <;> fin_cases b <;> dsimp only at hab <;>
      first | rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›

/-- Computable left `5`-cycle factor `a` of `c = [a, b]` given in closed form: for a `5`-cycle
`c = (0 x₁ x₂ x₃ x₄)`, returns the `5`-cycle `(0 x₄ x₂ x₁ x₃) = g * α * g⁻¹`, defaulting to
`α` on non-`5`-cycles. -/
def fiveCycleCommLeft (c : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 5) :=
  let x1 := c 0; let x2 := c x1; let x3 := c x2; let x4 := c x3
  if h : x1 ≠ 0 ∧ x2 ≠ 0 ∧ x3 ≠ 0 ∧ x4 ≠ 0 ∧ c x4 = 0 then
    have hsp : (∀ y : Fin 5, cycle5Fwd x4 x2 x1 x3 (cycle5Inv x4 x2 x1 x3 y) = y) ∧
        (∀ y : Fin 5, cycle5Inv x4 x2 x1 x3 (cycle5Fwd x4 x2 x1 x3 y) = y) := by
      rcases fiveCycle_orbit_distinct h with ⟨⟨h1, h2, h3, h4⟩, ⟨h12, h13, h14, h23, h24, h34⟩⟩
      exact cycle5_inv_spec h4 h2 h1 h3 (Ne.symm h24) (Ne.symm h14) (Ne.symm h34)
        (Ne.symm h12) h23 h13
    mkPerm5 (cycle5Fwd x4 x2 x1 x3) (cycle5Inv x4 x2 x1 x3) hsp.1 hsp.2
  else
    alpha5

/-- Computable right `5`-cycle factor `b` of `c = [a, b]` given in closed form: for a `5`-cycle
`c = (0 x₁ x₂ x₃ x₄)`, returns the `5`-cycle `(0 x₂ x₃ x₁ x₄) = g * β * g⁻¹`, defaulting to
`β` on non-`5`-cycles. -/
def fiveCycleCommRight (c : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 5) :=
  let x1 := c 0; let x2 := c x1; let x3 := c x2; let x4 := c x3
  if h : x1 ≠ 0 ∧ x2 ≠ 0 ∧ x3 ≠ 0 ∧ x4 ≠ 0 ∧ c x4 = 0 then
    have hsp : (∀ y : Fin 5, cycle5Fwd x2 x3 x1 x4 (cycle5Inv x2 x3 x1 x4 y) = y) ∧
        (∀ y : Fin 5, cycle5Inv x2 x3 x1 x4 (cycle5Fwd x2 x3 x1 x4 y) = y) := by
      rcases fiveCycle_orbit_distinct h with ⟨⟨h1, h2, h3, h4⟩, ⟨h12, h13, h14, h23, h24, h34⟩⟩
      exact cycle5_inv_spec h2 h3 h1 h4 h23 (Ne.symm h12) h24 (Ne.symm h13) h34 h14
    mkPerm5 (cycle5Fwd x2 x3 x1 x4) (cycle5Inv x2 x3 x1 x4) hsp.1 hsp.2
  else
    beta5

/-- On every `5`-cycle `c`, `fiveCycleCommLeft c` equals the conjugate `g * α * g⁻¹`. -/
theorem fiveCycleCommLeft_eq_conj {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) :
    fiveCycleCommLeft c =
      fiveCycleConjFromGamma c * alpha5 * (fiveCycleConjFromGamma c)⁻¹ := by
  have horb := (isFiveCycle_iff_orbit5_step c).mp hc
  have hd := fiveCycle_orbit_distinct horb
  rcases hd with ⟨⟨h1, h2, h3, h4⟩, ⟨h12, h13, h14, h23, h24, h34⟩⟩
  rw [eq_mul_inv_iff_mul_eq]
  ext i
  simp only [Equiv.Perm.mul_apply, fiveCycleConjFromGamma_apply hc]
  have hval : ∀ y : Fin 5,
      fiveCycleCommLeft c y = cycle5Fwd (c (c (c (c 0)))) (c (c 0)) (c 0) (c (c (c 0))) y := by
    intro y
    unfold fiveCycleCommLeft
    dsimp only
    split_ifs with hh
    · rfl
    · exact absurd horb hh
  rw [hval, cycle5Fwd_eq_ite]
  have hpow : ∀ k : ℕ, (c ^ (k + 1)) 0 = c ((c ^ k) 0) := fun k => by
    change (c ^ (k + 1)) 0 = (c * c ^ k) 0; rw [pow_succ']
  have ho0 : orbit5 c 0 = 0 := rfl
  have ho1 : orbit5 c 1 = c 0 := by simp [orbit5]
  have ho2 : orbit5 c 2 = c (c 0) := by
    calc orbit5 c 2 = (c ^ 2) 0 := rfl
      _ = c ((c ^ 1) 0) := hpow 1
      _ = c (c 0) := by simp
  have ho3 : orbit5 c 3 = c (c (c 0)) := by
    calc orbit5 c 3 = (c ^ 3) 0 := rfl
      _ = c ((c ^ 2) 0) := hpow 2
      _ = c (c (c 0)) := congrArg c ho2
  have ho4 : orbit5 c 4 = c (c (c (c 0))) := by
    calc orbit5 c 4 = (c ^ 4) 0 := rfl
      _ = c ((c ^ 3) 0) := hpow 3
      _ = c (c (c (c 0))) := congrArg c ho3
  fin_cases i <;>
    simp [alpha5, mkPerm5, conjFwd, gamma5Index, ho0, ho1, ho2, ho3, ho4,
      h1, h2, h3, h4, h13, h23, Ne.symm h12, Ne.symm h14, Ne.symm h24, Ne.symm h34]

/-- On every `5`-cycle `c`, `fiveCycleCommRight c` equals the conjugate `g * β * g⁻¹`. -/
theorem fiveCycleCommRight_eq_conj {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) :
    fiveCycleCommRight c =
      fiveCycleConjFromGamma c * beta5 * (fiveCycleConjFromGamma c)⁻¹ := by
  have horb := (isFiveCycle_iff_orbit5_step c).mp hc
  have hd := fiveCycle_orbit_distinct horb
  rcases hd with ⟨⟨h1, h2, h3, h4⟩, ⟨h12, h13, h14, h23, h24, h34⟩⟩
  rw [eq_mul_inv_iff_mul_eq]
  ext i
  simp only [Equiv.Perm.mul_apply, fiveCycleConjFromGamma_apply hc]
  have hval : ∀ y : Fin 5,
      fiveCycleCommRight c y = cycle5Fwd (c (c 0)) (c (c (c 0))) (c 0) (c (c (c (c 0)))) y := by
    intro y
    unfold fiveCycleCommRight
    dsimp only
    split_ifs with hh
    · rfl
    · exact absurd horb hh
  rw [hval, cycle5Fwd_eq_ite]
  have hpow : ∀ k : ℕ, (c ^ (k + 1)) 0 = c ((c ^ k) 0) := fun k => by
    change (c ^ (k + 1)) 0 = (c * c ^ k) 0; rw [pow_succ']
  have ho0 : orbit5 c 0 = 0 := rfl
  have ho1 : orbit5 c 1 = c 0 := by simp [orbit5]
  have ho2 : orbit5 c 2 = c (c 0) := by
    calc orbit5 c 2 = (c ^ 2) 0 := rfl
      _ = c ((c ^ 1) 0) := hpow 1
      _ = c (c 0) := by simp
  have ho3 : orbit5 c 3 = c (c (c 0)) := by
    calc orbit5 c 3 = (c ^ 3) 0 := rfl
      _ = c ((c ^ 2) 0) := hpow 2
      _ = c (c (c 0)) := congrArg c ho2
  have ho4 : orbit5 c 4 = c (c (c (c 0))) := by
    calc orbit5 c 4 = (c ^ 4) 0 := rfl
      _ = c ((c ^ 3) 0) := hpow 3
      _ = c (c (c (c 0))) := congrArg c ho3
  fin_cases i <;>
    simp [beta5, mkPerm5, conjFwd, gamma5Index, ho0, ho1, ho2, ho3, ho4,
      h1, h2, h3, h4, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13]

/-- `fiveCycleCommLeft c` is always a `5`-cycle. -/
theorem fiveCycleCommLeft_isFiveCycle (c : Equiv.Perm (Fin 5)) :
    IsFiveCycle (fiveCycleCommLeft c) := by
  by_cases hc : IsFiveCycle c
  · rw [fiveCycleCommLeft_eq_conj hc]
    exact isFiveCycle_conj (fiveCycleConjFromGamma c) isFiveCycle_alpha5
  · have hnot : ¬ (let x1 := c 0; let x2 := c x1; let x3 := c x2; let x4 := c x3
        x1 ≠ 0 ∧ x2 ≠ 0 ∧ x3 ≠ 0 ∧ x4 ≠ 0 ∧ c x4 = 0) :=
      mt (isFiveCycle_iff_orbit5_step c).mpr hc
    unfold fiveCycleCommLeft
    dsimp only
    split_ifs with hh
    · exact absurd hh hnot
    · exact isFiveCycle_alpha5

/-- `fiveCycleCommRight c` is always a `5`-cycle. -/
theorem fiveCycleCommRight_isFiveCycle (c : Equiv.Perm (Fin 5)) :
    IsFiveCycle (fiveCycleCommRight c) := by
  by_cases hc : IsFiveCycle c
  · rw [fiveCycleCommRight_eq_conj hc]
    exact isFiveCycle_conj (fiveCycleConjFromGamma c) isFiveCycle_beta5
  · have hnot : ¬ (let x1 := c 0; let x2 := c x1; let x3 := c x2; let x4 := c x3
        x1 ≠ 0 ∧ x2 ≠ 0 ∧ x3 ≠ 0 ∧ x4 ≠ 0 ∧ c x4 = 0) :=
      mt (isFiveCycle_iff_orbit5_step c).mpr hc
    unfold fiveCycleCommRight
    dsimp only
    split_ifs with hh
    · exact absurd hh hnot
    · exact isFiveCycle_beta5

/-- **Computable Five-Cycle Commutator Factorization:** for every `5`-cycle `c`,
`[fiveCycleCommLeft c, fiveCycleCommRight c] = c`. -/
theorem fiveCycleComm_spec {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) :
    gcomm (fiveCycleCommLeft c) (fiveCycleCommRight c) = c := by
  rw [fiveCycleCommLeft_eq_conj hc, fiveCycleCommRight_eq_conj hc]
  rw [← gcomm_conj, alpha5_beta5_comm_eq_gamma5]
  exact fiveCycleConjFromGamma_spec c hc

/-- **Self-Reproduction of `A₅` Five-Cycles:** every `5`-cycle in `A₅` is the commutator of two
`5`-cycles in `A₅`. -/
theorem a5_fiveCycles_self_reproducing :
    ∀ c : Equiv.Perm (Fin 5), IsFiveCycle c →
      ∃ a b : Equiv.Perm (Fin 5),
        IsFiveCycle a ∧ IsFiveCycle b ∧
        a ∈ alternatingGroup (Fin 5) ∧ b ∈ alternatingGroup (Fin 5) ∧
        gcomm a b = c := by
  intro c hc
  exact ⟨fiveCycleCommLeft c, fiveCycleCommRight c,
    fiveCycleCommLeft_isFiveCycle c, fiveCycleCommRight_isFiveCycle c,
    isFiveCycle_mem_alternatingGroup (fiveCycleCommLeft_isFiveCycle c),
    isFiveCycle_mem_alternatingGroup (fiveCycleCommRight_isFiveCycle c),
    fiveCycleComm_spec hc⟩

/-- Embeds a permutation `σ ∈ Equiv.Perm (Fin 5)` into `Equiv.Perm (Fin W)` for any `W ≥ 5`,
acting as `σ` on indices `< 5` and fixing all indices `≥ 5`. -/
def embedPerm5ToWFun {W : ℕ} (hW : 5 ≤ W) (σ : Equiv.Perm (Fin 5)) (x : Fin W) : Fin W :=
  if hx : x.val < 5 then
    ⟨(σ ⟨x.val, hx⟩).val, lt_of_lt_of_le (σ ⟨x.val, hx⟩).isLt hW⟩
  else
    x

/-- `embedPerm5ToWFun` preserves composition. -/
theorem embedPerm5ToWFun_mul {W : ℕ} (hW : 5 ≤ W) (σ τ : Equiv.Perm (Fin 5)) (x : Fin W) :
    embedPerm5ToWFun hW (σ * τ) x = embedPerm5ToWFun hW σ (embedPerm5ToWFun hW τ x) := by
  unfold embedPerm5ToWFun
  by_cases hx : x.val < 5
  · simp only [hx, ↓reduceDIte, Fin.isLt, Equiv.Perm.mul_apply]
  · simp [hx]

/-- `embedPerm5ToWFun` sends `1` to the identity map. -/
theorem embedPerm5ToWFun_one {W : ℕ} (hW : 5 ≤ W) (x : Fin W) :
    embedPerm5ToWFun hW 1 x = x := by
  unfold embedPerm5ToWFun
  split_ifs with hx
  · ext; rfl
  · rfl

/-- Monoid homomorphism `Equiv.Perm (Fin 5) →* Equiv.Perm (Fin W)` for every width `W ≥ 5`. -/
def embedPerm5ToW {W : ℕ} (hW : 5 ≤ W) : Equiv.Perm (Fin 5) →* Equiv.Perm (Fin W) where
  toFun σ :=
    { toFun := embedPerm5ToWFun hW σ
      invFun := embedPerm5ToWFun hW σ⁻¹
      left_inv := fun x => by
        rw [← embedPerm5ToWFun_mul, inv_mul_cancel, embedPerm5ToWFun_one]
      right_inv := fun x => by
        rw [← embedPerm5ToWFun_mul, mul_inv_cancel, embedPerm5ToWFun_one] }
  map_one' := by
    ext x
    exact congrArg Fin.val (embedPerm5ToWFun_one hW x)
  map_mul' σ τ := by
    ext x
    exact congrArg Fin.val (embedPerm5ToWFun_mul hW σ τ x)

/-- On indices `i : Fin 5`, `embedPerm5ToW hW σ` agrees with `σ`. -/
theorem embedPerm5ToW_apply_lt {W : ℕ} (hW : 5 ≤ W) (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    (embedPerm5ToW hW σ ⟨i.val, lt_of_lt_of_le i.isLt hW⟩).val = (σ i).val := by
  change (embedPerm5ToWFun hW σ ⟨i.val, lt_of_lt_of_le i.isLt hW⟩).val = (σ i).val
  simp [embedPerm5ToWFun, i.isLt]

/-- `embedPerm5ToW hW` is injective for every `W ≥ 5`. -/
theorem embedPerm5ToW_injective {W : ℕ} (hW : 5 ≤ W) :
    Function.Injective (embedPerm5ToW hW) := by
  intro σ τ h
  ext i
  have hi := congrArg (fun p : Equiv.Perm (Fin W) => (p ⟨i.val, lt_of_lt_of_le i.isLt hW⟩).val) h
  simpa [embedPerm5ToW_apply_lt hW] using hi

/-! ## Section 3: Derived-Series Solvability of `S₃` and `S₄` versus Perfection of `A₅` -/

/-- Every commutator in any symmetric group has sign `1`. -/
theorem sign_gcomm {α : Type*} [Fintype α] [DecidableEq α] (a b : Equiv.Perm α) :
    Equiv.Perm.sign (gcomm a b) = 1 := by
  simp only [gcomm, map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel]

/-- The alternating group `A₃ ⊆ S₃` is Abelian: any two even permutations of `Fin 3` commute. -/
theorem a3_abelian :
    ∀ x y : Equiv.Perm (Fin 3),
      Equiv.Perm.sign x = 1 → Equiv.Perm.sign y = 1 → gcomm x y = 1 := by
  decide

/-- **Depth-`2` Commutator Collapse in `S₃`:** every iterated commutator of depth `2` in `S₃`
equals `1`. -/
theorem s3_depth2_commutator_eq_one (a b c d : Equiv.Perm (Fin 3)) :
    gcomm (gcomm a b) (gcomm c d) = 1 :=
  a3_abelian (gcomm a b) (gcomm c d) (sign_gcomm a b) (sign_gcomm c d)

/-- The first derived subgroup of `S₃` lies inside `alternatingGroup (Fin 3)`. -/
theorem s3_derivedSeries_one_le_alt :
    derivedSeries (Equiv.Perm (Fin 3)) 1 ≤ alternatingGroup (Fin 3) := by
  rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
  intro a _ b _
  rw [Equiv.Perm.mem_alternatingGroup]
  exact sign_gcomm a b

/-- **`S₃` Derived Series Collapses at Depth `2`:** `derivedSeries (Equiv.Perm (Fin 3)) 2 = ⊥`. -/
theorem s3_derivedSeries_two_eq_bot :
    derivedSeries (Equiv.Perm (Fin 3)) 2 = ⊥ := by
  rw [eq_bot_iff, derivedSeries_succ, Subgroup.commutator_le]
  intro a ha b hb
  rw [Subgroup.mem_bot]
  have ha' : Equiv.Perm.sign a = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp (s3_derivedSeries_one_le_alt ha)
  have hb' : Equiv.Perm.sign b = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp (s3_derivedSeries_one_le_alt hb)
  exact a3_abelian a b ha' hb'

/-- `S₃` is solvable (`Group.IsSolvable (Equiv.Perm (Fin 3))`). -/
theorem s3_isSolvable : Group.IsSolvable (Equiv.Perm (Fin 3)) :=
  ⟨⟨2, s3_derivedSeries_two_eq_bot⟩⟩

/-- Builds an involution of `Fin 4` from a self-inverse map. -/
def mkInv4 (f : Fin 4 → Fin 4) (hf : ∀ x, f (f x) = x) : Equiv.Perm (Fin 4) :=
  ⟨f, f, hf, hf⟩

/-- The three non-identity double transpositions of the Klein four-subgroup `V₄ ⊆ S₄`:
`0 ↦ (0 1)(2 3)`, `1 ↦ (0 2)(1 3)`, `2 ↦ (0 3)(1 2)`. -/
def v4Elem : Fin 3 → Equiv.Perm (Fin 4)
  | 0 => mkInv4 (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2) (by decide)
  | 1 => mkInv4 (fun i => match i with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1) (by decide)
  | 2 => mkInv4 (fun i => match i with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0) (by decide)

/-- The four elements of the Klein four-subgroup `V₄ ⊆ S₄` indexed by `Fin 4`. -/
def v4OfFin4 : Fin 4 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => v4Elem 0
  | 2 => v4Elem 1
  | 3 => v4Elem 2

/-- Predicate identifying the Klein four-subgroup `V₄ ⊆ S₄`: the identity and the three
double transpositions `(0 1)(2 3)`, `(0 2)(1 3)`, `(0 3)(1 2)`. -/
def IsKleinV4 (σ : Equiv.Perm (Fin 4)) : Prop :=
  σ = 1 ∨ (σ ^ 2 = 1 ∧ ∀ i : Fin 4, σ i ≠ i)

instance : DecidablePred IsKleinV4 := fun σ => by
  unfold IsKleinV4
  infer_instance

/-- Every `v4OfFin4 i` lies in `IsKleinV4`, and `v4OfFin4 i 0 = i`. -/
theorem v4OfFin4_spec :
    ∀ i : Fin 4, IsKleinV4 (v4OfFin4 i) ∧ v4OfFin4 i 0 = i := by
  decide

/-- The three non-identity elements of `V₄` satisfy `v4Elem k 0 = ⟨k.val + 1, _⟩`. -/
theorem v4Elem_zero (k : Fin 3) : (v4Elem k 0).val = k.val + 1 := by
  revert k
  decide

/-- Every element of `V₄` equals `v4OfFin4 (σ 0)`. -/
theorem eq_v4OfFin4_of_isKleinV4 (σ : Equiv.Perm (Fin 4)) (hσ : IsKleinV4 σ) :
    σ = v4OfFin4 (σ 0) := by
  rcases hσ with rfl | ⟨hsq, hnofix⟩
  · rfl
  · have hinv : ∀ x : Fin 4, σ (σ x) = x := by
      intro x
      have : (σ ^ 2) x = x := by rw [hsq]; rfl
      simpa [pow_two, Equiv.Perm.mul_apply] using this
    have hneq : ∀ a b : Fin 4, σ a = b → a ≠ b := fun a b hab h => hnofix a (h ▸ hab)
    have h0ne : σ 0 ≠ 0 := hnofix 0
    ext x
    have hcases : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 ∨ σ 0 = 3 := by
      rcases σ 0 with ⟨v, hv⟩; omega
    rcases hcases with h0 | h0 | h0 | h0
    · exact absurd h0 h0ne
    · have h1 : σ 1 = 0 := by rw [← h0, hinv 0]
      have h2ne0 : σ 2 ≠ 0 := fun h => by
        have := σ.injective (h.trans h1.symm); exact absurd this (by decide)
      have h2ne1 : σ 2 ≠ 1 := fun h => by
        have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
      have h2ne2 : σ 2 ≠ 2 := hnofix 2
      have h2 : σ 2 = 3 := by
        have hc2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 ∨ σ 2 = 3 := by rcases σ 2 with ⟨v, hv⟩; omega
        rcases hc2 with h | h | h | h
        · exact absurd h h2ne0
        · exact absurd h h2ne1
        · exact absurd h h2ne2
        · exact h
      have h3 : σ 3 = 2 := by rw [← h2, hinv 2]
      fin_cases x <;> simp [h0, h1, h2, h3, v4OfFin4, v4Elem, mkInv4]
    · have h2 : σ 2 = 0 := by rw [← h0, hinv 0]
      have h1ne0 : σ 1 ≠ 0 := fun h => by
        have := σ.injective (h.trans h2.symm); exact absurd this (by decide)
      have h1ne2 : σ 1 ≠ 2 := fun h => by
        have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
      have h1ne1 : σ 1 ≠ 1 := hnofix 1
      have h1 : σ 1 = 3 := by
        have hc1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 ∨ σ 1 = 3 := by rcases σ 1 with ⟨v, hv⟩; omega
        rcases hc1 with h | h | h | h
        · exact absurd h h1ne0
        · exact absurd h h1ne1
        · exact absurd h h1ne2
        · exact h
      have h3 : σ 3 = 1 := by rw [← h1, hinv 1]
      fin_cases x <;> simp [h0, h1, h2, h3, v4OfFin4, v4Elem, mkInv4]
    · have h3 : σ 3 = 0 := by rw [← h0, hinv 0]
      have h1ne0 : σ 1 ≠ 0 := fun h => by
        have := σ.injective (h.trans h3.symm); exact absurd this (by decide)
      have h1ne3 : σ 1 ≠ 3 := fun h => by
        have := σ.injective (h.trans h0.symm); exact absurd this (by decide)
      have h1ne1 : σ 1 ≠ 1 := hnofix 1
      have h1 : σ 1 = 2 := by
        have hc1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 ∨ σ 1 = 3 := by rcases σ 1 with ⟨v, hv⟩; omega
        rcases hc1 with h | h | h | h
        · exact absurd h h1ne0
        · exact absurd h h1ne1
        · exact h
        · exact absurd h h1ne3
      have h2 : σ 2 = 1 := by rw [← h1, hinv 1]
      fin_cases x <;> simp [h0, h1, h2, h3, v4OfFin4, v4Elem, mkInv4]

/-- The Klein four-subgroup `V₄` has exactly `4` elements. -/
theorem kleinV4_card_eq_4 : (Finset.univ.filter IsKleinV4).card = 4 := by
  have heq : (Finset.univ.filter IsKleinV4).card = Fintype.card { σ : Equiv.Perm (Fin 4) // IsKleinV4 σ } := by
    rw [Fintype.card_subtype]
  rw [heq]
  let e : Fin 4 ≃ { σ : Equiv.Perm (Fin 4) // IsKleinV4 σ } :=
    { toFun := fun i => ⟨v4OfFin4 i, (v4OfFin4_spec i).1⟩
      invFun := fun σ => σ.1 0
      left_inv := fun i => (v4OfFin4_spec i).2
      right_inv := fun ⟨σ, hσ⟩ => Subtype.ext (eq_v4OfFin4_of_isKleinV4 σ hσ).symm }
  rw [← Fintype.card_congr e, Fintype.card_fin]

/-- The four elements `v4OfFin4 i` pairwise commute. -/
theorem v4OfFin4_comm : ∀ i j : Fin 4, gcomm (v4OfFin4 i) (v4OfFin4 j) = 1 := by
  decide

/-- The Klein four-subgroup `V₄` is Abelian. -/
theorem kleinV4_abelian (x y : Equiv.Perm (Fin 4)) (hx : IsKleinV4 x) (hy : IsKleinV4 y) :
    gcomm x y = 1 := by
  rw [eq_v4OfFin4_of_isKleinV4 x hx, eq_v4OfFin4_of_isKleinV4 y hy]
  exact v4OfFin4_comm (x 0) (y 0)

/-- Conjugation by any `σ ∈ S₄` preserves `IsKleinV4` and sends non-identity elements to
non-identity elements. -/
theorem conj_v4Elem_isKleinV4 (σ : Equiv.Perm (Fin 4)) (k : Fin 3) :
    IsKleinV4 (σ * v4Elem k * σ⁻¹) ∧ (σ * v4Elem k * σ⁻¹) 0 ≠ 0 := by
  have hk := (v4OfFin4_spec ⟨k.val + 1, by omega⟩).1
  have hk' : (v4Elem k) ^ 2 = 1 ∧ ∀ i : Fin 4, v4Elem k i ≠ i := by
    fin_cases k <;> decide
  have hsq : (σ * v4Elem k * σ⁻¹) ^ 2 = 1 := by
    rw [conj_pow, hk'.1, mul_one, mul_inv_cancel]
  have hnofix : ∀ i : Fin 4, (σ * v4Elem k * σ⁻¹) i ≠ i := by
    intro i h
    have : v4Elem k (σ⁻¹ i) = σ⁻¹ i := by
      apply σ.injective
      simpa [Equiv.Perm.mul_apply] using h
    exact hk'.2 (σ⁻¹ i) this
  exact ⟨Or.inr ⟨hsq, hnofix⟩, hnofix 0⟩

/-- Action of `σ ∈ S₄` on the `3` non-identity elements of `V₄` by conjugation:
returns `j ∈ Fin 3` such that `σ * v4Elem k * σ⁻¹ = v4Elem j`. -/
def s4ToS3Fun (σ : Equiv.Perm (Fin 4)) (k : Fin 3) : Fin 3 :=
  ⟨((σ * v4Elem k * σ⁻¹) 0).val - 1, by
    have hlt := ((σ * v4Elem k * σ⁻¹) 0).isLt
    have hne := (conj_v4Elem_isKleinV4 σ k).2
    have hval : ((σ * v4Elem k * σ⁻¹) 0).val ≠ 0 := fun hz => hne (Fin.ext hz)
    omega⟩

/-- Characteristic conjugation identity: `σ * v4Elem k * σ⁻¹ = v4Elem (s4ToS3Fun σ k)`. -/
theorem conj_v4Elem_eq (σ : Equiv.Perm (Fin 4)) (k : Fin 3) :
    σ * v4Elem k * σ⁻¹ = v4Elem (s4ToS3Fun σ k) := by
  have h := conj_v4Elem_isKleinV4 σ k
  have heq := eq_v4OfFin4_of_isKleinV4 _ h.1
  have hne : ((σ * v4Elem k * σ⁻¹) 0).val ≠ 0 := fun hz => h.2 (Fin.ext hz)
  rcases h0 : (σ * v4Elem k * σ⁻¹) 0 with ⟨v, hv⟩
  rw [h0] at hne heq
  rcases v with _ | m
  · exact absurd rfl hne
  · rw [heq]
    unfold s4ToS3Fun
    simp only [h0, Nat.add_sub_cancel]
    match m, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl

/-- `v4Elem` is injective on `Fin 3`. -/
theorem v4Elem_injective : Function.Injective v4Elem := by
  intro i j h
  have h0 := congrArg (fun p : Equiv.Perm (Fin 4) => (p 0).val) h
  rw [v4Elem_zero i, v4Elem_zero j] at h0
  exact Fin.ext (by omega)

/-- `s4ToS3Fun` respects composition in `S₄`. -/
theorem s4ToS3Fun_mul (σ τ : Equiv.Perm (Fin 4)) (k : Fin 3) :
    s4ToS3Fun (σ * τ) k = s4ToS3Fun σ (s4ToS3Fun τ k) := by
  apply v4Elem_injective
  rw [← conj_v4Elem_eq, ← conj_v4Elem_eq, ← conj_v4Elem_eq]
  group

/-- `s4ToS3Fun` sends `1 : Equiv.Perm (Fin 4)` to the identity on `Fin 3`. -/
theorem s4ToS3Fun_one (k : Fin 3) : s4ToS3Fun 1 k = k := by
  apply v4Elem_injective
  rw [← conj_v4Elem_eq]
  group

/-- Explicit surjective Klein-four quotient homomorphism `S₄ →* S₃`. -/
def s4ToS3 : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) where
  toFun σ :=
    { toFun := s4ToS3Fun σ
      invFun := s4ToS3Fun σ⁻¹
      left_inv := fun k => by
        rw [← s4ToS3Fun_mul, inv_mul_cancel, s4ToS3Fun_one]
      right_inv := fun k => by
        rw [← s4ToS3Fun_mul, mul_inv_cancel, s4ToS3Fun_one] }
  map_one' := by
    ext k
    exact congrArg Fin.val (s4ToS3Fun_one k)
  map_mul' σ τ := by
    ext k
    exact congrArg Fin.val (s4ToS3Fun_mul σ τ k)

/-- The kernel of `s4ToS3 : S₄ →* S₃` is precisely the Klein four-subgroup `V₄`. -/
theorem mem_ker_s4ToS3_iff_isKleinV4 (σ : Equiv.Perm (Fin 4)) :
    σ ∈ s4ToS3.ker ↔ IsKleinV4 σ := by
  constructor
  · intro hker
    rw [MonoidHom.mem_ker] at hker
    have hcomm : ∀ k : Fin 3, σ * v4Elem k = v4Elem k * σ := by
      intro k
      have hk : s4ToS3Fun σ k = k := by
        have := congrArg (fun p : Equiv.Perm (Fin 3) => p k) hker
        exact this
      have hc := conj_v4Elem_eq σ k
      rw [hk, mul_inv_eq_iff_eq_mul] at hc
      exact hc
    have heq : σ = v4OfFin4 (σ 0) := by
      ext x
      have hstep : ∀ k : Fin 3, σ (v4Elem k 0) = v4Elem k (σ 0) := fun k => by
        have := congrArg (fun p : Equiv.Perm (Fin 4) => p 0) (hcomm k)
        simpa [Equiv.Perm.mul_apply] using this
      fin_cases x
      · exact congrArg Fin.val (v4OfFin4_spec (σ 0)).2.symm
      · have hst := hstep 0
        generalize h0 : σ 0 = v0 at hst ⊢
        fin_cases v0 <;> simp_all [v4OfFin4, v4Elem, mkInv4]
      · have hst := hstep 1
        generalize h0 : σ 0 = v0 at hst ⊢
        fin_cases v0 <;> simp_all [v4OfFin4, v4Elem, mkInv4]
      · have hst := hstep 2
        generalize h0 : σ 0 = v0 at hst ⊢
        fin_cases v0 <;> simp_all [v4OfFin4, v4Elem, mkInv4]
    rw [heq]
    exact (v4OfFin4_spec (σ 0)).1
  · intro hσ
    rw [MonoidHom.mem_ker]
    ext k
    apply congrArg Fin.val
    apply v4Elem_injective
    change v4Elem (s4ToS3Fun σ k) = v4Elem k
    rw [← conj_v4Elem_eq]
    have hvk : IsKleinV4 (v4Elem k) := by fin_cases k <;> decide
    have hcomm := kleinV4_abelian σ (v4Elem k) hσ hvk
    have hmul : σ * v4Elem k = v4Elem k * σ := by
      rw [gcomm_eq_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hcomm
      exact hcomm
    rw [hmul, mul_assoc, mul_inv_cancel, mul_one]

/-- The second derived subgroup of `S₄` lies inside `ker s4ToS3 = V₄`. -/
theorem s4_derivedSeries_two_le_ker :
    derivedSeries (Equiv.Perm (Fin 4)) 2 ≤ s4ToS3.ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  have hmap : s4ToS3 σ ∈ derivedSeries (Equiv.Perm (Fin 3)) 2 :=
    map_derivedSeries_le_derivedSeries s4ToS3 2 (Subgroup.mem_map_of_mem s4ToS3 hσ)
  rw [s3_derivedSeries_two_eq_bot, Subgroup.mem_bot] at hmap
  exact hmap

/-- **`S₄` Derived Series Collapses at Depth `3`:** `derivedSeries (Equiv.Perm (Fin 4)) 3 = ⊥`. -/
theorem s4_derivedSeries_three_eq_bot :
    derivedSeries (Equiv.Perm (Fin 4)) 3 = ⊥ := by
  rw [eq_bot_iff, derivedSeries_succ, Subgroup.commutator_le]
  intro a ha b hb
  rw [Subgroup.mem_bot]
  have haV : IsKleinV4 a := (mem_ker_s4ToS3_iff_isKleinV4 a).mp (s4_derivedSeries_two_le_ker ha)
  have hbV : IsKleinV4 b := (mem_ker_s4ToS3_iff_isKleinV4 b).mp (s4_derivedSeries_two_le_ker hb)
  exact kleinV4_abelian a b haV hbV

/-- **Depth-`3` Commutator Collapse in `S₄`:** every depth-`3` iterated commutator
`[[[a, b], [c, d]], [[e, f], [g, h]]]` in `S₄` equals `1`. -/
theorem s4_depth3_commutator_eq_one (a b c d e f g h : Equiv.Perm (Fin 4)) :
    gcomm (gcomm (gcomm a b) (gcomm c d)) (gcomm (gcomm e f) (gcomm g h)) = 1 := by
  have h0 : ∀ x : Equiv.Perm (Fin 4), x ∈ derivedSeries (Equiv.Perm (Fin 4)) 0 := by
    intro x; rw [derivedSeries_zero]; trivial
  have h1 : ∀ x y : Equiv.Perm (Fin 4), gcomm x y ∈ derivedSeries (Equiv.Perm (Fin 4)) 1 :=
    fun x y => gcomm_mem_derivedSeries (h0 x) (h0 y)
  have h2 : ∀ x y z w : Equiv.Perm (Fin 4),
      gcomm (gcomm x y) (gcomm z w) ∈ derivedSeries (Equiv.Perm (Fin 4)) 2 :=
    fun x y z w => gcomm_mem_derivedSeries (h1 x y) (h1 z w)
  have h3 : gcomm (gcomm (gcomm a b) (gcomm c d)) (gcomm (gcomm e f) (gcomm g h)) ∈
      derivedSeries (Equiv.Perm (Fin 4)) 3 :=
    gcomm_mem_derivedSeries (h2 a b c d) (h2 e f g h)
  rw [s4_derivedSeries_three_eq_bot, Subgroup.mem_bot] at h3
  exact h3

/-- `S₄` is solvable (`Group.IsSolvable (Equiv.Perm (Fin 4))`). -/
theorem s4_isSolvable : Group.IsSolvable (Equiv.Perm (Fin 4)) :=
  ⟨⟨3, s4_derivedSeries_three_eq_bot⟩⟩

/-- **Arbitrary-Depth Persistence of Five-Cycles in `S₅`:** every `5`-cycle lies in
`derivedSeries (Equiv.Perm (Fin 5)) n` for every `n : ℕ`. -/
theorem isFiveCycle_mem_derivedSeries_s5 :
    ∀ (n : ℕ) (c : Equiv.Perm (Fin 5)), IsFiveCycle c → c ∈ derivedSeries (Equiv.Perm (Fin 5)) n
  | 0, c, _ => by rw [derivedSeries_zero]; trivial
  | n + 1, c, hc => by
    rw [← fiveCycleComm_spec hc]
    exact gcomm_mem_derivedSeries
      (isFiveCycle_mem_derivedSeries_s5 n (fiveCycleCommLeft c) (fiveCycleCommLeft_isFiveCycle c))
      (isFiveCycle_mem_derivedSeries_s5 n (fiveCycleCommRight c) (fiveCycleCommRight_isFiveCycle c))

/-- No term of the derived series of `S₅` is trivial. -/
theorem s5_derivedSeries_ne_bot (n : ℕ) :
    derivedSeries (Equiv.Perm (Fin 5)) n ≠ ⊥ := by
  intro hbot
  have hmem : gamma5 ∈ derivedSeries (Equiv.Perm (Fin 5)) n :=
    isFiveCycle_mem_derivedSeries_s5 n gamma5 isFiveCycle_gamma5
  rw [hbot, Subgroup.mem_bot] at hmem
  exact gamma5_ne_one hmem

/-- `S₅` is not solvable (`¬ Group.IsSolvable (Equiv.Perm (Fin 5))`). -/
theorem s5_not_isSolvable : ¬ Group.IsSolvable (Equiv.Perm (Fin 5)) := by
  rintro ⟨⟨n, hn⟩⟩
  exact s5_derivedSeries_ne_bot n hn

/-- Every `5`-cycle element of `A₅` lies in `derivedSeries (alternatingGroup (Fin 5)) n` for all `n`. -/
theorem isFiveCycle_mem_derivedSeries_a5 :
    ∀ (n : ℕ) (c : alternatingGroup (Fin 5)), IsFiveCycle c.1 →
      c ∈ derivedSeries (alternatingGroup (Fin 5)) n
  | 0, c, _ => by rw [derivedSeries_zero]; trivial
  | n + 1, c, hc => by
    let a : alternatingGroup (Fin 5) :=
      ⟨fiveCycleCommLeft c.1, isFiveCycle_mem_alternatingGroup (fiveCycleCommLeft_isFiveCycle c.1)⟩
    let b : alternatingGroup (Fin 5) :=
      ⟨fiveCycleCommRight c.1, isFiveCycle_mem_alternatingGroup (fiveCycleCommRight_isFiveCycle c.1)⟩
    have hab : gcomm a b = c := Subtype.ext (fiveCycleComm_spec hc)
    rw [← hab]
    exact gcomm_mem_derivedSeries
      (isFiveCycle_mem_derivedSeries_a5 n a (fiveCycleCommLeft_isFiveCycle c.1))
      (isFiveCycle_mem_derivedSeries_a5 n b (fiveCycleCommRight_isFiveCycle c.1))

/-- The alternating group `A₅` is perfect: its commutator subgroup equals all of `A₅`, and every
term of its derived series is `⊤`. -/
theorem a5_derivedSeries_eq_top (n : ℕ) :
    derivedSeries (alternatingGroup (Fin 5)) n = ⊤ := by
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hnorm : (derivedSeries (alternatingGroup (Fin 5)) n).Normal :=
    derivedSeries_normal (alternatingGroup (Fin 5)) n
  rcases hsimple.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
  · exfalso
    let g : alternatingGroup (Fin 5) := ⟨gamma5, isFiveCycle_mem_alternatingGroup isFiveCycle_gamma5⟩
    have hmem : g ∈ derivedSeries (alternatingGroup (Fin 5)) n :=
      isFiveCycle_mem_derivedSeries_a5 n g isFiveCycle_gamma5
    rw [hbot, Subgroup.mem_bot] at hmem
    exact gamma5_ne_one (congrArg Subtype.val hmem)
  · exact htop

/-- **Group-Theoretic Sharpness (`S₃`/`S₄` Solvable versus `A₅` Perfect):**
unites the exact derived-series collapse of `S₃` (depth `2`) and `S₄` (depth `3`) with the
non-solvability of `S₅`, perfection of `A₅`, and self-reproduction of `5`-cycles under commutators. -/
theorem cf91_s4_solvable_vs_a5_perfect :
    (derivedSeries (Equiv.Perm (Fin 3)) 2 = ⊥ ∧ Group.IsSolvable (Equiv.Perm (Fin 3))) ∧
    (derivedSeries (Equiv.Perm (Fin 4)) 3 = ⊥ ∧ Group.IsSolvable (Equiv.Perm (Fin 4))) ∧
    (¬ Group.IsSolvable (Equiv.Perm (Fin 5)) ∧
      (∀ n : ℕ, derivedSeries (alternatingGroup (Fin 5)) n = ⊤) ∧
      (∀ c : Equiv.Perm (Fin 5), IsFiveCycle c →
        ∃ a b : Equiv.Perm (Fin 5), IsFiveCycle a ∧ IsFiveCycle b ∧ gcomm a b = c)) := by
  refine ⟨⟨s3_derivedSeries_two_eq_bot, s3_isSolvable⟩,
    ⟨s4_derivedSeries_three_eq_bot, s4_isSolvable⟩,
    ⟨s5_not_isSolvable, a5_derivedSeries_eq_top, ?_⟩⟩
  intro c hc
  obtain ⟨a, b, ha, hb, _, _, hab⟩ := a5_fiveCycles_self_reproducing c hc
  exact ⟨a, b, ha, hb, hab⟩

/-! ## Section 4: Uniform `W`-State Safe-Storage Bottleneck Machines and Clocked `PSPACE` -/

/-- Executes `T` sequential passes `t = 0, 1, ..., T - 1` of a `W`-state bottleneck transition
`step : ℕ → Fin W → Fin W` starting from bottleneck state `init : Fin W`. -/
def runBottleneck (W : ℕ) : (T : ℕ) → (ℕ → Fin W → Fin W) → Fin W → Fin W
  | 0, _, q => q
  | T + 1, step, q => step T (runBottleneck W T step q)

/-- Right-to-left group product `f (N - 1) * ... * f 1 * f 0` matching forward sequential execution
of permutation transitions `q ↦ (f t) q` for `t = 0, ..., N - 1`. -/
def prodRev {G : Type*} [Group G] : ℕ → (ℕ → G) → G
  | 0, _ => 1
  | N + 1, f => f N * prodRev N f

/-- Executing `N` passes of permutation transitions `t ↦ π t` from state `q` applies the group
product `prodRev N π` directly to `q`. -/
theorem runBottleneck_perm_eq_prodRev (W : ℕ) (N : ℕ) (π : ℕ → Equiv.Perm (Fin W)) (q : Fin W) :
    runBottleneck W N (fun t s => π t s) q = (prodRev N π) q := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [runBottleneck, prodRev, Equiv.Perm.mul_apply, ih]

/-- `runBottleneck` depends only on `step t` for `t < T`. -/
theorem runBottleneck_congr {W T : ℕ} {f g : ℕ → Fin W → Fin W} (q : Fin W)
    (h : ∀ t < T, ∀ s, f t s = g t s) :
    runBottleneck W T f q = runBottleneck W T g q := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [runBottleneck]
    rw [ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), h T (Nat.lt_succ_self T)]

/-- `prodRev` depends only on `f t` for `t < N`. -/
theorem prodRev_congr {G : Type*} [Group G] {N : ℕ} {f g : ℕ → G}
    (h : ∀ t < N, f t = g t) : prodRev N f = prodRev N g := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [prodRev]
    rw [h N (Nat.lt_succ_self N), ih (fun t ht => h t (Nat.lt_succ_of_lt ht))]

/-- Splitting `prodRev (a + b) f` into the upper segment `[a, a + b)` and lower segment `[0, a)`. -/
theorem prodRev_add {G : Type*} [Group G] (a b : ℕ) (f : ℕ → G) :
    prodRev (a + b) f = prodRev b (fun t => f (a + t)) * prodRev a f := by
  induction b with
  | zero => simp [prodRev]
  | succ b ih =>
    rw [← Nat.add_assoc, prodRev, prodRev, ih, mul_assoc]

/-- Any group homomorphism commutes with `prodRev`. -/
theorem map_prodRev {G H : Type*} [Group G] [Group H] (φ : G →* H) (N : ℕ) (f : ℕ → G) :
    φ (prodRev N f) = prodRev N (fun t => φ (f t)) := by
  induction N with
  | zero => simp [prodRev]
  | succ N ih => simp [prodRev, map_mul, ih]

/-- An explicit, step-counted and workspace-bounded deterministic per-pass evaluator for a
`W`-state safe-storage bottleneck machine.

Given input `x`, pass index `t`, and incoming bottleneck state `q : Fin W`, the evaluator runs an
explicit deterministic transition loop `passNext x t` for `passSteps x.length` steps over a
concrete scratch-state space `State x` with fixed-width binary codec `(encode, decode)` of bit
width `passSpace x.length`, then extracts the outgoing bottleneck state via `passOut x`. -/
structure PassEvaluator (W : ℕ) where
  -- Polynomial upper bound on per-pass scratch workspace bits.
  passSpace : ℕ → ℕ
  -- Witness that `passSpace` is polynomially bounded.
  passSpace_poly : PolyBounded passSpace
  -- Polynomial upper bound on deterministic iterations per pass.
  passSteps : ℕ → ℕ
  -- Witness that `passSteps` is polynomially bounded.
  passSteps_poly : PolyBounded passSteps
  -- Concrete scratch-state type for input `x`.
  State : List Bool → Type
  -- Fixed-width binary encoder for scratch states on input `x`.
  encode : (x : List Bool) → State x → List Bool
  -- Exact inverse decoder for scratch states on input `x`.
  decode : (x : List Bool) → List Bool → Option (State x)
  -- Every scratch state encodes to exact bit length `passSpace x.length`.
  encode_length : ∀ x s, (encode x s).length = passSpace x.length
  -- Decoding inverts encoding on all scratch states.
  decode_encode : ∀ x s, decode x (encode x s) = some s
  -- Initial scratch state for pass `(x, t, q)`.
  passInit : (x : List Bool) → ℕ → Fin W → State x
  -- Single deterministic step inside pass `(x, t)`.
  passNext : (x : List Bool) → ℕ → State x → State x
  -- Extracts the outgoing bottleneck state `q' ∈ Fin W` from the final scratch state.
  passOut : (x : List Bool) → State x → Fin W

/-- Evaluates one complete pass `(x, t, q)` of a `PassEvaluator W` by iterating `passNext x t`
for `passSteps x.length` deterministic steps and reading `passOut`. -/
def PassEvaluator.eval {W : ℕ} (E : PassEvaluator W) (x : List Bool) (t : ℕ) (q : Fin W) :
    Fin W :=
  E.passOut x ((E.passNext x t)^[E.passSteps x.length] (E.passInit x t q))

/-- A uniform `W`-state safe-storage bottleneck machine (`UniformBottleneckMachine W`).

It runs `numPasses x ≤ 2 ^ (expBound x.length)` sequential passes, carrying ONLY a single
`Fin W` bottleneck state across passes, with each pass computed by an explicit polynomial-time,
polynomial-space `PassEvaluator W`. -/
structure UniformBottleneckMachine (W : ℕ) where
  -- Polynomial exponent bounding the pass count (`numPasses x ≤ 2 ^ expBound x.length`).
  expBound : ℕ → ℕ
  -- Witness that `expBound` is polynomially bounded.
  expBound_poly : PolyBounded expBound
  -- Exact number of passes executed on input `x`.
  numPasses : List Bool → ℕ
  -- Pass count obeys the exponential bound `2 ^ expBound x.length`.
  numPasses_le : ∀ x, numPasses x ≤ 2 ^ expBound x.length
  -- Initial bottleneck state in `Fin W`.
  init : Fin W
  -- Accepting bottleneck-state predicate on `Fin W`.
  accept : Fin W → Bool
  -- Uniform per-pass deterministic polynomial-time/space evaluator.
  passEval : PassEvaluator W

/-- Output Boolean of a `UniformBottleneckMachine W` on input `x`. -/
def UniformBottleneckMachine.run {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool) : Bool :=
  M.accept (runBottleneck W (M.numPasses x) (M.passEval.eval x) M.init)

/-- Language class `InUniformBottleneck W`: languages decided by some `W`-state uniform
safe-storage bottleneck machine. -/
def InUniformBottleneck (W : ℕ) (L : List Bool → Bool) : Prop :=
  ∃ M : UniformBottleneckMachine W, ∀ x : List Bool, M.run x = L x

/-- A uniform `W`-state permutation bottleneck machine: every pass `(x, t)` acts on the
`W`-state bottleneck register by an invertible permutation `stepPerm x t ∈ Equiv.Perm (Fin W)`
realized by an explicit polynomial-time/space `PassEvaluator W`. -/
structure UniformPermBottleneckMachine (W : ℕ) where
  -- Underlying `W`-state uniform safe-storage bottleneck machine.
  base : UniformBottleneckMachine W
  -- Permutation family realized by each pass `(x, t)`.
  stepPerm : List Bool → ℕ → Equiv.Perm (Fin W)
  -- Each pass of `base.passEval` applies `stepPerm x t`.
  passEval_eq_perm : ∀ x t q, base.passEval.eval x t q = stepPerm x t q

/-- Output Boolean of a `UniformPermBottleneckMachine W` on input `x`. -/
def UniformPermBottleneckMachine.run {W : ℕ} (M : UniformPermBottleneckMachine W) (x : List Bool) :
    Bool :=
  M.base.run x

/-- The final bottleneck state of a `UniformPermBottleneckMachine W` equals the group product
`prodRev (numPasses x) (stepPerm x)` applied to `init`. -/
theorem UniformPermBottleneckMachine.run_eq_prodRev {W : ℕ}
    (M : UniformPermBottleneckMachine W) (x : List Bool) :
    M.run x = M.base.accept ((prodRev (M.base.numPasses x) (M.stepPerm x)) M.base.init) := by
  unfold UniformPermBottleneckMachine.run UniformBottleneckMachine.run
  rw [runBottleneck_congr M.base.init (fun t _ s => M.passEval_eq_perm x t s)]
  rw [runBottleneck_perm_eq_prodRev]

/-- Language class `InUniformPermBottleneck W`: languages decided by some `W`-state uniform
permutation safe-storage bottleneck machine. -/
def InUniformPermBottleneck (W : ℕ) (L : List Bool → Bool) : Prop :=
  ∃ M : UniformPermBottleneckMachine W, ∀ x : List Bool, M.run x = L x

/-- Every `W`-state uniform permutation bottleneck language is a `W`-state uniform bottleneck
language. -/
theorem inUniformPermBottleneck_subset_inUniformBottleneck {W : ℕ} {L : List Bool → Bool}
    (h : InUniformPermBottleneck W L) : InUniformBottleneck W L := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M.base, hM⟩

/-- `InUniformBottleneck W` is closed under complement (flipping `accept`). -/
theorem inUniformBottleneck_compl {W : ℕ} {L : List Bool → Bool}
    (h : InUniformBottleneck W L) : InUniformBottleneck W (fun x => !L x) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨{ M with accept := fun q => !M.accept q }, fun x => ?_⟩
  simp [UniformBottleneckMachine.run, ← hM x]

/-- `InUniformPermBottleneck W` is closed under complement. -/
theorem inUniformPermBottleneck_compl {W : ℕ} {L : List Bool → Bool}
    (h : InUniformPermBottleneck W L) : InUniformPermBottleneck W (fun x => !L x) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨⟨{ M.base with accept := fun q => !M.base.accept q }, M.stepPerm, M.passEval_eq_perm⟩,
    fun x => ?_⟩
  simp [UniformPermBottleneckMachine.run, UniformBottleneckMachine.run, ← hM x]

/-- Lifts a `PassEvaluator W₁` to any larger width `W₂ ≥ W₁` by acting as the identity on states
`q ≥ W₁`. -/
def PassEvaluator.widen {W₁ W₂ : ℕ} (hW : W₁ ≤ W₂) (hpos : 0 < W₁) (E : PassEvaluator W₁) :
    PassEvaluator W₂ where
  passSpace n := E.passSpace n + Nat.size W₂
  passSpace_poly := polyBounded_add_const E.passSpace_poly (Nat.size W₂)
  passSteps := E.passSteps
  passSteps_poly := E.passSteps_poly
  State x := E.State x × Fin W₂
  encode x p := E.encode x p.1 ++ natToBits (Nat.size W₂) p.2.val
  decode x bs :=
    match splitBitsAt (E.passSpace x.length) bs with
    | none => none
    | some (b1, b2) =>
      match E.decode x b1 with
      | none => none
      | some s =>
        let v := bitsToNat b2
        if hv : v < W₂ then some (s, ⟨v, hv⟩) else none
  encode_length x p := by
    simp [E.encode_length x p.1]
  decode_encode x p := by
    have hlt : p.2.val < 2 ^ Nat.size W₂ :=
      lt_trans p.2.isLt (lt_two_pow_size W₂)
    rw [splitBitsAt_append_eq (E.encode_length x p.1)]
    simp [E.decode_encode x p.1, bitsToNat_natToBits_of_lt hlt, p.2.isLt]
  passInit x t q :=
    if hq : q.val < W₁ then (E.passInit x t ⟨q.val, hq⟩, q)
    else (E.passInit x t ⟨0, hpos⟩, q)
  passNext x t p := (E.passNext x t p.1, p.2)
  passOut x p :=
    if p.2.val < W₁ then ⟨(E.passOut x p.1).val, lt_of_lt_of_le (E.passOut x p.1).isLt hW⟩
    else p.2

/-- Iterating `p ↦ (f p.1, p.2)` applies `f^[k]` to the first component and keeps the second
component fixed. -/
theorem iterate_prod_fst {α β : Type*} (f : α → α) :
    ∀ (k : ℕ) (a : α) (b : β), (fun p : α × β => (f p.1, p.2))^[k] (a, b) = (f^[k] a, b)
  | 0, _, _ => rfl
  | k + 1, a, b => by
    simp only [Function.iterate_succ_apply]
    exact iterate_prod_fst f k (f a) b

/-- Widening a `PassEvaluator` preserves its action on every state `< W₁` and fixes states `≥ W₁`. -/
theorem PassEvaluator.widen_eval {W₁ W₂ : ℕ} (hW : W₁ ≤ W₂) (hpos : 0 < W₁)
    (E : PassEvaluator W₁) (x : List Bool) (t : ℕ) (q : Fin W₂) :
    (E.widen hW hpos).eval x t q =
      if hq : q.val < W₁ then
        ⟨(E.eval x t ⟨q.val, hq⟩).val, lt_of_lt_of_le (E.eval x t ⟨q.val, hq⟩).isLt hW⟩
      else q := by
  unfold PassEvaluator.eval PassEvaluator.widen
  by_cases hq : q.val < W₁
  · simp only [hq, ↓reduceDIte, iterate_prod_fst, ↓reduceIte]
  · simp only [hq, ↓reduceDIte, iterate_prod_fst, ↓reduceIte]

/-- Width monotonicity for `InUniformBottleneck`: whenever `1 ≤ W₁ ≤ W₂`,
`InUniformBottleneck W₁ L → InUniformBottleneck W₂ L`. -/
theorem inUniformBottleneck_mono {W₁ W₂ : ℕ} (hpos : 0 < W₁) (hW : W₁ ≤ W₂)
    {L : List Bool → Bool} (h : InUniformBottleneck W₁ L) :
    InUniformBottleneck W₂ L := by
  obtain ⟨M, hM⟩ := h
  let M' : UniformBottleneckMachine W₂ :=
    { expBound := M.expBound
      expBound_poly := M.expBound_poly
      numPasses := M.numPasses
      numPasses_le := M.numPasses_le
      init := ⟨M.init.val, lt_of_lt_of_le M.init.isLt hW⟩
      accept := fun q => if hq : q.val < W₁ then M.accept ⟨q.val, hq⟩ else false
      passEval := M.passEval.widen hW hpos }
  refine ⟨M', fun x => ?_⟩
  have hrun : ∀ T : ℕ,
      runBottleneck W₂ T (M'.passEval.eval x) M'.init =
        ⟨(runBottleneck W₁ T (M.passEval.eval x) M.init).val,
          lt_of_lt_of_le (runBottleneck W₁ T (M.passEval.eval x) M.init).isLt hW⟩ := by
    intro T
    induction T with
    | zero => rfl
    | succ T ih =>
      simp only [runBottleneck, ih]
      have hlt : (runBottleneck W₁ T (M.passEval.eval x) M.init).val < W₁ :=
        (runBottleneck W₁ T (M.passEval.eval x) M.init).isLt
      change (M.passEval.widen hW hpos).eval x T
        ⟨(runBottleneck W₁ T (M.passEval.eval x) M.init).val, lt_of_lt_of_le hlt hW⟩ = _
      rw [PassEvaluator.widen_eval]
      simp only [hlt, ↓reduceDIte, Fin.eta]
  unfold UniformBottleneckMachine.run
  rw [hrun (M.numPasses x)]
  have hlt := (runBottleneck W₁ (M.numPasses x) (M.passEval.eval x) M.init).isLt
  simpa [M', hlt, UniformBottleneckMachine.run] using hM x

/-- Width monotonicity for `InUniformPermBottleneck` starting at width `5`: for every `W ≥ 5`,
`InUniformPermBottleneck 5 L → InUniformPermBottleneck W L`. -/
theorem inUniformPermBottleneck_five_le {W : ℕ} (hW : 5 ≤ W) {L : List Bool → Bool}
    (h : InUniformPermBottleneck 5 L) :
    InUniformPermBottleneck W L := by
  obtain ⟨M, hM⟩ := h
  let base' : UniformBottleneckMachine W :=
    { expBound := M.base.expBound
      expBound_poly := M.base.expBound_poly
      numPasses := M.base.numPasses
      numPasses_le := M.base.numPasses_le
      init := ⟨M.base.init.val, lt_of_lt_of_le M.base.init.isLt hW⟩
      accept := fun q => if hq : q.val < 5 then M.base.accept ⟨q.val, hq⟩ else false
      passEval := M.base.passEval.widen hW (by decide) }
  let M' : UniformPermBottleneckMachine W :=
    { base := base'
      stepPerm := fun x t => embedPerm5ToW hW (M.stepPerm x t)
      passEval_eq_perm := fun x t q => by
        change (M.base.passEval.widen hW (by decide)).eval x t q =
          embedPerm5ToW hW (M.stepPerm x t) q
        rw [PassEvaluator.widen_eval]
        change (if hq : q.val < 5 then _ else q) = embedPerm5ToWFun hW (M.stepPerm x t) q
        unfold embedPerm5ToWFun
        by_cases hq : q.val < 5
        · simp only [hq, ↓reduceDIte, M.passEval_eq_perm]
        · simp only [hq, ↓reduceDIte] }
  refine ⟨M', fun x => ?_⟩
  rw [M'.run_eq_prodRev, ← map_prodRev (embedPerm5ToW hW)]
  have hval : ((embedPerm5ToW hW (prodRev (M.base.numPasses x) (M.stepPerm x)))
      ⟨M.base.init.val, lt_of_lt_of_le M.base.init.isLt hW⟩).val =
      ((prodRev (M.base.numPasses x) (M.stepPerm x)) M.base.init).val :=
    embedPerm5ToW_apply_lt hW _ M.base.init
  have hlt : ((embedPerm5ToW hW (prodRev (M.base.numPasses x) (M.stepPerm x))) base'.init).val < 5 := by
    change ((embedPerm5ToW hW _) ⟨M.base.init.val, _⟩).val < 5
    rw [hval]
    exact ((prodRev (M.base.numPasses x) (M.stepPerm x)) M.base.init).isLt
  have hacc : base'.accept ((embedPerm5ToW hW (prodRev (M.base.numPasses x) (M.stepPerm x))) base'.init) =
      M.base.accept ((prodRev (M.base.numPasses x) (M.stepPerm x)) M.base.init) := by
    simp only [base', hlt, ↓reduceDIte]
    congr 1
    ext
    exact hval
  rw [hacc, ← M.run_eq_prodRev]
  exact hM x

/-- A concrete clocked deterministic polynomial-space machine (`ClockedSpaceMachine`).

On input `x`, configurations belong to a finite type `Cfg x` equipped with an exact fixed-width
binary codec `(encode x, decode x)` of bit length `spaceBound x.length` (polynomially bounded),
and the machine iterates its deterministic transition `step x` for `2 ^ (expBound x.length)` steps
before reading `accept x`. -/
structure ClockedSpaceMachine where
  -- Polynomial space bound (exact bit width of every encoded configuration).
  spaceBound : ℕ → ℕ
  -- Witness that `spaceBound` is polynomially bounded.
  spaceBound_poly : PolyBounded spaceBound
  -- Polynomial exponent for the deterministic step clock (`2 ^ expBound x.length` steps).
  expBound : ℕ → ℕ
  -- Witness that `expBound` is polynomially bounded.
  expBound_poly : PolyBounded expBound
  -- Concrete configuration space on input `x`.
  Cfg : List Bool → Type
  -- Fixed-width binary encoder mapping each configuration to `spaceBound x.length` bits.
  encode : (x : List Bool) → Cfg x → List Bool
  -- Exact inverse decoder on valid configuration encodings.
  decode : (x : List Bool) → List Bool → Option (Cfg x)
  -- Every configuration encodes to exact bit length `spaceBound x.length`.
  encode_length : ∀ x c, (encode x c).length = spaceBound x.length
  -- Decoding inverts encoding on every configuration.
  decode_encode : ∀ x c, decode x (encode x c) = some c
  -- Initial configuration on input `x`.
  init : (x : List Bool) → Cfg x
  -- Deterministic single-step transition on input `x`.
  step : (x : List Bool) → Cfg x → Cfg x
  -- Accepting predicate on final configurations.
  accept : (x : List Bool) → Cfg x → Bool

/-- Executes a `ClockedSpaceMachine` on input `x` for `2 ^ (expBound x.length)` deterministic
steps and returns its acceptance bit. -/
def ClockedSpaceMachine.run (M : ClockedSpaceMachine) (x : List Bool) : Bool :=
  M.accept x ((M.step x)^[2 ^ M.expBound x.length] (M.init x))

/-- Encoding of configurations in any `ClockedSpaceMachine` is injective. -/
theorem ClockedSpaceMachine.encode_injective (M : ClockedSpaceMachine) (x : List Bool) :
    Function.Injective (M.encode x) := by
  intro c₁ c₂ h
  have h1 := M.decode_encode x c₁
  have h2 := M.decode_encode x c₂
  rw [h, h2] at h1
  exact Option.some.inj h1.symm

/-- Clocked deterministic polynomial space (`InPSPACE`): languages decided by some
`ClockedSpaceMachine`. -/
def InPSPACE (L : List Bool → Bool) : Prop :=
  ∃ M : ClockedSpaceMachine, ∀ x : List Bool, M.run x = L x

/-- `InPSPACE` is closed under complement. -/
theorem inPSPACE_compl {L : List Bool → Bool} (h : InPSPACE L) :
    InPSPACE (fun x => !L x) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨{ M with accept := fun x c => !M.accept x c }, fun x => ?_⟩
  simp [ClockedSpaceMachine.run, ← hM x]

/-! ### Direction 1: `UniformBottleneck W ⊆ InPSPACE` for Every Constant Width `W ≥ 1` -/

/-- Simulation configuration for Direction 1 (`UniformBottleneck W ⊆ InPSPACE`):
packs the pass index `passIdx ≤ numPasses x`, current bottleneck state `bState : Fin W`,
within-pass sub-step counter `subStep ≤ passSteps x.length`, and current scratch state
`scratch : M.passEval.State x`. -/
structure BottleneckSimCfg {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool) where
  -- Current pass index (`0 ≤ passIdx ≤ M.numPasses x`; equal to `M.numPasses x` once done).
  passIdx : Fin (M.numPasses x + 1)
  -- Current `W`-state bottleneck register.
  bState : Fin W
  -- Current sub-step inside the active pass (`0 ≤ subStep ≤ M.passEval.passSteps x.length`).
  subStep : Fin (M.passEval.passSteps x.length + 1)
  -- Current scratch state of the per-pass evaluator.
  scratch : M.passEval.State x

/-- Exact bit width used to encode `BottleneckSimCfg M x`:
`(expBound n + 1)` bits for `passIdx`, `Nat.size W` bits for `bState`,
`Nat.size (passSteps n + 1)` bits for `subStep`, and `passSpace n` bits for `scratch`. -/
def bottleneckSimSpace {W : ℕ} (M : UniformBottleneckMachine W) (n : ℕ) : ℕ :=
  (M.expBound n + 1) + Nat.size W + Nat.size (M.passEval.passSteps n + 1) +
    M.passEval.passSpace n

/-- `bottleneckSimSpace M` is polynomially bounded. -/
theorem bottleneckSimSpace_poly {W : ℕ} (M : UniformBottleneckMachine W) :
    PolyBounded (bottleneckSimSpace M) := by
  unfold bottleneckSimSpace
  refine polyBounded_add (polyBounded_add (polyBounded_add ?_ ?_) ?_) M.passEval.passSpace_poly
  · exact polyBounded_add_const M.expBound_poly 1
  · exact polyBounded_const (Nat.size W)
  · exact polyBounded_size (polyBounded_add_const M.passEval.passSteps_poly 1)

/-- Polynomial clock exponent for simulating all passes and sub-steps of `M`. -/
def bottleneckSimExp {W : ℕ} (M : UniformBottleneckMachine W) (n : ℕ) : ℕ :=
  M.expBound n + Nat.size (M.passEval.passSteps n + 1)

/-- `bottleneckSimExp M` is polynomially bounded. -/
theorem bottleneckSimExp_poly {W : ℕ} (M : UniformBottleneckMachine W) :
    PolyBounded (bottleneckSimExp M) :=
  polyBounded_add M.expBound_poly
    (polyBounded_size (polyBounded_add_const M.passEval.passSteps_poly 1))

/-- Total simulation step budget `numPasses x * (passSteps x.length + 1)` fits within
`2 ^ bottleneckSimExp M x.length`. -/
theorem bottleneckSim_total_steps_le {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool) :
    M.numPasses x * (M.passEval.passSteps x.length + 1) ≤ 2 ^ bottleneckSimExp M x.length := by
  unfold bottleneckSimExp
  rw [pow_add]
  exact Nat.mul_le_mul (M.numPasses_le x) (Nat.le_of_lt (lt_two_pow_size _))

/-- Fixed-width binary encoder for `BottleneckSimCfg M x`. -/
def encodeBottleneckSimCfg {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool)
    (c : BottleneckSimCfg M x) : List Bool :=
  natToBits (M.expBound x.length + 1) c.passIdx.val ++
    (natToBits (Nat.size W) c.bState.val ++
      (natToBits (Nat.size (M.passEval.passSteps x.length + 1)) c.subStep.val ++
        M.passEval.encode x c.scratch))

/-- Exact inverse decoder for `BottleneckSimCfg M x`. -/
def decodeBottleneckSimCfg {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool)
    (bs : List Bool) : Option (BottleneckSimCfg M x) :=
  match splitBitsAt (M.expBound x.length + 1) bs with
  | none => none
  | some (bPass, r1) =>
    match splitBitsAt (Nat.size W) r1 with
    | none => none
    | some (bStateBits, r2) =>
      match splitBitsAt (Nat.size (M.passEval.passSteps x.length + 1)) r2 with
      | none => none
      | some (bSub, bScratch) =>
        let p := bitsToNat bPass
        let q := bitsToNat bStateBits
        let s := bitsToNat bSub
        if hp : p < M.numPasses x + 1 then
          if hq : q < W then
            if hs : s < M.passEval.passSteps x.length + 1 then
              match M.passEval.decode x bScratch with
              | none => none
              | some sc => some ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨s, hs⟩, sc⟩
            else none
          else none
        else none

/-- Every `BottleneckSimCfg M x` encodes to exact length `bottleneckSimSpace M x.length`. -/
theorem encodeBottleneckSimCfg_length {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool)
    (c : BottleneckSimCfg M x) :
    (encodeBottleneckSimCfg M x c).length = bottleneckSimSpace M x.length := by
  simp only [encodeBottleneckSimCfg, bottleneckSimSpace, List.length_append, natToBits_length,
    M.passEval.encode_length]
  omega

/-- `decodeBottleneckSimCfg` is an exact left inverse of `encodeBottleneckSimCfg`. -/
theorem decodeBottleneckSimCfg_encode {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool)
    (c : BottleneckSimCfg M x) :
    decodeBottleneckSimCfg M x (encodeBottleneckSimCfg M x c) = some c := by
  have hp2 : c.passIdx.val < 2 ^ (M.expBound x.length + 1) := by
    have h1 : c.passIdx.val ≤ M.numPasses x := Nat.lt_succ_iff.mp c.passIdx.isLt
    have h2 : M.numPasses x ≤ 2 ^ M.expBound x.length := M.numPasses_le x
    have hpos : 0 < 2 ^ M.expBound x.length := Nat.two_pow_pos _
    rw [pow_succ]
    omega
  have hq2 : c.bState.val < 2 ^ Nat.size W :=
    lt_trans c.bState.isLt (lt_two_pow_size W)
  have hs2 : c.subStep.val < 2 ^ Nat.size (M.passEval.passSteps x.length + 1) :=
    lt_trans c.subStep.isLt (lt_two_pow_size _)
  unfold encodeBottleneckSimCfg decodeBottleneckSimCfg
  rw [splitBitsAt_append_eq (natToBits_length _ _)]
  dsimp only
  rw [splitBitsAt_append_eq (natToBits_length _ _)]
  dsimp only
  rw [splitBitsAt_append_eq (natToBits_length _ _)]
  dsimp only
  simp [bitsToNat_natToBits_of_lt hp2, bitsToNat_natToBits_of_lt hq2,
    bitsToNat_natToBits_of_lt hs2, c.passIdx.isLt, c.bState.isLt, c.subStep.isLt,
    M.passEval.decode_encode]

/-- Single deterministic step of the `PSPACE` simulator for `M`:
- if `passIdx = numPasses x`, the simulator stays halted;
- if `subStep < passSteps x.length`, it advances `passNext x passIdx` by one step;
- if `subStep = passSteps x.length`, it reads `q' = passOut x scratch`, increments `passIdx`,
  resets `subStep := 0`, and initializes fresh scratch state `passInit x (passIdx + 1) q'`. -/
def bottleneckSimStep {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool)
    (c : BottleneckSimCfg M x) : BottleneckSimCfg M x :=
  if hp : c.passIdx.val < M.numPasses x then
    if hs : c.subStep.val < M.passEval.passSteps x.length then
      { c with
        subStep := ⟨c.subStep.val + 1, Nat.succ_lt_succ hs⟩
        scratch := M.passEval.passNext x c.passIdx.val c.scratch }
    else
      let q' := M.passEval.passOut x c.scratch
      let nextPass : Fin (M.numPasses x + 1) := ⟨c.passIdx.val + 1, Nat.succ_lt_succ hp⟩
      { passIdx := nextPass
        bState := q'
        subStep := ⟨0, Nat.succ_pos _⟩
        scratch := M.passEval.passInit x nextPass.val q' }
  else
    c

/-- Initial configuration of the `PSPACE` simulator for `M` on input `x`. -/
def bottleneckSimInit {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool) :
    BottleneckSimCfg M x :=
  { passIdx := ⟨0, Nat.succ_pos _⟩
    bState := M.init
    subStep := ⟨0, Nat.succ_pos _⟩
    scratch := M.passEval.passInit x 0 M.init }

/-- Once `passIdx = numPasses x`, `bottleneckSimStep` is a fixed point. -/
theorem bottleneckSimStep_halted {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool)
    (c : BottleneckSimCfg M x) (hc : c.passIdx.val = M.numPasses x) :
    bottleneckSimStep M x c = c := by
  unfold bottleneckSimStep
  simp [hc]

/-- Iterating `bottleneckSimStep` on a halted configuration keeps it fixed. -/
theorem bottleneckSimStep_iterate_halted {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool)
    (c : BottleneckSimCfg M x) (hc : c.passIdx.val = M.numPasses x) :
    ∀ k : ℕ, (bottleneckSimStep M x)^[k] c = c
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply, bottleneckSimStep_halted M x c hc]
    exact bottleneckSimStep_iterate_halted M x c hc k

/-- Advancing `k ≤ passSteps x.length` sub-steps within an active pass `t < numPasses x`
iterates `passNext x t` exactly `k` times without changing `passIdx` or `bState`. -/
theorem bottleneckSimStep_within_pass {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool)
    (t : ℕ) (ht : t < M.numPasses x) (q : Fin W) :
    ∀ k : ℕ, (hk : k ≤ M.passEval.passSteps x.length) →
      (bottleneckSimStep M x)^[k]
        ⟨⟨t, Nat.lt_succ_of_lt ht⟩, q, ⟨0, Nat.succ_pos _⟩, M.passEval.passInit x t q⟩ =
      ⟨⟨t, Nat.lt_succ_of_lt ht⟩, q, ⟨k, Nat.lt_succ_of_le hk⟩,
        (M.passEval.passNext x t)^[k] (M.passEval.passInit x t q)⟩
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k ≤ M.passEval.passSteps x.length := Nat.le_of_succ_le hk
    have hlt : k < M.passEval.passSteps x.length := hk
    rw [Function.iterate_succ_apply', bottleneckSimStep_within_pass M x t ht q k hk']
    unfold bottleneckSimStep
    simp only [ht, ↓reduceDIte, hlt, Function.iterate_succ_apply']

/-- Executing `passSteps x.length + 1` steps of `bottleneckSimStep` completes one full pass `t`,
updating `bState` to `M.passEval.eval x t q` and incrementing `passIdx` from `t` to `t + 1`. -/
theorem bottleneckSimStep_one_pass {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool)
    (t : ℕ) (ht : t < M.numPasses x) (q : Fin W) :
    (bottleneckSimStep M x)^[M.passEval.passSteps x.length + 1]
      ⟨⟨t, Nat.lt_succ_of_lt ht⟩, q, ⟨0, Nat.succ_pos _⟩, M.passEval.passInit x t q⟩ =
    ⟨⟨t + 1, Nat.succ_lt_succ ht⟩, M.passEval.eval x t q, ⟨0, Nat.succ_pos _⟩,
      M.passEval.passInit x (t + 1) (M.passEval.eval x t q)⟩ := by
  rw [Function.iterate_succ_apply',
    bottleneckSimStep_within_pass M x t ht q (M.passEval.passSteps x.length) (le_refl _)]
  unfold bottleneckSimStep PassEvaluator.eval
  simp [ht]

/-- Executing `t * (passSteps x.length + 1)` steps from `bottleneckSimInit` reaches pass `t` with
bottleneck state `runBottleneck W t (M.passEval.eval x) M.init`. -/
theorem bottleneckSimStep_passes {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool) :
    ∀ t : ℕ, (ht : t ≤ M.numPasses x) →
      (bottleneckSimStep M x)^[t * (M.passEval.passSteps x.length + 1)] (bottleneckSimInit M x) =
      ⟨⟨t, Nat.lt_succ_of_le ht⟩,
        runBottleneck W t (M.passEval.eval x) M.init,
        ⟨0, Nat.succ_pos _⟩,
        M.passEval.passInit x t (runBottleneck W t (M.passEval.eval x) M.init)⟩
  | 0, _ => by simp [bottleneckSimInit, runBottleneck]
  | t + 1, ht => by
    have ht' : t < M.numPasses x := ht
    have hmul : (t + 1) * (M.passEval.passSteps x.length + 1) =
        (M.passEval.passSteps x.length + 1) + t * (M.passEval.passSteps x.length + 1) := by ring
    rw [hmul, Function.iterate_add_apply, bottleneckSimStep_passes M x t (Nat.le_of_lt ht')]
    simpa [runBottleneck] using
      bottleneckSimStep_one_pass M x t ht' (runBottleneck W t (M.passEval.eval x) M.init)

/-- Concrete `ClockedSpaceMachine` simulating a `W`-state uniform bottleneck machine `M` in
polynomial space `bottleneckSimSpace M`. -/
def bottleneckToClockedSpace {W : ℕ} (M : UniformBottleneckMachine W) : ClockedSpaceMachine where
  spaceBound := bottleneckSimSpace M
  spaceBound_poly := bottleneckSimSpace_poly M
  expBound := bottleneckSimExp M
  expBound_poly := bottleneckSimExp_poly M
  Cfg := BottleneckSimCfg M
  encode := encodeBottleneckSimCfg M
  decode := decodeBottleneckSimCfg M
  encode_length := encodeBottleneckSimCfg_length M
  decode_encode := decodeBottleneckSimCfg_encode M
  init := bottleneckSimInit M
  step := bottleneckSimStep M
  accept _ c := M.accept c.bState

/-- The `PSPACE` simulator `bottleneckToClockedSpace M` produces the exact same Boolean output as
`M` on every input `x`. -/
theorem bottleneckToClockedSpace_run {W : ℕ} (M : UniformBottleneckMachine W) (x : List Bool) :
    (bottleneckToClockedSpace M).run x = M.run x := by
  unfold ClockedSpaceMachine.run bottleneckToClockedSpace UniformBottleneckMachine.run
  dsimp only
  have hle := bottleneckSim_total_steps_le M x
  obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hle
  rw [hrem, Nat.add_comm, Function.iterate_add_apply]
  rw [bottleneckSimStep_passes M x (M.numPasses x) (le_refl _)]
  rw [bottleneckSimStep_iterate_halted M x _ rfl rem]

/-- **Cai–Furst (1991) Direction 1 (`UniformBottleneck W ⊆ PSPACE`):**
For every constant width `W ≥ 1`, every language decided by a `W`-state uniform safe-storage
bottleneck machine lies in `InPSPACE`. -/
theorem cf91_uniform_bottleneck_subset_pspace (W : ℕ) (_hW : 1 ≤ W) {L : List Bool → Bool}
    (h : InUniformBottleneck W L) : InPSPACE L := by
  obtain ⟨M, hM⟩ := h
  exact ⟨bottleneckToClockedSpace M, fun x => by rw [bottleneckToClockedSpace_run, hM x]⟩

/-- Corollary: every `W`-state uniform permutation bottleneck language lies in `InPSPACE`. -/
theorem cf91_uniform_perm_bottleneck_subset_pspace (W : ℕ) (hW : 1 ≤ W) {L : List Bool → Bool}
    (h : InUniformPermBottleneck W L) : InPSPACE L :=
  cf91_uniform_bottleneck_subset_pspace W hW (inUniformPermBottleneck_subset_inUniformBottleneck h)

end PNP.CF91A5CommutatorAndSafeStorageCore

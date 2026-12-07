/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boppana–Håstad–Zachos (1987) Core: Arthur–Merlin Amplification, Quantifier Swapping, and `AM ⊆ Π₂ᵖ`

This module formalizes the probabilistic amplification, quantifier-swapping, reverse-Lautemann
inclusion, and constant-round collapse primitives underlying Ravi B. Boppana, Johan Håstad, and
Stathis Zachos, *Does co-NP have short interactive proofs?* (*Information Processing Letters*
25(2):127–132, 1987, `doi:10.1016/0020-0190(87)90232-8`).

## Contents

1. **Boolean Vector Operations and Polynomial Growth (`xorVec`, `splitVec`, `joinVec`, `PolyBound`):**
   Bijective coordinatewise XOR shifts, canonical vector packing/unpacking for witness and coin
   concatenation, and polynomial upper-bound closure lemmas.
2. **Arthur–Merlin (`AMProtocol`) and Merlin–Arthur (`MAProtocol`) Protocols:**
   Finite-domain public-coin two-message protocols with exact rational acceptance probabilities
   over `ℚ`, completeness `≥ 2/3` (and perfect completeness `= 1`), and soundness `≤ 1/3`.
3. **Exponential Parallel Majority Amplification (`bhz87_am_exponential_amplification`):**
   Exact moment-generating-function tail bound (`E[2^S] = (1 + p)^t`) over `ℚ` proving that
   `2u`-fold parallel repetition with threshold `u` shrinks error from `(2/3, 1/3)` to
   `(1 - (8/9)^u, (8/9)^u)`, and hence `12q` parallel repetitions achieve error `≤ 2^{-q}` while
   preserving two-round `AM` structure and perfect completeness.
4. **Quantifier-Swapping Lemma (`bhz87_exists_am_subseteq_am`, `bhz87_ma_subseteq_am`):**
   Amplifying error to `2^{-(w+2)}` and applying the finite union bound over all `2^w` existential
   witnesses swaps `∃ · AM` into `AM`, immediately yielding `MA ⊆ AM`.
5. **Reverse Lautemann–Sipser Inclusion (`bhz87_am_subseteq_pi2`):**
   Amplifying `AM` error to `< 1 / (2(M + 1))` and applying the elementary `∀ s₁…sₖ ∃ (r, y₁…yₖ)`
   shift-cover counting argument places every `AM` protocol directly inside `Π₂`.
6. **Multi-Round `AM[d]` Protocols and Constant-Round Collapse (`bhz87_am_k_collapse`):**
   Exact Bellman optimal prover probability for `d`-exchange `AM` protocols, adaptive-Merlin
   exponential-moment multiplicativity (`adaptive_mgf_bound`), parallel majority amplification for
   arbitrary `d` rounds, and the unconditional constant-round collapse `AM[d] = AM` for every
   `d ≥ 1`.
-/

namespace PNP.BHZ87ArthurMerlinAmplifyCore

/-! ## Section 1: Boolean Vector Operations and Polynomial Growth -/

/-- Coordinatewise XOR of two Boolean vectors of length `m`. -/
def xorVec {m : Nat} (a b : Fin m → Bool) : Fin m → Bool :=
  fun i => xor (a i) (b i)

/-- Coordinatewise XOR with a fixed vector `s` is an involution. -/
theorem xorVec_involutive {m : Nat} (s : Fin m → Bool) :
    Function.Involutive (fun r : Fin m → Bool => xorVec r s) := by
  intro r
  funext i
  simp [xorVec]

/-- Coordinatewise XOR with a fixed vector `s` is bijective. -/
theorem xorVec_bijective {m : Nat} (s : Fin m → Bool) :
    Function.Bijective (fun r : Fin m → Bool => xorVec r s) :=
  (xorVec_involutive s).bijective

/-- Coordinatewise XOR is commutative. -/
theorem xorVec_comm {m : Nat} (a b : Fin m → Bool) : xorVec a b = xorVec b a := by
  funext i
  simp [xorVec, Bool.xor_comm]

/-- Right cancellation for coordinatewise XOR. -/
@[simp]
theorem xorVec_xorVec_right {m : Nat} (r s : Fin m → Bool) : xorVec (xorVec r s) s = r :=
  xorVec_involutive s r

/-- Left cancellation for coordinatewise XOR. -/
@[simp]
theorem xorVec_xorVec_left {m : Nat} (r s : Fin m → Bool) : xorVec r (xorVec r s) = s := by
  rw [xorVec_comm r (xorVec r s), xorVec_comm r s, xorVec_xorVec_right]

/-- Partition identity for `Finset.card` on filtered subsets over a finite type. -/
theorem card_filter_add_card_filter_not {α : Type} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter (fun a => ¬ p a)).card = Fintype.card α := by
  have hdisj : Disjoint (Finset.univ.filter p) (Finset.univ.filter (fun a => ¬ p a)) := by
    rw [Finset.disjoint_filter]
    intro a _ hp hnp
    exact hnp hp
  have hunion : Finset.univ.filter p ∪ Finset.univ.filter (fun a => ¬ p a) = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em (p a))
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- Product monotonicity over `ℚ` for non-negative terms. -/
theorem prod_le_prod_rat {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
           (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      have hga0 : 0 ≤ g a := le_trans hfa hga
      exact mul_le_mul hga hih hfs hga0

/-- Concatenate a vector of length `a` and a vector of length `b` into length `a + b`. -/
def joinVec {a b : Nat} (u : Fin a → Bool) (v : Fin b → Bool) : Fin (a + b) → Bool :=
  Fin.append u v

/-- Extract the prefix of length `a` from a vector of length `a + b`. -/
def splitLeft {a b : Nat} (w : Fin (a + b) → Bool) : Fin a → Bool :=
  fun i => w (Fin.castAdd b i)

/-- Extract the suffix of length `b` from a vector of length `a + b`. -/
def splitRight {a b : Nat} (w : Fin (a + b) → Bool) : Fin b → Bool :=
  fun j => w (Fin.natAdd a j)

/-- Left inverse for `joinVec` and `splitLeft`. -/
@[simp]
theorem splitLeft_joinVec {a b : Nat} (u : Fin a → Bool) (v : Fin b → Bool) :
    splitLeft (joinVec u v) = u := by
  funext i
  simp [splitLeft, joinVec, Fin.append_left]

/-- Right inverse for `joinVec` and `splitRight`. -/
@[simp]
theorem splitRight_joinVec {a b : Nat} (u : Fin a → Bool) (v : Fin b → Bool) :
    splitRight (joinVec u v) = v := by
  funext j
  simp [splitRight, joinVec, Fin.append_right]

/-- Rejoining `splitLeft` and `splitRight` recovers the original vector. -/
@[simp]
theorem joinVec_split {a b : Nat} (w : Fin (a + b) → Bool) :
    joinVec (splitLeft w) (splitRight w) = w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [joinVec, splitLeft, Fin.append_left]
  · simp [joinVec, splitRight, Fin.append_right]

/-- Explicit equivalence between `(Fin a → Bool) × (Fin b → Bool)` and `Fin (a + b) → Bool`. -/
def prodVecEquiv (a b : Nat) :
    ((Fin a → Bool) × (Fin b → Bool)) ≃ (Fin (a + b) → Bool) where
  toFun p := joinVec p.1 p.2
  invFun w := (splitLeft w, splitRight w)
  left_inv p := by cases p; simp
  right_inv w := joinVec_split w

/-- Flatten a `t`-tuple of `m`-bit vectors into a `(t * m)`-bit vector. -/
def flattenVec {t m : Nat} (xs : Fin t → (Fin m → Bool)) : Fin (t * m) → Bool :=
  fun idx => xs (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Unflatten a `(t * m)`-bit vector into a `t`-tuple of `m`-bit vectors. -/
def unflattenVec {t m : Nat} (w : Fin (t * m) → Bool) : Fin t → (Fin m → Bool) :=
  fun i j => w (finProdFinEquiv (i, j))

/-- Unflattening a flattened `t`-tuple recovers the tuple. -/
@[simp]
theorem unflattenVec_flattenVec {t m : Nat} (xs : Fin t → (Fin m → Bool)) :
    unflattenVec (flattenVec xs) = xs := by
  funext i j
  simp [unflattenVec, flattenVec]

/-- Flattening an unflattened vector recovers the vector. -/
@[simp]
theorem flattenVec_unflattenVec {t m : Nat} (w : Fin (t * m) → Bool) :
    flattenVec (unflattenVec w) = w := by
  funext idx
  dsimp only [flattenVec, unflattenVec]
  rw [Prod.mk.eta, Equiv.apply_symm_apply]

/-- Explicit equivalence between `Fin t → (Fin m → Bool)` and `Fin (t * m) → Bool`. -/
def tupleVecEquiv (t m : Nat) :
    (Fin t → (Fin m → Bool)) ≃ (Fin (t * m) → Bool) where
  toFun := flattenVec
  invFun := unflattenVec
  left_inv := unflattenVec_flattenVec
  right_inv := flattenVec_unflattenVec

/-- Polynomial growth predicate on `Nat → Nat`. -/
def PolyBound (f : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, f n ≤ c * (n + 1) ^ d

/-- Constant functions are polynomially bounded. -/
theorem polyBound_const (k : Nat) : PolyBound (fun _ => k) :=
  ⟨k, 0, fun _ => by simp⟩

/-- The identity function is polynomially bounded. -/
theorem polyBound_id : PolyBound (fun n => n) :=
  ⟨1, 1, fun n => by simp⟩

/-- Pointwise sum of polynomially bounded functions is polynomially bounded. -/
theorem polyBound_add {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  rcases hf with ⟨c₁, d₁, hf⟩
  rcases hg with ⟨c₂, d₂, hg⟩
  refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
  have h1 : (n + 1) ^ d₁ ≤ (n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left d₁ d₂)
  have h2 : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right d₁ d₂)
  calc
    f n + g n ≤ c₁ * (n + 1) ^ d₁ + c₂ * (n + 1) ^ d₂ := Nat.add_le_add (hf n) (hg n)
    _ ≤ c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ :=
        Nat.add_le_add (Nat.mul_le_mul_left c₁ h1) (Nat.mul_le_mul_left c₂ h2)
    _ = (c₁ + c₂) * (n + 1) ^ max d₁ d₂ := by ring

/-- Pointwise product of polynomially bounded functions is polynomially bounded. -/
theorem polyBound_mul {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  rcases hf with ⟨c₁, d₁, hf⟩
  rcases hg with ⟨c₂, d₂, hg⟩
  refine ⟨c₁ * c₂, d₁ + d₂, fun n => ?_⟩
  calc
    f n * g n ≤ (c₁ * (n + 1) ^ d₁) * (c₂ * (n + 1) ^ d₂) := Nat.mul_le_mul (hf n) (hg n)
    _ = (c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by rw [pow_add]; ring

/-- Composition of polynomially bounded functions is polynomially bounded. -/
theorem polyBound_comp {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f (g n)) := by
  rcases hf with ⟨c₁, d₁, hf⟩
  rcases hg with ⟨c₂, d₂, hg⟩
  refine ⟨c₁ * (c₂ + 1) ^ d₁, d₂ * d₁, fun n => ?_⟩
  have hbase : g n + 1 ≤ (c₂ + 1) * (n + 1) ^ d₂ := by
    have hpow : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
    have hgn := hg n
    calc
      g n + 1 ≤ c₂ * (n + 1) ^ d₂ + (n + 1) ^ d₂ := Nat.add_le_add hgn hpow
      _ = (c₂ + 1) * (n + 1) ^ d₂ := by ring
  calc
    f (g n) ≤ c₁ * (g n + 1) ^ d₁ := hf (g n)
    _ ≤ c₁ * ((c₂ + 1) * (n + 1) ^ d₂) ^ d₁ :=
        Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hbase d₁)
    _ = c₁ * (c₂ + 1) ^ d₁ * (n + 1) ^ (d₂ * d₁) := by
        rw [mul_pow, ← pow_mul]; ring

/-- Elementary exponential dominance used in reverse Lautemann: `12 n^2 < 2^n` for `n ≥ 12`. -/
theorem twelve_mul_sq_lt_two_pow : ∀ n : Nat, 12 ≤ n → 12 * n ^ 2 < 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hquad : 24 * k + 12 ≤ 12 * k ^ 2 := by nlinarith
      calc
        12 * (k + 1) ^ 2 = 12 * k ^ 2 + (24 * k + 12) := by ring
        _ ≤ 12 * k ^ 2 + 12 * k ^ 2 := Nat.add_le_add_left hquad _
        _ = 2 * (12 * k ^ 2) := by ring
        _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- Exact arithmetic bound `(8 / 9)^6 ≤ 1 / 2` over `ℚ`. -/
theorem eight_ninths_pow_six_le_half : ((8 : ℚ) / 9) ^ 6 ≤ (1 : ℚ) / 2 := by
  norm_num

/-! ## Section 2: Finite-Domain Arthur–Merlin (`AM`) and Merlin–Arthur (`MA`) Protocols -/

/-- A finite-domain two-message Arthur–Merlin (`AM`) protocol on input type `α`: Arthur sends `m`
uniform random bits, Merlin responds with `k` witness bits, and the deterministic verifier outputs
`V x r y`. -/
structure AMProtocol (α : Type) (m k : Nat) where
  -- Deterministic verifier predicate receiving input `x`, Arthur's coins `r`, and Merlin's reply `y`.
  V : α → (Fin m → Bool) → (Fin k → Bool) → Bool

/-- Arthur's coin string `r` is accepted on input `x` iff Merlin has a convincing reply `y`. -/
def AMProtocol.accepts {α : Type} {m k : Nat} (P : AMProtocol α m k) (x : α)
    (r : Fin m → Bool) : Bool :=
  decide (∃ y : Fin k → Bool, P.V x r y = true)

/-- Number of Arthur coin strings `r ∈ {0, 1}^m` for which Merlin can make `P` accept `x`. -/
def AMProtocol.acceptCount {α : Type} {m k : Nat} (P : AMProtocol α m k) (x : α) : Nat :=
  (Finset.univ.filter (fun r : Fin m → Bool => P.accepts x r = true)).card

/-- Exact rational acceptance probability `Pr_r[∃ y, V x r y = true]` of an `AMProtocol`. -/
def AMProtocol.acceptProb {α : Type} {m k : Nat} (P : AMProtocol α m k) (x : α) : ℚ :=
  (P.acceptCount x : ℚ) / ((2 : ℚ) ^ m)

/-- `P` decides `L` with completeness threshold `c` and soundness threshold `s`. -/
def AMProtocol.HasGap {α : Type} {m k : Nat} (P : AMProtocol α m k) (L : α → Prop)
    (c s : ℚ) : Prop :=
  ∀ x : α, (L x → c ≤ P.acceptProb x) ∧ (¬ L x → P.acceptProb x ≤ s)

/-- Standard Arthur–Merlin acceptance semantics: completeness `≥ 2/3` and soundness `≤ 1/3`. -/
def AMProtocol.Decides {α : Type} {m k : Nat} (P : AMProtocol α m k) (L : α → Prop) : Prop :=
  P.HasGap L (2 / 3) (1 / 3)

/-- Perfect-completeness Arthur–Merlin acceptance semantics: completeness `= 1` and soundness `≤ 1/3`. -/
def AMProtocol.DecidesPerfect {α : Type} {m k : Nat} (P : AMProtocol α m k) (L : α → Prop) : Prop :=
  P.HasGap L 1 (1 / 3)

/-- Cardinality of `Fin m → Bool` is `2^m`. -/
theorem card_fin_bool (m : Nat) : Fintype.card (Fin m → Bool) = 2 ^ m := by
  simp [Fintype.card_bool]

/-- Rational acceptance probability of any `AMProtocol` is non-negative. -/
theorem AMProtocol.acceptProb_nonneg {α : Type} {m k : Nat} (P : AMProtocol α m k) (x : α) :
    0 ≤ P.acceptProb x := by
  unfold AMProtocol.acceptProb
  positivity

/-- Rational acceptance probability of any `AMProtocol` is at most `1`. -/
theorem AMProtocol.acceptProb_le_one {α : Type} {m k : Nat} (P : AMProtocol α m k) (x : α) :
    P.acceptProb x ≤ 1 := by
  unfold AMProtocol.acceptProb AMProtocol.acceptCount
  have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [div_le_one hpos]
  have hcard : (Finset.univ.filter (fun r : Fin m → Bool => P.accepts x r = true)).card ≤ 2 ^ m := by
    calc
      (Finset.univ.filter (fun r : Fin m → Bool => P.accepts x r = true)).card
          ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ m := by rw [Finset.card_univ, card_fin_bool]
  exact_mod_cast hcard

/-- Tightening the completeness/soundness gap implies any wider gap. -/
theorem AMProtocol.HasGap.mono {α : Type} {m k : Nat} {P : AMProtocol α m k} {L : α → Prop}
    {c₁ c₂ s₁ s₂ : ℚ} (h : P.HasGap L c₁ s₁) (hc : c₂ ≤ c₁) (hs : s₁ ≤ s₂) :
    P.HasGap L c₂ s₂ := fun x =>
  ⟨fun hx => le_trans hc ((h x).1 hx), fun hx => le_trans ((h x).2 hx) hs⟩

/-- Perfect completeness implies standard `(2/3, 1/3)` `AMProtocol.Decides`. -/
theorem AMProtocol.DecidesPerfect.toDecides {α : Type} {m k : Nat} {P : AMProtocol α m k}
    {L : α → Prop} (h : P.DecidesPerfect L) : P.Decides L :=
  h.mono (by norm_num) le_rfl

/-- A finite-domain two-message Merlin–Arthur (`MA`) protocol on input type `α`: Merlin first sends
`k` witness bits `w`, then Arthur tosses `m` random coins `r`, and the verifier outputs `V x w r`. -/
structure MAProtocol (α : Type) (k m : Nat) where
  -- Deterministic verifier predicate receiving input `x`, Merlin's proof `w`, and Arthur's coins `r`.
  V : α → (Fin k → Bool) → (Fin m → Bool) → Bool

/-- Acceptance probability of an `MAProtocol` conditioned on Merlin sending witness `w`. -/
def MAProtocol.witnessProb {α : Type} {k m : Nat} (P : MAProtocol α k m) (x : α)
    (w : Fin k → Bool) : ℚ :=
  ((Finset.univ.filter (fun r : Fin m → Bool => P.V x w r = true)).card : ℚ) / ((2 : ℚ) ^ m)

/-- `MAProtocol` decision semantics with completeness `c` and soundness `s`. -/
def MAProtocol.HasGap {α : Type} {k m : Nat} (P : MAProtocol α k m) (L : α → Prop)
    (c s : ℚ) : Prop :=
  ∀ x : α,
    (L x → ∃ w : Fin k → Bool, c ≤ P.witnessProb x w) ∧
    (¬ L x → ∀ w : Fin k → Bool, P.witnessProb x w ≤ s)

/-- Standard Merlin–Arthur acceptance semantics: completeness `≥ 2/3` and soundness `≤ 1/3`. -/
def MAProtocol.Decides {α : Type} {k m : Nat} (P : MAProtocol α k m) (L : α → Prop) : Prop :=
  P.HasGap L (2 / 3) (1 / 3)

/-! ## Section 3: Exact Binomial / MGF Parallel Majority Amplification -/

/-- Number of coordinates `i : Fin t` on which a Boolean predicate `A` accepts `rs i`. -/
def parCount {m : Nat} (A : (Fin m → Bool) → Bool) (t : Nat)
    (rs : Fin t → (Fin m → Bool)) : Nat :=
  (Finset.univ.filter (fun i : Fin t => A (rs i) = true)).card

/-- Exact exponential-moment factorization over `ℚ`:
`∑_{rs} 2^{parCount A t rs} = (2^m + |{r | A r = true}|)^t`. -/
theorem sum_two_pow_parCount {m : Nat} (A : (Fin m → Bool) → Bool) (t : Nat) :
    ∑ rs : Fin t → (Fin m → Bool), (2 : ℚ) ^ parCount A t rs =
      ((2 : ℚ) ^ m + ((Finset.univ.filter (fun r : Fin m → Bool => A r = true)).card : ℚ)) ^ t := by
  have hprod_eq : ∀ rs : Fin t → (Fin m → Bool),
      (2 : ℚ) ^ parCount A t rs = ∏ i : Fin t, (if A (rs i) = true then (2 : ℚ) else 1) := by
    intro rs
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (r : Fin m → Bool) =>
      if A r = true then (2 : ℚ) else 1)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hsplit : ∀ r : Fin m → Bool,
      (if A r = true then (2 : ℚ) else 1) = (1 : ℚ) + (if A r = true then (1 : ℚ) else 0) := by
    intro r
    cases A r <;> norm_num
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_fin_bool, nsmul_eq_mul,
    mul_one, Finset.sum_boole]
  push_cast
  rfl

/-- Exact rational Chernoff–MGF tail bound for `2u` independent Bernoulli trials with parameter `p`:
`Pr[S ≥ u] ≤ ((1 + p)^2 / 2)^u`. -/
theorem bernoulli_half_tail_le {m : Nat} (A : (Fin m → Bool) → Bool) (u : Nat) :
    let p : ℚ := ((Finset.univ.filter (fun r : Fin m → Bool => A r = true)).card : ℚ) / (2 : ℚ) ^ m
    ((Finset.univ.filter (fun rs : Fin (2 * u) → (Fin m → Bool) =>
        u ≤ parCount A (2 * u) rs)).card : ℚ) / ((2 : ℚ) ^ m) ^ (2 * u) ≤
      ((1 + p) ^ 2 / 2) ^ u := by
  intro p
  set E := Finset.univ.filter (fun rs : Fin (2 * u) → (Fin m → Bool) =>
      u ≤ parCount A (2 * u) rs)
  have hmarkov : (2 : ℚ) ^ u * (E.card : ℚ) ≤
      ∑ rs : Fin (2 * u) → (Fin m → Bool), (2 : ℚ) ^ parCount A (2 * u) rs := by
    calc
      (2 : ℚ) ^ u * (E.card : ℚ) = ∑ _rs ∈ E, (2 : ℚ) ^ u := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ rs ∈ E, (2 : ℚ) ^ parCount A (2 * u) rs := by
        apply Finset.sum_le_sum
        intro rs hrs
        have hge : u ≤ parCount A (2 * u) rs := (Finset.mem_filter.mp hrs).2
        exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hge
      _ ≤ ∑ rs : Fin (2 * u) → (Fin m → Bool), (2 : ℚ) ^ parCount A (2 * u) rs := by
        apply Finset.sum_le_univ_sum_of_nonneg
        intro rs
        positivity
  rw [sum_two_pow_parCount] at hmarkov
  have h2m_pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have h2m_ne : (2 : ℚ) ^ m ≠ 0 := ne_of_gt h2m_pos
  have hbase : (2 : ℚ) ^ m + ((Finset.univ.filter (fun r : Fin m → Bool => A r = true)).card : ℚ) =
      (2 : ℚ) ^ m * (1 + p) := by
    dsimp only [p]
    field_simp [h2m_ne]
  rw [hbase, mul_pow] at hmarkov
  have hden_pos : (0 : ℚ) < (2 : ℚ) ^ u * ((2 : ℚ) ^ m) ^ (2 * u) := by positivity
  have hstep : (E.card : ℚ) / ((2 : ℚ) ^ m) ^ (2 * u) ≤ (1 + p) ^ (2 * u) / (2 : ℚ) ^ u := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (E.card : ℚ) * (2 : ℚ) ^ u ≤ ((2 : ℚ) ^ m) ^ (2 * u) * (1 + p) ^ (2 * u) := by
      linarith
    linarith
  calc
    (E.card : ℚ) / ((2 : ℚ) ^ m) ^ (2 * u) ≤ (1 + p) ^ (2 * u) / (2 : ℚ) ^ u := hstep
    _ = ((1 + p) ^ 2 / 2) ^ u := by
      rw [div_pow, pow_mul]

/-- Parallel majority-amplified `AMProtocol` running `2u` independent copies of `P` in parallel and
accepting when at least `u` copies accept. -/
def AMProtocol.parMajority {α : Type} {m k : Nat} (P : AMProtocol α m k) (u : Nat) :
    AMProtocol α (2 * u * m) (2 * u * k) where
  V x rFlat yFlat :=
    let rs := unflattenVec (t := 2 * u) (m := m) rFlat
    let ys := unflattenVec (t := 2 * u) (m := k) yFlat
    decide (u ≤ (Finset.univ.filter (fun i : Fin (2 * u) => P.V x (rs i) (ys i) = true)).card)

/-- Acceptance of `P.parMajority u` on flattened coins `rFlat` is equivalent to at least `u` of the
`2u` unpacked coin slices being accepted by `P`. -/
theorem AMProtocol.parMajority_accepts_iff {α : Type} {m k : Nat} (P : AMProtocol α m k)
    (u : Nat) (x : α) (rFlat : Fin (2 * u * m) → Bool) :
    (P.parMajority u).accepts x rFlat = true ↔
      u ≤ parCount (P.accepts x) (2 * u) (unflattenVec (t := 2 * u) (m := m) rFlat) := by
  classical
  unfold AMProtocol.accepts AMProtocol.parMajority parCount
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨yFlat, hy⟩
    refine le_trans hy (Finset.card_le_card ?_)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨unflattenVec (t := 2 * u) (m := k) yFlat i, hi⟩
  · intro hcnt
    let ys : Fin (2 * u) → (Fin k → Bool) := fun i =>
      if h : ∃ y : Fin k → Bool, P.V x (unflattenVec (t := 2 * u) (m := m) rFlat i) y = true
      then h.choose else fun _ => false
    refine ⟨flattenVec ys, ?_⟩
    rw [unflattenVec_flattenVec]
    have hEq :
        Finset.univ.filter (fun i : Fin (2 * u) =>
          P.V x (unflattenVec (t := 2 * u) (m := m) rFlat i) (ys i) = true) =
        Finset.univ.filter (fun i : Fin (2 * u) =>
          ∃ y : Fin k → Bool, P.V x (unflattenVec (t := 2 * u) (m := m) rFlat i) y = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ys]
      constructor
      · intro hv
        split_ifs at hv with h
        · exact h
        · exact ⟨fun _ => false, hv⟩
      · intro h
        simp only [h, ↓reduceDIte]
        exact h.choose_spec
    rw [hEq]
    exact hcnt

/-- Exact acceptance probability of `P.parMajority u` expressed over `Fin (2 * u) → (Fin m → Bool)`. -/
theorem AMProtocol.parMajority_acceptProb {α : Type} {m k : Nat} (P : AMProtocol α m k)
    (u : Nat) (x : α) :
    (P.parMajority u).acceptProb x =
      ((Finset.univ.filter (fun rs : Fin (2 * u) → (Fin m → Bool) =>
        u ≤ parCount (P.accepts x) (2 * u) rs)).card : ℚ) / ((2 : ℚ) ^ m) ^ (2 * u) := by
  unfold AMProtocol.acceptProb AMProtocol.acceptCount
  have hpow : (2 : ℚ) ^ (2 * u * m) = ((2 : ℚ) ^ m) ^ (2 * u) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hpow]
  congr 1
  norm_cast
  refine Finset.card_bij (fun rFlat _ => unflattenVec (t := 2 * u) (m := m) rFlat) ?_ ?_ ?_
  · intro rFlat hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact (P.parMajority_accepts_iff u x rFlat).mp hr
  · intro a _ b _ hab
    have := congrArg flattenVec hab
    simpa only [flattenVec_unflattenVec] using this
  · intro rs hrs
    refine ⟨flattenVec rs, ?_, unflattenVec_flattenVec rs⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs ⊢
    rw [P.parMajority_accepts_iff, unflattenVec_flattenVec]
    exact hrs

/-- Pointwise soundness bound for `P.parMajority u`: if `P.acceptProb x ≤ 1/3`, then
`(P.parMajority u).acceptProb x ≤ (8 / 9)^u`. -/
theorem AMProtocol.parMajority_sound_pointwise {α : Type} {m k : Nat} (P : AMProtocol α m k)
    (u : Nat) {x : α} (hs : P.acceptProb x ≤ 1 / 3) :
    (P.parMajority u).acceptProb x ≤ ((8 : ℚ) / 9) ^ u := by
  rw [P.parMajority_acceptProb u x]
  have htail := bernoulli_half_tail_le (P.accepts x) u
  dsimp only at htail
  refine le_trans htail ?_
  have hp : ((Finset.univ.filter (fun r : Fin m → Bool => P.accepts x r = true)).card : ℚ) /
      (2 : ℚ) ^ m ≤ 1 / 3 := hs
  have hp0 : (0 : ℚ) ≤ ((Finset.univ.filter (fun r : Fin m → Bool => P.accepts x r = true)).card : ℚ) /
      (2 : ℚ) ^ m := by positivity
  apply pow_le_pow_left₀ (by positivity)
  nlinarith

/-- Pointwise completeness bound for `P.parMajority u`: if `2/3 ≤ P.acceptProb x`, then
`1 - (8 / 9)^u ≤ (P.parMajority u).acceptProb x`. -/
theorem AMProtocol.parMajority_complete_pointwise {α : Type} {m k : Nat} (P : AMProtocol α m k)
    (u : Nat) {x : α} (hc : 2 / 3 ≤ P.acceptProb x) :
    1 - ((8 : ℚ) / 9) ^ u ≤ (P.parMajority u).acceptProb x := by
  rw [P.parMajority_acceptProb u x]
  let B : (Fin m → Bool) → Bool := fun r => !(P.accepts x r)
  have hcomp_card :
      (Finset.univ.filter (fun r : Fin m → Bool => B r = true)).card +
        (Finset.univ.filter (fun r : Fin m → Bool => P.accepts x r = true)).card = 2 ^ m := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun r : Fin m → Bool => B r = true))
        (Finset.univ.filter (fun r : Fin m → Bool => P.accepts x r = true)) := by
      rw [Finset.disjoint_filter]
      intro r _ hB hA
      simp [B, hA] at hB
    have hunion :
        Finset.univ.filter (fun r : Fin m → Bool => B r = true) ∪
        Finset.univ.filter (fun r : Fin m → Bool => P.accepts x r = true) = Finset.univ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B]
      cases P.accepts x r <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_fin_bool]
  have hB_prob :
      ((Finset.univ.filter (fun r : Fin m → Bool => B r = true)).card : ℚ) / (2 : ℚ) ^ m ≤ 1 / 3 := by
    have hcast : ((Finset.univ.filter (fun r : Fin m → Bool => B r = true)).card : ℚ) +
        (P.acceptCount x : ℚ) = (2 : ℚ) ^ m := by
      exact_mod_cast hcomp_card
    have h2m : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    unfold AMProtocol.acceptProb at hc
    rw [div_le_iff₀ h2m]
    rw [le_div_iff₀ h2m] at hc
    linarith
  have hB_tail :
      ((Finset.univ.filter (fun rs : Fin (2 * u) → (Fin m → Bool) =>
        u ≤ parCount B (2 * u) rs)).card : ℚ) / ((2 : ℚ) ^ m) ^ (2 * u) ≤ ((8 : ℚ) / 9) ^ u := by
    refine le_trans (bernoulli_half_tail_le B u) ?_
    apply pow_le_pow_left₀ (by positivity)
    have hB0 : (0 : ℚ) ≤
        ((Finset.univ.filter (fun r : Fin m → Bool => B r = true)).card : ℚ) / (2 : ℚ) ^ m := by
      positivity
    nlinarith
  have hsub :
      Finset.univ.filter (fun rs : Fin (2 * u) → (Fin m → Bool) => ¬ (u ≤ parCount (P.accepts x) (2 * u) rs)) ⊆
      Finset.univ.filter (fun rs : Fin (2 * u) → (Fin m → Bool) => u ≤ parCount B (2 * u) rs) := by
    intro rs hrs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs ⊢
    have hsum : parCount B (2 * u) rs + parCount (P.accepts x) (2 * u) rs = 2 * u := by
      unfold parCount
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin (2 * u) => B (rs i) = true))
          (Finset.univ.filter (fun i : Fin (2 * u) => P.accepts x (rs i) = true)) := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2
        simp [B, h2] at h1
      have hunion :
          Finset.univ.filter (fun i : Fin (2 * u) => B (rs i) = true) ∪
          Finset.univ.filter (fun i : Fin (2 * u) => P.accepts x (rs i) = true) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B]
        cases P.accepts x (rs i) <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have htot :
      (Finset.univ.filter (fun rs : Fin (2 * u) → (Fin m → Bool) =>
        u ≤ parCount (P.accepts x) (2 * u) rs)).card +
      (Finset.univ.filter (fun rs : Fin (2 * u) → (Fin m → Bool) =>
        ¬ (u ≤ parCount (P.accepts x) (2 * u) rs))).card = (2 ^ m) ^ (2 * u) := by
    rw [card_filter_add_card_filter_not, Fintype.card_fun, card_fin_bool, Fintype.card_fin]
  have hle_fail :
      ((Finset.univ.filter (fun rs : Fin (2 * u) → (Fin m → Bool) =>
        ¬ (u ≤ parCount (P.accepts x) (2 * u) rs))).card : ℚ) ≤
      ((Finset.univ.filter (fun rs : Fin (2 * u) → (Fin m → Bool) =>
        u ≤ parCount B (2 * u) rs)).card : ℚ) := by
    exact_mod_cast Finset.card_le_card hsub
  have htot_q :
      ((Finset.univ.filter (fun rs : Fin (2 * u) → (Fin m → Bool) =>
        u ≤ parCount (P.accepts x) (2 * u) rs)).card : ℚ) +
      ((Finset.univ.filter (fun rs : Fin (2 * u) → (Fin m → Bool) =>
        ¬ (u ≤ parCount (P.accepts x) (2 * u) rs))).card : ℚ) = ((2 : ℚ) ^ m) ^ (2 * u) := by
    exact_mod_cast htot
  have hden : (0 : ℚ) < ((2 : ℚ) ^ m) ^ (2 * u) := by positivity
  rw [le_div_iff₀ hden]
  rw [div_le_iff₀ hden] at hB_tail
  linarith

/-- Parallel majority amplification preserves perfect completeness (`acceptProb = 1`). -/
theorem AMProtocol.parMajority_perfect_pointwise {α : Type} {m k : Nat} (P : AMProtocol α m k)
    (u : Nat) {x : α} (hc : 1 ≤ P.acceptProb x) :
    1 ≤ (P.parMajority u).acceptProb x := by
  have hall : ∀ r : Fin m → Bool, P.accepts x r = true := by
    intro r
    by_contra hr
    have hlt : P.acceptCount x < 2 ^ m := by
      unfold AMProtocol.acceptCount
      have hss : Finset.univ.filter (fun r' : Fin m → Bool => P.accepts x r' = true) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => ?_⟩
        have hmem : r ∈ Finset.univ.filter (fun r' : Fin m → Bool => P.accepts x r' = true) := by
          rw [heq]; exact Finset.mem_univ r
        exact hr (Finset.mem_filter.mp hmem).2
      calc
        (Finset.univ.filter (fun r' : Fin m → Bool => P.accepts x r' = true)).card
            < (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_lt_card hss
        _ = 2 ^ m := by rw [Finset.card_univ, card_fin_bool]
    unfold AMProtocol.acceptProb at hc
    have h2m : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [le_div_iff₀ h2m, one_mul] at hc
    have hlt_q : (P.acceptCount x : ℚ) < (2 : ℚ) ^ m := by exact_mod_cast hlt
    linarith
  rw [P.parMajority_acceptProb u x]
  have heq :
      Finset.univ.filter (fun rs : Fin (2 * u) → (Fin m → Bool) =>
        u ≤ parCount (P.accepts x) (2 * u) rs) = Finset.univ := by
    ext rs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, parCount, hall, Finset.filter_true,
      Finset.card_univ, Fintype.card_fin, iff_true]
    omega
  rw [heq, Finset.card_univ, Fintype.card_fun, card_fin_bool, Fintype.card_fin]
  have hden : (0 : ℚ) < ((2 : ℚ) ^ m) ^ (2 * u) := by positivity
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_self (ne_of_gt hden)]

/-- **BHZ (1987) Exponential Parallel Majority Amplification:**
Running `12q` (`2 * (6 * q)`) independent copies of an `AMProtocol` in parallel with threshold `6q`
reduces both completeness and soundness error from `(2/3, 1/3)` to `≤ (1/2)^q` while preserving the
two-round `AM` structure. -/
theorem bhz87_am_exponential_amplification {α : Type} {m k : Nat} (P : AMProtocol α m k)
    {L : α → Prop} (hP : P.Decides L) (q : Nat) :
    (P.parMajority (6 * q)).HasGap L (1 - (1 / 2 : ℚ) ^ q) ((1 / 2 : ℚ) ^ q) := by
  have hpow : ((8 : ℚ) / 9) ^ (6 * q) ≤ (1 / 2 : ℚ) ^ q := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) eight_ninths_pow_six_le_half q
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have h1 := P.parMajority_complete_pointwise (6 * q) ((hP x).1 hx)
    linarith
  · exact le_trans (P.parMajority_sound_pointwise (6 * q) ((hP x).2 hx)) hpow

/-! ## Section 4: BHZ / Zachos–Fürer Quantifier-Swapping Lemma (`∃ · AM ⊆ AM`, `MA ⊆ AM`) -/

/-- Quantifier-swapped `AMProtocol`: amplifies an `AM` family indexed by `w ∈ {0, 1}^{wLen}` with
parameter `q = wLen + 2` and moves `w` into Merlin's reply after Arthur's amplified coins. -/
def AMProtocol.existsSwap {α : Type} {wLen m k : Nat}
    (P : AMProtocol (α × (Fin wLen → Bool)) m k) :
    AMProtocol α (2 * (6 * (wLen + 2)) * m) (wLen + 2 * (6 * (wLen + 2)) * k) where
  V x r wy :=
    (P.parMajority (6 * (wLen + 2))).V (x, splitLeft wy) r (splitRight wy)

/-- Pointwise completeness for `AMProtocol.existsSwap`: if some `w` has `P.acceptProb (x, w) ≥ 2/3`,
then `P.existsSwap.acceptProb x ≥ 3/4`. -/
theorem AMProtocol.existsSwap_complete_pointwise {α : Type} {wLen m k : Nat}
    (P : AMProtocol (α × (Fin wLen → Bool)) m k) {x : α}
    (h : ∃ w : Fin wLen → Bool, 2 / 3 ≤ P.acceptProb (x, w)) :
    (3 : ℚ) / 4 ≤ P.existsSwap.acceptProb x := by
  rcases h with ⟨w₀, hw₀⟩
  set u := 6 * (wLen + 2)
  have hsub :
      Finset.univ.filter (fun r : Fin (2 * u * m) → Bool =>
        (P.parMajority u).accepts (x, w₀) r = true) ⊆
      Finset.univ.filter (fun r : Fin (2 * u * m) → Bool =>
        P.existsSwap.accepts x r = true) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AMProtocol.accepts,
      decide_eq_true_eq] at hr ⊢
    rcases hr with ⟨y, hy⟩
    refine ⟨joinVec w₀ y, ?_⟩
    simpa [AMProtocol.existsSwap] using hy
  have hle : (P.parMajority u).acceptProb (x, w₀) ≤ P.existsSwap.acceptProb x := by
    unfold AMProtocol.acceptProb AMProtocol.acceptCount
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  have hamp := P.parMajority_complete_pointwise u hw₀
  have hpow : ((8 : ℚ) / 9) ^ u ≤ (1 / 2 : ℚ) ^ (wLen + 2) := by
    dsimp only [u]
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) eight_ninths_pow_six_le_half (wLen + 2)
  have hq : (1 / 2 : ℚ) ^ (wLen + 2) ≤ (1 : ℚ) / 4 := by
    calc
      (1 / 2 : ℚ) ^ (wLen + 2) = (1 / 2 : ℚ) ^ wLen * (1 / 2 : ℚ) ^ 2 := by rw [pow_add]
      _ ≤ 1 * (1 / 2 : ℚ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_one₀ (by positivity) (by norm_num)
      _ = 1 / 4 := by norm_num
  linarith

/-- Pointwise soundness for `AMProtocol.existsSwap`: if every `w` has `P.acceptProb (x, w) ≤ 1/3`,
then `P.existsSwap.acceptProb x ≤ 1/4`. -/
theorem AMProtocol.existsSwap_sound_pointwise {α : Type} {wLen m k : Nat}
    (P : AMProtocol (α × (Fin wLen → Bool)) m k) {x : α}
    (h : ∀ w : Fin wLen → Bool, P.acceptProb (x, w) ≤ 1 / 3) :
    P.existsSwap.acceptProb x ≤ (1 : ℚ) / 4 := by
  set u := 6 * (wLen + 2)
  have hsub :
      Finset.univ.filter (fun r : Fin (2 * u * m) → Bool =>
        P.existsSwap.accepts x r = true) ⊆
      Finset.univ.biUnion (fun w : Fin wLen → Bool =>
        Finset.univ.filter (fun r : Fin (2 * u * m) → Bool =>
          (P.parMajority u).accepts (x, w) r = true)) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AMProtocol.accepts,
      decide_eq_true_eq, Finset.mem_biUnion] at hr ⊢
    rcases hr with ⟨wy, hwy⟩
    exact ⟨splitLeft wy, splitRight wy, hwy⟩
  have hcard : P.existsSwap.acceptCount x ≤
      ∑ w : Fin wLen → Bool, (P.parMajority u).acceptCount (x, w) := by
    unfold AMProtocol.acceptCount
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hden : (0 : ℚ) < (2 : ℚ) ^ (2 * u * m) := by positivity
  have hprob : P.existsSwap.acceptProb x ≤
      ∑ w : Fin wLen → Bool, (P.parMajority u).acceptProb (x, w) := by
    unfold AMProtocol.acceptProb
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hden)
  have hpow : ((8 : ℚ) / 9) ^ u ≤ (1 / 2 : ℚ) ^ (wLen + 2) := by
    dsimp only [u]
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) eight_ninths_pow_six_le_half (wLen + 2)
  have hsum_le :
      ∑ w : Fin wLen → Bool, (P.parMajority u).acceptProb (x, w) ≤
        (2 : ℚ) ^ wLen * ((1 / 2 : ℚ) ^ (wLen + 2)) := by
    calc
      ∑ w : Fin wLen → Bool, (P.parMajority u).acceptProb (x, w)
          ≤ ∑ _w : Fin wLen → Bool, (1 / 2 : ℚ) ^ (wLen + 2) := by
            apply Finset.sum_le_sum
            intro w _
            exact le_trans (P.parMajority_sound_pointwise u (h w)) hpow
      _ = (2 : ℚ) ^ wLen * (1 / 2 : ℚ) ^ (wLen + 2) := by
            rw [Finset.sum_const, Finset.card_univ, card_fin_bool, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat]
  have hcalc : (2 : ℚ) ^ wLen * (1 / 2 : ℚ) ^ (wLen + 2) = 1 / 4 := by
    rw [pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  linarith

/-- **BHZ / Zachos–Fürer Quantifier-Swapping Lemma (`∃ · AM ⊆ AM`):**
If `P` decides `R (x, w)` in `AM`, then `P.existsSwap` decides `∃ w, R (x, w)` in `AM` with
amplified gap `(3/4, 1/4)` (hence standard `(2/3, 1/3)`). -/
theorem bhz87_exists_am_subseteq_am {α : Type} {wLen m k : Nat}
    (P : AMProtocol (α × (Fin wLen → Bool)) m k) {R : α × (Fin wLen → Bool) → Prop}
    (hP : P.Decides R) :
    P.existsSwap.HasGap (fun x => ∃ w : Fin wLen → Bool, R (x, w)) (3 / 4) (1 / 4) := by
  intro x
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    exact P.existsSwap_complete_pointwise ⟨w, (hP (x, w)).1 hw⟩
  · intro hno
    refine P.existsSwap_sound_pointwise (fun w => (hP (x, w)).2 ?_)
    intro hw
    exact hno ⟨w, hw⟩

/-- Standard `(2/3, 1/3)` corollary of `bhz87_exists_am_subseteq_am`. -/
theorem bhz87_exists_am_decides {α : Type} {wLen m k : Nat}
    (P : AMProtocol (α × (Fin wLen → Bool)) m k) {R : α × (Fin wLen → Bool) → Prop}
    (hP : P.Decides R) :
    P.existsSwap.Decides (fun x => ∃ w : Fin wLen → Bool, R (x, w)) :=
  (bhz87_exists_am_subseteq_am P hP).mono (by norm_num) (by norm_num)

/-- Convert an `MAProtocol` into a silent-Merlin `AMProtocol` indexed by the `MA` proof `w`. -/
def MAProtocol.toIndexedAM {α : Type} {k m : Nat} (P : MAProtocol α k m) :
    AMProtocol (α × (Fin k → Bool)) m 0 where
  V xw r _ := P.V xw.1 xw.2 r

/-- For a silent-Merlin protocol `P.toIndexedAM`, acceptance probability equals `P.witnessProb`. -/
theorem MAProtocol.toIndexedAM_acceptProb {α : Type} {k m : Nat} (P : MAProtocol α k m)
    (x : α) (w : Fin k → Bool) :
    P.toIndexedAM.acceptProb (x, w) = P.witnessProb x w := by
  unfold AMProtocol.acceptProb AMProtocol.acceptCount AMProtocol.accepts MAProtocol.witnessProb
    MAProtocol.toIndexedAM
  congr 1
  norm_cast
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

/-- **Inclusion `MA ⊆ AM` (`bhz87_ma_subseteq_am`):**
Every `MAProtocol` deciding `L` converts unconditionally into an `AMProtocol` deciding `L` with
gap `(3/4, 1/4)` (hence `(2/3, 1/3)`). -/
theorem bhz87_ma_subseteq_am {α : Type} {k m : Nat} (P : MAProtocol α k m) {L : α → Prop}
    (hP : P.Decides L) :
    P.toIndexedAM.existsSwap.Decides L := by
  have hgap : P.toIndexedAM.existsSwap.HasGap L (3 / 4) (1 / 4) := by
    intro x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases (hP x).1 hx with ⟨w, hw⟩
      exact P.toIndexedAM.existsSwap_complete_pointwise ⟨w, by rwa [P.toIndexedAM_acceptProb]⟩
    · refine P.toIndexedAM.existsSwap_sound_pointwise (fun w => ?_)
      rw [P.toIndexedAM_acceptProb]
      exact (hP x).2 hx w
  exact hgap.mono (by norm_num) (by norm_num)

/-! ## Section 5: Reverse Lautemann–Sipser Inclusion (`AM ⊆ Π₂`) -/

/-- A finite-domain `Π₂` (`∀ u ∃ v`) predicate on input type `α`. -/
structure Pi2Pred (α : Type) (uLen vLen : Nat) where
  -- Deterministic polynomial-time checkable relation `V x u v`.
  V : α → (Fin uLen → Bool) → (Fin vLen → Bool) → Bool

/-- Semantics of a `Pi2Pred`: `∀ u, ∃ v, V x u v = true`. -/
def Pi2Pred.Holds {α : Type} {uLen vLen : Nat} (P : Pi2Pred α uLen vLen) (x : α) : Prop :=
  ∀ u : Fin uLen → Bool, ∃ v : Fin vLen → Bool, P.V x u v = true

/-- Number of amplified coins `M = 12 * (m + 12) * m` used in the reverse-Lautemann translation. -/
abbrev revLautCoins (m : Nat) : Nat := 2 * (6 * (m + 12)) * m

/-- Number of amplified witness bits `K = 12 * (m + 12) * k` used in reverse Lautemann. -/
abbrev revLautWit (m k : Nat) : Nat := 2 * (6 * (m + 12)) * k

/-- Number of shift vectors `s = M + 1` used in the reverse-Lautemann translation. -/
abbrev revLautShifts (m : Nat) : Nat := revLautCoins m + 1

/-- Reverse Lautemann–Sipser translation of an `AMProtocol α m k` into a `Pi2Pred`:
`∀ (s₁,…,sₛ) ∃ (r, y₁,…,yₛ), ∧ᵢ V_amp x (r ⊕ sᵢ) yᵢ`. -/
def AMProtocol.toPi2 {α : Type} {m k : Nat} (P : AMProtocol α m k) :
    Pi2Pred α (revLautShifts m * revLautCoins m)
      (revLautCoins m + revLautShifts m * revLautWit m k) where
  V x sFlat rvFlat :=
    let s := revLautShifts m
    let M := revLautCoins m
    let K := revLautWit m k
    let shifts := unflattenVec (t := s) (m := M) sFlat
    let r := splitLeft (a := M) (b := s * K) rvFlat
    let ys := unflattenVec (t := s) (m := K) (splitRight (a := M) (b := s * K) rvFlat)
    decide (∀ i : Fin s, (P.parMajority (6 * (m + 12))).V x (xorVec r (shifts i)) (ys i) = true)

/-- **Reverse Lautemann–Sipser Inclusion (`AM ⊆ Π₂`, `bhz87_am_subseteq_pi2`):**
If `P : AMProtocol α m k` decides `L`, then `P.toPi2` decides `L` exactly via
`∀ (s₁,…,sₛ) ∃ (r, y₁,…,yₛ), ∧ᵢ V_amp x (r ⊕ sᵢ) yᵢ`. -/
theorem bhz87_am_subseteq_pi2 {α : Type} {m k : Nat} (P : AMProtocol α m k) {L : α → Prop}
    (hP : P.Decides L) (x : α) :
    L x ↔ P.toPi2.Holds x := by
  classical
  set q := m + 12
  set u := 6 * q
  set M := 2 * u * m
  set K := 2 * u * k
  set s := M + 1
  set Pamp := P.parMajority u
  have hamp := bhz87_am_exponential_amplification P hP q
  have hs_lt_pow : s < 2 ^ q := by
    have h12 : 12 * q ^ 2 < 2 ^ q := twelve_mul_sq_lt_two_pow q (by omega)
    have hM_le : s ≤ 12 * q ^ 2 := by
      dsimp only [s, M, u, q]
      nlinarith
    omega
  constructor
  · -- Completeness: `L x → ∀ shifts, ∃ r, ∀ i, Pamp.accepts x (r ⊕ shifts i) = true`.
    intro hLx sFlat
    let shifts := unflattenVec (t := s) (m := M) sFlat
    have hc : 1 - (1 / 2 : ℚ) ^ q ≤ Pamp.acceptProb x := (hamp x).1 hLx
    let Bad := Finset.univ.filter (fun r : Fin M → Bool => Pamp.accepts x r = false)
    have hBad_card : 2 ^ q * Bad.card ≤ 2 ^ M := by
      have htot : Pamp.acceptCount x + Bad.card = 2 ^ M := by
        unfold AMProtocol.acceptCount
        have hdisj : Disjoint
            (Finset.univ.filter (fun r : Fin M → Bool => Pamp.accepts x r = true)) Bad := by
          rw [Finset.disjoint_filter]
          intro r _ h1 h2
          simp [h1] at h2
        have hunion :
            Finset.univ.filter (fun r : Fin M → Bool => Pamp.accepts x r = true) ∪ Bad = Finset.univ := by
          ext r
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Bad]
          cases Pamp.accepts x r <;> simp
        calc
          (Finset.univ.filter (fun r : Fin M → Bool => Pamp.accepts x r = true)).card + Bad.card
              = (Finset.univ.filter (fun r : Fin M → Bool => Pamp.accepts x r = true) ∪ Bad).card :=
                (Finset.card_union_of_disjoint hdisj).symm
          _ = 2 ^ M := by rw [hunion, Finset.card_univ, card_fin_bool]
      have h2M : (0 : ℚ) < (2 : ℚ) ^ M := by positivity
      have h2q : (0 : ℚ) < (2 : ℚ) ^ q := by positivity
      have hc' : 1 - (1 / 2 : ℚ) ^ q ≤ (Pamp.acceptCount x : ℚ) / (2 : ℚ) ^ M := hc
      rw [le_div_iff₀ h2M] at hc'
      have htot_q : (Pamp.acceptCount x : ℚ) + (Bad.card : ℚ) = (2 : ℚ) ^ M := by
        exact_mod_cast htot
      have hbad_q : (Bad.card : ℚ) ≤ (1 / 2 : ℚ) ^ q * (2 : ℚ) ^ M := by linarith
      have hmul_q : (2 : ℚ) ^ q * (Bad.card : ℚ) ≤ (2 : ℚ) ^ M := by
        have hinv : (2 : ℚ) ^ q * ((1 / 2 : ℚ) ^ q * (2 : ℚ) ^ M) = (2 : ℚ) ^ M := by
          rw [← mul_assoc, ← mul_pow]
          norm_num
        calc
          (2 : ℚ) ^ q * (Bad.card : ℚ) ≤ (2 : ℚ) ^ q * ((1 / 2 : ℚ) ^ q * (2 : ℚ) ^ M) :=
            mul_le_mul_of_nonneg_left hbad_q (le_of_lt h2q)
          _ = (2 : ℚ) ^ M := hinv
      exact_mod_cast hmul_q
    let BadUnion := Finset.univ.biUnion (fun i : Fin s =>
      Finset.univ.filter (fun r : Fin M → Bool => Pamp.accepts x (xorVec r (shifts i)) = false))
    have hshift_card : ∀ i : Fin s,
        (Finset.univ.filter (fun r : Fin M → Bool => Pamp.accepts x (xorVec r (shifts i)) = false)).card =
          Bad.card := by
      intro i
      refine Finset.card_bij (fun r _ => xorVec r (shifts i)) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad] at hr ⊢
        exact hr
      · intro a _ b _ hab
        exact (xorVec_bijective (shifts i)).1 hab
      · intro r' hr'
        refine ⟨xorVec r' (shifts i), ?_, xorVec_xorVec_right r' (shifts i)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad] at hr' ⊢
        rw [xorVec_xorVec_right]
        exact hr'
    have hUnion_lt : BadUnion.card < 2 ^ M := by
      have hle : BadUnion.card ≤ s * Bad.card := by
        calc
          BadUnion.card ≤ ∑ i : Fin s,
              (Finset.univ.filter (fun r : Fin M → Bool =>
                Pamp.accepts x (xorVec r (shifts i)) = false)).card := Finset.card_biUnion_le
          _ = ∑ _i : Fin s, Bad.card := by
              apply Finset.sum_congr rfl
              intro i _
              exact hshift_card i
          _ = s * Bad.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hmul : 2 ^ q * BadUnion.card < 2 ^ q * 2 ^ M := by
        calc
          2 ^ q * BadUnion.card ≤ 2 ^ q * (s * Bad.card) := Nat.mul_le_mul_left _ hle
          _ = s * (2 ^ q * Bad.card) := by ring
          _ ≤ s * 2 ^ M := Nat.mul_le_mul_left s hBad_card
          _ < 2 ^ q * 2 ^ M := Nat.mul_lt_mul_of_pos_right hs_lt_pow (Nat.two_pow_pos M)
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hexists_r : ∃ r : Fin M → Bool, r ∉ BadUnion := by
      by_contra hall
      push Not at hall
      have heq : BadUnion = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [heq, Finset.card_univ, card_fin_bool] at hUnion_lt
      exact Nat.lt_irrefl _ hUnion_lt
    rcases hexists_r with ⟨r, hr⟩
    have hacc : ∀ i : Fin s, ∃ y : Fin K → Bool, Pamp.V x (xorVec r (shifts i)) y = true := by
      intro i
      have hnot_bad : Pamp.accepts x (xorVec r (shifts i)) ≠ false := by
        intro hfalse
        apply hr
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, hfalse⟩⟩
      have htrue : Pamp.accepts x (xorVec r (shifts i)) = true := by
        cases hval : Pamp.accepts x (xorVec r (shifts i))
        · exact absurd hval hnot_bad
        · rfl
      unfold AMProtocol.accepts at htrue
      exact decide_eq_true_eq.mp htrue
    let ys : Fin s → (Fin K → Bool) := fun i => (hacc i).choose
    refine ⟨joinVec r (flattenVec ys), ?_⟩
    simp only [AMProtocol.toPi2, splitLeft_joinVec, splitRight_joinVec, unflattenVec_flattenVec,
      decide_eq_true_eq]
    intro i
    exact (hacc i).choose_spec
  · -- Soundness: contrapositive `¬ L x → ¬ P.toPi2.Holds x`.
    intro hHolds
    by_contra hnotL
    have hsnd : Pamp.acceptProb x ≤ (1 / 2 : ℚ) ^ q := (hamp x).2 hnotL
    have hq4 : (1 / 2 : ℚ) ^ q ≤ 1 / 4 := by
      have hq2 : 2 ≤ q := by omega
      calc
        (1 / 2 : ℚ) ^ q ≤ (1 / 2 : ℚ) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hq2
        _ = 1 / 4 := by norm_num
    have hs4 : Pamp.acceptProb x ≤ 1 / 4 := le_trans hsnd hq4
    let A := Finset.univ.filter (fun r : Fin M → Bool => Pamp.accepts x r = true)
    have h4A : 4 * A.card ≤ 2 ^ M := by
      have h2M : (0 : ℚ) < (2 : ℚ) ^ M := by positivity
      have hs4' : (A.card : ℚ) / (2 : ℚ) ^ M ≤ 1 / 4 := hs4
      rw [div_le_iff₀ h2M] at hs4'
      have h4q : (4 : ℚ) * (A.card : ℚ) ≤ (2 : ℚ) ^ M := by linarith
      exact_mod_cast h4q
    let BadShifts := Finset.univ.biUnion (fun r : Fin M → Bool =>
      Finset.univ.filter (fun shifts : Fin s → (Fin M → Bool) =>
        ∀ i : Fin s, xorVec r (shifts i) ∈ A))
    have hfiber : ∀ r : Fin M → Bool,
        (Finset.univ.filter (fun shifts : Fin s → (Fin M → Bool) =>
          ∀ i : Fin s, xorVec r (shifts i) ∈ A)).card = A.card ^ s := by
      intro r
      have hcard_fun : (Fintype.piFinset (fun _ : Fin s => A)).card = A.card ^ s := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← hcard_fun]
      refine Finset.card_bij (fun shifts _ i => xorVec r (shifts i)) ?_ ?_ ?_
      · intro shifts hsh
        rw [Fintype.mem_piFinset]
        exact (Finset.mem_filter.mp hsh).2
      · intro a _ b _ hab
        funext i
        have hi := congrFun hab i
        rw [xorVec_comm r (a i), xorVec_comm r (b i)] at hi
        exact (xorVec_bijective r).1 hi
      · intro vec hvec
        rw [Fintype.mem_piFinset] at hvec
        refine ⟨fun i => xorVec r (vec i), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro i
          rw [xorVec_xorVec_left]
          exact hvec i
        · funext i
          rw [xorVec_xorVec_left]
    have hBadShifts_le : BadShifts.card ≤ 2 ^ M * A.card ^ s := by
      calc
        BadShifts.card ≤ ∑ r : Fin M → Bool,
            (Finset.univ.filter (fun shifts : Fin s → (Fin M → Bool) =>
              ∀ i : Fin s, xorVec r (shifts i) ∈ A)).card := Finset.card_biUnion_le
        _ = ∑ _r : Fin M → Bool, A.card ^ s := by
            apply Finset.sum_congr rfl
            intro r _
            exact hfiber r
        _ = 2 ^ M * A.card ^ s := by
            rw [Finset.sum_const, Finset.card_univ, card_fin_bool, smul_eq_mul]
    have h4s_gt : 2 ^ M < 4 ^ s := by
      have h4pow : 4 ^ s = 2 ^ (2 * s) := by
        have h4 : (4 : Nat) = 2 ^ 2 := by decide
        rw [h4, ← pow_mul]
      rw [h4pow]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by dsimp only [s]; omega)
    have hBadShifts_lt : BadShifts.card < (2 ^ M) ^ s := by
      have hmul : 4 ^ s * BadShifts.card < 4 ^ s * (2 ^ M) ^ s := by
        calc
          4 ^ s * BadShifts.card ≤ 4 ^ s * (2 ^ M * A.card ^ s) := Nat.mul_le_mul_left _ hBadShifts_le
          _ = 2 ^ M * (4 * A.card) ^ s := by rw [mul_pow]; ring
          _ ≤ 2 ^ M * (2 ^ M) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4A s)
          _ < 4 ^ s * (2 ^ M) ^ s := Nat.mul_lt_mul_of_pos_right h4s_gt (pow_pos (Nat.two_pow_pos M) s)
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hexists_shift : ∃ shifts : Fin s → (Fin M → Bool), shifts ∉ BadShifts := by
      by_contra hall
      push Not at hall
      have heq : BadShifts = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [heq, Finset.card_univ, Fintype.card_fun, card_fin_bool, Fintype.card_fin] at hBadShifts_lt
      exact Nat.lt_irrefl _ hBadShifts_lt
    rcases hexists_shift with ⟨shifts, hsh⟩
    rcases hHolds (flattenVec shifts) with ⟨rvFlat, hrv⟩
    simp only [AMProtocol.toPi2, unflattenVec_flattenVec, decide_eq_true_eq] at hrv
    apply hsh
    refine Finset.mem_biUnion.mpr ⟨splitLeft (a := M) (b := s * K) rvFlat, Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, AMProtocol.accepts, decide_eq_true_eq]
    intro i
    exact ⟨unflattenVec (t := s) (m := K) (splitRight (a := M) (b := s * K) rvFlat) i, hrv i⟩

/-! ## Section 6: Multi-Round `AM[d]` Protocols and Constant-Round Collapse (`AM[d] = AM`) -/

/-- A `d`-exchange Arthur–Merlin protocol (`A₁ M₁ ⋯ A_d M_d`, i.e., `2d` messages) on input type `α`:
in each exchange `i : Fin d`, Arthur sends `m` uniform random bits and Merlin replies with `k` bits. -/
structure AMRoundProtocol (α : Type) (d m k : Nat) where
  -- Deterministic verifier evaluating the full `d`-exchange transcript.
  V : α → (Fin d → (Fin m → Bool)) → (Fin d → (Fin k → Bool)) → Bool

/-- Exact Bellman optimal prover acceptance probability for a `d`-exchange public-coin game `f`.
At each exchange Arthur averages uniformly over `Fin m → Bool` and Merlin maximizes over `Fin k → Bool`. -/
def bellmanAMProb (m k : Nat) :
    (d : Nat) → ((Fin d → (Fin m → Bool)) → (Fin d → (Fin k → Bool)) → Bool) → ℚ
  | 0, f => if f Fin.elim0 Fin.elim0 = true then 1 else 0
  | d + 1, f =>
      (∑ r : Fin m → Bool,
        Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y : Fin k → Bool =>
          bellmanAMProb m k d (fun rs ys => f (Fin.cons r rs) (Fin.cons y ys)))) / (2 : ℚ) ^ m

/-- Exact optimal acceptance probability of a `d`-exchange `AMRoundProtocol` on input `x`. -/
def AMRoundProtocol.optProb {α : Type} {d m k : Nat} (P : AMRoundProtocol α d m k) (x : α) : ℚ :=
  bellmanAMProb m k d (P.V x)

/-- `AMRoundProtocol` decision semantics with completeness `c` and soundness `s`. -/
def AMRoundProtocol.HasGap {α : Type} {d m k : Nat} (P : AMRoundProtocol α d m k) (L : α → Prop)
    (c s : ℚ) : Prop :=
  ∀ x : α, (L x → c ≤ P.optProb x) ∧ (¬ L x → P.optProb x ≤ s)

/-- Standard `(2/3, 1/3)` decision semantics for a `d`-exchange `AMRoundProtocol`. -/
def AMRoundProtocol.Decides {α : Type} {d m k : Nat} (P : AMRoundProtocol α d m k)
    (L : α → Prop) : Prop :=
  P.HasGap L (2 / 3) (1 / 3)

/-- `bellmanAMProb` is always non-negative. -/
theorem bellmanAMProb_nonneg (m k : Nat) :
    ∀ (d : Nat) (f : (Fin d → (Fin m → Bool)) → (Fin d → (Fin k → Bool)) → Bool),
      0 ≤ bellmanAMProb m k d f
  | 0, f => by
      unfold bellmanAMProb
      split_ifs <;> norm_num
  | d + 1, f => by
      unfold bellmanAMProb
      apply div_nonneg _ (by positivity)
      apply Finset.sum_nonneg
      intro r _
      exact le_trans (bellmanAMProb_nonneg m k d _)
        (Finset.le_sup' (f := fun y : Fin k → Bool =>
          bellmanAMProb m k d (fun rs ys => f (Fin.cons r rs) (Fin.cons y ys)))
          (Finset.mem_univ (fun _ => false)))

/-- `bellmanAMProb` is always at most `1`. -/
theorem bellmanAMProb_le_one (m k : Nat) :
    ∀ (d : Nat) (f : (Fin d → (Fin m → Bool)) → (Fin d → (Fin k → Bool)) → Bool),
      bellmanAMProb m k d f ≤ 1
  | 0, f => by
      unfold bellmanAMProb
      split_ifs <;> norm_num
  | d + 1, f => by
      unfold bellmanAMProb
      rw [div_le_one (by positivity)]
      calc
        ∑ r : Fin m → Bool,
            Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y : Fin k → Bool =>
              bellmanAMProb m k d (fun rs ys => f (Fin.cons r rs) (Fin.cons y ys)))
            ≤ ∑ _r : Fin m → Bool, (1 : ℚ) := by
              apply Finset.sum_le_sum
              intro r _
              apply Finset.sup'_le
              intro y _
              exact bellmanAMProb_le_one m k d _
        _ = (2 : ℚ) ^ m := by
              rw [Finset.sum_const, Finset.card_univ, card_fin_bool, nsmul_eq_mul, mul_one,
                Nat.cast_pow, Nat.cast_ofNat]

/-- Monotonicity of `bellmanAMProb` in the verifier predicate. -/
theorem bellmanAMProb_mono (m k : Nat) :
    ∀ (d : Nat) {f g : (Fin d → (Fin m → Bool)) → (Fin d → (Fin k → Bool)) → Bool},
      (∀ rs ys, f rs ys = true → g rs ys = true) →
      bellmanAMProb m k d f ≤ bellmanAMProb m k d g
  | 0, f, g, hfg => by
      unfold bellmanAMProb
      split_ifs with hf hg
      · exact le_rfl
      · exact absurd (hfg Fin.elim0 Fin.elim0 hf) hg
      · norm_num
      · exact le_rfl
  | d + 1, f, g, hfg => by
      unfold bellmanAMProb
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sup'_le
      intro y _
      refine le_trans (bellmanAMProb_mono m k d (fun rs ys h => hfg _ _ h)) ?_
      exact Finset.le_sup' (f := fun y' : Fin k → Bool =>
        bellmanAMProb m k d (fun rs ys => g (Fin.cons r rs) (Fin.cons y' ys))) (Finset.mem_univ y)

/-- A 1-exchange `AMRoundProtocol` has the exact same acceptance probability as its corresponding
two-message `AMProtocol`. -/
def AMRoundProtocol.toAM {α : Type} {m k : Nat} (P : AMRoundProtocol α 1 m k) :
    AMProtocol α m k where
  V x r y := P.V x (fun _ => r) (fun _ => y)

/-- Exact identity `P.toAM.acceptProb x = P.optProb x` for 1-exchange protocols. -/
theorem AMRoundProtocol.toAM_acceptProb {α : Type} {m k : Nat} (P : AMRoundProtocol α 1 m k)
    (x : α) :
    P.toAM.acceptProb x = P.optProb x := by
  unfold AMProtocol.acceptProb AMProtocol.acceptCount AMRoundProtocol.optProb bellmanAMProb
  congr 1
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro r _
  have hcons : ∀ (y : Fin k → Bool),
      P.V x (Fin.cons r Fin.elim0) (Fin.cons y Fin.elim0) = P.toAM.V x r y := by
    intro y
    congr 1 <;> (funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl)
  by_cases hex : ∃ y : Fin k → Bool, P.toAM.V x r y = true
  · have hacc : P.toAM.accepts x r = true := by
      simpa [AMProtocol.accepts, decide_eq_true_eq] using hex
    simp only [hacc, ↓reduceIte]
    apply le_antisymm
    · rcases hex with ⟨y₀, hy₀⟩
      have hval : bellmanAMProb m k 0
          (fun rs ys => P.V x (Fin.cons r rs) (Fin.cons y₀ ys)) = 1 := by
        change (if P.V x (Fin.cons r Fin.elim0) (Fin.cons y₀ Fin.elim0) = true then (1 : ℚ) else 0) = 1
        rw [hcons y₀, hy₀]
        rfl
      rw [← hval]
      exact Finset.le_sup' (f := fun y : Fin k → Bool =>
        bellmanAMProb m k 0 (fun rs ys => P.V x (Fin.cons r rs) (Fin.cons y ys))) (Finset.mem_univ y₀)
    · apply Finset.sup'_le
      intro y _
      unfold bellmanAMProb
      split_ifs <;> norm_num
  · have hacc : ¬ P.toAM.accepts x r = true := by
      simpa [AMProtocol.accepts, decide_eq_true_eq] using hex
    simp only [hacc]
    apply le_antisymm
    · exact le_trans (bellmanAMProb_nonneg m k 0 _)
        (Finset.le_sup' (f := fun y : Fin k → Bool =>
          bellmanAMProb m k 0 (fun rs ys => P.V x (Fin.cons r rs) (Fin.cons y ys)))
          (Finset.mem_univ (fun _ => false)))
    · apply Finset.sup'_le
      intro y _
      change (if P.V x (Fin.cons r Fin.elim0) (Fin.cons y Fin.elim0) = true then (1 : ℚ) else 0) ≤ 0
      rw [hcons y]
      have hne : P.toAM.V x r y ≠ true := fun hy => hex ⟨y, hy⟩
      simp [hne]

/-- Bellman optimal exponential-moment functional for `t` parallel `d`-exchange games played
simultaneously against an arbitrary adaptive Merlin strategy. -/
def bellmanParExpMoment (t m k : Nat) :
    (d : Nat) →
    (Fin t → (Fin d → (Fin m → Bool)) → (Fin d → (Fin k → Bool)) → Bool) → ℚ
  | 0, fs => ∏ i : Fin t, (if fs i Fin.elim0 Fin.elim0 = true then (2 : ℚ) else 1)
  | d + 1, fs =>
      (∑ rs : Fin t → (Fin m → Bool),
        Finset.univ.sup' ⟨fun _ _ => false, Finset.mem_univ _⟩
          (fun ys : Fin t → (Fin k → Bool) =>
            bellmanParExpMoment t m k d
              (fun i rs' ys' => fs i (Fin.cons (rs i) rs') (Fin.cons (ys i) ys')))) /
        ((2 : ℚ) ^ m) ^ t

/-- Step equation for `bellmanAMProb`. -/
theorem bellmanAMProb_succ (m k d : Nat)
    (f : (Fin (d + 1) → (Fin m → Bool)) → (Fin (d + 1) → (Fin k → Bool)) → Bool) :
    bellmanAMProb m k (d + 1) f =
      (∑ r : Fin m → Bool,
        Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y : Fin k → Bool =>
          bellmanAMProb m k d (fun rs ys => f (Fin.cons r rs) (Fin.cons y ys)))) / (2 : ℚ) ^ m := rfl

/-- Step equation for `bellmanParExpMoment`. -/
theorem bellmanParExpMoment_succ (t m k d : Nat)
    (fs : Fin t → (Fin (d + 1) → (Fin m → Bool)) → (Fin (d + 1) → (Fin k → Bool)) → Bool) :
    bellmanParExpMoment t m k (d + 1) fs =
      (∑ rs : Fin t → (Fin m → Bool),
        Finset.univ.sup' ⟨fun _ _ => false, Finset.mem_univ _⟩
          (fun ys : Fin t → (Fin k → Bool) =>
            bellmanParExpMoment t m k d
              (fun i rs' ys' => fs i (Fin.cons (rs i) rs') (Fin.cons (ys i) ys')))) /
        ((2 : ℚ) ^ m) ^ t := rfl

/-- **Adaptive-Merlin Exponential-Moment Multiplicativity (`adaptive_mgf_bound`):**
Even when Merlin plays an arbitrary adaptive strategy correlating all `t` parallel copies of `d`-round
public-coin protocols, the optimal exponential moment `E[2^{∑ Xᵢ}]` is bounded above by the exact
product `∏ᵢ (1 + bellmanAMProb (fᵢ))`. -/
theorem adaptive_mgf_bound (t m k : Nat) :
    ∀ (d : Nat) (fs : Fin t → (Fin d → (Fin m → Bool)) → (Fin d → (Fin k → Bool)) → Bool),
      bellmanParExpMoment t m k d fs ≤ ∏ i : Fin t, (1 + bellmanAMProb m k d (fs i))
  | 0, fs => by
      unfold bellmanParExpMoment bellmanAMProb
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro i _
      split_ifs <;> norm_num
  | d + 1, fs => by
      rw [bellmanParExpMoment_succ]
      have hinner : ∀ rs : Fin t → (Fin m → Bool),
          Finset.univ.sup' ⟨fun _ _ => false, Finset.mem_univ _⟩
            (fun ys : Fin t → (Fin k → Bool) =>
              bellmanParExpMoment t m k d
                (fun i rs' ys' => fs i (Fin.cons (rs i) rs') (Fin.cons (ys i) ys'))) ≤
          ∏ i : Fin t, (1 + Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩
            (fun y : Fin k → Bool =>
              bellmanAMProb m k d (fun rs' ys' => fs i (Fin.cons (rs i) rs') (Fin.cons y ys')))) := by
        intro rs
        apply Finset.sup'_le
        intro ys _
        refine le_trans (adaptive_mgf_bound t m k d _) ?_
        apply prod_le_prod_rat
        · intro i _
          linarith [bellmanAMProb_nonneg m k d
            (fun rs' ys' => fs i (Fin.cons (rs i) rs') (Fin.cons (ys i) ys'))]
        · intro i _
          exact add_le_add le_rfl (Finset.le_sup' (f := fun y : Fin k → Bool =>
            bellmanAMProb m k d (fun rs' ys' => fs i (Fin.cons (rs i) rs') (Fin.cons y ys')))
            (Finset.mem_univ (ys i)))
      calc
        (∑ rs : Fin t → (Fin m → Bool),
            Finset.univ.sup' ⟨fun _ _ => false, Finset.mem_univ _⟩
              (fun ys : Fin t → (Fin k → Bool) =>
                bellmanParExpMoment t m k d
                  (fun i rs' ys' => fs i (Fin.cons (rs i) rs') (Fin.cons (ys i) ys')))) /
            ((2 : ℚ) ^ m) ^ t
            ≤ (∑ rs : Fin t → (Fin m → Bool),
                ∏ i : Fin t, (1 + Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩
                  (fun y : Fin k → Bool =>
                    bellmanAMProb m k d
                      (fun rs' ys' => fs i (Fin.cons (rs i) rs') (Fin.cons y ys'))))) /
                ((2 : ℚ) ^ m) ^ t := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact Finset.sum_le_sum (fun rs _ => hinner rs)
        _ = (∏ i : Fin t, ∑ r : Fin m → Bool,
              (1 + Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩
                (fun y : Fin k → Bool =>
                  bellmanAMProb m k d
                    (fun rs' ys' => fs i (Fin.cons r rs') (Fin.cons y ys'))))) /
              ((2 : ℚ) ^ m) ^ t := by
              rw [Fintype.prod_sum]
        _ = ∏ i : Fin t, ((∑ r : Fin m → Bool,
              (1 + Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩
                (fun y : Fin k → Bool =>
                  bellmanAMProb m k d
                    (fun rs' ys' => fs i (Fin.cons r rs') (Fin.cons y ys'))))) / (2 : ℚ) ^ m) := by
              rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∏ i : Fin t, (1 + bellmanAMProb m k (d + 1) (fs i)) := by
              apply Finset.prod_congr rfl
              intro i _
              rw [bellmanAMProb_succ]
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_fin_bool,
                nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, add_div,
                div_self (by positivity : (2 : ℚ) ^ m ≠ 0)]

/-- Helper: Markov inequality inside the Bellman recursion comparing `2^u · 1_{count ≥ u}` to
`bellmanParExpMoment`. -/
theorem bellman_majority_le_parExpMoment (u m k : Nat) :
    ∀ (d : Nat) (fs : Fin (2 * u) → (Fin d → (Fin m → Bool)) → (Fin d → (Fin k → Bool)) → Bool),
      (2 : ℚ) ^ u *
        bellmanAMProb (2 * u * m) (2 * u * k) d
          (fun rs ys =>
            decide (u ≤ (Finset.univ.filter (fun i : Fin (2 * u) =>
              fs i (fun j => unflattenVec (t := 2 * u) (m := m) (rs j) i)
                   (fun j => unflattenVec (t := 2 * u) (m := k) (ys j) i) = true)).card)) ≤
      bellmanParExpMoment (2 * u) m k d fs
  | 0, fs => by
      unfold bellmanAMProb bellmanParExpMoment
      have hprod : ∏ i : Fin (2 * u), (if fs i Fin.elim0 Fin.elim0 = true then (2 : ℚ) else 1) =
          (2 : ℚ) ^ (Finset.univ.filter (fun i : Fin (2 * u) =>
            fs i Fin.elim0 Fin.elim0 = true)).card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have harg : ∀ i : Fin (2 * u),
          fs i (fun j : Fin 0 => unflattenVec (t := 2 * u) (m := m) (Fin.elim0 j) i)
               (fun j : Fin 0 => unflattenVec (t := 2 * u) (m := k) (Fin.elim0 j) i) =
          fs i Fin.elim0 Fin.elim0 := by
        intro i
        congr 1 <;> (funext j; exact Fin.elim0 j)
      simp_rw [harg]
      rw [hprod]
      split_ifs with h
      · rw [mul_one]
        simp only [decide_eq_true_eq] at h
        exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) h
      · rw [mul_zero]
        positivity
  | d + 1, fs => by
      rw [bellmanAMProb_succ, bellmanParExpMoment_succ]
      have hpow : (2 : ℚ) ^ (2 * u * m) = ((2 : ℚ) ^ m) ^ (2 * u) := by
        rw [← pow_mul, Nat.mul_comm]
      rw [hpow, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [Finset.mul_sum]
      refine le_trans (le_of_eq (Fintype.sum_equiv (tupleVecEquiv (2 * u) m).symm _
        (fun rs : Fin (2 * u) → (Fin m → Bool) =>
          (2 : ℚ) ^ u * Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩
            (fun yFlat : Fin (2 * u * k) → Bool =>
              bellmanAMProb (2 * u * m) (2 * u * k) d
                (fun rs' ys' =>
                  decide (u ≤ (Finset.univ.filter (fun i : Fin (2 * u) =>
                    fs i (fun j => unflattenVec (t := 2 * u) (m := m)
                            (Fin.cons (α := fun _ => Fin (2 * u * m) → Bool) (flattenVec rs) rs' j) i)
                         (fun j => unflattenVec (t := 2 * u) (m := k)
                            (Fin.cons (α := fun _ => Fin (2 * u * k) → Bool) yFlat ys' j) i) = true)).card))))
        (fun rFlat => by
          have hfl : flattenVec (unflattenVec (t := 2 * u) (m := m) rFlat) = rFlat :=
            flattenVec_unflattenVec rFlat
          change (2 : ℚ) ^ u * _ = (2 : ℚ) ^ u * _
          congr 1
          apply Finset.sup'_congr _ rfl
          intro yFlat _
          congr 1
          funext rs' ys'
          simp only [tupleVecEquiv, Equiv.coe_fn_symm_mk, hfl]))) ?_
      apply Finset.sum_le_sum
      intro rs _
      have hsup_mul : ∀ {β : Type} [Fintype β] (s : Finset β) (hs : s.Nonempty) (c : ℚ)
          (hc : 0 ≤ c) (g : β → ℚ), c * s.sup' hs g ≤ s.sup' hs (fun b => c * g b) := by
        intro β _ s hs c hc g
        have hle : ∀ b ∈ s, c * g b ≤ s.sup' hs (fun b' => c * g b') :=
          fun b hb => Finset.le_sup' (f := fun b' => c * g b') hb
        by_cases hc0 : c = 0
        · subst hc0
          simp only [zero_mul]
          rcases hs with ⟨b₀, hb₀⟩
          exact Finset.le_sup' (f := fun _ => (0 : ℚ)) hb₀
        · have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
          rw [← le_div_iff₀' hpos]
          apply Finset.sup'_le
          intro b hb
          rw [le_div_iff₀' hpos]
          exact hle b hb
      refine le_trans (hsup_mul Finset.univ _ ((2 : ℚ) ^ u) (by positivity) _) ?_
      apply Finset.sup'_le
      intro yFlat _
      let ys := unflattenVec (t := 2 * u) (m := k) yFlat
      have hcons_eq : ∀ (rs' : Fin d → (Fin (2 * u * m) → Bool))
          (ys' : Fin d → (Fin (2 * u * k) → Bool)) (i : Fin (2 * u)),
          fs i (fun j => unflattenVec (t := 2 * u) (m := m)
                  (Fin.cons (α := fun _ => Fin (2 * u * m) → Bool) (flattenVec rs) rs' j) i)
               (fun j => unflattenVec (t := 2 * u) (m := k)
                  (Fin.cons (α := fun _ => Fin (2 * u * k) → Bool) yFlat ys' j) i) =
          fs i (Fin.cons (rs i) (fun j => unflattenVec (t := 2 * u) (m := m) (rs' j) i))
               (Fin.cons (ys i) (fun j => unflattenVec (t := 2 * u) (m := k) (ys' j) i)) := by
        intro rs' ys' i
        congr 1
        · funext j
          refine Fin.cases ?_ ?_ j
          · simp [unflattenVec_flattenVec]
          · intro j'; rfl
        · funext j
          refine Fin.cases ?_ ?_ j
          · rfl
          · intro j'; rfl
      simp_rw [hcons_eq]
      refine le_trans (bellman_majority_le_parExpMoment u m k d
        (fun i rs' ys' => fs i (Fin.cons (rs i) rs') (Fin.cons (ys i) ys'))) ?_
      exact Finset.le_sup'
        (f := fun ys' : Fin (2 * u) → (Fin k → Bool) =>
          bellmanParExpMoment (2 * u) m k d
            (fun i rs' ys'' => fs i (Fin.cons (rs i) rs') (Fin.cons (ys' i) ys'')))
        (Finset.mem_univ ys)

/-- Parallel majority amplification of a `d`-exchange `AMRoundProtocol` (`2u` parallel copies with
threshold `u`). -/
def AMRoundProtocol.parMajority {α : Type} {d m k : Nat} (P : AMRoundProtocol α d m k) (u : Nat) :
    AMRoundProtocol α d (2 * u * m) (2 * u * k) where
  V x rs ys :=
    decide (u ≤ (Finset.univ.filter (fun i : Fin (2 * u) =>
      P.V x (fun j => unflattenVec (t := 2 * u) (m := m) (rs j) i)
            (fun j => unflattenVec (t := 2 * u) (m := k) (ys j) i) = true)).card)

/-- Pointwise soundness bound for `d`-exchange parallel majority amplification:
if `P.optProb x ≤ 1/3`, then `(P.parMajority u).optProb x ≤ (8 / 9)^u`. -/
theorem AMRoundProtocol.parMajority_sound_pointwise {α : Type} {d m k : Nat}
    (P : AMRoundProtocol α d m k) (u : Nat) {x : α} (hs : P.optProb x ≤ 1 / 3) :
    (P.parMajority u).optProb x ≤ ((8 : ℚ) / 9) ^ u := by
  have h1 := bellman_majority_le_parExpMoment u m k d (fun _ => P.V x)
  have h2 := adaptive_mgf_bound (2 * u) m k d (fun _ => P.V x)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (2 : ℚ) ^ u * (P.parMajority u).optProb x ≤ (1 + P.optProb x) ^ (2 * u) :=
    le_trans h1 h2
  have hdiv : (P.parMajority u).optProb x ≤ ((1 + P.optProb x) ^ 2 / 2) ^ u := by
    rw [div_pow, ← pow_mul, le_div_iff₀ (by positivity)]
    linarith
  refine le_trans hdiv ?_
  apply pow_le_pow_left₀ (by positivity)
  have h0 : 0 ≤ P.optProb x := bellmanAMProb_nonneg m k d (P.V x)
  nlinarith

/-- Deterministic Merlin strategy for a `d`-exchange public-coin game. -/
def MerlinStrategy (m k : Nat) : (d : Nat) → Type
  | 0 => PUnit
  | d + 1 => (Fin m → Bool) → (Fin k → Bool) × MerlinStrategy m k d

/-- Outcome of playing a fixed `MerlinStrategy` against Arthur's coins `rs`. -/
def evalStrategy {m k : Nat} :
    {d : Nat} →
    ((Fin d → (Fin m → Bool)) → (Fin d → (Fin k → Bool)) → Bool) →
    MerlinStrategy m k d → (Fin d → (Fin m → Bool)) → Bool
  | 0, f, _, _ => f Fin.elim0 Fin.elim0
  | _ + 1, f, σ, rs =>
      let (y, σ') := σ (rs 0)
      evalStrategy (fun rs' ys' => f (Fin.cons (rs 0) rs') (Fin.cons y ys')) σ' (Fin.tail rs)

/-- Exact acceptance probability of a fixed `MerlinStrategy` over uniform Arthur coins. -/
def strategyProb {m k : Nat} {d : Nat}
    (f : (Fin d → (Fin m → Bool)) → (Fin d → (Fin k → Bool)) → Bool)
    (σ : MerlinStrategy m k d) : ℚ :=
  ((Finset.univ.filter (fun rs : Fin d → (Fin m → Bool) =>
      evalStrategy f σ rs = true)).card : ℚ) / ((2 : ℚ) ^ m) ^ d

/-- Existence of a deterministic `MerlinStrategy` achieving `bellmanAMProb`. -/
theorem exists_optimal_strategy (m k : Nat) :
    ∀ (d : Nat) (f : (Fin d → (Fin m → Bool)) → (Fin d → (Fin k → Bool)) → Bool),
      ∃ σ : MerlinStrategy m k d, strategyProb f σ = bellmanAMProb m k d f
  | 0, f => by
      refine ⟨PUnit.unit, ?_⟩
      unfold strategyProb bellmanAMProb
      dsimp only [evalStrategy]
      rw [pow_zero, div_one]
      split_ifs with h
      · have h1 : (Finset.univ.filter (fun _ : Fin 0 → (Fin m → Bool) =>
            f Fin.elim0 Fin.elim0 = true)).card = 1 := by
          simp [h]
        exact_mod_cast h1
      · have h0 : (Finset.univ.filter (fun _ : Fin 0 → (Fin m → Bool) =>
            f Fin.elim0 Fin.elim0 = true)).card = 0 := by
          simp [h]
        exact_mod_cast h0
  | d + 1, f => by
      classical
      have hchoose : ∀ r : Fin m → Bool,
          ∃ y : Fin k → Bool,
            bellmanAMProb m k d (fun rs ys => f (Fin.cons r rs) (Fin.cons y ys)) =
              Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y' : Fin k → Bool =>
                bellmanAMProb m k d (fun rs ys => f (Fin.cons r rs) (Fin.cons y' ys))) := by
        intro r
        obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup'
          ⟨fun _ => false, Finset.mem_univ _⟩
          (fun y' : Fin k → Bool =>
            bellmanAMProb m k d (fun rs ys => f (Fin.cons r rs) (Fin.cons y' ys)))
        exact ⟨y, hy.symm⟩
      let yOpt : (Fin m → Bool) → (Fin k → Bool) := fun r => (hchoose r).choose
      have hsub : ∀ r : Fin m → Bool,
          ∃ σ' : MerlinStrategy m k d,
            strategyProb (fun rs ys => f (Fin.cons r rs) (Fin.cons (yOpt r) ys)) σ' =
              bellmanAMProb m k d (fun rs ys => f (Fin.cons r rs) (Fin.cons (yOpt r) ys)) :=
        fun r => exists_optimal_strategy m k d _
      let σ : MerlinStrategy m k (d + 1) := fun r => (yOpt r, (hsub r).choose)
      refine ⟨σ, ?_⟩
      unfold strategyProb
      rw [bellmanAMProb_succ, pow_succ, ← div_div]
      congr 1
      have hcard_eq :
          ((Finset.univ.filter (fun rs : Fin (d + 1) → (Fin m → Bool) =>
            evalStrategy f σ rs = true)).card : ℚ) / ((2 : ℚ) ^ m) ^ d =
          ∑ r : Fin m → Bool,
            ((Finset.univ.filter (fun rs' : Fin d → (Fin m → Bool) =>
              evalStrategy (fun rs ys => f (Fin.cons r rs) (Fin.cons (yOpt r) ys))
                (hsub r).choose rs' = true)).card : ℚ) / ((2 : ℚ) ^ m) ^ d := by
        rw [← Finset.sum_div]
        congr 1
        norm_cast
        have hbij :
            (Finset.univ.filter (fun rs : Fin (d + 1) → (Fin m → Bool) =>
              evalStrategy f σ rs = true)).card =
            (Finset.univ.sigma (fun r : Fin m → Bool =>
              Finset.univ.filter (fun rs' : Fin d → (Fin m → Bool) =>
                evalStrategy (fun rs ys => f (Fin.cons r rs) (Fin.cons (yOpt r) ys))
                  (hsub r).choose rs' = true))).card := by
          refine Finset.card_bij (fun rs _ => ⟨rs 0, Fin.tail rs⟩) ?_ ?_ ?_
          · intro rs hrs
            have hrs' : evalStrategy f σ rs = true := (Finset.mem_filter.mp hrs).2
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs'⟩⟩
          · intro a _ b _ hab
            have h0 : a 0 = b 0 := congrArg Sigma.fst hab
            have ht : Fin.tail a = Fin.tail b := eq_of_heq (Sigma.mk.inj_iff.mp hab).2
            funext i
            refine Fin.cases h0 (fun j => congrFun ht j) i
          · rintro ⟨r, rs'⟩ hrs
            have hrs' : evalStrategy (fun rs ys => f (Fin.cons r rs) (Fin.cons (yOpt r) ys))
                (hsub r).choose rs' = true :=
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hrs).2).2
            refine ⟨Fin.cons (α := fun _ => Fin m → Bool) r rs', ?_, by simp [Fin.tail_cons]⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            let rsFull : Fin (d + 1) → (Fin m → Bool) := Fin.cons (α := fun _ => Fin m → Bool) r rs'
            have h0 : rsFull 0 = r := rfl
            have ht : Fin.tail rsFull = rs' := by funext j; rfl
            change evalStrategy (fun rs ys => f (Fin.cons (rsFull 0) rs)
                (Fin.cons (yOpt (rsFull 0)) ys))
              (hsub (rsFull 0)).choose (Fin.tail rsFull) = true
            rw [h0, ht]
            exact hrs'
        rw [hbij, Finset.card_sigma]
      rw [hcard_eq]
      apply Finset.sum_congr rfl
      intro r _
      have h1 :
          ((Finset.univ.filter (fun rs' : Fin d → (Fin m → Bool) =>
            evalStrategy (fun rs ys => f (Fin.cons r rs) (Fin.cons (yOpt r) ys))
              (hsub r).choose rs' = true)).card : ℚ) / ((2 : ℚ) ^ m) ^ d =
          bellmanAMProb m k d (fun rs ys => f (Fin.cons r rs) (Fin.cons (yOpt r) ys)) :=
        (hsub r).choose_spec
      rw [h1]
      exact (hchoose r).choose_spec

/-- Any fixed `MerlinStrategy` achieves probability at most `bellmanAMProb`. -/
theorem strategyProb_le_bellmanAMProb (m k : Nat) :
    ∀ (d : Nat) (f : (Fin d → (Fin m → Bool)) → (Fin d → (Fin k → Bool)) → Bool)
      (σ : MerlinStrategy m k d),
      strategyProb f σ ≤ bellmanAMProb m k d f
  | 0, f, σ => by
      unfold strategyProb bellmanAMProb
      rw [pow_zero, div_one]
      split_ifs with h
      · have h1 : (Finset.univ.filter (fun rs : Fin 0 → (Fin m → Bool) =>
            evalStrategy f σ rs = true)).card = 1 := by simp [evalStrategy, h]
        rw [h1]; norm_num
      · have h0 : (Finset.univ.filter (fun rs : Fin 0 → (Fin m → Bool) =>
            evalStrategy f σ rs = true)).card = 0 := by simp [evalStrategy, h]
        rw [h0]; norm_num
  | d + 1, f, σ => by
      unfold strategyProb
      rw [bellmanAMProb_succ, pow_succ, ← div_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsplit :
          ((Finset.univ.filter (fun rs : Fin (d + 1) → (Fin m → Bool) =>
            evalStrategy f σ rs = true)).card : ℚ) / ((2 : ℚ) ^ m) ^ d =
          ∑ r : Fin m → Bool,
            strategyProb (fun rs ys => f (Fin.cons r rs) (Fin.cons (σ r).1 ys)) (σ r).2 := by
        unfold strategyProb
        rw [← Finset.sum_div]
        congr 1
        norm_cast
        have hbij :
            (Finset.univ.filter (fun rs : Fin (d + 1) → (Fin m → Bool) =>
              evalStrategy f σ rs = true)).card =
            (Finset.univ.sigma (fun r : Fin m → Bool =>
              Finset.univ.filter (fun rs' : Fin d → (Fin m → Bool) =>
                evalStrategy (fun rs ys => f (Fin.cons r rs) (Fin.cons (σ r).1 ys))
                  (σ r).2 rs' = true))).card := by
          refine Finset.card_bij (fun rs _ => ⟨rs 0, Fin.tail rs⟩) ?_ ?_ ?_
          · intro rs hrs
            have hrs' : evalStrategy f σ rs = true := (Finset.mem_filter.mp hrs).2
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs'⟩⟩
          · intro a _ b _ hab
            have h0 : a 0 = b 0 := congrArg Sigma.fst hab
            have ht : Fin.tail a = Fin.tail b := eq_of_heq (Sigma.mk.inj_iff.mp hab).2
            funext i
            refine Fin.cases h0 (fun j => congrFun ht j) i
          · rintro ⟨r, rs'⟩ hrs
            have hrs' : evalStrategy (fun rs ys => f (Fin.cons r rs) (Fin.cons (σ r).1 ys))
                (σ r).2 rs' = true :=
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hrs).2).2
            refine ⟨Fin.cons (α := fun _ => Fin m → Bool) r rs', ?_, by simp [Fin.tail_cons]⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            let rsFull : Fin (d + 1) → (Fin m → Bool) := Fin.cons (α := fun _ => Fin m → Bool) r rs'
            have h0 : rsFull 0 = r := rfl
            have ht : Fin.tail rsFull = rs' := by funext j; rfl
            change evalStrategy (fun rs ys => f (Fin.cons (rsFull 0) rs)
                (Fin.cons (σ (rsFull 0)).1 ys))
              (σ (rsFull 0)).2 (Fin.tail rsFull) = true
            rw [h0, ht]
            exact hrs'
        rw [hbij, Finset.card_sigma]
      rw [hsplit]
      apply Finset.sum_le_sum
      intro r _
      refine le_trans (strategyProb_le_bellmanAMProb m k d _ (σ r).2) ?_
      exact Finset.le_sup' (f := fun y : Fin k → Bool =>
        bellmanAMProb m k d (fun rs ys => f (Fin.cons r rs) (Fin.cons y ys)))
        (Finset.mem_univ (σ r).1)

/-- Product strategy playing `t` independent copies of a strategy `σ` in parallel. -/
def parMerlinStrategy {t m k : Nat} :
    {d : Nat} → (Fin t → MerlinStrategy m k d) → MerlinStrategy (t * m) (t * k) d
  | 0, _ => PUnit.unit
  | _ + 1, σs => fun rFlat =>
      let rs := unflattenVec (t := t) (m := m) rFlat
      (flattenVec (fun i => (σs i (rs i)).1), parMerlinStrategy (fun i => (σs i (rs i)).2))

/-- Evaluation of `parMerlinStrategy` on a majority-threshold parallel game matches the coordinatewise
evaluations of the component strategies. -/
theorem evalStrategy_parMerlinStrategy {u m k : Nat} :
    ∀ (d : Nat) (fs : Fin (2 * u) → (Fin d → (Fin m → Bool)) → (Fin d → (Fin k → Bool)) → Bool)
      (σs : Fin (2 * u) → MerlinStrategy m k d)
      (rs : Fin d → (Fin (2 * u * m) → Bool)),
      evalStrategy
        (fun rs' ys' =>
          decide (u ≤ (Finset.univ.filter (fun i : Fin (2 * u) =>
            fs i (fun j => unflattenVec (t := 2 * u) (m := m) (rs' j) i)
                 (fun j => unflattenVec (t := 2 * u) (m := k) (ys' j) i) = true)).card))
        (parMerlinStrategy σs) rs =
      decide (u ≤ (Finset.univ.filter (fun i : Fin (2 * u) =>
        evalStrategy (fs i) (σs i)
          (fun j => unflattenVec (t := 2 * u) (m := m) (rs j) i) = true)).card)
  | 0, fs, σs, rs => by
      dsimp only [evalStrategy]
      have hset :
          Finset.univ.filter (fun i : Fin (2 * u) =>
            fs i (fun j => unflattenVec (t := 2 * u) (m := m) (Fin.elim0 j) i)
                 (fun j => unflattenVec (t := 2 * u) (m := k) (Fin.elim0 j) i) = true) =
          Finset.univ.filter (fun i : Fin (2 * u) =>
            evalStrategy (fs i) (σs i)
              (fun j => unflattenVec (t := 2 * u) (m := m) (rs j) i) = true) := by
        ext i
        have harg :
            fs i (fun j : Fin 0 => unflattenVec (t := 2 * u) (m := m) (Fin.elim0 j) i)
                 (fun j : Fin 0 => unflattenVec (t := 2 * u) (m := k) (Fin.elim0 j) i) =
            fs i Fin.elim0 Fin.elim0 := by
          congr 1 <;> (funext j; exact Fin.elim0 j)
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        dsimp only [evalStrategy]
        rw [harg]
      exact congrArg (fun n => decide (u ≤ n)) (congrArg Finset.card hset)
  | d + 1, fs, σs, rs => by
      dsimp only [evalStrategy, parMerlinStrategy]
      have hstep := evalStrategy_parMerlinStrategy d
        (fun i rs' ys' =>
          fs i (Fin.cons (unflattenVec (t := 2 * u) (m := m) (rs 0) i) rs')
               (Fin.cons ((σs i (unflattenVec (t := 2 * u) (m := m) (rs 0) i)).1) ys'))
        (fun i => (σs i (unflattenVec (t := 2 * u) (m := m) (rs 0) i)).2)
        (Fin.tail rs)
      let y0Flat : Fin (2 * u * k) → Bool :=
        flattenVec (fun i' => (σs i' (unflattenVec (t := 2 * u) (m := m) (rs 0) i')).1)
      have hfn_eq :
          (fun (rs' : Fin d → Fin (2 * u * m) → Bool) (ys' : Fin d → Fin (2 * u * k) → Bool) =>
            decide (u ≤ (Finset.univ.filter (fun i : Fin (2 * u) =>
              fs i (fun j : Fin (d + 1) => unflattenVec (t := 2 * u) (m := m)
                      (Fin.cons (α := fun _ => Fin (2 * u * m) → Bool) (rs 0) rs' j) i)
                   (fun j : Fin (d + 1) => unflattenVec (t := 2 * u) (m := k)
                      (Fin.cons (α := fun _ => Fin (2 * u * k) → Bool) y0Flat ys' j) i)
                = true)).card)) =
          (fun (rs' : Fin d → Fin (2 * u * m) → Bool) (ys' : Fin d → Fin (2 * u * k) → Bool) =>
            decide (u ≤ (Finset.univ.filter (fun i : Fin (2 * u) =>
              fs i (Fin.cons (unflattenVec (t := 2 * u) (m := m) (rs 0) i)
                      (fun j => unflattenVec (t := 2 * u) (m := m) (rs' j) i))
                   (Fin.cons ((σs i (unflattenVec (t := 2 * u) (m := m) (rs 0) i)).1)
                      (fun j => unflattenVec (t := 2 * u) (m := k) (ys' j) i))
                = true)).card)) := by
        funext rs' ys'
        have hset :
            Finset.univ.filter (fun i : Fin (2 * u) =>
              fs i (fun j : Fin (d + 1) => unflattenVec (t := 2 * u) (m := m)
                      (Fin.cons (α := fun _ => Fin (2 * u * m) → Bool) (rs 0) rs' j) i)
                   (fun j : Fin (d + 1) => unflattenVec (t := 2 * u) (m := k)
                      (Fin.cons (α := fun _ => Fin (2 * u * k) → Bool) y0Flat ys' j) i)
                = true) =
            Finset.univ.filter (fun i : Fin (2 * u) =>
              fs i (Fin.cons (unflattenVec (t := 2 * u) (m := m) (rs 0) i)
                      (fun j => unflattenVec (t := 2 * u) (m := m) (rs' j) i))
                   (Fin.cons ((σs i (unflattenVec (t := 2 * u) (m := m) (rs 0) i)).1)
                      (fun j => unflattenVec (t := 2 * u) (m := k) (ys' j) i))
                = true) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have harg :
              fs i (fun j : Fin (d + 1) => unflattenVec (t := 2 * u) (m := m)
                      (Fin.cons (α := fun _ => Fin (2 * u * m) → Bool) (rs 0) rs' j) i)
                   (fun j : Fin (d + 1) => unflattenVec (t := 2 * u) (m := k)
                      (Fin.cons (α := fun _ => Fin (2 * u * k) → Bool) y0Flat ys' j) i) =
              fs i (Fin.cons (unflattenVec (t := 2 * u) (m := m) (rs 0) i)
                      (fun j => unflattenVec (t := 2 * u) (m := m) (rs' j) i))
                   (Fin.cons ((σs i (unflattenVec (t := 2 * u) (m := m) (rs 0) i)).1)
                      (fun j => unflattenVec (t := 2 * u) (m := k) (ys' j) i)) := by
            congr 1
            · funext j
              exact Fin.cases rfl (fun _ => rfl) j
            · funext j
              refine Fin.cases ?_ (fun _ => rfl) j
              simp [y0Flat, unflattenVec_flattenVec]
          rw [harg]
        exact congrArg (fun n => decide (u ≤ n)) (congrArg Finset.card hset)
      change evalStrategy
        (fun rs' ys' =>
          decide (u ≤ (Finset.univ.filter (fun i : Fin (2 * u) =>
            fs i (fun j : Fin (d + 1) => unflattenVec (t := 2 * u) (m := m)
                    (Fin.cons (α := fun _ => Fin (2 * u * m) → Bool) (rs 0) rs' j) i)
                 (fun j : Fin (d + 1) => unflattenVec (t := 2 * u) (m := k)
                    (Fin.cons (α := fun _ => Fin (2 * u * k) → Bool) y0Flat ys' j) i)
              = true)).card))
        (parMerlinStrategy (fun i => (σs i (unflattenVec (t := 2 * u) (m := m) (rs 0) i)).2))
        (Fin.tail rs) = _
      rw [hfn_eq, hstep]
      rfl

/-- Pointwise completeness bound for `d`-exchange parallel majority amplification:
if `2/3 ≤ P.optProb x`, then `1 - (8 / 9)^u ≤ (P.parMajority u).optProb x`. -/
theorem AMRoundProtocol.parMajority_complete_pointwise {α : Type} {d m k : Nat}
    (P : AMRoundProtocol α d m k) (u : Nat) {x : α} (hc : 2 / 3 ≤ P.optProb x) :
    1 - ((8 : ℚ) / 9) ^ u ≤ (P.parMajority u).optProb x := by
  obtain ⟨σ, hσ⟩ := exists_optimal_strategy m k d (P.V x)
  let σPar : MerlinStrategy (2 * u * m) (2 * u * k) d := parMerlinStrategy (fun _ => σ)
  refine le_trans ?_ (strategyProb_le_bellmanAMProb (2 * u * m) (2 * u * k) d
    ((P.parMajority u).V x) σPar)
  let A : (Fin (d * m) → Bool) → Bool := fun rFlat =>
    evalStrategy (P.V x) σ (unflattenVec (t := d) (m := m) rFlat)
  let B : (Fin (d * m) → Bool) → Bool := fun rFlat => !(A rFlat)
  have hA_prob :
      ((Finset.univ.filter (fun rFlat : Fin (d * m) → Bool => A rFlat = true)).card : ℚ) /
        (2 : ℚ) ^ (d * m) = P.optProb x := by
    unfold AMRoundProtocol.optProb
    rw [← hσ]
    unfold strategyProb
    have hpow : (2 : ℚ) ^ (d * m) = ((2 : ℚ) ^ m) ^ d := by rw [← pow_mul, Nat.mul_comm]
    rw [hpow]
    congr 1
    norm_cast
    refine Finset.card_bij (fun rFlat _ => unflattenVec (t := d) (m := m) rFlat) ?_ ?_ ?_
    · intro rFlat hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hr ⊢
      exact hr
    · intro a _ b _ hab
      have := congrArg flattenVec hab
      simpa only [flattenVec_unflattenVec] using this
    · intro rs hrs
      refine ⟨flattenVec rs, ?_, unflattenVec_flattenVec rs⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, unflattenVec_flattenVec] at hrs ⊢
      exact hrs
  have hB_prob :
      ((Finset.univ.filter (fun rFlat : Fin (d * m) → Bool => B rFlat = true)).card : ℚ) /
        (2 : ℚ) ^ (d * m) ≤ 1 / 3 := by
    have hcomp :
        (Finset.univ.filter (fun rFlat : Fin (d * m) → Bool => B rFlat = true)).card +
        (Finset.univ.filter (fun rFlat : Fin (d * m) → Bool => A rFlat = true)).card = 2 ^ (d * m) := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun rFlat : Fin (d * m) → Bool => B rFlat = true))
          (Finset.univ.filter (fun rFlat : Fin (d * m) → Bool => A rFlat = true)) := by
        rw [Finset.disjoint_filter]
        intro r _ h1 h2
        simp [B, h2] at h1
      have hunion :
          Finset.univ.filter (fun rFlat : Fin (d * m) → Bool => B rFlat = true) ∪
          Finset.univ.filter (fun rFlat : Fin (d * m) → Bool => A rFlat = true) = Finset.univ := by
        ext r
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B]
        cases A r <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_fin_bool]
    have hcast :
        ((Finset.univ.filter (fun rFlat : Fin (d * m) → Bool => B rFlat = true)).card : ℚ) +
        ((Finset.univ.filter (fun rFlat : Fin (d * m) → Bool => A rFlat = true)).card : ℚ) =
        (2 : ℚ) ^ (d * m) := by exact_mod_cast hcomp
    have hden : (0 : ℚ) < (2 : ℚ) ^ (d * m) := by positivity
    rw [div_le_iff₀ hden]
    rw [← hA_prob, le_div_iff₀ hden] at hc
    linarith
  have hB_tail :
      ((Finset.univ.filter (fun rs : Fin (2 * u) → (Fin (d * m) → Bool) =>
        u ≤ parCount B (2 * u) rs)).card : ℚ) / ((2 : ℚ) ^ (d * m)) ^ (2 * u) ≤ ((8 : ℚ) / 9) ^ u := by
    refine le_trans (bernoulli_half_tail_le B u) ?_
    apply pow_le_pow_left₀ (by positivity)
    have hB0 : (0 : ℚ) ≤
        ((Finset.univ.filter (fun rFlat : Fin (d * m) → Bool => B rFlat = true)).card : ℚ) /
          (2 : ℚ) ^ (d * m) := by positivity
    nlinarith
  have hstrat_eq :
      strategyProb ((P.parMajority u).V x) σPar =
        ((Finset.univ.filter (fun rs : Fin (2 * u) → (Fin (d * m) → Bool) =>
          u ≤ parCount A (2 * u) rs)).card : ℚ) / ((2 : ℚ) ^ (d * m)) ^ (2 * u) := by
    unfold strategyProb
    have hpow : ((2 : ℚ) ^ (2 * u * m)) ^ d = ((2 : ℚ) ^ (d * m)) ^ (2 * u) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [hpow]
    congr 1
    norm_cast
    refine Finset.card_bij
      (fun (rs : Fin d → (Fin (2 * u * m) → Bool)) _ (i : Fin (2 * u)) =>
        flattenVec (fun j : Fin d => unflattenVec (t := 2 * u) (m := m) (rs j) i)) ?_ ?_ ?_
    · intro rs hrs
      have hrs' : evalStrategy ((P.parMajority u).V x) σPar rs = true := (Finset.mem_filter.mp hrs).2
      have hev := evalStrategy_parMerlinStrategy d (fun _ => P.V x) (fun _ => σ) rs
      change evalStrategy ((P.parMajority u).V x) σPar rs = _ at hev
      rw [hev, decide_eq_true_eq] at hrs'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold parCount
      simpa only [A, unflattenVec_flattenVec] using hrs'
    · intro a _ b _ hab
      funext j idx
      have hi := congrFun hab (finProdFinEquiv.symm idx).1
      have hflat := congrArg unflattenVec hi
      simp only [unflattenVec_flattenVec] at hflat
      have hj := congrFun (congrFun hflat j) (finProdFinEquiv.symm idx).2
      dsimp only [unflattenVec] at hj
      rwa [Prod.mk.eta, Equiv.apply_symm_apply] at hj
    · intro ts hts
      let rs : Fin d → (Fin (2 * u * m) → Bool) := fun j =>
        flattenVec (fun i : Fin (2 * u) => unflattenVec (t := d) (m := m) (ts i) j)
      refine ⟨rs, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ rs, ?_⟩
        have hev := evalStrategy_parMerlinStrategy d (fun _ => P.V x) (fun _ => σ) rs
        change evalStrategy ((P.parMajority u).V x) σPar rs = _ at hev
        rw [hev, decide_eq_true_eq]
        have hts' : u ≤ parCount A (2 * u) ts := (Finset.mem_filter.mp hts).2
        unfold parCount at hts'
        have hEq :
            Finset.univ.filter (fun i : Fin (2 * u) =>
              evalStrategy (P.V x) σ (fun j => unflattenVec (t := 2 * u) (m := m) (rs j) i) = true) =
            Finset.univ.filter (fun i : Fin (2 * u) => A (ts i) = true) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, rs, unflattenVec_flattenVec, A]
        rw [hEq]
        exact hts'
      · funext i
        simp only [rs, unflattenVec_flattenVec, flattenVec_unflattenVec]
  rw [hstrat_eq]
  have hsub :
      Finset.univ.filter (fun rs : Fin (2 * u) → (Fin (d * m) → Bool) =>
        ¬ (u ≤ parCount A (2 * u) rs)) ⊆
      Finset.univ.filter (fun rs : Fin (2 * u) → (Fin (d * m) → Bool) =>
        u ≤ parCount B (2 * u) rs) := by
    intro rs hrs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs ⊢
    have hsum : parCount B (2 * u) rs + parCount A (2 * u) rs = 2 * u := by
      unfold parCount
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin (2 * u) => B (rs i) = true))
          (Finset.univ.filter (fun i : Fin (2 * u) => A (rs i) = true)) := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2
        simp [B, h2] at h1
      have hunion :
          Finset.univ.filter (fun i : Fin (2 * u) => B (rs i) = true) ∪
          Finset.univ.filter (fun i : Fin (2 * u) => A (rs i) = true) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B]
        cases A (rs i) <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have htot :
      (Finset.univ.filter (fun rs : Fin (2 * u) → (Fin (d * m) → Bool) =>
        u ≤ parCount A (2 * u) rs)).card +
      (Finset.univ.filter (fun rs : Fin (2 * u) → (Fin (d * m) → Bool) =>
        ¬ (u ≤ parCount A (2 * u) rs))).card = (2 ^ (d * m)) ^ (2 * u) := by
    rw [card_filter_add_card_filter_not, Fintype.card_fun, card_fin_bool, Fintype.card_fin]
  have hle_fail :
      ((Finset.univ.filter (fun rs : Fin (2 * u) → (Fin (d * m) → Bool) =>
        ¬ (u ≤ parCount A (2 * u) rs))).card : ℚ) ≤
      ((Finset.univ.filter (fun rs : Fin (2 * u) → (Fin (d * m) → Bool) =>
        u ≤ parCount B (2 * u) rs)).card : ℚ) := by
    exact_mod_cast Finset.card_le_card hsub
  have htot_q :
      ((Finset.univ.filter (fun rs : Fin (2 * u) → (Fin (d * m) → Bool) =>
        u ≤ parCount A (2 * u) rs)).card : ℚ) +
      ((Finset.univ.filter (fun rs : Fin (2 * u) → (Fin (d * m) → Bool) =>
        ¬ (u ≤ parCount A (2 * u) rs))).card : ℚ) = ((2 : ℚ) ^ (d * m)) ^ (2 * u) := by
    exact_mod_cast htot
  have hden : (0 : ℚ) < ((2 : ℚ) ^ (d * m)) ^ (2 * u) := by positivity
  rw [le_div_iff₀ hden]
  rw [div_le_iff₀ hden] at hB_tail
  linarith

/-- Merge an outer uniform Arthur coin toss `r₁` into an `AMProtocol` indexed by `(x, r₁)`. -/
def AMProtocol.absorbArthur {α : Type} {m₁ m₂ k : Nat}
    (Q : AMProtocol (α × (Fin m₁ → Bool)) m₂ k) :
    AMProtocol α (m₁ + m₂) k where
  V x r y := Q.V (x, splitLeft r) (splitRight r) y

/-- Exact average identity for `AMProtocol.absorbArthur`. -/
theorem AMProtocol.absorbArthur_acceptProb {α : Type} {m₁ m₂ k : Nat}
    (Q : AMProtocol (α × (Fin m₁ → Bool)) m₂ k) (x : α) :
    Q.absorbArthur.acceptProb x =
      (∑ r₁ : Fin m₁ → Bool, Q.acceptProb (x, r₁)) / (2 : ℚ) ^ m₁ := by
  unfold AMProtocol.acceptProb AMProtocol.acceptCount
  rw [← Finset.sum_div, div_div, ← pow_add, Nat.add_comm m₂ m₁]
  congr 1
  norm_cast
  have hbij :
      (Finset.univ.filter (fun r : Fin (m₁ + m₂) → Bool => Q.absorbArthur.accepts x r = true)).card =
      (Finset.univ.sigma (fun r₁ : Fin m₁ → Bool =>
        Finset.univ.filter (fun r₂ : Fin m₂ → Bool => Q.accepts (x, r₁) r₂ = true))).card := by
    refine Finset.card_bij (fun r _ => ⟨splitLeft r, splitRight r⟩) ?_ ?_ ?_
    · intro r hr
      have hr' : Q.absorbArthur.accepts x r = true := (Finset.mem_filter.mp hr).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩⟩
    · intro a _ b _ hab
      have h1 : splitLeft a = splitLeft b := congrArg Sigma.fst hab
      have h2 : splitRight a = splitRight b := eq_of_heq (Sigma.mk.inj_iff.mp hab).2
      rw [← joinVec_split a, ← joinVec_split b, h1, h2]
    · rintro ⟨r₁, r₂⟩ hr
      have hr' : Q.accepts (x, r₁) r₂ = true :=
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hr).2).2
      refine ⟨joinVec r₁ r₂, ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change decide (∃ y : Fin k → Bool,
          Q.V (x, splitLeft (joinVec r₁ r₂)) (splitRight (joinVec r₁ r₂)) y = true) = true
      rw [splitLeft_joinVec, splitRight_joinVec]
      exact hr'
  rw [hbij, Finset.card_sigma]

/-- Explicit coin-length recursion for collapsing `(d + 1)`-exchange `AM` protocols to 1-exchange `AM`. -/
def collapseCoins : Nat → Nat → Nat → Nat
  | 0, m, _ => m
  | d + 1, m, k =>
      let mAmp := 2 * 36 * m
      let kAmp := 2 * 36 * k
      mAmp + 2 * (6 * (kAmp + 2)) * collapseCoins d mAmp kAmp

/-- Explicit witness-length recursion for collapsing `(d + 1)`-exchange `AM` protocols to 1-exchange `AM`. -/
def collapseWit : Nat → Nat → Nat → Nat
  | 0, _, k => k
  | d + 1, m, k =>
      let mAmp := 2 * 36 * m
      let kAmp := 2 * 36 * k
      kAmp + 2 * (6 * (kAmp + 2)) * collapseWit d mAmp kAmp

/-- Recursive Babai–Moran / BHZ round-collapsing compiler mapping any `(d + 1)`-exchange
`AMRoundProtocol` to a two-message `AMProtocol`. -/
def collapseRounds {α : Type} :
    (d m k : Nat) → AMRoundProtocol α (d + 1) m k →
    AMProtocol α (collapseCoins d m k) (collapseWit d m k)
  | 0, _, _, P => P.toAM
  | d + 1, m, k, P =>
      let Pamp := P.parMajority 36
      let mAmp := 2 * 36 * m
      let kAmp := 2 * 36 * k
      let Prem : AMRoundProtocol ((α × (Fin mAmp → Bool)) × (Fin kAmp → Bool)) (d + 1) mAmp kAmp :=
        { V := fun xry rs ys => Pamp.V xry.1.1 (Fin.cons xry.1.2 rs) (Fin.cons xry.2 ys) }
      let Qinner := collapseRounds d mAmp kAmp Prem
      Qinner.existsSwap.absorbArthur

/-- Base equation for `collapseRounds`. -/
theorem collapseRounds_zero {α : Type} (m k : Nat) (P : AMRoundProtocol α 1 m k) :
    collapseRounds 0 m k P = P.toAM := rfl

/-- Step equation for `collapseRounds`. -/
theorem collapseRounds_succ {α : Type} (d m k : Nat) (P : AMRoundProtocol α (d + 2) m k) :
    collapseRounds (d + 1) m k P =
      (collapseRounds d (2 * 36 * m) (2 * 36 * k)
        ({ V := fun xry rs ys =>
            (P.parMajority 36).V xry.1.1 (Fin.cons xry.1.2 rs) (Fin.cons xry.2 ys) } :
          AMRoundProtocol ((α × (Fin (2 * 36 * m) → Bool)) × (Fin (2 * 36 * k) → Bool))
            (d + 1) (2 * 36 * m) (2 * 36 * k))).existsSwap.absorbArthur := rfl

/-- Helper lemma proving one round-reduction step parametrically in the amplification count `u`
(avoiding kernel reduction of large concrete rational powers). -/
theorem collapseRounds_step_spec {α : Type} {d m k mInner kInner : Nat}
    (u : Nat) (hu : ((8 : ℚ) / 9) ^ u ≤ 1 / 64)
    (P : AMRoundProtocol α (d + 2) m k)
    (Qinner : AMProtocol ((α × (Fin (2 * u * m) → Bool)) × (Fin (2 * u * k) → Bool)) mInner kInner)
    (hIH : ∀ (x : α) (r₁ : Fin (2 * u * m) → Bool) (y₁ : Fin (2 * u * k) → Bool),
      (2 / 3 ≤ bellmanAMProb (2 * u * m) (2 * u * k) (d + 1)
          (fun rs ys => (P.parMajority u).V x (Fin.cons r₁ rs) (Fin.cons y₁ ys)) →
        2 / 3 ≤ Qinner.acceptProb ((x, r₁), y₁)) ∧
      (bellmanAMProb (2 * u * m) (2 * u * k) (d + 1)
          (fun rs ys => (P.parMajority u).V x (Fin.cons r₁ rs) (Fin.cons y₁ ys)) ≤ 1 / 3 →
        Qinner.acceptProb ((x, r₁), y₁) ≤ 1 / 3))
    (x : α) :
    (2 / 3 ≤ P.optProb x → 2 / 3 ≤ Qinner.existsSwap.absorbArthur.acceptProb x) ∧
    (P.optProb x ≤ 1 / 3 → Qinner.existsSwap.absorbArthur.acceptProb x ≤ 1 / 3) := by
  let mAmp := 2 * u * m
  let kAmp := 2 * u * k
  let fRem : (Fin mAmp → Bool) → (Fin kAmp → Bool) → ℚ := fun r₁ y₁ =>
    bellmanAMProb mAmp kAmp (d + 1)
      (fun rs ys => (P.parMajority u).V x (Fin.cons r₁ rs) (Fin.cons y₁ ys))
  have hPamp_unfold : (P.parMajority u).optProb x =
      (∑ r₁ : Fin mAmp → Bool,
        Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y₁ : Fin kAmp → Bool =>
          fRem r₁ y₁)) / (2 : ℚ) ^ mAmp := rfl
  refine ⟨fun hc => ?_, fun hs => ?_⟩
  · have hamp_c : 63 / 64 ≤ (P.parMajority u).optProb x := by
      have h1 := P.parMajority_complete_pointwise u hc
      linarith
    let Good := Finset.univ.filter (fun r₁ : Fin mAmp → Bool =>
      2 / 3 ≤ Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y₁ : Fin kAmp → Bool =>
        fRem r₁ y₁))
    let Bad := Finset.univ.filter (fun r₁ : Fin mAmp → Bool =>
      ¬ (2 / 3 ≤ Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y₁ : Fin kAmp → Bool =>
        fRem r₁ y₁)))
    have htot_q : (Good.card : ℚ) + (Bad.card : ℚ) = (2 : ℚ) ^ mAmp := by
      have hnat : Good.card + Bad.card = 2 ^ mAmp := by
        rw [card_filter_add_card_filter_not, card_fin_bool]
      exact_mod_cast hnat
    have hBad_bound : (Bad.card : ℚ) / (2 : ℚ) ^ mAmp ≤ 3 / 64 := by
      have hsum_le :
          ∑ r₁ : Fin mAmp → Bool,
            Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y₁ : Fin kAmp → Bool =>
              fRem r₁ y₁) ≤
          (Good.card : ℚ) * 1 + (Bad.card : ℚ) * (2 / 3) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun r₁ : Fin mAmp → Bool =>
            2 / 3 ≤ Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩
              (fun y₁ : Fin kAmp → Bool => fRem r₁ y₁))]
        apply add_le_add
        · calc
            ∑ r₁ ∈ Good, _ ≤ ∑ _r₁ ∈ Good, (1 : ℚ) := by
              apply Finset.sum_le_sum
              intro r₁ _
              apply Finset.sup'_le
              intro y₁ _
              exact bellmanAMProb_le_one mAmp kAmp (d + 1) _
            _ = (Good.card : ℚ) * 1 := by rw [Finset.sum_const, nsmul_eq_mul]
        · calc
            ∑ r₁ ∈ Bad, _ ≤ ∑ _r₁ ∈ Bad, (2 / 3 : ℚ) := by
              apply Finset.sum_le_sum
              intro r₁ hr₁
              have hlt := (Finset.mem_filter.mp hr₁).2
              linarith
            _ = (Bad.card : ℚ) * (2 / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hden : (0 : ℚ) < (2 : ℚ) ^ mAmp := by positivity
      rw [hPamp_unfold, le_div_iff₀ hden] at hamp_c
      rw [div_le_iff₀ hden]
      linarith
    have hGood_lb : (61 / 64 : ℚ) * (2 : ℚ) ^ mAmp ≤ (Good.card : ℚ) := by
      have hden : (0 : ℚ) < (2 : ℚ) ^ mAmp := by positivity
      rw [div_le_iff₀ hden] at hBad_bound
      linarith
    rw [AMProtocol.absorbArthur_acceptProb]
    have hden : (0 : ℚ) < (2 : ℚ) ^ mAmp := by positivity
    rw [le_div_iff₀ hden]
    have hsum_good : (Good.card : ℚ) * (3 / 4) ≤
        ∑ r₁ : Fin mAmp → Bool, Qinner.existsSwap.acceptProb (x, r₁) := by
      calc
        (Good.card : ℚ) * (3 / 4) = ∑ _r₁ ∈ Good, (3 / 4 : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r₁ ∈ Good, Qinner.existsSwap.acceptProb (x, r₁) := by
          apply Finset.sum_le_sum
          intro r₁ hr₁
          have hsup : 2 / 3 ≤ Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩
              (fun y₁ : Fin kAmp → Bool => fRem r₁ y₁) :=
            (Finset.mem_filter.mp hr₁).2
          obtain ⟨y₁, _, hy₁⟩ := Finset.exists_mem_eq_sup'
            ⟨fun _ => false, Finset.mem_univ _⟩
            (fun y₁ : Fin kAmp → Bool => fRem r₁ y₁)
          apply Qinner.existsSwap_complete_pointwise
          exact ⟨y₁, (hIH x r₁ y₁).1 (by linarith)⟩
        _ ≤ ∑ r₁ : Fin mAmp → Bool, Qinner.existsSwap.acceptProb (x, r₁) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro r₁
          exact Qinner.existsSwap.acceptProb_nonneg (x, r₁)
    linarith
  · have hamp_s : (P.parMajority u).optProb x ≤ 1 / 64 :=
      le_trans (P.parMajority_sound_pointwise u hs) hu
    let Good := Finset.univ.filter (fun r₁ : Fin mAmp → Bool =>
      Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y₁ : Fin kAmp → Bool =>
        fRem r₁ y₁) ≤ 1 / 3)
    let Bad := Finset.univ.filter (fun r₁ : Fin mAmp → Bool =>
      ¬ (Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y₁ : Fin kAmp → Bool =>
        fRem r₁ y₁) ≤ 1 / 3))
    have hBad_bound : (Bad.card : ℚ) ≤ (3 / 64) * (2 : ℚ) ^ mAmp := by
      have hsum_ge : (Bad.card : ℚ) * (1 / 3) ≤
          ∑ r₁ : Fin mAmp → Bool,
            Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y₁ : Fin kAmp → Bool =>
              fRem r₁ y₁) := by
        calc
          (Bad.card : ℚ) * (1 / 3) = ∑ _r₁ ∈ Bad, (1 / 3 : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r₁ ∈ Bad,
                Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y₁ : Fin kAmp → Bool =>
                  fRem r₁ y₁) := by
            apply Finset.sum_le_sum
            intro r₁ hr₁
            have hgt := (Finset.mem_filter.mp hr₁).2
            linarith
          _ ≤ ∑ r₁ : Fin mAmp → Bool,
                Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y₁ : Fin kAmp → Bool =>
                  fRem r₁ y₁) := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro r₁
            exact le_trans (bellmanAMProb_nonneg mAmp kAmp (d + 1) _)
              (Finset.le_sup' (f := fun y₁ : Fin kAmp → Bool => fRem r₁ y₁)
                (Finset.mem_univ (fun _ => false)))
      have hden : (0 : ℚ) < (2 : ℚ) ^ mAmp := by positivity
      rw [hPamp_unfold, div_le_iff₀ hden] at hamp_s
      linarith
    rw [AMProtocol.absorbArthur_acceptProb]
    have hden : (0 : ℚ) < (2 : ℚ) ^ mAmp := by positivity
    rw [div_le_iff₀ hden]
    have hpart :
        ∑ r₁ : Fin mAmp → Bool, Qinner.existsSwap.acceptProb (x, r₁) =
          (∑ r₁ ∈ Good, Qinner.existsSwap.acceptProb (x, r₁)) +
          (∑ r₁ ∈ Bad, Qinner.existsSwap.acceptProb (x, r₁)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r₁ : Fin mAmp → Bool =>
          Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun y₁ : Fin kAmp → Bool =>
            fRem r₁ y₁) ≤ 1 / 3)]
    have hGood_le : ∑ r₁ ∈ Good, Qinner.existsSwap.acceptProb (x, r₁) ≤
        (Good.card : ℚ) * (1 / 4) := by
      calc
        ∑ r₁ ∈ Good, Qinner.existsSwap.acceptProb (x, r₁)
            ≤ ∑ _r₁ ∈ Good, (1 / 4 : ℚ) := by
              apply Finset.sum_le_sum
              intro r₁ hr₁
              have hsup := (Finset.mem_filter.mp hr₁).2
              apply Qinner.existsSwap_sound_pointwise
              intro y₁
              apply (hIH x r₁ y₁).2
              exact le_trans (Finset.le_sup'
                (f := fun y₁' : Fin kAmp → Bool => fRem r₁ y₁')
                (Finset.mem_univ y₁)) hsup
        _ = (Good.card : ℚ) * (1 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hBad_le : ∑ r₁ ∈ Bad, Qinner.existsSwap.acceptProb (x, r₁) ≤ (Bad.card : ℚ) * 1 := by
      calc
        ∑ r₁ ∈ Bad, Qinner.existsSwap.acceptProb (x, r₁)
            ≤ ∑ _r₁ ∈ Bad, (1 : ℚ) := by
              apply Finset.sum_le_sum
              intro r₁ _
              exact Qinner.existsSwap.acceptProb_le_one (x, r₁)
        _ = (Bad.card : ℚ) * 1 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hGood_card_le : (Good.card : ℚ) ≤ (2 : ℚ) ^ mAmp := by
      have hle : Good.card ≤ 2 ^ mAmp := by
        calc
          Good.card ≤ (Finset.univ : Finset (Fin mAmp → Bool)).card := Finset.card_filter_le _ _
          _ = 2 ^ mAmp := by rw [Finset.card_univ, card_fin_bool]
      exact_mod_cast hle
    linarith

/-- Pointwise soundness and completeness preservation of `collapseRounds`. -/
theorem collapseRounds_spec :
    ∀ (d m k : Nat) {α : Type} (P : AMRoundProtocol α (d + 1) m k) (x : α),
      (2 / 3 ≤ P.optProb x → 2 / 3 ≤ (collapseRounds d m k P).acceptProb x) ∧
      (P.optProb x ≤ 1 / 3 → (collapseRounds d m k P).acceptProb x ≤ 1 / 3)
  | 0, m, k, α, P, x => by
      change (2 / 3 ≤ P.optProb x → 2 / 3 ≤ P.toAM.acceptProb x) ∧
        (P.optProb x ≤ 1 / 3 → P.toAM.acceptProb x ≤ 1 / 3)
      rw [AMRoundProtocol.toAM_acceptProb]
      exact ⟨id, id⟩
  | d + 1, m, k, α, P, x => by
      have h89 : ((8 : ℚ) / 9) ^ 36 ≤ 1 / 64 := by
        have h36 : (36 : Nat) = 6 * 6 := rfl
        rw [h36, pow_mul]
        calc
          (((8 : ℚ) / 9) ^ 6) ^ 6 ≤ ((1 : ℚ) / 2) ^ 6 :=
            pow_le_pow_left₀ (by positivity) eight_ninths_pow_six_le_half 6
          _ = 1 / 64 := by norm_num
      let Prem : AMRoundProtocol ((α × (Fin (2 * 36 * m) → Bool)) × (Fin (2 * 36 * k) → Bool))
          (d + 1) (2 * 36 * m) (2 * 36 * k) :=
        { V := fun xry rs ys => (P.parMajority 36).V xry.1.1 (Fin.cons xry.1.2 rs) (Fin.cons xry.2 ys) }
      exact collapseRounds_step_spec 36 h89 P (collapseRounds d (2 * 36 * m) (2 * 36 * k) Prem)
        (fun x' r₁ y₁ => collapseRounds_spec d (2 * 36 * m) (2 * 36 * k) Prem ((x', r₁), y₁)) x

/-- **Constant-Round Arthur–Merlin Collapse (`AM[2(d+1)] = AM`, `bhz87_am_k_collapse_finite`):**
Every `(d + 1)`-exchange public-coin Arthur–Merlin protocol (`d + 1 ≥ 1`) collapses unconditionally
into a two-message `AMProtocol` deciding the exact same language. -/
theorem bhz87_am_k_collapse_finite {α : Type} {d m k : Nat} (P : AMRoundProtocol α (d + 1) m k)
    {L : α → Prop} (hP : P.Decides L) :
    (collapseRounds d m k P).Decides L := fun x =>
  ⟨fun hx => (collapseRounds_spec d m k P x).1 ((hP x).1 hx),
   fun hx => (collapseRounds_spec d m k P x).2 ((hP x).2 hx)⟩

end PNP.BHZ87ArthurMerlinAmplifyCore

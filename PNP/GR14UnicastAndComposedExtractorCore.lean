/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore
import PNP.GZ97ErrorReductionAndUniversalHashCore

/-!
# Conservative One-Way Unicast Protocols, Average Min-Entropy, and Inline GW97 Extractor

This module is the first of three modules formalizing Anat Ganor and Ran Raz,
*"Space Pseudorandom Generators by Communication Complexity Lower Bounds"*
(*APPROX-RANDOM 2014*, LIPIcs 28, pp. 692–703,
`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.692`), with `Corollary 20`'s high-min-entropy
strong extractor proved inline from Oded Goldreich and Avi Wigderson,
*"Tiny Families of Functions with Random Properties: A Quality–Size Trade-off for Hashing"*
(*ECCC TR94-002*, `https://eccc.weizmann.ac.il/report/1994/002/`).

## Contents

1. **Composed Functions & Conservative One-Way Unicast Protocols (`GR14 §1, Defs 1–2`):**
   - `composedPrefix`, `composedFn`, `composedExt`, and coordinate projections (`projBits`,
     `firstBit`).
   - Exact `ConservativeUnicastProtocol` matching GR14 Definition 1 and its Eq. (2) reduction for
     composed functions.
2. **Total-Variation Calculus (`GR14 §2.2, Props 5–6`):**
   - Bijection invariance, independent-product tensorization, and exact fiberwise `bindDist`
     expansion over `ℚ`.
3. **Average Min-Entropy & Average-Case Strong Extractors (`GR14 §2.4, Lemmas 12 & 14`):**
   - Pure-`ℚ` average max-probability `avgMaxProb D = ∑_y max_x D.p (x, y) = 2^{-H̃_∞(X | Y)}`.
   - **Lemma 12 (`gr14_lemma12_avgMinEntropy_chain`):** conditioning on `Y` taking at most `2 ^ ℓ`
     values loses at most `ℓ` bits of average min-entropy.
   - **Lemma 14 (`gr14_lemma14_strong_to_avgStrong`):** every `(p₀, ε)` strong extractor is an
     average-case `(p₀ · γ, ε + γ)` strong extractor via pure-`ℚ` Markov splitting.
4. **Rational Expander Smoothing (`GW97 App. A.2, Lemma 4`):**
   - Pure-`ℚ` proof via `GZ97ErrorReductionAndUniversalHashCore.walkOp_ratSpectralOp` and
     `qInner_sq_le` that one random step on a `lam`-spectral symmetric expander smooths any source
     of max probability `K / |V|` to `4 · tvDist(Y, U)² ≤ lam² · (K - 1) ≤ lam² · K`.
5. **Inline `GW97 §4.2` / `Lemma 4.3` High-Min-Entropy Strong Extractor:**
   - Combines `aghpExpander` (`GZ97`) on `Cube m` with `toeplitzHash` (`NisanZuckermanExtractorCore`)
     on `Fin d → Bool` and uniform seed padding `d + 4 * ℓ ≤ m`, closing GR14 Corollary 20's
     extractor requirement (`gr14BaseExt`, `gr14_cor20_baseExt_isStrongExtractor`) with zero
     black-boxes.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GR14UnicastAndComposedExtractorCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.GZ97ErrorReductionAndUniversalHashCore

/-! ## Section 1: Composed Functions and Conservative One-Way Unicast Protocols -/

section ComposedAndUnicast

/-- Canonical `Nonempty` instance for fixed-length bit vectors `Fin n → Bool`. -/
instance instNonemptyBits (n : Nat) : Nonempty (Fin n → Bool) := ⟨fun _ => false⟩

/-- Canonical `Nonempty` instance for `Fin k → Fin n → Bool`. -/
instance instNonemptyBlockVec (k n : Nat) : Nonempty (Fin k → Fin n → Bool) := ⟨fun _ _ => false⟩

/-- Iterative prefix composition `f^(i)(a₀, xs 0, …, xs (i - 1))` for `i ≤ k` (GR14 Def. 2). -/
def composedPrefix {B A : Type} (f : B → A → B) {k : Nat} (a₀ : B) (xs : Fin k → A) :
    (i : Nat) → i ≤ k → B
  | 0, _ => a₀
  | i + 1, hi => f (composedPrefix f a₀ xs i (Nat.le_of_lt hi)) (xs ⟨i, hi⟩)

/-- `k`-fold composition `f^(k)(a₀, xs)` of `f : B → A → B` (GR14 Def. 2). -/
def composedFn {B A : Type} (f : B → A → B) (k : Nat) (a₀ : B) (xs : Fin k → A) : B :=
  composedPrefix f a₀ xs k le_rfl

/-- `k`-fold composed extractor `Ext^(k) : {0,1}^m × ({0,1}^n)^k → {0,1}^m` (GR14 §1.1). -/
abbrev composedExt {m n : Nat}
    (Ext : (Fin m → Bool) → (Fin n → Bool) → (Fin m → Bool)) (k : Nat)
    (a₀ : Fin m → Bool) (xs : Fin k → Fin n → Bool) : Fin m → Bool :=
  composedFn Ext k a₀ xs

/-- Coordinate projection `x_S : Fin m' → Bool` of `x : Fin m → Bool` onto indices `S` (GR14 §2.1). -/
def projBits {m m' : Nat} (S : Fin m' → Fin m) (x : Fin m → Bool) : Fin m' → Bool :=
  fun i => x (S i)

/-- Single-bit first-coordinate projection `f₁(x)` for `0 < m` (GR14 §2.1 & §4). -/
def firstBit {m : Nat} (hm : 0 < m) (x : Fin m → Bool) : Bool :=
  x ⟨0, hm⟩

/-- Suffix tuple `(xs i, xs (i + 1), …, xs (k - 1))` of `xs : Fin k → A`. -/
def suffixInputs {A : Type} {k : Nat} (xs : Fin k → A) (i : Nat) : Fin (k - i) → A :=
  fun j => xs ⟨i + j.val, by omega⟩

/-- Splices the first `i` coordinates of `xs` with a replacement suffix `zs : Fin (k - i) → A`. -/
def spliceInputs {A : Type} {k : Nat} (xs : Fin k → A) (i : Nat) (zs : Fin (k - i) → A) :
    Fin k → A :=
  fun j => if h : j.val < i then xs j else zs ⟨j.val - i, by omega⟩

/-- Partial function `f_i(z_i, …, z_{k-1}) = f(b, a_0, …, a_{i-1}, z_i, …, z_{k-1})` visible to
player `i` before a conservative protocol begins (GR14 Def. 1, item 1). -/
def partialFnAt {B A : Type} {k : Nat} (f : B → (Fin k → A) → B) (b : B)
    (xs : Fin k → A) (i : Nat) : (Fin (k - i) → A) → B :=
  fun zs => f b (spliceInputs xs i zs)

/-- `composedPrefix` at step `0` is `a₀`. -/
@[simp] theorem composedPrefix_zero {B A : Type} (f : B → A → B) {k : Nat}
    (a₀ : B) (xs : Fin k → A) :
    composedPrefix f a₀ xs 0 (Nat.zero_le k) = a₀ := rfl

/-- `composedPrefix` step recurrence. -/
@[simp] theorem composedPrefix_succ {B A : Type} (f : B → A → B) {k : Nat}
    (a₀ : B) (xs : Fin k → A) (i : Nat) (hi : i + 1 ≤ k) :
    composedPrefix f a₀ xs (i + 1) hi =
      f (composedPrefix f a₀ xs i (Nat.le_of_lt hi)) (xs ⟨i, hi⟩) := rfl

/-- `composedPrefix` depends only on the first `i` entries of `xs`. -/
theorem composedPrefix_congr {B A : Type} (f : B → A → B) {k : Nat}
    (a₀ : B) (xs ys : Fin k → A) (i : Nat) (hi : i ≤ k)
    (h : ∀ j : Fin k, j.val < i → xs j = ys j) :
    composedPrefix f a₀ xs i hi = composedPrefix f a₀ ys i hi := by
  induction i with
  | zero => rfl
  | succ i ih =>
      simp only [composedPrefix_succ]
      rw [ih (Nat.le_of_lt hi) (fun j hj => h j (Nat.lt_succ_of_lt hj)),
        h ⟨i, hi⟩ (Nat.lt_succ_self i)]

/-- Shifting `composedPrefix` past prefix length `i`: running `j` additional steps from
`composedPrefix f a₀ xs i hi` on `suffixInputs xs i` agrees with `composedPrefix f a₀ xs (i + j)`. -/
theorem composedPrefix_shift {B A : Type} (f : B → A → B) {k : Nat}
    (a₀ : B) (xs : Fin k → A) (i : Nat) (hi : i ≤ k) :
    ∀ (j : Nat) (hj : j ≤ k - i),
      composedPrefix f (composedPrefix f a₀ xs i hi) (suffixInputs xs i) j hj =
        composedPrefix f a₀ xs (i + j) (by omega)
  | 0, _ => rfl
  | j + 1, hj => by
      simp only [composedPrefix_succ]
      rw [composedPrefix_shift f a₀ xs i hi j (Nat.le_of_lt hj)]
      rfl

/-- **Conservative Decomposition for Composed Functions (GR14 §1, p. 694):**
For `f = composedFn Ext k`, player `i`'s partial function `partialFnAt (composedFn Ext k) a₀ xs i`
is determined solely by `v = composedPrefix Ext a₀ xs i hi`. -/
theorem composedFn_partialFnAt_eq {B A : Type} (f : B → A → B) {k : Nat}
    (a₀ : B) (xs : Fin k → A) (i : Nat) (hi : i ≤ k) :
    partialFnAt (composedFn f k) a₀ xs i =
      fun zs : Fin (k - i) → A => composedFn f (k - i) (composedPrefix f a₀ xs i hi) zs := by
  funext zs
  dsimp only [partialFnAt, composedFn]
  have hpre : composedPrefix f a₀ (spliceInputs xs i zs) i hi = composedPrefix f a₀ xs i hi :=
    composedPrefix_congr f a₀ _ _ i hi fun j hj => by simp [spliceInputs, hj]
  have hsuf : suffixInputs (spliceInputs xs i zs) i = zs := by
    funext j
    dsimp only [suffixInputs, spliceInputs]
    have hnot : ¬ (i + j.val < i) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1
    exact Fin.ext (by dsimp only; omega)
  have hsh := composedPrefix_shift f a₀ (spliceInputs xs i zs) i hi (k - i) le_rfl
  rw [hpre, hsuf] at hsh
  have hadd : i + (k - i) = k := by omega
  have hcast : ∀ (n₁ n₂ : Nat) (hn : n₁ = n₂) (h1 : n₁ ≤ k) (h2 : n₂ ≤ k),
      composedPrefix f a₀ (spliceInputs xs i zs) n₁ h1 =
        composedPrefix f a₀ (spliceInputs xs i zs) n₂ h2 := by
    intro n₁ n₂ hn h1 h2; subst hn; rfl
  exact (hcast _ _ hadd (by omega) le_rfl) ▸ hsh.symm

/-- **Conservative One-Way Unicast Communication Protocol (GR14 Definition 1):**
A deterministic `k`-party protocol with respect to `f : B → (Fin k → A) → B` where players speak
in order `0, 1, …, k - 1`, each intermediate message has fixed length `msgLen` (`L(P)`) and is
visible only to the next player, and before speaking player `i` sees only the suffix inputs
`a_{i+1}, …, a_{k-1}`, the previous message `M_{i-1}`, and the partial function `partialFnAt f b xs i`. -/
structure ConservativeUnicastProtocol (k : Nat) (B A Out : Type)
    (f : B → (Fin k → A) → B) where
  -- Fixed bit-length `L(P)` of each intermediate message `M_1, …, M_{k-1}`.
  msgLen : Nat
  -- Transition of player `i` producing message `M_{i+1}` from suffix, previous message, and `f_i`.
  send : (i : Fin k) → (Fin (k - (i.val + 1)) → A) → (Fin msgLen → Bool) →
    ((Fin (k - i.val) → A) → B) → (Fin msgLen → Bool)
  -- Final output of player `k - 1` (for `0 < k`) from `M_{k-1}` and `f_{k-1}`.
  output : (Fin msgLen → Bool) → ((Fin (k - (k - 1)) → A) → B) → Out

/-- Intermediate message `M_i ∈ {0,1}^{msgLen}` after `i ≤ k` steps of protocol `P`, starting from
`M_0 = 0^{msgLen}` (GR14 Eq. (2)). -/
def ConservativeUnicastProtocol.msgAt {k : Nat} {B A Out : Type} {f : B → (Fin k → A) → B}
    (P : ConservativeUnicastProtocol k B A Out f) (b : B) (xs : Fin k → A) :
    (i : Nat) → i ≤ k → (Fin P.msgLen → Bool)
  | 0, _ => fun _ => false
  | i + 1, hi =>
      P.send ⟨i, hi⟩ (suffixInputs xs (i + 1))
        (P.msgAt b xs i (Nat.le_of_lt hi)) (partialFnAt f b xs i)

/-- Final output `M_k : Out` of a `k`-party conservative one-way unicast protocol (`0 < k`). -/
def ConservativeUnicastProtocol.eval {k : Nat} {B A Out : Type} {f : B → (Fin k → A) → B}
    (P : ConservativeUnicastProtocol k B A Out f) (hk : 0 < k) (b : B) (xs : Fin k → A) : Out :=
  P.output (P.msgAt b xs (k - 1) (by omega)) (partialFnAt f b xs (k - 1))

/-- **GR14 Equation (2) for Intermediate Messages:** for `f = composedFn Ext k`, player `i`'s
message `M_{i+1}` is a deterministic function of `(suffixInputs xs (i + 1), M_i, Ext^(i))`. -/
theorem ConservativeUnicastProtocol.msgAt_succ_composed {k : Nat} {B A Out : Type}
    {Ext : B → A → B} (P : ConservativeUnicastProtocol k B A Out (composedFn Ext k))
    (a₀ : B) (xs : Fin k → A) (i : Nat) (hi : i + 1 ≤ k) :
    P.msgAt a₀ xs (i + 1) hi =
      P.send ⟨i, hi⟩ (suffixInputs xs (i + 1)) (P.msgAt a₀ xs i (Nat.le_of_lt hi))
        (fun zs => composedFn Ext (k - i) (composedPrefix Ext a₀ xs i (Nat.le_of_lt hi)) zs) := by
  dsimp only [ConservativeUnicastProtocol.msgAt]
  rw [composedFn_partialFnAt_eq Ext a₀ xs i (Nat.le_of_lt hi)]

/-- **GR14 Equation (2) for the Final Output:** for `f = composedFn Ext k` (`0 < k`), the output
`P.eval hk a₀ xs` is a deterministic function of `(M_{k-1}, Ext^(k-1))`. -/
theorem ConservativeUnicastProtocol.eval_composed {k : Nat} {B A Out : Type}
    {Ext : B → A → B} (P : ConservativeUnicastProtocol k B A Out (composedFn Ext k))
    (hk : 0 < k) (a₀ : B) (xs : Fin k → A) :
    P.eval hk a₀ xs =
      P.output (P.msgAt a₀ xs (k - 1) (by omega))
        (fun zs => composedFn Ext (k - (k - 1))
          (composedPrefix Ext a₀ xs (k - 1) (by omega)) zs) := by
  dsimp only [ConservativeUnicastProtocol.eval]
  rw [composedFn_partialFnAt_eq Ext a₀ xs (k - 1) (by omega)]

end ComposedAndUnicast

/-! ## Section 2: Total-Variation Distance Identities (GR14 Props. 5–6) -/

section TVCalculus

/-- Bijections preserve total-variation distance exactly. -/
theorem tvDist_mapDist_equiv {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (P Q : Dist α) :
    tvDist (mapDist e P) (mapDist e Q) = tvDist P Q := by
  unfold tvDist l1Dist
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp : (mapDist e P).p (e a) = P.p a := by
    dsimp only [mapDist]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne
      have hne' : e a' ≠ e a := fun h => hne (e.injective h)
      simp [hne']
    · intro hm; exact absurd (Finset.mem_univ a) hm
  have hq : (mapDist e Q).p (e a) = Q.p a := by
    dsimp only [mapDist]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne
      have hne' : e a' ≠ e a := fun h => hne (e.injective h)
      simp [hne']
    · intro hm; exact absurd (Finset.mem_univ a) hm
  rw [hp, hq]

/-- Appending an independent right factor `R` leaves `tvDist` unchanged. -/
theorem tvDist_prodDist_right {α β : Type} [Fintype α] [Fintype β]
    (P Q : Dist α) (R : Dist β) :
    tvDist (prodDist P R) (prodDist Q R) = tvDist P Q := by
  unfold tvDist l1Dist
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ b : β, |(prodDist P R).p (a, b) - (prodDist Q R).p (a, b)| =
      |P.p a - Q.p a| * R.p b := fun b => by
    dsimp only [prodDist]
    rw [← sub_mul, abs_mul, abs_of_nonneg (R.nonneg b)]
  simp_rw [h1, ← Finset.mul_sum, R.sum_one, mul_one]

/-- Prepending an independent left factor `R` leaves `tvDist` unchanged. -/
theorem tvDist_prodDist_left {α β : Type} [Fintype α] [Fintype β]
    (R : Dist α) (P Q : Dist β) :
    tvDist (prodDist R P) (prodDist R Q) = tvDist P Q := by
  unfold tvDist l1Dist
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : ∀ a : α, |(prodDist R P).p (a, b) - (prodDist R Q).p (a, b)| =
      R.p a * |P.p b - Q.p b| := fun a => by
    dsimp only [prodDist]
    rw [← mul_sub, abs_mul, abs_of_nonneg (R.nonneg a)]
  simp_rw [h1, ← Finset.sum_mul, R.sum_one, one_mul]

/-- Exact fiberwise expansion of `tvDist` between two `bindDist` joints sharing base `D`. -/
theorem tvDist_bindDist_eq_sum {α β : Type} [Fintype α] [Fintype β]
    (D : Dist α) (K₁ K₂ : α → Dist β) :
    tvDist (bindDist D K₁) (bindDist D K₂) = ∑ a : α, D.p a * tvDist (K₁ a) (K₂ a) := by
  unfold tvDist l1Dist
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ b : β, |(bindDist D K₁).p (a, b) - (bindDist D K₂).p (a, b)| =
      D.p a * |(K₁ a).p b - (K₂ a).p b| := fun b => by
    dsimp only [bindDist]
    rw [← mul_sub, abs_mul, abs_of_nonneg (D.nonneg a)]
  simp_rw [h1, ← Finset.mul_sum]
  ring

/-- Pushing forward a `bindDist` fiberwise along `f a : β → γ`. -/
theorem mapDist_bindDist_fiber {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (D : Dist α) (K : α → Dist β) (f : α → β → γ) :
    mapDist (fun p : α × β => (p.1, f p.1 p.2)) (bindDist D K) =
      bindDist D (fun a => mapDist (f a) (K a)) := by
  ext ⟨a, c⟩
  dsimp only [mapDist, bindDist]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a' : α,
      (∑ b : β, if (a', f a' b) = (a, c) then D.p a' * (K a').p b else 0) =
      if a' = a then D.p a * ∑ b : β, if f a b = c then (K a).p b else 0 else 0 := by
    intro a'
    by_cases ha : a' = a
    · subst ha
      simp only [↓reduceIte, Prod.mk.injEq, true_and, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    · simp only [ha, ↓reduceIte, Prod.mk.injEq, false_and, Finset.sum_const_zero]
  simp_rw [h1, Finset.sum_ite_eq']
  simp

/-- **GR14 Proposition 6 (Dropping a Side Variable):**
Projecting away the first coordinate never increases `tvDist`. -/
theorem tvDist_drop_first_coord_le {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (P Q : Dist (α × β × γ)) :
    tvDist (mapDist (fun t : α × β × γ => t.2) P) (mapDist (fun t : α × β × γ => t.2) Q) ≤
      tvDist P Q :=
  tvDist_mapDist_le (fun t : α × β × γ => t.2) P Q

end TVCalculus

/-! ## Section 3: Average Min-Entropy, Strong Extractors, and GR14 Lemmas 12 & 14 -/

section AvgMinEntropyAndLemmas12_14

/-- Maximum joint mass in the `y`-fiber: `max_{x ∈ α} J.p (x, y)`. -/
def maxFiberProb {α β : Type} [Fintype α] [Fintype β] [Nonempty α] (J : Dist (α × β)) (y : β) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : α => J.p (x, y))

/-- Pure-`ℚ` average max-probability `∑_{y ∈ β} max_{x ∈ α} J.p (x, y) = 2^{-H̃_∞(X | Y)}`
(GR14 Definition 11, avoiding logarithms and division by zero). -/
def avgMaxProb {α β : Type} [Fintype α] [Nonempty α] [Fintype β] (J : Dist (α × β)) : ℚ :=
  ∑ y : β, maxFiberProb J y

/-- Average min-entropy lower bound in rational form: `2^{-H̃_∞(X | Y)} ≤ pMax`. -/
def HasAvgMinEntropyRat {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    (J : Dist (α × β)) (pMax : ℚ) : Prop :=
  avgMaxProb J ≤ pMax

/-- Dyadic average min-entropy lower bound `H̃_∞(X | Y) ≥ t`. -/
def HasAvgMinEntropy {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    (J : Dist (α × β)) (t : Nat) : Prop :=
  HasAvgMinEntropyRat J ((1 : ℚ) / (2 : ℚ) ^ t)

/-- `J.p (x, y) ≤ maxFiberProb J y` for every `x`. -/
theorem le_maxFiberProb {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (J : Dist (α × β)) (x : α) (y : β) :
    J.p (x, y) ≤ maxFiberProb J y :=
  Finset.le_sup' (fun x' : α => J.p (x', y)) (Finset.mem_univ x)

/-- Upper bound criterion for `maxFiberProb J y`. -/
theorem maxFiberProb_le {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (J : Dist (α × β)) (y : β) {c : ℚ} (hc : ∀ x : α, J.p (x, y) ≤ c) :
    maxFiberProb J y ≤ c :=
  Finset.sup'_le _ _ fun x _ => hc x

/-- `maxFiberProb J y` is nonnegative. -/
theorem maxFiberProb_nonneg {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (J : Dist (α × β)) (y : β) : 0 ≤ maxFiberProb J y := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  exact le_trans (J.nonneg (x₀, y)) (le_maxFiberProb J x₀ y)

/-- `avgMaxProb J` is nonnegative. -/
theorem avgMaxProb_nonneg {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    (J : Dist (α × β)) : 0 ≤ avgMaxProb J :=
  Finset.sum_nonneg fun y _ => maxFiberProb_nonneg J y

/-- For an independent product `prodDist D₁ D₂`, if `HasMaxProb D₁ pMax` then
`avgMaxProb (prodDist D₁ D₂) ≤ pMax`. -/
theorem avgMaxProb_prodDist_le {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    (D₁ : Dist α) (D₂ : Dist β) {pMax : ℚ} (hmax : HasMaxProb D₁ pMax) :
    avgMaxProb (prodDist D₁ D₂) ≤ pMax := by
  unfold avgMaxProb
  calc
    ∑ y : β, maxFiberProb (prodDist D₁ D₂) y
        ≤ ∑ y : β, pMax * D₂.p y := by
          refine Finset.sum_le_sum fun y _ => maxFiberProb_le _ y fun x => ?_
          exact mul_le_mul_of_nonneg_right (hmax x) (D₂.nonneg y)
    _ = pMax * ∑ y : β, D₂.p y := (Finset.mul_sum _ _ _).symm
    _ = pMax := by rw [D₂.sum_one, mul_one]

/-- Exact average max-probability for uniform `X` independent of `Y`: `avgMaxProb ≤ 1 / |α|`. -/
theorem avgMaxProb_prodDist_unif {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    (D₂ : Dist β) :
    avgMaxProb (prodDist (unifDist α) D₂) ≤ (Fintype.card α : ℚ)⁻¹ :=
  avgMaxProb_prodDist_le (unifDist α) D₂ fun _ => le_rfl

/-- Associativity equivalence `α × (β × γ) ≃ (α × β) × γ`. -/
def prodAssocLeft (α β γ : Type) : α × (β × γ) ≃ (α × β) × γ where
  toFun t := ((t.1, t.2.1), t.2.2)
  invFun t := (t.1.1, (t.1.2, t.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **GR14 Lemma 12 (Average Min-Entropy Chain Rule):**
For any joint distribution `J : Dist (α × (β × γ))` of `(X, (Y, Z))`:
1. `avgMaxProb J ≤ |β| * avgMaxProb (mapDist (prodAssocLeft α β γ) J)`, and
2. `avgMaxProb (mapDist (prodAssocLeft α β γ) J) ≤ avgMaxProb (mapDist (fun t => (t.1, t.2.2)) J)`. -/
theorem gr14_lemma12_avgMinEntropy_chain {α β γ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty β]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (J : Dist (α × (β × γ))) :
    avgMaxProb J ≤ (Fintype.card β : ℚ) * avgMaxProb (mapDist (prodAssocLeft α β γ) J) ∧
    avgMaxProb (mapDist (prodAssocLeft α β γ) J) ≤
      avgMaxProb (mapDist (fun t : α × (β × γ) => (t.1, t.2.2)) J) := by
  have hassoc_p : ∀ x y z, (mapDist (prodAssocLeft α β γ) J).p ((x, y), z) = J.p (x, (y, z)) := by
    intro x y z
    dsimp only [mapDist]
    rw [Finset.sum_eq_single (x, (y, z))]
    · simp [prodAssocLeft]
    · intro t _ hne
      have hne' : prodAssocLeft α β γ t ≠ ((x, y), z) :=
        fun h => hne ((prodAssocLeft α β γ).injective h)
      simp [hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hdrop_p : ∀ x z,
      (mapDist (fun t : α × (β × γ) => (t.1, t.2.2)) J).p (x, z) = ∑ y : β, J.p (x, (y, z)) := by
    intro x z
    dsimp only [mapDist]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x' : α,
        (∑ yz : β × γ, if (x', yz.2) = (x, z) then J.p (x', yz) else 0) =
        if x' = x then ∑ y : β, J.p (x, (y, z)) else 0 := by
      intro x'
      by_cases hx : x' = x
      · subst hx
        simp only [↓reduceIte, Prod.mk.injEq, true_and]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [Finset.sum_ite_eq']
      · simp only [hx, ↓reduceIte, Prod.mk.injEq, false_and, Finset.sum_const_zero]
    simp_rw [h1, Finset.sum_ite_eq']
    simp
  constructor
  · unfold avgMaxProb
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => ?_
    calc
      ∑ y : β, maxFiberProb J (y, z)
          ≤ ∑ _y : β, maxFiberProb (mapDist (prodAssocLeft α β γ) J) z := by
            refine Finset.sum_le_sum fun y _ => maxFiberProb_le J (y, z) fun x => ?_
            rw [← hassoc_p x y z]
            exact le_maxFiberProb (mapDist (prodAssocLeft α β γ) J) (x, y) z
      _ = (Fintype.card β : ℚ) * maxFiberProb (mapDist (prodAssocLeft α β γ) J) z := by
            simp [Finset.sum_const, nsmul_eq_mul]
  · unfold avgMaxProb
    refine Finset.sum_le_sum fun z _ => maxFiberProb_le _ z fun ⟨x, y⟩ => ?_
    rw [hassoc_p x y z]
    have hle_sum : J.p (x, (y, z)) ≤ ∑ y' : β, J.p (x, (y', z)) :=
      Finset.single_le_sum (fun y' _ => J.nonneg (x, (y', z))) (Finset.mem_univ y)
    rw [← hdrop_p x z] at hle_sum
    exact le_trans hle_sum (le_maxFiberProb _ x z)

/-- **GR14 Lemma 12 Corollary (Bounded-Cardinality Conditioning):**
If `|β| ≤ 2 ^ ℓ`, then `avgMaxProb J ≤ 2 ^ ℓ * avgMaxProb (X, Z)`. -/
theorem gr14_lemma12_le_two_pow {α β γ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty β]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (J : Dist (α × (β × γ))) {ℓ : Nat} (hcard : Fintype.card β ≤ 2 ^ ℓ) :
    avgMaxProb J ≤
      (2 : ℚ) ^ ℓ * avgMaxProb (mapDist (fun t : α × (β × γ) => (t.1, t.2.2)) J) := by
  obtain ⟨h1, h2⟩ := gr14_lemma12_avgMinEntropy_chain J
  have hβ : (Fintype.card β : ℚ) ≤ (2 : ℚ) ^ ℓ := by exact_mod_cast hcard
  calc
    avgMaxProb J ≤ (Fintype.card β : ℚ) * avgMaxProb (mapDist (prodAssocLeft α β γ) J) := h1
    _ ≤ (2 : ℚ) ^ ℓ * avgMaxProb (mapDist (prodAssocLeft α β γ) J) :=
          mul_le_mul_of_nonneg_right hβ (avgMaxProb_nonneg _)
    _ ≤ (2 : ℚ) ^ ℓ * avgMaxProb (mapDist (fun t : α × (β × γ) => (t.1, t.2.2)) J) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Rational strong extractor predicate (GR14 Def. 10): for every source `D` with
`HasMaxProb D pMax`, `(S, Ext S X)` is `ε`-close in `tvDist` to uniform on `σ × γ`. -/
def IsStrongExtractorRat {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    (Ext : σ → α → γ) (pMax ε : ℚ) : Prop :=
  ∀ D : Dist α, HasMaxProb D pMax → tvDist (lhlJointDist Ext D) (unifDist (σ × γ)) ≤ ε

/-- Dyadic `(t, ε)` strong extractor predicate (GR14 Def. 10): `H_∞(X) ≥ t` implies
`tvDist (S, Ext S X) U ≤ ε`. -/
def IsStrongExtractor {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    (Ext : σ → α → γ) (t : Nat) (ε : ℚ) : Prop :=
  IsStrongExtractorRat Ext ((1 : ℚ) / (2 : ℚ) ^ t) ε

/-- Joint distribution `(I, (S, Ext S W))` for side information `(W, I) ~ J` and uniform seed `S`. -/
def avgExtJointDist {σ α γ ι : Type} [Fintype σ] [Fintype α] [Fintype γ] [Fintype ι]
    [Nonempty σ] [DecidableEq σ] [DecidableEq γ] [DecidableEq ι]
    (Ext : σ → α → γ) (J : Dist (α × ι)) : Dist (ι × (σ × γ)) :=
  mapDist (fun p : (α × ι) × σ => (p.1.2, (p.2, Ext p.2 p.1.1))) (prodDist J (unifDist σ))

/-- Target distribution `(I, U_{σ × γ})` with independent uniform `(S, U)`. -/
def avgExtTargetDist {σ α γ ι : Type} [Fintype σ] [Fintype α] [Fintype γ] [Fintype ι]
    [Nonempty σ] [Nonempty γ] [DecidableEq ι]
    (J : Dist (α × ι)) : Dist (ι × (σ × γ)) :=
  prodDist (marginalSnd J) (unifDist (σ × γ))

/-- Average-case strong extractor predicate (GR14 Def. 13). -/
def IsAvgStrongExtractorRat {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty α] [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    (Ext : σ → α → γ) (pMax ε : ℚ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (J : Dist (α × ι)),
    HasAvgMinEntropyRat J pMax →
    tvDist (avgExtJointDist Ext J) (avgExtTargetDist (σ := σ) (γ := γ) J) ≤ ε

/-- Exact fiber decomposition of `avgExtJointDist Ext J` as `bindDist (marginalSnd J)`. -/
private theorem avgExtJointDist_eq_bindDist {σ α γ ι : Type}
    [Fintype σ] [Fintype α] [Fintype γ] [Fintype ι]
    [Nonempty σ] [Nonempty α] [Nonempty γ]
    [DecidableEq σ] [DecidableEq α] [DecidableEq γ] [DecidableEq ι]
    (Ext : σ → α → γ) (J : Dist (α × ι)) :
    avgExtJointDist Ext J =
      bindDist (marginalSnd J) (fun i =>
        if h : 0 < (marginalSnd J).p i then lhlJointDist Ext (condSndFiber J i h)
        else unifDist (σ × γ)) := by
  ext ⟨i, s, y⟩
  dsimp only [avgExtJointDist, mapDist, prodDist, bindDist]
  rw [Fintype.sum_prod_type]
  have hstep : ∀ p : α × ι,
      (∑ s' : σ, if (p.2, (s', Ext s' p.1)) = (i, (s, y))
        then J.p p * (unifDist σ).p s' else 0) =
      if p.2 = i ∧ Ext s p.1 = y then J.p p * (unifDist σ).p s else 0 := by
    intro p
    rw [Finset.sum_eq_single s]
    · by_cases h : p.2 = i ∧ Ext s p.1 = y <;> simp [h]
    · intro s' _ hne
      have : ¬ (p.2, (s', Ext s' p.1)) = (i, (s, y)) := by
        intro heq; apply hne
        exact (Prod.mk.inj (Prod.mk.inj heq).2).1
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ s) hm
  simp_rw [hstep]
  rw [Fintype.sum_prod_type]
  have hsum_i : ∀ x : α,
      (∑ i' : ι, if i' = i ∧ Ext s x = y then J.p (x, i') * (unifDist σ).p s else 0) =
      if Ext s x = y then J.p (x, i) * (unifDist σ).p s else 0 := by
    intro x
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  simp_rw [hsum_i]
  by_cases hi : 0 < (marginalSnd J).p i
  · simp only [hi, ↓reduceDIte]
    have hlhl : (lhlJointDist Ext (condSndFiber J i hi)).p (s, y) =
        ∑ x : α, if Ext s x = y then (condSndFiber J i hi).p x * (unifDist σ).p s else 0 := by
      dsimp only [lhlJointDist, mapDist, prodDist]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Prod.mk.injEq, true_and]
        split_ifs <;> ring
      · intro s' _ hne
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ s) hm
    rw [hlhl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · dsimp only [condSndFiber]
      have hne : (marginalSnd J).p i ≠ 0 := ne_of_gt hi
      field_simp [hne]
    · ring
  · simp only [hi, ↓reduceDIte]
    have h0 : (marginalSnd J).p i = 0 := le_antisymm (not_lt.mp hi) ((marginalSnd J).nonneg i)
    rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs
    · have hle : J.p (x, i) ≤ (marginalSnd J).p i := by
        rw [marginalSnd_apply]
        exact Finset.single_le_sum (fun x' _ => J.nonneg (x', i)) (Finset.mem_univ x)
      have hx0 : J.p (x, i) = 0 := le_antisymm (h0 ▸ hle) (J.nonneg (x, i))
      rw [hx0, zero_mul]
    · rfl

/-- **GR14 Lemma 14 (Average-Case Strong Extractor from Worst-Case Strong Extractor):**
For any `p₀ > 0`, `ε ≥ 0`, and `γErr : ℚ`, if `Ext` is a `(p₀, ε)` strong extractor, then `Ext` is
also an average-case `(p₀ * γErr, ε + γErr)` strong extractor. -/
theorem gr14_lemma14_strong_to_avgStrong {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty α] [Nonempty γ]
    [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
    (Ext : σ → α → γ) {p₀ ε γErr : ℚ} (hp₀ : 0 < p₀) (hε : 0 ≤ ε)
    (hExt : IsStrongExtractorRat Ext p₀ ε) :
    IsAvgStrongExtractorRat Ext (p₀ * γErr) (ε + γErr) := by
  intro ι _ _ J hAvg
  classical
  have htarget : avgExtTargetDist (σ := σ) (γ := γ) J =
      bindDist (marginalSnd J) (fun _ => unifDist (σ × γ)) := rfl
  rw [avgExtJointDist_eq_bindDist Ext J, htarget, tvDist_bindDist_eq_sum]
  let bad : ι → Prop := fun i => p₀ * (marginalSnd J).p i < maxFiberProb J i
  have hbad_sum : ∑ i : ι, (if bad i then (marginalSnd J).p i else 0) ≤ γErr := by
    have hmul : p₀ * ∑ i : ι, (if bad i then (marginalSnd J).p i else 0) ≤ avgMaxProb J := by
      rw [Finset.mul_sum]
      unfold avgMaxProb
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hb : bad i
      · simp only [hb, ↓reduceIte]; exact le_of_lt hb
      · simp only [hb, ↓reduceIte, mul_zero]; exact maxFiberProb_nonneg J i
    exact le_of_mul_le_mul_left (le_trans hmul hAvg) hp₀
  calc
    ∑ i : ι, (marginalSnd J).p i *
        tvDist (if h : 0 < (marginalSnd J).p i then lhlJointDist Ext (condSndFiber J i h)
          else unifDist (σ × γ)) (unifDist (σ × γ))
        ≤ ∑ i : ι, ((marginalSnd J).p i * ε +
            (if bad i then (marginalSnd J).p i else 0)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hb : bad i
          · simp only [hb, ↓reduceIte]
            have h1 : (marginalSnd J).p i *
                tvDist (if h : 0 < (marginalSnd J).p i then lhlJointDist Ext (condSndFiber J i h)
                  else unifDist (σ × γ)) (unifDist (σ × γ)) ≤ (marginalSnd J).p i * 1 :=
              mul_le_mul_of_nonneg_left (tvDist_le_one _ _) ((marginalSnd J).nonneg i)
            have h2 : 0 ≤ (marginalSnd J).p i * ε := mul_nonneg ((marginalSnd J).nonneg i) hε
            linarith
          · simp only [hb, ↓reduceIte, add_zero]
            by_cases hi : 0 < (marginalSnd J).p i
            · simp only [hi, ↓reduceDIte]
              refine mul_le_mul_of_nonneg_left (hExt (condSndFiber J i hi) ?_) (le_of_lt hi)
              intro x
              dsimp only [condSndFiber]
              rw [div_le_iff₀ hi]
              exact le_trans (le_maxFiberProb J x i) (not_lt.mp hb)
            · have h0 : (marginalSnd J).p i = 0 :=
                le_antisymm (not_lt.mp hi) ((marginalSnd J).nonneg i)
              simp [h0]
    _ = (∑ i : ι, (marginalSnd J).p i) * ε +
          ∑ i : ι, (if bad i then (marginalSnd J).p i else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ ε + γErr := by
          rw [(marginalSnd J).sum_one, one_mul]
          linarith

/-- Dyadic specialization of GR14 Lemma 14: every `(t, ε)` strong extractor is an average-case
`(γErr / 2 ^ t, ε + γErr)` strong extractor. -/
theorem gr14_lemma14_dyadic {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty α] [Nonempty γ]
    [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
    (Ext : σ → α → γ) {t : Nat} {ε γErr : ℚ} (hε : 0 ≤ ε)
    (hExt : IsStrongExtractor Ext t ε) :
    IsAvgStrongExtractorRat Ext (γErr / (2 : ℚ) ^ t) (ε + γErr) := by
  intro ι _ _ J hAvg
  have hAvg' : HasAvgMinEntropyRat J (((1 : ℚ) / (2 : ℚ) ^ t) * γErr) := by
    have heq : ((1 : ℚ) / (2 : ℚ) ^ t) * γErr = γErr / (2 : ℚ) ^ t := by ring
    rwa [heq]
  exact gr14_lemma14_strong_to_avgStrong Ext (by positivity : (0 : ℚ) < 1 / (2 : ℚ) ^ t)
    hε hExt J hAvg'

end AvgMinEntropyAndLemmas12_14

/-! ## Section 4: Pure-`ℚ` Expander Smoothing Lemma (GW97 Appendix A.2, Lemma 4) -/

section ExpanderSmoothing

/-- One random step on `G : WalkGraph V L` from source distribution `X : Dist V`. -/
def walkStepDist {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty L]
    (G : WalkGraph V L) (X : Dist V) : Dist V :=
  mapDist (fun p : V × L => G.nbr p.1 p.2) (prodDist X (unifDist L))

/-- For an involutive-edge `WalkGraph` (`G.nbr (G.nbr u e) e = u`, such as any Cayley graph on
`Cube m`), the point mass `(walkStepDist G X).p v` equals `(walkOp G X.p) v`. -/
theorem walkStepDist_apply_eq_walkOp {V L : Type} [Fintype V] [Fintype L] [DecidableEq V]
    [Nonempty L] (G : WalkGraph V L) (hinv : ∀ u e, G.nbr (G.nbr u e) e = u)
    (X : Dist V) (v : V) :
    (walkStepDist G X).p v = walkOp G X.p v := by
  dsimp only [walkStepDist, mapDist, prodDist, unifDist, walkOp, qAvg]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single (G.nbr v e)]
  · simp only [hinv v e, ↓reduceIte, div_eq_mul_inv]
  · intro u _ hne
    have hne' : G.nbr u e ≠ v := by
      intro h; apply hne
      rw [← h, hinv u e]
    simp [hne']
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Pure-`ℚ` Expander Smoothing Lemma (GW97 Appendix A.2, Lemma 4):**
On a `lam`-spectral expander `G` with involutive edges (`G.nbr (G.nbr u e) e = u`), if
`HasMaxProb X (K / |V|)`, then one random step yields
`4 * tvDist (walkStepDist G X) (unifDist V) ^ 2 ≤ lam ^ 2 * (K - 1)`. -/
theorem gw97_expander_smoothing_sq {V L : Type} [Fintype V] [Fintype L] [DecidableEq V]
    [Nonempty V] [Nonempty L] (G : WalkGraph V L) {lam K : ℚ}
    (hG : IsSpectralExpander G lam) (hinv : ∀ u e, G.nbr (G.nbr u e) e = u)
    (X : Dist V) (hmax : HasMaxProb X (K / (Fintype.card V : ℚ))) :
    4 * (tvDist (walkStepDist G X) (unifDist V)) ^ 2 ≤ lam ^ 2 * (K - 1) := by
  let N : ℚ := (Fintype.card V : ℚ)
  have hNpos : 0 < N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos (α := V)
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hT : RatSpectralOp V (walkOp G) lam := walkOp_ratSpectralOp hG
  let g : V → ℚ := fun u => X.p u - N⁻¹
  have havgX : qAvg X.p = N⁻¹ := by
    unfold qAvg; rw [X.sum_one, one_div]
  have havgG : qAvg g = 0 := by
    dsimp only [g]; rw [qAvg_sub, havgX, qAvg_const, sub_self]
  have hXg : X.p = fun u => g u + N⁻¹ := by funext u; dsimp [g]; ring
  have hWg : ∀ v : V, walkOp G g v = (walkStepDist G X).p v - (unifDist V).p v := by
    intro v
    have h1 := congrFun (hT.map_add g (fun _ => N⁻¹)) v
    rw [← hXg, hT.map_const] at h1
    rw [walkStepDist_apply_eq_walkOp G hinv X v]
    dsimp only [unifDist]
    linarith
  have hcs := qInner_sq_le (fun v : V => |walkOp G g v|) (fun _ : V => (1 : ℚ))
  have hlhs_cs : qInner (fun v : V => |walkOp G g v|) (fun _ : V => (1 : ℚ)) =
      (2 * tvDist (walkStepDist G X) (unifDist V)) / N := by
    unfold qInner qAvg tvDist l1Dist
    have hsum : ∑ v : V, |walkOp G g v| * 1 =
        ∑ v : V, |(walkStepDist G X).p v - (unifDist V).p v| := by
      refine Finset.sum_congr rfl fun v _ => by rw [mul_one, hWg v]
    rw [hsum]; ring
  have hnorm_abs : qNormSq (fun v : V => |walkOp G g v|) = qNormSq (walkOp G g) := by
    unfold qNormSq qInner qAvg
    congr 1; refine Finset.sum_congr rfl fun v _ => by dsimp only; rw [← sq, sq_abs, sq]
  have hnorm_one : qNormSq (fun _ : V => (1 : ℚ)) = 1 := by
    unfold qNormSq qInner; simp [qAvg_const]
  rw [hlhs_cs, hnorm_abs, hnorm_one, mul_one] at hcs
  have hcontr : qNormSq (walkOp G g) ≤ lam ^ 2 * qNormSq g := hT.orth_contr g havgG
  have hnorm_g : qNormSq g ≤ (K - 1) / N ^ 2 := by
    have hexp : qNormSq g = qNormSq X.p - N⁻¹ ^ 2 := by
      unfold qNormSq qInner
      have hsq : (fun u : V => g u * g u) =
          fun u => (X.p u * X.p u - 2 * N⁻¹ * X.p u) + N⁻¹ ^ 2 := by
        funext u; dsimp [g]; ring
      rw [hsq, qAvg_add, qAvg_sub, qAvg_const_mul, havgX, qAvg_const]
      ring
    have hnormX : qNormSq X.p ≤ K / N ^ 2 := by
      have hcol : colProb X ≤ K / N := colProb_le_maxProb X hmax
      unfold qNormSq qInner qAvg
      have hcol_eq : ∑ u : V, X.p u * X.p u = colProb X := by
        unfold colProb; refine Finset.sum_congr rfl fun u _ => by ring
      rw [hcol_eq, show K / N ^ 2 = (K / N) / N by ring]
      exact div_le_div_of_nonneg_right hcol (le_of_lt hNpos)
    rw [hexp, show (K - 1) / N ^ 2 = K / N ^ 2 - N⁻¹ ^ 2 by field_simp [hNne]]
    linarith
  have hcomb : ((2 * tvDist (walkStepDist G X) (unifDist V)) / N) ^ 2 ≤
      lam ^ 2 * ((K - 1) / N ^ 2) :=
    le_trans (le_trans hcs hcontr) (mul_le_mul_of_nonneg_left hnorm_g (sq_nonneg lam))
  have hmul := mul_le_mul_of_nonneg_right hcomb (sq_nonneg N)
  have hl : ((2 * tvDist (walkStepDist G X) (unifDist V)) / N) ^ 2 * N ^ 2 =
      4 * (tvDist (walkStepDist G X) (unifDist V)) ^ 2 := by
    field_simp [hNne]; ring
  have hr : lam ^ 2 * ((K - 1) / N ^ 2) * N ^ 2 = lam ^ 2 * (K - 1) := by
    field_simp [hNne]
  rwa [hl, hr] at hmul

/-- Linear `tvDist` corollary of `gw97_expander_smoothing_sq`: if `lam ^ 2 * K ≤ 4 * ε ^ 2`, then
`tvDist (walkStepDist G X) (unifDist V) ≤ ε`. -/
theorem gw97_expander_smoothing_le {V L : Type} [Fintype V] [Fintype L] [DecidableEq V]
    [Nonempty V] [Nonempty L] (G : WalkGraph V L) {lam K ε : ℚ} (hε : 0 ≤ ε)
    (hG : IsSpectralExpander G lam) (hinv : ∀ u e, G.nbr (G.nbr u e) e = u)
    (X : Dist V) (hmax : HasMaxProb X (K / (Fintype.card V : ℚ)))
    (hbd : lam ^ 2 * K ≤ 4 * ε ^ 2) :
    tvDist (walkStepDist G X) (unifDist V) ≤ ε := by
  have hsq := gw97_expander_smoothing_sq G hG hinv X hmax
  have hlamK : lam ^ 2 * (K - 1) ≤ lam ^ 2 * K :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg lam)
  have hle : 4 * (tvDist (walkStepDist G X) (unifDist V)) ^ 2 ≤ 4 * ε ^ 2 :=
    le_trans hsq (le_trans hlamK hbd)
  have htv0 := tvDist_nonneg (walkStepDist G X) (unifDist V)
  nlinarith

/-- Every Cayley graph on `Cube m = Fin m → ZMod 2` has involutive edges (`u + g + g = u`). -/
theorem cayleyGraph_cube_involutive {m : Nat} {S : Type} (gen : S → Cube m)
    (u : Cube m) (e : S) :
    (cayleyGraph gen).nbr ((cayleyGraph gen).nbr u e) e = u := by
  dsimp only [cayleyGraph]
  funext i
  simp only [Pi.add_apply]
  have h1 := zmod2_eq_zero_or_one (u i)
  have h2 := zmod2_eq_zero_or_one (gen e i)
  rcases h1 with hu | hu <;> rcases h2 with hg | hg <;> simp [hu, hg] <;> decide

end ExpanderSmoothing

/-! ## Section 5: Inline GW97 §4.2 / Lemma 4.3 High-Min-Entropy Strong Extractor -/

section GW97StrongExtractor

/-- Explicit bijection `Bool ≃ ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolToZMod2Equiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by
    rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide

/-- Explicit bijection `(Fin m → Bool) ≃ Cube m`. -/
def bitsToCubeEquiv (m : Nat) : (Fin m → Bool) ≃ Cube m where
  toFun x i := boolToZMod2Equiv (x i)
  invFun u i := boolToZMod2Equiv.symm (u i)
  left_inv x := by funext i; exact boolToZMod2Equiv.left_inv (x i)
  right_inv u := by funext i; exact boolToZMod2Equiv.right_inv (u i)

/-- Explicit split bijection `(Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool)`. -/
def splitBitsEquiv (a b : Nat) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun x := (fun i => x ⟨i.val, by omega⟩, fun j => x ⟨a + j.val, by omega⟩)
  invFun p i := if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by omega⟩
  left_inv x := by
    funext i
    by_cases h : i.val < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv p := by
    apply Prod.ext
    · funext i; simp [i.isLt]
    · funext j
      have hnot : ¬ (a + j.val < a) := by omega
      simp [hnot]

/-- Bijection between `2 * ℓ`-bit strings and edge labels `GF2 ℓ × GF2 ℓ` of `aghpExpander m ℓ`. -/
noncomputable def edgeBitsEquiv (ℓ : Nat) (hℓ : ℓ ≠ 0) :
    (Fin (2 * ℓ) → Bool) ≃ (GF2 ℓ × GF2 ℓ) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod,
      card_gf2 hℓ, ← pow_add, two_mul])

/-- One expander step on `Fin m → Bool` indexed by a `2 * ℓ`-bit edge label. -/
noncomputable def aghpBitStep (m ℓ : Nat) (hℓ : ℓ ≠ 0)
    (z : Fin m → Bool) (e : Fin (2 * ℓ) → Bool) : Fin m → Bool :=
  (bitsToCubeEquiv m).symm ((aghpExpander m ℓ).nbr (bitsToCubeEquiv m z) (edgeBitsEquiv ℓ hℓ e))

/-- **GW97 Core High-Min-Entropy Extractor (`GW97 §4.2` / `Thm 4.2`):**
Given a Toeplitz hash seed `hSeed : (Fin (2 * ℓ + d) → Bool) × (Fin (2 * ℓ) → Bool)` and an
`(m + d)`-bit source `x = (z, y)`, outputs the neighbor of `z` in `aghpExpander m ℓ` along edge
label `toeplitzHash hSeed y`. -/
noncomputable def gw97ExtractCore (m d ℓ : Nat) (hℓ : ℓ ≠ 0)
    (hSeed : (Fin (2 * ℓ + d) → Bool) × (Fin (2 * ℓ) → Bool))
    (x : Fin (m + d) → Bool) : Fin m → Bool :=
  let zy := splitBitsEquiv m d x
  aghpBitStep m ℓ hℓ zy.1 (toeplitzHash hSeed zy.2)

/-- Auxiliary identity: `aghpBitStep` pushed through `bitsToCubeEquiv` matches `walkStepDist` on
`aghpExpander m ℓ`. -/
private theorem mapDist_aghpBitStep_eq_walkStepDist (m ℓ : Nat) (hℓ : ℓ ≠ 0)
    (Z : Dist (Fin m → Bool)) :
    mapDist (bitsToCubeEquiv m)
      (mapDist (fun p : (Fin m → Bool) × (Fin (2 * ℓ) → Bool) => aghpBitStep m ℓ hℓ p.1 p.2)
        (prodDist Z (unifDist (Fin (2 * ℓ) → Bool)))) =
    walkStepDist (aghpExpander m ℓ) (mapDist (bitsToCubeEquiv m) Z) := by
  have h1 : prodDist (mapDist (bitsToCubeEquiv m) Z) (unifDist (GF2 ℓ × GF2 ℓ)) =
      mapDist (fun p : (Fin m → Bool) × (Fin (2 * ℓ) → Bool) =>
        (bitsToCubeEquiv m p.1, edgeBitsEquiv ℓ hℓ p.2))
        (prodDist Z (unifDist (Fin (2 * ℓ) → Bool))) := by
    have hunif : mapDist (edgeBitsEquiv ℓ hℓ) (unifDist (Fin (2 * ℓ) → Bool)) =
        unifDist (GF2 ℓ × GF2 ℓ) :=
      mapDist_unif_of_bijective _ (edgeBitsEquiv ℓ hℓ).bijective
    rw [← hunif]
    ext ⟨u, e⟩
    dsimp only [prodDist, mapDist]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ z : Fin m → Bool,
        (∑ eb : Fin (2 * ℓ) → Bool,
          if (bitsToCubeEquiv m z, edgeBitsEquiv ℓ hℓ eb) = (u, e)
          then Z.p z * (unifDist (Fin (2 * ℓ) → Bool)).p eb else 0) =
        (if bitsToCubeEquiv m z = u then Z.p z else 0) *
          (∑ eb : Fin (2 * ℓ) → Bool,
            if edgeBitsEquiv ℓ hℓ eb = e then (unifDist (Fin (2 * ℓ) → Bool)).p eb else 0) := by
      intro z
      by_cases hz : bitsToCubeEquiv m z = u
      · simp only [hz, ↓reduceIte, Prod.mk.injEq, true_and, Finset.mul_sum]
        refine Finset.sum_congr rfl fun eb _ => by split_ifs <;> ring
      · simp only [hz, ↓reduceIte, Prod.mk.injEq, false_and, zero_mul, Finset.sum_const_zero]
    simp_rw [hrow, ← Finset.sum_mul]
  unfold walkStepDist
  rw [h1, mapDist_comp, mapDist_comp]
  congr 1
  funext ⟨z, eb⟩
  simp [aghpBitStep]

/-- Abstract Step-A helper for GW97: replaces `toeplitzHash h Y` by an independent uniform edge
label `U_{2ℓ}` inside `step Z (toeplitzHash h Y)` without unfolding `step`. -/
private theorem gw97_stepA_lhl_bound (m d ℓ Δ kyz tLHL : Nat)
    (step : (Fin m → Bool) → (Fin (2 * ℓ) → Bool) → (Fin m → Bool))
    (hDelta : Δ ≤ m + d) (hLHL : 2 * ℓ + 2 * tLHL ≤ kyz)
    (X : Dist (Fin (m + d) → Bool)) (hXmin : HasMinEntropy X (m + d - Δ)) :
    let HSeed := (Fin (2 * ℓ + d) → Bool) × (Fin (2 * ℓ) → Bool)
    let EBits := Fin (2 * ℓ) → Bool
    let J := mapDist (splitBitsEquiv m d) X
    let Z := marginalFst J
    let extFn : HSeed → (Fin (m + d) → Bool) → (Fin m → Bool) := fun h x =>
      let zy := splitBitsEquiv m d x; step zy.1 (toeplitzHash h zy.2)
    let W := mapDist (fun p : (Fin m → Bool) × EBits => step p.1 p.2)
      (prodDist Z (unifDist EBits))
    tvDist (lhlJointDist extFn X) (prodDist (unifDist HSeed) W) ≤
      (2 : ℚ) ^ (kyz + Δ) / (2 : ℚ) ^ d + (1 : ℚ) / (2 : ℚ) ^ (tLHL + 1) := by
  classical
  intro HSeed EBits J Z extFn W
  have hJ_max : ∀ z y, J.p (z, y) ≤ (1 : ℚ) / (2 : ℚ) ^ (m + d - Δ) := by
    intro z y
    have hJp : J.p (z, y) = X.p ((splitBitsEquiv m d).symm (z, y)) := by
      dsimp only [J, mapDist]
      rw [Finset.sum_eq_single ((splitBitsEquiv m d).symm (z, y))]
      · simp
      · intro x _ hne
        have hne' : splitBitsEquiv m d x ≠ (z, y) := fun h => hne (by
          rw [← h]; exact ((splitBitsEquiv m d).left_inv x).symm)
        simp [hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hJp]
    exact hXmin _
  let Q₁ : Dist ((Fin m → Bool) × (HSeed × EBits)) :=
    bindDist Z (fun z =>
      if hz : 0 < Z.p z then lhlJointDist (toeplitzHash (m := 2 * ℓ) (n := d)) (condFstFiber J z hz)
      else unifDist (HSeed × EBits))
  let Q₂ : Dist ((Fin m → Bool) × (HSeed × EBits)) :=
    bindDist Z (fun _ => unifDist (HSeed × EBits))
  let Φ : (Fin m → Bool) × (HSeed × EBits) → HSeed × (Fin m → Bool) :=
    fun t => (t.2.1, step t.1 t.2.2)
  have hPhiQ₁ : mapDist Φ Q₁ = lhlJointDist extFn X := by
    ext ⟨h, v⟩
    dsimp only [mapDist, Q₁, bindDist, Φ]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ z : Fin m → Bool,
        (∑ he : HSeed × EBits,
          if (he.1, step z he.2) = (h, v) then
            Z.p z * (if hz : 0 < Z.p z then
              (lhlJointDist (toeplitzHash (m := 2 * ℓ) (n := d)) (condFstFiber J z hz)).p he
            else (unifDist (HSeed × EBits)).p he)
          else 0) =
        ∑ y : Fin d → Bool,
          if step z (toeplitzHash h y) = v then (unifDist HSeed).p h * J.p (z, y) else 0 := by
      intro z
      rw [Fintype.sum_prod_type, Finset.sum_eq_single h]
      · by_cases hz : 0 < Z.p z
        · simp only [hz, ↓reduceDIte, Prod.mk.injEq, true_and]
          have hlhl_he : ∀ e : EBits,
              Z.p z * (lhlJointDist (toeplitzHash (m := 2 * ℓ) (n := d))
                (condFstFiber J z hz)).p (h, e) =
              ∑ y : Fin d → Bool, if toeplitzHash h y = e then
                (unifDist HSeed).p h * J.p (z, y) else 0 := by
            intro e
            dsimp only [lhlJointDist, mapDist, prodDist]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single h]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              simp only [Prod.mk.injEq, true_and]
              split_ifs
              · dsimp only [condFstFiber]
                have hne : (marginalFst J).p z ≠ 0 := ne_of_gt hz
                field_simp [hne]; ring
              · ring
            · intro h' _ hne; refine Finset.sum_eq_zero fun y _ => by simp [hne]
            · intro hm; exact absurd (Finset.mem_univ h) hm
          have hstep1 : ∀ e : EBits,
              (if step z e = v then
                Z.p z * (lhlJointDist (toeplitzHash (m := 2 * ℓ) (n := d))
                  (condFstFiber J z hz)).p (h, e)
              else 0) =
              ∑ y : Fin d → Bool,
                if step z e = v ∧ toeplitzHash h y = e then
                  (unifDist HSeed).p h * J.p (z, y) else 0 := by
            intro e; rw [hlhl_he e]; by_cases hv : step z e = v <;> simp [hv]
          simp_rw [hstep1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single (toeplitzHash h y)]
          · simp
          · intro e _ hne; simp [hne.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have h0 : Z.p z = 0 := le_antisymm (not_lt.mp hz) (Z.nonneg z)
          simp only [hz, ↓reduceDIte, h0, zero_mul, ite_self, Finset.sum_const_zero]
          symm
          refine Finset.sum_eq_zero fun y _ => ?_
          split_ifs
          · have hle : J.p (z, y) ≤ Z.p z := by
              rw [show Z = marginalFst J from rfl, marginalFst_apply]
              exact Finset.single_le_sum (fun y' _ => J.nonneg (z, y')) (Finset.mem_univ y)
            have hj0 : J.p (z, y) = 0 := le_antisymm (h0 ▸ hle) (J.nonneg (z, y))
            rw [hj0, mul_zero]
          · rfl
      · intro h' _ hne; refine Finset.sum_eq_zero fun e _ => by simp [hne]
      · intro hm; exact absurd (Finset.mem_univ h) hm
    have hsum_row :
        (∑ x : Fin m → Bool, ∑ y : HSeed × EBits,
          if ((x, y).2.1, step (x, y).1 (x, y).2.2) = (h, v) then
            Z.p (x, y).1 *
              (if hz : 0 < Z.p (x, y).1 then
                lhlJointDist (toeplitzHash (m := 2 * ℓ) (n := d)) (condFstFiber J (x, y).1 hz)
              else unifDist (HSeed × EBits)).p (x, y).2
          else 0) =
        ∑ z : Fin m → Bool, ∑ y : Fin d → Bool,
          if step z (toeplitzHash h y) = v then (unifDist HSeed).p h * J.p (z, y) else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      refine (Finset.sum_congr rfl fun he _ => ?_).trans (hrow z)
      dsimp only
      by_cases hz : 0 < Z.p z <;> simp [hz]
    rw [hsum_row]
    have hpair_sum :
        (∑ z : Fin m → Bool, ∑ y : Fin d → Bool,
          if step z (toeplitzHash h y) = v then (unifDist HSeed).p h * J.p (z, y) else 0) =
        ∑ zy : (Fin m → Bool) × (Fin d → Bool),
          if step zy.1 (toeplitzHash h zy.2) = v then (unifDist HSeed).p h * J.p zy else 0 :=
      (Fintype.sum_prod_type fun zy : (Fin m → Bool) × (Fin d → Bool) =>
        if step zy.1 (toeplitzHash h zy.2) = v then (unifDist HSeed).p h * J.p zy else 0).symm
    rw [hpair_sum]
    symm
    dsimp only [lhlJointDist, mapDist, prodDist]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single h]
    · simp only [Prod.mk.injEq, true_and]
      rw [← Equiv.sum_comp (splitBitsEquiv m d).symm]
      refine Finset.sum_congr rfl fun zy _ => ?_
      have hJp : J.p zy = X.p ((splitBitsEquiv m d).symm zy) := by
        dsimp only [J, mapDist]
        rw [Finset.sum_eq_single ((splitBitsEquiv m d).symm zy)]
        · simp
        · intro x _ hne
          have hne' : splitBitsEquiv m d x ≠ zy := fun h => hne (by
            rw [← h]; exact ((splitBitsEquiv m d).left_inv x).symm)
          simp [hne']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp [extFn, hJp]
    · intro h' _ hne; refine Finset.sum_eq_zero fun x _ => by simp [hne]
    · intro hm; exact absurd (Finset.mem_univ h) hm
  have hPhiQ₂ : mapDist Φ Q₂ = prodDist (unifDist HSeed) W := by
    ext ⟨h, v⟩
    dsimp only [mapDist, Q₂, bindDist, Φ, prodDist, W]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ z : Fin m → Bool,
        (∑ he : HSeed × EBits,
          if (he.1, step z he.2) = (h, v) then Z.p z * (unifDist (HSeed × EBits)).p he else 0) =
        (unifDist HSeed).p h *
          (∑ e : EBits, if step z e = v then Z.p z * (unifDist EBits).p e else 0) := by
      intro z
      rw [Fintype.sum_prod_type, Finset.sum_eq_single h]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Prod.mk.injEq, true_and]
        have hu : (unifDist (HSeed × EBits)).p (h, e) =
            (unifDist HSeed).p h * (unifDist EBits).p e := by
          rw [← prodDist_unif (α := HSeed) (β := EBits)]; rfl
        rw [hu]; split_ifs <;> ring
      · intro h' _ hne; refine Finset.sum_eq_zero fun e _ => by simp [hne]
      · intro hm; exact absurd (Finset.mem_univ h) hm
    rw [Finset.sum_congr rfl fun z _ => hrow z, ← Finset.mul_sum]
    congr 1
    exact (Fintype.sum_prod_type fun p : (Fin m → Bool) × EBits =>
      if step p.1 p.2 = v then Z.p p.1 * (unifDist EBits).p p.2 else 0).symm
  rw [← hPhiQ₁, ← hPhiQ₂]
  refine le_trans (tvDist_mapDist_le Φ Q₁ Q₂) ?_
  dsimp only [Q₁, Q₂]
  rw [tvDist_bindDist_eq_sum]
  let thresh : ℚ := (2 : ℚ) ^ kyz / (2 : ℚ) ^ (m + d - Δ)
  have hthresh_pos : 0 < thresh := by positivity
  let bad : (Fin m → Bool) → Prop := fun z => Z.p z < thresh
  calc
    ∑ z : Fin m → Bool, Z.p z *
        tvDist (if hz : 0 < Z.p z then
            lhlJointDist (toeplitzHash (m := 2 * ℓ) (n := d)) (condFstFiber J z hz)
          else unifDist (HSeed × EBits)) (unifDist (HSeed × EBits))
        ≤ ∑ z : Fin m → Bool,
            ((if bad z then thresh else 0) +
              Z.p z * ((1 : ℚ) / (2 : ℚ) ^ (tLHL + 1))) := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hb : bad z
          · simp only [hb, ↓reduceIte]
            have h1 : Z.p z * tvDist
                (if hz : 0 < Z.p z then
                  lhlJointDist (toeplitzHash (m := 2 * ℓ) (n := d)) (condFstFiber J z hz)
                else unifDist (HSeed × EBits)) (unifDist (HSeed × EBits)) ≤ Z.p z * 1 :=
              mul_le_mul_of_nonneg_left (tvDist_le_one _ _) (Z.nonneg z)
            have h2 : 0 ≤ Z.p z * ((1 : ℚ) / (2 : ℚ) ^ (tLHL + 1)) :=
              mul_nonneg (Z.nonneg z) (by positivity)
            have h3 : Z.p z ≤ thresh := le_of_lt hb
            linarith
          · simp only [hb, ↓reduceIte, zero_add]
            have hz_ge : thresh ≤ Z.p z := not_lt.mp hb
            have hz : 0 < Z.p z := lt_of_lt_of_le hthresh_pos hz_ge
            simp only [hz, ↓reduceDIte]
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hz)
            have hmin_y : HasMinEntropy (condFstFiber J z hz) kyz := by
              intro y
              dsimp only [condFstFiber]
              rw [div_le_iff₀ hz]
              calc
                J.p (z, y) ≤ (1 : ℚ) / (2 : ℚ) ^ (m + d - Δ) := hJ_max z y
                _ = ((1 : ℚ) / (2 : ℚ) ^ kyz) * thresh := by
                      dsimp only [thresh]
                      have h1 : (2 : ℚ) ^ kyz ≠ 0 := by positivity
                      have h2 : (2 : ℚ) ^ (m + d - Δ) ≠ 0 := by positivity
                      field_simp [h1, h2]
                _ ≤ ((1 : ℚ) / (2 : ℚ) ^ kyz) * Z.p z :=
                      mul_le_mul_of_nonneg_left hz_ge (by positivity)
            have hcard_e : Fintype.card EBits ≤ 2 ^ (2 * ℓ) := by
              dsimp only [EBits]
              rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            exact twoUniversal_lhl_minEntropy (toeplitzHash (m := 2 * ℓ) (n := d))
              (toeplitzHash_isTwoUniversal (2 * ℓ) d) (condFstFiber J z hz)
              hmin_y hcard_e hLHL
    _ = (∑ z : Fin m → Bool, if bad z then thresh else 0) +
          (∑ z : Fin m → Bool, Z.p z) * ((1 : ℚ) / (2 : ℚ) ^ (tLHL + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ (2 : ℚ) ^ (kyz + Δ) / (2 : ℚ) ^ d + (1 : ℚ) / (2 : ℚ) ^ (tLHL + 1) := by
          rw [Z.sum_one, one_mul]
          refine add_le_add ?_ le_rfl
          have hcard_m : (Fintype.card (Fin m → Bool) : ℚ) = (2 : ℚ) ^ m := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_cast
          calc
            ∑ z : Fin m → Bool, (if bad z then thresh else 0)
                ≤ ∑ _z : Fin m → Bool, thresh :=
                  Finset.sum_le_sum fun z _ => by split_ifs; exact le_rfl; exact le_of_lt hthresh_pos
            _ = (2 : ℚ) ^ m * thresh := by
                  simp [Finset.sum_const, nsmul_eq_mul, hcard_m]
            _ = (2 : ℚ) ^ (kyz + Δ) / (2 : ℚ) ^ d := by
                  dsimp only [thresh]
                  have hmd : m + d - Δ + Δ = m + d := by omega
                  have hpow : (2 : ℚ) ^ (m + d - Δ) * (2 : ℚ) ^ Δ = (2 : ℚ) ^ m * (2 : ℚ) ^ d := by
                    rw [← pow_add, ← pow_add, hmd]
                  have h1 : (2 : ℚ) ^ (m + d - Δ) ≠ 0 := by positivity
                  have h2 : (2 : ℚ) ^ d ≠ 0 := by positivity
                  rw [pow_add]
                  field_simp [h1, h2]
                  linarith

/-- **Inline GW97 §4.2 / Lemma 4.3 Strong Extractor Theorem (`gw97_core_strong_extractor`):**
For any `m, d, ℓ, Δ, kyz, tLHL` (`ℓ ≠ 0`, `Δ ≤ m + d`), if `2 * ℓ + 2 * tLHL ≤ kyz` and
`((m - 1) / 2 ^ ℓ) ^ 2 * 2 ^ Δ ≤ 4 * εExp ^ 2` (`0 ≤ εExp`), then `gw97ExtractCore m d ℓ hℓ` is
a `(m + d - Δ, 2 ^ (kyz + Δ) / 2 ^ d + 1 / 2 ^ (tLHL + 1) + εExp)` strong extractor. -/
theorem gw97_core_strong_extractor (m d ℓ Δ kyz tLHL : Nat) (hℓ : ℓ ≠ 0)
    (hDelta : Δ ≤ m + d) (hLHL : 2 * ℓ + 2 * tLHL ≤ kyz) {εExp : ℚ} (hεExp : 0 ≤ εExp)
    (hExp : (((m - 1 : Nat) : ℚ) / (2 : ℚ) ^ ℓ) ^ 2 * (2 : ℚ) ^ Δ ≤ 4 * εExp ^ 2) :
    IsStrongExtractor (gw97ExtractCore m d ℓ hℓ) (m + d - Δ)
      ((2 : ℚ) ^ (kyz + Δ) / (2 : ℚ) ^ d + (1 : ℚ) / (2 : ℚ) ^ (tLHL + 1) + εExp) := by
  let HSeed := (Fin (2 * ℓ + d) → Bool) × (Fin (2 * ℓ) → Bool)
  let EBits := Fin (2 * ℓ) → Bool
  intro X hXmin
  let J : Dist ((Fin m → Bool) × (Fin d → Bool)) := mapDist (splitBitsEquiv m d) X
  let Z : Dist (Fin m → Bool) := marginalFst J
  have hJ_max : ∀ z y, J.p (z, y) ≤ (1 : ℚ) / (2 : ℚ) ^ (m + d - Δ) := by
    intro z y
    have hJp : J.p (z, y) = X.p ((splitBitsEquiv m d).symm (z, y)) := by
      dsimp only [J, mapDist]
      rw [Finset.sum_eq_single ((splitBitsEquiv m d).symm (z, y))]
      · simp
      · intro x _ hne
        have hne' : splitBitsEquiv m d x ≠ (z, y) := fun h => hne (by
          rw [← h]; exact ((splitBitsEquiv m d).left_inv x).symm)
        simp [hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hJp]
    exact hXmin _
  have hZ_max : HasMaxProb Z ((2 : ℚ) ^ Δ / (Fintype.card (Fin m → Bool) : ℚ)) := by
    intro z
    rw [show Z = marginalFst J from rfl, marginalFst_apply]
    have hcard_m : (Fintype.card (Fin m → Bool) : ℚ) = (2 : ℚ) ^ m := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_cast
    have hcard_d : (Fintype.card (Fin d → Bool) : ℚ) = (2 : ℚ) ^ d := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_cast
    rw [hcard_m]
    calc
      ∑ y : Fin d → Bool, J.p (z, y)
          ≤ ∑ _y : Fin d → Bool, (1 : ℚ) / (2 : ℚ) ^ (m + d - Δ) :=
            Finset.sum_le_sum fun y _ => hJ_max z y
      _ = (2 : ℚ) ^ d * ((1 : ℚ) / (2 : ℚ) ^ (m + d - Δ)) := by
            simp [Finset.sum_const, nsmul_eq_mul, hcard_d]
      _ = (2 : ℚ) ^ Δ / (2 : ℚ) ^ m := by
            have hmd : m + d - Δ + Δ = m + d := by omega
            have hpow : (2 : ℚ) ^ (m + d - Δ) * (2 : ℚ) ^ Δ = (2 : ℚ) ^ m * (2 : ℚ) ^ d := by
              rw [← pow_add, ← pow_add, hmd]
            have h1 : (2 : ℚ) ^ (m + d - Δ) ≠ 0 := by positivity
            have h2 : (2 : ℚ) ^ m ≠ 0 := by positivity
            field_simp [h1, h2]
            linarith
  let W : Dist (Fin m → Bool) :=
    mapDist (fun p : (Fin m → Bool) × EBits => aghpBitStep m ℓ hℓ p.1 p.2)
      (prodDist Z (unifDist EBits))
  let P₂ : Dist (HSeed × (Fin m → Bool)) := prodDist (unifDist HSeed) W
  have htri := tvDist_triangle (lhlJointDist (gw97ExtractCore m d ℓ hℓ) X) P₂
    (unifDist (HSeed × (Fin m → Bool)))
  have hTermB : tvDist P₂ (unifDist (HSeed × (Fin m → Bool))) ≤ εExp := by
    rw [← prodDist_unif (α := HSeed) (β := Fin m → Bool), tvDist_prodDist_left]
    rw [← tvDist_mapDist_equiv (bitsToCubeEquiv m)]
    have hunif_c : mapDist (bitsToCubeEquiv m) (unifDist (Fin m → Bool)) = unifDist (Cube m) :=
      mapDist_unif_of_bijective _ (bitsToCubeEquiv m).bijective
    rw [hunif_c, mapDist_aghpBitStep_eq_walkStepDist m ℓ hℓ Z]
    have hZc_max : HasMaxProb (mapDist (bitsToCubeEquiv m) Z)
        ((2 : ℚ) ^ Δ / (Fintype.card (Cube m) : ℚ)) := by
      intro u
      have hcard_eq : Fintype.card (Cube m) = Fintype.card (Fin m → Bool) :=
        (Fintype.card_congr (bitsToCubeEquiv m)).symm
      rw [hcard_eq]
      have hp : (mapDist (bitsToCubeEquiv m) Z).p u = Z.p ((bitsToCubeEquiv m).symm u) := by
        dsimp only [mapDist]
        rw [Finset.sum_eq_single ((bitsToCubeEquiv m).symm u)]
        · simp
        · intro z _ hne
          have hne' : bitsToCubeEquiv m z ≠ u := fun h => hne (by
            rw [← h]; exact ((bitsToCubeEquiv m).left_inv z).symm)
          simp [hne']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hp]
      exact hZ_max _
    exact gw97_expander_smoothing_le (aghpExpander m ℓ) hεExp
      (aghpExpander_isSpectralExpander m ℓ hℓ)
      (cayleyGraph_cube_involutive (aghpGen m ℓ))
      (mapDist (bitsToCubeEquiv m) Z) hZc_max hExp
  have hTermA : tvDist (lhlJointDist (gw97ExtractCore m d ℓ hℓ) X) P₂ ≤
      (2 : ℚ) ^ (kyz + Δ) / (2 : ℚ) ^ d + (1 : ℚ) / (2 : ℚ) ^ (tLHL + 1) :=
    gw97_stepA_lhl_bound m d ℓ Δ kyz tLHL (aghpBitStep m ℓ hℓ) hDelta hLHL X hXmin
  exact le_trans htri (add_le_add hTermA hTermB)

/-- Extracts a Toeplitz seed `(T, b)` plus unused padding bits from a uniform `m`-bit seed
whenever `d + 4 * ℓ ≤ m`. -/
def paddedToeplitzSeedEquiv (m d ℓ : Nat) (hs : d + 4 * ℓ ≤ m) :
    (Fin m → Bool) ≃
      (((Fin (2 * ℓ + d) → Bool) × (Fin (2 * ℓ) → Bool)) ×
        (Fin (m - (d + 4 * ℓ)) → Bool)) :=
  let e1 : (Fin m → Bool) ≃ (Fin ((2 * ℓ + d + 2 * ℓ) + (m - (d + 4 * ℓ))) → Bool) :=
    Equiv.piCongrLeft' (fun _ => Bool) (finCongr (by omega))
  let e2 := splitBitsEquiv (2 * ℓ + d + 2 * ℓ) (m - (d + 4 * ℓ))
  let e3 := Equiv.prodCongr (splitBitsEquiv (2 * ℓ + d) (2 * ℓ)) (Equiv.refl _)
  (e1.trans e2).trans e3

/-- **Padded-Seed GW97 Strong Extractor (`Fin m → Bool × Fin (m + d) → Bool → Fin m → Bool`):**
Uses the first `d + 4 * ℓ ≤ m` bits of the `m`-bit seed for `gw97ExtractCore` and ignores the
remaining padding bits, matching GR14's square-seed-output interface `Ext : {0,1}^m × {0,1}^r → {0,1}^m`. -/
noncomputable def gw97PaddedExt (m d ℓ : Nat) (hℓ : ℓ ≠ 0) (hs : d + 4 * ℓ ≤ m)
    (s : Fin m → Bool) (x : Fin (m + d) → Bool) : Fin m → Bool :=
  gw97ExtractCore m d ℓ hℓ (paddedToeplitzSeedEquiv m d ℓ hs s).1 x

/-- **Padded-Seed GW97 Strong Extractor Bound (`gw97_padded_strong_extractor`):**
Padding an unused suffix of the uniform seed preserves the exact strong-extractor error bound. -/
theorem gw97_padded_strong_extractor (m d ℓ Δ kyz tLHL : Nat) (hℓ : ℓ ≠ 0)
    (hs : d + 4 * ℓ ≤ m) (hDelta : Δ ≤ m + d) (hLHL : 2 * ℓ + 2 * tLHL ≤ kyz)
    {εExp : ℚ} (hεExp : 0 ≤ εExp)
    (hExp : (((m - 1 : Nat) : ℚ) / (2 : ℚ) ^ ℓ) ^ 2 * (2 : ℚ) ^ Δ ≤ 4 * εExp ^ 2) :
    IsStrongExtractor (gw97PaddedExt m d ℓ hℓ hs) (m + d - Δ)
      ((2 : ℚ) ^ (kyz + Δ) / (2 : ℚ) ^ d + (1 : ℚ) / (2 : ℚ) ^ (tLHL + 1) + εExp) := by
  let HSeed := (Fin (2 * ℓ + d) → Bool) × (Fin (2 * ℓ) → Bool)
  let Pad := Fin (m - (d + 4 * ℓ)) → Bool
  let Out := Fin m → Bool
  let eSeed := paddedToeplitzSeedEquiv m d ℓ hs
  let eProd : (Fin m → Bool) × Out ≃ (HSeed × Out) × Pad :=
    (Equiv.prodCongr eSeed (Equiv.refl Out)).trans
      { toFun := fun t => ((t.1.1, t.2), t.1.2)
        invFun := fun t => ((t.1.1, t.2), t.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  intro X hXmin
  have hcore := gw97_core_strong_extractor m d ℓ Δ kyz tLHL hℓ hDelta hLHL hεExp hExp X hXmin
  rw [← tvDist_mapDist_equiv eProd]
  have h1 : mapDist eProd (lhlJointDist (gw97PaddedExt m d ℓ hℓ hs) X) =
      prodDist (lhlJointDist (gw97ExtractCore m d ℓ hℓ) X) (unifDist Pad) := by
    have hunif_s : mapDist eSeed (unifDist (Fin m → Bool)) =
        prodDist (unifDist HSeed) (unifDist Pad) := by
      rw [prodDist_unif]
      exact mapDist_unif_of_bijective eSeed eSeed.bijective
    ext ⟨⟨h, v⟩, p⟩
    dsimp only [mapDist, lhlJointDist, prodDist]
    rw [Fintype.sum_prod_type]
    have hsum_in : ∀ s : Fin m → Bool,
        (∑ x : Fin (m + d) → Bool,
          if eProd (s, gw97PaddedExt m d ℓ hℓ hs s x) = ((h, v), p) then
            (unifDist (Fin m → Bool)).p s * X.p x else 0) =
        if eSeed s = (h, p) then
          (unifDist (Fin m → Bool)).p s *
            ∑ x : Fin (m + d) → Bool, if gw97ExtractCore m d ℓ hℓ h x = v then X.p x else 0
        else 0 := by
      intro s
      by_cases hsEq : eSeed s = (h, p)
      · have h1s : (eSeed s).1 = h := congrArg Prod.fst hsEq
        have h2s : (eSeed s).2 = p := congrArg Prod.snd hsEq
        simp only [hsEq, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have heq : (eProd (s, gw97PaddedExt m d ℓ hℓ hs s x) = ((h, v), p)) ↔
            (gw97ExtractCore m d ℓ hℓ h x = v) := by
          dsimp only [eProd, gw97PaddedExt]
          rw [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, h1s, hsEq]
          simp
        by_cases hgx : gw97ExtractCore m d ℓ hℓ h x = v
        · simp [heq.mpr hgx, hgx]
        · simp [mt heq.mp hgx, hgx]
      · simp only [hsEq, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : eProd (s, gw97PaddedExt m d ℓ hℓ hs s x) ≠ ((h, v), p) := by
          intro hEq
          apply hsEq
          dsimp only [eProd, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
            Prod.map_apply] at hEq
          have hp1 := congrArg (fun t => t.1.1) hEq
          have hp2 := congrArg Prod.snd hEq
          exact Prod.ext hp1 hp2
        simp [hne]
    have hlhs : ∑ s : Fin m → Bool, ∑ y : Out,
          (if eProd (s, y) = ((h, v), p) then
            ∑ p' : (Fin m → Bool) × (Fin (m + d) → Bool),
              if (p'.1, gw97PaddedExt m d ℓ hℓ hs p'.1 p'.2) = (s, y) then
                (unifDist (Fin m → Bool)).p p'.1 * X.p p'.2 else 0
          else 0) =
        ∑ s : Fin m → Bool, ∑ x : Fin (m + d) → Bool,
          if eProd (s, gw97PaddedExt m d ℓ hℓ hs s x) = ((h, v), p) then
            (unifDist (Fin m → Bool)).p s * X.p x else 0 := by
      have hsub : ∀ s : Fin m → Bool,
          (∑ y : Out,
            if eProd (s, y) = ((h, v), p) then
              ∑ p' : (Fin m → Bool) × (Fin (m + d) → Bool),
                if (p'.1, gw97PaddedExt m d ℓ hℓ hs p'.1 p'.2) = (s, y) then
                  (unifDist (Fin m → Bool)).p p'.1 * X.p p'.2 else 0
            else 0) =
          ∑ x : Fin (m + d) → Bool,
            if eProd (s, gw97PaddedExt m d ℓ hℓ hs s x) = ((h, v), p) then
              (unifDist (Fin m → Bool)).p s * X.p x else 0 := by
        intro s
        have hinner : ∀ y : Out,
            (∑ p' : (Fin m → Bool) × (Fin (m + d) → Bool),
              if (p'.1, gw97PaddedExt m d ℓ hℓ hs p'.1 p'.2) = (s, y) then
                (unifDist (Fin m → Bool)).p p'.1 * X.p p'.2 else 0) =
            ∑ x : Fin (m + d) → Bool,
              if gw97PaddedExt m d ℓ hℓ hs s x = y then
                (unifDist (Fin m → Bool)).p s * X.p x else 0 := by
          intro y
          rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
          · refine Finset.sum_congr rfl fun x _ => by simp
          · intro s' _ hne; refine Finset.sum_eq_zero fun x _ => by simp [hne]
          · intro hm; exact absurd (Finset.mem_univ s) hm
        simp_rw [hinner]
        have hpush : ∀ y : Out,
            (if eProd (s, y) = ((h, v), p) then
              ∑ x : Fin (m + d) → Bool,
                if gw97PaddedExt m d ℓ hℓ hs s x = y then
                  (unifDist (Fin m → Bool)).p s * X.p x else 0
            else 0) =
            ∑ x : Fin (m + d) → Bool,
              if eProd (s, y) = ((h, v), p) ∧ gw97PaddedExt m d ℓ hℓ hs s x = y then
                (unifDist (Fin m → Bool)).p s * X.p x else 0 := by
          intro y; by_cases hy : eProd (s, y) = ((h, v), p) <;> simp [hy]
        simp_rw [hpush]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (gw97PaddedExt m d ℓ hℓ hs s x)]
        · simp
        · intro y _ hne; simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      exact Finset.sum_congr rfl fun s _ => hsub s
    rw [hlhs]
    simp_rw [hsum_in]
    rw [Finset.sum_eq_single (eSeed.symm (h, p))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte]
      have hu_eq : (unifDist (Fin m → Bool)).p (eSeed.symm (h, p)) =
          (unifDist HSeed).p h * (unifDist Pad).p p := by
        have hcard : Fintype.card (Fin m → Bool) = Fintype.card HSeed * Fintype.card Pad := by
          rw [← Fintype.card_prod]; exact Fintype.card_congr eSeed
        simp only [unifDist_apply, hcard]
        push_cast; rw [mul_inv]
      rw [hu_eq]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single h]
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Prod.mk.injEq, true_and]
        split_ifs <;> ring
      · intro h' _ hne; refine Finset.sum_eq_zero fun x _ => by simp [hne]
      · intro hm; exact absurd (Finset.mem_univ h) hm
    · intro s _ hne
      have hne' : eSeed s ≠ (h, p) := fun hEq => hne (by
        rw [← hEq]; exact (eSeed.left_inv s).symm)
      simp [hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : mapDist eProd (unifDist ((Fin m → Bool) × Out)) =
      prodDist (unifDist (HSeed × Out)) (unifDist Pad) := by
    rw [prodDist_unif]
    exact mapDist_unif_of_bijective eProd eProd.bijective
  rw [h1, h2, tvDist_prodDist_right]
  exact hcore

/-! ### Explicit GR14 Corollary 20 Parameterization of the Inline GW97 Strong Extractor -/

/-- Target extractor error exponent `e = (c + 1) * b + 3` for `N = 2 ^ b`, `δ = N^{-c}`. -/
def gr14ErrExp (b c : Nat) : Nat := (c + 1) * b + 3

/-- Entropy deficiency `Δ = (c + 2) * b + 2` leaving `> b` bits of message space in Thm 17. -/
def gr14Delta (b c : Nat) : Nat := (c + 2) * b + 2

/-- Half-exponent ceiling `A = (Δ + 2 * e + 3) / 2` for AGHP expander spectral gap. -/
def gr14HalfA (b c : Nat) : Nat := (gr14Delta b c + 2 * gr14ErrExp b c + 3) / 2

/-- Base seed size `B₀ = 6 * A + Δ + 3 * e + 4`. -/
def gr14BaseB0 (b c : Nat) : Nat :=
  6 * gr14HalfA b c + gr14Delta b c + 3 * gr14ErrExp b c + 4

/-- Logarithmic slack `q = Nat.log 2 B₀ + 2` ensuring `m < 2 ^ q`. -/
def gr14SlackQ (b c : Nat) : Nat := Nat.log 2 (gr14BaseB0 b c) + 2

/-- AGHP field exponent `ℓ = A + q`. -/
def gr14Ell (b c : Nat) : Nat := gr14HalfA b c + gr14SlackQ b c

/-- Conditional min-entropy threshold `k_{yz} = 2 * ℓ + 2 * e + 2`. -/
def gr14Kyz (b c : Nat) : Nat := 2 * gr14Ell b c + 2 * gr14ErrExp b c + 2

/-- Source suffix length `d = r - m = 2 * ℓ + Δ + 3 * e + 4`. -/
def gr14DiffD (b c : Nat) : Nat :=
  2 * gr14Ell b c + gr14Delta b c + 3 * gr14ErrExp b c + 4

/-- Seed and output bit-length `m = B₀ + 6 * q` (`= O_c(log N)`). -/
def gr14M (b c : Nat) : Nat := gr14BaseB0 b c + 6 * gr14SlackQ b c

/-- Source bit-length `r = m + d` (`= O_c(log N)`). -/
def gr14R (b c : Nat) : Nat := gr14M b c + gr14DiffD b c

/-- Min-entropy threshold `t₀ = r - Δ`. -/
def gr14T0 (b c : Nat) : Nat := gr14R b c - gr14Delta b c

/-- `gr14Ell b c ≠ 0` for all `b, c`. -/
theorem gr14Ell_ne_zero (b c : Nat) : gr14Ell b c ≠ 0 := by
  unfold gr14Ell gr14SlackQ; omega

/-- Exact seed fit: `gr14DiffD b c + 4 * gr14Ell b c = gr14M b c` (`s_H = m`). -/
theorem gr14_seedH_eq_m (b c : Nat) : gr14DiffD b c + 4 * gr14Ell b c = gr14M b c := by
  unfold gr14DiffD gr14Ell gr14M gr14BaseB0
  omega

/-- Elementary exponential growth lemma: `6 * (n + 2) ≤ 2 ^ (n + 1)` for all `n ≥ 6`. -/
private theorem six_mul_add_two_le_two_pow_succ : ∀ n : Nat, 6 ≤ n → 6 * (n + 2) ≤ 2 ^ (n + 1)
  | n, hn => by
      induction n with
      | zero => omega
      | succ k ih =>
          by_cases hk : 6 ≤ k
          · have h1 := ih hk
            have h2 : 6 ≤ 2 ^ (k + 1) := by
              have : 2 ^ 6 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            rw [Nat.pow_succ, Nat.mul_two]
            omega
          · have hk5 : k = 5 := by omega
            subst hk5
            norm_num

/-- For `b ≥ 1` and `c ≥ 1`, `gr14BaseB0 b c ≥ 64`. -/
theorem gr14BaseB0_ge_64 {b c : Nat} (hb : 1 ≤ b) (hc : 1 ≤ c) : 64 ≤ gr14BaseB0 b c := by
  unfold gr14BaseB0 gr14HalfA gr14Delta gr14ErrExp
  have h1 : 2 ≤ (c + 1) * b := by nlinarith
  have h2 : 3 ≤ (c + 2) * b := by nlinarith
  omega

/-- Slack domination: `gr14M b c < 2 ^ gr14SlackQ b c` for all `b ≥ 1, c ≥ 1`. -/
theorem gr14M_lt_two_pow_slack {b c : Nat} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    gr14M b c < 2 ^ gr14SlackQ b c := by
  set B0 := gr14BaseB0 b c with hB0
  have h64 : 64 ≤ B0 := gr14BaseB0_ge_64 hb hc
  set n := Nat.log 2 B0 with hn
  have hn6 : 6 ≤ n := by
    have : 2 ^ 6 ≤ B0 := by omega
    exact Nat.le_log_of_pow_le (by omega) this
  have hB0_lt : B0 < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by omega) B0
  have h6q : 6 * (n + 2) ≤ 2 ^ (n + 1) := six_mul_add_two_le_two_pow_succ n hn6
  have hq_eq : gr14SlackQ b c = n + 2 := rfl
  unfold gr14M
  rw [← hB0, hq_eq, show n + 2 = (n + 1) + 1 by omega, Nat.pow_succ, Nat.mul_two]
  omega

/-- Linear upper bound on `gr14M b c`: `gr14M b c ≤ 26 * (c + 2) * b + 96` (`b ≥ 1, c ≥ 1`). -/
theorem gr14M_le_linear {b c : Nat} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    gr14M b c ≤ 26 * (c + 2) * b + 96 := by
  set B0 := gr14BaseB0 b c with hB0
  have h64 : 64 ≤ B0 := gr14BaseB0_ge_64 hb hc
  have hq_le : 6 * gr14SlackQ b c ≤ B0 := by
    set n := Nat.log 2 B0
    have hn6 : 6 ≤ n := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 6 ≤ B0)
    have hpow_le : 2 ^ n ≤ B0 := Nat.pow_log_le_self 2 (by omega)
    have h6_le_pow : ∀ k : Nat, 6 ≤ k → 6 * (k + 2) ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ j ih =>
          by_cases hj : 6 ≤ j
          · have h1 := ih hj
            have h2 : 6 ≤ 2 ^ j := by
              have : 2 ^ 6 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
              omega
            rw [Nat.pow_succ, Nat.mul_two]; omega
          · have hj5 : j = 5 := by omega
            subst hj5; norm_num
    exact le_trans (h6_le_pow n hn6) hpow_le
  have hB0_le : B0 ≤ 13 * (c + 2) * b + 48 := by
    unfold B0 gr14BaseB0 gr14HalfA gr14Delta gr14ErrExp
    have hcb : (c + 1) * b ≤ (c + 2) * b := Nat.mul_le_mul_right b (by omega)
    have hA : 6 * ((gr14Delta b c + 2 * gr14ErrExp b c + 3) / 2) ≤
        3 * (gr14Delta b c + 2 * gr14ErrExp b c + 3) := by omega
    unfold gr14Delta gr14ErrExp at hA
    nlinarith
  unfold gr14M
  nlinarith

/-- Linear upper bound on `gr14R b c`: `gr14R b c ≤ 52 * (c + 2) * b + 192` (`b ≥ 1, c ≥ 1`). -/
theorem gr14R_le_linear {b c : Nat} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    gr14R b c ≤ 52 * (c + 2) * b + 192 := by
  have hm := gr14M_le_linear hb hc
  have hd : gr14DiffD b c ≤ gr14M b c := by
    have := gr14_seedH_eq_m b c; omega
  unfold gr14R
  nlinarith

/-- Concrete strong extractor `gr14BaseExt b c : {0,1}^m × {0,1}^r → {0,1}^m` instantiated from
`gw97PaddedExt` at GR14 Corollary 20 parameters. -/
noncomputable def gr14BaseExt (b c : Nat) :
    (Fin (gr14M b c) → Bool) → (Fin (gr14R b c) → Bool) → (Fin (gr14M b c) → Bool) :=
  gw97PaddedExt (gr14M b c) (gr14DiffD b c) (gr14Ell b c)
    (gr14Ell_ne_zero b c) (le_of_eq (gr14_seedH_eq_m b c))

/-- Pure-`ℚ` algebraic helper for the AGHP spectral bound, isolating `Nat.log` from `field_simp`. -/
private theorem gr14_aghp_exp_bound (m ℓ Δ e A q : Nat)
    (hm_lt : m < 2 ^ q) (hℓ_eq : ℓ = A + q) (h2A : Δ + 2 * e + 2 ≤ 2 * A) :
    (((m - 1 : Nat) : ℚ) / (2 : ℚ) ^ ℓ) ^ 2 * (2 : ℚ) ^ Δ ≤
      4 * ((1 : ℚ) / (2 : ℚ) ^ (e + 2)) ^ 2 := by
  have hm1_le : ((m - 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ q := by
    have : m - 1 ≤ 2 ^ q := by omega
    exact_mod_cast this
  have hpow_le : (2 : ℚ) ^ (Δ + 2 * e + 2) ≤ (2 : ℚ) ^ (2 * A) :=
    pow_le_pow_right₀ (by norm_num) h2A
  have hdiv_le : ((m - 1 : Nat) : ℚ) / (2 : ℚ) ^ ℓ ≤ (1 : ℚ) / (2 : ℚ) ^ A := by
    rw [hℓ_eq, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      ((m - 1 : Nat) : ℚ) * (2 : ℚ) ^ A ≤ (2 : ℚ) ^ q * (2 : ℚ) ^ A :=
        mul_le_mul_of_nonneg_right hm1_le (by positivity)
      _ = 1 * ((2 : ℚ) ^ A * (2 : ℚ) ^ q) := by ring
  have hsq_le : (((m - 1 : Nat) : ℚ) / (2 : ℚ) ^ ℓ) ^ 2 ≤ ((1 : ℚ) / (2 : ℚ) ^ A) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiv_le 2
  calc
    (((m - 1 : Nat) : ℚ) / (2 : ℚ) ^ ℓ) ^ 2 * (2 : ℚ) ^ Δ
        ≤ ((1 : ℚ) / (2 : ℚ) ^ A) ^ 2 * (2 : ℚ) ^ Δ :=
          mul_le_mul_of_nonneg_right hsq_le (by positivity)
    _ = (2 : ℚ) ^ Δ / (2 : ℚ) ^ (2 * A) := by
          rw [div_pow, one_pow, ← pow_mul, mul_comm A 2]; ring
    _ ≤ (2 : ℚ) ^ Δ / (2 : ℚ) ^ (Δ + 2 * e + 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    _ = 4 * ((1 : ℚ) / (2 : ℚ) ^ (e + 2)) ^ 2 := by
          have h2e : (2 : ℚ) ^ (2 * e) = ((2 : ℚ) ^ e) ^ 2 := by rw [← pow_mul, mul_comm]
          have hpow_l : (2 : ℚ) ^ (Δ + 2 * e + 2) =
              (2 : ℚ) ^ Δ * ((2 : ℚ) ^ e) ^ 2 * 4 := by
            rw [pow_add, pow_add, h2e]; norm_num
          have hpow_r : (2 : ℚ) ^ (e + 2) = (2 : ℚ) ^ e * 4 := by
            rw [pow_add]; norm_num
          rw [hpow_l, hpow_r]
          have h1 : (2 : ℚ) ^ Δ ≠ 0 := by positivity
          have h2 : (2 : ℚ) ^ e ≠ 0 := by positivity
          field_simp [h1, h2]

/-- Pure-`ℚ` algebraic helper for the error-sum identity, isolating `Nat.log` from `field_simp`. -/
private theorem gr14_err_sum_eq (d kyz Δ e : Nat) (hd_eq : d = (kyz + Δ) + (e + 2)) :
    (2 : ℚ) ^ (kyz + Δ) / (2 : ℚ) ^ d + (1 : ℚ) / (2 : ℚ) ^ (e + 1 + 1) +
      (1 : ℚ) / (2 : ℚ) ^ (e + 2) = (3 : ℚ) / (2 : ℚ) ^ (e + 2) := by
  have hfirst_eq : (2 : ℚ) ^ (kyz + Δ) / (2 : ℚ) ^ d = (1 : ℚ) / (2 : ℚ) ^ (e + 2) := by
    rw [hd_eq, pow_add (2 : ℚ) (kyz + Δ) (e + 2)]
    have h1 : (2 : ℚ) ^ (kyz + Δ) ≠ 0 := by positivity
    rw [div_mul_eq_div_div, div_self h1]
  rw [hfirst_eq]; ring

/-- **Inline GR14 Corollary 20 Base Strong Extractor Theorem (`gr14_cor20_baseExt_isStrongExtractor`):**
For every `b ≥ 1` and `c ≥ 1`, `gr14BaseExt b c` is a `(gr14T0 b c, 3 / 2 ^ ((c + 1) * b + 5))`
strong extractor, with `3 / 2 ^ ((c + 1) * b + 5) < (1 / 2 ^ (c * b)) / 2 ^ (b + 2)` and
`gr14R b c - gr14T0 b c = (c + 2) * b + 2`. -/
theorem gr14_cor20_baseExt_isStrongExtractor {b c : Nat} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    IsStrongExtractor (gr14BaseExt b c) (gr14T0 b c)
      ((3 : ℚ) / (2 : ℚ) ^ (gr14ErrExp b c + 2)) ∧
    (3 : ℚ) / (2 : ℚ) ^ (gr14ErrExp b c + 2) <
      ((1 : ℚ) / (2 : ℚ) ^ (c * b)) / (2 : ℚ) ^ (b + 2) ∧
    gr14R b c - gr14T0 b c = (c + 2) * b + 2 := by
  have hDelta_le : gr14Delta b c ≤ gr14M b c + gr14DiffD b c := by
    have : gr14Delta b c ≤ gr14DiffD b c := by unfold gr14DiffD; omega
    omega
  have hLHL : 2 * gr14Ell b c + 2 * (gr14ErrExp b c + 1) ≤ gr14Kyz b c := by
    unfold gr14Kyz; omega
  have h2A : gr14Delta b c + 2 * gr14ErrExp b c + 2 ≤ 2 * gr14HalfA b c := by
    unfold gr14HalfA; omega
  have hExp := gr14_aghp_exp_bound (gr14M b c) (gr14Ell b c) (gr14Delta b c) (gr14ErrExp b c)
    (gr14HalfA b c) (gr14SlackQ b c) (gr14M_lt_two_pow_slack hb hc) rfl h2A
  have hraw := gw97_padded_strong_extractor (gr14M b c) (gr14DiffD b c) (gr14Ell b c)
    (gr14Delta b c) (gr14Kyz b c) (gr14ErrExp b c + 1)
    (gr14Ell_ne_zero b c) (le_of_eq (gr14_seedH_eq_m b c)) hDelta_le hLHL (by positivity) hExp
  have hd_eq : gr14DiffD b c = (gr14Kyz b c + gr14Delta b c) + (gr14ErrExp b c + 2) := by
    unfold gr14DiffD gr14Kyz; omega
  have hsum_eq := gr14_err_sum_eq (gr14DiffD b c) (gr14Kyz b c) (gr14Delta b c)
    (gr14ErrExp b c) hd_eq
  have hT0_eq : gr14M b c + gr14DiffD b c - gr14Delta b c = gr14T0 b c := rfl
  rw [hsum_eq, hT0_eq] at hraw
  refine ⟨hraw, ?_, ?_⟩
  · have hexp_eq : gr14ErrExp b c + 2 = c * b + (b + 2) + 3 := by
      unfold gr14ErrExp; ring
    rw [hexp_eq, pow_add, pow_add]
    have h1 : (0 : ℚ) < (2 : ℚ) ^ (c * b) := by positivity
    have h2 : (0 : ℚ) < (2 : ℚ) ^ (b + 2) := by positivity
    have hmul : ((1 : ℚ) / (2 : ℚ) ^ (c * b)) / (2 : ℚ) ^ (b + 2) =
        (8 : ℚ) / ((2 : ℚ) ^ (c * b) * (2 : ℚ) ^ (b + 2) * (2 : ℚ) ^ 3) := by
      have h1ne : (2 : ℚ) ^ (c * b) ≠ 0 := ne_of_gt h1
      have h2ne : (2 : ℚ) ^ (b + 2) ≠ 0 := ne_of_gt h2
      field_simp [h1ne, h2ne]; norm_num
    rw [hmul]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  · unfold gr14T0 gr14R
    have : gr14Delta b c ≤ gr14M b c + gr14DiffD b c := hDelta_le
    unfold gr14Delta at this ⊢
    omega

end GW97StrongExtractor

end PNP.GR14UnicastAndComposedExtractorCore

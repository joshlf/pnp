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
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BogdanovTrevisanAMDerandCore

/-!
# Aiello–Håstad (1991) Core: Statistical Distance, SZK Interactive Model, and Goldwasser–Sipser Hashing

This module builds the rational-arithmetic probability, interactive-proof, statistical
zero-knowledge, and universal-hashing foundations for our formalization of William Aiello and
Johan Håstad, *"Statistical zero-knowledge languages can be recognized in two rounds"*,
*Journal of Computer and System Sciences* **42**(3):327–345, 1991
(`doi:10.1016/0022-0000(91)90006-q`).

## Contents

1. **Finite-Support Rational Distributions (`FinDist` and `statDist`, Section 1):**
   - Pure-`ℚ` finite-support probability distributions (`FinDist α`), uniform distributions
     (`uniformDist`), pushforwards (`pushforward`), product distributions (`prodDist`), and
     `t`-fold parallel power distributions (`powDist`).
   - Exact statistical (total variation) distance `statDist P Q = (1 / 2) * ∑ x, |P x - Q x|`
     with symmetry, bounds `0 ≤ statDist P Q ≤ 1`, triangle inequality, data-processing
     inequality (`statDist_pushforward_le`), product-distribution subadditivity
     (`statDist_prodDist_le`, `statDist_powDist_le`), positive-excess representation
     (`statDist_eq_sum_pos`), and acceptance-probability Lipschitz bound
     (`abs_probEvent_sub_le_statDist`).
2. **Pairwise-Independent Hash Families and Goldwasser–Sipser Set Lower Bound (Section 2):**
   - Abstract uniform pairwise-independent hash family (`PairwiseIndepHash ι α β`), exact
     first- and second-moment bounds over `ℚ` (union-bound soundness `≤ |S| / |β|` and
     Cauchy–Schwarz / Paley–Zygmund completeness `≥ |S| / (|β| + |S|)`).
   - Concrete prime-field affine hash family `zmodAffineHash p` (`x ↦ a * x + b` on `ZMod p`)
     proved uniform and pairwise independent.
   - Concrete `2`-round Goldwasser–Sipser set lower-bound protocol `gsLowerBoundProtocol` on
     `4`-fold padded products with exact completeness `≥ 3/4` (`|S| ≥ K`) and soundness
     `≤ 1/4` (`4 * |S| ≤ K`), plus rational-probability wrappers for `gf2Hash` over binary words.
3. **Interactive Proofs, Arthur–Merlin `2`-Round Protocols, and `InSZK` (Section 3):**
   - General `k`-round private-coin interactive proof systems (`KRoundInteractiveSystem`) with
     exact rational real-transcript distributions `kRoundRealTranscript` and honest-verifier
     simulators `KRoundSimulator`.
   - Certified polynomial-time (`CorePolyTimeFn`) `2`-round Arthur–Merlin protocols
     (`AMProtocol`, `InAM`, `InCoAM`), public-coin interactive proof systems (`InteractiveSystem`),
     transcript simulators (`TranscriptSimulator`), and Statistical Zero-Knowledge
     (`InSZKParams`, `InSZK`).
-/

set_option autoImplicit false

namespace PNP.AH91StatDistAndSZKModelCore

open scoped BigOperators
open PNP.HeytingRefutationLattice
  (pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn core_id core_const core_comp core_pair core_fst core_snd core_fst_of core_snd_of
    core_append core_iteBool core_consBit_of)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.ImpagliazzoFiveWorldsCore
  (gf2Hash gf2Hash_length core_gf2Hash core_boundedIndexFold)
open PNP.BogdanovTrevisanAMDerandCore
  (gf2ZeroCount gf2Hash_zero_miss_ub gf2Hash_zero_any_ub
    core_andBit core_orBit core_notBit core_eqBit core_polyUnary core_lenEqPoly)

/-- Binary word type `List Bool`. -/
abbrev Word := List Bool

/-- Language predicate over binary words. -/
abbrev Lang := Word → Bool

/-- Pointwise complement of a binary-word language. -/
def langCompl (L : Lang) : Lang := fun x => !(L x)

/-- Double complement of a language is the original language. -/
@[simp] theorem langCompl_involutive (L : Lang) : langCompl (langCompl L) = L := by
  funext x
  simp [langCompl]

/-! ## Section 1: Finite-Support Rational Distributions and Statistical Distance -/

/-- A finite-support rational probability distribution over a finite type `α`. -/
structure FinDist (α : Type) [Fintype α] where
  -- Probability mass assigned to each outcome `x : α`.
  prob : α → ℚ
  -- Every outcome has non-negative probability mass.
  nonneg : ∀ x : α, 0 ≤ prob x
  -- Probability masses sum to `1`.
  sum_eq_one : ∑ x : α, prob x = 1

/-- Every outcome in a `FinDist` has probability at most `1`. -/
theorem FinDist.prob_le_one {α : Type} [Fintype α] (P : FinDist α) (x : α) :
    P.prob x ≤ 1 := by
  have hle : P.prob x ≤ ∑ y : α, P.prob y :=
    Finset.single_le_sum (fun y _ => P.nonneg y) (Finset.mem_univ x)
  linarith [P.sum_eq_one]

/-- The uniform distribution over a nonempty finite type `α`. -/
def uniformDist (α : Type) [Fintype α] [Nonempty α] : FinDist α where
  prob := fun _ => (1 : ℚ) / (Fintype.card α : ℚ)
  nonneg := fun _ => by positivity
  sum_eq_one := by
    have hpos : (0 : ℚ) < (Fintype.card α : ℚ) := by
      exact_mod_cast Fintype.card_pos (α := α)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [ne_of_gt hpos]

/-- Pushforward (marginal / image) of `P : FinDist α` along `f : α → β`. -/
def pushforward {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (P : FinDist α) : FinDist β where
  prob := fun b => ∑ a ∈ Finset.univ.filter (fun a => f a = b), P.prob a
  nonneg := fun b => Finset.sum_nonneg fun a _ => P.nonneg a
  sum_eq_one := by
    have hpart :
        ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a : α => f a = b), P.prob a =
          ∑ a : α, P.prob a := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
        (fun a _ => Finset.mem_univ (f a))]
    rw [hpart, P.sum_eq_one]

/-- Product distribution `P × Q` of independent distributions `P : FinDist α` and `Q : FinDist β`. -/
def prodDist {α β : Type} [Fintype α] [Fintype β]
    (P : FinDist α) (Q : FinDist β) : FinDist (α × β) where
  prob := fun ab => P.prob ab.1 * Q.prob ab.2
  nonneg := fun ab => mul_nonneg (P.nonneg ab.1) (Q.nonneg ab.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ a : α, ∑ b : β, P.prob a * Q.prob b
          = ∑ a : α, P.prob a * ∑ b : β, Q.prob b := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
      _ = ∑ a : α, P.prob a * 1 := by simp only [Q.sum_eq_one]
      _ = 1 := by simp only [mul_one, P.sum_eq_one]

/-- `t`-fold independent product distribution `P^t` on `Fin t → α`. -/
def powDist {α : Type} [Fintype α] (t : Nat) (P : FinDist α) : FinDist (Fin t → α) where
  prob := fun v => ∏ i : Fin t, P.prob (v i)
  nonneg := fun v => Finset.prod_nonneg fun i _ => P.nonneg (v i)
  sum_eq_one := by
    have h : ∑ v : Fin t → α, ∏ i : Fin t, P.prob (v i) = ∏ _i : Fin t, ∑ a : α, P.prob a :=
      (Fintype.prod_sum (fun (_ : Fin t) (a : α) => P.prob a)).symm
    rw [h]
    simp only [P.sum_eq_one, Finset.prod_const_one]

/-- Probability of a Boolean event `E : α → Bool` under `P : FinDist α`. -/
def probEvent {α : Type} [Fintype α] (P : FinDist α) (E : α → Bool) : ℚ :=
  ∑ x ∈ Finset.univ.filter (fun x => E x = true), P.prob x

/-- Event probabilities are non-negative. -/
theorem probEvent_nonneg {α : Type} [Fintype α] (P : FinDist α) (E : α → Bool) :
    0 ≤ probEvent P E :=
  Finset.sum_nonneg fun x _ => P.nonneg x

/-- Event probabilities are at most `1`. -/
theorem probEvent_le_one {α : Type} [Fintype α] (P : FinDist α) (E : α → Bool) :
    probEvent P E ≤ 1 := by
  unfold probEvent
  have hle : ∑ x ∈ Finset.univ.filter (fun x => E x = true), P.prob x ≤ ∑ x : α, P.prob x :=
    Finset.sum_le_univ_sum_of_nonneg P.nonneg
  linarith [P.sum_eq_one]

/-- Complement rule for `probEvent`: `Pr[E] + Pr[¬E] = 1`. -/
theorem probEvent_add_compl {α : Type} [Fintype α] (P : FinDist α) (E : α → Bool) :
    probEvent P E + probEvent P (fun x => !(E x)) = 1 := by
  unfold probEvent
  have hfilt :
      Finset.univ.filter (fun x : α => (!(E x)) = true) =
        Finset.univ.filter (fun x : α => ¬ (E x = true)) := by
    ext x
    simp
  rw [hfilt, Finset.sum_filter_add_sum_filter_not, P.sum_eq_one]

/-- Monotonicity of `probEvent` under event implication. -/
theorem probEvent_mono {α : Type} [Fintype α] (P : FinDist α) {E₁ E₂ : α → Bool}
    (h : ∀ x, E₁ x = true → E₂ x = true) :
    probEvent P E₁ ≤ probEvent P E₂ := by
  unfold probEvent
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => P.nonneg x)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact h x hx

/-- Union bound for `probEvent` over disjunction. -/
theorem probEvent_or_le {α : Type} [Fintype α] (P : FinDist α) (E₁ E₂ : α → Bool) :
    probEvent P (fun x => E₁ x || E₂ x) ≤ probEvent P E₁ + probEvent P E₂ := by
  unfold probEvent
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hp := P.nonneg x
  cases h1 : E₁ x
  · cases h2 : E₂ x <;> simp [h1, h2]
  · cases h2 : E₂ x
    · simp [h1, h2]
    · simp only [h1, h2, Bool.or_self, ↓reduceIte]
      linarith

/-- Pushforward preserves event probabilities: `Pr_{f(P)}[E] = Pr_P[E ∘ f]`. -/
theorem probEvent_pushforward {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (P : FinDist α) (E : β → Bool) :
    probEvent (pushforward f P) E = probEvent P (fun a => E (f a)) := by
  unfold probEvent pushforward
  simp only
  have h1 :
      ∑ b ∈ Finset.univ.filter (fun b : β => E b = true),
        ∑ a ∈ Finset.univ.filter (fun a : α => f a = b), P.prob a =
      ∑ b ∈ Finset.univ.filter (fun b : β => E b = true),
        ∑ a ∈ (Finset.univ.filter (fun a : α => E (f a) = true)).filter (fun a => f a = b),
          P.prob a := by
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hfa => ⟨by rw [hfa]; exact hb, hfa⟩, fun h => h.2⟩
  rw [h1]
  exact Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun a : α => E (f a) = true))
    (t := Finset.univ.filter (fun b : β => E b = true))
    (g := f) (f := P.prob)
    (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha)

/-- Exact total variation (statistical) distance between two finite-support rational distributions:
`statDist P Q = (1 / 2) * ∑ x, |P.prob x - Q.prob x|`. -/
def statDist {α : Type} [Fintype α] (P Q : FinDist α) : ℚ :=
  ((1 : ℚ) / 2) * ∑ x : α, |P.prob x - Q.prob x|

/-- Statistical distance from a distribution to itself is `0`. -/
@[simp] theorem statDist_self {α : Type} [Fintype α] (P : FinDist α) :
    statDist P P = 0 := by
  simp [statDist]

/-- Symmetry of statistical distance: `statDist P Q = statDist Q P`. -/
theorem statDist_comm {α : Type} [Fintype α] (P Q : FinDist α) :
    statDist P Q = statDist Q P := by
  unfold statDist
  congr 1
  refine Finset.sum_congr rfl fun x _ => abs_sub_comm (P.prob x) (Q.prob x)

/-- Non-negativity of statistical distance: `0 ≤ statDist P Q`. -/
theorem statDist_nonneg {α : Type} [Fintype α] (P Q : FinDist α) :
    0 ≤ statDist P Q := by
  unfold statDist
  have hsum : 0 ≤ ∑ x : α, |P.prob x - Q.prob x| :=
    Finset.sum_nonneg fun x _ => abs_nonneg _
  linarith

/-- Upper bound on statistical distance: `statDist P Q ≤ 1`. -/
theorem statDist_le_one {α : Type} [Fintype α] (P Q : FinDist α) :
    statDist P Q ≤ 1 := by
  unfold statDist
  have hterm : ∀ x : α, |P.prob x - Q.prob x| ≤ P.prob x + Q.prob x := by
    intro x
    have hp := P.nonneg x
    have hq := Q.nonneg x
    rw [abs_le]
    constructor <;> linarith
  have hsum : ∑ x : α, |P.prob x - Q.prob x| ≤ ∑ x : α, (P.prob x + Q.prob x) :=
    Finset.sum_le_sum fun x _ => hterm x
  rw [Finset.sum_add_distrib, P.sum_eq_one, Q.sum_eq_one] at hsum
  linarith

/-- Triangle inequality for statistical distance:
`statDist P R ≤ statDist P Q + statDist Q R`. -/
theorem statDist_triangle {α : Type} [Fintype α] (P Q R : FinDist α) :
    statDist P R ≤ statDist P Q + statDist Q R := by
  unfold statDist
  have hsum :
      ∑ x : α, |P.prob x - R.prob x| ≤
        ∑ x : α, (|P.prob x - Q.prob x| + |Q.prob x - R.prob x|) :=
    Finset.sum_le_sum fun x _ => abs_sub_le (P.prob x) (Q.prob x) (R.prob x)
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-- Positive-excess representation of statistical distance:
`statDist P Q = ∑ x with Q.prob x ≤ P.prob x, (P.prob x - Q.prob x)`. -/
theorem statDist_eq_sum_pos {α : Type} [Fintype α] (P Q : FinDist α) :
    statDist P Q = ∑ x ∈ Finset.univ.filter (fun x => Q.prob x ≤ P.prob x), (P.prob x - Q.prob x) := by
  let S := Finset.univ.filter (fun x : α => Q.prob x ≤ P.prob x)
  let T := Finset.univ.filter (fun x : α => ¬ Q.prob x ≤ P.prob x)
  have hzero :
      (∑ x ∈ S, (P.prob x - Q.prob x)) + (∑ x ∈ T, (P.prob x - Q.prob x)) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_sub_distrib, P.sum_eq_one, Q.sum_eq_one,
      sub_self]
  have habs :
      ∑ x : α, |P.prob x - Q.prob x| =
        (∑ x ∈ S, |P.prob x - Q.prob x|) + (∑ x ∈ T, |P.prob x - Q.prob x|) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hS : ∑ x ∈ S, |P.prob x - Q.prob x| = ∑ x ∈ S, (P.prob x - Q.prob x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact abs_of_nonneg (sub_nonneg.mpr hx)
  have hT : ∑ x ∈ T, |P.prob x - Q.prob x| = -(∑ x ∈ T, (P.prob x - Q.prob x)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
    rw [abs_of_neg (sub_neg.mpr hx)]
  unfold statDist
  rw [habs, hS, hT]
  linarith

/-- Any subset excess `∑ x ∈ A, (P.prob x - Q.prob x)` is bounded above by `statDist P Q`. -/
theorem sum_sub_le_statDist {α : Type} [Fintype α] (P Q : FinDist α) (A : Finset α) :
    ∑ x ∈ A, (P.prob x - Q.prob x) ≤ statDist P Q := by
  classical
  rw [statDist_eq_sum_pos]
  let S := Finset.univ.filter (fun x : α => Q.prob x ≤ P.prob x)
  have h1 :
      ∑ x ∈ A, (P.prob x - Q.prob x) ≤ ∑ x ∈ A ∩ S, (P.prob x - Q.prob x) := by
    have hpart :
        ∑ x ∈ A, (P.prob x - Q.prob x) =
          (∑ x ∈ A.filter (fun x => Q.prob x ≤ P.prob x), (P.prob x - Q.prob x)) +
          (∑ x ∈ A.filter (fun x => ¬ Q.prob x ≤ P.prob x), (P.prob x - Q.prob x)) :=
      (Finset.sum_filter_add_sum_filter_not A (fun x => Q.prob x ≤ P.prob x) _).symm
    have hneg : ∑ x ∈ A.filter (fun x => ¬ Q.prob x ≤ P.prob x), (P.prob x - Q.prob x) ≤ 0 := by
      refine Finset.sum_nonpos fun x hx => ?_
      simp only [Finset.mem_filter, not_le] at hx
      linarith [hx.2]
    have hcap : A.filter (fun x => Q.prob x ≤ P.prob x) = A ∩ S := by
      ext x
      simp [S]
    rw [hcap] at hpart
    linarith [hpart, hneg]
  have h2 : ∑ x ∈ A ∩ S, (P.prob x - Q.prob x) ≤ ∑ x ∈ S, (P.prob x - Q.prob x) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x hx _ => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    linarith
  exact le_trans h1 h2

/-- Acceptance-probability Lipschitz bound:
`|probEvent P E - probEvent Q E| ≤ statDist P Q`. -/
theorem abs_probEvent_sub_le_statDist {α : Type} [Fintype α]
    (P Q : FinDist α) (E : α → Bool) :
    |probEvent P E - probEvent Q E| ≤ statDist P Q := by
  let A := Finset.univ.filter (fun x : α => E x = true)
  rw [abs_le]
  constructor
  · have hqp := sum_sub_le_statDist Q P A
    rw [statDist_comm] at hqp
    have heq : probEvent Q E - probEvent P E = ∑ x ∈ A, (Q.prob x - P.prob x) := by
      simp only [probEvent, A, Finset.sum_sub_distrib]
    linarith
  · have hpq := sum_sub_le_statDist P Q A
    have heq : probEvent P E - probEvent Q E = ∑ x ∈ A, (P.prob x - Q.prob x) := by
      simp only [probEvent, A, Finset.sum_sub_distrib]
    linarith

/-- Data-processing inequality for statistical distance:
applying any deterministic function `f : α → β` cannot increase `statDist`. -/
theorem statDist_pushforward_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (P Q : FinDist α) :
    statDist (pushforward f P) (pushforward f Q) ≤ statDist P Q := by
  unfold statDist pushforward
  simp only
  have hterm : ∀ b : β,
      |∑ a ∈ Finset.univ.filter (fun a => f a = b), P.prob a -
        ∑ a ∈ Finset.univ.filter (fun a => f a = b), Q.prob a| ≤
        ∑ a ∈ Finset.univ.filter (fun a => f a = b), |P.prob a - Q.prob a| := by
    intro b
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum :
      ∑ b : β, |∑ a ∈ Finset.univ.filter (fun a => f a = b), P.prob a -
        ∑ a ∈ Finset.univ.filter (fun a => f a = b), Q.prob a| ≤
        ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => f a = b), |P.prob a - Q.prob a| :=
    Finset.sum_le_sum fun b _ => hterm b
  have hpart :
      ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => f a = b), |P.prob a - Q.prob a| =
        ∑ a : α, |P.prob a - Q.prob a| := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun a _ => Finset.mem_univ (f a))]
  rw [hpart] at hsum
  linarith

/-- Product-distribution subadditivity for statistical distance:
`statDist (prodDist P₁ P₂) (prodDist Q₁ Q₂) ≤ statDist P₁ Q₁ + statDist P₂ Q₂`. -/
theorem statDist_prodDist_le {α β : Type} [Fintype α] [Fintype β]
    (P₁ Q₁ : FinDist α) (P₂ Q₂ : FinDist β) :
    statDist (prodDist P₁ P₂) (prodDist Q₁ Q₂) ≤ statDist P₁ Q₁ + statDist P₂ Q₂ := by
  have htri := statDist_triangle (prodDist P₁ P₂) (prodDist Q₁ P₂) (prodDist Q₁ Q₂)
  have hleft : statDist (prodDist P₁ P₂) (prodDist Q₁ P₂) = statDist P₁ Q₁ := by
    unfold statDist prodDist
    congr 1
    rw [Fintype.sum_prod_type]
    calc
      ∑ a : α, ∑ b : β, |P₁.prob a * P₂.prob b - Q₁.prob a * P₂.prob b|
          = ∑ a : α, ∑ b : β, |P₁.prob a - Q₁.prob a| * P₂.prob b := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [← sub_mul, abs_mul, abs_of_nonneg (P₂.nonneg b)]
      _ = ∑ a : α, |P₁.prob a - Q₁.prob a| * ∑ b : β, P₂.prob b := by
              refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
      _ = ∑ a : α, |P₁.prob a - Q₁.prob a| := by simp only [P₂.sum_eq_one, mul_one]
  have hright : statDist (prodDist Q₁ P₂) (prodDist Q₁ Q₂) = statDist P₂ Q₂ := by
    unfold statDist prodDist
    congr 1
    rw [Fintype.sum_prod_type]
    calc
      ∑ a : α, ∑ b : β, |Q₁.prob a * P₂.prob b - Q₁.prob a * Q₂.prob b|
          = ∑ a : α, ∑ b : β, Q₁.prob a * |P₂.prob b - Q₂.prob b| := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg (Q₁.nonneg a)]
      _ = ∑ a : α, Q₁.prob a * ∑ b : β, |P₂.prob b - Q₂.prob b| := by
              refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
      _ = (∑ a : α, Q₁.prob a) * ∑ b : β, |P₂.prob b - Q₂.prob b| := by
              rw [← Finset.sum_mul]
      _ = ∑ b : β, |P₂.prob b - Q₂.prob b| := by rw [Q₁.sum_eq_one, one_mul]
  linarith

/-- `t`-fold parallel product subadditivity for statistical distance:
`statDist (powDist t P) (powDist t Q) ≤ t * statDist P Q`. -/
theorem statDist_powDist_le {α : Type} [Fintype α] (t : Nat) (P Q : FinDist α) :
    statDist (powDist t P) (powDist t Q) ≤ (t : ℚ) * statDist P Q := by
  induction t with
  | zero =>
      have h0 : statDist (powDist 0 P) (powDist 0 Q) = 0 := by
        unfold statDist powDist
        simp
      simp [h0]
  | succ t ih =>
      let e : (Fin (t + 1) → α) ≃ α × (Fin t → α) :=
        { toFun := fun v => (v 0, fun i => v i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun v => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun p => by
            rcases p with ⟨a, w⟩
            simp }
      have hsum_eq :
          ∑ v : Fin (t + 1) → α, |(powDist (t + 1) P).prob v - (powDist (t + 1) Q).prob v| =
          ∑ p : α × (Fin t → α),
            |(prodDist P (powDist t P)).prob p - (prodDist Q (powDist t Q)).prob p| := by
        refine Fintype.sum_equiv e _ _ fun v => ?_
        simp only [e, Equiv.coe_fn_mk, powDist, prodDist, Fin.prod_univ_succ]
      have hsd_eq :
          statDist (powDist (t + 1) P) (powDist (t + 1) Q) =
            statDist (prodDist P (powDist t P)) (prodDist Q (powDist t Q)) := by
        unfold statDist
        rw [hsum_eq]
      rw [hsd_eq]
      have hprod := statDist_prodDist_le P Q (powDist t P) (powDist t Q)
      push_cast
      linarith

/-! ## Section 2: Pairwise-Independent Hash Families & Goldwasser–Sipser Set Lower Bound -/

/-- A uniform pairwise-independent hash family `eval : ι → α → β` indexed by a nonempty finite key
space `ι`, mapping `α` into a nonempty finite codomain `β`. -/
structure PairwiseIndepHash (ι α β : Type) [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] where
  -- Hash evaluation `eval h x : β`.
  eval : ι → α → β
  -- Key space is nonempty.
  key_nonempty : Nonempty ι
  -- Codomain is nonempty.
  cod_nonempty : Nonempty β
  -- 1-wise uniformity: for every `x` and `y`, `#{h | eval h x = y} * |β| = |ι|`.
  uniform : ∀ (x : α) (y : β),
    (Finset.univ.filter (fun h : ι => eval h x = y)).card * Fintype.card β = Fintype.card ι
  -- 2-wise pairwise independence: for distinct `x₁ ≠ x₂` and arbitrary `y₁, y₂`,
  -- `#{h | eval h x₁ = y₁ ∧ eval h x₂ = y₂} * |β|² = |ι|`.
  pairwise : ∀ {x₁ x₂ : α} (y₁ y₂ : β), x₁ ≠ x₂ →
    (Finset.univ.filter (fun h : ι => eval h x₁ = y₁ ∧ eval h x₂ = y₂)).card *
      (Fintype.card β * Fintype.card β) = Fintype.card ι

/-- Number of elements in `S : Finset α` that hash to `y : β` under key `h : ι`. -/
def hashHitCount {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) (h : ι) : Nat :=
  (S.filter (fun x => H.eval h x = y)).card

/-- Exact rational probability over `h ∼ ι` that some element of `S` hashes to `y`. -/
def hashHitProb {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) : ℚ :=
  ((Finset.univ.filter (fun h : ι => ∃ x ∈ S, H.eval h x = y)).card : ℚ) /
    (Fintype.card ι : ℚ)

/-- First-moment identity for `hashHitCount`: `∑ h, N(h) * |β| = |S| * |ι|`. -/
theorem hashHitCount_sum {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) :
    (∑ h : ι, hashHitCount H S y h) * Fintype.card β = S.card * Fintype.card ι := by
  have hswap :
      ∑ h : ι, hashHitCount H S y h =
        ∑ x ∈ S, (Finset.univ.filter (fun h : ι => H.eval h x = y)).card := by
    simp only [hashHitCount, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, Finset.sum_mul]
  calc
    ∑ x ∈ S, (Finset.univ.filter (fun h : ι => H.eval h x = y)).card * Fintype.card β
        = ∑ _x ∈ S, Fintype.card ι := Finset.sum_congr rfl fun x _ => H.uniform x y
    _ = S.card * Fintype.card ι := by rw [Finset.sum_const, smul_eq_mul]

/-- Second-moment identity for `hashHitCount` under pairwise independence:
`∑ h, N(h)² * |β|² = |S| * |β| * |ι| + |S| * (|S| - 1) * |ι|`. -/
theorem hashHitCount_sq_sum {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) :
    (∑ h : ι, (hashHitCount H S y h) ^ 2) * (Fintype.card β * Fintype.card β) =
      (S.card * Fintype.card β + S.card * (S.card - 1)) * Fintype.card ι := by
  have hsq :
      ∑ h : ι, (hashHitCount H S y h) ^ 2 =
        ∑ x₁ ∈ S, ∑ x₂ ∈ S,
          (Finset.univ.filter (fun h : ι => H.eval h x₁ = y ∧ H.eval h x₂ = y)).card := by
    have h1 : ∀ h : ι, (hashHitCount H S y h) ^ 2 =
        ∑ x₁ ∈ S, ∑ x₂ ∈ S, if H.eval h x₁ = y ∧ H.eval h x₂ = y then 1 else 0 := by
      intro h
      rw [sq, hashHitCount, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      by_cases h₁ : H.eval h x₁ = y <;> by_cases h₂ : H.eval h x₂ = y <;> simp [h₁, h₂]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.card_filter]
  rw [hsq, Finset.sum_mul]
  have hinner : ∀ x₁ ∈ S,
      (∑ x₂ ∈ S,
        (Finset.univ.filter (fun h : ι => H.eval h x₁ = y ∧ H.eval h x₂ = y)).card) *
        (Fintype.card β * Fintype.card β) =
      (Fintype.card β + (S.card - 1)) * Fintype.card ι := by
    intro x₁ hx₁
    rw [Finset.sum_mul]
    have hsplit := Finset.add_sum_erase S
      (fun x₂ => (Finset.univ.filter (fun h : ι => H.eval h x₁ = y ∧ H.eval h x₂ = y)).card *
        (Fintype.card β * Fintype.card β)) hx₁
    rw [← hsplit]
    have hdiag :
        (Finset.univ.filter (fun h : ι => H.eval h x₁ = y ∧ H.eval h x₁ = y)).card *
          (Fintype.card β * Fintype.card β) = Fintype.card β * Fintype.card ι := by
      have hf :
          Finset.univ.filter (fun h : ι => H.eval h x₁ = y ∧ H.eval h x₁ = y) =
            Finset.univ.filter (fun h : ι => H.eval h x₁ = y) := by
        ext h; simp
      rw [hf]
      have hu := H.uniform x₁ y
      calc
        (Finset.univ.filter (fun h : ι => H.eval h x₁ = y)).card *
            (Fintype.card β * Fintype.card β)
            = Fintype.card β *
                ((Finset.univ.filter (fun h : ι => H.eval h x₁ = y)).card * Fintype.card β) := by
                ring
        _ = Fintype.card β * Fintype.card ι := by rw [hu]
    have hoff :
        ∑ x₂ ∈ S.erase x₁,
          (Finset.univ.filter (fun h : ι => H.eval h x₁ = y ∧ H.eval h x₂ = y)).card *
            (Fintype.card β * Fintype.card β) =
        (S.card - 1) * Fintype.card ι := by
      calc
        ∑ x₂ ∈ S.erase x₁,
            (Finset.univ.filter (fun h : ι => H.eval h x₁ = y ∧ H.eval h x₂ = y)).card *
              (Fintype.card β * Fintype.card β)
            = ∑ _x₂ ∈ S.erase x₁, Fintype.card ι := by
                refine Finset.sum_congr rfl fun x₂ hx₂ => ?_
                exact H.pairwise y y (Finset.ne_of_mem_erase hx₂).symm
        _ = (S.erase x₁).card * Fintype.card ι := by rw [Finset.sum_const, smul_eq_mul]
        _ = (S.card - 1) * Fintype.card ι := by rw [Finset.card_erase_of_mem hx₁]
    rw [hdiag, hoff]
    ring
  calc
    ∑ x₁ ∈ S,
        (∑ x₂ ∈ S,
          (Finset.univ.filter (fun h : ι => H.eval h x₁ = y ∧ H.eval h x₂ = y)).card) *
          (Fintype.card β * Fintype.card β)
        = ∑ _x₁ ∈ S, (Fintype.card β + (S.card - 1)) * Fintype.card ι :=
            Finset.sum_congr rfl hinner
    _ = S.card * ((Fintype.card β + (S.card - 1)) * Fintype.card ι) := by
            rw [Finset.sum_const, smul_eq_mul]
    _ = (S.card * Fintype.card β + S.card * (S.card - 1)) * Fintype.card ι := by ring

/-- Goldwasser–Sipser soundness (union bound) for any uniform pairwise-independent hash family:
`hashHitProb H S y ≤ |S| / |β|`. -/
theorem pairwiseIndepHash_hitProb_le {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) :
    hashHitProb H S y ≤ (S.card : ℚ) / (Fintype.card β : ℚ) := by
  have : Nonempty ι := H.key_nonempty
  have : Nonempty β := H.cod_nonempty
  have hι : (0 : ℚ) < (Fintype.card ι : ℚ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hβ : (0 : ℚ) < (Fintype.card β : ℚ) := by exact_mod_cast Fintype.card_pos (α := β)
  have hcard :
      (Finset.univ.filter (fun h : ι => ∃ x ∈ S, H.eval h x = y)).card ≤
        ∑ h : ι, hashHitCount H S y h := by
    calc
      (Finset.univ.filter (fun h : ι => ∃ x ∈ S, H.eval h x = y)).card
          = ∑ h ∈ Finset.univ.filter (fun h : ι => ∃ x ∈ S, H.eval h x = y), 1 := by simp
      _ ≤ ∑ h ∈ Finset.univ.filter (fun h : ι => ∃ x ∈ S, H.eval h x = y),
            hashHitCount H S y h := by
          refine Finset.sum_le_sum fun h hh => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
          rcases hh with ⟨x, hxS, hxy⟩
          exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hxy⟩⟩
      _ ≤ ∑ h : ι, hashHitCount H S y h :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hnat :
      (Finset.univ.filter (fun h : ι => ∃ x ∈ S, H.eval h x = y)).card * Fintype.card β ≤
        S.card * Fintype.card ι := by
    calc
      (Finset.univ.filter (fun h : ι => ∃ x ∈ S, H.eval h x = y)).card * Fintype.card β
          ≤ (∑ h : ι, hashHitCount H S y h) * Fintype.card β :=
            Nat.mul_le_mul_right _ hcard
      _ = S.card * Fintype.card ι := hashHitCount_sum H S y
  have hq :
      ((Finset.univ.filter (fun h : ι => ∃ x ∈ S, H.eval h x = y)).card : ℚ) *
        (Fintype.card β : ℚ) ≤ (S.card : ℚ) * (Fintype.card ι : ℚ) := by
    exact_mod_cast hnat
  unfold hashHitProb
  rw [div_le_div_iff₀ hι hβ]
  exact hq

/-- Goldwasser–Sipser completeness (Paley–Zygmund / Cauchy–Schwarz second-moment bound) over `ℚ`:
`|S| / (|β| + |S|) ≤ hashHitProb H S y`. -/
theorem pairwiseIndepHash_hitProb_ge {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (H : PairwiseIndepHash ι α β) (S : Finset α) (y : β) :
    (S.card : ℚ) / ((Fintype.card β : ℚ) + (S.card : ℚ)) ≤ hashHitProb H S y := by
  have : Nonempty ι := H.key_nonempty
  have : Nonempty β := H.cod_nonempty
  have hι : (0 : ℚ) < (Fintype.card ι : ℚ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hβ : (0 : ℚ) < (Fintype.card β : ℚ) := by exact_mod_cast Fintype.card_pos (α := β)
  by_cases hS0 : S.card = 0
  · simp only [hS0, Nat.cast_zero, zero_div]
    unfold hashHitProb
    positivity
  · let A : Finset ι := Finset.univ.filter (fun h : ι => ∃ x ∈ S, H.eval h x = y)
    have hsumA : ∑ h ∈ A, (hashHitCount H S y h : ℚ) = ∑ h : ι, (hashHitCount H S y h : ℚ) := by
      refine Finset.sum_subset (Finset.subset_univ A) fun h _ hnot => ?_
      have h0 : hashHitCount H S y h = 0 := by
        rw [hashHitCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hxS hxy
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ h, ⟨x, hxS, hxy⟩⟩)
      exact_mod_cast h0
    have hcs :
        (∑ h ∈ A, (hashHitCount H S y h : ℚ)) ^ 2 ≤
          (A.card : ℚ) * ∑ h ∈ A, (hashHitCount H S y h : ℚ) ^ 2 := by
      let f : ι → ℚ := fun h => (hashHitCount H S y h : ℚ)
      have h0 : 0 ≤ ∑ h₁ ∈ A, ∑ h₂ ∈ A, (f h₁ - f h₂) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp :
          ∑ h₁ ∈ A, ∑ h₂ ∈ A, (f h₁ - f h₂) ^ 2 =
            2 * ((A.card : ℚ) * ∑ h ∈ A, f h ^ 2 - (∑ h ∈ A, f h) ^ 2) := by
        have h1 : ∀ h₁ ∈ A,
            ∑ h₂ ∈ A, (f h₁ - f h₂) ^ 2 =
              (A.card : ℚ) * f h₁ ^ 2 - 2 * f h₁ * ∑ h₂ ∈ A, f h₂ + ∑ h₂ ∈ A, f h₂ ^ 2 := by
          intro h₁ _
          have hsub : ∀ h₂ : ι, (f h₁ - f h₂) ^ 2 = f h₁ ^ 2 - 2 * f h₁ * f h₂ + f h₂ ^ 2 :=
            fun h₂ => by ring
          simp_rw [hsub]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        have hcross :
            ∑ h₁ ∈ A, 2 * f h₁ * ∑ h₂ ∈ A, f h₂ = 2 * (∑ h ∈ A, f h) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [hcross]
        ring
      linarith
    have hsqA :
        ∑ h ∈ A, (hashHitCount H S y h : ℚ) ^ 2 ≤ ∑ h : ι, (hashHitCount H S y h : ℚ) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hcs2 :
        (∑ h : ι, (hashHitCount H S y h : ℚ)) ^ 2 ≤
          (A.card : ℚ) * ∑ h : ι, (hashHitCount H S y h : ℚ) ^ 2 := by
      rw [← hsumA]
      exact le_trans hcs (mul_le_mul_of_nonneg_left hsqA (Nat.cast_nonneg _))
    have h1q :
        (∑ h : ι, (hashHitCount H S y h : ℚ)) * (Fintype.card β : ℚ) =
          (S.card : ℚ) * (Fintype.card ι : ℚ) := by
      exact_mod_cast hashHitCount_sum H S y
    have h2nat :
        (∑ h : ι, (hashHitCount H S y h) ^ 2) * (Fintype.card β * Fintype.card β) ≤
          (S.card * Fintype.card β + S.card * S.card) * Fintype.card ι := by
      rw [hashHitCount_sq_sum H S y]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
    have h2q :
        (∑ h : ι, (hashHitCount H S y h : ℚ) ^ 2) * ((Fintype.card β : ℚ) ^ 2) ≤
          ((S.card : ℚ) * ((Fintype.card β : ℚ) + (S.card : ℚ))) * (Fintype.card ι : ℚ) := by
      have h2q' :
          (∑ h : ι, (hashHitCount H S y h : ℚ) ^ 2) * ((Fintype.card β : ℚ) * (Fintype.card β : ℚ)) ≤
            ((S.card : ℚ) * (Fintype.card β : ℚ) + (S.card : ℚ) * (S.card : ℚ)) *
              (Fintype.card ι : ℚ) := by
        exact_mod_cast h2nat
      linarith [show (Fintype.card β : ℚ) ^ 2 = (Fintype.card β : ℚ) * (Fintype.card β : ℚ) by ring]
    have hβ2 : (0 : ℚ) < (Fintype.card β : ℚ) ^ 2 := by positivity
    have hmul :
        ((S.card : ℚ) * (Fintype.card ι : ℚ)) ^ 2 ≤
          (A.card : ℚ) * (((S.card : ℚ) * ((Fintype.card β : ℚ) + (S.card : ℚ))) *
            (Fintype.card ι : ℚ)) := by
      calc
        ((S.card : ℚ) * (Fintype.card ι : ℚ)) ^ 2
            = (∑ h : ι, (hashHitCount H S y h : ℚ)) ^ 2 * (Fintype.card β : ℚ) ^ 2 := by
                rw [← h1q]; ring
        _ ≤ ((A.card : ℚ) * ∑ h : ι, (hashHitCount H S y h : ℚ) ^ 2) * (Fintype.card β : ℚ) ^ 2 :=
                mul_le_mul_of_nonneg_right hcs2 (le_of_lt hβ2)
        _ = (A.card : ℚ) * ((∑ h : ι, (hashHitCount H S y h : ℚ) ^ 2) * (Fintype.card β : ℚ) ^ 2) := by
                ring
        _ ≤ (A.card : ℚ) * (((S.card : ℚ) * ((Fintype.card β : ℚ) + (S.card : ℚ))) *
              (Fintype.card ι : ℚ)) :=
                mul_le_mul_of_nonneg_left h2q (Nat.cast_nonneg _)
    have hSpos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
    have hden : (0 : ℚ) < (Fintype.card β : ℚ) + (S.card : ℚ) := by linarith
    have hcancel :
        (S.card : ℚ) * (Fintype.card ι : ℚ) ≤
          (A.card : ℚ) * ((Fintype.card β : ℚ) + (S.card : ℚ)) := by
      have hfactor :
          ((S.card : ℚ) * (Fintype.card ι : ℚ)) * ((S.card : ℚ) * (Fintype.card ι : ℚ)) ≤
            ((A.card : ℚ) * ((Fintype.card β : ℚ) + (S.card : ℚ))) *
              ((S.card : ℚ) * (Fintype.card ι : ℚ)) := by
        linarith
      exact le_of_mul_le_mul_right hfactor (mul_pos hSpos hι)
    unfold hashHitProb
    rw [div_le_div_iff₀ hden hι]
    exact hcancel

/-- Concrete pairwise-independent affine hash family `h_{a,b}(x) = a * x + b` over `ZMod p` for
any prime `p`. -/
def zmodAffineHash (p : Nat) [Fact p.Prime] :
    PairwiseIndepHash (ZMod p × ZMod p) (ZMod p) (ZMod p) where
  eval := fun ab x => ab.1 * x + ab.2
  key_nonempty := ⟨(0, 0)⟩
  cod_nonempty := ⟨0⟩
  uniform := fun x y => by
    have hcard :
        (Finset.univ.filter (fun ab : ZMod p × ZMod p => ab.1 * x + ab.2 = y)).card =
          Fintype.card (ZMod p) := by
      have hbij :
          Finset.univ.filter (fun ab : ZMod p × ZMod p => ab.1 * x + ab.2 = y) =
            Finset.univ.image (fun a : ZMod p => (a, y - a * x)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro h
          exact ⟨a, rfl, (eq_sub_of_add_eq' h).symm⟩
        · rintro ⟨a', rfl, rfl⟩
          ring
      rw [hbij, Finset.card_image_of_injective _ (fun a₁ a₂ h => (Prod.mk.inj h).1),
        Finset.card_univ]
    rw [hcard, Fintype.card_prod]
  pairwise := fun {x₁ x₂} y₁ y₂ hne => by
    have hdiff : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
    let a₀ : ZMod p := (y₁ - y₂) * (x₁ - x₂)⁻¹
    let b₀ : ZMod p := y₁ - a₀ * x₁
    have huniq :
        Finset.univ.filter
          (fun ab : ZMod p × ZMod p => ab.1 * x₁ + ab.2 = y₁ ∧ ab.1 * x₂ + ab.2 = y₂) =
          {(a₀, b₀)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        have ha : a * (x₁ - x₂) = y₁ - y₂ := by
          calc
            a * (x₁ - x₂) = (a * x₁ + b) - (a * x₂ + b) := by ring
            _ = y₁ - y₂ := by rw [h1, h2]
        have ha0 : a = a₀ := by
          dsimp only [a₀]
          rw [← ha, mul_assoc, mul_inv_cancel₀ hdiff, mul_one]
        subst ha0
        exact ⟨rfl, eq_sub_of_add_eq' h1⟩
      · rintro ⟨rfl, rfl⟩
        constructor
        · dsimp only [b₀]; ring
        · dsimp only [b₀, a₀]
          have h1 : (y₁ - y₂) * (x₁ - x₂)⁻¹ * (x₁ - x₂) = y₁ - y₂ := by
            rw [mul_assoc, inv_mul_cancel₀ hdiff, mul_one]
          calc
            (y₁ - y₂) * (x₁ - x₂)⁻¹ * x₂ + (y₁ - (y₁ - y₂) * (x₁ - x₂)⁻¹ * x₁)
                = y₁ - (y₁ - y₂) * (x₁ - x₂)⁻¹ * (x₁ - x₂) := by ring
            _ = y₁ - (y₁ - y₂) := by rw [h1]
            _ = y₂ := by ring
    rw [huniq, Finset.card_singleton, one_mul, Fintype.card_prod]

/-- Concrete GF(2) affine hash evaluation `(A, b, x) ↦ A x ⊕ b` mapping `Fin m → Bool` to
`Fin ℓ → Bool`. -/
def gf2VecHash {m ℓ : Nat}
    (key : (Fin ℓ → Fin m → Bool) × (Fin ℓ → Bool)) (x : Fin m → Bool) : Fin ℓ → Bool :=
  fun i => xor (key.2 i) ((List.finRange m).foldl (fun acc j => xor acc (key.1 i j && x j)) false)

private theorem foldl_xor_shift {m : Nat} (f : Fin m → Bool) (init : Bool) (l : List (Fin m)) :
    l.foldl (fun acc j => xor acc (f j)) init =
      xor init (l.foldl (fun acc j => xor acc (f j)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

private theorem foldl_xor_xor {m : Nat} (f g : Fin m → Bool) (l : List (Fin m)) :
    l.foldl (fun acc j => xor acc (xor (f j) (g j))) false =
      xor (l.foldl (fun acc j => xor acc (f j)) false)
          (l.foldl (fun acc j => xor acc (g j)) false) := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_shift (fun j => xor (f j) (g j)) (xor (f a) (g a)) as,
        foldl_xor_shift f (f a) as, foldl_xor_shift g (g a) as, ih]
      cases f a <;> cases g a <;>
        cases as.foldl (fun acc j => xor acc (f j)) false <;>
        cases as.foldl (fun acc j => xor acc (g j)) false <;> rfl

private theorem foldl_xor_update {m : Nat} (f : Fin m → Bool) (j₀ : Fin m) (v : Bool) :
    (List.finRange m).foldl (fun acc j => xor acc (Function.update f j₀ v j)) false =
      xor (xor (f j₀) v) ((List.finRange m).foldl (fun acc j => xor acc (f j)) false) := by
  have hnodup : (List.finRange m).Nodup := List.nodup_finRange m
  have hmem : j₀ ∈ List.finRange m := List.mem_finRange j₀
  have haux : ∀ (l : List (Fin m)), l.Nodup → j₀ ∈ l →
      l.foldl (fun acc j => xor acc (Function.update f j₀ v j)) false =
        xor (xor (f j₀) v) (l.foldl (fun acc j => xor acc (f j)) false) := by
    intro l
    induction l with
    | nil => intro _ hm; simp at hm
    | cons a as ih =>
        intro hnd hm
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_shift (Function.update f j₀ v) _ as, foldl_xor_shift f _ as]
        rcases List.mem_cons.mp hm with rfl | hmem_as
        · have hrest :
              as.foldl (fun acc j => xor acc (Function.update f j₀ v j)) false =
                as.foldl (fun acc j => xor acc (f j)) false := by
            have hcongr : ∀ init, ∀ l' : List (Fin m), j₀ ∉ l' →
                l'.foldl (fun acc j => xor acc (Function.update f j₀ v j)) init =
                  l'.foldl (fun acc j => xor acc (f j)) init := by
              intro init l'
              induction l' generalizing init with
              | nil => intro _; rfl
              | cons b bs ihb =>
                  intro hnot
                  have hba : b ≠ j₀ := fun h => hnot (h ▸ List.mem_cons_self)
                  simp only [List.foldl_cons, Function.update_of_ne hba]
                  exact ihb _ (fun hm' => hnot (List.mem_cons_of_mem _ hm'))
            exact hcongr false as hnd.1
          rw [Function.update_self, hrest]
          cases f j₀ <;> cases v <;> cases as.foldl (fun acc j => xor acc (f j)) false <;> rfl
        · have hne : a ≠ j₀ := fun h => hnd.1 (h ▸ hmem_as)
          rw [Function.update_of_ne hne, ih hnd.2 hmem_as]
          cases f a <;> cases f j₀ <;> cases v <;>
            cases as.foldl (fun acc j => xor acc (f j)) false <;> rfl
  exact haux (List.finRange m) hnodup hmem

/-- `gf2VecHash` is a uniform pairwise-independent hash family from `Fin m → Bool` to
`Fin ℓ → Bool` for all dimensions `m, ℓ : Nat`. -/
def gf2VecPairwiseIndepHash (m ℓ : Nat) :
    PairwiseIndepHash ((Fin ℓ → Fin m → Bool) × (Fin ℓ → Bool))
      (Fin m → Bool) (Fin ℓ → Bool) where
  eval := gf2VecHash
  key_nonempty := ⟨(fun _ _ => false, fun _ => false)⟩
  cod_nonempty := ⟨fun _ => false⟩
  uniform := fun x y => by
    let dot : (Fin ℓ → Fin m → Bool) → Fin ℓ → Bool :=
      fun A i => (List.finRange m).foldl (fun acc j => xor acc (A i j && x j)) false
    have hbij :
        Finset.univ.filter
          (fun key : (Fin ℓ → Fin m → Bool) × (Fin ℓ → Bool) => gf2VecHash key x = y) =
          Finset.univ.image (fun A : Fin ℓ → Fin m → Bool => (A, fun i => xor (y i) (dot A i))) := by
      ext ⟨A, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨A, rfl, ?_⟩
        funext i
        have hi := congrFun h i
        change xor (b i) (dot A i) = y i at hi
        cases hbi : b i <;> cases hdi : dot A i <;> cases hyi : y i <;> simp_all
      · rintro ⟨A', rfl, rfl⟩
        funext i
        change xor (xor (y i) (dot A' i)) (dot A' i) = y i
        cases y i <;> cases dot A' i <;> rfl
    rw [hbij, Finset.card_image_of_injective _ (fun A₁ A₂ h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_prod]
  pairwise := fun {x₁ x₂} y₁ y₂ hne => by
    have hex : ∃ j₀ : Fin m, x₁ j₀ ≠ x₂ j₀ := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    let dot (x : Fin m → Bool) (A : Fin ℓ → Fin m → Bool) (i : Fin ℓ) : Bool :=
      (List.finRange m).foldl (fun acc j => xor acc (A i j && x j)) false
    let flip (A : Fin ℓ → Fin m → Bool) (i : Fin ℓ) : Bool :=
      xor (xor (dot x₁ A i) (dot x₂ A i)) (xor (y₁ i) (y₂ i))
    let fixA (A : Fin ℓ → Fin m → Bool) : Fin ℓ → Fin m → Bool :=
      fun i => Function.update (A i) j₀ (xor (A i j₀) (flip A i))
    have hdot_xor : ∀ A i,
        xor (dot x₁ A i) (dot x₂ A i) =
          (List.finRange m).foldl (fun acc j => xor acc (A i j && xor (x₁ j) (x₂ j))) false := by
      intro A i
      dsimp only [dot]
      rw [← foldl_xor_xor]
      congr 1
      funext acc j
      cases A i j <;> cases x₁ j <;> cases x₂ j <;> rfl
    have hdx_j0 : xor (x₁ j₀) (x₂ j₀) = true := by
      cases h1 : x₁ j₀ <;> cases h2 : x₂ j₀ <;> simp_all
    have hcond : ∀ (A : Fin ℓ → Fin m → Bool) (b : Fin ℓ → Bool),
        (gf2VecHash (A, b) x₁ = y₁ ∧ gf2VecHash (A, b) x₂ = y₂) ↔
          (b = (fun i => xor (y₁ i) (dot x₁ A i)) ∧
            ∀ i : Fin ℓ, xor (dot x₁ A i) (dot x₂ A i) = xor (y₁ i) (y₂ i)) := by
      intro A b
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · funext i
          have hi := congrFun h1 i
          change xor (b i) (dot x₁ A i) = y₁ i at hi
          cases hbi : b i <;> cases hd1 : dot x₁ A i <;> cases hy1 : y₁ i <;> simp_all
        · intro i
          have hi1 := congrFun h1 i
          have hi2 := congrFun h2 i
          change xor (b i) (dot x₁ A i) = y₁ i at hi1
          change xor (b i) (dot x₂ A i) = y₂ i at hi2
          cases hbi : b i <;> cases hd1 : dot x₁ A i <;> cases hd2 : dot x₂ A i <;>
            cases hy1 : y₁ i <;> cases hy2 : y₂ i <;> simp_all
      · rintro ⟨rfl, hrow⟩
        constructor
        · funext i
          change xor (xor (y₁ i) (dot x₁ A i)) (dot x₁ A i) = y₁ i
          cases y₁ i <;> cases dot x₁ A i <;> rfl
        · funext i
          have hi := hrow i
          change xor (xor (y₁ i) (dot x₁ A i)) (dot x₂ A i) = y₂ i
          cases hy1 : y₁ i <;> cases hy2 : y₂ i <;> cases hd1 : dot x₁ A i <;>
            cases hd2 : dot x₂ A i <;> simp_all
    let Ssol : Finset (Fin ℓ → Fin m → Bool) :=
      Finset.univ.filter (fun A => ∀ i : Fin ℓ, xor (dot x₁ A i) (dot x₂ A i) = xor (y₁ i) (y₂ i))
    have hcard_ab :
        (Finset.univ.filter
          (fun key : (Fin ℓ → Fin m → Bool) × (Fin ℓ → Bool) =>
            gf2VecHash key x₁ = y₁ ∧ gf2VecHash key x₂ = y₂)).card = Ssol.card := by
      have himg :
          Finset.univ.filter
            (fun key : (Fin ℓ → Fin m → Bool) × (Fin ℓ → Bool) =>
              gf2VecHash key x₁ = y₁ ∧ gf2VecHash key x₂ = y₂) =
            Ssol.image (fun A => (A, fun i => xor (y₁ i) (dot x₁ A i))) := by
        ext ⟨A, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Ssol,
          Prod.mk.injEq]
        rw [hcond A b]
        constructor
        · rintro ⟨rfl, hrow⟩
          exact ⟨A, hrow, rfl, rfl⟩
        · rintro ⟨A', hrow, rfl, rfl⟩
          exact ⟨rfl, hrow⟩
      rw [himg, Finset.card_image_of_injective _ (fun A₁ A₂ h => (Prod.mk.inj h).1)]
    let e : (Fin ℓ → Fin m → Bool) ≃ Ssol × (Fin ℓ → Bool) :=
      { toFun := fun A =>
          (⟨fixA A, by
            simp only [Ssol, Finset.mem_filter, Finset.mem_univ, true_and]
            intro i
            rw [hdot_xor (fixA A) i]
            have hupd :
                (fun j => fixA A i j && xor (x₁ j) (x₂ j)) =
                  Function.update (fun j => A i j && xor (x₁ j) (x₂ j)) j₀
                    (xor (A i j₀) (flip A i)) := by
              funext j
              by_cases hj : j = j₀
              · subst hj
                simp [fixA, hdx_j0]
              · simp [fixA, Function.update_of_ne hj]
            rw [show (List.finRange m).foldl
                  (fun acc j => xor acc (fixA A i j && xor (x₁ j) (x₂ j))) false =
                (List.finRange m).foldl
                  (fun acc j => xor acc (Function.update (fun j => A i j && xor (x₁ j) (x₂ j)) j₀
                    (xor (A i j₀) (flip A i)) j)) false by
              congr 1; funext acc j; exact congrArg (xor acc) (congrFun hupd j)]
            rw [foldl_xor_update, ← hdot_xor A i]
            simp only [hdx_j0, Bool.and_true, flip]
            cases A i j₀ <;> cases dot x₁ A i <;> cases dot x₂ A i <;>
              cases y₁ i <;> cases y₂ i <;> rfl⟩,
           fun i => flip A i)
        invFun := fun ⟨⟨A, _⟩, d⟩ i => Function.update (A i) j₀ (xor (A i j₀) (d i))
        left_inv := fun A => by
          funext i j
          by_cases hj : j = j₀
          · subst hj
            simp [fixA]
          · simp [fixA, Function.update_of_ne hj]
        right_inv := fun ⟨⟨A, hA⟩, d⟩ => by
          have hA' : ∀ i : Fin ℓ, xor (dot x₁ A i) (dot x₂ A i) = xor (y₁ i) (y₂ i) :=
            (Finset.mem_filter.mp hA).2
          have hflip : ∀ i : Fin ℓ,
              flip (fun i' => Function.update (A i') j₀ (xor (A i' j₀) (d i'))) i = d i := by
            intro i
            let A' : Fin ℓ → Fin m → Bool :=
              fun i' => Function.update (A i') j₀ (xor (A i' j₀) (d i'))
            change xor (xor (dot x₁ A' i) (dot x₂ A' i)) (xor (y₁ i) (y₂ i)) = d i
            rw [hdot_xor A' i]
            have hupd :
                (fun j => A' i j && xor (x₁ j) (x₂ j)) =
                  Function.update (fun j => A i j && xor (x₁ j) (x₂ j)) j₀
                    (xor (A i j₀) (d i)) := by
              funext j
              by_cases hj : j = j₀
              · subst hj; simp [A', hdx_j0]
              · simp [A', Function.update_of_ne hj]
            rw [show (List.finRange m).foldl
                  (fun acc j => xor acc (A' i j && xor (x₁ j) (x₂ j))) false =
                (List.finRange m).foldl
                  (fun acc j => xor acc (Function.update (fun j => A i j && xor (x₁ j) (x₂ j)) j₀
                    (xor (A i j₀) (d i)) j)) false by
              congr 1; funext acc j; exact congrArg (xor acc) (congrFun hupd j)]
            rw [foldl_xor_update, ← hdot_xor A i, hA' i]
            simp only [hdx_j0, Bool.and_true]
            cases A i j₀ <;> cases d i <;> cases y₁ i <;> cases y₂ i <;> rfl
          refine Prod.ext (Subtype.ext ?_) (funext hflip)
          funext i j
          by_cases hj : j = j₀
          · subst hj
            simp only [fixA, hflip i, Function.update_self]
            cases A i j <;> cases d i <;> rfl
          · simp [fixA, Function.update_of_ne hj] }
    have hcard_Ssol : Ssol.card * Fintype.card (Fin ℓ → Bool) =
        Fintype.card (Fin ℓ → Fin m → Bool) := by
      have h := Fintype.card_congr e
      rw [Fintype.card_prod, Fintype.card_coe] at h
      exact h.symm
    rw [hcard_ab, Fintype.card_prod]
    calc
      Ssol.card * (Fintype.card (Fin ℓ → Bool) * Fintype.card (Fin ℓ → Bool))
          = (Ssol.card * Fintype.card (Fin ℓ → Bool)) * Fintype.card (Fin ℓ → Bool) := by ring
      _ = Fintype.card (Fin ℓ → Fin m → Bool) * Fintype.card (Fin ℓ → Bool) := by rw [hcard_Ssol]

/-- Concrete Goldwasser–Sipser `2`-round set lower-bound protocol on a subset `S ⊆ Fin m → Bool`
with threshold `K ≥ 1`: embeds `S` into `(Fin 4 → Fin m → Bool) × Fin 16` (expanding `|S| ≥ K` vs.
`4 * |S| ≤ K` into a `256`-fold size gap) and hashes into `ℓ = ⌊log₂(K⁴)⌋ + 1` bits via
`gf2VecPairwiseIndepHash`. -/
def gsLowerBoundHashDim (K : Nat) : Nat :=
  Nat.log 2 (K ^ 4) + 1

/-- Encoding a `4`-tuple of `m`-bit strings and a `4`-bit pad as a `(4 * m + 4)`-bit vector. -/
def gsEncodeTuple {m : Nat} (v : (Fin 4 → Fin m → Bool) × (Fin 4 → Bool)) :
    Fin (4 * m + 4) → Bool :=
  fun idx =>
    if h : idx.val < 4 * m then
      let q : Fin 4 := ⟨idx.val / m, by
        have hm : 0 < m := by omega
        exact Nat.div_lt_of_lt_mul (by linarith)⟩
      let r : Fin m := ⟨idx.val % m, Nat.mod_lt _ (by omega)⟩
      v.1 q r
    else
      v.2 ⟨idx.val - 4 * m, by omega⟩

/-- `gsEncodeTuple` is injective. -/
theorem gsEncodeTuple_injective {m : Nat} : Function.Injective (@gsEncodeTuple m) := by
  intro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ heq
  apply Prod.ext
  · funext q r
    have hlt : q.val * m + r.val < 4 * m := by
      have hq : q.val + 1 ≤ 4 := q.isLt
      have h1 : (q.val + 1) * m ≤ 4 * m := Nat.mul_le_mul_right m hq
      have hr : r.val < m := r.isLt
      linarith
    have hidx : q.val * m + r.val < 4 * m + 4 := by omega
    have h := congrFun heq ⟨q.val * m + r.val, hidx⟩
    simp only [gsEncodeTuple, hlt, ↓reduceDIte] at h
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
    have hdiv : (q.val * m + r.val) / m = q.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    have hmod : (q.val * m + r.val) % m = r.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hq_eq : (⟨(q.val * m + r.val) / m, by
        exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin 4) = q := Fin.ext hdiv
    have hr_eq : (⟨(q.val * m + r.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = r := Fin.ext hmod
    simpa only [hq_eq, hr_eq] using h
  · funext j
    have hjlt : j.val < 4 := j.isLt
    have hge : ¬ (4 * m + j.val < 4 * m) := by omega
    have hidx : 4 * m + j.val < 4 * m + 4 := by omega
    have h := congrFun heq ⟨4 * m + j.val, hidx⟩
    simp only [gsEncodeTuple, hge, ↓reduceDIte] at h
    have hj_eq : (⟨4 * m + j.val - 4 * m, by omega⟩ : Fin 4) = j := by
      apply Fin.ext
      dsimp only
      omega
    simpa only [hj_eq] using h

/-- Boosted `(4 * m + 4)`-bit Goldwasser–Sipser target set `gsBoostedSet S`, of exact cardinality
`16 * |S|⁴`. -/
def gsBoostedSet {m : Nat} (S : Finset (Fin m → Bool)) : Finset (Fin (4 * m + 4) → Bool) :=
  (Finset.univ.filter (fun p : (Fin 4 → Fin m → Bool) × (Fin 4 → Bool) =>
    ∀ i : Fin 4, p.1 i ∈ S)).image gsEncodeTuple

/-- Exact cardinality identity `|gsBoostedSet S| = 16 * |S|⁴`. -/
theorem gsBoostedSet_card {m : Nat} (S : Finset (Fin m → Bool)) :
    (gsBoostedSet S).card = 16 * S.card ^ 4 := by
  unfold gsBoostedSet
  rw [Finset.card_image_of_injective _ gsEncodeTuple_injective]
  have hprod :
      Finset.univ.filter (fun p : (Fin 4 → Fin m → Bool) × (Fin 4 → Bool) =>
        ∀ i : Fin 4, p.1 i ∈ S) =
      (Fintype.piFinset (fun _ : Fin 4 => S)) ×ˢ (Finset.univ : Finset (Fin 4 → Bool)) := by
    ext ⟨v, pad⟩
    simp [Fintype.mem_piFinset]
  rw [hprod, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  ring

/-- Acceptance probability of the `2`-round Goldwasser–Sipser set lower-bound protocol on
`S ⊆ Fin m → Bool` with size threshold `K`: Arthur samples a uniform GF(2) affine hash key
`h` into `gsLowerBoundHashDim K` bits and accepts iff Merlin exhibits `w ∈ gsBoostedSet S`
hashing to the all-`false` vector. -/
def gsLowerBoundProtocol {m : Nat} (S : Finset (Fin m → Bool)) (K : Nat) : ℚ :=
  hashHitProb (gf2VecPairwiseIndepHash (4 * m + 4) (gsLowerBoundHashDim K))
    (gsBoostedSet S) (fun _ => false)

/-- **Goldwasser–Sipser `2`-Round Set Lower-Bound Protocol Completeness:**
Whenever `K ≥ 1` and `|S| ≥ K`, Merlin convinces Arthur with probability `≥ 3/4`. -/
theorem gsLowerBoundProtocol_complete {m : Nat} (S : Finset (Fin m → Bool)) {K : Nat}
    (hK : 1 ≤ K) (hS : K ≤ S.card) :
    (3 : ℚ) / 4 ≤ gsLowerBoundProtocol S K := by
  have hge := pairwiseIndepHash_hitProb_ge
    (gf2VecPairwiseIndepHash (4 * m + 4) (gsLowerBoundHashDim K))
    (gsBoostedSet S) (fun _ => false)
  have hK4_pos : 0 < K ^ 4 := Nat.pow_pos (by omega)
  have hpow_le : 2 ^ Nat.log 2 (K ^ 4) ≤ K ^ 4 := Nat.pow_log_le_self 2 (Nat.ne_of_gt hK4_pos)
  have hM_le : Fintype.card (Fin (gsLowerBoundHashDim K) → Bool) ≤ 2 * K ^ 4 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, gsLowerBoundHashDim, pow_succ']
    exact Nat.mul_le_mul_left 2 hpow_le
  have hcard : 16 * K ^ 4 ≤ (gsBoostedSet S).card := by
    rw [gsBoostedSet_card]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hS 4)
  have h3M : 3 * Fintype.card (Fin (gsLowerBoundHashDim K) → Bool) ≤ (gsBoostedSet S).card := by
    omega
  have hM_pos : (0 : ℚ) < (Fintype.card (Fin (gsLowerBoundHashDim K) → Bool) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := Fin (gsLowerBoundHashDim K) → Bool)
  have h3Mq : 3 * (Fintype.card (Fin (gsLowerBoundHashDim K) → Bool) : ℚ) ≤
      ((gsBoostedSet S).card : ℚ) := by exact_mod_cast h3M
  have hden : (0 : ℚ) <
      (Fintype.card (Fin (gsLowerBoundHashDim K) → Bool) : ℚ) + ((gsBoostedSet S).card : ℚ) := by
    linarith
  have h34 : (3 : ℚ) / 4 ≤ ((gsBoostedSet S).card : ℚ) /
      ((Fintype.card (Fin (gsLowerBoundHashDim K) → Bool) : ℚ) + ((gsBoostedSet S).card : ℚ)) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    linarith
  exact le_trans h34 hge

/-- **Goldwasser–Sipser `2`-Round Set Lower-Bound Protocol Soundness:**
Whenever `4 * |S| ≤ K`, every prover convinces Arthur with probability `≤ 1/4`. -/
theorem gsLowerBoundProtocol_sound {m : Nat} (S : Finset (Fin m → Bool)) {K : Nat}
    (hS : 4 * S.card ≤ K) :
    gsLowerBoundProtocol S K ≤ (1 : ℚ) / 4 := by
  have hle := pairwiseIndepHash_hitProb_le
    (gf2VecPairwiseIndepHash (4 * m + 4) (gsLowerBoundHashDim K))
    (gsBoostedSet S) (fun _ => false)
  have hM_gt : K ^ 4 < Fintype.card (Fin (gsLowerBoundHashDim K) → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, gsLowerBoundHashDim]
    exact Nat.lt_pow_succ_log_self (by decide) (K ^ 4)
  have h4S : (4 * S.card) ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left hS 4
  have h4card : 4 * (gsBoostedSet S).card ≤ Fintype.card (Fin (gsLowerBoundHashDim K) → Bool) := by
    rw [gsBoostedSet_card]
    have h256 : (4 * S.card) ^ 4 = 256 * S.card ^ 4 := by ring
    omega
  have hM_pos : (0 : ℚ) < (Fintype.card (Fin (gsLowerBoundHashDim K) → Bool) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := Fin (gsLowerBoundHashDim K) → Bool)
  have h4q : 4 * ((gsBoostedSet S).card : ℚ) ≤
      (Fintype.card (Fin (gsLowerBoundHashDim K) → Bool) : ℚ) := by
    exact_mod_cast h4card
  have h14 : ((gsBoostedSet S).card : ℚ) /
      (Fintype.card (Fin (gsLowerBoundHashDim K) → Bool) : ℚ) ≤ (1 : ℚ) / 4 := by
    rw [div_le_div_iff₀ hM_pos (by norm_num)]
    linarith
  exact le_trans hle h14

/-- Rational hit probability of `gf2Hash d t` on a deduplicated list `S` of `d`-bit words. -/
def gf2ListHitProb (d t : Nat) (S : List Word) : ℚ :=
  (((wordsOfLen (t * (d + 1))).filter
      (fun key => decide (1 ≤ gf2ZeroCount d t S key))).length : ℚ) /
    ((2 : ℚ) ^ (t * (d + 1)))

/-- Soundness bound for `gf2Hash d t` over binary words: `gf2ListHitProb d t S ≤ |S| / 2^t`. -/
theorem gf2ListHitProb_le (d t : Nat) (S : List Word) :
    gf2ListHitProb d t S ≤ (S.length : ℚ) / ((2 : ℚ) ^ t) := by
  have hnat := gf2Hash_zero_any_ub d t S
  have hq :
      (((wordsOfLen (t * (d + 1))).filter
          (fun key => decide (1 ≤ gf2ZeroCount d t S key))).length : ℚ) ≤
        (S.length : ℚ) * (2 : ℚ) ^ (t * d) := by
    exact_mod_cast hnat
  have h2t : (0 : ℚ) < (2 : ℚ) ^ t := by positivity
  have h2td : (0 : ℚ) < (2 : ℚ) ^ (t * (d + 1)) := by positivity
  unfold gf2ListHitProb
  rw [div_le_div_iff₀ h2td h2t]
  have hpow : (2 : ℚ) ^ (t * (d + 1)) = (2 : ℚ) ^ (t * d) * (2 : ℚ) ^ t := by
    rw [← pow_add, show t * (d + 1) = t * d + t by ring]
  rw [hpow]
  nlinarith

/-- Completeness bound for `gf2Hash d t` over binary words: for nonempty deduplicated `S` of
`d`-bit words, `1 - 2^t / |S| ≤ gf2ListHitProb d t S`. -/
theorem gf2ListHitProb_ge (d t : Nat) (S : List Word)
    (hNodup : S.Nodup) (hLen : ∀ x ∈ S, x.length = d) (hne : 1 ≤ S.length) :
    1 - ((2 : ℚ) ^ t) / (S.length : ℚ) ≤ gf2ListHitProb d t S := by
  have hmiss := gf2Hash_zero_miss_ub d t S hNodup hLen hne
  have hpart :
      ((wordsOfLen (t * (d + 1))).filter
          (fun key => decide (1 ≤ gf2ZeroCount d t S key))).length +
      ((wordsOfLen (t * (d + 1))).filter
          (fun key => decide (gf2ZeroCount d t S key = 0))).length =
      2 ^ (t * (d + 1)) := by
    have haux : ∀ l : List Word,
        (l.filter (fun key => decide (1 ≤ gf2ZeroCount d t S key))).length +
        (l.filter (fun key => decide (gf2ZeroCount d t S key = 0))).length = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
          by_cases h0 : gf2ZeroCount d t S a = 0
          · have h1 : ¬ (1 ≤ gf2ZeroCount d t S a) := by omega
            rw [List.filter_cons, List.filter_cons, decide_eq_false h1, decide_eq_true h0]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · have h1 : 1 ≤ gf2ZeroCount d t S a := by omega
            rw [List.filter_cons, List.filter_cons, decide_eq_true h1, decide_eq_false h0]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
    rw [haux, wordsOfLen_length]
  have hmiss_q :
      (((wordsOfLen (t * (d + 1))).filter
          (fun key => decide (gf2ZeroCount d t S key = 0))).length : ℚ) * (S.length : ℚ) ≤
        (2 : ℚ) ^ t * (2 : ℚ) ^ (t * (d + 1)) := by
    exact_mod_cast hmiss
  have hpart_q :
      (((wordsOfLen (t * (d + 1))).filter
          (fun key => decide (1 ≤ gf2ZeroCount d t S key))).length : ℚ) +
      (((wordsOfLen (t * (d + 1))).filter
          (fun key => decide (gf2ZeroCount d t S key = 0))).length : ℚ) =
      (2 : ℚ) ^ (t * (d + 1)) := by
    exact_mod_cast hpart
  have hSpos : (0 : ℚ) < (S.length : ℚ) := by exact_mod_cast hne
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ (t * (d + 1)) := by positivity
  unfold gf2ListHitProb
  have hmiss_div :
      (((wordsOfLen (t * (d + 1))).filter
          (fun key => decide (gf2ZeroCount d t S key = 0))).length : ℚ) /
        ((2 : ℚ) ^ (t * (d + 1))) ≤ ((2 : ℚ) ^ t) / (S.length : ℚ) := by
    rw [div_le_div_iff₀ h2pos hSpos]
    linarith
  have hsum_div :
      (((wordsOfLen (t * (d + 1))).filter
          (fun key => decide (1 ≤ gf2ZeroCount d t S key))).length : ℚ) /
        ((2 : ℚ) ^ (t * (d + 1))) +
      (((wordsOfLen (t * (d + 1))).filter
          (fun key => decide (gf2ZeroCount d t S key = 0))).length : ℚ) /
        ((2 : ℚ) ^ (t * (d + 1))) = 1 := by
    rw [← add_div, hpart_q, div_self (ne_of_gt h2pos)]
  linarith

/-- `CorePolyTimeFn` closure for constructing `List.replicate (f u).length false`. -/
theorem core_replicateFalse {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (f u).length false) := by
  obtain ⟨wf⟩ := hf
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hfold := core_boundedIndexFold (budgetFn := f) (initFn := fun _ => [])
    (stepFn := fun _ _ acc => false :: acc) hf' (core_const [])
    (core_consBit_of (core_snd_of core_snd) false)
    (fun u k acc => k ≤ (f u).length ∧ acc.length = k)
    wf.coeff (max wf.deg 1)
    (fun u => ⟨Nat.zero_le _, rfl⟩)
    (fun u k acc hk ⟨_, ha⟩ => ⟨hk, by simp [ha]⟩)
    (fun u k acc ⟨hk, ha⟩ => by
      have h1u : 1 ≤ u.length + 1 := Nat.succ_pos _
      calc acc.length = k := ha
        _ ≤ (f u).length := hk
        _ ≤ wf.coeff * (u.length + 1) ^ wf.deg := wf.toPolyWitness.len_le u
        _ ≤ wf.coeff * (u.length + 1) ^ max wf.deg 1 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1u (le_max_left _ _)))
  have hval : ∀ (n : Nat),
      (List.range n).foldl (fun acc _ => false :: acc) [] = List.replicate n false := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [List.range_succ, List.foldl_append, ih]
        simp [List.replicate_succ]
  exact hfold.of_eq fun u => hval (f u).length

/-! ## Section 3: Arthur–Merlin `2`-Round Protocols, Interactive Proofs, and `InSZK` -/

open Classical in
/-- A certified polynomial-time `2`-round Arthur–Merlin protocol for a language `L : Lang`.
Arthur draws a uniform random string `r` of polynomial length `cr * (|x| + 1)^kr`, Merlin
responds with a witness `w` of polynomial length `≤ cw * (|x| + 1)^kw`, and Arthur decides via a
certified `CorePolyTimeFn` predicate `verify x r w`. -/
structure AMProtocol (L : Lang) where
  -- Polynomial coin-length coefficient.
  cr : Nat
  -- Polynomial coin-length degree.
  kr : Nat
  -- Polynomial Merlin-reply coefficient.
  cw : Nat
  -- Polynomial Merlin-reply degree.
  kw : Nat
  -- Arthur's deterministic verifier predicate on input `x`, coins `r`, and Merlin reply `w`.
  verify : Word → Word → Word → Bool
  -- Certification that `verify` is polynomial-time computable (`CorePolyTimeFn`).
  core_verify : CorePolyTimeFn (fun z => [verify (fstWord (fstWord z)) (sndWord (fstWord z)) (sndWord z)])
  -- Completeness `≥ 3/4`: on `x ∈ L`, at least `3/4` of Arthur's coins have a bounded witness.
  complete : ∀ x : Word, L x = true →
    let rLen := cr * (x.length + 1) ^ kr
    let wLen := cw * (x.length + 1) ^ kw
    (3 : ℚ) / 4 ≤
      (((wordsOfLen rLen).filter fun r =>
          decide (∃ w : Word, w.length ≤ wLen ∧ verify x r w = true)).length : ℚ) /
        ((2 : ℚ) ^ rLen)
  -- Soundness `≤ 1/4`: on `x ∉ L`, at most `1/4` of Arthur's coins have any accepting reply.
  sound : ∀ x : Word, L x = false →
    let rLen := cr * (x.length + 1) ^ kr
    (((wordsOfLen rLen).filter fun r =>
        decide (∃ w : Word, verify x r w = true)).length : ℚ) /
      ((2 : ℚ) ^ rLen) ≤ (1 : ℚ) / 4

/-- Arthur's coin length `cr * (|x| + 1)^kr` for an `AMProtocol`. -/
def AMProtocol.rLen {L : Lang} (A : AMProtocol L) (x : Word) : Nat :=
  A.cr * (x.length + 1) ^ A.kr

/-- Merlin's proof length bound `cw * (|x| + 1)^kw` for an `AMProtocol`. -/
def AMProtocol.wLen {L : Lang} (A : AMProtocol L) (x : Word) : Nat :=
  A.cw * (x.length + 1) ^ A.kw

/-- The class `AM`: languages recognized by a certified polynomial-time `2`-round `AMProtocol`. -/
def InAM (L : Lang) : Prop :=
  Nonempty (AMProtocol L)

/-- The class `co-AM`: languages whose complement belongs to `InAM`. -/
def InCoAM (L : Lang) : Prop :=
  InAM (langCompl L)

/-- Exact complement duality: `InCoAM (langCompl L) ↔ InAM L`. -/
theorem inCoAM_langCompl_iff (L : Lang) : InCoAM (langCompl L) ↔ InAM L := by
  simp [InCoAM]

open Classical in
/-- Downward closure of `InAM` under `CorePolyTimeFn` many-one reductions. -/
theorem inAM_of_corePolyReduction {L K : Lang} {f : Word → Word}
    (hf : CorePolyTimeFn f) (hred : ∀ x, L x = K (f x)) (hK : InAM K) : InAM L := by
  rcases hK with ⟨A⟩
  rcases hf with ⟨wf⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  let cF := wf.coeff + 1
  let dF := wf.deg
  have hlen_f : ∀ x : Word, (f x).length + 1 ≤ cF * (x.length + 1) ^ dF := by
    intro x
    have h1 : 1 ≤ (x.length + 1) ^ dF := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2 : (f x).length ≤ wf.coeff * (x.length + 1) ^ dF := wf.toPolyWitness.len_le x
    dsimp only [cF]
    calc
      (f x).length + 1 ≤ wf.coeff * (x.length + 1) ^ dF + 1 := Nat.add_le_add_right h2 1
      _ ≤ wf.coeff * (x.length + 1) ^ dF + (x.length + 1) ^ dF := Nat.add_le_add_left h1 _
      _ = (wf.coeff + 1) * (x.length + 1) ^ dF := by ring
  let cr' := A.cr * cF ^ A.kr
  let kr' := dF * A.kr
  let cw' := A.cw * cF ^ A.kw
  let kw' := dF * A.kw
  have hr_le : ∀ x : Word, A.rLen (f x) ≤ cr' * (x.length + 1) ^ kr' := by
    intro x
    dsimp only [AMProtocol.rLen, cr', kr']
    calc
      A.cr * ((f x).length + 1) ^ A.kr
          ≤ A.cr * (cF * (x.length + 1) ^ dF) ^ A.kr :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hlen_f x) A.kr)
      _ = A.cr * cF ^ A.kr * (x.length + 1) ^ (dF * A.kr) := by
            rw [mul_pow, ← pow_mul]; ring
  have hw_le : ∀ x : Word, A.wLen (f x) ≤ cw' * (x.length + 1) ^ kw' := by
    intro x
    dsimp only [AMProtocol.wLen, cw', kw']
    calc
      A.cw * ((f x).length + 1) ^ A.kw
          ≤ A.cw * (cF * (x.length + 1) ^ dF) ^ A.kw :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hlen_f x) A.kw)
      _ = A.cw * cF ^ A.kw * (x.length + 1) ^ (dF * A.kw) := by
            rw [mul_pow, ← pow_mul]; ring
  let verify' : Word → Word → Word → Bool := fun x r w =>
    A.verify (f x) (r.take (A.rLen (f x))) w
  have hcore_take :
      CorePolyTimeFn (fun z => (sndWord (fstWord z)).take (A.rLen (f (fstWord (fstWord z))))) := by
    have hx := core_fst_of core_fst
    have hfx := core_comp hf' hx
    have hrU := core_polyUnary A.cr A.kr hfx
    have hr := core_snd_of core_fst
    exact (PNP.ImpagliazzoFiveWorldsCore.core_takeUnary hrU hr).of_eq fun z => by
      rw [PNP.ImpagliazzoFiveWorldsCore.takeUnary_eq, List.length_replicate]
      rfl
  have hcore' :
      CorePolyTimeFn (fun z =>
        [verify' (fstWord (fstWord z)) (sndWord (fstWord z)) (sndWord z)]) := by
    have harg : CorePolyTimeFn (fun z =>
        pairWord (pairWord (f (fstWord (fstWord z)))
          ((sndWord (fstWord z)).take (A.rLen (f (fstWord (fstWord z)))))) (sndWord z)) :=
      core_pair (core_pair (core_comp hf' (core_fst_of core_fst)) hcore_take) core_snd
    exact (core_comp A.core_verify harg).of_eq fun z => by
      simp [verify', fstWord_pairWord, sndWord_pairWord]
  have hpad_prob : ∀ (a b : Nat) (P : Word → Bool),
      (((wordsOfLen (a + b)).filter (fun r => P (r.take a))).length : ℚ) /
        ((2 : ℚ) ^ (a + b)) =
      (((wordsOfLen a).filter P).length : ℚ) / ((2 : ℚ) ^ a) := by
    intro a b P
    have hcnt :
        ((wordsOfLen (a + b)).filter (fun r => P (r.take a))).length =
          ((wordsOfLen a).filter P).length * 2 ^ b := by
      rw [PNP.BogdanovTrevisanAMDerandCore.wordsOfLen_add_eq_flatMap a b]
      have hfm : ∀ (xs : List Word), (∀ u ∈ xs, u.length = a) →
          ((xs.flatMap (fun u => (wordsOfLen b).map (fun v => u ++ v))).filter
            (fun r => P (r.take a))).length = (xs.filter P).length * 2 ^ b := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons u us ih =>
            have hu : u.length = a := hxs u List.mem_cons_self
            have hus : ∀ w ∈ us, w.length = a := fun w hw => hxs w (List.mem_cons_of_mem _ hw)
            rw [List.flatMap_cons, List.filter_append, List.length_append, ih hus,
              List.filter_cons]
            have hmap :
                (((wordsOfLen b).map (fun v => u ++ v)).filter (fun r => P (r.take a))).length =
                  if P u = true then 2 ^ b else 0 := by
              rw [List.filter_map]
              have hcomp :
                  (fun v => P ((u ++ v).take a)) = fun _ => P u := by
                funext v
                rw [List.take_left' hu]
              rw [List.length_map, show ((fun r => P (r.take a)) ∘ fun v => u ++ v) =
                fun _ => P u from hcomp]
              cases hPu : P u <;> simp [wordsOfLen_length]
            rw [hmap]
            cases hPu : P u
            · simp
            · simp only [↓reduceIte, List.length_cons]
              ring
      exact hfm (wordsOfLen a) (fun u hu => (mem_wordsOfLen_iff a u).mp hu)
    have hq :
        (((wordsOfLen (a + b)).filter (fun r => P (r.take a))).length : ℚ) =
          (((wordsOfLen a).filter P).length : ℚ) * (2 : ℚ) ^ b := by
      exact_mod_cast hcnt
    rw [hq, pow_add]
    have h2b : (2 : ℚ) ^ b ≠ 0 := by positivity
    field_simp [h2b]
  refine ⟨⟨cr', kr', cw', kw', verify', hcore', fun x hLx => ?_, fun x hLx => ?_⟩⟩
  · have hKfx : K (f x) = true := by rw [← hred x]; exact hLx
    have hcomp := A.complete (f x) hKfx
    have hle := hr_le x
    set rLen := cr' * (x.length + 1) ^ kr'
    set r0 := A.rLen (f x)
    have hsplit : rLen = r0 + (rLen - r0) := by omega
    have hmono :
        (((wordsOfLen rLen).filter fun r =>
            decide (∃ w : Word, w.length ≤ A.wLen (f x) ∧
              A.verify (f x) (r.take r0) w = true)).length : ℚ) / ((2 : ℚ) ^ rLen) ≤
        (((wordsOfLen rLen).filter fun r =>
            decide (∃ w : Word, w.length ≤ cw' * (x.length + 1) ^ kw' ∧
              verify' x r w = true)).length : ℚ) / ((2 : ℚ) ^ rLen) := by
      have h2r : (0 : ℚ) < (2 : ℚ) ^ rLen := by positivity
      rw [div_le_div_iff_of_pos_right h2r]
      have hfl : ∀ l : List Word,
          (l.filter fun r => decide (∃ w : Word, w.length ≤ A.wLen (f x) ∧
            A.verify (f x) (r.take r0) w = true)).length ≤
          (l.filter fun r => decide (∃ w : Word, w.length ≤ cw' * (x.length + 1) ^ kw' ∧
            verify' x r w = true)).length := by
        intro l
        induction l with
        | nil => simp
        | cons r rs ih =>
            simp only [List.filter_cons]
            by_cases h1 : ∃ w : Word, w.length ≤ A.wLen (f x) ∧ A.verify (f x) (r.take r0) w = true
            · obtain ⟨w, hw1, hw2⟩ := h1
              have h1' : ∃ w : Word, w.length ≤ A.wLen (f x) ∧ A.verify (f x) (r.take r0) w = true :=
                ⟨w, hw1, hw2⟩
              have h2 : ∃ w : Word, w.length ≤ cw' * (x.length + 1) ^ kw' ∧ verify' x r w = true :=
                ⟨w, le_trans hw1 (hw_le x), hw2⟩
              simp only [decide_eq_true h1', decide_eq_true h2, ↓reduceIte, List.length_cons]
              omega
            · by_cases h2 : ∃ w : Word, w.length ≤ cw' * (x.length + 1) ^ kw' ∧
                  verify' x r w = true
              · simp only [decide_eq_false h1, decide_eq_true h2, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons]
                omega
              · simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
                exact ih
      exact_mod_cast hfl (wordsOfLen rLen)
    have heq :
        (((wordsOfLen rLen).filter fun r =>
            decide (∃ w : Word, w.length ≤ A.wLen (f x) ∧
              A.verify (f x) (r.take r0) w = true)).length : ℚ) / ((2 : ℚ) ^ rLen) =
        (((wordsOfLen r0).filter fun r =>
            decide (∃ w : Word, w.length ≤ A.wLen (f x) ∧
              A.verify (f x) r w = true)).length : ℚ) / ((2 : ℚ) ^ r0) := by
      rw [hsplit]
      exact hpad_prob r0 (rLen - r0)
        (fun r => decide (∃ w : Word, w.length ≤ A.wLen (f x) ∧ A.verify (f x) r w = true))
    exact le_trans hcomp (heq ▸ hmono)
  · have hKfx : K (f x) = false := by rw [← hred x]; exact hLx
    have hsnd := A.sound (f x) hKfx
    have hle := hr_le x
    set rLen := cr' * (x.length + 1) ^ kr'
    set r0 := A.rLen (f x)
    have hsplit : rLen = r0 + (rLen - r0) := by omega
    have heq :
        (((wordsOfLen rLen).filter fun r =>
            decide (∃ w : Word, verify' x r w = true)).length : ℚ) / ((2 : ℚ) ^ rLen) =
        (((wordsOfLen r0).filter fun r =>
            decide (∃ w : Word, A.verify (f x) r w = true)).length : ℚ) / ((2 : ℚ) ^ r0) := by
      rw [hsplit]
      exact hpad_prob r0 (rLen - r0) (fun r => decide (∃ w : Word, A.verify (f x) r w = true))
    dsimp only
    rw [heq]
    exact hsnd

/-- Bijection between `Fin (2 ^ n)` and `n`-bit binary words `wordsOfLen n`, using
indexed lookup on `wordsOfLen n`. -/
def wordOfIdx (n : Nat) (i : Fin (2 ^ n)) : Word :=
  let l := wordsOfLen n
  l[i.val]'(by rw [wordsOfLen_length]; exact i.isLt)

/-- Every `wordOfIdx n i` has length `n`. -/
theorem wordOfIdx_length (n : Nat) (i : Fin (2 ^ n)) : (wordOfIdx n i).length = n := by
  have hmem : wordOfIdx n i ∈ wordsOfLen n := List.getElem_mem _
  exact (mem_wordsOfLen_iff n _).mp hmem

/-- `wordOfIdx n` is injective. -/
theorem wordOfIdx_injective (n : Nat) : Function.Injective (wordOfIdx n) := by
  intro i j h
  have hnodup := wordsOfLen_nodup n
  have heq := (List.Nodup.getElem_inj_iff hnodup).mp h
  exact Fin.ext heq

/-- Every `n`-bit word is in the image of `wordOfIdx n`. -/
theorem exists_wordOfIdx (n : Nat) (w : Word) (hw : w.length = n) :
    ∃ i : Fin (2 ^ n), wordOfIdx n i = w := by
  have hmem : w ∈ wordsOfLen n := (mem_wordsOfLen_iff n w).mpr hw
  obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
  exact ⟨⟨k, by rw [wordsOfLen_length] at hk; exact hk⟩, heq⟩

/-- Inverse index of an `n`-bit word inside `Fin (2 ^ n)`. -/
def idxOfWord (n : Nat) (w : Word) : Fin (2 ^ n) :=
  if h : (wordsOfLen n).idxOf w < 2 ^ n then ⟨(wordsOfLen n).idxOf w, h⟩
  else ⟨0, Nat.pow_pos (by decide)⟩

/-- `wordOfIdx n (idxOfWord n w) = w` for every `n`-bit word `w`. -/
theorem wordOfIdx_idxOfWord (n : Nat) (w : Word) (hw : w.length = n) :
    wordOfIdx n (idxOfWord n w) = w := by
  have hmem : w ∈ wordsOfLen n := (mem_wordsOfLen_iff n w).mpr hw
  have hlt : (wordsOfLen n).idxOf w < (wordsOfLen n).length :=
    List.idxOf_lt_length_iff.mpr hmem
  have hlt2 : (wordsOfLen n).idxOf w < 2 ^ n := by
    rw [wordsOfLen_length] at hlt; exact hlt
  simp only [idxOfWord, hlt2, ↓reduceDIte, wordOfIdx]
  exact List.getElem_idxOf hlt

/-- `idxOfWord n (wordOfIdx n i) = i` for every `i : Fin (2 ^ n)`. -/
theorem idxOfWord_wordOfIdx (n : Nat) (i : Fin (2 ^ n)) :
    idxOfWord n (wordOfIdx n i) = i :=
  wordOfIdx_injective n (wordOfIdx_idxOfWord n (wordOfIdx n i) (wordOfIdx_length n i))

/-- Cardinality of a `Finset.univ.filter` on `Fin (2 ^ n)` equals the length of the corresponding
`wordsOfLen n` filter. -/
theorem card_filter_fin_eq_wordsOfLen_filter (n : Nat) (p : Word → Bool) :
    (Finset.univ.filter (fun i : Fin (2 ^ n) => p (wordOfIdx n i) = true)).card =
      ((wordsOfLen n).filter p).length := by
  have hnodup : ((wordsOfLen n).filter p).Nodup := (wordsOfLen_nodup n).filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun i _ => wordOfIdx n i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨List.getElem_mem _, hi⟩
  · intro i₁ _ i₂ _ h
    exact wordOfIdx_injective n h
  · intro w hw
    rw [List.mem_toFinset, List.mem_filter] at hw
    have hlen := (mem_wordsOfLen_iff n w).mp hw.1
    refine ⟨idxOfWord n w, ?_, wordOfIdx_idxOfWord n w hlen⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [wordOfIdx_idxOfWord n w hlen]
    exact hw.2

/-! ### General `k`-Round Private-Coin Interactive Systems and Simulators -/

/-- A finite-domain `k`-round private-coin interactive verifier on input `x`:
verifier coins lie in `Fin R` (`R ≥ 1`), verifier messages in `Fin A`, prover replies in `Fin B`.
At round `i : Fin k`, the verifier deterministically computes message `msg i r (b_0, ..., b_{i-1})`
from its private coins `r` and the prior prover replies, and finally outputs `accept r b`. -/
structure KRoundVerifier (k R A B : Nat) where
  -- Verifier coin space is nonempty.
  R_pos : 0 < R
  -- Verifier message space is nonempty.
  A_pos : 0 < A
  -- Prover reply space is nonempty.
  B_pos : 0 < B
  -- Round-`i` verifier message depending on verifier coins `r` and prior prover replies `b`.
  msg : (i : Fin k) → Fin R → (Fin i.val → Fin B) → Fin A
  -- Final verifier acceptance decision given verifier coins `r` and all `k` prover replies `b`.
  accept : Fin R → (Fin k → Fin B) → Bool

/-- A public conversation prefix of `j` completed rounds (`(a_0, b_0, ..., a_{j-1}, b_{j-1})`). -/
abbrev KRoundPrefix (j A B : Nat) := Fin j → Fin A × Fin B

/-- A full `k`-round public transcript `(a_0, b_0, ..., a_{k-1}, b_{k-1})`. -/
abbrev KRoundConv (k A B : Nat) := KRoundPrefix k A B

/-- Verifier-consistency predicate on a full view `(r, m) : Fin R × KRoundConv k A B`: every
verifier message `a_i` equals `V.msg i r (b_{<i})`. -/
def KRoundVerifier.consistent {k R A B : Nat} (V : KRoundVerifier k R A B)
    (r : Fin R) (m : KRoundConv k A B) : Bool :=
  decide (∀ i : Fin k, (m i).1 = V.msg i r (fun j => (m ⟨j.val, lt_trans j.isLt i.isLt⟩).2))

/-- A randomized prover strategy for a `k`-round interactive verifier: at round `i`, given the
public prefix `h_i = ((a_0, b_0, ..., a_{i-1}, b_{i-1}), a_i)` (strictly independent of the
verifier's private coins `r`), outputs a `FinDist (Fin B)` over prover replies. -/
structure KRoundProver (k A B : Nat) where
  -- Conditional distribution of round-`i` reply given public history `h_i`.
  reply : (i : Fin k) → KRoundPrefix i.val A B → Fin A → FinDist (Fin B)

/-- Prefix projection extracting rounds `< j` from a full conversation `m : KRoundConv k A B`. -/
def kRoundTake {k A B : Nat} (m : KRoundConv k A B) {j : Nat} (hj : j ≤ k) :
    KRoundPrefix j A B :=
  fun t => m ⟨t.val, lt_of_lt_of_le t.isLt hj⟩

/-- Exact real-interaction transcript probability of `(r, m)` under `(V, P)`:
`(1 / R) * 1_{consistent} * ∏_{i=0}^{k-1} P.reply i (m_{<i}) (m_i.1) (m_i.2)`. -/
def kRoundRealProb {k R A B : Nat} (V : KRoundVerifier k R A B) (P : KRoundProver k A B)
    (r : Fin R) (m : KRoundConv k A B) : ℚ :=
  if V.consistent r m = true then
    ((1 : ℚ) / (R : ℚ)) *
      ∏ i : Fin k, (P.reply i (kRoundTake m (Nat.le_of_lt i.isLt)) (m i).1).prob (m i).2
  else 0

/-- Unique verifier-consistent `k`-round conversation generated by verifier coins `r` and prover
replies `b : Fin k → Fin B`. -/
def KRoundVerifier.runConv {k R A B : Nat} (V : KRoundVerifier k R A B)
    (r : Fin R) (b : Fin k → Fin B) : KRoundConv k A B :=
  fun i => (V.msg i r (fun j => b ⟨j.val, lt_trans j.isLt i.isLt⟩), b i)

/-- A conversation `m` is verifier-consistent with coins `r` iff `m = V.runConv r (fun i => (m i).2)`. -/
theorem KRoundVerifier.consistent_iff_eq_runConv {k R A B : Nat}
    (V : KRoundVerifier k R A B) (r : Fin R) (m : KRoundConv k A B) :
    V.consistent r m = true ↔ m = V.runConv r (fun i => (m i).2) := by
  simp only [KRoundVerifier.consistent, decide_eq_true_eq]
  constructor
  · intro h
    funext i
    exact Prod.ext (h i) rfl
  · intro h i
    exact congrArg Prod.fst (congrFun h i)

/-- `V.runConv r` is injective in the prover reply vector `b`. -/
theorem KRoundVerifier.runConv_injective {k R A B : Nat}
    (V : KRoundVerifier k R A B) (r : Fin R) :
    Function.Injective (V.runConv r) := by
  intro b₁ b₂ h
  funext i
  exact congrArg Prod.snd (congrFun h i)

private theorem kRoundRealProb_sum_replies :
    ∀ {k R A B : Nat} (V : KRoundVerifier k R A B) (P : KRoundProver k A B) (r : Fin R),
      ∑ b : Fin k → Fin B,
        ∏ i : Fin k,
          (P.reply i (kRoundTake (V.runConv r b) (Nat.le_of_lt i.isLt))
            (V.runConv r b i).1).prob (b i) = 1
  | 0, _, _, _, _, _, _ => by
      rw [Fintype.sum_unique]
      simp
  | k + 1, R, A, B, V, P, r => by
      let V' : KRoundVerifier k R A B :=
        { R_pos := V.R_pos
          A_pos := V.A_pos
          B_pos := V.B_pos
          msg := fun i r0 b0 => V.msg i.castSucc r0 b0
          accept := fun _ _ => false }
      let P' : KRoundProver k A B :=
        { reply := fun i pref a => P.reply i.castSucc pref a }
      let e : (Fin (k + 1) → Fin B) ≃ (Fin k → Fin B) × Fin B :=
        { toFun := fun b => (Fin.init b, b (Fin.last k))
          invFun := fun p => Fin.snoc (α := fun _ => Fin B) p.1 p.2
          left_inv := fun b => Fin.snoc_init_self b
          right_inv := fun ⟨b', bk⟩ => by simp }
      rw [Fintype.sum_equiv e _
        (fun p : (Fin k → Fin B) × Fin B =>
          ∏ i : Fin (k + 1),
            (P.reply i (kRoundTake (V.runConv r (e.symm p)) (Nat.le_of_lt i.isLt))
              (V.runConv r (e.symm p) i).1).prob (e.symm p i))
        (fun b => by
          have hb : e.symm (e b) = b := e.symm_apply_apply b
          rw [hb])]
      rw [Fintype.sum_prod_type]
      have hfactor : ∀ b' : Fin k → Fin B,
          (∑ bk : Fin B,
            ∏ i : Fin (k + 1),
              (P.reply i (kRoundTake (V.runConv r (e.symm (b', bk))) (Nat.le_of_lt i.isLt))
                (V.runConv r (e.symm (b', bk)) i).1).prob (e.symm (b', bk) i)) =
          ∏ i : Fin k,
            (P'.reply i (kRoundTake (V'.runConv r b') (Nat.le_of_lt i.isLt))
              (V'.runConv r b' i).1).prob (b' i) := by
        intro b'
        have hpref : ∀ (bk : Fin B) (i : Fin k),
            V.runConv r (e.symm (b', bk)) i.castSucc = V'.runConv r b' i := by
          intro bk i
          simp only [e, Equiv.coe_fn_symm_mk, KRoundVerifier.runConv, V', Fin.snoc_castSucc]
          refine Prod.ext (congrArg (V.msg i.castSucc r) ?_) rfl
          funext j
          have hj : (⟨j.val, lt_trans j.isLt i.castSucc.isLt⟩ : Fin (k + 1)) =
              (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin k).castSucc := Fin.ext rfl
          rw [hj, Fin.snoc_castSucc]
        have htake_cast : ∀ (bk : Fin B) (i : Fin k),
            kRoundTake (V.runConv r (e.symm (b', bk))) (Nat.le_of_lt i.castSucc.isLt) =
              kRoundTake (V'.runConv r b') (Nat.le_of_lt i.isLt) := by
          intro bk i
          funext t
          have ht : (⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_of_lt i.castSucc.isLt)⟩ : Fin (k + 1)) =
              (⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_of_lt i.isLt)⟩ : Fin k).castSucc := Fin.ext rfl
          simp only [kRoundTake]
          rw [ht, hpref bk]
        have htake_last : ∀ bk : Fin B,
            kRoundTake (V.runConv r (e.symm (b', bk))) (Nat.le_of_lt (Fin.last k).isLt) =
              V'.runConv r b' := by
          intro bk
          funext t
          have ht : (⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_of_lt (Fin.last k).isLt)⟩ : Fin (k + 1)) =
              t.castSucc := Fin.ext rfl
          simp only [kRoundTake]
          rw [ht, hpref bk t]
        have hmsg_last : ∀ bk : Fin B,
            (V.runConv r (e.symm (b', bk)) (Fin.last k)).1 = V.msg (Fin.last k) r b' := by
          intro bk
          simp only [e, Equiv.coe_fn_symm_mk, KRoundVerifier.runConv]
          congr 1
          funext j
          have hj : (⟨j.val, lt_trans j.isLt (Fin.last k).isLt⟩ : Fin (k + 1)) = j.castSucc :=
            Fin.ext rfl
          rw [hj, Fin.snoc_castSucc]
        have hsplit : ∀ bk : Fin B,
            (∏ i : Fin (k + 1),
              (P.reply i (kRoundTake (V.runConv r (e.symm (b', bk))) (Nat.le_of_lt i.isLt))
                (V.runConv r (e.symm (b', bk)) i).1).prob (e.symm (b', bk) i)) =
            (∏ i : Fin k,
              (P'.reply i (kRoundTake (V'.runConv r b') (Nat.le_of_lt i.isLt))
                (V'.runConv r b' i).1).prob (b' i)) *
            (P.reply (Fin.last k) (V'.runConv r b') (V.msg (Fin.last k) r b')).prob bk := by
          intro bk
          rw [Fin.prod_univ_castSucc, htake_last bk, hmsg_last bk]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            rw [htake_cast bk i, hpref bk i]
            simp only [e, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc]
            rfl
          · simp only [e, Equiv.coe_fn_symm_mk, Fin.snoc_last]
        simp_rw [hsplit]
        rw [← Finset.mul_sum, (P.reply (Fin.last k) (V'.runConv r b')
          (V.msg (Fin.last k) r b')).sum_eq_one, mul_one]
      simp_rw [hfactor]
      exact kRoundRealProb_sum_replies V' P' r

private theorem kRoundRealProb_sum_conv {k R A B : Nat}
    (V : KRoundVerifier k R A B) (P : KRoundProver k A B) (r : Fin R) :
    ∑ m : KRoundConv k A B,
      (if V.consistent r m = true then
        ∏ i : Fin k, (P.reply i (kRoundTake m (Nat.le_of_lt i.isLt)) (m i).1).prob (m i).2
      else 0) = 1 := by
  have himg :
      ∑ m : KRoundConv k A B,
        (if V.consistent r m = true then
          ∏ i : Fin k, (P.reply i (kRoundTake m (Nat.le_of_lt i.isLt)) (m i).1).prob (m i).2
        else 0) =
      ∑ m ∈ Finset.univ.image (V.runConv r),
        ∏ i : Fin k, (P.reply i (kRoundTake m (Nat.le_of_lt i.isLt)) (m i).1).prob (m i).2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      V.consistent_iff_eq_runConv r m]
    constructor
    · intro h
      exact ⟨fun i => (m i).2, h.symm⟩
    · rintro ⟨b, rfl⟩
      funext i
      rfl
  rw [himg, Finset.sum_image (fun b₁ _ b₂ _ h => V.runConv_injective r h)]
  exact kRoundRealProb_sum_replies V P r

/-- Real transcript distribution of a `k`-round private-coin verifier `V` interacting with a
prover `P`. -/
def kRoundRealTranscript {k R A B : Nat} (V : KRoundVerifier k R A B) (P : KRoundProver k A B) :
    FinDist (Fin R × KRoundConv k A B) where
  prob := fun rm => kRoundRealProb V P rm.1 rm.2
  nonneg := fun ⟨r, m⟩ => by
    unfold kRoundRealProb
    split_ifs
    · refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)
      exact (P.reply i _ _).nonneg _
    · exact le_refl 0
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have hR : (0 : ℚ) < (R : ℚ) := by exact_mod_cast V.R_pos
    calc
      ∑ r : Fin R, ∑ m : KRoundConv k A B, kRoundRealProb V P r m
          = ∑ r : Fin R, ((1 : ℚ) / (R : ℚ)) *
              ∑ m : KRoundConv k A B,
                (if V.consistent r m = true then
                  ∏ i : Fin k,
                    (P.reply i (kRoundTake m (Nat.le_of_lt i.isLt)) (m i).1).prob (m i).2
                else 0) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            unfold kRoundRealProb
            split_ifs <;> ring
      _ = ∑ _r : Fin R, ((1 : ℚ) / (R : ℚ)) * 1 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [kRoundRealProb_sum_conv V P r]
      _ = 1 := by
            simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hR]

/-- Acceptance event on a `k`-round view `(r, m)`: the view is verifier-consistent and `V.accept`
accepts. -/
def kRoundAcceptEvent {k R A B : Nat} (V : KRoundVerifier k R A B)
    (rm : Fin R × KRoundConv k A B) : Bool :=
  V.consistent rm.1 rm.2 && V.accept rm.1 (fun i => (rm.2 i).2)

/-- Exact acceptance probability of a `k`-round interactive verifier `V` with prover `P`. -/
def kRoundAcceptProb {k R A B : Nat} (V : KRoundVerifier k R A B) (P : KRoundProver k A B) : ℚ :=
  probEvent (kRoundRealTranscript V P) (kRoundAcceptEvent V)

/-! ### Certified Polynomial-Time Public-Coin `InteractiveSystem`, `TranscriptSimulator`, `InSZK` -/

/-- A certified polynomial-time interactive proof system (`1`-round public-coin verifier) over
binary words `Word`, with polynomial coin length `rLen x = cr * (|x| + 1)^kr`, polynomial prover
message length `mLen x = cm * (|x| + 1)^km`, and a `CorePolyTimeFn` verifier `accept x r m`. -/
structure InteractiveSystem where
  -- Polynomial verifier coin-length coefficient.
  cr : Nat
  -- Polynomial verifier coin-length degree.
  kr : Nat
  -- Polynomial prover reply-length coefficient.
  cm : Nat
  -- Polynomial prover reply-length degree.
  km : Nat
  -- Verifier acceptance predicate given input `x`, verifier coins `r`, and prover reply `m`.
  accept : Word → Word → Word → Bool
  -- Certification that `accept` is polynomial-time computable (`CorePolyTimeFn`).
  core_accept :
    CorePolyTimeFn (fun z => [accept (fstWord (fstWord z)) (sndWord (fstWord z)) (sndWord z)])

/-- Verifier coin length `cr * (|x| + 1)^kr` on input `x`. -/
def InteractiveSystem.rLen (V : InteractiveSystem) (x : Word) : Nat :=
  V.cr * (x.length + 1) ^ V.kr

/-- Prover message length `cm * (|x| + 1)^km` on input `x`. -/
def InteractiveSystem.mLen (V : InteractiveSystem) (x : Word) : Nat :=
  V.cm * (x.length + 1) ^ V.km

/-- An honest randomized prover for an `InteractiveSystem V`: on input `x` and verifier coin index
`r : Fin (2 ^ V.rLen x)`, outputs a `FinDist (Fin (2 ^ V.mLen x))` over prover replies. -/
structure HonestProver (V : InteractiveSystem) where
  -- Conditional distribution of prover reply indices given input `x` and verifier coin `r`.
  reply : (x : Word) → Fin (2 ^ V.rLen x) → FinDist (Fin (2 ^ V.mLen x))

/-- Exact real-interaction transcript distribution on `Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x)`
for `V` interacting with `P` on input `x`. -/
def realTranscript (V : InteractiveSystem) (P : HonestProver V) (x : Word) :
    FinDist (Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x)) where
  prob := fun rm => ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) * (P.reply x rm.1).prob rm.2
  nonneg := fun rm => mul_nonneg (by positivity) ((P.reply x rm.1).nonneg rm.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have h2 : (0 : ℚ) < (2 : ℚ) ^ V.rLen x := by positivity
    calc
      ∑ r : Fin (2 ^ V.rLen x), ∑ m : Fin (2 ^ V.mLen x),
          ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) * (P.reply x r).prob m
          = ∑ r : Fin (2 ^ V.rLen x),
              ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) * ∑ m : Fin (2 ^ V.mLen x), (P.reply x r).prob m := by
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
      _ = ∑ _r : Fin (2 ^ V.rLen x), ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) * 1 := by
            refine Finset.sum_congr rfl fun r _ => by rw [(P.reply x r).sum_eq_one]
      _ = 1 := by
            simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
            field_simp [ne_of_gt h2]

/-- Acceptance event on transcript index `(r, m)` for `V` on input `x`. -/
def transcriptAcceptEvent (V : InteractiveSystem) (x : Word)
    (rm : Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x)) : Bool :=
  V.accept x (wordOfIdx (V.rLen x) rm.1) (wordOfIdx (V.mLen x) rm.2)

/-- Exact real acceptance probability of `(V, P)` on input `x`. -/
def realAcceptProb (V : InteractiveSystem) (P : HonestProver V) (x : Word) : ℚ :=
  probEvent (realTranscript V P x) (transcriptAcceptEvent V x)

/-- Maximal acceptance probability achievable by any cheating prover against `V` on input `x`:
the fraction of verifier coins `r ∈ {0, 1}^{rLen x}` admitting at least one accepting reply `m` of
length `mLen x`. -/
def maxProverAcc (V : InteractiveSystem) (x : Word) : ℚ :=
  ((Finset.univ.filter (fun r : Fin (2 ^ V.rLen x) =>
      ∃ m : Fin (2 ^ V.mLen x), transcriptAcceptEvent V x (r, m) = true)).card : ℚ) /
    ((2 : ℚ) ^ V.rLen x)

/-- Every prover `P` has acceptance probability at most `maxProverAcc V x`. -/
theorem realAcceptProb_le_maxProverAcc (V : InteractiveSystem) (P : HonestProver V) (x : Word) :
    realAcceptProb V P x ≤ maxProverAcc V x := by
  unfold realAcceptProb probEvent realTranscript maxProverAcc
  simp only
  have h1 :
      ∑ rm ∈ Finset.univ.filter (fun rm : Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x) =>
          transcriptAcceptEvent V x rm = true),
        ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) * (P.reply x rm.1).prob rm.2 ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin (2 ^ V.rLen x) =>
          ∃ m : Fin (2 ^ V.mLen x), transcriptAcceptEvent V x (r, m) = true),
        ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) := by
    have hsplit :
        ∑ rm ∈ Finset.univ.filter (fun rm : Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x) =>
            transcriptAcceptEvent V x rm = true),
          ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) * (P.reply x rm.1).prob rm.2 =
        ∑ r : Fin (2 ^ V.rLen x), ∑ m : Fin (2 ^ V.mLen x),
          if transcriptAcceptEvent V x (r, m) = true then
            ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) * (P.reply x r).prob m
          else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [hsplit, Finset.sum_filter]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hex : ∃ m : Fin (2 ^ V.mLen x), transcriptAcceptEvent V x (r, m) = true
    · simp only [hex, ↓reduceIte]
      calc
        ∑ m : Fin (2 ^ V.mLen x),
            (if transcriptAcceptEvent V x (r, m) = true then
              ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) * (P.reply x r).prob m
            else 0)
            ≤ ∑ m : Fin (2 ^ V.mLen x),
                ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) * (P.reply x r).prob m := by
              refine Finset.sum_le_sum fun m _ => ?_
              split_ifs
              · exact le_refl _
              · exact mul_nonneg (by positivity) ((P.reply x r).nonneg m)
        _ = ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) * ∑ m : Fin (2 ^ V.mLen x), (P.reply x r).prob m :=
              (Finset.mul_sum ..).symm
        _ = (1 : ℚ) / ((2 : ℚ) ^ V.rLen x) := by rw [(P.reply x r).sum_eq_one, mul_one]
    · simp only [hex, ↓reduceIte]
      have hzero :
          ∑ m : Fin (2 ^ V.mLen x),
            (if transcriptAcceptEvent V x (r, m) = true then
              ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) * (P.reply x r).prob m
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        have hm : ¬ transcriptAcceptEvent V x (r, m) = true := fun h => hex ⟨m, h⟩
        simp [hm]
      exact le_of_eq hzero
  calc
    ∑ rm ∈ Finset.univ.filter (fun rm : Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x) =>
        transcriptAcceptEvent V x rm = true),
      ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) * (P.reply x rm.1).prob rm.2
        ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin (2 ^ V.rLen x) =>
            ∃ m : Fin (2 ^ V.mLen x), transcriptAcceptEvent V x (r, m) = true),
          ((1 : ℚ) / ((2 : ℚ) ^ V.rLen x)) := h1
    _ = ((Finset.univ.filter (fun r : Fin (2 ^ V.rLen x) =>
          ∃ m : Fin (2 ^ V.mLen x), transcriptAcceptEvent V x (r, m) = true)).card : ℚ) /
          ((2 : ℚ) ^ V.rLen x) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- A certified polynomial-time honest-verifier transcript simulator for `V : InteractiveSystem`:
on input `x` and simulator coin string `ω` of length `sLen x = cs * (|x| + 1)^ks`, outputs a
simulated verifier coin string `simCoin x ω` (of length `V.rLen x`) and prover reply
`simMsg x ω` (of length `V.mLen x`), both certified `CorePolyTimeFn`. -/
structure TranscriptSimulator (V : InteractiveSystem) where
  -- Polynomial simulator coin-length coefficient.
  cs : Nat
  -- Polynomial simulator coin-length degree.
  ks : Nat
  -- Simulated verifier coin string given input `x` and simulator coins `ω`.
  simCoin : Word → Word → Word
  -- Simulated prover reply string given input `x` and simulator coins `ω`.
  simMsg : Word → Word → Word
  -- `simCoin` is polynomial-time computable (`CorePolyTimeFn`).
  core_simCoin : CorePolyTimeFn (fun z => simCoin (fstWord z) (sndWord z))
  -- `simMsg` is polynomial-time computable (`CorePolyTimeFn`).
  core_simMsg : CorePolyTimeFn (fun z => simMsg (fstWord z) (sndWord z))
  -- On valid simulator coins `ω` of length `cs * (|x| + 1)^ks`, `simCoin x ω` has length `V.rLen x`.
  simCoin_len : ∀ x ω : Word, ω.length = cs * (x.length + 1) ^ ks →
    (simCoin x ω).length = V.rLen x
  -- On valid simulator coins `ω` of length `cs * (|x| + 1)^ks`, `simMsg x ω` has length `V.mLen x`.
  simMsg_len : ∀ x ω : Word, ω.length = cs * (x.length + 1) ^ ks →
    (simMsg x ω).length = V.mLen x

/-- Simulator coin length `cs * (|x| + 1)^ks` on input `x`. -/
def TranscriptSimulator.sLen {V : InteractiveSystem} (S : TranscriptSimulator V) (x : Word) : Nat :=
  S.cs * (x.length + 1) ^ S.ks

/-- Indexed transcript output `(rIdx, mIdx)` of simulator `S` on input `x` and simulator coin
index `ω : Fin (2 ^ S.sLen x)`. -/
def TranscriptSimulator.evalIdx {V : InteractiveSystem} (S : TranscriptSimulator V)
    (x : Word) (ω : Fin (2 ^ S.sLen x)) :
    Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x) :=
  (idxOfWord (V.rLen x) (S.simCoin x (wordOfIdx (S.sLen x) ω)),
   idxOfWord (V.mLen x) (S.simMsg x (wordOfIdx (S.sLen x) ω)))

/-- Exact simulated transcript distribution on `Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x)` induced
by pushing forward the uniform distribution on simulator coins `Fin (2 ^ S.sLen x)` along
`S.evalIdx x`. -/
def simTranscript {V : InteractiveSystem} (S : TranscriptSimulator V) (x : Word) :
    FinDist (Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x)) :=
  pushforward (S.evalIdx x) (uniformDist (Fin (2 ^ S.sLen x)))

/-- Parameterized Statistical Zero-Knowledge (`InSZKParams c s δ L`): `L` admits a certified
polynomial-time interactive system `V`, an honest prover `P`, and a certified polynomial-time
transcript simulator `S` achieving completeness `≥ c`, soundness `≤ s` against every prover, and
statistical distance `statDist (realTranscript V P x) (simTranscript S x) ≤ δ` on every `x ∈ L`. -/
def InSZKParams (c s δ : ℚ) (L : Lang) : Prop :=
  ∃ (V : InteractiveSystem) (P : HonestProver V) (S : TranscriptSimulator V),
    (∀ x : Word, L x = true → c ≤ realAcceptProb V P x) ∧
    (∀ x : Word, L x = false → maxProverAcc V x ≤ s) ∧
    (∀ x : Word, L x = true → statDist (realTranscript V P x) (simTranscript S x) ≤ δ)

/-- Standard Statistical Zero-Knowledge (`InSZK L`): `InSZKParams (1 - ε) ε δ L` with
`ε = 1 / 1024` and `δ = 1 / 32` (reachable from any constant completeness/soundness gap via
parallel repetition and negligible statistical error). -/
def InSZK (L : Lang) : Prop :=
  InSZKParams (1 - (1 : ℚ) / 1024) ((1 : ℚ) / 1024) ((1 : ℚ) / 32) L

/-- Monotonicity of `InSZKParams` in completeness, soundness, and statistical-distance error. -/
theorem inSZKParams_mono {c₁ c₂ s₁ s₂ δ₁ δ₂ : ℚ} {L : Lang}
    (hc : c₂ ≤ c₁) (hs : s₁ ≤ s₂) (hδ : δ₁ ≤ δ₂) (h : InSZKParams c₁ s₁ δ₁ L) :
    InSZKParams c₂ s₂ δ₂ L := by
  rcases h with ⟨V, P, S, hcomp, hsnd, hzk⟩
  exact ⟨V, P, S,
    fun x hx => le_trans hc (hcomp x hx),
    fun x hx => le_trans (hsnd x hx) hs,
    fun x hx => le_trans (hzk x hx) hδ⟩

/-- Every deterministic polynomial-time (`CorePolyTimeFn`) language lies in `InSZKParams 1 0 0`
(perfect completeness `1`, soundness `0`, and `0` statistical error) and hence in `InSZK`. -/
theorem corePolyTimeFn_subset_inSZK {L : Lang} (hL : CorePolyTimeFn (fun x => [L x])) :
    InSZKParams 1 0 0 L ∧ InSZK L := by
  let V : InteractiveSystem :=
    { cr := 0
      kr := 0
      cm := 0
      km := 0
      accept := fun x _ _ => L x
      core_accept := core_comp hL (core_fst_of core_fst) }
  let P : HonestProver V :=
    { reply := fun _ _ => uniformDist (Fin (2 ^ 0)) }
  let S : TranscriptSimulator V :=
    { cs := 0
      ks := 0
      simCoin := fun _ _ => []
      simMsg := fun _ _ => []
      core_simCoin := core_const []
      core_simMsg := core_const []
      simCoin_len := fun _ _ _ => by simp [V, InteractiveSystem.rLen]
      simMsg_len := fun _ _ _ => by simp [V, InteractiveSystem.mLen] }
  have h100 : InSZKParams 1 0 0 L := by
    refine ⟨V, P, S, fun x hx => ?_, fun x hx => ?_, fun x _ => ?_⟩
    · have hacc : ∀ rm : Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x),
          transcriptAcceptEvent V x rm = true := fun _ => hx
      unfold realAcceptProb probEvent
      have hfilt :
          Finset.univ.filter (fun rm : Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x) =>
            transcriptAcceptEvent V x rm = true) = Finset.univ := by
        ext rm; simp [hacc]
      rw [hfilt, (realTranscript V P x).sum_eq_one]
    · unfold maxProverAcc
      have hfilt :
          Finset.univ.filter (fun r : Fin (2 ^ V.rLen x) =>
            ∃ m : Fin (2 ^ V.mLen x), transcriptAcceptEvent V x (r, m) = true) = ∅ := by
        ext r
        simp [transcriptAcceptEvent, V, hx]
      rw [hfilt, Finset.card_empty]
      simp
    · have huniq : ∀ rm : Fin (2 ^ V.rLen x) × Fin (2 ^ V.mLen x),
          (realTranscript V P x).prob rm = (simTranscript S x).prob rm := by
        intro ⟨r, m⟩
        have hr0 : V.rLen x = 0 := by simp [V, InteractiveSystem.rLen]
        have hm0 : V.mLen x = 0 := by simp [V, InteractiveSystem.mLen]
        have hs0 : S.sLen x = 0 := by simp [S, TranscriptSimulator.sLen]
        have hcard_r : 2 ^ V.rLen x = 1 := by rw [hr0]; rfl
        have hcard_m : 2 ^ V.mLen x = 1 := by rw [hm0]; rfl
        have hcard_s : 2 ^ S.sLen x = 1 := by rw [hs0]; rfl
        have hreal : (realTranscript V P x).prob (r, m) = 1 := by
          unfold realTranscript
          simp only [P, uniformDist, Fintype.card_fin, hr0]
          norm_num
        have hsim : (simTranscript S x).prob (r, m) = 1 := by
          unfold simTranscript pushforward uniformDist
          simp only [Fintype.card_fin, hs0, pow_zero, Nat.cast_one, div_one]
          have hall : Finset.univ.filter (fun ω : Fin (2 ^ S.sLen x) => S.evalIdx x ω = (r, m)) =
              Finset.univ := by
            ext ω
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have h1 := (S.evalIdx x ω).1.isLt
            have h2 := r.isLt
            have h3 := (S.evalIdx x ω).2.isLt
            have h4 := m.isLt
            refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> omega
          rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard_s]
          norm_num
        rw [hreal, hsim]
      unfold statDist
      simp [huniq]
  exact ⟨h100, inSZKParams_mono (by norm_num) (by norm_num) (by norm_num) h100⟩

end PNP.AH91StatDistAndSZKModelCore

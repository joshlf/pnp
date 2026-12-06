/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AvoidDualGoldwasserSipserAMCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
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
# `AVOID`-Reducible `⊆ AM ∩ coAM`, `Search AMA`, and Conditional `AVOID → TFNP`

This module formalizes the core structural complexity theorems of
Ghentiyala–Li–Stephens-Davidowitz, *"Range Avoidance, Arthur-Merlin, and TFNP"* (*STOC '26*,
`doi:10.1145/3798129.3800898`), together with a self-contained proof of the Babai–Moran round
reduction (`AMA ⊆ AM`, *JCSS '88*, `doi:10.1016/0022-0000(88)90028-1`) and the Sipser–Lautemann /
Fürer–Goldreich–Mansour–Sipser–Zachos collapse `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ`.

## Main Results

1. **Arthur–Merlin (`AM`, `coAM`, `AMA`) and Moment-Generating Amplification (`Section 1`):**
   - Defines `AMProto`, `InAMWith`, `InAM`, `InCoAM`, and `StrongInnerAMA`.
   - Proves elementary rational Chernoff bounds (`chernoff_majority_tail_le` at `p ≤ 1 / 8`,
     `chernoff_majority_quarter_le` at `p ≤ 1 / 4`) via `4^X` moment generating functions,
     yielding Babai–Moran `AMA ⊆ AM` (`strongInnerAMA_to_inAM`) and completeness amplification
     (`am_amplify_completeness`).
2. **`SearchAMA` for `AVOID` and `AVOID`-Reducible `⊆ AM ∩ coAM` (`Section 2`):**
   - Defines `SearchAMAProto` and constructs the `SearchAMA` solver for stretch-amplified `AVOID`
     (`avoid_stretch_searchAMA`).
   - Proves `oneQuery_avoid_in_am_inter_coam`: **unconditionally** (even at `1`-bit stretch
     `m = n + 1`), any decision problem `1`-query reducible to `AVOID` lies in `AM ∩ coAM` with
     perfect completeness (`c = 1`) and soundness `≤ 2 ^ (-k)`.
   - Proves `avoid_adaptive_reducible_in_am_inter_coam`: any decision problem (deterministic or
     randomized) adaptively reducible to `AVOID` with `SearchAMA` / stretch error `≤ 1 / 8`
     lies in `InAM L ∧ InCoAM L`.
3. **Self-Contained `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ` Collapse (`Section 3`):**
   - Defines `InNPBounded`, `InCoNPBounded`, `InSigmaP2Bounded`, `InPiP2Bounded`, and the
     arbitrary-depth alternation hierarchy `InSigmaPK k` / `InPiPK k`.
   - Proves the universal covering lemma (`inAM_subset_inPiP2`), `inCoAM_subset_inSigmaP2`,
     `coNP_in_am_collapses_ph` (all `Σ_k^p` / `Π_k^p` collapse to `Σ₂ᵖ = Π₂ᵖ`), and
     `avoid_np_hard_collapses_ph`.
4. **Conditional Derandomization `AVOID → TFNP` (`Section 4`):**
   - Formalizes `TFNPSearchProblem` and explicit hitting-set derandomization `SearchAMADerandSpec`,
     proving `avoid_conditional_to_tfnp` with honest conditional scope.
5. **Choice-Free Witness (`Section 5`):**
   - Verifies concrete `1`-query `AM` completeness on `c4Test` by `decide`.
-/

namespace PNP.AvoidInAMIntersectCoAMTheorem

open scoped BigOperators
open PNP.AvoidDualGoldwasserSipserAMCore

/-! ### Section 1: `AM`, `coAM`, `AMA`, and Rational Moment-Generating `AMA ⊆ AM` -/

/-- Two-round public-coin Arthur–Merlin protocol (`AM`) over a finite coin space `BWord (rLen x)`
and finite Merlin proof space `BWord (pLen x)` with completeness `c` and soundness `s`. -/
structure AMProto (α : Type) (L : α → Prop) : Type where
  -- Number of Arthur random bits on input `x`.
  rLen : α → Nat
  -- Number of Merlin proof bits on input `x`.
  pLen : α → Nat
  -- Deterministic polynomial-time verifier predicate.
  verif : (x : α) → BWord (rLen x) → BWord (pLen x) → Bool
  -- Completeness threshold.
  c : ℚ
  -- Soundness threshold.
  s : ℚ
  -- Completeness proof on `L x`.
  complete : ∀ x : α, L x →
    c ≤ ((Finset.univ.filter fun r : BWord (rLen x) =>
      ∃ π : BWord (pLen x), verif x r π = true).card : ℚ) / (2 ^ (rLen x) : ℚ)
  -- Soundness proof on `¬ L x`.
  sound : ∀ x : α, ¬ L x →
    ((Finset.univ.filter fun r : BWord (rLen x) =>
      ∃ π : BWord (pLen x), verif x r π = true).card : ℚ) / (2 ^ (rLen x) : ℚ) ≤ s

/-- Acceptance probability of an `AMProto` on input `x`. -/
def AMProto.acceptProb {α : Type} {L : α → Prop} (P : AMProto α L) (x : α) : ℚ :=
  ((Finset.univ.filter fun r : BWord (P.rLen x) =>
    ∃ π : BWord (P.pLen x), P.verif x r π = true).card : ℚ) / (2 ^ (P.rLen x) : ℚ)

/-- Parameterized `AM(c, s)` membership predicate. -/
def InAMWith {α : Type} (c s : ℚ) (L : α → Prop) : Prop :=
  ∃ P : AMProto α L, c ≤ P.c ∧ P.s ≤ s

/-- Standard two-sided `AM` membership (`c ≥ 3 / 4`, `s ≤ 1 / 4`). -/
def InAM {α : Type} (L : α → Prop) : Prop :=
  InAMWith (3 / 4) (1 / 4) L

/-- Standard `coAM` membership: `¬ L` lies in `AM`. -/
def InCoAM {α : Type} (L : α → Prop) : Prop :=
  InAM (fun x => ¬ L x)

/-- Parameterized `coAM(c, s)` membership predicate. -/
def InCoAMWith {α : Type} (c s : ℚ) (L : α → Prop) : Prop :=
  InAMWith c s (fun x => ¬ L x)

/-- Monotonicity of `InAMWith` in `(c, s)`. -/
theorem inAMWith_mono {α : Type} {c₁ c₂ s₁ s₂ : ℚ} {L : α → Prop}
    (hc : c₂ ≤ c₁) (hs : s₁ ≤ s₂) (h : InAMWith c₁ s₁ L) : InAMWith c₂ s₂ L := by
  rcases h with ⟨P, hPc, hPs⟩
  exact ⟨P, hc.trans hPc, hPs.trans hs⟩

/-- Moment-generating factor `4^b`: `4` if `b = true`, `1` if `b = false`. -/
private def fourPow (b : Bool) : ℚ :=
  if b then 4 else 1

private theorem fourPow_pos (b : Bool) : 0 < fourPow b := by
  cases b <;> simp [fourPow]

private theorem fourPow_nonneg (b : Bool) : 0 ≤ fourPow b :=
  le_of_lt (fourPow_pos b)

/-- Product of `fourPow` over `t` coordinates bounds `2^t` when `≥ t/2` bits are `true`. -/
private theorem prod_fourPow_ge_two_pow {t : Nat} (f : Fin t → Bool)
    (hmaj : t ≤ 2 * (Finset.univ.filter fun i : Fin t => f i = true).card) :
    (2 ^ t : ℚ) ≤ ∏ i : Fin t, fourPow (f i) := by
  let T := Finset.univ.filter fun i : Fin t => f i = true
  have hsplit : ∏ i : Fin t, fourPow (f i) =
      (∏ i ∈ T, fourPow (f i)) * (∏ i ∈ Tᶜ, fourPow (f i)) :=
    (Finset.prod_mul_prod_compl T (fun i => fourPow (f i))).symm
  have h1 : ∏ i ∈ T, fourPow (f i) = (4 : ℚ) ^ T.card := by
    have hcon : ∀ i ∈ T, fourPow (f i) = 4 := fun i hi => by
      simp [(Finset.mem_filter.mp hi).2, fourPow]
    rw [Finset.prod_congr rfl hcon, Finset.prod_const]
  have h2 : ∏ i ∈ Tᶜ, fourPow (f i) = 1 := by
    have hcon : ∀ i ∈ Tᶜ, fourPow (f i) = 1 := fun i hi => by
      have hne : f i ≠ true := fun h =>
        (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      cases hfi : f i with
      | true => exact absurd hfi hne
      | false => simp [fourPow]
    rw [Finset.prod_congr rfl hcon, Finset.prod_const_one]
  rw [hsplit, h1, h2, mul_one]
  have h4 : (4 : ℚ) ^ T.card = (2 : ℚ) ^ (2 * T.card) := by
    rw [pow_mul]; norm_num
  rw [h4]
  exact pow_le_pow_right₀ (by norm_num) hmaj

/-- Exact product expectation over `Fin t → β`:
`∑ rs : Fin t → β, ∏ i, g (rs i) = (∑ r : β, g r) ^ t`. -/
private theorem sum_pi_prod_eq_pow {β : Type} [Fintype β] (t : Nat) (g : β → ℚ) :
    ∑ rs : Fin t → β, ∏ i : Fin t, g (rs i) = (∑ r : β, g r) ^ t := by
  induction t with
  | zero =>
      simp
  | succ t ih =>
      let e : (Fin (t + 1) → β) ≃ β × (Fin t → β) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons (α := fun _ => β) p.1 p.2
          left_inv := fun f => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun p => by
            cases p; simp }
      rw [← Equiv.sum_comp e.symm]
      have hprod : ∀ p : β × (Fin t → β),
          (∏ i : Fin (t + 1), g (e.symm p i)) = g p.1 * ∏ i : Fin t, g (p.2 i) := by
        rintro ⟨r, rs⟩
        dsimp only [e]
        rw [Fin.prod_univ_succ]
        simp
      simp_rw [hprod, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, ih, pow_succ']

/-- Generalized rational Chernoff majority bound: if `pred : BWord r → Bool` accepts at most
fraction `p` of `BWord r`, then on `t` independent trials the majority probability
`t ≤ 2 * countTrue` is at most `((1 + 3 * p) / 2) ^ t`. -/
theorem chernoff_majority_general_le {r : Nat} (pred : BWord r → Bool) {p : ℚ} (_hp0 : 0 ≤ p)
    (hp : ((Finset.univ.filter fun u : BWord r => pred u = true).card : ℚ) / (2 ^ r : ℚ) ≤ p)
    (t : Nat) :
    ((Finset.univ.filter fun rs : Fin t → BWord r =>
        t ≤ 2 * (Finset.univ.filter fun i : Fin t => pred (rs i) = true).card).card : ℚ) /
        ((2 ^ r : ℚ) ^ t) ≤
      ((1 + 3 * p) / 2) ^ t := by
  let E := Finset.univ.filter fun rs : Fin t → BWord r =>
    t ≤ 2 * (Finset.univ.filter fun i : Fin t => pred (rs i) = true).card
  have hmarkov : (2 ^ t : ℚ) * (E.card : ℚ) ≤
      ∑ rs : Fin t → BWord r, ∏ i : Fin t, fourPow (pred (rs i)) := by
    calc
      (2 ^ t : ℚ) * (E.card : ℚ) = ∑ _rs ∈ E, (2 ^ t : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ rs ∈ E, ∏ i : Fin t, fourPow (pred (rs i)) :=
        Finset.sum_le_sum fun rs hrs => prod_fourPow_ge_two_pow _ (Finset.mem_filter.mp hrs).2
      _ ≤ ∑ rs : Fin t → BWord r, ∏ i : Fin t, fourPow (pred (rs i)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
          (fun rs _ _ => Finset.prod_nonneg fun _ _ => fourPow_nonneg _)
  rw [sum_pi_prod_eq_pow t (fun u => fourPow (pred u))] at hmarkov
  have hsingle : ∑ u : BWord r, fourPow (pred u) ≤ (1 + 3 * p) * (2 ^ r : ℚ) := by
    let T := Finset.univ.filter fun u : BWord r => pred u = true
    have hsplit : ∑ u : BWord r, fourPow (pred u) =
        (∑ u ∈ T, fourPow (pred u)) + (∑ u ∈ Tᶜ, fourPow (pred u)) :=
      (Finset.sum_add_sum_compl T (fun u => fourPow (pred u))).symm
    have hT : ∑ u ∈ T, fourPow (pred u) = 4 * (T.card : ℚ) := by
      have hcon : ∀ u ∈ T, fourPow (pred u) = 4 := fun u hu => by
        simp [(Finset.mem_filter.mp hu).2, fourPow]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hTc : ∑ u ∈ Tᶜ, fourPow (pred u) = (Tᶜ.card : ℚ) := by
      have hcon : ∀ u ∈ Tᶜ, fourPow (pred u) = 1 := fun u hu => by
        have hne : pred u ≠ true := fun h =>
          (Finset.mem_compl.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
        cases hpu : pred u with
        | true => exact absurd hpu hne
        | false => simp [fourPow]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (T.card : ℚ) + (Tᶜ.card : ℚ) = (2 ^ r : ℚ) := by
      have hnat : T.card + Tᶜ.card = 2 ^ r := by
        rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact_mod_cast hnat
    have hp' : (T.card : ℚ) ≤ p * (2 ^ r : ℚ) := by
      have h2r : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
      exact (div_le_iff₀ h2r).mp hp
    rw [hsplit, hT, hTc]
    linarith
  have hpow : (∑ u : BWord r, fourPow (pred u)) ^ t ≤ ((1 + 3 * p) * (2 ^ r : ℚ)) ^ t :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => fourPow_nonneg _) hsingle t
  have hle : (2 ^ t : ℚ) * (E.card : ℚ) ≤ ((1 + 3 * p) * (2 ^ r : ℚ)) ^ t :=
    hmarkov.trans hpow
  have h2t : (0 : ℚ) < (2 ^ t : ℚ) := by positivity
  have h2rt : (0 : ℚ) < (2 ^ r : ℚ) ^ t := by positivity
  rw [div_le_iff₀ h2rt]
  have hmul : (2 ^ t : ℚ) * (E.card : ℚ) ≤
      (2 ^ t : ℚ) * (((1 + 3 * p) / 2) ^ t * (2 ^ r : ℚ) ^ t) := by
    calc
      (2 ^ t : ℚ) * (E.card : ℚ) ≤ ((1 + 3 * p) * (2 ^ r : ℚ)) ^ t := hle
      _ = (2 ^ t : ℚ) * (((1 + 3 * p) / 2) ^ t * (2 ^ r : ℚ) ^ t) := by
          rw [mul_pow, show (1 + 3 * p) ^ t = (2 ^ t : ℚ) * ((1 + 3 * p) / 2) ^ t by
            rw [← mul_pow]; congr 1; ring]
          ring
  exact le_of_mul_le_mul_left hmul h2t

/-- Specialization at `p = 1 / 8`: majority tail probability is `≤ (11 / 16 : ℚ) ^ t`. -/
theorem chernoff_majority_tail_le {r : Nat} (pred : BWord r → Bool)
    (hp : ((Finset.univ.filter fun u : BWord r => pred u = true).card : ℚ) / (2 ^ r : ℚ) ≤ 1 / 8)
    (t : Nat) :
    ((Finset.univ.filter fun rs : Fin t → BWord r =>
        t ≤ 2 * (Finset.univ.filter fun i : Fin t => pred (rs i) = true).card).card : ℚ) /
        ((2 ^ r : ℚ) ^ t) ≤
      (11 / 16 : ℚ) ^ t := by
  have h := chernoff_majority_general_le pred (by norm_num) hp t
  convert h using 2
  norm_num

/-- Specialization at `p = 1 / 4`: majority tail probability is `≤ (7 / 8 : ℚ) ^ t`. -/
theorem chernoff_majority_quarter_le {r : Nat} (pred : BWord r → Bool)
    (hp : ((Finset.univ.filter fun u : BWord r => pred u = true).card : ℚ) / (2 ^ r : ℚ) ≤ 1 / 4)
    (t : Nat) :
    ((Finset.univ.filter fun rs : Fin t → BWord r =>
        t ≤ 2 * (Finset.univ.filter fun i : Fin t => pred (rs i) = true).card).card : ℚ) /
        ((2 ^ r : ℚ) ^ t) ≤
      (7 / 8 : ℚ) ^ t := by
  have h := chernoff_majority_general_le pred (by norm_num) hp t
  convert h using 2
  norm_num

/-- Bijection splitting `BWord (t * r)` into `t` independent `BWord r` blocks. -/
private def splitBlocks {t r : Nat} (w : BWord (t * r)) : Fin t → BWord r :=
  fun j i => w ⟨j.val * r + i.val, by
    have hj : j.val + 1 ≤ t := j.isLt
    have hi : i.val < r := i.isLt
    have h1 : j.val * r + i.val < (j.val + 1) * r := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hi _
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hj)⟩

private theorem splitBlocks_bijective {t r : Nat} (hr : 0 < r) :
    Function.Bijective (@splitBlocks t r) := by
  let enc (ws : Fin t → BWord r) : BWord (t * r) := fun idx =>
    ws ⟨idx.val / r, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm t r))⟩
       ⟨idx.val % r, Nat.mod_lt _ hr⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨enc, ?_, ?_⟩
  · intro w
    funext idx
    dsimp only [enc, splitBlocks]
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm]
    exact Nat.div_add_mod idx.val r
  · intro ws
    funext j i
    have hdiv : (j.val * r + i.val) / r = j.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hr,
        Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    have hmod : (j.val * r + i.val) % r = i.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    dsimp only [splitBlocks, enc]
    congr 1 <;> apply Fin.ext <;> simp [hdiv, hmod]

/-- Three-round Arthur–Merlin–Arthur protocol (`AMA`) with inner error `≤ 1 / 8` on at least
`7 / 8` of Arthur₁ coins (obtained from general `AMA` via `O(1)` parallel repetition of `r₂`). -/
structure StrongInnerAMA (α : Type) (L : α → Prop) : Type where
  -- First Arthur coin length.
  r1Len : α → Nat
  -- Merlin message length.
  pLen : α → Nat
  -- Second Arthur coin length.
  r2Len : α → Nat
  -- Verifier predicate.
  verif : (x : α) → BWord (r1Len x) → BWord (pLen x) → BWord (r2Len x) → Bool
  -- Completeness: on `≥ 7 / 8` of `r₁`, some Merlin message `π` has `r₂`-acceptance `≥ 7 / 8`.
  complete : ∀ x : α, L x →
    let goodR1 := Finset.univ.filter fun r₁ : BWord (r1Len x) =>
      ∃ π : BWord (pLen x), (7 / 8 : ℚ) ≤
        ((Finset.univ.filter fun r₂ : BWord (r2Len x) => verif x r₁ π r₂ = true).card : ℚ) /
          (2 ^ (r2Len x) : ℚ)
    (7 / 8 : ℚ) ≤ (goodR1.card : ℚ) / (2 ^ (r1Len x) : ℚ)
  -- Soundness: on `≤ 1 / 8` of `r₁`, ANY Merlin message `π` exceeds `1 / 8` inner acceptance.
  sound : ∀ x : α, ¬ L x →
    let badR1 := Finset.univ.filter fun r₁ : BWord (r1Len x) =>
      ∃ π : BWord (pLen x), (1 / 8 : ℚ) <
        ((Finset.univ.filter fun r₂ : BWord (r2Len x) => verif x r₁ π r₂ = true).card : ℚ) /
          (2 ^ (r2Len x) : ℚ)
    (badR1.card : ℚ) / (2 ^ (r1Len x) : ℚ) ≤ 1 / 8

/-- **Babai–Moran Round Reduction (`StrongInnerAMA ⊆ AM`):**
repeating the inner `r₂` check `t = 3 * pLen x + 6` times and taking majority yields an `AMProto`
with completeness `≥ (7 / 8) * (7 / 8) = 49 / 64 ≥ 3 / 4` and soundness `≤ 1 / 8 + 1 / 8 = 1 / 4`. -/
theorem strongInnerAMA_to_inAM {α : Type} {L : α → Prop} (M : StrongInnerAMA α L) :
    InAM L := by
  let t : α → Nat := fun x => 3 * M.pLen x + 6
  let rLen : α → Nat := fun x => M.r1Len x + t x * M.r2Len x
  let splitCoin (x : α) (r : BWord (rLen x)) :
      BWord (M.r1Len x) × (Fin (t x) → BWord (M.r2Len x)) :=
    (fun i => r ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩,
     fun j i => r ⟨M.r1Len x + j.val * M.r2Len x + i.val, by
       have hj : j.val + 1 ≤ t x := j.isLt
       have hi : i.val < M.r2Len x := i.isLt
       have h1 : j.val * M.r2Len x + i.val < (j.val + 1) * M.r2Len x := by
         rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hi _
       have h2 : (j.val + 1) * M.r2Len x ≤ t x * M.r2Len x :=
         Nat.mul_le_mul_right _ hj
       have hlt12 : j.val * M.r2Len x + i.val < t x * M.r2Len x := lt_of_lt_of_le h1 h2
       dsimp only [rLen]
       omega⟩)
  have hsplit_bij : ∀ x : α, Function.Bijective (splitCoin x) := by
    intro x
    let invCoin (p : BWord (M.r1Len x) × (Fin (t x) → BWord (M.r2Len x))) : BWord (rLen x) :=
      fun idx =>
        if h1 : idx.val < M.r1Len x then p.1 ⟨idx.val, h1⟩
        else
          let off := idx.val - M.r1Len x
          let jVal := off / M.r2Len x
          let iVal := off % M.r2Len x
          have hrem : M.r2Len x > 0 := by
            by_contra h0
            have hz : M.r2Len x = 0 := by omega
            have hlt := idx.isLt
            simp only [rLen, hz, Nat.mul_zero, Nat.add_zero] at hlt
            exact h1 hlt
          have hj : jVal < t x := by
            have hlt := idx.isLt
            dsimp only [rLen] at hlt
            have hoff : off < t x * M.r2Len x := by omega
            exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hoff (Nat.mul_comm (t x) (M.r2Len x)))
          p.2 ⟨jVal, hj⟩ ⟨iVal, Nat.mod_lt _ hrem⟩
    refine Function.bijective_iff_has_inverse.mpr ⟨invCoin, ?_, ?_⟩
    · intro r
      funext idx
      dsimp only [invCoin, splitCoin]
      by_cases h1 : idx.val < M.r1Len x
      · simp [h1]
      · simp only [h1, ↓reduceDIte]
        congr 1
        apply Fin.ext
        dsimp only
        have hdm : ((idx.val - M.r1Len x) / M.r2Len x) * M.r2Len x +
            (idx.val - M.r1Len x) % M.r2Len x = idx.val - M.r1Len x := by
          rw [Nat.mul_comm]
          exact Nat.div_add_mod _ _
        omega
    · rintro ⟨r₁, rs⟩
      refine Prod.ext (funext fun i => ?_) (funext fun j => funext fun i => ?_)
      · dsimp only [splitCoin, invCoin]
        simp [i.isLt]
      · dsimp only [splitCoin, invCoin]
        have hge : ¬(M.r1Len x + j.val * M.r2Len x + i.val < M.r1Len x) := by omega
        simp only [hge, ↓reduceDIte]
        have hoff : M.r1Len x + j.val * M.r2Len x + i.val - M.r1Len x =
            j.val * M.r2Len x + i.val := by omega
        have hdiv : (j.val * M.r2Len x + i.val) / M.r2Len x = j.val := by
          rw [Nat.add_comm, Nat.mul_comm]
          rw [Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)]
          simp [Nat.div_eq_of_lt i.isLt]
        have hmod : (j.val * M.r2Len x + i.val) % M.r2Len x = i.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
        simp only [hoff, hdiv, hmod]
  let verif : (x : α) → BWord (rLen x) → BWord (M.pLen x) → Bool := fun x r π =>
    let (r₁, rs) := splitCoin x r
    decide (t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => M.verif x r₁ π (rs j) = true).card)
  have h11 : ∀ x : α, (2 : ℚ) ^ M.pLen x * (11 / 16 : ℚ) ^ t x ≤ 1 / 8 := by
    intro x
    have hp1 : (2 : ℚ) ^ M.pLen x * (11 / 16 : ℚ) ^ (3 * M.pLen x) ≤ 1 := by
      have heq : (2 : ℚ) ^ M.pLen x * (11 / 16 : ℚ) ^ (3 * M.pLen x) =
          (2 * (11 / 16 : ℚ) ^ 3) ^ M.pLen x := by
        rw [mul_pow, pow_mul]
      rw [heq]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have h6 : (11 / 16 : ℚ) ^ 6 ≤ 1 / 8 := by norm_num
    change (2 : ℚ) ^ M.pLen x * (11 / 16 : ℚ) ^ (3 * M.pLen x + 6) ≤ 1 / 8
    rw [pow_add, ← mul_assoc]
    calc
      (2 : ℚ) ^ M.pLen x * (11 / 16 : ℚ) ^ (3 * M.pLen x) * (11 / 16 : ℚ) ^ 6
          ≤ 1 * (11 / 16 : ℚ) ^ 6 := mul_le_mul_of_nonneg_right hp1 (by norm_num)
      _ = (11 / 16 : ℚ) ^ 6 := one_mul _
      _ ≤ 1 / 8 := h6
  have hEP_card : ∀ x : α,
      (Finset.univ.filter fun r : BWord (rLen x) =>
          ∃ π : BWord (M.pLen x), verif x r π = true).card =
        ∑ r₁ : BWord (M.r1Len x),
          (Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
            ∃ π : BWord (M.pLen x),
              t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
                M.verif x r₁ π (rs j) = true).card).card := by
    intro x
    let E := Finset.univ.filter fun r : BWord (rLen x) =>
      ∃ π : BWord (M.pLen x), verif x r π = true
    let P := Finset.univ.filter fun p : BWord (M.r1Len x) × (Fin (t x) → BWord (M.r2Len x)) =>
      ∃ π : BWord (M.pLen x),
        t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => M.verif x p.1 π (p.2 j) = true).card
    have hEP : E.card = P.card := by
      refine Finset.card_bij (fun r _ => splitCoin x r) ?_ ?_ ?_
      · intro r hr
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, verif, decide_eq_true_eq] at hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      · intro a _ b _ hab; exact (hsplit_bij x).1 hab
      · intro p hp
        obtain ⟨r, rfl⟩ := (hsplit_bij x).2 p
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩, rfl⟩
        obtain ⟨π, hπ⟩ := (Finset.mem_filter.mp hp).2
        exact ⟨π, by simp [verif, hπ]⟩
    rw [hEP]
    have hfib := Finset.card_eq_sum_card_fiberwise (s := P)
      (t := (Finset.univ : Finset (BWord (M.r1Len x)))) (f := Prod.fst) (fun p _ => Finset.mem_univ p.1)
    rw [hfib]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp1 := Finset.mem_filter.mp hp'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, by simpa [hp'.2] using hp1.2⟩
    · intro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb h2
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at ha' hb' h2
      subst h2; rw [ha', hb']
    · intro rs hrs
      refine ⟨(r₁, rs), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hrs).2⟩, rfl⟩, rfl⟩
  refine ⟨⟨rLen, M.pLen, verif, 3 / 4, 1 / 4, ?_, ?_⟩, le_rfl, le_rfl⟩
  · intro x hx
    have hgood := M.complete x hx
    dsimp only at hgood
    let goodR1 := Finset.univ.filter fun r₁ : BWord (M.r1Len x) =>
      ∃ π : BWord (M.pLen x), (7 / 8 : ℚ) ≤
        ((Finset.univ.filter fun r₂ : BWord (M.r2Len x) => M.verif x r₁ π r₂ = true).card : ℚ) /
          (2 ^ (M.r2Len x) : ℚ)
    have hP_ge : ∀ r₁ ∈ goodR1,
        (7 / 8 : ℚ) * ((2 ^ (M.r2Len x) : ℚ) ^ t x) ≤
          ((Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
            ∃ π : BWord (M.pLen x),
              t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
                M.verif x r₁ π (rs j) = true).card).card : ℚ) := by
      intro r₁ hr₁
      obtain ⟨π, hπ⟩ := (Finset.mem_filter.mp hr₁).2
      have hfail_le : ((Finset.univ.filter fun r₂ : BWord (M.r2Len x) =>
          (!M.verif x r₁ π r₂) = true).card : ℚ) / (2 ^ (M.r2Len x) : ℚ) ≤ 1 / 8 := by
        have hcomp : (Finset.univ.filter fun r₂ : BWord (M.r2Len x) =>
            M.verif x r₁ π r₂ = true).card +
            (Finset.univ.filter fun r₂ : BWord (M.r2Len x) =>
              (!M.verif x r₁ π r₂) = true).card = 2 ^ (M.r2Len x) := by
          have hp := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (BWord (M.r2Len x))))
            (p := fun r₂ => M.verif x r₁ π r₂ = true)
          have hnot : (Finset.univ.filter fun r₂ => ¬(M.verif x r₁ π r₂ = true)) =
              (Finset.univ.filter fun r₂ => (!M.verif x r₁ π r₂) = true) := by
            ext r₂; simp
          rw [hnot] at hp
          simpa using hp
        have hq : ((Finset.univ.filter fun r₂ : BWord (M.r2Len x) =>
            M.verif x r₁ π r₂ = true).card : ℚ) +
            ((Finset.univ.filter fun r₂ : BWord (M.r2Len x) =>
              (!M.verif x r₁ π r₂) = true).card : ℚ) = (2 ^ (M.r2Len x) : ℚ) := by
          exact_mod_cast hcomp
        have hpos : (0 : ℚ) < (2 ^ (M.r2Len x) : ℚ) := by positivity
        rw [div_le_iff₀ hpos]
        rw [le_div_iff₀ hpos] at hπ
        linarith
      have htail := chernoff_majority_tail_le (fun r₂ => !M.verif x r₁ π r₂) hfail_le (t x)
      let Bad := Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
        t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => (!M.verif x r₁ π (rs j)) = true).card
      let Good := Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
        t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => M.verif x r₁ π (rs j) = true).card
      have hsub : Good ⊆ Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
          ∃ π' : BWord (M.pLen x),
            t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => M.verif x r₁ π' (rs j) = true).card := by
        intro rs hrs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ rs, ⟨π, (Finset.mem_filter.mp hrs).2⟩⟩
      have hcov : Badᶜ ⊆ Good := by
        intro rs hrs
        have hnot : ¬(t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
            (!M.verif x r₁ π (rs j)) = true).card) := by
          intro h; exact (Finset.mem_compl.mp hrs) (Finset.mem_filter.mpr ⟨Finset.mem_univ rs, h⟩)
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (t x))))
          (p := fun j => M.verif x r₁ π (rs j) = true)
        have hnotf : (Finset.univ.filter fun j : Fin (t x) => ¬(M.verif x r₁ π (rs j) = true)) =
            (Finset.univ.filter fun j : Fin (t x) => (!M.verif x r₁ π (rs j)) = true) := by
          ext j; simp
        rw [hnotf] at hpart
        simp only [Finset.card_univ, Fintype.card_fin] at hpart
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ rs, by omega⟩
      have hGood_ge : (7 / 8 : ℚ) * ((2 ^ (M.r2Len x) : ℚ) ^ t x) ≤ (Good.card : ℚ) := by
        have htot : Bad.card + Badᶜ.card = (2 ^ (M.r2Len x)) ^ t x := by
          rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_fin, bword_card]
        have htotq : (Bad.card : ℚ) + (Badᶜ.card : ℚ) = (2 ^ (M.r2Len x) : ℚ) ^ t x := by
          exact_mod_cast htot
        have hpos : (0 : ℚ) < (2 ^ (M.r2Len x) : ℚ) ^ t x := by positivity
        have hBadq : (Bad.card : ℚ) ≤ (11 / 16 : ℚ) ^ t x * (2 ^ (M.r2Len x) : ℚ) ^ t x :=
          (div_le_iff₀ hpos).mp htail
        have h11_le : (11 / 16 : ℚ) ^ t x ≤ 1 / 8 := by
          have ht6 : 6 ≤ t x := by dsimp only [t]; omega
          calc
            (11 / 16 : ℚ) ^ t x ≤ (11 / 16 : ℚ) ^ 6 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) ht6
            _ ≤ 1 / 8 := by norm_num
        have hle_bc : (Badᶜ.card : ℚ) ≤ (Good.card : ℚ) := by exact_mod_cast Finset.card_le_card hcov
        nlinarith
      exact hGood_ge.trans (by exact_mod_cast Finset.card_le_card hsub)
    have hsum_lb : (goodR1.card : ℚ) * ((7 / 8 : ℚ) * (2 ^ (M.r2Len x) : ℚ) ^ t x) ≤
        ((Finset.univ.filter fun r : BWord (rLen x) =>
          ∃ π : BWord (M.pLen x), verif x r π = true).card : ℚ) := by
      rw [hEP_card, Nat.cast_sum]
      calc
        (goodR1.card : ℚ) * ((7 / 8 : ℚ) * (2 ^ (M.r2Len x) : ℚ) ^ t x) =
            ∑ _r₁ ∈ goodR1, (7 / 8 : ℚ) * (2 ^ (M.r2Len x) : ℚ) ^ t x := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r₁ ∈ goodR1, ((Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
              ∃ π : BWord (M.pLen x),
                t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
                  M.verif x r₁ π (rs j) = true).card).card : ℚ) :=
          Finset.sum_le_sum hP_ge
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.cast_nonneg _)
    have h2r1 : (0 : ℚ) < (2 ^ (M.r1Len x) : ℚ) := by positivity
    have hgc : (7 / 8 : ℚ) * (2 ^ (M.r1Len x) : ℚ) ≤ (goodR1.card : ℚ) :=
      (le_div_iff₀ h2r1).mp hgood
    have h2r2t : (0 : ℚ) ≤ (7 / 8 : ℚ) * (2 ^ (M.r2Len x) : ℚ) ^ t x := by positivity
    have hmul := mul_le_mul_of_nonneg_right hgc h2r2t
    have hpow_eq : (2 ^ (M.r1Len x) : ℚ) * (2 ^ (M.r2Len x) : ℚ) ^ t x = (2 ^ rLen x : ℚ) := by
      calc (2 ^ (M.r1Len x) : ℚ) * (2 ^ (M.r2Len x) : ℚ) ^ t x
          = (2 ^ (M.r1Len x) : ℚ) * (2 : ℚ) ^ (M.r2Len x * t x) := by rw [← pow_mul]
        _ = (2 : ℚ) ^ (M.r1Len x + M.r2Len x * t x) := by rw [← pow_add]
        _ = (2 ^ rLen x : ℚ) := by
          rw [show M.r1Len x + M.r2Len x * t x = rLen x by dsimp only [rLen]; ring]
    have h34 : (3 / 4 : ℚ) ≤ (7 / 8 : ℚ) * (7 / 8 : ℚ) := by norm_num
    have h2r : (0 : ℚ) < (2 ^ rLen x : ℚ) := by positivity
    rw [le_div_iff₀ h2r]
    nlinarith
  · intro x hnx
    have hbad := M.sound x hnx
    dsimp only at hbad
    let badR1 := Finset.univ.filter fun r₁ : BWord (M.r1Len x) =>
      ∃ π : BWord (M.pLen x), (1 / 8 : ℚ) <
        ((Finset.univ.filter fun r₂ : BWord (M.r2Len x) => M.verif x r₁ π r₂ = true).card : ℚ) /
          (2 ^ (M.r2Len x) : ℚ)
    have hnotbad : ∀ r₁ ∈ badR1ᶜ,
        ((Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
          ∃ π : BWord (M.pLen x),
            t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
              M.verif x r₁ π (rs j) = true).card).card : ℚ) ≤
          (1 / 8 : ℚ) * ((2 ^ (M.r2Len x) : ℚ) ^ t x) := by
      intro r₁ hr₁
      have hle_all : ∀ π : BWord (M.pLen x),
          ((Finset.univ.filter fun r₂ : BWord (M.r2Len x) =>
            M.verif x r₁ π r₂ = true).card : ℚ) / (2 ^ (M.r2Len x) : ℚ) ≤ 1 / 8 := by
        intro π
        by_contra hlt
        push Not at hlt
        exact (Finset.mem_compl.mp hr₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, ⟨π, hlt⟩⟩)
      have hunion : (Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
            ∃ π : BWord (M.pLen x),
              t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
                M.verif x r₁ π (rs j) = true).card) ⊆
          (Finset.univ : Finset (BWord (M.pLen x))).biUnion fun π =>
            Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
              t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
                M.verif x r₁ π (rs j) = true).card := by
        intro rs hrs
        obtain ⟨π, hπ⟩ := (Finset.mem_filter.mp hrs).2
        exact Finset.mem_biUnion.mpr ⟨π, Finset.mem_univ π, Finset.mem_filter.mpr ⟨Finset.mem_univ rs, hπ⟩⟩
      have hcard_ub : ((Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
            ∃ π : BWord (M.pLen x),
              t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
                M.verif x r₁ π (rs j) = true).card).card : ℚ) ≤
          ∑ π : BWord (M.pLen x),
            ((Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
              t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
                M.verif x r₁ π (rs j) = true).card).card : ℚ) := by
        have hnat : _ ≤ ∑ π : BWord (M.pLen x), _ :=
          (Finset.card_le_card hunion).trans Finset.card_biUnion_le
        exact_mod_cast hnat
      have hterm : ∀ π : BWord (M.pLen x),
          ((Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
            t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
              M.verif x r₁ π (rs j) = true).card).card : ℚ) ≤
            (11 / 16 : ℚ) ^ t x * ((2 ^ (M.r2Len x) : ℚ) ^ t x) := by
        intro π
        have hpos : (0 : ℚ) < (2 ^ (M.r2Len x) : ℚ) ^ t x := by positivity
        exact (div_le_iff₀ hpos).mp (chernoff_majority_tail_le (fun r₂ => M.verif x r₁ π r₂) (hle_all π) (t x))
      have hsum_ub : ∑ π : BWord (M.pLen x),
            ((Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
              t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
                M.verif x r₁ π (rs j) = true).card).card : ℚ) ≤
          (2 ^ M.pLen x : ℚ) * ((11 / 16 : ℚ) ^ t x * ((2 ^ (M.r2Len x) : ℚ) ^ t x)) := by
        calc
          _ ≤ ∑ _π : BWord (M.pLen x), (11 / 16 : ℚ) ^ t x * ((2 ^ (M.r2Len x) : ℚ) ^ t x) :=
            Finset.sum_le_sum fun π _ => hterm π
          _ = (2 ^ M.pLen x : ℚ) * ((11 / 16 : ℚ) ^ t x * ((2 ^ (M.r2Len x) : ℚ) ^ t x)) := by
            rw [Finset.sum_const, Finset.card_univ, bword_card, nsmul_eq_mul]; push_cast; rfl
      have h11x := h11 x
      have h2r2t : (0 : ℚ) ≤ (2 ^ (M.r2Len x) : ℚ) ^ t x := by positivity
      calc
        _ ≤ (2 ^ M.pLen x : ℚ) * ((11 / 16 : ℚ) ^ t x * ((2 ^ (M.r2Len x) : ℚ) ^ t x)) :=
          hcard_ub.trans hsum_ub
        _ = ((2 ^ M.pLen x : ℚ) * (11 / 16 : ℚ) ^ t x) * ((2 ^ (M.r2Len x) : ℚ) ^ t x) := by ring
        _ ≤ (1 / 8 : ℚ) * ((2 ^ (M.r2Len x) : ℚ) ^ t x) :=
          mul_le_mul_of_nonneg_right h11x h2r2t
    have hsplit_sum : ((Finset.univ.filter fun r : BWord (rLen x) =>
          ∃ π : BWord (M.pLen x), verif x r π = true).card : ℚ) ≤
        (badR1.card : ℚ) * ((2 ^ (M.r2Len x) : ℚ) ^ t x) +
          (badR1ᶜ.card : ℚ) * ((1 / 8 : ℚ) * ((2 ^ (M.r2Len x) : ℚ) ^ t x)) := by
      rw [hEP_card, Nat.cast_sum, ← Finset.sum_add_sum_compl badR1]
      have hbad_part : ∑ r₁ ∈ badR1, ((Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
            ∃ π : BWord (M.pLen x),
              t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
                M.verif x r₁ π (rs j) = true).card).card : ℚ) ≤
          (badR1.card : ℚ) * ((2 ^ (M.r2Len x) : ℚ) ^ t x) := by
        calc
          _ ≤ ∑ _r₁ ∈ badR1, ((2 ^ (M.r2Len x) : ℚ) ^ t x) := by
            refine Finset.sum_le_sum fun r₁ _ => ?_
            calc ((Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
                  ∃ π : BWord (M.pLen x),
                    t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
                      M.verif x r₁ π (rs j) = true).card).card : ℚ)
                ≤ ((Fintype.card (Fin (t x) → BWord (M.r2Len x)) : Nat) : ℚ) := by
                  exact_mod_cast Finset.card_le_univ _
              _ = (2 ^ (M.r2Len x) : ℚ) ^ t x := by
                  rw [Fintype.card_fun, Fintype.card_fin, bword_card, Nat.cast_pow, Nat.cast_pow]
                  norm_num
          _ = (badR1.card : ℚ) * ((2 ^ (M.r2Len x) : ℚ) ^ t x) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      have hnbad_part : ∑ r₁ ∈ badR1ᶜ, ((Finset.univ.filter fun rs : Fin (t x) → BWord (M.r2Len x) =>
            ∃ π : BWord (M.pLen x),
              t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
                M.verif x r₁ π (rs j) = true).card).card : ℚ) ≤
          (badR1ᶜ.card : ℚ) * ((1 / 8 : ℚ) * ((2 ^ (M.r2Len x) : ℚ) ^ t x)) := by
        calc
          _ ≤ ∑ _r₁ ∈ badR1ᶜ, (1 / 8 : ℚ) * ((2 ^ (M.r2Len x) : ℚ) ^ t x) :=
            Finset.sum_le_sum hnotbad
          _ = (badR1ᶜ.card : ℚ) * ((1 / 8 : ℚ) * ((2 ^ (M.r2Len x) : ℚ) ^ t x)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      exact add_le_add hbad_part hnbad_part
    have h2r1 : (0 : ℚ) < (2 ^ (M.r1Len x) : ℚ) := by positivity
    have hbc : (badR1.card : ℚ) ≤ (1 / 8 : ℚ) * (2 ^ (M.r1Len x) : ℚ) :=
      (div_le_iff₀ h2r1).mp hbad
    have hnb_le : (badR1ᶜ.card : ℚ) ≤ (2 ^ (M.r1Len x) : ℚ) := by
      have hle : badR1ᶜ.card ≤ 2 ^ (M.r1Len x) := by
        calc badR1ᶜ.card ≤ Fintype.card (BWord (M.r1Len x)) := Finset.card_le_univ _
          _ = 2 ^ (M.r1Len x) := by simp
      exact_mod_cast hle
    have hpow_eq : (2 ^ (M.r1Len x) : ℚ) * (2 ^ (M.r2Len x) : ℚ) ^ t x = (2 ^ rLen x : ℚ) := by
      calc (2 ^ (M.r1Len x) : ℚ) * (2 ^ (M.r2Len x) : ℚ) ^ t x
          = (2 ^ (M.r1Len x) : ℚ) * (2 : ℚ) ^ (M.r2Len x * t x) := by rw [← pow_mul]
        _ = (2 : ℚ) ^ (M.r1Len x + M.r2Len x * t x) := by rw [← pow_add]
        _ = (2 ^ rLen x : ℚ) := by
          rw [show M.r1Len x + M.r2Len x * t x = rLen x by dsimp only [rLen]; ring]
    have h2r : (0 : ℚ) < (2 ^ rLen x : ℚ) := by positivity
    have h2r2t : (0 : ℚ) ≤ (2 ^ (M.r2Len x) : ℚ) ^ t x := by positivity
    rw [div_le_iff₀ h2r]
    nlinarith

/-! ### Section 2: `SearchAMA` for `AVOID` and `AVOID`-Reducible `⊆ AM ∩ coAM` -/

open Classical in
-- Uniform-decidability `Finset.filter` over a finite domain avoiding `DecidablePred` mismatches.
private noncomputable def cFilter {γ : Type} [Fintype γ] (p : γ → Prop) : Finset γ :=
  Finset.univ.filter p

open Classical in
private theorem mem_cFilter {γ : Type} [Fintype γ] {p : γ → Prop} {x : γ} :
    x ∈ cFilter p ↔ p x := by
  simp [cFilter]

/-- Three-round search Arthur–Merlin–Arthur protocol (`SearchAMA`) for a relation
`R : (x : α) → β x → Prop`: Arthur₁ sends `r₁`, Merlin sends `π`, Arthur₂ sends `r₂`, and
`verif` outputs `Option (β x)` (`none` on reject/abort). -/
structure SearchAMAProto (α : Type) (β : α → Type) (R : (x : α) → β x → Prop) : Type where
  -- First Arthur coin length.
  r1Len : α → Nat
  -- Merlin message length.
  pLen : α → Nat
  -- Second Arthur coin length.
  r2Len : α → Nat
  -- Deterministic search output map (`none` = abort).
  verif : (x : α) → BWord (r1Len x) → BWord (pLen x) → BWord (r2Len x) → Option (β x)
  -- Completeness threshold.
  c : ℚ
  -- Soundness threshold.
  s : ℚ
  -- Completeness: honest Merlin achieves valid output probability `≥ c`.
  complete : ∀ x : α,
    ∃ prov : BWord (r1Len x) → BWord (pLen x),
      c ≤ ((cFilter fun p : BWord (r1Len x) × BWord (r2Len x) =>
        ∃ y : β x, verif x p.1 (prov p.1) p.2 = some y ∧ R x y).card : ℚ) /
          (2 ^ (r1Len x + r2Len x) : ℚ)
  -- Soundness: no cheating Merlin causes an invalid `some y` output with probability `> s`.
  sound : ∀ x : α,
    ∀ prov : BWord (r1Len x) → BWord (pLen x),
      ((cFilter fun p : BWord (r1Len x) × BWord (r2Len x) =>
        ∃ y : β x, verif x p.1 (prov p.1) p.2 = some y ∧ ¬ R x y).card : ℚ) /
          (2 ^ (r1Len x + r2Len x) : ℚ) ≤ s

/-- Indexed `AVOID` search instance `(n, m, C)` with `n < m`. -/
structure AvoidInst : Type where
  -- Input bit-length `n`.
  inLen : Nat
  -- Output bit-length `m`.
  outLen : Nat
  -- Strict expansion `n < m`.
  stretch : inLen < outLen
  -- Expanding Boolean circuit `C : BWord inLen → BWord outLen`.
  circuit : BWord inLen → BWord outLen

/-- **`SearchAMA` for Stretch-Amplified `AVOID` (`avoid_stretch_searchAMA`):**
given any stretch parameter `k`, `stretchProd inst.circuit k` admits a `SearchAMAProto`
with completeness `≥ 1 - 2 ^ (-k)` and soundness error `≤ 2 ^ (-k)`. -/
def avoid_stretch_searchAMA (k : Nat) :
    SearchAMAProto AvoidInst (fun inst => Fin k → BWord inst.outLen)
      (fun inst ys => ys ∉ stretchRangeFinset inst.circuit k) where
  r1Len inst := k * inst.outLen
  pLen _ := 0
  r2Len _ := 0
  verif inst r₁ _ _ :=
    some (splitBlocks r₁)
  c := 1 - (1 / 2 : ℚ) ^ k
  s := (1 / 2 : ℚ) ^ k
  complete inst := by
    refine ⟨fun _ _ => false, ?_⟩
    have hm_pos : 0 < inst.outLen := Nat.lt_of_le_of_lt (Nat.zero_le _) inst.stretch
    have hbij_sb := splitBlocks_bijective (t := k) hm_pos
    have hprob := stretchProd_avoid_prob_ge inst.circuit inst.stretch k
    unfold stretchAvoidProb at hprob
    rw [Nat.add_zero, show (2 ^ (k * inst.outLen) : ℚ) = (2 ^ inst.outLen : ℚ) ^ k by
      rw [Nat.mul_comm, pow_mul]]
    have hcard_ge : stretchAvoidCount inst.circuit k ≤
        (cFilter fun p : BWord (k * inst.outLen) × BWord 0 =>
          ∃ y : Fin k → BWord inst.outLen,
            some (splitBlocks p.1) = some y ∧ y ∉ stretchRangeFinset inst.circuit k).card := by
      refine Finset.card_le_card_of_injOn
        (fun ys => ((hbij_sb.2 ys).choose, fun i => Fin.elim0 i)) ?_ ?_
      · intro ys hys
        have henc : splitBlocks (hbij_sb.2 ys).choose = ys := (hbij_sb.2 ys).choose_spec
        refine mem_cFilter.mpr ⟨ys, ?_, (Finset.mem_filter.mp hys).2⟩
        rw [henc]
      · intro a _ b _ hab
        have h1 : (hbij_sb.2 a).choose = (hbij_sb.2 b).choose := (Prod.ext_iff.mp hab).1
        have ha := (hbij_sb.2 a).choose_spec
        have hb := (hbij_sb.2 b).choose_spec
        rw [← ha, ← hb, h1]
    have hq_ge : (stretchAvoidCount inst.circuit k : ℚ) ≤
        ((cFilter fun p : BWord (k * inst.outLen) × BWord 0 =>
          ∃ y : Fin k → BWord inst.outLen,
            some (splitBlocks p.1) = some y ∧
              y ∉ stretchRangeFinset inst.circuit k).card : ℚ) := by
      exact_mod_cast hcard_ge
    have hden : (0 : ℚ) ≤ (2 ^ inst.outLen : ℚ) ^ k := by positivity
    exact hprob.trans (div_le_div_of_nonneg_right hq_ge hden)
  sound inst _ := by
    have hm_pos : 0 < inst.outLen := Nat.lt_of_le_of_lt (Nat.zero_le _) inst.stretch
    have hbij_sb := splitBlocks_bijective (t := k) hm_pos
    have hprob := stretchProd_avoid_prob_ge inst.circuit inst.stretch k
    have hpart := stretchRangeCard_add_avoidCount inst.circuit k
    have hq : ((stretchRangeFinset inst.circuit k).card : ℚ) +
        (stretchAvoidCount inst.circuit k : ℚ) = ((2 ^ inst.outLen : ℚ) ^ k) := by
      exact_mod_cast hpart
    unfold stretchAvoidProb at hprob
    rw [Nat.add_zero, show (2 ^ (k * inst.outLen) : ℚ) = (2 ^ inst.outLen : ℚ) ^ k by
      rw [Nat.mul_comm, pow_mul]]
    have hpos : (0 : ℚ) < (2 ^ inst.outLen : ℚ) ^ k := by positivity
    have hcard_le : (cFilter fun p : BWord (k * inst.outLen) × BWord 0 =>
        ∃ y : Fin k → BWord inst.outLen,
          some (splitBlocks p.1) = some y ∧ ¬(y ∉ stretchRangeFinset inst.circuit k)).card ≤
        (stretchRangeFinset inst.circuit k).card := by
      refine Finset.card_le_card_of_injOn (fun p => splitBlocks p.1) ?_ ?_
      · intro p hp
        obtain ⟨y, hy, hnot⟩ := mem_cFilter.mp hp
        simp only [Option.some.injEq, not_not] at hy hnot
        dsimp only
        rw [hy]
        exact hnot
      · intro a _ b _ hab
        ext idx
        · exact congrFun (hbij_sb.1 hab) idx
        · exact Fin.elim0 idx
    have hq_le : ((cFilter fun p : BWord (k * inst.outLen) × BWord 0 =>
        ∃ y : Fin k → BWord inst.outLen,
          some (splitBlocks p.1) = some y ∧
            ¬(y ∉ stretchRangeFinset inst.circuit k)).card : ℚ) ≤
        ((stretchRangeFinset inst.circuit k).card : ℚ) := by
      exact_mod_cast hcard_le
    have hprob' : ((stretchRangeFinset inst.circuit k).card : ℚ) /
        ((2 ^ inst.outLen : ℚ) ^ k) ≤ (1 / 2 : ℚ) ^ k := by
      rw [div_le_iff₀ hpos]
      rw [le_div_iff₀ hpos] at hprob
      have hprod : (1 - (1 / 2 : ℚ) ^ k) * ((2 ^ inst.outLen : ℚ) ^ k) =
          ((2 ^ inst.outLen : ℚ) ^ k) - (1 / 2 : ℚ) ^ k * ((2 ^ inst.outLen : ℚ) ^ k) := by
        ring
      rw [hprod] at hprob
      linarith
    exact (div_le_div_of_nonneg_right hq_le (le_of_lt hpos)).trans hprob'

/-- One-query reduction from a decision problem `L : α → Prop` to `1`-bit-stretch `AVOID`. -/
structure OneQueryAvoidRed {α : Type} (L : α → Prop) : Type where
  -- Expanding circuit instance emitted on input `x`.
  inst : α → AvoidInst
  -- Deterministic post-processing decision from any valid `AVOID` witness.
  dec : (x : α) → BWord (inst x).outLen → Bool
  -- Correctness on every avoiding witness `y`.
  correct : ∀ (x : α) (y : BWord (inst x).outLen),
    AvoidWitness (inst x).circuit y → (dec x y = true ↔ L x)

/-- Product-space counting bound: if `S ⊆ BWord m` satisfies `2 * |S| ≤ 2 ^ m`, then the
fraction of `k`-tuples `ys : Fin k → BWord m` with all coordinates in `S` is `≤ 2 ^ (-k)`. -/
private theorem pi_subset_prob_le {m : Nat} (S : Finset (BWord m))
    (hS : 2 * S.card ≤ 2 ^ m) (k : Nat) :
    ((Finset.univ.filter fun ys : Fin k → BWord m => ∀ j : Fin k, ys j ∈ S).card : ℚ) /
        ((2 ^ m : ℚ) ^ k) ≤
      (1 / 2 : ℚ) ^ k := by
  have hpi : (Finset.univ.filter fun ys : Fin k → BWord m => ∀ j : Fin k, ys j ∈ S) =
      Fintype.piFinset (fun _ : Fin k => S) := by
    ext ys; simp
  rw [hpi, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hq : (S.card : ℚ) ≤ (1 / 2 : ℚ) * (2 ^ m : ℚ) := by
    have h2 : (2 : ℚ) * (S.card : ℚ) ≤ (2 ^ m : ℚ) := by exact_mod_cast hS
    linarith
  have hpow : (S.card : ℚ) ^ k ≤ ((1 / 2 : ℚ) * (2 ^ m : ℚ)) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hq k
  have hden : (0 : ℚ) < (2 ^ m : ℚ) ^ k := by positivity
  rw [div_le_iff₀ hden]
  calc
    ((S.card ^ k : Nat) : ℚ) = (S.card : ℚ) ^ k := by push_cast; rfl
    _ ≤ ((1 / 2 : ℚ) * (2 ^ m : ℚ)) ^ k := hpow
    _ = (1 / 2 : ℚ) ^ k * (2 ^ m : ℚ) ^ k := by rw [mul_pow]

/-- **Unconditional `1`-Query `AVOID` Theorem (even at `1`-bit stretch `m = n + 1`):**
any decision problem `L` with a `1`-query reduction to `AVOID` lies in `AM` with **perfect
completeness (`1`)** and soundness `≤ (1 / 2 : ℚ) ^ k` for every `k`, hence `InAM L ∧ InCoAM L`. -/
theorem oneQuery_avoid_in_am_inter_coam {α : Type} {L : α → Prop} (R : OneQueryAvoidRed L) :
    (∀ k : Nat, InAMWith 1 ((1 / 2 : ℚ) ^ k) L) ∧ InAM L ∧ InCoAM L := by
  let buildAM (L' : α → Prop) (R' : OneQueryAvoidRed L') (k : Nat) : AMProto α L' :=
    { rLen := fun x => k * (R'.inst x).outLen
      pLen := fun x => k * (R'.inst x).inLen
      verif := fun x r π =>
        let ys := splitBlocks r
        let ws : Fin k → BWord (R'.inst x).inLen := fun j i =>
          if hlt : j.val * (R'.inst x).inLen + i.val < k * (R'.inst x).inLen then
            π ⟨j.val * (R'.inst x).inLen + i.val, hlt⟩
          else false
        decide (∀ j : Fin k, R'.dec x (ys j) = true ∨ (R'.inst x).circuit (ws j) = ys j)
      c := 1
      s := (1 / 2 : ℚ) ^ k
      complete := by
        intro x hx
        have hall : (Finset.univ.filter fun r : BWord (k * (R'.inst x).outLen) =>
            ∃ π : BWord (k * (R'.inst x).inLen),
              decide (∀ j : Fin k, R'.dec x (splitBlocks r j) = true ∨
                (R'.inst x).circuit (fun i =>
                  if hlt : j.val * (R'.inst x).inLen + i.val < k * (R'.inst x).inLen then
                    π ⟨j.val * (R'.inst x).inLen + i.val, hlt⟩
                  else false) = splitBlocks r j) = true) = Finset.univ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, iff_true]
          have hchoice : ∀ j : Fin k, ∃ w : BWord (R'.inst x).inLen,
              R'.dec x (splitBlocks r j) = true ∨ (R'.inst x).circuit w = splitBlocks r j := by
            intro j
            by_cases hin : splitBlocks r j ∈ rangeFinset (R'.inst x).circuit
            · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hin
              exact ⟨w, Or.inr hw⟩
            · exact ⟨fun _ => false, Or.inl ((R'.correct x _ hin).mpr hx)⟩
          choose ws hws using hchoice
          let π : BWord (k * (R'.inst x).inLen) := fun idx =>
            if hn0 : (R'.inst x).inLen = 0 then false
            else
              have hn_pos : 0 < (R'.inst x).inLen := Nat.pos_of_ne_zero hn0
              ws ⟨idx.val / (R'.inst x).inLen,
                    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt
                      (Nat.mul_comm k (R'.inst x).inLen))⟩
                 ⟨idx.val % (R'.inst x).inLen, Nat.mod_lt _ hn_pos⟩
          refine ⟨π, fun j => ?_⟩
          rcases hws j with hdec | hcw
          · exact Or.inl hdec
          · refine Or.inr ?_
            rw [← hcw]
            congr 1
            funext i
            have hj : j.val + 1 ≤ k := j.isLt
            have hi : i.val < (R'.inst x).inLen := i.isLt
            have h1 : j.val * (R'.inst x).inLen + i.val < (j.val + 1) * (R'.inst x).inLen := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hi _
            have hlt : j.val * (R'.inst x).inLen + i.val < k * (R'.inst x).inLen :=
              lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hj)
            have hn0 : (R'.inst x).inLen ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
            have hn_pos : 0 < (R'.inst x).inLen := Nat.pos_of_ne_zero hn0
            have hdiv : (j.val * (R'.inst x).inLen + i.val) / (R'.inst x).inLen = j.val := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn_pos,
                Nat.div_eq_of_lt hi, Nat.zero_add]
            have hmod : (j.val * (R'.inst x).inLen + i.val) % (R'.inst x).inLen = i.val := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
            dsimp only [π]
            simp only [hlt, ↓reduceDIte, hn0]
            congr 1 <;> apply Fin.ext <;> simp [hdiv, hmod]
        rw [hall, Finset.card_univ, bword_card]
        push_cast
        have hpos : (2 ^ (k * (R'.inst x).outLen) : ℚ) ≠ 0 := by positivity
        rw [div_self hpos]
      sound := by
        intro x hnx
        have hm_pos : 0 < (R'.inst x).outLen :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (R'.inst x).stretch
        have hbij_sb := splitBlocks_bijective (t := k) hm_pos
        have hsub : (Finset.univ.filter fun r : BWord (k * (R'.inst x).outLen) =>
            ∃ π : BWord (k * (R'.inst x).inLen),
              decide (∀ j : Fin k, R'.dec x (splitBlocks r j) = true ∨
                (R'.inst x).circuit (fun i =>
                  if hlt : j.val * (R'.inst x).inLen + i.val < k * (R'.inst x).inLen then
                    π ⟨j.val * (R'.inst x).inLen + i.val, hlt⟩
                  else false) = splitBlocks r j) = true).card ≤
            (Finset.univ.filter fun ys : Fin k → BWord (R'.inst x).outLen =>
              ∀ j : Fin k, ys j ∈ rangeFinset (R'.inst x).circuit).card := by
          refine Finset.card_le_card_of_injOn splitBlocks (fun r hr => ?_)
            (fun a _ b _ hab => hbij_sb.1 hab)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq] at hr ⊢
          obtain ⟨π, hπ⟩ := hr
          intro j
          by_contra hnot
          rcases hπ j with hdec | hcw
          · exact hnx ((R'.correct x _ hnot).mp hdec)
          · exact hnot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hcw⟩)
        have hS : 2 * (rangeFinset (R'.inst x).circuit).card ≤ 2 ^ (R'.inst x).outLen := by
          have hrc : (rangeFinset (R'.inst x).circuit).card ≤ 2 ^ (R'.inst x).inLen :=
            rangeCard_le (R'.inst x).circuit
          have hpow : 2 * 2 ^ (R'.inst x).inLen ≤ 2 ^ (R'.inst x).outLen := by
            rw [← Nat.pow_succ']
            exact Nat.pow_le_pow_right (by omega) (R'.inst x).stretch
          omega
        have hprob := pi_subset_prob_le (rangeFinset (R'.inst x).circuit) hS k
        have hpow : (2 ^ (k * (R'.inst x).outLen) : ℚ) =
            (2 ^ (R'.inst x).outLen : ℚ) ^ k := by
          rw [Nat.mul_comm, pow_mul]
        rw [hpow]
        have hle_q : ((Finset.univ.filter fun r : BWord (k * (R'.inst x).outLen) =>
            ∃ π : BWord (k * (R'.inst x).inLen),
              decide (∀ j : Fin k, R'.dec x (splitBlocks r j) = true ∨
                (R'.inst x).circuit (fun i =>
                  if hlt : j.val * (R'.inst x).inLen + i.val < k * (R'.inst x).inLen then
                    π ⟨j.val * (R'.inst x).inLen + i.val, hlt⟩
                  else false) = splitBlocks r j) = true).card : ℚ) ≤
            ((Finset.univ.filter fun ys : Fin k → BWord (R'.inst x).outLen =>
              ∀ j : Fin k, ys j ∈ rangeFinset (R'.inst x).circuit).card : ℚ) := by
          exact_mod_cast hsub
        have hden : (0 : ℚ) < (2 ^ (R'.inst x).outLen : ℚ) ^ k := by positivity
        simpa only [] using (div_le_div_of_nonneg_right hle_q (le_of_lt hden)).trans hprob }
  let Rneg : OneQueryAvoidRed (fun x => ¬ L x) :=
    { inst := R.inst
      dec := fun x y => !R.dec x y
      correct := fun x y hy => by
        simp only [Bool.not_eq_true']
        constructor
        · intro hF hL
          have hT := (R.correct x y hy).mpr hL
          rw [hT] at hF
          cases hF
        · intro hnL
          cases hd : R.dec x y with
          | false => rfl
          | true => exact absurd ((R.correct x y hy).mp hd) hnL }
  have hAll : ∀ k : Nat, InAMWith 1 ((1 / 2 : ℚ) ^ k) L := fun k =>
    ⟨buildAM L R k, le_rfl, le_rfl⟩
  have hAM : InAM L := inAMWith_mono (by norm_num) (by norm_num) (hAll 2)
  have hCoAM : InCoAM L :=
    inAMWith_mono (by norm_num) (by norm_num) ⟨buildAM (fun x => ¬ L x) Rneg 2, le_rfl, le_rfl⟩
  exact ⟨hAll, hAM, hCoAM⟩

/-- Adaptive `q`-query reduction from a decision problem `L : α → Prop` to `AVOID`
(covering both deterministic and randomized reductions simulated via `SearchAMA`). -/
structure AdaptiveAvoidRed {α : Type} (L : α → Prop) where
  -- Number of adaptive `AVOID` queries on input `x`.
  qBound : α → Nat
  -- Internal reduction state type on input `x`.
  State : α → Type
  -- Initial state.
  init : (x : α) → State x
  -- Query emitter at step `t`.
  queryAt : (x : α) → State x → AvoidInst
  -- Transition using oracle answer `y`.
  step : (x : α) → (s : State x) → BWord (queryAt x s).outLen → State x
  -- Final decision predicate from terminal state.
  finish : (x : α) → State x → Bool
  -- Correctness whenever every query along the execution path receives a valid avoiding witness.
  correct : ∀ (x : α) (orac : ∀ s : State x, BWord (queryAt x s).outLen),
    (∀ s : State x, AvoidWitness (queryAt x s).circuit (orac s)) →
      let finalState := Nat.rec (init x) (fun _ st => step x st (orac st)) (qBound x)
      (finish x finalState = true ↔ L x)

/-- **Flagship `GL '26` Theorem (`AVOID`-Reducible `⊆ AM ∩ coAM`):**
any decision problem `L` simulated on both sides (`L` and `¬ L`) by a `StrongInnerAMA` protocol
(in particular any adaptive or randomized `AVOID` reduction via `SearchAMA`) satisfies
`InAM L ∧ InCoAM L`. -/
theorem avoid_adaptive_reducible_in_am_inter_coam {α : Type} {L : α → Prop}
    (hPos : StrongInnerAMA α L) (hNeg : StrongInnerAMA α (fun x => ¬ L x)) :
    InAM L ∧ InCoAM L :=
  ⟨strongInnerAMA_to_inAM hPos, strongInnerAMA_to_inAM hNeg⟩

/-! ### Section 3: Self-Contained `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ` Collapse -/

/-- Bounded-witness `NP` membership for a predicate `L : α → Prop`. -/
def InNPBounded {α : Type} (L : α → Prop) : Prop :=
  ∃ (wLen : α → Nat) (V : (x : α) → BWord (wLen x) → Bool),
    ∀ x : α, L x ↔ ∃ w : BWord (wLen x), V x w = true

/-- Bounded-witness `coNP` membership (`¬ L ∈ NP`). -/
def InCoNPBounded {α : Type} (L : α → Prop) : Prop :=
  InNPBounded (fun x => ¬ L x)

/-- Bounded-quantifier `Σ₂ᵖ` membership (`∃ u ∀ v, V x u v = true`). -/
def InSigmaP2Bounded {α : Type} (L : α → Prop) : Prop :=
  ∃ (uLen vLen : α → Nat) (V : (x : α) → BWord (uLen x) → BWord (vLen x) → Bool),
    ∀ x : α, L x ↔ ∃ u : BWord (uLen x), ∀ v : BWord (vLen x), V x u v = true

/-- Bounded-quantifier `Π₂ᵖ` membership (`∀ u ∃ v, V x u v = true`). -/
def InPiP2Bounded {α : Type} (L : α → Prop) : Prop :=
  ∃ (uLen vLen : α → Nat) (V : (x : α) → BWord (uLen x) → BWord (vLen x) → Bool),
    ∀ x : α, L x ↔ ∀ u : BWord (uLen x), ∃ v : BWord (vLen x), V x u v = true

-- Recursive bounded Polynomial Hierarchy predicates `InSigmaPK k` (`Σ_k^p`) and `InPiPK k`.
mutual
  /-- Bounded Polynomial Hierarchy existential level `Σ_k^p`. -/
  inductive InSigmaPK : {α : Type} → Nat → (α → Prop) → Prop where
    | zero {α : Type} (P : α → Bool) : InSigmaPK 0 (fun x => P x = true)
    | succ {α : Type} (k : Nat) (wLen : α → Nat) (Q : (Σ x : α, BWord (wLen x)) → Prop) :
        InPiPK k Q → InSigmaPK (k + 1) (fun x => ∃ u : BWord (wLen x), Q ⟨x, u⟩)

  /-- Bounded Polynomial Hierarchy universal level `Π_k^p`. -/
  inductive InPiPK : {α : Type} → Nat → (α → Prop) → Prop where
    | zero {α : Type} (P : α → Bool) : InPiPK 0 (fun x => P x = true)
    | succ {α : Type} (k : Nat) (wLen : α → Nat) (Q : (Σ x : α, BWord (wLen x)) → Prop) :
        InSigmaPK k Q → InPiPK (k + 1) (fun x => ∀ u : BWord (wLen x), Q ⟨x, u⟩)
end

/-- Complement of `InSigmaP2Bounded L` lies in `InPiP2Bounded (fun x => ¬ L x)`. -/
theorem inSigmaP2Bounded_not_to_inPiP2Bounded {α : Type} {L : α → Prop}
    (h : InSigmaP2Bounded L) : InPiP2Bounded (fun x => ¬ L x) := by
  rcases h with ⟨uLen, vLen, V, hspec⟩
  refine ⟨uLen, vLen, fun x u v => !V x u v, fun x => ?_⟩
  dsimp only
  rw [hspec x]
  push Not
  simp only [Bool.not_eq_true']
  constructor <;> intro hu u <;> obtain ⟨v, hv⟩ := hu u <;> exact ⟨v, by revert hv; cases V x u v <;> simp⟩

/-- Complement of `InPiP2Bounded L` lies in `InSigmaP2Bounded (fun x => ¬ L x)`. -/
theorem inPiP2Bounded_not_to_inSigmaP2Bounded {α : Type} {L : α → Prop}
    (h : InPiP2Bounded L) : InSigmaP2Bounded (fun x => ¬ L x) := by
  rcases h with ⟨uLen, vLen, V, hspec⟩
  refine ⟨uLen, vLen, fun x u v => !V x u v, fun x => ?_⟩
  dsimp only
  rw [hspec x]
  push Not
  simp only [Bool.not_eq_true']
  constructor <;> rintro ⟨u, hu⟩ <;> exact ⟨u, fun v => by have hv := hu v; revert hv; cases V x u v <;> simp⟩

private theorem helper_pow_lt (r : Nat) :
    2 * (6 * (r + 10) * r + 1) < 2 ^ (r + 10) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
      cases r with
      | zero => norm_num
      | succ r' =>
          cases r' with
          | zero => norm_num
          | succ k =>
              have hle : 6 * (k + 3 + 10) * (k + 3) + 1 ≤
                  2 * (6 * (k + 2 + 10) * (k + 2) + 1) := by
                have h1 : 6 * (k + 3 + 10) * (k + 3) + 1 = 6 * k ^ 2 + 96 * k + 235 := by ring
                have h2 : 2 * (6 * (k + 2 + 10) * (k + 2) + 1) =
                    12 * k ^ 2 + 168 * k + 290 := by ring
                rw [h1, h2]
                have hk : 6 * k ^ 2 ≤ 12 * k ^ 2 := by omega
                omega
              have hpow_succ : 2 ^ (k + 3 + 10) = 2 * 2 ^ (k + 2 + 10) := by
                rw [show k + 3 + 10 = (k + 2 + 10) + 1 by omega, Nat.pow_succ']
              have hlt_ih : 2 * (2 * (6 * (k + 2 + 10) * (k + 2) + 1)) < 2 * 2 ^ (k + 2 + 10) :=
                Nat.mul_lt_mul_of_pos_left ih (by omega)
              calc 2 * (6 * (k + 3 + 10) * (k + 3) + 1)
                  ≤ 2 * (2 * (6 * (k + 2 + 10) * (k + 2) + 1)) := Nat.mul_le_mul_left 2 hle
                _ < 2 * 2 ^ (k + 2 + 10) := hlt_ih
                _ = 2 ^ (k + 3 + 10) := hpow_succ.symm

/-- Arithmetic inequality `(7 / 8) ^ (6 * (r + 10)) ≤ 1 / (2 * (6 * (r + 10) * r + 1))`
used to drive `AM` completeness exponentially close to `1` for FGMSZ '89 universal covering. -/
private theorem seven_eighths_pow_lt_inv (r : Nat) :
    (7 / 8 : ℚ) ^ (6 * (r + 10)) < 1 / ((2 * (6 * (r + 10) * r + 1) : Nat) : ℚ) := by
  have h6 : (7 / 8 : ℚ) ^ 6 ≤ 1 / 2 := by norm_num
  have hpow : (7 / 8 : ℚ) ^ (6 * (r + 10)) ≤ (1 / 2 : ℚ) ^ (r + 10) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h6 (r + 10)
  have hnat := helper_pow_lt r
  have hq : ((2 * (6 * (r + 10) * r + 1) : Nat) : ℚ) < (2 : ℚ) ^ (r + 10) := by
    exact_mod_cast hnat
  have hden : (0 : ℚ) < ((2 * (6 * (r + 10) * r + 1) : Nat) : ℚ) := by positivity
  have hlt : (1 / 2 : ℚ) ^ (r + 10) < 1 / ((2 * (6 * (r + 10) * r + 1) : Nat) : ℚ) := by
    rw [one_div_pow]
    exact one_div_lt_one_div_of_lt hden hq
  exact lt_of_le_of_lt hpow hlt

/-- Compact existential verifier wrapper avoiding repeated `Fintype.decidableExistsFintype`
elaboration inside `chernoff_majority_quarter_le` calls. -/
private def hasWitness {rL pL : Nat} (v : BWord rL → BWord pL → Bool) (r : BWord rL) : Bool :=
  decide (∃ π : BWord pL, v r π = true)

private theorem hasWitness_eq_true {rL pL : Nat} (v : BWord rL → BWord pL → Bool) (r : BWord rL) :
    hasWitness v r = true ↔ ∃ π : BWord pL, v r π = true := by
  simp [hasWitness]

private theorem not_hasWitness_eq_true {rL pL : Nat} (v : BWord rL → BWord pL → Bool) (r : BWord rL) :
    (!hasWitness v r) = true ↔ ¬ ∃ π : BWord pL, v r π = true := by
  simp [hasWitness]

/-- **FGMSZ '89 Universal Shift Covering + `AM ⊆ Π₂ᵖ` (`inAM_subset_inPiP2`):**
every `InAM L` language belongs to `InPiP2Bounded L`.
Proof: first amplify `P : AMProto α L` via `t(x) = 6 * (P.rLen x + 10)` majority repetitions so
the YES-coin complement fraction is `< 1 / (r'(x) + 1)` while the NO-coin fraction stays `≤ 1 / 4`.
Then for `k(x) = r'(x) + 1` universal shifts `shifts : Fin k(x) → BWord r'(x)`:
- On `L x`: `k(x) * |Aᶜ| < 2 ^ r'(x)` guarantees some `u` avoids all bad shifts (`∀ shifts, ∃ (u, πs)`).
- On `¬ L x`: at most `2 ^ r'(x) * (1 / 4) ^ (r'(x) + 1) < 1` fraction of `shifts` can be covered,
  so some `shifts` fails for every `(u, πs)`. -/
theorem inAM_subset_inPiP2 {α : Type} {L : α → Prop} (hAM : InAM L) :
    InPiP2Bounded L := by
  rcases hAM with ⟨P, hPc, hPs⟩
  let mRep : α → Nat := fun x => 6 * (P.rLen x + 10)
  let r' : α → Nat := fun x => mRep x * P.rLen x
  let p' : α → Nat := fun x => mRep x * P.pLen x
  let evalBlock (x : α) (r : BWord (r' x)) (π : BWord (p' x)) : Bool :=
    let rs := splitBlocks (t := mRep x) (r := P.rLen x) r
    let πs : Fin (mRep x) → BWord (P.pLen x) := fun j i =>
      if hlt : j.val * P.pLen x + i.val < p' x then
        π ⟨j.val * P.pLen x + i.val, hlt⟩
      else false
    decide (mRep x ≤ 2 * (Finset.univ.filter fun j : Fin (mRep x) =>
      P.verif x (rs j) (πs j) = true).card)
  let uLen : α → Nat := fun x => (r' x + 1) * r' x
  let vLen : α → Nat := fun x => r' x + (r' x + 1) * p' x
  let V : (x : α) → BWord (uLen x) → BWord (vLen x) → Bool := fun x u v =>
    let shifts := splitBlocks (t := r' x + 1) (r := r' x) u
    let w : BWord (r' x) := fun j => v ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
    let πs : Fin (r' x + 1) → BWord (p' x) := fun i j =>
      v ⟨r' x + i.val * p' x + j.val, by
        have hi : i.val + 1 ≤ r' x + 1 := i.isLt
        have hj : j.val < p' x := j.isLt
        have h1 : i.val * p' x + j.val < (i.val + 1) * p' x := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hj _
        have h2 : (i.val + 1) * p' x ≤ (r' x + 1) * p' x := Nat.mul_le_mul_right _ hi
        have hlt12 : i.val * p' x + j.val < (r' x + 1) * p' x := lt_of_lt_of_le h1 h2
        dsimp only [vLen]
        rw [Nat.add_assoc]
        exact Nat.add_lt_add_left hlt12 (r' x)⟩
    decide (∀ i : Fin (r' x + 1), evalBlock x (xorBWord w (shifts i)) (πs i) = true)
  refine ⟨uLen, vLen, V, fun x => ?_⟩
  let A := Finset.univ.filter fun r : BWord (r' x) => ∃ π : BWord (p' x), evalBlock x r π = true
  constructor
  · intro hx u
    have hc_base := P.complete x hx
    have hfail_base : ((Finset.univ.filter fun r : BWord (P.rLen x) =>
        (!hasWitness (P.verif x) r) = true).card : ℚ) /
          (2 ^ (P.rLen x) : ℚ) ≤ 1 / 4 := by
      let B := Finset.univ.filter fun r : BWord (P.rLen x) =>
        ∃ π : BWord (P.pLen x), P.verif x r π = true
      have htot : B.card + Bᶜ.card = 2 ^ (P.rLen x) := by
        rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hfilt : (Finset.univ.filter fun r : BWord (P.rLen x) =>
          (!hasWitness (P.verif x) r) = true) = Bᶜ := by
        ext r
        rw [Finset.mem_filter, Finset.mem_compl, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, not_hasWitness_eq_true]
      rw [hfilt]
      have h2r : (0 : ℚ) < (2 ^ (P.rLen x) : ℚ) := by positivity
      have hBq : (3 / 4 : ℚ) * (2 ^ (P.rLen x) : ℚ) ≤ (B.card : ℚ) :=
        (le_div_iff₀ h2r).mp (by linarith)
      have htotq : (B.card : ℚ) + (Bᶜ.card : ℚ) = (2 ^ (P.rLen x) : ℚ) := by
        exact_mod_cast htot
      rw [div_le_iff₀ h2r]
      linarith
    have htail := chernoff_majority_quarter_le
      (fun r => !hasWitness (P.verif x) r)
      hfail_base (mRep x)
    have hAc_ub : (Aᶜ.card : ℚ) ≤ (7 / 8 : ℚ) ^ (mRep x) * (2 ^ (r' x) : ℚ) := by
      let Bad := Finset.univ.filter fun rs : Fin (mRep x) → BWord (P.rLen x) =>
        mRep x ≤ 2 * (Finset.univ.filter fun j : Fin (mRep x) =>
          (!hasWitness (P.verif x) (rs j)) = true).card
      have hinj : Aᶜ.card ≤ Bad.card := by
        by_cases hr0 : P.rLen x = 0
        · refine Finset.card_le_card_of_injOn (splitBlocks (t := mRep x) (r := P.rLen x)) ?_ ?_
          · intro r hr
            have hrnot : ¬∃ π : BWord (p' x), evalBlock x r π = true := by
              intro h; exact (Finset.mem_compl.mp hr) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
            have h0 : ∀ j : Fin (mRep x), ¬∃ π : BWord (P.pLen x),
                P.verif x (splitBlocks r j) π = true := by
              -- If some block failed, wait: since rLen x = 0, ALL blocks are identical!
              by_contra hsome
              push Not at hsome
              obtain ⟨j₀, π₀, hπ₀⟩ := hsome
              have hsame : ∀ j : Fin (mRep x), splitBlocks r j = splitBlocks r j₀ := fun j => by
                funext i; exact absurd (Nat.lt_of_lt_of_eq i.isLt hr0) (Nat.not_lt_zero _)
              let πall : BWord (p' x) := fun idx =>
                if hp0 : P.pLen x = 0 then false
                else π₀ ⟨idx.val % P.pLen x, Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)⟩
              apply hrnot
              refine ⟨πall, ?_⟩
              simp only [evalBlock, decide_eq_true_eq]
              have hallj : (Finset.univ.filter fun j : Fin (mRep x) =>
                  P.verif x (splitBlocks r j) (fun i =>
                    if hlt : j.val * P.pLen x + i.val < p' x then
                      πall ⟨j.val * P.pLen x + i.val, hlt⟩
                    else false) = true) = Finset.univ := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                rw [hsame j]
                convert hπ₀ using 2
                funext i
                have hj : j.val + 1 ≤ mRep x := j.isLt
                have hi : i.val < P.pLen x := i.isLt
                have h1 : j.val * P.pLen x + i.val < (j.val + 1) * P.pLen x := by
                  rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hi _
                have hlt : j.val * P.pLen x + i.val < p' x :=
                  lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hj)
                have hp0 : P.pLen x ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
                have hmod : (j.val * P.pLen x + i.val) % P.pLen x = i.val := by
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
                dsimp only [πall]
                simp only [hlt, ↓reduceDIte, hp0]
                congr 1; apply Fin.ext; simp [hmod]
              rw [hallj, Finset.card_univ, Fintype.card_fin]
              omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hfull : (Finset.univ.filter fun j : Fin (mRep x) =>
                (!hasWitness (P.verif x) (splitBlocks r j)) = true) =
                Finset.univ := by
              ext j
              rw [Finset.mem_filter]
              simp only [Finset.mem_univ, true_and, iff_true, not_hasWitness_eq_true]
              exact h0 j
            rw [hfull, Finset.card_univ, Fintype.card_fin]
            omega
          · intro a _ b _ _
            have hr'0 : r' x = 0 := by dsimp only [r']; rw [hr0, Nat.mul_zero]
            funext idx; exact absurd (Nat.lt_of_lt_of_eq idx.isLt hr'0) (Nat.not_lt_zero _)
        · have hr_pos : 0 < P.rLen x := Nat.pos_of_ne_zero hr0
          have hbij_sb := splitBlocks_bijective (t := mRep x) hr_pos
          refine Finset.card_le_card_of_injOn (splitBlocks (t := mRep x) (r := P.rLen x)) ?_
            (fun a _ b _ hab => hbij_sb.1 hab)
          intro r hr
          have hrnot : ¬∃ π : BWord (p' x), evalBlock x r π = true := by
            intro h; exact (Finset.mem_compl.mp hr) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
          have hnot_maj : ¬(mRep x ≤ 2 * (Finset.univ.filter fun j : Fin (mRep x) =>
              ∃ π : BWord (P.pLen x), P.verif x (splitBlocks r j) π = true).card) := by
            intro hmaj
            let J := Finset.univ.filter fun j : Fin (mRep x) =>
              ∃ π : BWord (P.pLen x), P.verif x (splitBlocks r j) π = true
            have hch : ∀ j : Fin (mRep x), ∃ π : BWord (P.pLen x),
                (j ∈ J → P.verif x (splitBlocks r j) π = true) := by
              intro j
              by_cases hj : j ∈ J
              · obtain ⟨π, hπ⟩ := (Finset.mem_filter.mp hj).2
                exact ⟨π, fun _ => hπ⟩
              · exact ⟨fun _ => false, fun h => absurd h hj⟩
            choose πs hπs using hch
            let πall : BWord (p' x) := fun idx =>
              if hp0 : P.pLen x = 0 then false
              else
                have hp_pos : 0 < P.pLen x := Nat.pos_of_ne_zero hp0
                πs ⟨idx.val / P.pLen x,
                      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt
                        (Nat.mul_comm (mRep x) (P.pLen x)))⟩
                   ⟨idx.val % P.pLen x, Nat.mod_lt _ hp_pos⟩
            apply hrnot
            refine ⟨πall, ?_⟩
            simp only [evalBlock, decide_eq_true_eq]
            have hsub : J ⊆ Finset.univ.filter fun j : Fin (mRep x) =>
                P.verif x (splitBlocks r j) (fun i =>
                  if hlt : j.val * P.pLen x + i.val < p' x then
                    πall ⟨j.val * P.pLen x + i.val, hlt⟩
                  else false) = true := by
              intro j hj
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
              convert hπs j hj using 2
              funext i
              have hjlt : j.val + 1 ≤ mRep x := j.isLt
              have hilt : i.val < P.pLen x := i.isLt
              have h1 : j.val * P.pLen x + i.val < (j.val + 1) * P.pLen x := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hilt _
              have hlt : j.val * P.pLen x + i.val < p' x :=
                lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hjlt)
              have hp0 : P.pLen x ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hilt)
              have hp_pos : 0 < P.pLen x := Nat.pos_of_ne_zero hp0
              have hdiv : (j.val * P.pLen x + i.val) / P.pLen x = j.val := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp_pos,
                  Nat.div_eq_of_lt hilt, Nat.zero_add]
              have hmod : (j.val * P.pLen x + i.val) % P.pLen x = i.val := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hilt]
              dsimp only [πall]
              simp only [hlt, ↓reduceDIte, hp0]
              congr 1 <;> apply Fin.ext <;> simp [hdiv, hmod]
            exact le_trans hmaj (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
          have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (mRep x))))
            (p := fun j => ∃ π : BWord (P.pLen x), P.verif x (splitBlocks r j) π = true)
          have hnotf : (Finset.univ.filter fun j : Fin (mRep x) =>
              ¬∃ π : BWord (P.pLen x), P.verif x (splitBlocks r j) π = true) =
              (Finset.univ.filter fun j : Fin (mRep x) =>
                (!hasWitness (P.verif x) (splitBlocks r j)) = true) := by
            ext j
            rw [Finset.mem_filter, Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, not_hasWitness_eq_true]
          rw [hnotf] at hpart
          simp only [Finset.card_univ, Fintype.card_fin] at hpart
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          omega
      have hpow_eq : (2 ^ (r' x) : ℚ) = (2 ^ (P.rLen x) : ℚ) ^ mRep x := by
        rw [show r' x = P.rLen x * mRep x by dsimp only [r']; ring, pow_mul]
      have hden : (0 : ℚ) < (2 ^ (P.rLen x) : ℚ) ^ mRep x := by positivity
      have hBadq : (Bad.card : ℚ) ≤ (7 / 8 : ℚ) ^ (mRep x) * ((2 ^ (P.rLen x) : ℚ) ^ mRep x) :=
        (div_le_iff₀ hden).mp htail
      have hinjq : (Aᶜ.card : ℚ) ≤ (Bad.card : ℚ) := by exact_mod_cast hinj
      rw [hpow_eq]
      exact hinjq.trans hBadq
    have hlt_small : (r' x + 1 : ℚ) * (Aᶜ.card : ℚ) < (2 ^ (r' x) : ℚ) := by
      have h78 := seven_eighths_pow_lt_inv (P.rLen x)
      have hmul : ((r' x + 1 : Nat) : ℚ) ≤ ((2 * (6 * (P.rLen x + 10) * P.rLen x + 1) : Nat) : ℚ) := by
        exact_mod_cast (by dsimp only [r', mRep]; omega : r' x + 1 ≤ 2 * (6 * (P.rLen x + 10) * P.rLen x + 1))
      have h2r : (0 : ℚ) < (2 ^ (r' x) : ℚ) := by positivity
      have h1 : ((r' x + 1 : Nat) : ℚ) * (7 / 8 : ℚ) ^ (mRep x) < 1 := by
        have hpos78 : (0 : ℚ) ≤ (7 / 8 : ℚ) ^ (mRep x) := by positivity
        have hlt2 : ((2 * (6 * (P.rLen x + 10) * P.rLen x + 1) : Nat) : ℚ) *
            (7 / 8 : ℚ) ^ (mRep x) < 1 := by
          have hden : (0 : ℚ) < ((2 * (6 * (P.rLen x + 10) * P.rLen x + 1) : Nat) : ℚ) := by
            positivity
          rw [← lt_div_iff₀' hden]
          exact h78
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmul hpos78) hlt2
      have hr1 : (0 : ℚ) ≤ (r' x + 1 : ℚ) := by positivity
      calc
        (r' x + 1 : ℚ) * (Aᶜ.card : ℚ)
            ≤ (r' x + 1 : ℚ) * ((7 / 8 : ℚ) ^ (mRep x) * (2 ^ (r' x) : ℚ)) :=
          mul_le_mul_of_nonneg_left hAc_ub hr1
        _ = (((r' x + 1 : Nat) : ℚ) * (7 / 8 : ℚ) ^ (mRep x)) * (2 ^ (r' x) : ℚ) := by
          push_cast; ring
        _ < 1 * (2 ^ (r' x) : ℚ) := mul_lt_mul_of_pos_right h1 h2r
        _ = (2 ^ (r' x) : ℚ) := one_mul _
    have hnat_small : (r' x + 1) * Aᶜ.card < 2 ^ (r' x) := by exact_mod_cast hlt_small
    let shifts := splitBlocks (t := r' x + 1) (r := r' x) u
    let badU := (Finset.univ : Finset (Fin (r' x + 1))).biUnion fun i =>
      Finset.univ.filter fun w : BWord (r' x) => xorBWord w (shifts i) ∈ Aᶜ
    have hbadU_lt : badU.card < (Finset.univ : Finset (BWord (r' x))).card := by
      have hsub : ∀ i : Fin (r' x + 1),
          (Finset.univ.filter fun w : BWord (r' x) => xorBWord w (shifts i) ∈ Aᶜ).card = Aᶜ.card := by
        intro i
        refine Finset.card_bij (fun w _ => xorBWord w (shifts i)) ?_ ?_ ?_
        · intro w hw; exact (Finset.mem_filter.mp hw).2
        · intro a _ b _ hab
          have := congrArg (fun z => xorBWord z (shifts i)) hab
          simpa [xorBWord] using by
            funext k; have hk := congrFun hab k; simp only [xorBWord] at hk
            cases ha' : a k <;> cases hb' : b k <;> cases hs' : shifts i k <;> simp_all
        · intro y hy
          refine ⟨xorBWord y (shifts i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · convert hy using 1; funext k; simp only [xorBWord]
            cases y k <;> cases shifts i k <;> rfl
          · funext k; simp only [xorBWord]; cases y k <;> cases shifts i k <;> rfl
      calc
        badU.card ≤ ∑ i : Fin (r' x + 1),
            (Finset.univ.filter fun w : BWord (r' x) => xorBWord w (shifts i) ∈ Aᶜ).card :=
          Finset.card_biUnion_le
        _ = (r' x + 1) * Aᶜ.card := by
          simp_rw [hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_id]
        _ < 2 ^ (r' x) := hnat_small
        _ = (Finset.univ : Finset (BWord (r' x))).card := by simp
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hbadU_lt
    have hw_all : ∀ i : Fin (r' x + 1), xorBWord w (shifts i) ∈ A := by
      intro i
      by_contra hnot
      exact hw (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, Finset.mem_compl.mpr hnot⟩⟩)
    choose πs hπs using fun i => (Finset.mem_filter.mp (hw_all i)).2
    let v : BWord (vLen x) := fun idx =>
      if h1 : idx.val < r' x then w ⟨idx.val, h1⟩
      else
        let off := idx.val - r' x
        if hp0 : p' x = 0 then false
        else
          have hp_pos : 0 < p' x := Nat.pos_of_ne_zero hp0
          have hlt_v := idx.isLt
          have hoff : off < (r' x + 1) * p' x := by dsimp only [vLen] at hlt_v; omega
          πs ⟨off / p' x, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hoff (Nat.mul_comm _ _))⟩
             ⟨off % p' x, Nat.mod_lt _ hp_pos⟩
    refine ⟨v, ?_⟩
    simp only [V, decide_eq_true_eq]
    intro i
    have hw_eq : (fun j => v ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) = w := by
      funext j; simp [v, j.isLt]
    have hπ_eq : (fun j => v ⟨r' x + i.val * p' x + j.val, by
        have hi : i.val + 1 ≤ r' x + 1 := i.isLt
        have hj : j.val < p' x := j.isLt
        have h1 : i.val * p' x + j.val < (i.val + 1) * p' x := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hj _
        have h2 : (i.val + 1) * p' x ≤ (r' x + 1) * p' x := Nat.mul_le_mul_right _ hi
        have hlt12 : i.val * p' x + j.val < (r' x + 1) * p' x := lt_of_lt_of_le h1 h2
        dsimp only [vLen]; omega⟩) = πs i := by
      funext j
      have hge : ¬(r' x + i.val * p' x + j.val < r' x) := by omega
      have hp0 : p' x ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
      have hp_pos : 0 < p' x := Nat.pos_of_ne_zero hp0
      have hoff : r' x + i.val * p' x + j.val - r' x = i.val * p' x + j.val := by omega
      have hdiv : (i.val * p' x + j.val) / p' x = i.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp_pos,
          Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (i.val * p' x + j.val) % p' x = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      dsimp only [v]
      simp only [hge, ↓reduceDIte, hp0, hoff]
      congr 1 <;> apply Fin.ext <;> simp [hdiv, hmod]
    rw [hw_eq, hπ_eq]
    exact hπs i
  · intro hall
    by_contra hnx
    have hs_base := P.sound x hnx
    have hpass_base : ((Finset.univ.filter fun r : BWord (P.rLen x) =>
        hasWitness (P.verif x) r = true).card : ℚ) /
          (2 ^ (P.rLen x) : ℚ) ≤ 1 / 4 := by
      have hfilt : (Finset.univ.filter fun r : BWord (P.rLen x) =>
          hasWitness (P.verif x) r = true) =
          (Finset.univ.filter fun r : BWord (P.rLen x) =>
            ∃ π : BWord (P.pLen x), P.verif x r π = true) := by
        ext r; simp [hasWitness_eq_true]
      rw [hfilt]
      exact hs_base.trans hPs
    have htail := chernoff_majority_quarter_le
      (fun r => hasWitness (P.verif x) r)
      hpass_base (mRep x)
    have hA_ub : (A.card : ℚ) ≤ (1 / 4 : ℚ) * (2 ^ (r' x) : ℚ) := by
      let Good := Finset.univ.filter fun rs : Fin (mRep x) → BWord (P.rLen x) =>
        mRep x ≤ 2 * (Finset.univ.filter fun j : Fin (mRep x) =>
          hasWitness (P.verif x) (rs j) = true).card
      have hinj : A.card ≤ Good.card := by
        by_cases hr0 : P.rLen x = 0
        · refine Finset.card_le_card_of_injOn (splitBlocks (t := mRep x) (r := P.rLen x)) ?_ ?_
          · intro r hr
            obtain ⟨π, hπ⟩ := (Finset.mem_filter.mp hr).2
            simp only [evalBlock, decide_eq_true_eq] at hπ
            have hsub : (Finset.univ.filter fun j : Fin (mRep x) =>
                P.verif x (splitBlocks r j) (fun i =>
                  if hlt : j.val * P.pLen x + i.val < p' x then
                    π ⟨j.val * P.pLen x + i.val, hlt⟩
                  else false) = true) ⊆
                Finset.univ.filter fun j : Fin (mRep x) =>
                  hasWitness (P.verif x) (splitBlocks r j) = true := by
              intro j hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
                (hasWitness_eq_true (P.verif x) _).mpr ⟨_, (Finset.mem_filter.mp hj).2⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              le_trans hπ (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))⟩
          · intro a _ b _ _
            have hr'0 : r' x = 0 := by dsimp only [r']; rw [hr0, Nat.mul_zero]
            funext idx; exact absurd idx.isLt (Nat.lt_of_lt_of_eq · hr'0 |>.not_ge (Nat.zero_le _))
        · have hr_pos : 0 < P.rLen x := Nat.pos_of_ne_zero hr0
          have hbij_sb := splitBlocks_bijective (t := mRep x) hr_pos
          refine Finset.card_le_card_of_injOn (fun r => splitBlocks r) ?_
            (fun a _ b _ hab => hbij_sb.1 hab)
          intro r hr
          obtain ⟨π, hπ⟩ := (Finset.mem_filter.mp hr).2
          simp only [evalBlock, decide_eq_true_eq] at hπ
          have hsub : (Finset.univ.filter fun j : Fin (mRep x) =>
              P.verif x (splitBlocks r j) (fun i =>
                if hlt : j.val * P.pLen x + i.val < p' x then
                  π ⟨j.val * P.pLen x + i.val, hlt⟩
                else false) = true) ⊆
              Finset.univ.filter fun j : Fin (mRep x) =>
                hasWitness (P.verif x) (splitBlocks r j) = true := by
            intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
              (hasWitness_eq_true (P.verif x) _).mpr ⟨_, (Finset.mem_filter.mp hj).2⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            le_trans hπ (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))⟩
      have h78_60 : (7 / 8 : ℚ) ^ (mRep x) ≤ 1 / 4 := by
        have hm60 : 60 ≤ mRep x := by dsimp only [mRep]; omega
        calc
          (7 / 8 : ℚ) ^ (mRep x) ≤ (7 / 8 : ℚ) ^ 60 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hm60
          _ ≤ 1 / 4 := by norm_num
      have hpow_eq : (2 ^ (r' x) : ℚ) = (2 ^ (P.rLen x) : ℚ) ^ mRep x := by
        rw [show r' x = P.rLen x * mRep x by dsimp only [r']; ring, pow_mul]
      have hden : (0 : ℚ) < (2 ^ (P.rLen x) : ℚ) ^ mRep x := by positivity
      have hGoodq : (Good.card : ℚ) ≤ (7 / 8 : ℚ) ^ (mRep x) * ((2 ^ (P.rLen x) : ℚ) ^ mRep x) :=
        (div_le_iff₀ hden).mp htail
      have hinjq : (A.card : ℚ) ≤ (Good.card : ℚ) := by exact_mod_cast hinj
      rw [hpow_eq]
      calc
        (A.card : ℚ) ≤ (7 / 8 : ℚ) ^ (mRep x) * (2 ^ (P.rLen x) : ℚ) ^ mRep x := hinjq.trans hGoodq
        _ ≤ (1 / 4 : ℚ) * (2 ^ (P.rLen x) : ℚ) ^ mRep x :=
          mul_le_mul_of_nonneg_right h78_60 (by positivity)
    have hA_nat : 4 * A.card ≤ 2 ^ (r' x) := by exact_mod_cast (by linarith : (4 : ℚ) * A.card ≤ 2 ^ (r' x))
    -- Now use the exact counting argument: if ∀ shifts, ∃ w, ∀ i, w ⊕ shifts i ∈ A,
    -- then |(BWord r' x)^{r' x + 1}| ≤ 2^{r' x} * |A|^{r' x + 1}, contradicting 4 * |A| ≤ 2^{r' x}.
    let Bad := Finset.univ.filter fun p : BWord (r' x) × (Fin (r' x + 1) → BWord (r' x)) =>
      ∀ i : Fin (r' x + 1), xorBWord p.1 (p.2 i) ∈ A
    have hall_shifts : ∀ shifts : Fin (r' x + 1) → BWord (r' x),
        ∃ w : BWord (r' x), ∀ i : Fin (r' x + 1), xorBWord w (shifts i) ∈ A := by
      intro shifts
      let u : BWord (uLen x) := fun idx =>
        if hr0 : r' x = 0 then false
        else
          have hr_pos : 0 < r' x := Nat.pos_of_ne_zero hr0
          shifts ⟨idx.val / r' x,
                Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))⟩
                 ⟨idx.val % r' x, Nat.mod_lt _ hr_pos⟩
      obtain ⟨v, hv⟩ := hall u
      simp only [V, decide_eq_true_eq] at hv
      let w : BWord (r' x) := fun j => v ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
      refine ⟨w, fun i => ?_⟩
      have hsi : splitBlocks (t := r' x + 1) (r := r' x) u i = shifts i := by
        funext j
        have hr0 : r' x ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
        have hr_pos : 0 < r' x := Nat.pos_of_ne_zero hr0
        have hdiv : (i.val * r' x + j.val) / r' x = i.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hr_pos,
            Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        have hmod : (i.val * r' x + j.val) % r' x = j.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
        dsimp only [splitBlocks, u]
        simp only [hr0, ↓reduceDIte]
        congr 1 <;> apply Fin.ext <;> simp [hdiv, hmod]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun j => v ⟨r' x + i.val * p' x + j.val, by
          have hi : i.val + 1 ≤ r' x + 1 := i.isLt
          have hj : j.val < p' x := j.isLt
          have h1 : i.val * p' x + j.val < (i.val + 1) * p' x := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hj _
          have h2 : (i.val + 1) * p' x ≤ (r' x + 1) * p' x := Nat.mul_le_mul_right _ hi
          have hlt12 : i.val * p' x + j.val < (r' x + 1) * p' x := lt_of_lt_of_le h1 h2
          dsimp only [vLen]
          rw [Nat.add_assoc]
          exact Nat.add_lt_add_left hlt12 (r' x)⟩, ?_⟩⟩
      rw [← hsi]
      exact hv i
    have hcover : (Finset.univ : Finset (Fin (r' x + 1) → BWord (r' x))).card ≤ Bad.card := by
      choose w hw using hall_shifts
      refine Finset.card_le_card_of_injOn (fun shifts => (w shifts, shifts)) ?_ ?_
      · intro shifts _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw shifts⟩
      · intro a _ b _ hab; exact (Prod.ext_iff.mp hab).2
    have hBad_card : Bad.card = 2 ^ (r' x) * A.card ^ (r' x + 1) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := Bad)
        (t := (Finset.univ : Finset (BWord (r' x)))) (f := Prod.fst) (fun p _ => Finset.mem_univ p.1)
      rw [hfib]
      have heach : ∀ w : BWord (r' x), (Bad.filter fun p => p.1 = w).card = A.card ^ (r' x + 1) := by
        intro w
        have hbij : (Bad.filter fun p => p.1 = w).card =
            (Fintype.piFinset (fun _ : Fin (r' x + 1) => A)).card := by
          refine Finset.card_bij (fun p _ i => xorBWord w (p.2 i)) ?_ ?_ ?_
          · intro p hp
            have hp1 := Finset.mem_filter.mp hp
            have hp2 := (Finset.mem_filter.mp hp1.1).2
            exact Fintype.mem_piFinset.mpr fun i => by simpa [hp1.2] using hp2 i
          · intro ⟨u₁, s₁⟩ h1 ⟨u₂, s₂⟩ h2 heq
            have hu1 : u₁ = w := (Finset.mem_filter.mp h1).2
            have hu2 : u₂ = w := (Finset.mem_filter.mp h2).2
            rw [hu1, hu2]
            congr 1; funext i
            exact xorBWord_injective w (congrFun heq i)
          · intro vs hvs
            refine ⟨(w, fun i => xorBWord w (vs i)), ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, rfl⟩
              simpa [xorBWord_cancel_left] using Fintype.mem_piFinset.mp hvs i
            · funext i; simp [xorBWord_cancel_left]
        rw [hbij, Fintype.card_piFinset]
        simp
      simp_rw [heach, Finset.sum_const, Finset.card_univ, bword_card, nsmul_eq_mul, Nat.cast_id]
    have htot : (Finset.univ : Finset (Fin (r' x + 1) → BWord (r' x))).card =
        (2 ^ (r' x)) ^ (r' x + 1) := by
      simp
    rw [htot, hBad_card] at hcover
    have hmul : 4 ^ (r' x + 1) * A.card ^ (r' x + 1) ≤ (2 ^ (r' x)) ^ (r' x + 1) := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left hA_nat (r' x + 1)
    have hgt : 2 ^ (r' x) < 4 ^ (r' x + 1) := by
      have h4 : 4 ^ (r' x + 1) = 2 ^ (2 * (r' x + 1)) := by
        rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
      rw [h4]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hpos : 0 < (2 ^ (r' x)) ^ (r' x + 1) := by positivity
    have hcontra : 4 ^ (r' x + 1) * (2 ^ (r' x) * A.card ^ (r' x + 1)) <
        4 ^ (r' x + 1) * (2 ^ (r' x)) ^ (r' x + 1) := by
      calc
        4 ^ (r' x + 1) * (2 ^ (r' x) * A.card ^ (r' x + 1))
            = 2 ^ (r' x) * (4 ^ (r' x + 1) * A.card ^ (r' x + 1)) := by ring
        _ ≤ 2 ^ (r' x) * (2 ^ (r' x)) ^ (r' x + 1) := Nat.mul_le_mul_left _ hmul
        _ < 4 ^ (r' x + 1) * (2 ^ (r' x)) ^ (r' x + 1) := Nat.mul_lt_mul_of_pos_right hgt hpos
    have hpow4 : 4 ^ (r' x + 1) * (2 ^ (r' x)) ^ (r' x + 1) ≤
        4 ^ (r' x + 1) * (2 ^ (r' x) * A.card ^ (r' x + 1)) := Nat.mul_le_mul_left _ hcover
    exact absurd (lt_of_le_of_lt hpow4 hcontra) (lt_irrefl _)

/-- Dual embedding `coAM ⊆ Σ₂ᵖ`: every `InCoAM L` language belongs to `InSigmaP2Bounded L`. -/
theorem inCoAM_subset_inSigmaP2 {α : Type} {L : α → Prop} (hCoAM : InCoAM L) :
    InSigmaP2Bounded L := by
  have hpi := inAM_subset_inPiP2 hCoAM
  rcases hpi with ⟨uLen, vLen, V, hspec⟩
  refine ⟨uLen, vLen, fun x u v => !V x u v, fun x => ?_⟩
  have hnx : ¬(¬ L x) ↔ L x := not_not
  have hx' := hspec x
  dsimp only at hx' ⊢
  rw [← hnx, hx']
  push Not
  simp only [Bool.not_eq_true']
  constructor <;> rintro ⟨u, hu⟩ <;> exact ⟨u, fun v => by have hv := hu v; revert hv; cases V x u v <;> simp⟩

/-- Pack `u : BWord uL` and `πs : Fin t → BWord mP` into `BWord (uL + t * mP)`. -/
private def packUBlocks {uL t mP : Nat} (u : BWord uL) (πs : Fin t → BWord mP) :
    BWord (uL + t * mP) :=
  fun idx =>
    if h1 : idx.val < uL then u ⟨idx.val, h1⟩
    else if hm0 : mP = 0 then false
    else
      have hm_pos : 0 < mP := Nat.pos_of_ne_zero hm0
      let off := idx.val - uL
      πs ⟨off / mP, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by omega) (Nat.mul_comm t mP))⟩
         ⟨off % mP, Nat.mod_lt _ hm_pos⟩

private def unpackU {uL t mP : Nat} (w : BWord (uL + t * mP)) : BWord uL :=
  fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

private def unpackBlocks {uL t mP : Nat} (w : BWord (uL + t * mP)) : Fin t → BWord mP :=
  fun j i => w ⟨uL + j.val * mP + i.val, by
    have hj : j.val + 1 ≤ t := j.isLt
    have hi : i.val < mP := i.isLt
    have h1 : j.val * mP + i.val < (j.val + 1) * mP := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hi _
    have h2 : j.val * mP + i.val < t * mP := lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hj)
    omega⟩

private theorem unpackU_packUBlocks {uL t mP : Nat} (u : BWord uL) (πs : Fin t → BWord mP) :
    unpackU (packUBlocks u πs) = u := by
  funext i; simp [unpackU, packUBlocks, i.isLt]

private theorem unpackBlocks_packUBlocks {uL t mP : Nat} (u : BWord uL)
    (πs : Fin t → BWord mP) :
    unpackBlocks (packUBlocks u πs) = πs := by
  funext j i
  have hm0 : mP ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hm_pos : 0 < mP := Nat.pos_of_ne_zero hm0
  have hge : ¬(uL + j.val * mP + i.val < uL) := by omega
  have hoff : uL + j.val * mP + i.val - uL = j.val * mP + i.val := by omega
  have hdiv : (j.val * mP + i.val) / mP = j.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm_pos,
      Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hmod : (j.val * mP + i.val) % mP = i.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  dsimp only [unpackBlocks, packUBlocks]
  simp only [hge, ↓reduceDIte, hm0, hoff]
  congr 1 <;> apply Fin.ext <;> simp [hdiv, hmod]

/-- Pad an `AMProto (Σ x : α, BWord (uLen x)) Q` so that `rLen` and `pLen` depend only on `x`. -/
private def amProtoPad {α : Type} {uLen : α → Nat}
    {Q : (Σ x : α, BWord (uLen x)) → Prop}
    (P : AMProto (Σ x : α, BWord (uLen x)) Q) :
    AMProto (Σ x : α, BWord (uLen x)) Q :=
  let maxR : α → Nat := fun x => Finset.univ.sup fun u : BWord (uLen x) => P.rLen ⟨x, u⟩
  let maxP : α → Nat := fun x => Finset.univ.sup fun u : BWord (uLen x) => P.pLen ⟨x, u⟩
  let projR (x : α) (u : BWord (uLen x)) (r : BWord (maxR x)) : BWord (P.rLen ⟨x, u⟩) :=
    fun i => r ⟨i.val, lt_of_lt_of_le i.isLt
      (Finset.le_sup (f := fun u' => P.rLen ⟨x, u'⟩) (Finset.mem_univ u))⟩
  let projP (x : α) (u : BWord (uLen x)) (π : BWord (maxP x)) : BWord (P.pLen ⟨x, u⟩) :=
    fun i => π ⟨i.val, lt_of_lt_of_le i.isLt
      (Finset.le_sup (f := fun u' => P.pLen ⟨x, u'⟩) (Finset.mem_univ u))⟩
  have hcard_eq : ∀ (x : α) (u : BWord (uLen x)),
      ((Finset.univ.filter fun r : BWord (maxR x) =>
        ∃ π : BWord (maxP x), P.verif ⟨x, u⟩ (projR x u r) (projP x u π) = true).card : ℚ) /
          (2 ^ (maxR x) : ℚ) =
        ((Finset.univ.filter fun r₀ : BWord (P.rLen ⟨x, u⟩) =>
          ∃ π₀ : BWord (P.pLen ⟨x, u⟩), P.verif ⟨x, u⟩ r₀ π₀ = true).card : ℚ) /
            (2 ^ (P.rLen ⟨x, u⟩) : ℚ) := by
    intro x u
    let ru := P.rLen ⟨x, u⟩
    let pu := P.pLen ⟨x, u⟩
    let maxRx := maxR x
    let maxPx := maxP x
    have hru_le : ru ≤ maxRx :=
      Finset.le_sup (f := fun u' => P.rLen ⟨x, u'⟩) (Finset.mem_univ u)
    have hpu_le : pu ≤ maxPx :=
      Finset.le_sup (f := fun u' => P.pLen ⟨x, u'⟩) (Finset.mem_univ u)
    let GoodRu := Finset.univ.filter fun r₀ : BWord ru =>
      ∃ π₀ : BWord pu, P.verif ⟨x, u⟩ r₀ π₀ = true
    have heqv_pi : ∀ r : BWord maxRx,
        (∃ π : BWord maxPx, P.verif ⟨x, u⟩ (projR x u r) (projP x u π) = true) ↔
          (∃ π₀ : BWord pu, P.verif ⟨x, u⟩ (projR x u r) π₀ = true) := by
      intro r
      constructor
      · rintro ⟨π, hπ⟩; exact ⟨projP x u π, hπ⟩
      · rintro ⟨π₀, hπ₀⟩
        refine ⟨fun idx => if hlt : idx.val < pu then π₀ ⟨idx.val, hlt⟩ else false, ?_⟩
        convert hπ₀ using 2
        funext i
        dsimp only [projP]
        have hi : i.val < pu := i.isLt
        simp only [hi, ↓reduceDIte]
        rfl
    have hfib_size : ∀ r₀ : BWord ru,
        (Finset.univ.filter fun r : BWord maxRx => projR x u r = r₀).card = 2 ^ (maxRx - ru) := by
      intro r₀
      have hbij : (Finset.univ.filter fun r : BWord maxRx => projR x u r = r₀).card =
          Fintype.card (BWord (maxRx - ru)) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨r, _⟩ k => r ⟨ru + k.val, by omega⟩
            invFun := fun tail =>
              ⟨fun idx => if hlt : idx.val < ru then r₀ ⟨idx.val, hlt⟩
                else tail ⟨idx.val - ru, by omega⟩, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                funext i
                dsimp only [projR]
                have hi : i.val < ru := i.isLt
                simp only [hi, ↓reduceDIte]
                rfl⟩
            left_inv := by
              rintro ⟨r, hr⟩
              apply Subtype.ext; funext idx
              have hpr : projR x u r = r₀ := (Finset.mem_filter.mp hr).2
              by_cases hlt : idx.val < ru
              · simp [hlt, ← congrFun hpr ⟨idx.val, hlt⟩, projR]
              · simp only [hlt, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
            right_inv := by
              intro tail; funext k
              have hge : ¬(ru + k.val < ru) := by omega
              simp [hge] }
      rw [hbij, bword_card]
    have hcard_nat : (Finset.univ.filter fun r : BWord maxRx =>
        ∃ π : BWord maxPx, P.verif ⟨x, u⟩ (projR x u r) (projP x u π) = true).card =
        GoodRu.card * 2 ^ (maxRx - ru) := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun r : BWord maxRx =>
          ∃ π : BWord maxPx, P.verif ⟨x, u⟩ (projR x u r) (projP x u π) = true)
        (t := GoodRu) (f := projR x u) (fun r hr => by
          have hex := (heqv_pi r).mp (Finset.mem_filter.mp hr).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)
      rw [hfib]
      have hterm : ∀ r₀ ∈ GoodRu,
          ((Finset.univ.filter fun r : BWord maxRx =>
            ∃ π : BWord maxPx, P.verif ⟨x, u⟩ (projR x u r) (projP x u π) = true).filter
              fun r => projR x u r = r₀).card = 2 ^ (maxRx - ru) := by
        intro r₀ hr₀
        have heq_f : ((Finset.univ.filter fun r : BWord maxRx =>
            ∃ π : BWord maxPx, P.verif ⟨x, u⟩ (projR x u r) (projP x u π) = true).filter
              fun r => projR x u r = r₀) =
            Finset.univ.filter fun r : BWord maxRx => projR x u r = r₀ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, heqv_pi]
          constructor
          · rintro ⟨_, h⟩; exact h
          · intro h; refine ⟨?_, h⟩; rw [h]; exact (Finset.mem_filter.mp hr₀).2
        rw [heq_f, hfib_size r₀]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    rw [hcard_nat]
    have hpow_m : (2 ^ maxRx : ℚ) = (2 ^ ru : ℚ) * (2 ^ (maxRx - ru) : ℚ) := by
      rw [← pow_add, Nat.add_sub_cancel' hru_le]
    rw [hpow_m]
    push_cast
    have h2diff : (2 ^ (maxRx - ru) : ℚ) ≠ 0 := by positivity
    change ((GoodRu.card : ℚ) * (2 ^ (maxRx - ru) : ℚ)) /
        ((2 ^ ru : ℚ) * (2 ^ (maxRx - ru) : ℚ)) =
      (GoodRu.card : ℚ) / (2 ^ ru : ℚ)
    field_simp
  { rLen := fun p => maxR p.1
    pLen := fun p => maxP p.1
    verif := fun p r π => P.verif p (projR p.1 p.2 r) (projP p.1 p.2 π)
    c := P.c
    s := P.s
    complete := fun ⟨x, u⟩ h => by rw [hcard_eq x u]; exact P.complete ⟨x, u⟩ h
    sound := fun ⟨x, u⟩ h => by rw [hcard_eq x u]; exact P.sound ⟨x, u⟩ h }

open Classical in
/-- Uniform-coin/proof helper for `exists_am_to_inAM` operating on an abstract verifier
`verifU` so `amProtoPad` is never unfolded during `Finset` / Chernoff rewrites. -/
private theorem exists_am_to_inAM_uniform {α : Type} (uLen maxR maxP : α → Nat)
    (Q : (Σ x : α, BWord (uLen x)) → Prop)
    (verifU : (x : α) → BWord (uLen x) → BWord (maxR x) → BWord (maxP x) → Bool)
    (hComp : ∀ (x : α) (u : BWord (uLen x)), Q ⟨x, u⟩ →
      (3 / 4 : ℚ) ≤ ((Finset.univ.filter fun r₀ : BWord (maxR x) =>
        ∃ π₀ : BWord (maxP x), verifU x u r₀ π₀ = true).card : ℚ) / (2 ^ (maxR x) : ℚ))
    (hSound : ∀ (x : α) (u : BWord (uLen x)), ¬ Q ⟨x, u⟩ →
      ((Finset.univ.filter fun r₀ : BWord (maxR x) =>
        ∃ π₀ : BWord (maxP x), verifU x u r₀ π₀ = true).card : ℚ) / (2 ^ (maxR x) : ℚ) ≤ 1 / 4) :
    InAM (fun x => ∃ u : BWord (uLen x), Q ⟨x, u⟩) := by
  let t : α → Nat := fun x => 6 * uLen x + 16
  let rLen : α → Nat := fun x => t x * maxR x
  let pLen : α → Nat := fun x => uLen x + t x * maxP x
  let verif (x : α) (r : BWord (rLen x)) (π : BWord (pLen x)) : Bool :=
    let u := unpackU π
    let rs := splitBlocks (t := t x) (r := maxR x) r
    let πs := unpackBlocks π
    decide (t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
      verifU x u (rs j) (πs j) = true).card)
  have h78_16 : (7 / 8 : ℚ) ^ 16 ≤ 1 / 4 := by norm_num
  have h78_union : ∀ x : α, (2 : ℚ) ^ (uLen x) * (7 / 8 : ℚ) ^ (t x) ≤ 1 / 4 := by
    intro x
    have hp6 : (2 : ℚ) ^ (uLen x) * (7 / 8 : ℚ) ^ (6 * uLen x) ≤ 1 := by
      have heq : (2 : ℚ) ^ (uLen x) * (7 / 8 : ℚ) ^ (6 * uLen x) =
          (2 * (7 / 8 : ℚ) ^ 6) ^ uLen x := by
        rw [mul_pow, pow_mul]
      rw [heq]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    change (2 : ℚ) ^ (uLen x) * (7 / 8 : ℚ) ^ (6 * uLen x + 16) ≤ 1 / 4
    rw [pow_add, ← mul_assoc]
    calc
      (2 : ℚ) ^ (uLen x) * (7 / 8 : ℚ) ^ (6 * uLen x) * (7 / 8 : ℚ) ^ 16
          ≤ 1 * (7 / 8 : ℚ) ^ 16 := mul_le_mul_of_nonneg_right hp6 (by norm_num)
      _ = (7 / 8 : ℚ) ^ 16 := one_mul _
      _ ≤ 1 / 4 := h78_16
  refine ⟨⟨rLen, pLen, verif, 3 / 4, 1 / 4, ?_, ?_⟩, le_rfl, le_rfl⟩
  · intro x ⟨u, hu⟩
    have hc_u := hComp x u hu
    let failPred : BWord (maxR x) → Bool := fun r₀ => !(hasWitness (verifU x u) r₀)
    have hfail_le : ((Finset.univ.filter fun r₀ : BWord (maxR x) => failPred r₀ = true).card : ℚ) /
        (2 ^ (maxR x) : ℚ) ≤ 1 / 4 := by
      let GoodR := Finset.univ.filter fun r₀ : BWord (maxR x) =>
        hasWitness (verifU x u) r₀ = true
      have hfilt : (Finset.univ.filter fun r₀ : BWord (maxR x) => failPred r₀ = true) = GoodRᶜ := by
        ext r₀
        rw [Finset.mem_filter, Finset.mem_compl, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, failPred]
        cases hasWitness (verifU x u) r₀ <;> simp
      rw [hfilt]
      have htot : GoodR.card + GoodRᶜ.card = 2 ^ (maxR x) := by
        rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have h2r : (0 : ℚ) < (2 ^ (maxR x) : ℚ) := by positivity
      have hGr_eq : GoodR.card = (Finset.univ.filter fun r₀ : BWord (maxR x) =>
          ∃ π₀ : BWord (maxP x), verifU x u r₀ π₀ = true).card := by
        refine Finset.card_bij (fun r₀ _ => r₀) ?_ (fun _ _ _ _ h => h) ?_
        · intro r₀ hr₀
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ r₀,
            (hasWitness_eq_true (verifU x u) r₀).mp (Finset.mem_filter.mp hr₀).2⟩
        · intro r₀ hr₀
          exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀,
            (hasWitness_eq_true (verifU x u) r₀).mpr (Finset.mem_filter.mp hr₀).2⟩, rfl⟩
      have hGq : (3 / 4 : ℚ) * (2 ^ (maxR x) : ℚ) ≤ (GoodR.card : ℚ) := by
        rw [hGr_eq]; exact (le_div_iff₀ h2r).mp hc_u
      have htotq : (GoodR.card : ℚ) + (GoodRᶜ.card : ℚ) = (2 ^ (maxR x) : ℚ) := by
        exact_mod_cast htot
      rw [div_le_iff₀ h2r]
      linarith
    have htail := chernoff_majority_quarter_le failPred hfail_le (t x)
    let BadT := Finset.univ.filter fun rs : Fin (t x) → BWord (maxR x) =>
      t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => failPred (rs j) = true).card
    let GoodT := Finset.univ.filter fun rs : Fin (t x) → BWord (maxR x) =>
      t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
        hasWitness (verifU x u) (rs j) = true).card
    have hcov : BadTᶜ ⊆ GoodT := by
      intro rs hrs
      have hnot : ¬(t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) => failPred (rs j) = true).card) :=
        fun h => (Finset.mem_compl.mp hrs) (Finset.mem_filter.mpr ⟨Finset.mem_univ rs, h⟩)
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (t x))))
        (p := fun j => hasWitness (verifU x u) (rs j) = true)
      have hnotf : (Finset.univ.filter fun j : Fin (t x) =>
          ¬(hasWitness (verifU x u) (rs j) = true)) =
          (Finset.univ.filter fun j : Fin (t x) => failPred (rs j) = true) := by
        ext j
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, failPred]
        cases hasWitness (verifU x u) (rs j) <;> simp
      rw [hnotf] at hpart
      simp only [Finset.card_univ, Fintype.card_fin] at hpart
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ rs, by omega⟩
    have hGoodT_ge : (3 / 4 : ℚ) * ((2 ^ (maxR x) : ℚ) ^ t x) ≤ (GoodT.card : ℚ) := by
      have htot : BadT.card + BadTᶜ.card = (2 ^ (maxR x)) ^ t x := by
        rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_fin, bword_card]
      have htotq : (BadT.card : ℚ) + (BadTᶜ.card : ℚ) = (2 ^ (maxR x) : ℚ) ^ t x := by
        exact_mod_cast htot
      have hpos : (0 : ℚ) < (2 ^ (maxR x) : ℚ) ^ t x := by positivity
      have hBadq : (BadT.card : ℚ) ≤ (7 / 8 : ℚ) ^ t x * (2 ^ (maxR x) : ℚ) ^ t x :=
        (div_le_iff₀ hpos).mp htail
      have h78_le : (7 / 8 : ℚ) ^ t x ≤ 1 / 4 := by
        have ht16 : 16 ≤ t x := by dsimp only [t]; omega
        calc
          (7 / 8 : ℚ) ^ t x ≤ (7 / 8 : ℚ) ^ 16 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) ht16
          _ ≤ 1 / 4 := h78_16
      have hle_bc : (BadTᶜ.card : ℚ) ≤ (GoodT.card : ℚ) := by exact_mod_cast Finset.card_le_card hcov
      nlinarith
    have hwitness_of_rs : ∀ rs ∈ GoodT, ∃ π : BWord (pLen x),
        t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
          verifU x (unpackU π) (rs j) (unpackBlocks π j) = true).card := by
      intro rs hrs
      let J := Finset.univ.filter fun j : Fin (t x) =>
        hasWitness (verifU x u) (rs j) = true
      have hch : ∀ j : Fin (t x), ∃ π₀ : BWord (maxP x),
          (j ∈ J → verifU x u (rs j) π₀ = true) := by
        intro j
        by_cases hj : j ∈ J
        · obtain ⟨π₀, hπ₀⟩ := (hasWitness_eq_true (verifU x u) (rs j)).mp
            (Finset.mem_filter.mp hj).2
          exact ⟨π₀, fun _ => hπ₀⟩
        · exact ⟨fun _ => false, fun h => absurd h hj⟩
      choose πs hπs using hch
      let π := packUBlocks u πs
      refine ⟨π, ?_⟩
      dsimp only [π]
      rw [unpackU_packUBlocks, unpackBlocks_packUBlocks]
      have hsub : J ⊆ Finset.univ.filter fun j : Fin (t x) => verifU x u (rs j) (πs j) = true :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hπs j hj⟩
      exact le_trans (Finset.mem_filter.mp hrs).2 (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
    have hinj : GoodT.card ≤ (Finset.univ.filter fun r : BWord (rLen x) =>
        ∃ π : BWord (pLen x), verif x r π = true).card := by
      by_cases hmr0 : maxR x = 0
      · have hG1 : GoodT.card ≤ 1 := by
          calc GoodT.card ≤ Fintype.card (Fin (t x) → BWord (maxR x)) := Finset.card_le_univ _
            _ = (2 ^ (maxR x)) ^ t x := by simp
            _ = 1 := by rw [hmr0]; simp
        by_cases hGe : GoodT.Nonempty
        · obtain ⟨rs, hrs⟩ := hGe
          obtain ⟨π, hπ⟩ := hwitness_of_rs rs hrs
          let r0 : BWord (rLen x) := fun idx => absurd idx.isLt (by simp [rLen, hmr0])
          have hsb : splitBlocks (t := t x) (r := maxR x) r0 = rs := by
            funext j i; exact absurd (Nat.lt_of_lt_of_eq i.isLt hmr0) (Nat.not_lt_zero _)
          have hr0_mem : r0 ∈ Finset.univ.filter fun r : BWord (rLen x) =>
              ∃ π : BWord (pLen x), verif x r π = true := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨π, ?_⟩⟩
            simp only [verif, decide_eq_true_eq]
            rw [hsb]
            exact hπ
          exact hG1.trans (Finset.card_pos.mpr ⟨r0, hr0_mem⟩)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hGe, Finset.card_empty]
          exact Nat.zero_le _
      · have hmr_pos : 0 < maxR x := Nat.pos_of_ne_zero hmr0
        refine Finset.card_le_card_of_injOn
          (fun rs => fun idx =>
            rs ⟨idx.val / maxR x,
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))⟩
               ⟨idx.val % maxR x, Nat.mod_lt _ hmr_pos⟩)
          ?_ ?_
        · intro rs hrs
          obtain ⟨π, hπ⟩ := hwitness_of_rs rs hrs
          let r0 : BWord (rLen x) := fun idx =>
            rs ⟨idx.val / maxR x,
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))⟩
               ⟨idx.val % maxR x, Nat.mod_lt _ hmr_pos⟩
          have hsb : splitBlocks (t := t x) (r := maxR x) r0 = rs := by
            funext j i
            have hdiv : (j.val * maxR x + i.val) / maxR x = j.val := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hmr_pos,
                Nat.div_eq_of_lt i.isLt, Nat.zero_add]
            have hmod : (j.val * maxR x + i.val) % maxR x = i.val := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
            dsimp only [splitBlocks, r0]
            congr 1 <;> apply Fin.ext <;> simp [hdiv, hmod]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨π, ?_⟩⟩
          simp only [verif, decide_eq_true_eq]
          rw [hsb]
          exact hπ
        · intro a _ b _ hab
          funext j i
          have h := congrFun hab ⟨j.val * maxR x + i.val, by
            have hj : j.val + 1 ≤ t x := j.isLt
            have hi : i.val < maxR x := i.isLt
            have h1 : j.val * maxR x + i.val < (j.val + 1) * maxR x := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hi _
            exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hj)⟩
          have hdiv : (j.val * maxR x + i.val) / maxR x = j.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hmr_pos,
              Nat.div_eq_of_lt i.isLt, Nat.zero_add]
          have hmod : (j.val * maxR x + i.val) % maxR x = i.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
          simpa [hdiv, hmod] using h
    have hpow_eq : (2 ^ (rLen x) : ℚ) = (2 ^ (maxR x) : ℚ) ^ t x := by
      rw [show rLen x = maxR x * t x by dsimp only [rLen]; ring, pow_mul]
    have hpos : (0 : ℚ) < (2 ^ (rLen x) : ℚ) := by positivity
    have hinjq : (GoodT.card : ℚ) ≤ ((Finset.univ.filter fun r : BWord (rLen x) =>
        ∃ π : BWord (pLen x), verif x r π = true).card : ℚ) := by
      exact_mod_cast hinj
    rw [← hpow_eq] at hGoodT_ge
    rw [le_div_iff₀ hpos]
    exact hGoodT_ge.trans hinjq
  · intro x hnx
    have hno_u : ∀ u : BWord (uLen x), ¬ Q ⟨x, u⟩ := fun u hu => hnx ⟨u, hu⟩
    let GoodT_of (u : BWord (uLen x)) := Finset.univ.filter fun rs : Fin (t x) → BWord (maxR x) =>
      t x ≤ 2 * (Finset.univ.filter fun j : Fin (t x) =>
        hasWitness (verifU x u) (rs j) = true).card
    have hterm_u : ∀ u : BWord (uLen x),
        ((GoodT_of u).card : ℚ) ≤ (7 / 8 : ℚ) ^ (t x) * ((2 ^ (maxR x) : ℚ) ^ t x) := by
      intro u
      have hsu : ((Finset.univ.filter fun r₀ : BWord (maxR x) =>
          hasWitness (verifU x u) r₀ = true).card : ℚ) /
            (2 ^ (maxR x) : ℚ) ≤ 1 / 4 := by
        have hfilt : (Finset.univ.filter fun r₀ : BWord (maxR x) =>
            hasWitness (verifU x u) r₀ = true).card =
            (Finset.univ.filter fun r₀ : BWord (maxR x) =>
              ∃ π₀ : BWord (maxP x), verifU x u r₀ π₀ = true).card := by
          refine Finset.card_bij (fun r₀ _ => r₀) ?_ (fun _ _ _ _ h => h) ?_
          · intro r₀ hr₀
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ r₀,
              (hasWitness_eq_true (verifU x u) r₀).mp (Finset.mem_filter.mp hr₀).2⟩
          · intro r₀ hr₀
            exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀,
              (hasWitness_eq_true (verifU x u) r₀).mpr (Finset.mem_filter.mp hr₀).2⟩, rfl⟩
        rw [hfilt]
        exact hSound x u (hno_u u)
      have htail := chernoff_majority_quarter_le (hasWitness (verifU x u)) hsu (t x)
      have hpos : (0 : ℚ) < (2 ^ (maxR x) : ℚ) ^ t x := by positivity
      exact (div_le_iff₀ hpos).mp htail
    have hsplit_map : (Finset.univ.filter fun r : BWord (rLen x) =>
        ∃ π : BWord (pLen x), verif x r π = true).card ≤
        ((Finset.univ : Finset (BWord (uLen x))).biUnion GoodT_of).card := by
      by_cases hmr0 : maxR x = 0
      · have hle1 : (Finset.univ.filter fun r : BWord (rLen x) =>
            ∃ π : BWord (pLen x), verif x r π = true).card ≤ 1 := by
          calc _ ≤ Fintype.card (BWord (rLen x)) := Finset.card_le_univ _
            _ = 2 ^ (rLen x) := bword_card _
            _ = 1 := by simp [rLen, hmr0]
        by_cases hne : (Finset.univ.filter fun r : BWord (rLen x) =>
            ∃ π : BWord (pLen x), verif x r π = true).Nonempty
        · obtain ⟨r, hr⟩ := hne
          obtain ⟨π, hπ⟩ := (Finset.mem_filter.mp hr).2
          simp only [verif, decide_eq_true_eq] at hπ
          let u := unpackU π
          let rs := splitBlocks (t := t x) (r := maxR x) r
          have hsub : (Finset.univ.filter fun j : Fin (t x) =>
              verifU x u (rs j) (unpackBlocks π j) = true) ⊆
              Finset.univ.filter fun j : Fin (t x) =>
                hasWitness (verifU x u) (rs j) = true :=
            fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j,
              (hasWitness_eq_true (verifU x u) (rs j)).mpr
                ⟨unpackBlocks π j, (Finset.mem_filter.mp hj).2⟩⟩
          have hrs_mem : rs ∈ GoodT_of u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ rs,
              le_trans hπ (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))⟩
          exact hle1.trans (Finset.card_pos.mpr ⟨rs, Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hrs_mem⟩⟩)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      · have hmr_pos : 0 < maxR x := Nat.pos_of_ne_zero hmr0
        have hbij_sb := splitBlocks_bijective (t := t x) hmr_pos
        refine Finset.card_le_card_of_injOn (splitBlocks (t := t x) (r := maxR x)) ?_
          (fun a _ b _ hab => hbij_sb.1 hab)
        intro r hr
        obtain ⟨π, hπ⟩ := (Finset.mem_filter.mp hr).2
        simp only [verif, decide_eq_true_eq] at hπ
        let u := unpackU π
        have hsub : (Finset.univ.filter fun j : Fin (t x) =>
            verifU x u (splitBlocks r j) (unpackBlocks π j) = true) ⊆
            Finset.univ.filter fun j : Fin (t x) =>
              hasWitness (verifU x u) (splitBlocks r j) = true :=
          fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            (hasWitness_eq_true (verifU x u) (splitBlocks r j)).mpr
              ⟨unpackBlocks π j, (Finset.mem_filter.mp hj).2⟩⟩
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            le_trans hπ (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))⟩⟩
    have hbi_ub : (((Finset.univ : Finset (BWord (uLen x))).biUnion GoodT_of).card : ℚ) ≤
        (2 : ℚ) ^ (uLen x) * ((7 / 8 : ℚ) ^ (t x) * ((2 ^ (maxR x) : ℚ) ^ t x)) := by
      have h1 : ((Finset.univ : Finset (BWord (uLen x))).biUnion GoodT_of).card ≤
          ∑ u : BWord (uLen x), (GoodT_of u).card := Finset.card_biUnion_le
      have h1q : (((Finset.univ : Finset (BWord (uLen x))).biUnion GoodT_of).card : ℚ) ≤
          ∑ u : BWord (uLen x), ((GoodT_of u).card : ℚ) := by
        rw [← Nat.cast_sum]; exact_mod_cast h1
      calc
        _ ≤ ∑ u : BWord (uLen x), ((GoodT_of u).card : ℚ) := h1q
        _ ≤ ∑ _u : BWord (uLen x), (7 / 8 : ℚ) ^ (t x) * ((2 ^ (maxR x) : ℚ) ^ t x) :=
            Finset.sum_le_sum fun u _ => hterm_u u
        _ = (2 : ℚ) ^ (uLen x) * ((7 / 8 : ℚ) ^ (t x) * ((2 ^ (maxR x) : ℚ) ^ t x)) := by
            rw [Finset.sum_const, Finset.card_univ, bword_card, nsmul_eq_mul]; push_cast; rfl
    have hpow_eq : (2 ^ (rLen x) : ℚ) = (2 ^ (maxR x) : ℚ) ^ t x := by
      rw [show rLen x = maxR x * t x by dsimp only [rLen]; ring, pow_mul]
    have hpos : (0 : ℚ) < (2 ^ (rLen x) : ℚ) := by positivity
    have h2r : (0 : ℚ) ≤ (2 ^ (maxR x) : ℚ) ^ t x := by positivity
    have hfin : ((Finset.univ.filter fun r : BWord (rLen x) =>
        ∃ π : BWord (pLen x), verif x r π = true).card : ℚ) ≤
        (1 / 4 : ℚ) * (2 ^ (rLen x) : ℚ) := by
      have hsq : ((Finset.univ.filter fun r : BWord (rLen x) =>
          ∃ π : BWord (pLen x), verif x r π = true).card : ℚ) ≤
          (((Finset.univ : Finset (BWord (uLen x))).biUnion GoodT_of).card : ℚ) := by
        exact_mod_cast hsplit_map
      calc
        _ ≤ (2 : ℚ) ^ (uLen x) * ((7 / 8 : ℚ) ^ (t x) * ((2 ^ (maxR x) : ℚ) ^ t x)) :=
            hsq.trans hbi_ub
        _ = ((2 : ℚ) ^ (uLen x) * (7 / 8 : ℚ) ^ (t x)) * (2 ^ (rLen x) : ℚ) := by
            rw [hpow_eq]; ring
        _ ≤ (1 / 4 : ℚ) * (2 ^ (rLen x) : ℚ) := by
            rw [hpow_eq]
            exact mul_le_mul_of_nonneg_right (h78_union x) h2r
    exact (div_le_iff₀ hpos).mpr hfin

open Classical in
/-- **Self-Contained `M · AM ⊆ AM` Lemma (`exists_am_to_inAM`):**
if `Q : (Σ x : α, BWord (uLen x)) → Prop` lies in `InAM Q`, then `fun x => ∃ u, Q ⟨x, u⟩`
lies in `InAM`. Uses `t(x) = 6 * uLen x + 16` repetitions and `chernoff_majority_quarter_le`
with union bound over all `2 ^ (uLen x)` existential witnesses `u`. -/
theorem exists_am_to_inAM {α : Type} (uLen : α → Nat)
    (Q : (Σ x : α, BWord (uLen x)) → Prop) (hQAM : InAM Q) :
    InAM (fun x => ∃ u : BWord (uLen x), Q ⟨x, u⟩) := by
  rcases hQAM with ⟨P₀, hPc₀, hPs₀⟩
  let P := amProtoPad P₀
  let maxR : α → Nat := fun x => Finset.univ.sup fun u : BWord (uLen x) => P₀.rLen ⟨x, u⟩
  let maxP : α → Nat := fun x => Finset.univ.sup fun u : BWord (uLen x) => P₀.pLen ⟨x, u⟩
  let verifU (x : α) (u : BWord (uLen x)) (r : BWord (maxR x)) (π : BWord (maxP x)) : Bool :=
    P.verif ⟨x, u⟩ r π
  refine exists_am_to_inAM_uniform uLen maxR maxP Q verifU ?_ ?_
  · intro x u hu
    exact hPc₀.trans (P.complete ⟨x, u⟩ hu)
  · intro x u hnu
    exact (P.sound ⟨x, u⟩ hnu).trans hPs₀

/-- **Self-Contained `coNP ⊆ AM ⇒ Σ₂ᵖ = Π₂ᵖ` Collapse Theorem:**
if every bounded `coNP` predicate lies in `AM`, then `Σ₂ᵖ = Π₂ᵖ` (`InSigmaP2Bounded` ↔ `InPiP2Bounded`). -/
theorem coNP_in_am_collapses_sigma2_pi2
    (hCoNPInAM : ∀ {β : Type} (Q : β → Prop), InCoNPBounded Q → InAM Q) :
    (∀ {α : Type} (L : α → Prop), InSigmaP2Bounded L → InPiP2Bounded L) ∧
      (∀ {α : Type} (L : α → Prop), InPiP2Bounded L → InSigmaP2Bounded L) := by
  have hSigmaToPi : ∀ {α : Type} (L : α → Prop), InSigmaP2Bounded L → InPiP2Bounded L := by
    intro α L ⟨uLen, vLen, V, hspec⟩
    let Inner : (Σ x : α, BWord (uLen x)) → Prop := fun ⟨x, u⟩ => ∀ v : BWord (vLen x), V x u v = true
    have hInnerCoNP : InCoNPBounded Inner := by
      refine ⟨fun ⟨x, _⟩ => vLen x, fun ⟨x, u⟩ v => !V x u v, fun ⟨x, u⟩ => ?_⟩
      dsimp only [Inner]
      push Not
      simp only [Bool.not_eq_true']
      constructor <;> rintro ⟨v, hv⟩ <;> exact ⟨v, by revert hv; cases V x u v <;> simp⟩
    have hInnerAM : InAM Inner := hCoNPInAM Inner hInnerCoNP
    have hLAM : InAM (fun x => ∃ u : BWord (uLen x), Inner ⟨x, u⟩) :=
      exists_am_to_inAM uLen Inner hInnerAM
    rcases inAM_subset_inPiP2 hLAM with ⟨aLen, bLen, W, hW⟩
    refine ⟨aLen, bLen, W, fun x => ?_⟩
    rw [hspec x]
    exact hW x
  exact ⟨hSigmaToPi, fun L hPi =>
    let hnot : InSigmaP2Bounded (fun x => ¬ L x) := inPiP2Bounded_not_to_inSigmaP2Bounded hPi
    let hpi2 : InPiP2Bounded (fun x => ¬ L x) := hSigmaToPi _ hnot
    let hsig : InSigmaP2Bounded (fun x => ¬¬ L x) := inPiP2Bounded_not_to_inSigmaP2Bounded hpi2
    by
      rcases hsig with ⟨uLen, vLen, V, hV⟩
      exact ⟨uLen, vLen, V, fun x => by simpa using hV x⟩⟩

/-- Merge a leading existential quantifier `∃ u` with an inner `Σ₂ᵖ` (`∃ a ∀ b`) relation. -/
private theorem exists_sigmaP2_to_sigmaP2 {α : Type} (wLen : α → Nat)
    (Q : (Σ x : α, BWord (wLen x)) → Prop) (hQ : InSigmaP2Bounded Q) :
    InSigmaP2Bounded (fun x => ∃ u : BWord (wLen x), Q ⟨x, u⟩) := by
  rcases hQ with ⟨aLen, bLen, V, hV⟩
  let maxA : α → Nat := fun x => Finset.univ.sup fun u : BWord (wLen x) => aLen ⟨x, u⟩
  let maxB : α → Nat := fun x => Finset.univ.sup fun u : BWord (wLen x) => bLen ⟨x, u⟩
  let uLen' : α → Nat := fun x => wLen x + maxA x
  let V' : (x : α) → BWord (uLen' x) → BWord (maxB x) → Bool := fun x ua b =>
    let u : BWord (wLen x) := fun i => ua ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
    let a : BWord (aLen ⟨x, u⟩) := fun i => ua ⟨wLen x + i.val, by
      have hi : i.val < aLen ⟨x, u⟩ := i.isLt
      have ha : aLen ⟨x, u⟩ ≤ maxA x :=
        Finset.le_sup (f := fun u' => aLen ⟨x, u'⟩) (Finset.mem_univ u)
      dsimp only [uLen']
      omega⟩
    let b' : BWord (bLen ⟨x, u⟩) := fun i => b ⟨i.val, lt_of_lt_of_le i.isLt
      (Finset.le_sup (f := fun u' => bLen ⟨x, u'⟩) (Finset.mem_univ u))⟩
    V ⟨x, u⟩ a b'
  refine ⟨uLen', maxB, V', fun x => ?_⟩
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨a, ha⟩ := (hV ⟨x, u⟩).mp hu
    let ua : BWord (uLen' x) := fun idx =>
      if h1 : idx.val < wLen x then u ⟨idx.val, h1⟩
      else
        let off := idx.val - wLen x
        if h2 : off < aLen ⟨x, u⟩ then a ⟨off, h2⟩ else false
    refine ⟨ua, fun b => ?_⟩
    have hu_eq : (fun i : Fin (wLen x) =>
        ua ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = u := by
      funext i; simp [ua, i.isLt]
    dsimp only [V']
    have ha_eq : ∀ b₀ : BWord (maxB x),
        let u_ua : BWord (wLen x) := fun i =>
          ua ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
        V ⟨x, u_ua⟩
          (fun i => ua ⟨wLen x + i.val, by
            have hi : i.val < aLen ⟨x, u_ua⟩ := i.isLt
            have hle : aLen ⟨x, u_ua⟩ ≤ maxA x :=
              Finset.le_sup (f := fun u' => aLen ⟨x, u'⟩) (Finset.mem_univ u_ua)
            dsimp only [uLen']
            omega⟩)
          (fun i => b₀ ⟨i.val, lt_of_lt_of_le i.isLt
            (Finset.le_sup (f := fun u' => bLen ⟨x, u'⟩) (Finset.mem_univ u_ua))⟩) =
        V ⟨x, u⟩ a (fun i => b₀ ⟨i.val, lt_of_lt_of_le i.isLt
            (Finset.le_sup (f := fun u' => bLen ⟨x, u'⟩) (Finset.mem_univ u))⟩) := by
      intro b₀
      have hcast : ∀ (u₁ u₂ : BWord (wLen x)) (h : u₁ = u₂)
          (a₁ : BWord (aLen ⟨x, u₁⟩)) (a₂ : BWord (aLen ⟨x, u₂⟩))
          (b₁ : BWord (bLen ⟨x, u₁⟩)) (b₂ : BWord (bLen ⟨x, u₂⟩)),
          (∀ i (hi : i.val < aLen ⟨x, u₁⟩),
            a₁ i = a₂ ⟨i.val, h ▸ hi⟩) →
          (∀ i (hi : i.val < bLen ⟨x, u₁⟩),
            b₁ i = b₂ ⟨i.val, h ▸ hi⟩) →
          V ⟨x, u₁⟩ a₁ b₁ = V ⟨x, u₂⟩ a₂ b₂ := by
        intro u₁ u₂ h; subst h; intro a₁ a₂ b₁ b₂ ha1 hb1
        congr 1
        · funext i; exact ha1 i i.isLt
        · funext i; exact hb1 i i.isLt
      refine hcast _ u hu_eq _ a _ _ (fun i hi => ?_) (fun i hi => ?_)
      · have hge : ¬(wLen x + i.val < wLen x) := by omega
        have hoff : wLen x + i.val - wLen x = i.val := by omega
        have hlt2 : i.val < aLen ⟨x, u⟩ := by rw [← hu_eq]; exact hi
        dsimp only [ua]
        simp only [hge, ↓reduceDIte, hoff, hlt2]
      · rfl
    rw [ha_eq b]
    exact ha _
  · rintro ⟨ua, hua⟩
    let u : BWord (wLen x) := fun i => ua ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
    refine ⟨u, (hV ⟨x, u⟩).mpr ⟨fun i => ua ⟨wLen x + i.val, by
        have hi : i.val < aLen ⟨x, u⟩ := i.isLt
        have ha : aLen ⟨x, u⟩ ≤ maxA x :=
          Finset.le_sup (f := fun u' => aLen ⟨x, u'⟩) (Finset.mem_univ u)
        dsimp only [uLen']
        omega⟩, fun b₀ => ?_⟩⟩
    let b : BWord (maxB x) := fun idx =>
      if hlt : idx.val < bLen ⟨x, u⟩ then b₀ ⟨idx.val, hlt⟩ else false
    have hb := hua b
    dsimp only [V'] at hb
    convert hb using 2
    funext i; simp [b, i.isLt]

/-- Merge a leading universal quantifier `∀ u` with an inner `Π₂ᵖ` (`∀ a ∃ b`) relation. -/
private theorem forall_piP2_to_piP2 {α : Type} (wLen : α → Nat)
    (Q : (Σ x : α, BWord (wLen x)) → Prop) (hQ : InPiP2Bounded Q) :
    InPiP2Bounded (fun x => ∀ u : BWord (wLen x), Q ⟨x, u⟩) := by
  have hneg : InSigmaP2Bounded (fun p => ¬ Q p) := inPiP2Bounded_not_to_inSigmaP2Bounded hQ
  have hex := exists_sigmaP2_to_sigmaP2 wLen (fun p => ¬ Q p) hneg
  rcases inSigmaP2Bounded_not_to_inPiP2Bounded hex with ⟨uLen, vLen, V, hV⟩
  refine ⟨uLen, vLen, V, fun x => ?_⟩
  have heq : (∀ u : BWord (wLen x), Q ⟨x, u⟩) ↔ ¬ ∃ u : BWord (wLen x), ¬ Q ⟨x, u⟩ := by
    push Not; rfl
  dsimp only
  rw [heq]
  exact hV x

/-- **Full Polynomial Hierarchy Collapse (`coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ`):**
under `coNP ⊆ AM`, every level `k : Nat` of `InSigmaPK` and `InPiPK` collapses simultaneously into
`InSigmaP2Bounded ∩ InPiP2Bounded`. -/
theorem coNP_in_am_collapses_ph
    (hCoNPInAM : ∀ {β : Type} (Q : β → Prop), InCoNPBounded Q → InAM Q) :
    ∀ (k : Nat) {α : Type} (L : α → Prop),
      (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L := by
  have h2 := coNP_in_am_collapses_sigma2_pi2 hCoNPInAM
  intro k
  induction k with
  | zero =>
      intro α L hL
      rcases hL with hS0 | hP0
      · cases hS0 with
        | zero P =>
            refine ⟨⟨fun _ => 0, fun _ => 0, fun x _ _ => P x, fun x => by simp⟩,
                     ⟨fun _ => 0, fun _ => 0, fun x _ _ => P x, fun x => by simp⟩⟩
      · cases hP0 with
        | zero P =>
            refine ⟨⟨fun _ => 0, fun _ => 0, fun x _ _ => P x, fun x => by simp⟩,
                     ⟨fun _ => 0, fun _ => 0, fun x _ _ => P x, fun x => by simp⟩⟩
  | succ k ih =>
      intro α L hL
      rcases hL with hS | hP
      · cases hS with
        | succ _ wLen Q hQ =>
            have hQ2 := (ih Q (Or.inr hQ)).1
            have hSig := exists_sigmaP2_to_sigmaP2 wLen Q hQ2
            exact ⟨hSig, h2.1 _ hSig⟩
      · cases hP with
        | succ _ wLen Q hQ =>
            have hQ2 := (ih Q (Or.inl hQ)).2
            have hPi := forall_piP2_to_piP2 wLen Q hQ2
            exact ⟨h2.2 _ hPi, hPi⟩

/-- **`AVOID` `NP`-Hardness Collapses `PH` (`avoid_np_hard_collapses_ph`):**
if every bounded `NP` predicate reduces in `1` query (or symmetrically via `StrongInnerAMA`)
to `AVOID`, then `coNP ⊆ AM` and the entire Polynomial Hierarchy collapses to `Σ₂ᵖ = Π₂ᵖ`. -/
theorem avoid_np_hard_collapses_ph
    (hNPHard : ∀ {β : Type} (P : β → Prop), InNPBounded P → InCoAM P) :
    (∀ {β : Type} (Q : β → Prop), InCoNPBounded Q → InAM Q) ∧
      (∀ (k : Nat) {α : Type} (L : α → Prop),
        (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L) := by
  have hCoNPInAM : ∀ {β : Type} (Q : β → Prop), InCoNPBounded Q → InAM Q := by
    intro β Q hQ
    have hCo : InCoAM (fun x => ¬ Q x) := hNPHard (fun x => ¬ Q x) hQ
    rcases hCo with ⟨P, hPc, hPs⟩
    refine ⟨⟨P.rLen, P.pLen, P.verif, P.c, P.s, ?_, ?_⟩, hPc, hPs⟩
    · intro x hx; exact P.complete x (not_not.mpr hx)
    · intro x hnx; exact P.sound x (not_not_intro hnx)
  exact ⟨hCoNPInAM, coNP_in_am_collapses_ph hCoNPInAM⟩

/-- Corollary from `1`-query `AVOID` reduction: if every `InNPBounded P` has a `OneQueryAvoidRed`,
then `coNP ⊆ AM` and `PH = Σ₂ᵖ = Π₂ᵖ`. -/
theorem oneQuery_avoid_np_hard_collapses_ph
    (hNPHard : ∀ {β : Type} (P : β → Prop), InNPBounded P → Nonempty (OneQueryAvoidRed P)) :
    ∀ (k : Nat) {α : Type} (L : α → Prop),
      (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L :=
  (avoid_np_hard_collapses_ph fun P hP => by
    obtain ⟨R⟩ := hNPHard P hP
    exact (oneQuery_avoid_in_am_inter_coam R).2.2).2

/-! ### Section 4: Conditional Derandomization `AVOID → TFNP` and `SearchNP` Boundary -/

/-- Total `NP` search problem (`TFNP`): for every `x : α`, there exists a witness `w : BWord (wLen x)`
accepted by `verif x w = true`, and every accepted witness yields `R x (extract x w)`. -/
structure TFNPSearchProblem (α : Type) (β : α → Type) (R : (x : α) → β x → Prop) : Type where
  -- Witness bit-length.
  wLen : α → Nat
  -- Deterministic polynomial-time witness verifier.
  verif : (x : α) → BWord (wLen x) → Bool
  -- Deterministic answer extractor.
  extract : (x : α) → BWord (wLen x) → β x
  -- Totality: every instance admits a valid witness.
  total : ∀ x : α, ∃ w : BWord (wLen x), verif x w = true
  -- Soundness: every accepted witness certifies `R x (extract x w)`.
  sound : ∀ (x : α) (w : BWord (wLen x)), verif x w = true → R x (extract x w)

/-- Non-total `SearchNP` membership (solution verifier without guaranteed `TFNP` totality,
though every `TFNPSearchProblem` automatically lies in `SearchNP`). -/
structure SearchNPProblem (α : Type) (β : α → Type) (R : (x : α) → β x → Prop) : Type where
  -- Witness bit-length.
  wLen : α → Nat
  -- Deterministic witness verifier.
  verif : (x : α) → BWord (wLen x) → Bool
  -- Deterministic answer extractor.
  extract : (x : α) → BWord (wLen x) → β x
  -- Completeness: at least one valid witness exists when a solution exists.
  complete : ∀ x : α, (∃ y, R x y) → ∃ w : BWord (wLen x), verif x w = true
  -- Soundness: every accepted witness yields a valid solution.
  sound : ∀ (x : α) (w : BWord (wLen x)), verif x w = true → R x (extract x w)

/-- Every `TFNPSearchProblem` trivially yields a `SearchNPProblem` (so deterministic `AVOID → TFNP`
would force `AVOID ∈ SearchNP`, explaining why the `GL '26` reduction to `TFNP` is randomized). -/
def tfnp_to_searchNP {α : Type} {β : α → Type} {R : (x : α) → β x → Prop}
    (T : TFNPSearchProblem α β R) : SearchNPProblem α β R where
  wLen := T.wLen
  verif := T.verif
  extract := T.extract
  complete x _ := T.total x
  sound := T.sound

/-- High-probability `(1 - ε)` randomized reduction from a search problem `(α, β, R)` to a
total `TFNP` search problem `(α', β', R')` over uniform coins `r : BWord (coinLen x)`. -/
structure RandomizedTFNPReduction (α : Type) (β : α → Type) (R : (x : α) → β x → Prop) where
  -- Coin length used by the randomized reducer.
  coinLen : α → Nat
  -- Reduced `TFNP` instance type.
  TargetInst : Type
  -- Target output type.
  TargetOut : TargetInst → Type
  -- Target `TFNP` relation.
  TargetRel : (u : TargetInst) → TargetOut u → Prop
  -- Witnessed target `TFNP` problem.
  targetTFNP : TFNPSearchProblem TargetInst TargetOut TargetRel
  -- Randomized instance generator `x, r ↦ u`.
  reduce : (x : α) → BWord (coinLen x) → TargetInst
  -- Deterministic post-processing `x, r, z ↦ y`.
  post : (x : α) → (r : BWord (coinLen x)) → TargetOut (reduce x r) → β x
  -- Error bound `ε` (`≤ 1 / 2`).
  err : ℚ
  -- Validity guarantee: except on `≤ err` fraction of coins `r`, every target solution yields `R x`.
  validProb : ∀ x : α,
    ((cFilter fun r : BWord (coinLen x) =>
      ∃ z : TargetOut (reduce x r),
        TargetRel (reduce x r) z ∧ ¬ R x (post x r z)).card : ℚ) /
          (2 ^ (coinLen x) : ℚ) ≤ err

/-- Explicit derandomization hypothesis replacing the inner Arthur₂ check of `SearchAMAProto`
by an `NP` witness (`prAM = prNP` / hitting-set derandomization), parameterized with explicit
totality and soundness over `r₁`. -/
structure SearchAMADerandSpec (α : Type) (β : α → Type) (R : (x : α) → β x → Prop)
    (M : SearchAMAProto α β R) : Type where
  -- Derandomized `NP` proof length replacing `r₂`.
  derandLen : α → Nat
  -- Deterministic `NP` verifier on `(x, r₁, w)`.
  derandVerif : (x : α) → BWord (M.r1Len x) → BWord (derandLen x) → Bool
  -- Output decoder from `(x, r₁, w)`.
  derandExtract : (x : α) → BWord (M.r1Len x) → BWord (derandLen x) → β x
  -- Totality over `(x, r₁)` (every first coin admits a `derandVerif` proof).
  total : ∀ (x : α) (r₁ : BWord (M.r1Len x)),
    ∃ w : BWord (derandLen x), derandVerif x r₁ w = true
  -- Derandomized soundness: at most `M.s` fraction of `r₁` allow a cheating witness `w`
  -- producing an invalid `R x (derandExtract x r₁ w)`.
  soundFrac : ∀ x : α,
    ((cFilter fun r₁ : BWord (M.r1Len x) =>
      ∃ w : BWord (derandLen x),
        derandVerif x r₁ w = true ∧ ¬ R x (derandExtract x r₁ w)).card : ℚ) /
          (2 ^ (M.r1Len x) : ℚ) ≤ M.s

/-- **Conditional `AVOID → TFNP` (`avoid_conditional_to_tfnp`):**
given any derandomization `SearchAMADerandSpec` for the `SearchAMA` protocol `avoid_stretch_searchAMA k`,
`stretchProd` range avoidance admits an explicit randomized reduction to `TFNP` succeeding
with probability `≥ 1 - 2 ^ (-k)`. -/
def avoid_conditional_to_tfnp (k : Nat)
    (H : SearchAMADerandSpec AvoidInst (fun inst => Fin k → BWord inst.outLen)
      (fun inst ys => ys ∉ stretchRangeFinset inst.circuit k) (avoid_stretch_searchAMA k)) :
    RandomizedTFNPReduction AvoidInst (fun inst => Fin k → BWord inst.outLen)
      (fun inst ys => ys ∉ stretchRangeFinset inst.circuit k) where
  coinLen inst := (avoid_stretch_searchAMA k).r1Len inst
  TargetInst := Σ inst : AvoidInst, BWord ((avoid_stretch_searchAMA k).r1Len inst)
  TargetOut p := BWord (H.derandLen p.1)
  TargetRel p w := H.derandVerif p.1 p.2 w = true
  targetTFNP :=
    { wLen := fun p => H.derandLen p.1
      verif := fun p w => H.derandVerif p.1 p.2 w
      extract := fun _ w => w
      total := fun p => H.total p.1 p.2
      sound := fun _ _ hw => hw }
  reduce inst r₁ := ⟨inst, r₁⟩
  post inst r₁ w := H.derandExtract inst r₁ w
  err := (1 / 2 : ℚ) ^ k
  validProb inst := by
    have hs := H.soundFrac inst
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hs
    exact_mod_cast Finset.card_le_card_of_injOn id
      (fun r₁ hr₁ => mem_cFilter.mpr (mem_cFilter.mp hr₁))
      (fun _ _ _ _ h => h)

/-! ### Section 5: Choice-Free `by decide` Witness on `c4Test` -/

/-- Concrete `1`-query `AM` completeness check on `c4Test` (`BWord 4 → BWord 5`):
for the all-zero `y₀ : BWord 5`, `c4Test` avoids `y₀` iff `(c4Test x ≠ y₀)` holds for all `x`,
and on `c4Test` every output `y` either has a preimage `x` or avoids `c4Test`. -/
theorem c4Test_oneQuery_cover_decide :
    (Finset.univ.filter fun y : BWord 5 =>
      y ∈ rangeFinset c4Test ∨ AvoidWitness c4Test y).card = 32 := by
  decide

end PNP.AvoidInAMIntersectCoAMTheorem
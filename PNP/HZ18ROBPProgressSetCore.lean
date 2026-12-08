/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG

/-!
# Hoza–Zuckerman (`2018`/`2020`) ROBP Reachability & Structural Progress-Set Lemma

This module formalizes the exact finite-probability reachability framework and structural
progress-set theorem (Lemma 2.1) of William M. Hoza and David Zuckerman (*Simple Optimal Hitting
Sets for Small-Success RL*, *FOCS* 2018, `doi:10.1109/focs.2018.00015`; *SIAM Journal on Computing*
49(4):811–820, 2020, `doi:10.1137/19m1268707`), operating directly on the repository's standard-order
layered read-once branching program type `PNP.NisanZuckermanBlockSourcePRG.ROBP` with exact
`ℚ`-valued uniform probabilities (`PNP.NisanZuckermanExtractorCore.Dist`).

## Main Contents

1. **Exact Layer-to-Layer Reachability & Acceptance Probabilities (`Section 1`):**
   - `reachProb M i j hij hj u v` (`p(u, v)` from layer `i` to layer `j`), `reachSetProb`
     (`p(u, V) = ∑_{v ∈ V} p(u, v)`), `setReachProb` (`p(W, V) = min_{u ∈ W} p(u, V)` matching
     Equation (2.4)), and `acceptProbFrom M i hi u` (`p(u, v*)`).
   - Exact one-step recurrence (`acceptProbFrom_step`), the at-most-doubling inequality
     `acceptProbFrom_ge_half_step` (`p(u, v*) ≥ p(u', v*) / 2`, Equation (2.7)), and the
     Chapman–Kolmogorov splitting identities (`reachProb_add`, `acceptProbFrom_split`).
2. **Unique Accepting Vertex Reduction (`Section 2`):**
   - `IsUniqueAccept M vStar` and the width-preserving, evaluation-preserving reduction
     `toUniqueAcceptROBP` (for `2 ≤ W`, `1 ≤ r`) collapsing arbitrary accepting predicates onto a
     single final-layer vertex `v*`.
3. **Structural Progress-Set Lemma (`Section 3`, Lemma 2.1):**
   - Discrete doubling-band intermediate value lemma (`exists_hit_doubling_band`) and the exact
     unlikely-band union bound (Equation (2.6)).
   - **Lemma 2.1 (`hz18_lemma2_1_progress_set` and `hz18_lemma2_1_unique_accept`):** for every
     width-`W`, length-`r` ROBP with `4 < r` and every non-final vertex `v` at layer `i < r`, there
     exist `1 ≤ h` (`i + h ≤ r`) and `Λ ⊆ Fin W` with `p(v, Λ) ≥ 2 / r²` and either
     `i + h = r ∧ Λ = acceptSet M` (respectively `Λ = {v*}`) or
     `∀ u ∈ Λ, p(u, v*) ≥ p(v, v*) · (r / 4)`.
   - Handles the `α = 0` case explicitly via `h = 1, Λ = Finset.univ` (`L_{i+1}`) without division
     or vacuous strict inequalities.
4. **Boundary & Tightness Counterexamples (`Section 4`):**
   - Explicit witnesses proving that `r ≤ 4` breaks the `r / 4 > 1` progress factor, that the
     `α = 0` branch is genuinely inhabited, and that widening the progress band upper cutoff from
     `α · (r / 2)` to `α · r` breaks the `< α` union bound.
-/

set_option autoImplicit false

namespace PNP.HZ18ROBPProgressSetCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG

/-! ## Section 1: Exact Layer-to-Layer Reachability & Acceptance Probabilities -/

section Reachability

/-- Set of accepting states at the final layer of `M : ROBP W r`. -/
def acceptSet {W r : Nat} (M : ROBP W r) : Finset (Fin W) :=
  Finset.univ.filter (fun s : Fin W => M.acc s = true)

/-- Membership characterization for `acceptSet M`. -/
@[simp] theorem mem_acceptSet {W r : Nat} (M : ROBP W r) (s : Fin W) :
    s ∈ acceptSet M ↔ M.acc s = true := by
  simp [acceptSet]

/-- Exact uniform reachability probability `p(u, v)` of transitioning from state `u` at layer `i`
to state `v` at layer `j` (`i ≤ j ≤ r`) in `M : ROBP W r`. -/
def reachProb {W r : Nat} (M : ROBP W r) (i j : Nat) (hij : i ≤ j) (hj : j ≤ r)
    (u v : Fin W) : ℚ :=
  probEvent (unifDist (Fin (j - i) → Bool))
    (fun bits => decide (robpRunFrom M u i (j - i) (by omega) bits = v))

/-- Exact uniform reachability probability `p(u, V) = ∑_{v ∈ V} p(u, v)` from state `u` at layer
`i` into target vertex set `V ⊆ L_j`. -/
def reachSetProb {W r : Nat} (M : ROBP W r) (i j : Nat) (hij : i ≤ j) (hj : j ≤ r)
    (u : Fin W) (V : Finset (Fin W)) : ℚ :=
  ∑ v ∈ V, reachProb M i j hij hj u v

/-- Minimum uniform reachability probability `p(S, V) = min_{u ∈ S} p(u, V)` over a nonempty source
set `S ⊆ L_i` into target set `V ⊆ L_j`, matching Equation (2.4) of Hoza–Zuckerman (`2020`). -/
def setReachProb {W r : Nat} (M : ROBP W r) (i j : Nat) (hij : i ≤ j) (hj : j ≤ r)
    (S : Finset (Fin W)) (hS : S.Nonempty) (V : Finset (Fin W)) : ℚ :=
  S.inf' hS (fun u => reachSetProb M i j hij hj u V)

/-- Exact uniform acceptance probability `p(u, v*)` when starting `M : ROBP W r` at layer `i` in
state `u` and reading `r - i` independent uniform bits. -/
def acceptProbFrom {W r : Nat} (M : ROBP W r) (i : Nat) (hi : i ≤ r) (u : Fin W) : ℚ :=
  probEvent (unifDist (Fin (r - i) → Bool))
    (fun bits => M.acc (robpRunFrom M u i (r - i) (by omega) bits))

/-- Proof irrelevance for `robpRunFrom` in its length bound `hk`. -/
theorem robpRunFrom_proof_irrel {W r : Nat} (M : ROBP W r) (s : Fin W) (k m : Nat)
    (hk₁ hk₂ : k + m ≤ r) (bits : Fin m → Bool) :
    robpRunFrom M s k m hk₁ bits = robpRunFrom M s k m hk₂ bits := rfl

/-- Cast lemma for `robpRunFrom` along an equality of starting layers `k₁ = k₂`. -/
theorem robpRunFrom_congr_start {W r : Nat} (M : ROBP W r) (s : Fin W)
    {k₁ k₂ : Nat} (hk : k₁ = k₂) (m : Nat) (h1 : k₁ + m ≤ r) (bits : Fin m → Bool) :
    robpRunFrom M s k₁ m h1 bits = robpRunFrom M s k₂ m (hk ▸ h1) bits := by
  subst hk
  rfl

/-- Cast lemma for `robpRunFrom` along an equality of step counts `m₁ = m₂`. -/
theorem robpRunFrom_congr_len {W r : Nat} (M : ROBP W r) (s : Fin W) (k : Nat)
    {m₁ m₂ : Nat} (hm : m₁ = m₂) (hk₁ : k + m₁ ≤ r) (bits : Fin m₁ → Bool) :
    robpRunFrom M s k m₁ hk₁ bits =
      robpRunFrom M s k m₂ (hm ▸ hk₁) (fun t => bits ⟨t.1, hm ▸ t.isLt⟩) := by
  subst hm
  rfl

/-- One-step left unfolding of `robpRunFrom`: reading `1 + m` bits from layer `k` first steps on
bit `0` at layer `k` and then reads the remaining `m` bits from layer `k + 1`. -/
theorem robpRunFrom_one_add {W r : Nat} (M : ROBP W r) (s : Fin W) (k m : Nat)
    (hk : k + (1 + m) ≤ r) (bits : Fin (1 + m) → Bool) :
    robpRunFrom M s k (1 + m) hk bits =
      robpRunFrom M (M.step ⟨k, by omega⟩ s (bits ⟨0, by omega⟩)) (k + 1) m (by omega)
        (fun t => bits ⟨1 + t.1, by omega⟩) := by
  have h := robpRunFrom_add M s k 1 m hk bits
  rw [h]
  rfl

/-- Cast lemma for `reachSetProb` along an equality of target layers `j₁ = j₂`. -/
theorem reachSetProb_congr_right {W r : Nat} (M : ROBP W r) (i : Nat) {j₁ j₂ : Nat}
    (hj : j₁ = j₂) (h1 : i ≤ j₁) (h2 : j₁ ≤ r) (u : Fin W) (V : Finset (Fin W)) :
    reachSetProb M i j₁ h1 h2 u V = reachSetProb M i j₂ (hj ▸ h1) (hj ▸ h2) u V := by
  subst hj
  rfl

/-- Cast lemma for `acceptProbFrom` along an equality of layer indices `i₁ = i₂`. -/
theorem acceptProbFrom_congr {W r : Nat} (M : ROBP W r) {i₁ i₂ : Nat}
    (hi : i₁ = i₂) (h1 : i₁ ≤ r) (u : Fin W) :
    acceptProbFrom M i₁ h1 u = acceptProbFrom M i₂ (hi ▸ h1) u := by
  subst hi
  rfl

/-- `reachProb` is nonnegative. -/
theorem reachProb_nonneg {W r : Nat} (M : ROBP W r) (i j : Nat) (hij : i ≤ j) (hj : j ≤ r)
    (u v : Fin W) : 0 ≤ reachProb M i j hij hj u v :=
  probEvent_nonneg _ _

/-- `reachProb` is at most `1`. -/
theorem reachProb_le_one {W r : Nat} (M : ROBP W r) (i j : Nat) (hij : i ≤ j) (hj : j ≤ r)
    (u v : Fin W) : reachProb M i j hij hj u v ≤ 1 :=
  probEvent_le_one _ _

/-- `reachSetProb` equals the exact `probEvent` of landing in `V`. -/
theorem reachSetProb_eq_probEvent {W r : Nat} (M : ROBP W r) (i j : Nat) (hij : i ≤ j)
    (hj : j ≤ r) (u : Fin W) (V : Finset (Fin W)) :
    reachSetProb M i j hij hj u V =
      probEvent (unifDist (Fin (j - i) → Bool))
        (fun bits => decide (robpRunFrom M u i (j - i) (by omega) bits ∈ V)) := by
  unfold reachSetProb reachProb probEvent
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bits _ => ?_
  by_cases hmem : robpRunFrom M u i (j - i) (by omega) bits ∈ V
  · simp only [decide_eq_true_eq, hmem, ↓reduceIte]
    rw [Finset.sum_ite_eq V (robpRunFrom M u i (j - i) (by omega) bits)
      (fun _ => (unifDist (Fin (j - i) → Bool)).p bits)]
    simp [hmem]
  · simp only [decide_eq_true_eq, hmem, ↓reduceIte]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hne : robpRunFrom M u i (j - i) (by omega) bits ≠ v := fun heq => hmem (heq ▸ hv)
    simp [hne]

/-- `reachSetProb` is nonnegative. -/
theorem reachSetProb_nonneg {W r : Nat} (M : ROBP W r) (i j : Nat) (hij : i ≤ j) (hj : j ≤ r)
    (u : Fin W) (V : Finset (Fin W)) : 0 ≤ reachSetProb M i j hij hj u V := by
  rw [reachSetProb_eq_probEvent]
  exact probEvent_nonneg _ _

/-- `reachSetProb` is at most `1`. -/
theorem reachSetProb_le_one {W r : Nat} (M : ROBP W r) (i j : Nat) (hij : i ≤ j) (hj : j ≤ r)
    (u : Fin W) (V : Finset (Fin W)) : reachSetProb M i j hij hj u V ≤ 1 := by
  rw [reachSetProb_eq_probEvent]
  exact probEvent_le_one _ _

/-- Total reachability probability across the entire layer `L_j` equals `1`. -/
theorem reachSetProb_univ {W r : Nat} (M : ROBP W r) (i j : Nat) (hij : i ≤ j) (hj : j ≤ r)
    (u : Fin W) : reachSetProb M i j hij hj u Finset.univ = 1 := by
  rw [reachSetProb_eq_probEvent]
  unfold probEvent
  simp only [Finset.mem_univ, decide_true, ↓reduceIte]
  exact (unifDist (Fin (j - i) → Bool)).sum_one

/-- Sum of `reachProb M i j hij hj u v` over all `v : Fin W` equals `1`. -/
theorem sum_reachProb_eq_one {W r : Nat} (M : ROBP W r) (i j : Nat) (hij : i ≤ j) (hj : j ≤ r)
    (u : Fin W) : ∑ v : Fin W, reachProb M i j hij hj u v = 1 :=
  reachSetProb_univ M i j hij hj u

/-- `reachSetProb` on a singleton `{v}` equals `reachProb` to `v`. -/
@[simp] theorem reachSetProb_singleton {W r : Nat} (M : ROBP W r) (i j : Nat) (hij : i ≤ j)
    (hj : j ≤ r) (u v : Fin W) :
    reachSetProb M i j hij hj u {v} = reachProb M i j hij hj u v := by
  simp [reachSetProb]

/-- Lower-bound characterization of `setReachProb` (`p(S, V) ≥ c ↔ ∀ u ∈ S, p(u, V) ≥ c`). -/
theorem le_setReachProb_iff {W r : Nat} (M : ROBP W r) (i j : Nat) (hij : i ≤ j) (hj : j ≤ r)
    (S : Finset (Fin W)) (hS : S.Nonempty) (V : Finset (Fin W)) (c : ℚ) :
    c ≤ setReachProb M i j hij hj S hS V ↔ ∀ u ∈ S, c ≤ reachSetProb M i j hij hj u V := by
  simp [setReachProb, Finset.le_inf'_iff]

/-- `acceptProbFrom` equals `reachSetProb` into `acceptSet M`. -/
theorem acceptProbFrom_eq_reachSetProb {W r : Nat} (M : ROBP W r) (i : Nat) (hi : i ≤ r)
    (u : Fin W) :
    acceptProbFrom M i hi u = reachSetProb M i r hi le_rfl u (acceptSet M) := by
  rw [reachSetProb_eq_probEvent]
  unfold acceptProbFrom
  congr 1
  funext bits
  simp [acceptSet]

/-- `acceptProbFrom` is nonnegative. -/
theorem acceptProbFrom_nonneg {W r : Nat} (M : ROBP W r) (i : Nat) (hi : i ≤ r) (u : Fin W) :
    0 ≤ acceptProbFrom M i hi u :=
  probEvent_nonneg _ _

/-- `acceptProbFrom` is at most `1`. -/
theorem acceptProbFrom_le_one {W r : Nat} (M : ROBP W r) (i : Nat) (hi : i ≤ r) (u : Fin W) :
    acceptProbFrom M i hi u ≤ 1 :=
  probEvent_le_one _ _

/-- At the final layer `r`, `acceptProbFrom M r le_rfl u` is `1` if `M.acc u = true` and `0`
otherwise. -/
theorem acceptProbFrom_final {W r : Nat} (M : ROBP W r) (u : Fin W) :
    acceptProbFrom M r le_rfl u = if M.acc u = true then 1 else 0 := by
  unfold acceptProbFrom probEvent
  have hsub : r - r = 0 := Nat.sub_self r
  have hcard : Fintype.card (Fin (r - r) → Bool) = 1 := by
    rw [hsub]; simp
  have hval : ∀ bits : Fin (r - r) → Bool,
      M.acc (robpRunFrom M u r (r - r) (by omega) bits) = M.acc u := by
    intro bits
    rw [robpRunFrom_congr_len M u r hsub]
    rfl
  simp_rw [hval, unifDist_apply, hcard, Nat.cast_one, inv_one]
  rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]

/-- At layer `0` from `M.start`, `acceptProbFrom` equals `robpProb M (unifDist (Fin r → Bool))`. -/
theorem acceptProbFrom_zero_eq_robpProb {W r : Nat} (M : ROBP W r) :
    acceptProbFrom M 0 (Nat.zero_le r) M.start = robpProb M (unifDist (Fin r → Bool)) := by
  unfold acceptProbFrom robpProb robpEval
  rfl

/-- Bijection splitting `Fin (a + b) → Bool` into `(Fin a → Bool) × (Fin b → Bool)`. -/
def splitAddBitsEquiv (a b : Nat) :
    (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun := splitAddBits
  invFun pr i :=
    if h : i.1 < a then pr.1 ⟨i.1, h⟩ else pr.2 ⟨i.1 - a, by omega⟩
  left_inv x := by
    funext i
    dsimp only [splitAddBits]
    by_cases h : i.1 < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  right_inv pr := by
    rcases pr with ⟨x, y⟩
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · dsimp only [splitAddBits]
      simp [i.isLt]
    · dsimp only [splitAddBits]
      have hnot : ¬ a + j.1 < a := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega

/-- Exact expectation splitting across `a + b` independent uniform bits. -/
theorem unif_sum_splitAdd (a b : Nat) (f : (Fin (a + b) → Bool) → ℚ) :
    (∑ x : Fin (a + b) → Bool, (unifDist (Fin (a + b) → Bool)).p x * f x) =
      ∑ x₁ : Fin a → Bool, (unifDist (Fin a → Bool)).p x₁ *
        ∑ x₂ : Fin b → Bool, (unifDist (Fin b → Bool)).p x₂ *
          f ((splitAddBitsEquiv a b).symm (x₁, x₂)) := by
  have hbij := (splitAddBitsEquiv a b).symm.bijective
  have hsum := Fintype.sum_bijective (splitAddBitsEquiv a b).symm hbij
    (fun pr : (Fin a → Bool) × (Fin b → Bool) =>
      (unifDist (Fin (a + b) → Bool)).p ((splitAddBitsEquiv a b).symm pr) *
        f ((splitAddBitsEquiv a b).symm pr))
    (fun x : Fin (a + b) → Bool => (unifDist (Fin (a + b) → Bool)).p x * f x)
    (fun _ => rfl)
  rw [← hsum, Fintype.sum_prod_type]
  have hcard : (Fintype.card (Fin (a + b) → Bool) : ℚ) =
      (Fintype.card (Fin a → Bool) : ℚ) * (Fintype.card (Fin b → Bool) : ℚ) := by
    simp [Fintype.card_pi, Fintype.card_bool, pow_add]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  simp only [unifDist_apply, hcard, mul_inv]
  ring

/-- **Chapman–Kolmogorov Identity for Reachability (`reachProb_add`):**
for `i ≤ j ≤ k ≤ r`, `p(u, w) = ∑_{v : Fin W} p(u, v) * p(v, w)`. -/
theorem reachProb_add {W r : Nat} (M : ROBP W r) (i j k : Nat)
    (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ r) (u w : Fin W) :
    reachProb M i k (le_trans hij hjk) hk u w =
      ∑ v : Fin W, reachProb M i j hij (le_trans hjk hk) u v *
        reachProb M j k hjk hk v w := by
  unfold reachProb probEvent
  have hlen : k - i = (j - i) + (k - j) := by omega
  let eCast : (Fin ((j - i) + (k - j)) → Bool) ≃ (Fin (k - i) → Bool) :=
    Equiv.piCongrLeft' (fun _ => Bool) (finCongr hlen).symm
  have hLHS :
      (∑ bits : Fin (k - i) → Bool,
        if decide (robpRunFrom M u i (k - i) (by omega) bits = w) = true then
          (unifDist (Fin (k - i) → Bool)).p bits
        else 0) =
      ∑ bits : Fin ((j - i) + (k - j)) → Bool,
        (unifDist (Fin ((j - i) + (k - j)) → Bool)).p bits *
          if robpRunFrom M u i ((j - i) + (k - j)) (by omega) bits = w then 1 else 0 := by
    have hbij := eCast.bijective
    have hsum := Fintype.sum_bijective eCast hbij
      (fun bits : Fin ((j - i) + (k - j)) → Bool =>
        if decide (robpRunFrom M u i (k - i) (by omega) (eCast bits) = w) = true then
          (unifDist (Fin (k - i) → Bool)).p (eCast bits)
        else 0)
      (fun bits : Fin (k - i) → Bool =>
        if decide (robpRunFrom M u i (k - i) (by omega) bits = w) = true then
          (unifDist (Fin (k - i) → Bool)).p bits
        else 0)
      (fun _ => rfl)
    rw [← hsum]
    have hcard : Fintype.card (Fin (k - i) → Bool) =
        Fintype.card (Fin ((j - i) + (k - j)) → Bool) := by
      simp [hlen]
    refine Finset.sum_congr rfl fun bits _ => ?_
    have hrun : robpRunFrom M u i (k - i) (by omega) (eCast bits) =
        robpRunFrom M u i ((j - i) + (k - j)) (by omega) bits := by
      rw [robpRunFrom_congr_len M u i hlen]
      congr 1
    rw [hrun]
    simp only [unifDist_apply, hcard, decide_eq_true_eq]
    split_ifs <;> ring
  rw [hLHS, unif_sum_splitAdd]
  have hsplit : ∀ (x₁ : Fin (j - i) → Bool) (x₂ : Fin (k - j) → Bool),
      robpRunFrom M u i ((j - i) + (k - j)) (by omega)
        ((splitAddBitsEquiv (j - i) (k - j)).symm (x₁, x₂)) =
      robpRunFrom M (robpRunFrom M u i (j - i) (by omega) x₁) j (k - j) (by omega) x₂ := by
    intro x₁ x₂
    rw [robpRunFrom_add]
    have hpair := (splitAddBitsEquiv (j - i) (k - j)).apply_symm_apply (x₁, x₂)
    have h1 : (splitAddBits ((splitAddBitsEquiv (j - i) (k - j)).symm (x₁, x₂))).1 = x₁ :=
      congrArg Prod.fst hpair
    have h2 : (splitAddBits ((splitAddBitsEquiv (j - i) (k - j)).symm (x₁, x₂))).2 = x₂ :=
      congrArg Prod.snd hpair
    rw [h1, h2]
    exact robpRunFrom_congr_start M (robpRunFrom M u i (j - i) (by omega) x₁)
      (by omega : i + (j - i) = j) (k - j) (by omega) x₂
  simp_rw [hsplit]
  have hRHS : ∀ v : Fin W,
      (∑ x₁ : Fin (j - i) → Bool,
        if decide (robpRunFrom M u i (j - i) (by omega) x₁ = v) = true then
          (unifDist (Fin (j - i) → Bool)).p x₁
        else 0) *
      (∑ x₂ : Fin (k - j) → Bool,
        if decide (robpRunFrom M v j (k - j) (by omega) x₂ = w) = true then
          (unifDist (Fin (k - j) → Bool)).p x₂
        else 0) =
      ∑ x₁ : Fin (j - i) → Bool,
        if robpRunFrom M u i (j - i) (by omega) x₁ = v then
          (unifDist (Fin (j - i) → Bool)).p x₁ *
            ∑ x₂ : Fin (k - j) → Bool, (unifDist (Fin (k - j) → Bool)).p x₂ *
              if robpRunFrom M (robpRunFrom M u i (j - i) (by omega) x₁) j (k - j) (by omega) x₂ = w
              then 1 else 0
        else 0 := by
    intro v
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    by_cases hv : robpRunFrom M u i (j - i) (by omega) x₁ = v
    · simp only [hv, decide_eq_true_eq, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      split_ifs <;> ring
    · simp [hv]
  simp_rw [hRHS]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (robpRunFrom M u i (j - i) (by omega) x₁)]
  simp

/-- **Chapman–Kolmogorov Splitting for Acceptance Probability (`acceptProbFrom_split`):**
for `i ≤ j ≤ r`, `p(u, v*) = ∑_{v : Fin W} p(u, v) · p(v, v*)`. -/
theorem acceptProbFrom_split {W r : Nat} (M : ROBP W r) (i j : Nat) (hij : i ≤ j) (hj : j ≤ r)
    (u : Fin W) :
    acceptProbFrom M i (le_trans hij hj) u =
      ∑ v : Fin W, reachProb M i j hij hj u v * acceptProbFrom M j hj v := by
  rw [acceptProbFrom_eq_reachSetProb]
  unfold reachSetProb
  have hstep : ∀ w ∈ acceptSet M,
      reachProb M i r (le_trans hij hj) le_rfl u w =
        ∑ v : Fin W, reachProb M i j hij hj u v * reachProb M j r hj le_rfl v w :=
    fun w _ => reachProb_add M i j r hij hj le_rfl u w
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, acceptProbFrom_eq_reachSetProb]
  rfl

/-- One-step reachability probability from layer `i` to `i + 1` averages the `false` and `true`
outgoing transitions equally with weight `1 / 2`. -/
theorem reachProb_one_step {W r : Nat} (M : ROBP W r) (i : Nat) (hi : i < r) (u v : Fin W) :
    reachProb M i (i + 1) (Nat.le_succ i) hi u v =
      (if M.step ⟨i, hi⟩ u false = v then (1 : ℚ) / 2 else 0) +
      (if M.step ⟨i, hi⟩ u true = v then (1 : ℚ) / 2 else 0) := by
  unfold reachProb probEvent
  have h1 : i + 1 - i = 1 := by omega
  let eBool : Bool ≃ (Fin (i + 1 - i) → Bool) :=
    { toFun := fun b _ => b
      invFun := fun f => f ⟨0, by omega⟩
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun t => by
        have ht : t = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [ht] }
  have hsum := Fintype.sum_bijective eBool eBool.bijective
    (fun b : Bool =>
      if decide (robpRunFrom M u i (i + 1 - i) (by omega) (eBool b) = v) = true then
        (unifDist (Fin (i + 1 - i) → Bool)).p (eBool b)
      else 0)
    (fun bits : Fin (i + 1 - i) → Bool =>
      if decide (robpRunFrom M u i (i + 1 - i) (by omega) bits = v) = true then
        (unifDist (Fin (i + 1 - i) → Bool)).p bits
      else 0)
    (fun _ => rfl)
  rw [← hsum, Fintype.sum_bool]
  have hcard : Fintype.card (Fin (i + 1 - i) → Bool) = 2 := by
    rw [h1]; simp
  have hrun : ∀ b : Bool,
      robpRunFrom M u i (i + 1 - i) (by omega) (eBool b) = M.step ⟨i, hi⟩ u b := by
    intro b
    rw [robpRunFrom_congr_len M u i h1]
    rfl
  simp only [hrun, unifDist_apply, hcard, Nat.cast_ofNat, decide_eq_true_eq]
  rw [add_comm]
  split_ifs <;> norm_num

/-- **Exact One-Step Acceptance Recurrence (`acceptProbFrom_step`):**
for `i < r`, `p(u, v*) = (1/2) * p(step(i, u, false), v*) + (1/2) * p(step(i, u, true), v*)`. -/
theorem acceptProbFrom_step {W r : Nat} (M : ROBP W r) (i : Nat) (hi : i < r) (u : Fin W) :
    acceptProbFrom M i (Nat.le_of_lt hi) u =
      ((1 : ℚ) / 2) * acceptProbFrom M (i + 1) hi (M.step ⟨i, hi⟩ u false) +
      ((1 : ℚ) / 2) * acceptProbFrom M (i + 1) hi (M.step ⟨i, hi⟩ u true) := by
  rw [acceptProbFrom_split M i (i + 1) (Nat.le_succ i) hi u]
  simp_rw [reachProb_one_step M i hi u, add_mul, Finset.sum_add_distrib]
  have hsum : ∀ b : Bool,
      (∑ v : Fin W, (if M.step ⟨i, hi⟩ u b = v then (1 : ℚ) / 2 else 0) *
        acceptProbFrom M (i + 1) hi v) =
      ((1 : ℚ) / 2) * acceptProbFrom M (i + 1) hi (M.step ⟨i, hi⟩ u b) := by
    intro b
    have hite : ∀ v : Fin W,
        (if M.step ⟨i, hi⟩ u b = v then (1 : ℚ) / 2 else 0) * acceptProbFrom M (i + 1) hi v =
        if M.step ⟨i, hi⟩ u b = v then ((1 : ℚ) / 2) * acceptProbFrom M (i + 1) hi v else 0 := by
      intro v; split_ifs <;> ring
    simp_rw [hite]
    rw [Finset.sum_ite_eq Finset.univ (M.step ⟨i, hi⟩ u b)]
    simp
  rw [hsum false, hsum true]

/-- **Equation (2.7) At-Most-Doubling Inequality (`acceptProbFrom_ge_half_step`):**
for every outneighbor `u' = M.step ⟨i, hi⟩ u b` of `u`,
`p(u, v*) ≥ p(u', v*) / 2`, equivalently `p(u', v*) ≤ 2 · p(u, v*)`. -/
theorem acceptProbFrom_ge_half_step {W r : Nat} (M : ROBP W r) (i : Nat) (hi : i < r)
    (u : Fin W) (b : Bool) :
    acceptProbFrom M (i + 1) hi (M.step ⟨i, hi⟩ u b) / 2 ≤
      acceptProbFrom M i (Nat.le_of_lt hi) u := by
  rw [acceptProbFrom_step M i hi u]
  have h0 := acceptProbFrom_nonneg M (i + 1) hi (M.step ⟨i, hi⟩ u false)
  have h1 := acceptProbFrom_nonneg M (i + 1) hi (M.step ⟨i, hi⟩ u true)
  cases b <;> linarith

end Reachability

/-! ## Section 2: Unique Accepting Vertex Reduction -/

section UniqueAccept

/-- Predicate asserting that `vStar : Fin W` is the unique accepting state of `M : ROBP W r`. -/
def IsUniqueAccept {W r : Nat} (M : ROBP W r) (vStar : Fin W) : Prop :=
  ∀ s : Fin W, M.acc s = decide (s = vStar)

/-- For a unique-accept ROBP with accepting state `vStar`, `acceptSet M = {vStar}`. -/
theorem acceptSet_eq_singleton_of_unique {W r : Nat} {M : ROBP W r} {vStar : Fin W}
    (hU : IsUniqueAccept M vStar) :
    acceptSet M = {vStar} := by
  ext s
  simp [acceptSet, hU s]

/-- Width-preserving reduction collapsing any `ROBP W r` (`2 ≤ W`) to an equivalent `ROBP W r`
whose unique accepting state is `⟨1, by omega⟩`, by redirecting the final layer's transitions to
`⟨1, _⟩` (accept) or `⟨0, _⟩` (reject). -/
def toUniqueAcceptROBP {W r : Nat} (hW : 2 ≤ W) (M : ROBP W r) : ROBP W r where
  start := M.start
  step i s b :=
    if i.1 + 1 = r then
      if M.acc (M.step i s b) then ⟨1, by omega⟩ else ⟨0, by omega⟩
    else
      M.step i s b
  acc s := decide (s = ⟨1, by omega⟩)

/-- `toUniqueAcceptROBP` has unique accepting state `⟨1, by omega⟩`. -/
theorem toUniqueAcceptROBP_isUniqueAccept {W r : Nat} (hW : 2 ≤ W) (M : ROBP W r) :
    IsUniqueAccept (toUniqueAcceptROBP hW M) ⟨1, by omega⟩ :=
  fun _ => rfl

/-- Before the final step `r - 1`, `toUniqueAcceptROBP` follows the exact same state trajectory as
`M`. -/
theorem toUniqueAcceptROBP_runFrom_prefix {W r : Nat} (hW : 2 ≤ W) (M : ROBP W r) :
    ∀ (m : Nat) (hm : 0 + m ≤ r - 1) (bits : Fin m → Bool),
      robpRunFrom (toUniqueAcceptROBP hW M) M.start 0 m (by omega) bits =
        robpRunFrom M M.start 0 m (by omega) bits
  | 0, _, _ => rfl
  | m + 1, hm, bits => by
      dsimp only [robpRunFrom]
      rw [toUniqueAcceptROBP_runFrom_prefix hW M m (by omega)]
      dsimp only [toUniqueAcceptROBP]
      have hne : m + 1 ≠ r := by omega
      simp [hne]

/-- `toUniqueAcceptROBP` computes the exact same Boolean function as `M` on every input `x`. -/
theorem toUniqueAcceptROBP_eval_eq {W r : Nat} (hW : 2 ≤ W) (hr : 1 ≤ r) (M : ROBP W r)
    (x : Fin r → Bool) :
    robpEval (toUniqueAcceptROBP hW M) x = robpEval M x := by
  unfold robpEval
  have hr_eq : r = (r - 1) + 1 := by omega
  rw [robpRunFrom_congr_len (toUniqueAcceptROBP hW M) _ 0 hr_eq,
    robpRunFrom_congr_len M _ 0 hr_eq]
  dsimp only [robpRunFrom]
  have hpref := toUniqueAcceptROBP_runFrom_prefix hW M (r - 1) (by omega)
    (fun i => x ⟨i.1, by omega⟩)
  change (toUniqueAcceptROBP hW M).acc
    ((toUniqueAcceptROBP hW M).step ⟨0 + (r - 1), by omega⟩
      (robpRunFrom (toUniqueAcceptROBP hW M) M.start 0 (r - 1) (by omega)
        (fun i => x ⟨i.1, by omega⟩))
      (x ⟨r - 1, by omega⟩)) =
    M.acc (M.step ⟨0 + (r - 1), by omega⟩
      (robpRunFrom M M.start 0 (r - 1) (by omega) (fun i => x ⟨i.1, by omega⟩))
      (x ⟨r - 1, by omega⟩))
  rw [hpref]
  dsimp only [toUniqueAcceptROBP]
  have hlast : r - 1 + 1 = r := by omega
  simp only [Nat.zero_add, hlast, ↓reduceIte]
  cases h : M.acc (M.step ⟨r - 1, by omega⟩
      (robpRunFrom M M.start 0 (r - 1) (by omega) (fun i => x ⟨i.1, by omega⟩))
      (x ⟨r - 1, by omega⟩))
  · simp [Fin.ext_iff]
  · simp

/-- `toUniqueAcceptROBP` preserves acceptance probability under every input distribution `D`. -/
theorem toUniqueAcceptROBP_prob_eq {W r : Nat} (hW : 2 ≤ W) (hr : 1 ≤ r) (M : ROBP W r)
    (D : Dist (Fin r → Bool)) :
    robpProb (toUniqueAcceptROBP hW M) D = robpProb M D := by
  unfold robpProb
  congr 1
  funext x
  exact toUniqueAcceptROBP_eval_eq hW hr M x

end UniqueAccept

/-! ## Section 3: Hoza–Zuckerman Lemma 2.1 — Structural Progress-Set Theorem -/

section ProgressSet

/-- **Discrete Doubling-Band Intermediate Value Lemma (`exists_hit_doubling_band`):**
if a finite sequence `a : Fin (m + 1) → ℚ` starts below `L > 0`, ends at or above `2 * L`, and
at most doubles in every step (`a (k + 1) ≤ 2 * a k`), then some positive step `k + 1` lands in
the closed band `[L, 2 * L]`. -/
theorem exists_hit_doubling_band {m : Nat} (a : Fin (m + 1) → ℚ) {L : ℚ}
    (hL : 0 < L) (h0 : a ⟨0, by omega⟩ < L) (hm : 2 * L ≤ a ⟨m, by omega⟩)
    (hstep : ∀ k : Fin m, a ⟨k.1 + 1, by omega⟩ ≤ 2 * a ⟨k.1, by omega⟩) :
    ∃ k : Fin m, L ≤ a ⟨k.1 + 1, by omega⟩ ∧ a ⟨k.1 + 1, by omega⟩ ≤ 2 * L := by
  let P : Nat → Prop := fun t => ∃ ht : t ≤ m, L ≤ a ⟨t, by omega⟩
  classical
  have hex : ∃ t, P t := ⟨m, le_rfl, by linarith⟩
  let t₀ := Nat.find hex
  have ht₀_spec : P t₀ := Nat.find_spec hex
  rcases ht₀_spec with ⟨ht₀_le, ht₀_ge⟩
  have ht₀_pos : 0 < t₀ := by
    by_contra h0'
    have hz : t₀ = 0 := by omega
    have hidx : (⟨t₀, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext hz
    rw [hidx] at ht₀_ge
    linarith
  have hprev_not : ¬ P (t₀ - 1) := Nat.find_min hex (by omega)
  have hprev_lt : a ⟨t₀ - 1, by omega⟩ < L := by
    by_contra hge
    exact hprev_not ⟨by omega, not_lt.mp hge⟩
  let k : Fin m := ⟨t₀ - 1, by omega⟩
  have hk1 : (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) = ⟨t₀, by omega⟩ := by
    apply Fin.ext
    dsimp only [k]
    omega
  refine ⟨k, ?_, ?_⟩
  · rwa [hk1]
  · rw [hk1]
    have hs := hstep k
    rw [hk1] at hs
    have hprev_eq : (⟨k.1, by omega⟩ : Fin (m + 1)) = ⟨t₀ - 1, by omega⟩ := rfl
    rw [hprev_eq] at hs
    linarith

/-- Finite union bound for `probEvent`: if `E x = true` implies `∃ k : Fin m, F k x = true`,
then `probEvent D E ≤ ∑ k : Fin m, probEvent D (F k)`. -/
theorem probEvent_union_fin {α : Type} [Fintype α] {m : Nat} (D : Dist α)
    (E : α → Bool) (F : Fin m → α → Bool)
    (hcover : ∀ x : α, E x = true → ∃ k : Fin m, F k x = true) :
    probEvent D E ≤ ∑ k : Fin m, probEvent D (F k) := by
  unfold probEvent
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  cases hEx : E x with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Finset.sum_nonneg fun k _ => by
        split_ifs
        · exact D.nonneg x
        · exact le_rfl
  | true =>
      simp only [↓reduceIte]
      obtain ⟨k₀, hk₀⟩ := hcover x hEx
      have hterm : D.p x = (if F k₀ x = true then D.p x else 0) := by simp [hk₀]
      calc
        D.p x = (if F k₀ x = true then D.p x else 0) := hterm
        _ ≤ ∑ k : Fin m, if F k x = true then D.p x else 0 :=
              Finset.single_le_sum
                (f := fun k : Fin m => if F k x = true then D.p x else 0)
                (fun k _ => by split_ifs; exact D.nonneg x; exact le_rfl)
                (Finset.mem_univ k₀)

/-- Progress band `Λ_j = {u ∈ L_j : α · (r/4) ≤ p(u, v*) ≤ α · (r/2)}` at layer `j` relative to
source vertex `v` at layer `i` (Hoza–Zuckerman Equation (2.5)). -/
def progressBand {W r : Nat} (M : ROBP W r) (i : Nat) (hi : i ≤ r) (v : Fin W)
    (j : Nat) (hj : j ≤ r) : Finset (Fin W) :=
  let α := acceptProbFrom M i hi v
  Finset.univ.filter fun u : Fin W =>
    α * ((r : ℚ) / 4) ≤ acceptProbFrom M j hj u ∧
      acceptProbFrom M j hj u ≤ α * ((r : ℚ) / 2)

/-- Exact membership characterization for `progressBand`. -/
theorem mem_progressBand {W r : Nat} (M : ROBP W r) (i : Nat) (hi : i ≤ r) (v : Fin W)
    (j : Nat) (hj : j ≤ r) (u : Fin W) :
    u ∈ progressBand M i hi v j hj ↔
      acceptProbFrom M i hi v * ((r : ℚ) / 4) ≤ acceptProbFrom M j hj u ∧
        acceptProbFrom M j hj u ≤ acceptProbFrom M i hi v * ((r : ℚ) / 2) := by
  simp [progressBand]

/-- Exact probability that a uniform `(r - i)`-bit suffix starting from `(i, v)` passes through
subset `S ⊆ L_j` at layer `j` (`i ≤ j ≤ r`) and ultimately accepts at layer `r`. -/
theorem prob_pass_through_and_accept {W r : Nat} (M : ROBP W r) (i j : Nat)
    (hij : i ≤ j) (hj : j ≤ r) (v : Fin W) (S : Finset (Fin W)) :
    probEvent (unifDist (Fin (r - i) → Bool))
      (fun bits =>
        decide (robpRunFrom M v i (j - i) (by omega)
          (fun t => bits ⟨t.1, by omega⟩) ∈ S) &&
        M.acc (robpRunFrom M v i (r - i) (by omega) bits)) =
      ∑ u ∈ S, reachProb M i j hij hj v u * acceptProbFrom M j hj u := by
  unfold probEvent
  have hlen : r - i = (j - i) + (r - j) := by omega
  let eCast : (Fin ((j - i) + (r - j)) → Bool) ≃ (Fin (r - i) → Bool) :=
    Equiv.piCongrLeft' (fun _ => Bool) (finCongr hlen).symm
  have hLHS :
      (∑ bits : Fin (r - i) → Bool,
        if (decide (robpRunFrom M v i (j - i) (by omega)
            (fun t => bits ⟨t.1, by omega⟩) ∈ S) &&
          M.acc (robpRunFrom M v i (r - i) (by omega) bits)) = true then
          (unifDist (Fin (r - i) → Bool)).p bits
        else 0) =
      ∑ bits : Fin ((j - i) + (r - j)) → Bool,
        (unifDist (Fin ((j - i) + (r - j)) → Bool)).p bits *
          if (robpRunFrom M v i (j - i) (by omega) (splitAddBits bits).1 ∈ S ∧
            M.acc (robpRunFrom M v i ((j - i) + (r - j)) (by omega) bits) = true)
          then 1 else 0 := by
    have hsum := Fintype.sum_bijective eCast eCast.bijective
      (fun bits : Fin ((j - i) + (r - j)) → Bool =>
        if (decide (robpRunFrom M v i (j - i) (by omega)
            (fun t => eCast bits ⟨t.1, by omega⟩) ∈ S) &&
          M.acc (robpRunFrom M v i (r - i) (by omega) (eCast bits))) = true then
          (unifDist (Fin (r - i) → Bool)).p (eCast bits)
        else 0)
      (fun bits : Fin (r - i) → Bool =>
        if (decide (robpRunFrom M v i (j - i) (by omega)
            (fun t => bits ⟨t.1, by omega⟩) ∈ S) &&
          M.acc (robpRunFrom M v i (r - i) (by omega) bits)) = true then
          (unifDist (Fin (r - i) → Bool)).p bits
        else 0)
      (fun _ => rfl)
    rw [← hsum]
    have hcard : Fintype.card (Fin (r - i) → Bool) =
        Fintype.card (Fin ((j - i) + (r - j)) → Bool) := by
      simp [hlen]
    refine Finset.sum_congr rfl fun bits _ => ?_
    have hrun1 : (fun t : Fin (j - i) => eCast bits ⟨t.1, by omega⟩) = (splitAddBits bits).1 := by
      funext t
      rfl
    have hrun2 : robpRunFrom M v i (r - i) (by omega) (eCast bits) =
        robpRunFrom M v i ((j - i) + (r - j)) (by omega) bits := by
      rw [robpRunFrom_congr_len M v i hlen]
      congr 1
    rw [hrun1, hrun2]
    simp only [unifDist_apply, hcard, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> ring
  rw [hLHS, unif_sum_splitAdd]
  have hsplit : ∀ (x₁ : Fin (j - i) → Bool) (x₂ : Fin (r - j) → Bool),
      (splitAddBits ((splitAddBitsEquiv (j - i) (r - j)).symm (x₁, x₂))).1 = x₁ ∧
      robpRunFrom M v i ((j - i) + (r - j)) (by omega)
        ((splitAddBitsEquiv (j - i) (r - j)).symm (x₁, x₂)) =
      robpRunFrom M (robpRunFrom M v i (j - i) (by omega) x₁) j (r - j) (by omega) x₂ := by
    intro x₁ x₂
    have hpair := (splitAddBitsEquiv (j - i) (r - j)).apply_symm_apply (x₁, x₂)
    have h1 : (splitAddBits ((splitAddBitsEquiv (j - i) (r - j)).symm (x₁, x₂))).1 = x₁ :=
      congrArg Prod.fst hpair
    have h2 : (splitAddBits ((splitAddBitsEquiv (j - i) (r - j)).symm (x₁, x₂))).2 = x₂ :=
      congrArg Prod.snd hpair
    refine ⟨h1, ?_⟩
    rw [robpRunFrom_add, h1, h2]
    exact robpRunFrom_congr_start M (robpRunFrom M v i (j - i) (by omega) x₁)
      (by omega : i + (j - i) = j) (r - j) (by omega) x₂
  have hsimp :
      (∑ x₁ : Fin (j - i) → Bool, (unifDist (Fin (j - i) → Bool)).p x₁ *
        ∑ x₂ : Fin (r - j) → Bool, (unifDist (Fin (r - j) → Bool)).p x₂ *
          if (robpRunFrom M v i (j - i) (by omega)
              (splitAddBits ((splitAddBitsEquiv (j - i) (r - j)).symm (x₁, x₂))).1 ∈ S ∧
            M.acc (robpRunFrom M v i ((j - i) + (r - j)) (by omega)
              ((splitAddBitsEquiv (j - i) (r - j)).symm (x₁, x₂))) = true)
          then 1 else 0) =
      ∑ x₁ : Fin (j - i) → Bool,
        if robpRunFrom M v i (j - i) (by omega) x₁ ∈ S then
          (unifDist (Fin (j - i) → Bool)).p x₁ *
            acceptProbFrom M j hj (robpRunFrom M v i (j - i) (by omega) x₁)
        else 0 := by
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    by_cases hmem : robpRunFrom M v i (j - i) (by omega) x₁ ∈ S
    · simp only [hmem, ↓reduceIte]
      congr 1
      unfold acceptProbFrom probEvent
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [(hsplit x₁ x₂).1, (hsplit x₁ x₂).2]
      simp only [hmem, true_and]
      split_ifs <;> ring
    · simp only [hmem, ↓reduceIte]
      have hzero : ∀ x₂ : Fin (r - j) → Bool,
          (unifDist (Fin (r - j) → Bool)).p x₂ *
            (if (robpRunFrom M v i (j - i) (by omega)
                (splitAddBits ((splitAddBitsEquiv (j - i) (r - j)).symm (x₁, x₂))).1 ∈ S ∧
              M.acc (robpRunFrom M v i ((j - i) + (r - j)) (by omega)
                ((splitAddBitsEquiv (j - i) (r - j)).symm (x₁, x₂))) = true)
            then (1 : ℚ) else 0) = 0 := by
        intro x₂
        rw [(hsplit x₁ x₂).1]
        simp [hmem]
      rw [Finset.sum_eq_zero (fun x₂ _ => hzero x₂), mul_zero]
  rw [hsimp]
  have hRHS : ∀ u ∈ S,
      reachProb M i j hij hj v u * acceptProbFrom M j hj u =
      ∑ x₁ : Fin (j - i) → Bool,
        if robpRunFrom M v i (j - i) (by omega) x₁ = u then
          (unifDist (Fin (j - i) → Bool)).p x₁ *
            acceptProbFrom M j hj (robpRunFrom M v i (j - i) (by omega) x₁)
        else 0 := by
    intro u _
    unfold reachProb probEvent
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    by_cases hu : robpRunFrom M v i (j - i) (by omega) x₁ = u
    · simp [hu]
    · simp [hu]
  rw [Finset.sum_congr rfl hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  by_cases hmem : robpRunFrom M v i (j - i) (by omega) x₁ ∈ S
  · simp only [hmem, ↓reduceIte]
    rw [Finset.sum_ite_eq S (robpRunFrom M v i (j - i) (by omega) x₁)]
    simp [hmem]
  · simp only [hmem, ↓reduceIte]
    refine (Finset.sum_eq_zero fun u hu => ?_).symm
    have hne : robpRunFrom M v i (j - i) (by omega) x₁ ≠ u := fun heq => hmem (heq ▸ hu)
    simp [hne]

/-- **Equation (2.6) Unlikely Progress-Band Bound (`unlikely_progressBand_contrib_lt`):**
if `0 < α = p(v, v*)`, `4 < r`, and `p(v, Λ_j) < 2 / r²`, then the probability of passing through
`Λ_j` and ultimately accepting is strictly less than `α / r`. -/
theorem unlikely_progressBand_contrib_lt {W r : Nat} (M : ROBP W r) (hr : 4 < r)
    (i j : Nat) (hij : i ≤ j) (hj : j ≤ r) (v : Fin W)
    (hαpos : 0 < acceptProbFrom M i (le_trans hij hj) v)
    (hunlikely : reachSetProb M i j hij hj v
      (progressBand M i (le_trans hij hj) v j hj) < 2 / (r : ℚ) ^ 2) :
    ∑ u ∈ progressBand M i (le_trans hij hj) v j hj,
      reachProb M i j hij hj v u * acceptProbFrom M j hj u <
        acceptProbFrom M i (le_trans hij hj) v / (r : ℚ) := by
  set α := acceptProbFrom M i (le_trans hij hj) v
  have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
  have h1 :
      ∑ u ∈ progressBand M i (le_trans hij hj) v j hj,
        reachProb M i j hij hj v u * acceptProbFrom M j hj u ≤
      reachSetProb M i j hij hj v (progressBand M i (le_trans hij hj) v j hj) *
        (α * ((r : ℚ) / 2)) := by
    unfold reachSetProb
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    have hmem := (mem_progressBand M i (le_trans hij hj) v j hj u).mp hu
    exact mul_le_mul_of_nonneg_left hmem.2 (reachProb_nonneg M i j hij hj v u)
  have h2 :
      reachSetProb M i j hij hj v (progressBand M i (le_trans hij hj) v j hj) *
        (α * ((r : ℚ) / 2)) <
      (2 / (r : ℚ) ^ 2) * (α * ((r : ℚ) / 2)) := by
    have hpos : 0 < α * ((r : ℚ) / 2) := by positivity
    exact mul_lt_mul_of_pos_right hunlikely hpos
  have h3 : (2 / (r : ℚ) ^ 2) * (α * ((r : ℚ) / 2)) = α / (r : ℚ) := by
    have hrne : (r : ℚ) ≠ 0 := ne_of_gt hrpos
    field_simp [hrne]
  linarith

/-- **Hoza–Zuckerman Lemma 2.1 (Structural Progress-Set Lemma, General `ROBP W r`):**
assume `4 < r` and `i < r`. For every vertex `v : Fin W` at layer `i`, there exist a positive step
count `1 ≤ h` (`i + h ≤ r`) and a nonempty progress set `Λ ⊆ Fin W` at layer `i + h` such that:
1. `reachSetProb M i (i + h) _ _ v Λ ≥ 2 / r²`;
2. either `(i + h = r ∧ Λ = acceptSet M)` OR
   `∀ u ∈ Λ, acceptProbFrom M (i + h) _ u ≥ acceptProbFrom M i _ v · (r / 4)`;
3. whenever `2 / r ≤ acceptProbFrom M i _ v`, the construction takes the direct accepting jump
   `i + h = r ∧ Λ = acceptSet M`.

The `α = 0` boundary case is handled explicitly by setting `h = 1` and `Λ = Finset.univ`
(`L_{i+1}`), avoiding division or vacuous strict inequalities. -/
theorem hz18_lemma2_1_progress_set {W r : Nat} (M : ROBP W r) (hr : 4 < r)
    (i : Nat) (hi : i < r) (v : Fin W) :
    ∃ (h : Nat) (hh : 1 ≤ h) (hih : i + h ≤ r) (Λ : Finset (Fin W)),
      Λ.Nonempty ∧
      2 / (r : ℚ) ^ 2 ≤ reachSetProb M i (i + h) (by omega) hih v Λ ∧
      ((i + h = r ∧ Λ = acceptSet M) ∨
        ∀ u ∈ Λ, acceptProbFrom M i (Nat.le_of_lt hi) v * ((r : ℚ) / 4) ≤
          acceptProbFrom M (i + h) hih u) ∧
      (2 / (r : ℚ) ≤ acceptProbFrom M i (Nat.le_of_lt hi) v →
        i + h = r ∧ Λ = acceptSet M) := by
  set α := acceptProbFrom M i (Nat.le_of_lt hi) v
  have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
  have hrge1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (by omega : 1 ≤ r)
  have h2le : 2 / (r : ℚ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hr5 : (5 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (by omega : 5 ≤ r)
    nlinarith
  by_cases hα0 : α = 0
  · -- Explicit `α = 0` branch: `h = 1`, `Λ = L_{i + 1}` (`Finset.univ`).
    refine ⟨1, le_rfl, by omega, Finset.univ, ⟨v, Finset.mem_univ v⟩, ?_, Or.inr ?_, ?_⟩
    · rw [reachSetProb_univ]
      exact h2le
    · intro u _
      have hnonneg := acceptProbFrom_nonneg M (i + 1) hi u
      change α * ((r : ℚ) / 4) ≤ acceptProbFrom M (i + 1) hi u
      rw [hα0, zero_mul]
      exact hnonneg
    · intro hge
      have hpos : (0 : ℚ) < 2 / (r : ℚ) := by positivity
      change 2 / (r : ℚ) ≤ α at hge
      linarith
  · by_cases hαlarge : 2 / (r : ℚ) ≤ α
    · -- High-probability branch `α ≥ 2 / r`: jump directly to `acceptSet M` at layer `r`.
      have hacc_ne : (acceptSet M).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hzero : α = 0 := by
          change acceptProbFrom M i (Nat.le_of_lt hi) v = 0
          rw [acceptProbFrom_eq_reachSetProb, hemp]
          simp [reachSetProb]
        exact hα0 hzero
      refine ⟨r - i, by omega, by omega, acceptSet M, hacc_ne, ?_, Or.inl ⟨by omega, rfl⟩,
        fun _ => ⟨by omega, rfl⟩⟩
      have hreach : reachSetProb M i (i + (r - i)) (by omega) (by omega) v (acceptSet M) = α := by
        rw [reachSetProb_congr_right M i (by omega : i + (r - i) = r) (by omega) (by omega) v,
          ← acceptProbFrom_eq_reachSetProb]
      rw [hreach]
      have hinv : 2 / (r : ℚ) ^ 2 ≤ 2 / (r : ℚ) := by
        rw [div_le_div_iff₀ (by positivity) hrpos]
        nlinarith
      exact le_trans hinv hαlarge
    · -- Intermediate branch `0 < α < 2 / r`: pigeonhole over progress bands `Λ_j` (`i < j ≤ r`).
      have hαpos : 0 < α := lt_of_le_of_ne (acceptProbFrom_nonneg M i (Nat.le_of_lt hi) v)
        (Ne.symm hα0)
      have hαlt : α < 2 / (r : ℚ) := not_le.mp hαlarge
      have hex_j : ∃ k : Fin (r - i),
          2 / (r : ℚ) ^ 2 ≤
            reachSetProb M i (i + (k.1 + 1)) (by omega) (by omega) v
              (progressBand M i (Nat.le_of_lt hi) v (i + (k.1 + 1)) (by omega)) := by
        by_contra hall_unlikely
        push Not at hall_unlikely
        -- Every accepting bitstring hits `progressBand` at some `k : Fin (r - i)`.
        have hcover : ∀ bits : Fin (r - i) → Bool,
            M.acc (robpRunFrom M v i (r - i) (by omega) bits) = true →
            ∃ k : Fin (r - i),
              robpRunFrom M v i (k.1 + 1) (by omega) (fun t => bits ⟨t.1, by omega⟩) ∈
                progressBand M i (Nat.le_of_lt hi) v (i + (k.1 + 1)) (by omega) := by
          intro bits hacc
          let a : Fin ((r - i) + 1) → ℚ := fun t =>
            acceptProbFrom M (i + t.1) (by omega)
              (robpRunFrom M v i t.1 (by omega) (fun s => bits ⟨s.1, by omega⟩))
          let L : ℚ := α * ((r : ℚ) / 4)
          have hLpos : 0 < L := by
            dsimp only [L]
            positivity
          have ha0 : a ⟨0, by omega⟩ < L := by
            have h0eq : a ⟨0, by omega⟩ = α := by
              dsimp only [a]
              have h0run : robpRunFrom M v i 0 (by omega)
                  (fun s : Fin 0 => bits ⟨s.1, by omega⟩) = v := rfl
              rw [h0run]
              rfl
            rw [h0eq]
            dsimp only [L]
            have hr4 : (1 : ℚ) < (r : ℚ) / 4 := by
              have hr5 : (5 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (by omega : 5 ≤ r)
              linarith
            nlinarith
          have ham : 2 * L ≤ a ⟨r - i, by omega⟩ := by
            have hmeq : a ⟨r - i, by omega⟩ = 1 := by
              dsimp only [a]
              have hbits_eq : (fun s : Fin (r - i) => bits ⟨s.1, by omega⟩) = bits := rfl
              rw [hbits_eq,
                acceptProbFrom_congr M (by omega : i + (r - i) = r) (by omega),
                acceptProbFrom_final, hacc]
              rfl
            rw [hmeq]
            dsimp only [L]
            have h2L : 2 * (α * ((r : ℚ) / 4)) = α * ((r : ℚ) / 2) := by ring
            rw [h2L]
            have hlt1 : α * (r : ℚ) < 2 := (lt_div_iff₀ hrpos).mp hαlt
            linarith
          have hstep : ∀ k : Fin (r - i),
              a ⟨k.1 + 1, by omega⟩ ≤ 2 * a ⟨k.1, by omega⟩ := by
            intro k
            dsimp only [a]
            have hrun_step :
                robpRunFrom M v i (k.1 + 1) (by omega) (fun s => bits ⟨s.1, by omega⟩) =
                M.step ⟨i + k.1, by omega⟩
                  (robpRunFrom M v i k.1 (by omega) (fun s => bits ⟨s.1, by omega⟩))
                  (bits ⟨k.1, k.isLt⟩) := rfl
            rw [hrun_step]
            have hhalf := acceptProbFrom_ge_half_step M (i + k.1) (by omega)
              (robpRunFrom M v i k.1 (by omega) (fun s => bits ⟨s.1, by omega⟩))
              (bits ⟨k.1, k.isLt⟩)
            rw [acceptProbFrom_congr M (by omega : i + (k.1 + 1) = (i + k.1) + 1) (by omega)]
            linarith
          obtain ⟨k, hkL, hkU⟩ := exists_hit_doubling_band a hLpos ha0 ham hstep
          refine ⟨k, (mem_progressBand M i (Nat.le_of_lt hi) v (i + (k.1 + 1)) (by omega) _).mpr
            ⟨hkL, ?_⟩⟩
          have h2L : 2 * L = acceptProbFrom M i (Nat.le_of_lt hi) v * ((r : ℚ) / 2) := by
            dsimp only [L]; ring
          linarith
        -- Finite union bound across all `k : Fin (r - i)`.
        let Fk : Fin (r - i) → (Fin (r - i) → Bool) → Bool := fun k bits =>
          decide (robpRunFrom M v i (i + (k.1 + 1) - i) (by omega)
            (fun t => bits ⟨t.1, by omega⟩) ∈
              progressBand M i (Nat.le_of_lt hi) v (i + (k.1 + 1)) (by omega)) &&
          M.acc (robpRunFrom M v i (r - i) (by omega) bits)
        have hunion :
            α ≤ ∑ k : Fin (r - i), probEvent (unifDist (Fin (r - i) → Bool)) (Fk k) := by
          refine probEvent_union_fin (unifDist (Fin (r - i) → Bool))
            (fun bits => M.acc (robpRunFrom M v i (r - i) (by omega) bits)) Fk ?_
          intro bits hacc
          obtain ⟨k₀, hk₀⟩ := hcover bits hacc
          refine ⟨k₀, ?_⟩
          dsimp only [Fk]
          have hlen_eq : i + (k₀.1 + 1) - i = k₀.1 + 1 := by omega
          have hrun_eq :
              robpRunFrom M v i (i + (k₀.1 + 1) - i) (by omega) (fun t => bits ⟨t.1, by omega⟩) =
              robpRunFrom M v i (k₀.1 + 1) (by omega) (fun t => bits ⟨t.1, by omega⟩) := by
            rw [robpRunFrom_congr_len M v i hlen_eq]
          rw [hrun_eq]
          simp [hk₀, hacc]
        have hstrict :
            (∑ k : Fin (r - i), probEvent (unifDist (Fin (r - i) → Bool)) (Fk k)) <
            ∑ _k : Fin (r - i), (α / (r : ℚ)) := by
          have hne : (Finset.univ : Finset (Fin (r - i))).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          refine Finset.sum_lt_sum_of_nonempty hne fun k _ => ?_
          dsimp only [Fk]
          rw [prob_pass_through_and_accept M i (i + (k.1 + 1)) (by omega) (by omega) v
            (progressBand M i (Nat.le_of_lt hi) v (i + (k.1 + 1)) (by omega))]
          exact unlikely_progressBand_contrib_lt M hr i (i + (k.1 + 1)) (by omega) (by omega) v
            hαpos (hall_unlikely k)
        have hsum_le : (∑ _k : Fin (r - i), (α / (r : ℚ))) ≤ α := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hri : ((r - i : Nat) : ℚ) ≤ (r : ℚ) := by
            exact_mod_cast (Nat.sub_le r i)
          calc
            ((r - i : Nat) : ℚ) * (α / (r : ℚ)) ≤ (r : ℚ) * (α / (r : ℚ)) :=
              mul_le_mul_of_nonneg_right hri (by positivity)
            _ = α := mul_div_cancel₀ α (ne_of_gt hrpos)
        linarith
      obtain ⟨k, hk⟩ := hex_j
      let Λ := progressBand M i (Nat.le_of_lt hi) v (i + (k.1 + 1)) (by omega)
      have hΛne : Λ.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hzero : reachSetProb M i (i + (k.1 + 1)) (by omega) (by omega) v Λ = 0 := by
          rw [hemp]; simp [reachSetProb]
        have hpos : (0 : ℚ) < 2 / (r : ℚ) ^ 2 := by positivity
        linarith
      refine ⟨k.1 + 1, by omega, by omega, Λ, hΛne, hk, Or.inr ?_, fun hge => absurd hge hαlarge⟩
      intro u hu
      exact ((mem_progressBand M i (Nat.le_of_lt hi) v (i + (k.1 + 1)) (by omega) u).mp hu).1

/-- **Hoza–Zuckerman Lemma 2.1 (Unique-Accepting-Vertex Form with `setReachProb`):**
when `M : ROBP W r` has unique accepting vertex `vStar` (`IsUniqueAccept M vStar`), Lemma 2.1
yields `1 ≤ h` (`i + h ≤ r`) and nonempty `Λ ⊆ Fin W` with `p(v, Λ) ≥ 2 / r²` and either
`(i + h = r ∧ Λ = {vStar})` or `p(Λ, {vStar}) ≥ p(v, {vStar}) · (r / 4)`. -/
theorem hz18_lemma2_1_unique_accept {W r : Nat} (M : ROBP W r) {vStar : Fin W}
    (hU : IsUniqueAccept M vStar) (hr : 4 < r) (i : Nat) (hi : i < r) (v : Fin W) :
    ∃ (h : Nat) (hh : 1 ≤ h) (hih : i + h ≤ r) (Λ : Finset (Fin W)) (hΛne : Λ.Nonempty),
      2 / (r : ℚ) ^ 2 ≤ reachSetProb M i (i + h) (by omega) hih v Λ ∧
      ((i + h = r ∧ Λ = {vStar}) ∨
        reachProb M i r (Nat.le_of_lt hi) le_rfl v vStar * ((r : ℚ) / 4) ≤
          setReachProb M (i + h) r hih le_rfl Λ hΛne {vStar}) := by
  obtain ⟨h, hh, hih, Λ, hΛne, hprob, hprog, _⟩ := hz18_lemma2_1_progress_set M hr i hi v
  have hacc : acceptSet M = {vStar} := acceptSet_eq_singleton_of_unique hU
  refine ⟨h, hh, hih, Λ, hΛne, hprob, ?_⟩
  rcases hprog with ⟨hir, hΛeq⟩ | hband
  · exact Or.inl ⟨hir, hΛeq.trans hacc⟩
  · refine Or.inr ?_
    rw [le_setReachProb_iff]
    intro u hu
    have h1 := hband u hu
    rw [acceptProbFrom_eq_reachSetProb, acceptProbFrom_eq_reachSetProb, hacc] at h1
    simpa [reachSetProb_singleton] using h1

end ProgressSet

/-! ## Section 4: Boundary & Tightness Counterexamples -/

section Counterexamples

/-- Explicit length-4 width-2 AND-chain ROBP accepting only the all-`true` string. -/
def andChainROBP (r : Nat) : ROBP 2 r where
  start := ⟨1, by decide⟩
  step _ s b := if s.1 = 1 && b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  acc s := decide (s.1 = 1)

/-- **`r ≤ 4` Progress-Factor Boundary Counterexample:**
for every `r ≤ 4`, the Hoza–Zuckerman amplification factor satisfies `r / 4 ≤ 1`, so `r > 4` is
strictly required for strict geometric amplification `p(u, v*) ≥ p(v, v*) · (r / 4) > p(v, v*)`. -/
theorem r_le_four_no_progress_counterexample (r : Nat) (hr : r ≤ 4) :
    (r : ℚ) / 4 ≤ 1 ∧
      ∀ α : ℚ, 0 ≤ α → α * ((r : ℚ) / 4) ≤ α := by
  have hrq : (r : ℚ) ≤ 4 := by exact_mod_cast hr
  refine ⟨by linarith, fun α hα => ?_⟩
  nlinarith

/-- Explicit all-rejecting width-2, length-5 ROBP witnessing that the `α = 0` branch of Lemma 2.1
is genuinely inhabited and satisfied by `h = 1, Λ = Finset.univ`. -/
def allRejectWidth2Len5ROBP : ROBP 2 5 where
  start := ⟨0, by decide⟩
  step _ s _ := s
  acc _ := false

/-- **`α = 0` Branch Witness (`alpha_zero_progress_branch_witness`):**
`allRejectWidth2Len5ROBP` has exact acceptance probability `0` from its start state, yet satisfies
Lemma 2.1 via the explicit `α = 0` branch `h = 1, Λ = Finset.univ` (`p(v, Λ) = 1 ≥ 2/25`). -/
theorem alpha_zero_progress_branch_witness :
    acceptProbFrom allRejectWidth2Len5ROBP 0 (by omega) allRejectWidth2Len5ROBP.start = 0 ∧
    2 / (5 : ℚ) ^ 2 ≤
      reachSetProb allRejectWidth2Len5ROBP 0 1 (by omega) (by omega)
        allRejectWidth2Len5ROBP.start Finset.univ ∧
    ∀ u ∈ (Finset.univ : Finset (Fin 2)),
      acceptProbFrom allRejectWidth2Len5ROBP 0 (by omega) allRejectWidth2Len5ROBP.start *
          ((5 : ℚ) / 4) ≤
        acceptProbFrom allRejectWidth2Len5ROBP 1 (by omega) u := by
  have hzero : acceptProbFrom allRejectWidth2Len5ROBP 0 (by omega)
      allRejectWidth2Len5ROBP.start = 0 := by
    unfold acceptProbFrom probEvent
    simp [allRejectWidth2Len5ROBP]
  refine ⟨hzero, ?_, ?_⟩
  · rw [reachSetProb_univ]
    norm_num
  · intro u _
    rw [hzero, zero_mul]
    exact acceptProbFrom_nonneg _ _ _ _

/-- **Upper Band Cutoff Tightness (`widened_band_union_bound_fails`):**
widening the upper cutoff in Equation (2.5) from `α · (r / 2)` to `α · r` causes the `r`-term
union bound `(2 / r²) · (α · r) · r` to equal `2 · α > α`, breaking the `< α` contradiction of
Equation (2.6). -/
theorem widened_band_union_bound_fails {r : Nat} (hr : 0 < r) {α : ℚ} (hα : 0 < α) :
    (r : ℚ) * ((2 / (r : ℚ) ^ 2) * (α * (r : ℚ))) = 2 * α ∧
    α < (r : ℚ) * ((2 / (r : ℚ) ^ 2) * (α * (r : ℚ))) := by
  have hrne : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have heq : (r : ℚ) * ((2 / (r : ℚ) ^ 2) * (α * (r : ℚ))) = 2 * α := by
    field_simp [hrne]
  exact ⟨heq, by linarith⟩

end Counterexamples

end PNP.HZ18ROBPProgressSetCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Topology.Sion
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import PNP.DruckerStatisticalConcealingCore

/-!
# Drucker (2015) Minimax Concealing Distribution

This module proves the minimax step of Andrew Drucker's *New Limits to Classical and Quantum
Instance Compression* (SIAM J. Comput. 44(5), 2015, doi:10.1137/130927115): for every channel
`R : U^t → Δ(Y)` there is a **single** distribution `P*` on `t`-tuples such that planting *any*
fixed element `u ∈ U` at a uniformly random coordinate of `X ∼ P*` moves the output law of `R`
by at most `√(log |Y| / t)` in total variation.

The concealing lemma of `PNP.DruckerStatisticalConcealingCore` only controls the planted
distance *on average* over `u ∼ D` for product inputs `D^t`. The payoff
`TV(R(D^t), R(D^t[I ← u]))` is not bilinear in `D`, so the minimax step linearizes total
variation by letting the second player also choose a distinguishing event `A ⊆ Y`:
`Φ(P, (u, A)) = Pr_{X ∼ P}[R X ∈ A] - Pr_{X ∼ P}[R (X[I ← u]) ∈ A]`, which is exactly bilinear
in `P ∈ Δ(U^t)` and in mixtures over pure strategies `(u, A) ∈ U × 2^Y`.

Main contents:
1. **Probability simplices (`Section 1`):** `distSet α` is convex (`convex_distSet`), compact
   (`isCompact_distSet`) and nonempty; Dirac points `diracDist`.
2. **Finite von Neumann minimax (`Section 2`):** `finite_minimax` derives a saddle point of every
   finite bilinear matrix game from Mathlib's Sion minimax theorem
   (`Sion.exists_isSaddlePointOn`), with the corollary `minimax_universal_response`
   ("if every mixed column strategy has a good row response, one row mixture is good against
   every column").
3. **Concealing game (`Section 3`):** `concealPayoff`, its event/TV readings, the marginal
   best response `bil_prodDist_marginal_le` (Player 1 answers `η` by `D^t` for the
   `U`-marginal `D` of `η`, invoking `drucker_concealing_mix`).
4. **Minimax Concealing Distribution Theorem (`Section 4`):**
   `drucker_universal_concealing_dist`:
   `∃ P*, ∀ u, TV(R(P*), R(P*[I ← u])) ≤ √(log |Y| / t)`, its `|Y| ≤ 2^m` form, and the
   deterministic specialization.
-/

set_option autoImplicit false

namespace PNP.DruckerMinimaxSymmetricDistCore

open Finset Real PNP.DruckerStatisticalConcealingCore

/-! ## Section 1: Probability Simplices as Convex Compact Sets -/

section Simplex

variable {α : Type*} [Fintype α]

/-- The probability simplex on `α`, as a subset of `α → ℝ`. -/
def distSet (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {p | IsDist p}

/-- Membership in `distSet` is `IsDist`. -/
theorem mem_distSet {p : α → ℝ} : p ∈ distSet α ↔ IsDist p :=
  Iff.rfl

/-- The probability simplex is convex. -/
theorem convex_distSet : Convex ℝ (distSet α) := by
  intro p hp q hq a b ha hb hab
  refine IsDist.mk (fun x => ?_) ?_
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hp.nonneg x)) (mul_nonneg hb (hq.nonneg x))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.sum_eq_one, hq.sum_eq_one]
    simpa using hab

/-- The probability simplex is closed. -/
theorem isClosed_distSet : IsClosed (distSet α) := by
  have h : distSet α = (⋂ a, {p : α → ℝ | 0 ≤ p a}) ∩ {p | ∑ a, p a = 1} := by
    exact Set.ext fun p => ⟨fun h => ⟨Set.mem_iInter.mpr h.1, h.2⟩,
      fun h => ⟨Set.mem_iInter.mp h.1, h.2⟩⟩
  rw [h]
  refine (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter ?_
  exact isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const

/-- The probability simplex is compact (closed subset of the cube `[0, 1]^α`). -/
theorem isCompact_distSet : IsCompact (distSet α) := by
  have hsub : distSet α ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) :=
    fun p hp a _ => ⟨IsDist.nonneg hp a, IsDist.le_one hp a⟩
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_distSet hsub

/-- The Dirac (point-mass) distribution at `a₀`. -/
noncomputable def diracDist [DecidableEq α] (a₀ : α) : α → ℝ :=
  fun a => if a = a₀ then 1 else 0

/-- Dirac distributions are distributions. -/
theorem isDist_diracDist [DecidableEq α] (a₀ : α) : IsDist (diracDist a₀) := by
  refine IsDist.mk (fun a => by unfold diracDist; split_ifs <;> norm_num) ?_
  unfold diracDist
  simp

/-- The probability simplex on a nonempty type is nonempty. -/
theorem distSet_nonempty [Nonempty α] : (distSet α).Nonempty := by
  classical
  exact ⟨diracDist (Classical.arbitrary α), isDist_diracDist _⟩

end Simplex

/-! ## Section 2: Finite von Neumann Minimax from Sion's Theorem -/

section Minimax

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Bilinear payoff of a finite matrix game `A` under mixed strategies `p` (rows) and `q`
(columns): `bil A p q = ∑ₐ ∑_b p a · q b · A a b`. -/
noncomputable def bil (A : α → β → ℝ) (p : α → ℝ) (q : β → ℝ) : ℝ :=
  ∑ a, ∑ b, p a * q b * A a b

/-- `bil` is affine in the row strategy. -/
theorem bil_add_smul_left (A : α → β → ℝ) (p p' : α → ℝ) (q : β → ℝ) (s s' : ℝ) :
    bil A (s • p + s' • p') q = s * bil A p q + s' * bil A p' q := by
  unfold bil
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  ring

/-- `bil` is affine in the column strategy. -/
theorem bil_add_smul_right (A : α → β → ℝ) (p : α → ℝ) (q q' : β → ℝ) (s s' : ℝ) :
    bil A p (s • q + s' • q') = s * bil A p q + s' * bil A p q' := by
  unfold bil
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  ring

/-- `bil` is jointly continuous in each argument. -/
theorem continuous_bil_left (A : α → β → ℝ) (q : β → ℝ) : Continuous fun p => bil A p q := by
  unfold bil
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  exact ((continuous_apply a).mul continuous_const).mul continuous_const

/-- `bil` is continuous in the column strategy. -/
theorem continuous_bil_right (A : α → β → ℝ) (p : α → ℝ) : Continuous fun q => bil A p q := by
  unfold bil
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  exact (continuous_const.mul (continuous_apply b)).mul continuous_const

/-- **Finite von Neumann minimax theorem:** every finite matrix game has a saddle point in
mixed strategies: `∃ p* q*, ∀ p q, bil A p* q ≤ bil A p q*`. -/
theorem finite_minimax [Nonempty α] [Nonempty β] (A : α → β → ℝ) :
    ∃ p ∈ distSet α, ∃ q ∈ distSet β,
      ∀ p' ∈ distSet α, ∀ q' ∈ distSet β, bil A p q' ≤ bil A p' q := by
  have hconvL : ∀ q ∈ distSet β, ConvexOn ℝ (distSet α) fun p => bil A p q := by
    intro q _
    refine ⟨convex_distSet, fun p _ p' _ s s' _ _ _ => ?_⟩
    show bil A (s • p + s' • p') q ≤ s • bil A p q + s' • bil A p' q
    rw [bil_add_smul_left]
    simp [smul_eq_mul]
  have hconcR : ∀ p ∈ distSet α, ConcaveOn ℝ (distSet β) fun q => bil A p q := by
    intro p _
    refine ⟨convex_distSet, fun q _ q' _ s s' _ _ _ => ?_⟩
    show s • bil A p q + s' • bil A p q' ≤ bil A p (s • q + s' • q')
    rw [bil_add_smul_right]
    simp [smul_eq_mul]
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn (f := bil A)
    distSet_nonempty convex_distSet isCompact_distSet
    (fun q _ => (continuous_bil_left A q).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun q hq => (hconvL q hq).quasiconvexOn)
    convex_distSet distSet_nonempty isCompact_distSet
    (fun p _ => (continuous_bil_right A p).upperSemicontinuous.upperSemicontinuousOn _)
    (fun p hp => (hconcR p hp).quasiconcaveOn)
  exact ⟨a, ha, b, hb, fun p' hp' q' hq' => hab p' hp' q' hq'⟩

/-- **Universal response from minimax:** if every mixed column strategy `q` is answered by
some row mixture `p` with `bil A p q ≤ ε`, then a single row mixture `p*` satisfies
`bil A p* q ≤ ε` against every column mixture `q`. -/
theorem minimax_universal_response [Nonempty α] [Nonempty β] (A : α → β → ℝ) {ε : ℝ}
    (hresp : ∀ q ∈ distSet β, ∃ p ∈ distSet α, bil A p q ≤ ε) :
    ∃ p ∈ distSet α, ∀ q ∈ distSet β, bil A p q ≤ ε := by
  obtain ⟨p, hp, q, hq, hsad⟩ := finite_minimax A
  obtain ⟨p', hp', hle⟩ := hresp q hq
  exact ⟨p, hp, fun q' hq' => (hsad p' hp' q' hq').trans hle⟩

/-- Payoff against a Dirac column: `bil A p (diracDist b₀) = ∑ₐ p a · A a b₀`. -/
theorem bil_diracDist [DecidableEq β] (A : α → β → ℝ) (p : α → ℝ) (b₀ : β) :
    bil A p (diracDist b₀) = ∑ a, p a * A a b₀ := by
  unfold bil diracDist
  refine sum_congr rfl fun a _ => ?_
  simp

/-- Swapping the order of summation in `bil`: `bil A p q = ∑_b q b · ∑ₐ p a · A a b`. -/
theorem bil_eq_sum_col (A : α → β → ℝ) (p : α → ℝ) (q : β → ℝ) :
    bil A p q = ∑ b, q b * ∑ a, p a * A a b := by
  unfold bil
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  ring

end Minimax

/-! ## Section 3: The Concealing Game -/

section Game

variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U] [DecidableEq Y] {t : ℕ}

/-- Payoff of the concealing game for the pure strategies `x ∈ U^t` (Player 1) and
`(u, A) ∈ U × 2^Y` (Player 2): `Pr[R x ∈ A] - Pr[R (x[I ← u]) ∈ A]` with `I ∼ Fin t`. -/
noncomputable def concealPayoff (R : (Fin t → U) → Y → ℝ) (x : Fin t → U)
    (s : U × Finset Y) : ℝ :=
  ∑ y ∈ s.2, (R x y - mixChannel R s.1 x y)

omit [Fintype Y] [DecidableEq U] [DecidableEq Y] in
/-- Averaging the payoff of a pure Player-2 strategy over `X ∼ P` gives the event difference
of the two output laws. -/
theorem sum_mul_concealPayoff (R : (Fin t → U) → Y → ℝ) (P : (Fin t → U) → ℝ)
    (s : U × Finset Y) :
    ∑ x, P x * concealPayoff R x s =
      ∑ y ∈ s.2, (push R P y - push (mixChannel R s.1) P y) := by
  unfold concealPayoff PNP.DruckerStatisticalConcealingCore.push
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  ring

omit [DecidableEq U] [DecidableEq Y] in
/-- Every pure Player-2 payoff is bounded by the planted total-variation distance. -/
theorem sum_mul_concealPayoff_le_tv (ht : 0 < t) {R : (Fin t → U) → Y → ℝ} (hR : IsChannel R)
    {P : (Fin t → U) → ℝ} (hP : IsDist P) (s : U × Finset Y) :
    ∑ x, P x * concealPayoff R x s ≤ tv (push R P) (push (mixChannel R s.1) P) := by
  rw [sum_mul_concealPayoff]
  exact sum_sub_le_tv (IsDist.push hR hP) (IsDist.push (isChannel_mixChannel ht hR s.1) hP) s.2

omit [DecidableEq U] in
/-- The planted total-variation distance is attained by the Player-2 strategy
`(u, {y | R(P[I ← u]) y < R(P) y})`. -/
theorem tv_eq_sum_mul_concealPayoff (ht : 0 < t) {R : (Fin t → U) → Y → ℝ} (hR : IsChannel R)
    {P : (Fin t → U) → ℝ} (hP : IsDist P) (u : U) :
    tv (push R P) (push (mixChannel R u) P) =
      ∑ x, P x * concealPayoff R x
        (u, univ.filter fun y => push (mixChannel R u) P y < push R P y) := by
  rw [sum_mul_concealPayoff]
  exact tv_eq_sum_filter (IsDist.push hR hP) (IsDist.push (isChannel_mixChannel ht hR u) hP)

omit [DecidableEq U] [DecidableEq Y] in
/-- The `U`-marginal of a Player-2 mixture `η` over `U × 2^Y` is a distribution. -/
theorem isDist_marginal {η : U × Finset Y → ℝ} (hη : IsDist η) :
    IsDist fun u => ∑ A, η (u, A) := by
  refine IsDist.mk (fun u => sum_nonneg fun A _ => hη.nonneg _) ?_
  rw [← Fintype.sum_prod_type' (fun u A => η (u, A))]
  exact hη.sum_eq_one

omit [DecidableEq Y] in
/-- **Player 1's best response to a mixture:** against any Player-2 mixture `η`, the product
input `D^t` built from the `U`-marginal `D` of `η` has payoff at most `√(log |Y| / t)`
(by Drucker's concealing lemma). -/
theorem bil_prodDist_marginal_le (ht : 0 < t) {R : (Fin t → U) → Y → ℝ} (hR : IsChannel R)
    {η : U × Finset Y → ℝ} (hη : IsDist η) :
    bil (concealPayoff R) (prodDist (fun u => ∑ A, η (u, A)) t) η ≤
      √(Real.log (Fintype.card Y) / t) := by
  set D : U → ℝ := fun u => ∑ A, η (u, A) with hDdef
  have hD : IsDist D := isDist_marginal hη
  have hP : IsDist (prodDist D t) := isDist_prodDist hD t
  rw [bil_eq_sum_col]
  calc ∑ s, η s * ∑ x, prodDist D t x * concealPayoff R x s
      ≤ ∑ s, η s * tv (push R (prodDist D t)) (push (mixChannel R s.1) (prodDist D t)) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (sum_mul_concealPayoff_le_tv ht hR hP s) (hη.nonneg s)
    _ = ∑ u, D u * tv (push R (prodDist D t)) (push (mixChannel R u) (prodDist D t)) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun u _ => ?_
        rw [hDdef, sum_mul]
    _ ≤ √(Real.log (Fintype.card Y) / t) := drucker_concealing_mix ht hR hD

end Game

/-! ## Section 4: Drucker's Minimax Concealing Distribution Theorem -/

section Universal

variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U] {t : ℕ}

/-- **Drucker's Minimax Concealing Distribution Theorem** (Drucker 2015, Theorem 4.1 in our
finite-channel form): for every nonempty finite `U`, every `t > 0`, and every channel
`R : U^t → Δ(Y)`, there is a single distribution `P*` on `U^t` such that for **every**
`u ∈ U`, planting `u` at a uniformly random coordinate of `X ∼ P*` changes the output law by
at most `√(log |Y| / t)` in total variation. -/
theorem drucker_universal_concealing_dist [Nonempty U] (ht : 0 < t)
    {R : (Fin t → U) → Y → ℝ} (hR : IsChannel R) :
    ∃ P : (Fin t → U) → ℝ, IsDist P ∧
      ∀ u : U, tv (push R P) (push (mixChannel R u) P) ≤ √(Real.log (Fintype.card Y) / t) := by
  classical
  obtain ⟨y₀⟩ : Nonempty Y := by
    have := (IsDist.push hR (isDist_prodDist (isDist_diracDist (Classical.arbitrary U)) t))
    exact this.nonempty
  have : Nonempty (Fin t → U) := ⟨fun _ => Classical.arbitrary U⟩
  obtain ⟨P, hP, huniv⟩ := minimax_universal_response (concealPayoff R)
    (ε := √(Real.log (Fintype.card Y) / t))
    (fun η hη => ⟨_, isDist_prodDist (isDist_marginal hη) t, bil_prodDist_marginal_le ht hR hη⟩)
  refine ⟨P, hP, fun u => ?_⟩
  rw [tv_eq_sum_mul_concealPayoff ht hR hP u, ← bil_diracDist]
  exact huniv _ (isDist_diracDist _)

/-- **Minimax Concealing Distribution, `m`-bit form:** if the channel has at most `2^m`
outputs, the universal distribution `P*` conceals every planted `u` to within
`√(m · log 2 / t)`. -/
theorem drucker_universal_concealing_dist_pow [Nonempty U] (ht : 0 < t) {m : ℕ}
    {R : (Fin t → U) → Y → ℝ} (hR : IsChannel R) (hY : Fintype.card Y ≤ 2 ^ m) :
    ∃ P : (Fin t → U) → ℝ, IsDist P ∧
      ∀ u : U, tv (push R P) (push (mixChannel R u) P) ≤ √(m * Real.log 2 / t) := by
  obtain ⟨P, hP, h⟩ := drucker_universal_concealing_dist ht hR
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hpos : 0 < Fintype.card Y := by
    have := (IsDist.push hR hP).nonempty
    exact Fintype.card_pos
  refine ⟨P, hP, fun u => (h u).trans (Real.sqrt_le_sqrt ?_)⟩
  exact div_le_div_of_nonneg_right (log_card_le_of_le_pow hY hpos) htR.le

/-- `m · log 2 / t ≤ 1/16` whenever `16 m ≤ t` and `t > 0`. -/
theorem m_log_two_div_le {m : ℕ} (ht : 0 < t) (hmt : 16 * m ≤ t) :
    (m : ℝ) * Real.log 2 / t ≤ 1 / 16 := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmt' : (16 : ℝ) * m ≤ t := by exact_mod_cast hmt
  rw [div_le_iff₀ htR]
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) m)]

/-- **Quarter-concealing form:** with at most `2^m` outputs and `t ≥ 16 m` (`t > 0`), the
universal distribution `P*` conceals every planted `u` to within total variation `1/4`. -/
theorem drucker_universal_concealing_quarter [Nonempty U] (ht : 0 < t) {m : ℕ}
    {R : (Fin t → U) → Y → ℝ} (hR : IsChannel R) (hY : Fintype.card Y ≤ 2 ^ m)
    (hmt : 16 * m ≤ t) :
    ∃ P : (Fin t → U) → ℝ, IsDist P ∧
      ∀ u : U, tv (push R P) (push (mixChannel R u) P) ≤ 1 / 4 := by
  obtain ⟨P, hP, h⟩ := drucker_universal_concealing_dist_pow ht hR hY
  refine ⟨P, hP, fun u => (h u).trans ?_⟩
  calc √(m * Real.log 2 / t) ≤ √(1 / 16) := Real.sqrt_le_sqrt (m_log_two_div_le ht hmt)
    _ = 1 / 4 := by
        rw [show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)

/-- **Deterministic specialization:** for a map `f : U^t → Y` there is a single `P*` with
`TV(f(P*), f(P*[I ← u])) ≤ √(log |Y| / t)` for every `u ∈ U`. -/
theorem drucker_universal_concealing_deterministic [Nonempty U] [DecidableEq Y] (ht : 0 < t)
    (f : (Fin t → U) → Y) :
    ∃ P : (Fin t → U) → ℝ, IsDist P ∧
      ∀ u : U, tv (push (diracChannel f) P) (push (mixChannel (diracChannel f) u) P) ≤
        √(Real.log (Fintype.card Y) / t) :=
  drucker_universal_concealing_dist ht (isChannel_diracChannel f)

end Universal

end PNP.DruckerMinimaxSymmetricDistCore

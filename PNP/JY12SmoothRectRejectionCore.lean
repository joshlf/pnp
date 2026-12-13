/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IK10MomentMethodChernoffCore
import PNP.Dinur23HellingerAndMissingElementCore
import PNP.QuantumPinskerSDPEntropyCore
import PNP.RandomizedQueryAndCommCore
/-!
# Sub-Normalized Rejection-Sampling Core for the Smooth-Rectangle SDPT (`JY12` §§2–3)

First of four modules formalizing Jain–Yao (*"A strong direct product theorem in terms of the smooth
rectangle bound"*, `arXiv:1209.0263v3`, `https://doi.org/10.48550/arXiv.1209.0263`) and Harsha–Jain
(*FSTTCS 2013*, `https://doi.org/10.4230/LIPIcs.FSTTCS.2013.141`; `arXiv:1302.0275v6`,
`https://doi.org/10.48550/arXiv.1302.0275`): exact Pinsker, `JY12` Fact 6 & Lemma 1, `[JY12-E2]`
finite sorted thresholds `SortedThresholds` + `ZMod (2^k)` hash (`0` `MeasureTheory`), `[JY12-E1, E4]`
conditioning-tilt counterexample (`11/84 > 1/8`) and repair, `Claim 4`, and `Main Lemma 5`.
-/
set_option autoImplicit false
namespace PNP.JY12SmoothRectRejectionCore
open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore (ProbDist unifProbDist diracProbDist mapProbDist
  probEvent expect probEvent_nonneg probEvent_le_one probEvent_mono probEvent_or_le probEvent_not)
open PNP.Dinur23HellingerAndMissingElementCore (fstMarginal sndMarginal le_fstMarginal le_sndMarginal)
/-! ## Section 1: Product Distributions, Relative Entropy, Exact Pinsker, & `JY12` Lemma 1 -/
section InfoTheoryPrelims
/-- Classical event probability `Pr_D[E]` independent of `DecidablePred` instance choice. -/
noncomputable def evProb {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (E : Ω → Prop) : ℝ :=
  @probEvent Ω _ D E (Classical.decPred E)
/-- Exact equality between `evProb D E` and `IK10.probEvent D E` for any `DecidablePred E`. -/
theorem evProb_eq_probEvent {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (E : Ω → Prop) [DecidablePred E] :
    evProb D E = probEvent D E := Finset.sum_congr rfl fun ω _ => by by_cases h : E ω <;> simp [h]
/-- Nonnegativity of `evProb`. -/
theorem evProb_nonneg {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (E : Ω → Prop) : 0 ≤ evProb D E :=
  @probEvent_nonneg Ω _ D E (Classical.decPred E)
/-- Upper bound `evProb D E ≤ 1`. -/
theorem evProb_le_one {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (E : Ω → Prop) : evProb D E ≤ 1 :=
  @probEvent_le_one Ω _ D E (Classical.decPred E)
/-- Monotonicity of `evProb` under pointwise implication. -/
theorem evProb_mono {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) {E₁ E₂ : Ω → Prop} (h : ∀ ω, E₁ ω → E₂ ω) :
    evProb D E₁ ≤ evProb D E₂ := @probEvent_mono Ω _ D E₁ E₂ (Classical.decPred E₁) (Classical.decPred E₂) h
/-- Congruence of `evProb` under pointwise equivalence. -/
theorem evProb_congr {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) {E₁ E₂ : Ω → Prop} (h : ∀ ω, E₁ ω ↔ E₂ ω) :
    evProb D E₁ = evProb D E₂ := le_antisymm (evProb_mono D fun ω => (h ω).mp) (evProb_mono D fun ω => (h ω).mpr)
/-- Union bound for two events under `evProb`. -/
theorem evProb_or_le {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (E₁ E₂ : Ω → Prop) :
    evProb D (fun ω => E₁ ω ∨ E₂ ω) ≤ evProb D E₁ + evProb D E₂ := by
  let _ := Classical.decPred E₁; let _ := Classical.decPred E₂
  rw [evProb_eq_probEvent, evProb_eq_probEvent, evProb_eq_probEvent]; exact probEvent_or_le D E₁ E₂
/-- Complement identity `evProb D (¬ E) = 1 - evProb D E`. -/
theorem evProb_not {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (E : Ω → Prop) :
    evProb D (fun ω => ¬ E ω) = 1 - evProb D E := by
  let _ := Classical.decPred E; rw [evProb_eq_probEvent, evProb_eq_probEvent]; exact probEvent_not D E
/-- Certain event has probability `1`. -/
theorem evProb_true {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) : evProb D (fun _ => True) = 1 := by
  rw [evProb_eq_probEvent]; unfold probEvent; simp [D.sum_one]
/-- Product of two finite probability distributions `P : ProbDist α` and `Q : ProbDist β`. -/
noncomputable def prodProbDist {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) (Q : ProbDist β) :
    ProbDist (α × β) := ⟨fun ab => P.p ab.1 * Q.p ab.2, fun ab => mul_nonneg (P.nonneg ab.1) (Q.nonneg ab.2),
  by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, Q.sum_one, mul_one]; exact P.sum_one⟩
/-- Product-event slicing identity: `Pr_{P ⊗ Q}[E] = ∑ a, P(a) Pr_Q[E(a, ·)]`. -/
theorem evProb_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) (Q : ProbDist β) (E : α × β → Prop) :
    evProb (prodProbDist P Q) E = ∑ a : α, P.p a * evProb Q (fun b => E (a, b)) := by
  classical
  rw [evProb_eq_probEvent]; simp_rw [evProb_eq_probEvent]; unfold probEvent prodProbDist; dsimp only
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by by_cases h : E (a, b) <;> simp [h]
/-- Product-event factorization: `Pr_{P ⊗ Q}[E₁ a ∧ E₂ b] = Pr_P[E₁] * Pr_Q[E₂]`. -/
theorem evProb_prod_and {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) (Q : ProbDist β)
    (E₁ : α → Prop) (E₂ : β → Prop) :
    evProb (prodProbDist P Q) (fun ab => E₁ ab.1 ∧ E₂ ab.2) = evProb P E₁ * evProb Q E₂ := by
  classical
  rw [evProb_prod_eq_sum, evProb_eq_probEvent]; unfold probEvent; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_; by_cases h1 : E₁ a; simp only [h1, true_and, ↓reduceIte]
  simp only [h1, false_and, ↓reduceIte, zero_mul]; rw [evProb_eq_probEvent]; unfold probEvent; simp
/-- Pushforward event identity: `Pr_{mapProbDist f P}[E] = Pr_P[E ∘ f]`. -/
theorem evProb_map_eq {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω'] (f : Ω → Ω') (P : ProbDist Ω)
    (E : Ω' → Prop) : evProb (mapProbDist f P) E = evProb P (fun ω => E (f ω)) := by
  classical
  rw [evProb_eq_probEvent, evProb_eq_probEvent]; unfold probEvent mapProbDist; dsimp only
  simp_rw [show ∀ y : Ω', (if E y then ∑ ω : Ω, if f ω = y then P.p ω else 0 else 0) =
    ∑ ω : Ω, if f ω = y ∧ E y then P.p ω else 0 from fun y => by by_cases hE : E y <;> simp [hE]]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (f ω)]; simp; intro _ _ hne; simp [hne.symm]; intro hm; exact absurd (Finset.mem_univ _) hm
private theorem fstMarginal_eq_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] (R : ProbDist (α × β)) :
    fstMarginal R = mapProbDist Prod.fst R := by
  ext a; unfold fstMarginal mapProbDist; dsimp only; rw [Fintype.sum_prod_type]
  simp_rw [show ∀ x : α, (∑ y : β, if x = a then R.p (x, y) else 0) = if x = a then ∑ y : β, R.p (x, y) else 0 from
    fun _ => by split_ifs <;> simp]; simp
private theorem sndMarginal_eq_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (R : ProbDist (α × β)) :
    sndMarginal R = mapProbDist Prod.snd R := by
  ext b; unfold sndMarginal mapProbDist; dsimp only; rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [show ∀ y : β, (∑ x : α, if y = b then R.p (x, y) else 0) = if y = b then ∑ x : α, R.p (x, y) else 0 from
    fun _ => by split_ifs <;> simp]; simp
/-- First-coordinate marginal event identity. -/
theorem evProb_fst {α β : Type*} [Fintype α] [Fintype β] (J : ProbDist (α × β)) (E : α → Prop) :
    evProb J (fun p => E p.1) = evProb (fstMarginal J) E := by classical rw [fstMarginal_eq_map, evProb_map_eq]
/-- Second-coordinate marginal event identity. -/
theorem evProb_snd {α β : Type*} [Fintype α] [Fintype β] (J : ProbDist (α × β)) (E : β → Prop) :
    evProb J (fun p => E p.2) = evProb (sndMarginal J) E := by classical rw [sndMarginal_eq_map, evProb_map_eq]
/-- Finite union bound `Pr_D[∃ i ∈ s, P i] ≤ ∑ i ∈ s, Pr_D[P i]`. -/
theorem evProb_exists_le_sum {Ω ι : Type*} [Fintype Ω] (D : ProbDist Ω) (s : Finset ι) (P : ι → Ω → Prop) :
    evProb D (fun ω => ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, evProb D (P i) := by
  classical
  rw [evProb_eq_probEvent]; simp_rw [evProb_eq_probEvent]; unfold probEvent; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_; split_ifs with hex
  · obtain ⟨i, hi, hPi⟩ := hex
    calc D.p ω = if P i ω then D.p ω else 0 := by simp [hPi]
      _ ≤ ∑ j ∈ s, if P j ω then D.p ω else 0 := Finset.single_le_sum
        (f := fun j => if P j ω then D.p ω else 0) (fun j _ => by split_ifs; exact D.nonneg ω; exact le_rfl) hi
  · exact Finset.sum_nonneg fun _ _ => by split_ifs; exact D.nonneg ω; exact le_rfl
/-- Absolute continuity `P ≪ Q`: every positive-mass atom of `P` has positive mass under `Q`. -/
def AbsCont {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : Prop := ∀ ω : Ω, 0 < P.p ω → 0 < Q.p ω
/-- Total variation (`ℓ₁`) distance: `‖P - Q‖₁ = (1 / 2) ∑ ω, |P(ω) - Q(ω)|`. -/
noncomputable def tvDist {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : ℝ := (1 / 2) * ∑ ω : Ω, |P.p ω - Q.p ω|
/-- Base-2 relative entropy `S(P ‖ Q) = ∑ ω, P(ω) log₂(P(ω) / Q(ω))`. -/
noncomputable def kl2 {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : ℝ :=
  ∑ ω : Ω, if P.p ω = 0 then 0 else P.p ω * Real.logb 2 (P.p ω / Q.p ω)
/-- Conditional distribution on `β` given `a : α` (Dirac fallback when `(fstMarginal J).p a = 0`). -/
noncomputable def condSnd {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (J : ProbDist (α × β)) (a : α) :
    ProbDist β :=
  if h : 0 < (fstMarginal J).p a then ⟨fun b => J.p (a, b) / (fstMarginal J).p a,
    fun b => div_nonneg (J.nonneg (a, b)) h.le, by rw [← Finset.sum_div]; exact div_self (ne_of_gt h)⟩
  else let _ := Classical.decEq β; diracProbDist (Classical.arbitrary β)
/-- Pointwise formula for `condSnd` when `(fstMarginal J).p a > 0`. -/
theorem condSnd_p_of_pos {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (J : ProbDist (α × β)) {a : α}
    (ha : 0 < (fstMarginal J).p a) (b : β) : (condSnd J a).p b = J.p (a, b) / (fstMarginal J).p a := by
  unfold condSnd; simp [ha]
/-- Total variation distance is nonnegative. -/
theorem tvDist_nonneg {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : 0 ≤ tvDist P Q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
/-- Total variation distance is symmetric. -/
theorem tvDist_symm {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : tvDist P Q = tvDist Q P :=
  congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _)
/-- Triangle inequality for `tvDist`. -/
theorem tvDist_triangle {Ω : Type*} [Fintype Ω] (P Q R : ProbDist Ω) : tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  linarith [show ∑ ω : Ω, |P.p ω - R.p ω| ≤ (∑ ω : Ω, |P.p ω - Q.p ω|) + ∑ ω : Ω, |Q.p ω - R.p ω| by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _]
/-- Event difference bound `|evProb P E - evProb Q E| ≤ tvDist P Q`. -/
theorem tvDist_event_abs_le {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) (E : Ω → Prop) :
    |evProb P E - evProb Q E| ≤ tvDist P Q := by
  classical
  rw [evProb_eq_probEvent, evProb_eq_probEvent]
  have hsub : ∀ (F : Ω → Prop) [DecidablePred F],
      |probEvent P F - probEvent Q F| ≤ ∑ ω : Ω, if F ω then |P.p ω - Q.p ω| else 0 := fun F _ => by
    rw [show probEvent P F - probEvent Q F = ∑ ω : Ω, if F ω then P.p ω - Q.p ω else 0 by
      unfold probEvent; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by split_ifs <;> simp)
  have hb : |probEvent P E - probEvent Q E| ≤ ∑ ω : Ω, if ¬ E ω then |P.p ω - Q.p ω| else 0 := by
    rw [← abs_neg, show -(probEvent P E - probEvent Q E) =
      probEvent P (fun ω => ¬ E ω) - probEvent Q (fun ω => ¬ E ω) by rw [probEvent_not, probEvent_not]; ring]
    exact hsub _
  have htot : (∑ ω : Ω, if E ω then |P.p ω - Q.p ω| else 0) + (∑ ω : Ω, if ¬ E ω then |P.p ω - Q.p ω| else 0) =
      ∑ ω : Ω, |P.p ω - Q.p ω| := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω _ => by by_cases hE : E ω <;> simp [hE]
  unfold tvDist; linarith [hsub E]
/-- Monotonicity of `tvDist` under deterministic pushforward `mapProbDist f`. -/
theorem tvDist_mapProbDist_le {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω'] (f : Ω → Ω')
    (P Q : ProbDist Ω) : tvDist (mapProbDist f P) (mapProbDist f Q) ≤ tvDist P Q := by
  unfold tvDist mapProbDist; dsimp only
  have hsum : ∑ y : Ω', |(∑ ω : Ω, if f ω = y then P.p ω else 0) - ∑ ω : Ω, if f ω = y then Q.p ω else 0| ≤
      ∑ ω : Ω, |P.p ω - Q.p ω| := by
    have h1 : ∀ y : Ω', |(∑ ω : Ω, if f ω = y then P.p ω else 0) - ∑ ω : Ω, if f ω = y then Q.p ω else 0| ≤
        ∑ ω : Ω, if f ω = y then |P.p ω - Q.p ω| else 0 := fun y => by
      rw [← Finset.sum_sub_distrib,
        show (∑ ω : Ω, ((if f ω = y then P.p ω else 0) - if f ω = y then Q.p ω else 0)) =
          ∑ ω : Ω, if f ω = y then P.p ω - Q.p ω else 0 from Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp))
    exact (Finset.sum_le_sum fun y _ => h1 y).trans (le_of_eq (by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by simp))
  linarith
/-- Marginal `tvDist` is bounded by joint `tvDist` on the first coordinate. -/
theorem tvDist_fstMarginal_le {α β : Type*} [Fintype α] [Fintype β] (P Q : ProbDist (α × β)) :
    tvDist (fstMarginal P) (fstMarginal Q) ≤ tvDist P Q := by
  classical rw [fstMarginal_eq_map P, fstMarginal_eq_map Q]; exact tvDist_mapProbDist_le Prod.fst P Q
/-- Marginal `tvDist` is bounded by joint `tvDist` on the second coordinate. -/
theorem tvDist_sndMarginal_le {α β : Type*} [Fintype α] [Fintype β] (P Q : ProbDist (α × β)) :
    tvDist (sndMarginal P) (sndMarginal Q) ≤ tvDist P Q := by
  classical rw [sndMarginal_eq_map P, sndMarginal_eq_map Q]; exact tvDist_mapProbDist_le Prod.snd P Q
/-- **Sharp Classical Pinsker Inequality:** `2 * tvDist P Q ^ 2 ≤ Real.log 2 * kl2 P Q`. -/
theorem pinsker_tvDist_sq_le {Ω : Type*} [Fintype Ω] {P Q : ProbDist Ω} (hac : AbsCont P Q) :
    2 * tvDist P Q ^ 2 ≤ Real.log 2 * kl2 P Q := by
  let e := Fintype.equivFin Ω
  let p' : PNP.QuantumPinskerSDPEntropyCore.ProbDist (Fintype.card Ω) :=
    ⟨fun i => P.p (e.symm i), fun _ => P.nonneg _, by rw [Equiv.sum_comp e.symm P.p]; exact P.sum_one⟩
  let q' : PNP.QuantumPinskerSDPEntropyCore.ProbDist (Fintype.card Ω) :=
    ⟨fun i => Q.p (e.symm i), fun _ => Q.nonneg _, by rw [Equiv.sum_comp e.symm Q.p]; exact Q.sum_one⟩
  have hpin := PNP.QuantumPinskerSDPEntropyCore.classical_pinsker_ineq (p := p') (q := q') fun i hi =>
    le_antisymm (not_lt.mp fun hpos => ne_of_gt (hac (e.symm i) hpos) hi) (P.nonneg _)
  rw [show PNP.QuantumPinskerSDPEntropyCore.l1Dist p' q' = 2 * tvDist P Q by
        unfold PNP.QuantumPinskerSDPEntropyCore.l1Dist tvDist; dsimp only [p', q']
        rw [Equiv.sum_comp e.symm (fun ω => |P.p ω - Q.p ω|)]; ring,
      show PNP.QuantumPinskerSDPEntropyCore.klDiv p' q' = Real.log 2 * kl2 P Q by
        unfold PNP.QuantumPinskerSDPEntropyCore.klDiv kl2; rw [Finset.mul_sum, ← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [p', q']
        by_cases h0 : P.p (e.symm i) = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]; unfold Real.logb
          field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]] at hpin
  linarith
/-- Gibbs' inequality in base 2: `0 ≤ kl2 P Q` whenever `P ≪ Q`. -/
theorem kl2_nonneg {Ω : Type*} [Fintype Ω] {P Q : ProbDist Ω} (hac : AbsCont P Q) : 0 ≤ kl2 P Q :=
  nonneg_of_mul_nonneg_right (le_trans (by positivity) (pinsker_tvDist_sq_le hac)) (Real.log_pos (by norm_num))
/-- Sharp Pinsker bound used in `Main Lemma 5`: `kl2 P Q ≤ ε² / 4 → tvDist P Q ≤ ε / 3`. -/
theorem tvDist_le_eps_div_three {Ω : Type*} [Fintype Ω] {P Q : ProbDist Ω} (hac : AbsCont P Q)
    {ε : ℝ} (hε : 0 ≤ ε) (hkl : kl2 P Q ≤ ε ^ 2 / 4) : tvDist P Q ≤ ε / 3 := by
  have hpin := pinsker_tvDist_sq_le hac; have hlog : Real.log 2 < 8 / 9 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h1 := Real.sqrt_le_sqrt (show tvDist P Q ^ 2 ≤ (ε / 3) ^ 2 by nlinarith [kl2_nonneg hac])
  rwa [Real.sqrt_sq (tvDist_nonneg P Q), Real.sqrt_sq (by linarith)] at h1
private theorem mul_logb2_inv_le_one {t : ℝ} (ht : 0 < t) : t * Real.logb 2 (1 / t) ≤ 1 := by
  have hln2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (2 * t) by positivity)
  have h2 : Real.log (1 / t) = Real.log 2 + Real.log (1 / (2 * t)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp [ne_of_gt ht]
  have h4 := mul_le_mul_of_nonneg_left (show Real.log (1 / t) ≤ 1 / (2 * t) by linarith [Real.log_two_lt_d9]) ht.le
  rw [show t * (1 / (2 * t)) = 1 / 2 by field_simp [ne_of_gt ht]] at h4
  unfold Real.logb; rw [show t * (Real.log (1 / t) / Real.log 2) = (t * Real.log (1 / t)) / Real.log 2 by ring,
    div_le_one (by linarith)]; linarith
/-- **`JY12` Fact 6 (Classical Substate Theorem):**
For `P ≪ Q` and `δ ∈ (0, 1)`, `Pr_{ω ← P}[P(ω) ≤ 2^((S(P ‖ Q) + 1) / δ) · Q(ω)] ≥ 1 - δ`. -/
theorem jy12_fact6_substate {Ω : Type*} [Fintype Ω] {P Q : ProbDist Ω} (hac : AbsCont P Q)
    {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    1 - δ ≤ evProb P (fun ω => P.p ω ≤ (2 : ℝ) ^ ((kl2 P Q + 1) / δ) * Q.p ω) := by
  let f : Ω → ℝ := fun ω => if P.p ω = 0 then 0 else max 0 (Real.logb 2 (P.p ω / Q.p ω))
  have hexp_le : expect P f ≤ kl2 P Q + 1 := by
    suffices expect P f - kl2 P Q ≤ 1 by linarith
    unfold expect kl2; rw [← Finset.sum_sub_distrib, ← Q.sum_one]; refine Finset.sum_le_sum fun ω _ => ?_
    dsimp only [f]; by_cases h0 : P.p ω = 0; simp [h0, Q.nonneg ω]
    have hP : 0 < P.p ω := lt_of_le_of_ne (P.nonneg ω) (Ne.symm h0); have hQ := hac ω hP; simp only [h0, ↓reduceIte]
    by_cases hle : Real.logb 2 (P.p ω / Q.p ω) ≤ 0
    · rw [max_eq_left hle, mul_zero, zero_sub, show Real.logb 2 (P.p ω / Q.p ω) =
        -Real.logb 2 (1 / (P.p ω / Q.p ω)) by rw [one_div, Real.logb_inv, neg_neg], mul_neg, neg_neg]
      have hmul := mul_le_mul_of_nonneg_left (mul_logb2_inv_le_one (div_pos hP hQ)) hQ.le
      rw [show Q.p ω * (P.p ω / Q.p ω * Real.logb 2 (1 / (P.p ω / Q.p ω))) =
        P.p ω * Real.logb 2 (1 / (P.p ω / Q.p ω)) by field_simp [ne_of_gt hQ]] at hmul; linarith
    · rw [max_eq_right (le_of_not_ge hle), sub_self]; exact Q.nonneg ω
  set T : ℝ := (kl2 P Q + 1) / δ; have hTpos : 0 < T := div_pos (by linarith [kl2_nonneg hac]) hδ0
  have hbad : evProb P (fun ω => T < f ω) ≤ δ := by
    have hmark : T * evProb P (fun ω => T < f ω) ≤ expect P f := by
      unfold evProb probEvent expect; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with hlt; nlinarith [P.nonneg ω]
      rw [mul_zero]; exact mul_nonneg (P.nonneg ω) (by dsimp only [f]; split_ifs; exact le_rfl; exact le_max_left _ _)
    exact le_of_mul_le_mul_left (by rw [div_mul_cancel₀ _ (ne_of_gt hδ0)]; linarith) hTpos
  have hgood := evProb_mono P (E₁ := fun ω => ¬ (T < f ω))
    (E₂ := fun ω => P.p ω ≤ (2 : ℝ) ^ T * Q.p ω) fun ω hnot => by
      by_cases h0 : P.p ω = 0; rw [h0]; exact mul_nonneg (by positivity) (Q.nonneg ω)
      have hP : 0 < P.p ω := lt_of_le_of_ne (P.nonneg ω) (Ne.symm h0); have hQ := hac ω hP
      have hle := not_lt.mp hnot; dsimp only [f] at hle; simp only [h0, ↓reduceIte] at hle
      exact (div_le_iff₀ hQ).mp (by
        rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (div_pos hP hQ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((le_max_right _ _).trans hle))
  rw [evProb_not] at hgood; linarith
/-- **`JY12` Lemma 1 (Pointwise Ratio Tail under `ℓ₁` Closeness):**
If `tvDist A A' ≤ ε` (`ε > 0`, `r ∈ (0, 1)`), then `Pr_A[|A - A'| ≤ (ε/r) A] ≥ 1 - 2r` and
`Pr_{A'}[|A - A'| ≤ (ε/r) A] ≥ 1 - 2r - ε`. -/
theorem jy12_lemma1_ratio_tail {Ω : Type*} [Fintype Ω] (A A' : ProbDist Ω)
    {ε r : ℝ} (hε : 0 < ε) (hr0 : 0 < r) (_hr1 : r < 1) (htv : tvDist A A' ≤ ε) :
    1 - 2 * r ≤ evProb A (fun a => |A.p a - A'.p a| ≤ (ε / r) * A.p a) ∧
    1 - 2 * r - ε ≤ evProb A' (fun a => |A.p a - A'.p a| ≤ (ε / r) * A.p a) := by
  let G : Ω → Prop := fun a => |A.p a - A'.p a| ≤ (ε / r) * A.p a
  have hnot : (ε / r) * evProb A (fun a => ¬ G a) ≤ 2 * ε := by
    refine le_trans ?_ (show ∑ a : Ω, |A.p a - A'.p a| ≤ 2 * ε by unfold tvDist at htv; linarith)
    unfold evProb probEvent; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => by
      split_ifs with hng; exact le_of_lt (not_le.mp hng); rw [mul_zero]; exact abs_nonneg _
  have hbad : evProb A (fun a => ¬ G a) ≤ 2 * r :=
    le_of_mul_le_mul_left (by rw [show (ε / r) * (2 * r) = 2 * ε by field_simp [ne_of_gt hr0]]; exact hnot)
      (div_pos hε hr0)
  have hA : 1 - 2 * r ≤ evProb A G := by rw [evProb_not] at hbad; linarith
  exact ⟨hA, by linarith [(abs_le.mp (tvDist_event_abs_le A A' G)).2]⟩
end InfoTheoryPrelims
/-! ## Section 2: Zero-`MeasureTheory` Sorted Thresholds, `ZMod (2^k)` Hash, & `ZeroCommProto` -/
section SortedThresholdsAndZeroComm
/-- Public-coin zero-communication protocol with abort over a finite public-coin space `Coin`. -/
structure ZeroCommProto (X Y Z : Type) where
  Coin : Type
  [coinFintype : Fintype Coin]
  coinDist : ProbDist Coin
  alice : X → Coin → Option Z
  bob : Y → Coin → Option Z
attribute [instance] ZeroCommProto.coinFintype
/-- Non-abort agreement predicate: Alice and Bob output the same `some z`. -/
def ZeroCommProto.agree {X Y Z : Type} (prot : ZeroCommProto X Y Z) (x : X) (y : Y) (r : prot.Coin) : Prop :=
  prot.alice x r = prot.bob y r ∧ (prot.alice x r).isSome = true
/-- Joint distribution of `(input, public coin)` under `μ`. -/
noncomputable def ZeroCommProto.jointDist {X Y Z : Type} [Fintype X] [Fintype Y]
    (prot : ZeroCommProto X Y Z) (μ : ProbDist (X × Y)) : ProbDist ((X × Y) × prot.Coin) := prodProbDist μ prot.coinDist
/-- Conditional distribution of `(X, Y, Coin)` given `prot.agree`. -/
noncomputable def ZeroCommProto.condAgreeDist {X Y Z : Type} [Fintype X] [Fintype Y]
    (prot : ZeroCommProto X Y Z) (μ : ProbDist (X × Y))
    (hpos : 0 < evProb (prot.jointDist μ) (fun ω => prot.agree ω.1.1 ω.1.2 ω.2)) : ProbDist ((X × Y) × prot.Coin) := by
  classical
  set p0 := evProb (prot.jointDist μ) (fun ω => prot.agree ω.1.1 ω.1.2 ω.2)
  exact ⟨fun ω => if prot.agree ω.1.1 ω.1.2 ω.2 then (prot.jointDist μ).p ω / p0 else 0,
    fun ω => by split_ifs; exact div_nonneg ((prot.jointDist μ).nonneg ω) hpos.le; exact le_rfl,
    by have hsum : (∑ ω : (X × Y) × prot.Coin, if prot.agree ω.1.1 ω.1.2 ω.2 then (prot.jointDist μ).p ω / p0 else 0) =
           p0 / p0 := by
         unfold p0 evProb probEvent; rw [Finset.sum_div]
         exact Finset.sum_congr rfl fun ω _ => by by_cases h : prot.agree ω.1.1 ω.1.2 ω.2 <;> simp [h]
       rw [hsum]; exact div_self (ne_of_gt hpos)⟩
/-- Pointwise probability of `condAgreeDist` on an agreeing outcome. -/
theorem ZeroCommProto.condAgreeDist_p_of_agree {X Y Z : Type} [Fintype X] [Fintype Y]
    (prot : ZeroCommProto X Y Z) (μ : ProbDist (X × Y))
    (hpos : 0 < evProb (prot.jointDist μ) (fun ω => prot.agree ω.1.1 ω.1.2 ω.2))
    {ω : (X × Y) × prot.Coin} (h : prot.agree ω.1.1 ω.1.2 ω.2) : (prot.condAgreeDist μ hpos).p ω =
      (prot.jointDist μ).p ω / evProb (prot.jointDist μ) (fun ω' => prot.agree ω'.1.1 ω'.1.2 ω'.2) := by
  unfold condAgreeDist; dsimp only; simp [h]
/-- Pointwise probability of `condAgreeDist` on a non-agreeing outcome. -/
theorem ZeroCommProto.condAgreeDist_p_of_not {X Y Z : Type} [Fintype X] [Fintype Y]
    (prot : ZeroCommProto X Y Z) (μ : ProbDist (X × Y))
    (hpos : 0 < evProb (prot.jointDist μ) (fun ω => prot.agree ω.1.1 ω.1.2 ω.2))
    {ω : (X × Y) × prot.Coin} (h : ¬ prot.agree ω.1.1 ω.1.2 ω.2) :
    (prot.condAgreeDist μ hpos).p ω = 0 := by unfold condAgreeDist; dsimp only; simp [h]
private theorem fin_sum_sub_prefix {L : ℕ} (f : Fin (L + 1) → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ L), (∑ j : Fin L, if j.1 < m then f j.succ - f j.castSucc else 0) =
      f ⟨m, Nat.lt_succ_of_le hm⟩ - f ⟨0, Nat.zero_lt_succ L⟩
  | 0, _ => by simp
  | m + 1, hm => by
      simp_rw [show ∀ j : Fin L, (if j.1 < m + 1 then f j.succ - f j.castSucc else 0) =
          (if j.1 < m then f j.succ - f j.castSucc else 0) +
          (if j = (⟨m, hm⟩ : Fin L) then f j.succ - f j.castSucc else 0) from fun j => by
        by_cases hlt : j.1 < m
        · simp [hlt, show j.1 < m + 1 by omega, show j ≠ ⟨m, hm⟩ from fun h => by subst h; exact lt_irrefl _ hlt]
        · by_cases heq : j.1 = m; have : j = ⟨m, hm⟩ := Fin.ext heq; subst this; simp
          simp [hlt, show ¬ (j.1 < m + 1) by omega, show j ≠ ⟨m, hm⟩ from fun h => heq (congrArg Fin.val h)],
        Finset.sum_add_distrib, fin_sum_sub_prefix f m (Nat.le_of_succ_le hm),
        Finset.sum_ite_eq' Finset.univ (⟨m, hm⟩ : Fin L)]; simp only [Finset.mem_univ, ↓reduceIte]
      change (f ⟨m, _⟩ - f ⟨0, _⟩) + (f ⟨m + 1, _⟩ - f ⟨m, _⟩) = f ⟨m + 1, _⟩ - f ⟨0, _⟩; ring
/-- Finite strictly increasing partition `0 = pts 0 < pts 1 < ... < pts L = B` of `[0, B]`
eliminating continuous Lebesgue measure from `JY12 Figure 1` (`[JY12-E2]`). -/
structure SortedThresholds (B : ℝ) where
  L : ℕ
  hL : 0 < L
  pts : Fin (L + 1) → ℝ
  zero_eq : pts ⟨0, Nat.zero_lt_succ L⟩ = 0
  last_eq : pts ⟨L, Nat.lt_succ_self L⟩ = B
  strictMono : StrictMono pts
/-- Finite interval distribution `ProbDist (Fin st.L)` with exact mass `(pts (j+1) - pts j) / B`. -/
noncomputable def SortedThresholds.toProbDist {B : ℝ} (hB : 0 < B) (st : SortedThresholds B) : ProbDist (Fin st.L) :=
  ⟨fun j => (st.pts j.succ - st.pts j.castSucc) / B,
   fun j => div_nonneg (sub_nonneg.mpr (st.strictMono j.castSucc_lt_succ).le) hB.le, by
     have h := fin_sum_sub_prefix st.pts st.L le_rfl; simp only [Fin.is_lt, ↓reduceIte] at h
     rw [← Finset.sum_div, h, st.last_eq, st.zero_eq, sub_zero, div_self (ne_of_gt hB)]⟩
/-- Exact conversion of `SortedThresholds` into `RandomizedQueryAndCommCore.FinDist (Fin st.L)`. -/
noncomputable def SortedThresholds.toFinDist {B : ℝ} (hB : 0 < B) (st : SortedThresholds B) :
    PNP.RandomizedQueryAndCommCore.FinDist (Fin st.L) :=
  ⟨(List.finRange st.L).map fun j => ((st.toProbDist hB).p j, j),
   fun _ he => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp he; exact (st.toProbDist hB).nonneg j, by
     rw [List.map_map]; change ((List.finRange st.L).map (st.toProbDist hB).p).sum = 1
     rw [← Fin.sum_univ_def]; exact (st.toProbDist hB).sum_one⟩
/-- Exact telescoping prefix probability: `Pr_{j ← st}[pts (j + 1) ≤ pts k] = pts k / B`. -/
theorem SortedThresholds.prob_le_pt {B : ℝ} (hB : 0 < B) (st : SortedThresholds B) (k : Fin (st.L + 1)) :
    evProb (st.toProbDist hB) (fun j => st.pts j.succ ≤ st.pts k) = st.pts k / B := by
  rw [evProb_congr _ (E₂ := fun j => j.1 < k.1) (fun j => by rw [st.strictMono.le_iff_le]; exact Iff.rfl),
      evProb_eq_probEvent]; unfold probEvent SortedThresholds.toProbDist; dsimp only
  rw [show (∑ j : Fin st.L, if j.1 < k.1 then (st.pts j.succ - st.pts j.castSucc) / B else 0) =
      (∑ j : Fin st.L, if j.1 < k.1 then st.pts j.succ - st.pts j.castSucc else 0) / B by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp,
      fin_sum_sub_prefix st.pts k.1 (Nat.lt_succ_iff.mp k.2), st.zero_eq, sub_zero]
/-- Exact zero-error minimum acceptance probability (`[JY12-E2]`):
`Pr_{j ← st}[pts (j+1) ≤ a ∧ pts (j+1) ≤ b] = min a b / B` for grid points `a, b`. -/
theorem SortedThresholds.prob_le_min {B : ℝ} (hB : 0 < B) (st : SortedThresholds B)
    {a b : ℝ} (ha : ∃ ka, st.pts ka = a) (hb : ∃ kb, st.pts kb = b) :
    evProb (st.toProbDist hB) (fun j => st.pts j.succ ≤ a ∧ st.pts j.succ ≤ b) = min a b / B := by
  obtain ⟨ka, rfl⟩ := ha; obtain ⟨kb, rfl⟩ := hb
  rw [evProb_congr _ (E₂ := fun j => st.pts j.succ ≤ st.pts (min ka kb))
      (fun j => by rw [st.strictMono.monotone.map_min, le_min_iff]),
    st.prob_le_pt hB (min ka kb), st.strictMono.monotone.map_min]
/-- Constructive `SortedThresholds B` containing every point in a finite set `S ⊆ [0, B]`. -/
noncomputable def mkSortedThresholds {B : ℝ} (hB : 0 < B) (S : Finset ℝ) (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ B) :
    { st : SortedThresholds B // ∀ x ∈ S, ∃ k : Fin (st.L + 1), st.pts k = x } := by
  classical
  let T : Finset ℝ := insert 0 (insert B S); let lst : List ℝ := T.sort (· ≤ ·)
  have h0T : (0 : ℝ) ∈ T := Finset.mem_insert_self 0 _
  have hBT : B ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self B _)
  have hT_bd : ∀ x ∈ T, 0 ≤ x ∧ x ≤ B := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx1; exact ⟨le_rfl, hB.le⟩
    rcases Finset.mem_insert.mp hx1 with rfl | hx2; exact ⟨hB.le, le_rfl⟩; exact hS x hx2
  have hlen : 2 ≤ lst.length := by
    rw [Finset.length_sort]; exact (Finset.card_pair (ne_of_lt hB)) ▸ Finset.card_le_card fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'; exact h0T; rw [Finset.mem_singleton.mp hx']; exact hBT
  have hpw : List.Pairwise (· < ·) lst :=
    ((Finset.pairwise_sort T (· ≤ ·)).and (Finset.sort_nodup T (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  have hlt_idx : ∀ {i j : ℕ} (hi : i < lst.length) (hj : j < lst.length), i < j → lst[i]'hi < lst[j]'hj :=
    fun hi hj hij => List.pairwise_iff_getElem.mp hpw _ _ hi hj hij
  let L : ℕ := lst.length - 1; have hLsucc : L + 1 = lst.length := by omega
  let pts : Fin (L + 1) → ℝ := fun i => lst[i.1]'(hLsucc ▸ i.2)
  have hmemT : ∀ i : Fin (L + 1), pts i ∈ T := fun i => (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hzero : pts ⟨0, Nat.zero_lt_succ L⟩ = 0 := by
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr h0T)
    refine le_antisymm ?_ (hT_bd _ (hmemT _)).1
    rcases Nat.eq_zero_or_pos idx with rfl | hpos; exact hval.le
    exact (hlt_idx (hLsucc ▸ Nat.zero_lt_succ L) hidx hpos).le.trans hval.le
  have hlast : pts ⟨L, Nat.lt_succ_self L⟩ = B := by
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hBT)
    refine le_antisymm (hT_bd _ (hmemT _)).2 ?_
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (hLsucc.symm ▸ hidx)) with rfl | hlt; exact hval.ge
    exact hval.ge.trans (hlt_idx hidx (hLsucc ▸ Nat.lt_succ_self L) hlt).le
  exact ⟨⟨L, by omega, pts, hzero, hlast, fun _ _ hij => hlt_idx _ _ hij⟩, fun x hx => by
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
    exact ⟨⟨idx, hLsucc.symm ▸ hidx⟩, hval⟩⟩
private theorem two_pow_ne_zero (k : ℕ) : (2 ^ k : ℕ) ≠ 0 := by positivity
/-- Uniform pairwise-independent hash distribution over `(Fin T → ZMod (2^k)) × ZMod (2^k)`. -/
noncomputable def zmodHashDist (T k : ℕ) : ProbDist ((Fin T → ZMod (2 ^ k)) × ZMod (2 ^ k)) := by
  letI : NeZero (2 ^ k) := ⟨two_pow_ne_zero k⟩; exact unifProbDist ((Fin T → ZMod (2 ^ k)) × ZMod (2 ^ k))
private theorem zmodHashDist_prob_finset (T k : ℕ) (A : Finset (Fin T)) :
    evProb (zmodHashDist T k) (fun hr => ∀ i ∈ A, hr.1 i = hr.2) = (((2 : ℝ) ^ k) ^ A.card)⁻¹ := by
  have : NeZero (2 ^ k) := ⟨two_pow_ne_zero k⟩
  rw [evProb_eq_probEvent]; unfold zmodHashDist probEvent unifProbDist; dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let S := { t : Fin T // t ∉ A }
  let e : { hr : (Fin T → ZMod (2 ^ k)) × ZMod (2 ^ k) // ∀ i ∈ A, hr.1 i = hr.2 } ≃
      (S → ZMod (2 ^ k)) × ZMod (2 ^ k) :=
    ⟨fun x => (fun t => x.1.1 t.1, x.1.2),
     fun p => ⟨(fun t => if ht : t ∈ A then p.2 else p.1 ⟨t, ht⟩, p.2), fun i hi => by simp [hi]⟩,
     fun ⟨_, hA⟩ => Subtype.ext (Prod.ext (funext fun t => by
       dsimp only; split_ifs with ht; exact (hA t ht).symm; rfl) rfl),
     fun _ => Prod.ext (funext fun t => by simp [t.2]) rfl⟩
  have hsub : Fintype.card S + A.card = T := by
    have h1 : Fintype.card S = (Finset.univ \ A).card := by rw [Fintype.card_subtype]; congr 1; ext t; simp
    have h2 : A.card ≤ T := by simpa using Finset.card_le_univ A
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  rw [show (Finset.univ.filter fun hr : (Fin T → ZMod (2 ^ k)) × ZMod (2 ^ k) =>
        ∀ i ∈ A, hr.1 i = hr.2).card = Fintype.card (S → ZMod (2 ^ k)) * 2 ^ k by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, ZMod.card (2 ^ k)],
    Fintype.card_prod, show Fintype.card (Fin T → ZMod (2 ^ k)) = Fintype.card (S → ZMod (2 ^ k)) * (2 ^ k) ^ A.card by
      simp only [Fintype.card_fun, ZMod.card (2 ^ k), Fintype.card_fin]; conv_lhs => rw [← hsub, pow_add],
    ZMod.card (2 ^ k)]
  push_cast; field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := S → ZMod (2 ^ k))),
    show ((2 : ℝ) ^ k) ≠ 0 by positivity]
/-- Single-coordinate uniformity of `zmodHashDist`: `Pr[h i = r] = 1 / 2^k`. -/
theorem zmodHashDist_prob_eq (T k : ℕ) (i : Fin T) :
    evProb (zmodHashDist T k) (fun hr => hr.1 i = hr.2) = ((2 : ℝ) ^ k)⁻¹ := by
  simpa using zmodHashDist_prob_finset T k {i}
/-- Pairwise independence of `zmodHashDist`: for `i ≠ j`, `Pr[h i = r ∧ h j = r] = (2^k)⁻²`. -/
theorem zmodHashDist_prob_pair (T k : ℕ) {i j : Fin T} (hij : i ≠ j) :
    evProb (zmodHashDist T k) (fun hr => hr.1 i = hr.2 ∧ hr.1 j = hr.2) = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ := by
  have h := zmodHashDist_prob_finset T k {i, j}; rw [Finset.card_pair hij] at h
  rw [evProb_congr _ (E₂ := fun hr => ∀ l ∈ ({i, j} : Finset (Fin T)), hr.1 l = hr.2) (fun _ => by simp),
    h, pow_two, mul_inv]
end SortedThresholdsAndZeroComm
/-! ## Section 3: Sub-Normalized Rejection Sampling (`[JY12-E1, E4]`), `Claim 4`, & `Main Lemma 5` -/
section SubnormRejectionAndMainLemma5
/-- **Explicit `[JY12-E4]` Conditioning-Tilt Counterexample (`11 / 84 > 1 / 8`):**
On `X = Y = M = Bool`, `p = (1/24, 11/24, 11/24, 1/24)`, `u_x = (1,0)/(0,1)`, `u_y = (1,1)/(1,0)`
(lying strictly inside `G₁`), `Pr[j ∈ B | j ∉ A] = 11/84 > 1/8 = Pr[j ∈ B]` at `Δ = 2`. -/
theorem jy12_e4_conditioning_tilt_counterexample :
    ∃ (p : ProbDist (Bool × Bool)) (ux uy : Bool → Bool → ℝ),
      (∀ x m, 0 ≤ ux x m ∧ ux x m ≤ 1) ∧ (∀ y m, 0 ≤ uy y m ∧ uy y m ≤ 1) ∧
      let αx0 := (∑ y : Bool, p.p (false, y) * ∑ m : Bool, ux false m * uy y m) / (fstMarginal p).p false
      let αy0 := (∑ x : Bool, p.p (x, false) * ∑ m : Bool, ux x m * uy false m) / (sndMarginal p).p false
      let vx0 := fun m => (∑ y : Bool, p.p (false, y) * uy y m) / (fstMarginal p).p false
      let vy0 := fun m => (∑ x : Bool, p.p (x, false) * ux x m) / (sndMarginal p).p false
      let pA := αx0 / (2 * 4); let pB := αy0 / (2 * 4)
      let pAB := (∑ m : Bool, min (ux false m) (4 * vy0 m) * min (uy false m) (4 * vx0 m)) / (2 * 4 * 4)
      αx0 = 1 ∧ αy0 = 1 ∧ pA = 1 / 8 ∧ pB = 1 / 8 ∧ pAB = 1 / 96 ∧
      (pB - pAB) / (1 - pA) = 11 / 84 ∧ pB < (pB - pAB) / (1 - pA) := by
  let p : ProbDist (Bool × Bool) := ⟨fun xy => if xy.1 = xy.2 then 1 / 24 else 11 / 24,
    fun xy => by rcases xy with ⟨_ | _, _ | _⟩ <;> norm_num,
    by rw [Fintype.sum_prod_type]; simp; norm_num⟩
  let ux : Bool → Bool → ℝ := fun x m => if x = m then 1 else 0
  let uy : Bool → Bool → ℝ := fun y m => if y = false ∨ m = false then 1 else 0
  refine ⟨p, ux, uy, fun x m => by cases x <;> cases m <;> norm_num [ux],
    fun y m => by cases y <;> cases m <;> norm_num [uy], by simp [fstMarginal, sndMarginal, p, ux, uy]; norm_num⟩
private theorem tvDist_add_subdist_le {Ω : Type*} [Fintype Ω] (Q₀ Q₁ : Ω → ℝ) (h0nn : ∀ ω, 0 ≤ Q₀ ω)
    (h1nn : ∀ ω, 0 ≤ Q₁ ω) (hC0 : 0 < ∑ ω : Ω, Q₀ ω) (hCtot : 0 < (∑ ω : Ω, Q₀ ω) + ∑ ω : Ω, Q₁ ω) :
    tvDist ⟨fun ω => (Q₀ ω + Q₁ ω) / ((∑ w, Q₀ w) + ∑ w, Q₁ w),
        fun ω => div_nonneg (add_nonneg (h0nn ω) (h1nn ω)) hCtot.le,
        by rw [← Finset.sum_div, Finset.sum_add_distrib]; exact div_self (ne_of_gt hCtot)⟩
      ⟨fun ω => Q₀ ω / ∑ w, Q₀ w, fun ω => div_nonneg (h0nn ω) hC0.le,
        by rw [← Finset.sum_div]; exact div_self (ne_of_gt hC0)⟩ ≤
      (∑ ω : Ω, Q₁ ω) / ((∑ ω : Ω, Q₀ ω) + ∑ ω : Ω, Q₁ ω) := by
  set C₀ := ∑ ω : Ω, Q₀ ω; set C₁ := ∑ ω : Ω, Q₁ ω
  have hC1nn : 0 ≤ C₁ := Finset.sum_nonneg fun ω _ => h1nn ω; unfold tvDist; dsimp only
  have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => show |(Q₀ ω + Q₁ ω) / (C₀ + C₁) - Q₀ ω / C₀| ≤
      Q₁ ω / (C₀ + C₁) + (1 / C₀ - 1 / (C₀ + C₁)) * Q₀ ω by
    rw [show (Q₀ ω + Q₁ ω) / (C₀ + C₁) - Q₀ ω / C₀ = Q₁ ω / (C₀ + C₁) - (1 / C₀ - 1 / (C₀ + C₁)) * Q₀ ω by
      field_simp [ne_of_gt hC0, ne_of_gt hCtot]; ring]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (div_nonneg (h1nn ω) hCtot.le), abs_of_nonneg (mul_nonneg
      (sub_nonneg.mpr ((one_div_le_one_div hCtot hC0).mpr (by linarith))) (h0nn ω))])
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum
  linarith [show (1 / 2 : ℝ) * (C₁ / (C₀ + C₁) + (1 / C₀ - 1 / (C₀ + C₁)) * C₀) = C₁ / (C₀ + C₁) by
    field_simp [ne_of_gt hC0, ne_of_gt hCtot]; ring]
/-- **Dominated Sub-Distribution `ℓ₁`-Coupling (`jy12_claim4_core`):**
If `0 ≤ Q ≤ P` pointwise with `C = ∑ Q > 0`, then `tvDist P (Q / C) ≤ 1 - C`. -/
theorem jy12_claim4_core {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) (Q : Ω → ℝ)
    (hQnn : ∀ ω, 0 ≤ Q ω) (hQle : ∀ ω, Q ω ≤ P.p ω) (hC : 0 < ∑ ω : Ω, Q ω) :
    let P' : ProbDist Ω := ⟨fun ω => Q ω / ∑ w, Q w, fun ω => div_nonneg (hQnn ω) hC.le,
      by rw [← Finset.sum_div]; exact div_self (ne_of_gt hC)⟩
    tvDist P P' ≤ 1 - ∑ ω : Ω, Q ω := by
  dsimp only; have hsum : (∑ ω : Ω, Q ω) + ∑ ω : Ω, (P.p ω - Q ω) = 1 := by
    rw [← Finset.sum_add_distrib]; simp [P.sum_one]
  have h := tvDist_add_subdist_le Q (fun ω => P.p ω - Q ω) hQnn
    (fun ω => sub_nonneg.mpr (hQle ω)) hC (by rw [hsum]; norm_num)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1; ext ω; dsimp only; rw [hsum]; ring
  · rw [hsum, div_one, Finset.sum_sub_distrib, P.sum_one]
/-- **`JY12` Claim 4 (Product-Kernel Dominated Sub-Distribution Coupling):**
Given `P` on `A × B`, `0 ≤ g ≤ 1`, `δ₁ ∈ [0, 1]`, and a `≥ 1 - δ₂`-mass set `G` where
`g(a, b) ≥ 1 - δ₁`, the reweighted distribution `Q(a, b) = P(a, b) g(a, b) / C` satisfies
`C ≥ 1 - δ₁ - δ₂` and `tvDist P Q ≤ δ₁ + δ₂`. -/
theorem jy12_claim4_dominated_l1_coupling {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist (A × B)) (g : A × B → ℝ) (G : A → Prop) {δ₁ δ₂ : ℝ}
    (hδ1_nn : 0 ≤ δ₁) (hδ1_le : δ₁ ≤ 1) (hgnn : ∀ ab, 0 ≤ g ab) (hgle1 : ∀ ab, g ab ≤ 1)
    (hgood : 1 - δ₂ ≤ evProb (fstMarginal P) G) (hG : ∀ a b, G a → 1 - δ₁ ≤ g (a, b)) :
    let Q := fun ab => P.p ab * g ab; let C := ∑ ab : A × B, Q ab
    1 - δ₁ - δ₂ ≤ C ∧ ∀ (hC : 0 < C),
      tvDist P ⟨fun ab => Q ab / C, fun ab => div_nonneg (mul_nonneg (P.nonneg ab) (hgnn ab)) hC.le,
        by rw [← Finset.sum_div]; exact div_self (ne_of_gt hC)⟩ ≤ δ₁ + δ₂ := by
  classical
  dsimp only; set Q : A × B → ℝ := fun ab => P.p ab * g ab; set C := ∑ ab : A × B, Q ab
  have hQnn : ∀ ab, 0 ≤ Q ab := fun ab => mul_nonneg (P.nonneg ab) (hgnn ab)
  have hQle : ∀ ab, Q ab ≤ P.p ab := fun ab => by nlinarith [P.nonneg ab, hgle1 ab]
  have h1 : (1 - δ₁) * evProb (fstMarginal P) G ≤ C := by
    rw [evProb_eq_probEvent]; unfold probEvent fstMarginal; dsimp only
    rw [Finset.mul_sum, show C = ∑ a : A, ∑ b : B, Q (a, b) from Fintype.sum_prod_type Q]
    refine Finset.sum_le_sum fun a _ => ?_; by_cases hGa : G a
    · simp only [hGa, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => by
        dsimp only [Q]; linarith [mul_le_mul_of_nonneg_left (hG a b hGa) (P.nonneg (a, b))]
    · simp only [hGa, ↓reduceIte, mul_zero]; exact Finset.sum_nonneg fun b _ => hQnn (a, b)
  have h2 := mul_le_mul_of_nonneg_left hgood (by linarith : 0 ≤ 1 - δ₁)
  exact ⟨by nlinarith [evProb_le_one (fstMarginal P) G],
    fun hC => (jy12_claim4_core P Q hQnn hQle hC).trans (by nlinarith [evProb_le_one (fstMarginal P) G])⟩

/-- Bundled sub-normalized protocol data `(p, u_x, u_y)` for `JY12` Main Lemma 5. -/
structure SubnormData (X Y M : Type) [Fintype X] [Fintype Y] [Fintype M] where
  p : ProbDist (X × Y)
  ux : X → M → ℝ
  uy : Y → M → ℝ
  ux_bounds : ∀ x m, 0 ≤ ux x m ∧ ux x m ≤ 1
  uy_bounds : ∀ y m, 0 ≤ uy y m ∧ uy y m ≤ 1
  q_pos : 0 < ∑ xy : X × Y, ∑ m : M, p.p xy * ux xy.1 m * uy xy.2 m
namespace SubnormData
variable {X Y M : Type} [Fintype X] [Fintype Y] [Fintype M]
/-- Normalization constant `q = ∑_{x,y,m} p(x,y) u_x(m) u_y(m)`. -/
noncomputable def q (D : SubnormData X Y M) : ℝ := ∑ xy : X × Y, ∑ m : M, D.p.p xy * D.ux xy.1 m * D.uy xy.2 m
/-- Positivity of `D.q`. -/
theorem q_pos_val (D : SubnormData X Y M) : 0 < D.q := D.q_pos
/-- Pairwise sub-normalization `α_{xy} = ∑_m u_x(m) u_y(m)`. -/
noncomputable def αxy (D : SubnormData X Y M) (x : X) (y : Y) : ℝ := ∑ m : M, D.ux x m * D.uy y m
/-- Alice's marginal sub-normalization `α_x`. -/
noncomputable def αx (D : SubnormData X Y M) (x : X) : ℝ :=
  if (fstMarginal D.p).p x = 0 then 0 else (∑ y : Y, D.p.p (x, y) * D.αxy x y) / (fstMarginal D.p).p x
/-- Bob's marginal sub-normalization `α_y`. -/
noncomputable def αy (D : SubnormData X Y M) (y : Y) : ℝ :=
  if (sndMarginal D.p).p y = 0 then 0 else (∑ x : X, D.p.p (x, y) * D.αxy x y) / (sndMarginal D.p).p y
/-- Alice's conditional average `v_x(m)`. -/
noncomputable def vx (D : SubnormData X Y M) (x : X) (m : M) : ℝ :=
  if (fstMarginal D.p).p x = 0 then 0 else (∑ y : Y, D.p.p (x, y) * D.uy y m) / (fstMarginal D.p).p x
/-- Bob's conditional average `v_y(m)`. -/
noncomputable def vy (D : SubnormData X Y M) (y : Y) (m : M) : ℝ :=
  if (sndMarginal D.p).p y = 0 then 0 else (∑ x : X, D.p.p (x, y) * D.ux x m) / (sndMarginal D.p).p y
/-- Joint distribution `X Y M` with `Pr[X Y M = (x, y, m)] = (1 / q) p(x, y) u_x(m) u_y(m)`. -/
noncomputable def jointXYM (D : SubnormData X Y M) : ProbDist ((X × Y) × M) :=
  ⟨fun xym => D.p.p xym.1 * D.ux xym.1.1 xym.2 * D.uy xym.1.2 xym.2 / D.q,
   fun _ => div_nonneg (mul_nonneg (mul_nonneg (D.p.nonneg _) (D.ux_bounds _ _).1) (D.uy_bounds _ _).1) D.q_pos_val.le,
   by rw [Fintype.sum_prod_type]; simp_rw [← Finset.sum_div]; exact div_self (ne_of_gt D.q_pos_val)⟩
/-- Input marginal `X Y = fstMarginal jointXYM`. -/
noncomputable def xyDist (D : SubnormData X Y M) : ProbDist (X × Y) := fstMarginal D.jointXYM
/-- Marginalized `(X, M)` distribution. -/
noncomputable def xmDist (D : SubnormData X Y M) : ProbDist (X × M) :=
  ⟨fun xm => ∑ y : Y, D.jointXYM.p ((xm.1, y), xm.2), fun _ => Finset.sum_nonneg fun _ _ => D.jointXYM.nonneg _, by
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun _ _ => Finset.sum_comm,
      ← Fintype.sum_prod_type (fun xy : X × Y => ∑ m : M, D.jointXYM.p (xy, m)), ← Fintype.sum_prod_type D.jointXYM.p]
    exact D.jointXYM.sum_one⟩
/-- Marginalized `(Y, M)` distribution. -/
noncomputable def ymDist (D : SubnormData X Y M) : ProbDist (Y × M) :=
  ⟨fun ym => ∑ x : X, D.jointXYM.p ((x, ym.1), ym.2), fun _ => Finset.sum_nonneg fun _ _ => D.jointXYM.nonneg _, by
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm,
      ← Fintype.sum_prod_type (fun xy : X × Y => ∑ m : M, D.jointXYM.p (xy, m)), ← Fintype.sum_prod_type D.jointXYM.p]
    exact D.jointXYM.sum_one⟩
/-- Exact formula `Pr[X Y = (x, y)] = p(x, y) α_{xy} / q` (`JY12` Eq. 5). -/
theorem xyDist_p (D : SubnormData X Y M) (x : X) (y : Y) : D.xyDist.p (x, y) = D.p.p (x, y) * D.αxy x y / D.q := by
  unfold xyDist fstMarginal jointXYM αxy; dsimp only; rw [← Finset.sum_div, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
/-- Exact formula `Pr[X = x] = p_X(x) α_x / q` (`JY12` Eq. 6). -/
theorem xMarg_p (D : SubnormData X Y M) (x : X) :
    (fstMarginal D.xyDist).p x = (fstMarginal D.p).p x * D.αx x / D.q := by
  change (∑ y : Y, D.xyDist.p (x, y)) = _; simp_rw [D.xyDist_p]; rw [← Finset.sum_div]; unfold αx; split_ifs with h0
  · simp [fun y => le_antisymm ((le_fstMarginal D.p x y).trans h0.le) (D.p.nonneg _)]
  · rw [mul_div_cancel₀ _ h0]
/-- Exact formula `Pr[Y = y] = p_Y(y) α_y / q` (`JY12` Eq. 7). -/
theorem yMarg_p (D : SubnormData X Y M) (y : Y) :
    (sndMarginal D.xyDist).p y = (sndMarginal D.p).p y * D.αy y / D.q := by
  change (∑ x : X, D.xyDist.p (x, y)) = _; simp_rw [D.xyDist_p]; rw [← Finset.sum_div]; unfold αy; split_ifs with h0
  · simp [fun x => le_antisymm ((le_sndMarginal D.p x y).trans h0.le) (D.p.nonneg _)]
  · rw [mul_div_cancel₀ _ h0]
private theorem sum_ux_vx_eq_αx (D : SubnormData X Y M) (x : X) : ∑ m : M, D.ux x m * D.vx x m = D.αx x := by
  unfold vx αx αxy; split_ifs with h0; simp
  simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem sum_uy_vy_eq_αy (D : SubnormData X Y M) (y : Y) : ∑ m : M, D.uy y m * D.vy y m = D.αy y := by
  unfold vy αy αxy; split_ifs with h0; simp
  simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private theorem vx_bounds (D : SubnormData X Y M) (x : X) (m : M) : 0 ≤ D.vx x m ∧ D.vx x m ≤ 1 := by
  unfold vx; split_ifs with h0; norm_num
  have hp : 0 < (fstMarginal D.p).p x := lt_of_le_of_ne ((fstMarginal D.p).nonneg x) (Ne.symm h0)
  exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (D.p.nonneg _) (D.uy_bounds _ _).1) hp.le,
    (div_le_one hp).mpr ((Finset.sum_le_sum fun y' _ =>
      mul_le_mul_of_nonneg_left (D.uy_bounds y' m).2 (D.p.nonneg _)).trans (by simp [fstMarginal]))⟩
private theorem vy_bounds (D : SubnormData X Y M) (y : Y) (m : M) : 0 ≤ D.vy y m ∧ D.vy y m ≤ 1 := by
  unfold vy; split_ifs with h0; norm_num
  have hp : 0 < (sndMarginal D.p).p y := lt_of_le_of_ne ((sndMarginal D.p).nonneg y) (Ne.symm h0)
  exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (D.p.nonneg _) (D.ux_bounds _ _).1) hp.le,
    (div_le_one hp).mpr ((Finset.sum_le_sum fun x' _ =>
      mul_le_mul_of_nonneg_left (D.ux_bounds x' m).2 (D.p.nonneg _)).trans (by simp [sndMarginal]))⟩
private theorem αx_bounds (D : SubnormData X Y M) (x : X) : 0 ≤ D.αx x ∧ D.αx x ≤ (Fintype.card M : ℝ) := by
  rw [← D.sum_ux_vx_eq_αx x]
  exact ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (D.ux_bounds _ _).1 (D.vx_bounds _ _).1,
    (Finset.sum_le_sum fun m _ =>
      by nlinarith [D.ux_bounds x m, D.vx_bounds x m] : _ ≤ ∑ _ : M, (1 : ℝ)).trans (by simp)⟩
private theorem sum_ym_eq_px_αx (D : SubnormData X Y M) (x : X) :
    (∑ y : Y, ∑ m : M, D.p.p (x, y) * D.ux x m * D.uy y m) = (fstMarginal D.p).p x * D.αx x := by
  simp_rw [show ∀ y : Y, (∑ m : M, D.p.p (x, y) * D.ux x m * D.uy y m) = D.p.p (x, y) * D.αxy x y from
    fun y => by unfold αxy; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  unfold αx; by_cases hpx : (fstMarginal D.p).p x = 0
  · simp [hpx, fun y => le_antisymm ((le_fstMarginal D.p x y).trans hpx.le) (D.p.nonneg _)]
  · simp only [hpx, ↓reduceIte]; exact (mul_div_cancel₀ _ hpx).symm
/-- Reference distribution `P̃(x, y, m) = p_X(x) · Pr_{XYM}[Y=y, M=m | X=x]` (`α_x > 0`, uniform
fallback on `{α_x = 0}`) with exact `X`-marginal `p_X` and `tvDist P̃ jointXYM = tvDist p_X X`. -/
noncomputable def tildeDist [Nonempty Y] [Nonempty M] (D : SubnormData X Y M) : ProbDist ((X × Y) × M) :=
  ⟨fun xym => if D.αx xym.1.1 = 0 then (fstMarginal D.p).p xym.1.1 / ((Fintype.card Y : ℝ) * Fintype.card M)
              else D.p.p xym.1 * D.ux xym.1.1 xym.2 * D.uy xym.1.2 xym.2 / D.αx xym.1.1,
   fun _ => by split_ifs; exact div_nonneg ((fstMarginal D.p).nonneg _) (by positivity)
               exact div_nonneg (mul_nonneg (mul_nonneg (D.p.nonneg _) (D.ux_bounds _ _).1)
                 (D.uy_bounds _ _).1) (D.αx_bounds _).1,
   by rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [show ∀ x : X, (∑ y : Y, ∑ m : M, if D.αx x = 0 then
          (fstMarginal D.p).p x / ((Fintype.card Y : ℝ) * Fintype.card M)
          else D.p.p (x, y) * D.ux x m * D.uy y m / D.αx x) = (fstMarginal D.p).p x from fun x => by
        split_ifs with h0
        · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Y)),
            Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := M))]
        · simp_rw [← Finset.sum_div]; rw [D.sum_ym_eq_px_αx x, mul_div_cancel_right₀ _ h0]]
      exact (fstMarginal D.p).sum_one⟩
/-- Exact total-variation identity `tvDist D.tildeDist D.jointXYM = tvDist p_X X`. -/
theorem tvDist_tildeDist_jointXYM [Nonempty Y] [Nonempty M] (D : SubnormData X Y M) :
    tvDist D.tildeDist D.jointXYM = tvDist (fstMarginal D.p) (fstMarginal D.xyDist) := by
  unfold tvDist; congr 1; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hα : D.αx x = 0
  · have hX0 : (fstMarginal D.xyDist).p x = 0 := by rw [D.xMarg_p, hα]; simp
    have h1 : ∀ y m, |D.tildeDist.p ((x, y), m) - D.jointXYM.p ((x, y), m)| =
        (fstMarginal D.p).p x / ((Fintype.card Y : ℝ) * Fintype.card M) := fun y m => by
      have hm0 : D.jointXYM.p ((x, y), m) = 0 := le_antisymm ((le_fstMarginal D.jointXYM (x, y) m).trans
        ((le_fstMarginal D.xyDist x y).trans hX0.le)) (D.jointXYM.nonneg _)
      rw [hm0, sub_zero]; dsimp only [tildeDist]; simp only [hα, ↓reduceIte]
      exact abs_of_nonneg (div_nonneg ((fstMarginal D.p).nonneg x) (by positivity))
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hX0, sub_zero,
      abs_of_nonneg ((fstMarginal D.p).nonneg x)]
    field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Y)),
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := M))]
  · have hα_pos : 0 < D.αx x := lt_of_le_of_ne (D.αx_bounds x).1 (Ne.symm hα)
    have hfac : ∀ y m, |D.tildeDist.p ((x, y), m) - D.jointXYM.p ((x, y), m)| =
        |1 / D.αx x - 1 / D.q| * (D.p.p (x, y) * D.ux x m * D.uy y m) := fun y m => by
      dsimp only [tildeDist, jointXYM]; simp only [hα, ↓reduceIte]
      rw [show D.p.p (x, y) * D.ux x m * D.uy y m / D.αx x - D.p.p (x, y) * D.ux x m * D.uy y m / D.q =
        (1 / D.αx x - 1 / D.q) * (D.p.p (x, y) * D.ux x m * D.uy y m) by ring, abs_mul,
        abs_of_nonneg (mul_nonneg (mul_nonneg (D.p.nonneg (x, y)) (D.ux_bounds x m).1) (D.uy_bounds y m).1)]
    simp_rw [hfac, ← Finset.mul_sum]; rw [D.sum_ym_eq_px_αx x, D.xMarg_p x,
      ← abs_of_nonneg (mul_nonneg ((fstMarginal D.p).nonneg x) hα_pos.le), ← abs_mul]
    congr 1; field_simp [ne_of_gt hα_pos, ne_of_gt D.q_pos_val]
    rw [abs_of_nonneg (mul_nonneg hα_pos.le ((fstMarginal D.p).nonneg x))]; ring
private theorem fstMarginal_tildeDist_xy [Nonempty Y] [Nonempty M] (D : SubnormData X Y M) :
    fstMarginal (fstMarginal D.tildeDist) = fstMarginal D.p := by
  ext x; change (∑ y : Y, ∑ m : M, D.tildeDist.p ((x, y), m)) = _; dsimp only [tildeDist]; split_ifs with h0
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Y)),
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := M))]
  · simp_rw [← Finset.sum_div]; rw [D.sum_ym_eq_px_αx x, mul_div_cancel_right₀ _ h0]
/-- Repaired `[JY12-E1]` good-normalization set `G₁` with all three bounds `α_xy, α_x, α_y`. -/
def goodG1 (D : SubnormData X Y M) (xy : X × Y) : Prop :=
  0 < D.p.p xy ∧ |1 - D.αxy xy.1 xy.2 / D.q| ≤ 1 / 2 ∧
  |1 - D.αx xy.1 / D.q| ≤ 1 / 2 ∧ |1 - D.αy xy.2 / D.q| ≤ 1 / 2
/-- Conditional distribution `M_{xy} = condSnd jointXYM (x, y)`. -/
noncomputable def mCondXY [Nonempty M] (D : SubnormData X Y M) (xy : X × Y) : ProbDist M := condSnd D.jointXYM xy
/-- Conditional distribution `M_x = condSnd xmDist x`. -/
noncomputable def mCondX [Nonempty M] (D : SubnormData X Y M) (x : X) : ProbDist M := condSnd D.xmDist x
/-- Conditional distribution `M_y = condSnd ymDist y`. -/
noncomputable def mCondY [Nonempty M] (D : SubnormData X Y M) (y : Y) : ProbDist M := condSnd D.ymDist y
/-- Exact formula `Pr[M_{xy} = m] = u_x(m) u_y(m) / α_{xy}` (`JY12` Eq. 9). -/
theorem mCondXY_p [Nonempty M] (D : SubnormData X Y M) {xy : X × Y} (hpos : 0 < D.xyDist.p xy) (m : M) :
    (D.mCondXY xy).p m = D.ux xy.1 m * D.uy xy.2 m / D.αxy xy.1 xy.2 := by
  rcases xy with ⟨x, y⟩; unfold mCondXY; rw [condSnd_p_of_pos D.jointXYM hpos]
  change D.jointXYM.p ((x, y), m) / D.xyDist.p (x, y) = _; rw [D.xyDist_p]; unfold jointXYM; dsimp only
  have hp : D.p.p (x, y) ≠ 0 := fun h0 => by rw [D.xyDist_p, h0, zero_mul, zero_div] at hpos; exact lt_irrefl _ hpos
  have hα : D.αxy x y ≠ 0 := fun h0 => by rw [D.xyDist_p, h0, mul_zero, zero_div] at hpos; exact lt_irrefl _ hpos
  field_simp [hp, hα, ne_of_gt D.q_pos_val]
/-- Exact formula `Pr[M_x = m] = u_x(m) v_x(m) / α_x` (`JY12` Eq. 10). -/
theorem mCondX_p [Nonempty M] (D : SubnormData X Y M) {x : X} (hpos : 0 < (fstMarginal D.xyDist).p x) (m : M) :
    (D.mCondX x).p m = D.ux x m * D.vx x m / D.αx x := by
  have hfst : (fstMarginal D.xmDist).p x = (fstMarginal D.xyDist).p x := Finset.sum_comm
  unfold mCondX; rw [condSnd_p_of_pos D.xmDist (hfst ▸ hpos), hfst, D.xMarg_p x]
  have hpx : (fstMarginal D.p).p x ≠ 0 := fun h0 => by
    rw [D.xMarg_p, h0, zero_mul, zero_div] at hpos; exact lt_irrefl _ hpos
  have hα : D.αx x ≠ 0 := fun h0 => by rw [D.xMarg_p, h0, mul_zero, zero_div] at hpos; exact lt_irrefl _ hpos
  have hxm : D.xmDist.p (x, m) = (fstMarginal D.p).p x * D.ux x m * D.vx x m / D.q := by
    unfold xmDist jointXYM vx; dsimp only; rw [← Finset.sum_div]; simp only [hpx, ↓reduceIte]; congr 1
    rw [show (fstMarginal D.p).p x * D.ux x m * ((∑ y : Y, D.p.p (x, y) * D.uy y m) / (fstMarginal D.p).p x) =
      D.ux x m * ∑ y : Y, D.p.p (x, y) * D.uy y m by field_simp [hpx], Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hxm]; field_simp [hpx, hα, ne_of_gt D.q_pos_val]
/-- Exact formula `Pr[M_y = m] = u_y(m) v_y(m) / α_y` (`JY12` Eq. 11). -/
theorem mCondY_p [Nonempty M] (D : SubnormData X Y M) {y : Y} (hpos : 0 < (sndMarginal D.xyDist).p y) (m : M) :
    (D.mCondY y).p m = D.uy y m * D.vy y m / D.αy y := by
  have hfst : (fstMarginal D.ymDist).p y = (sndMarginal D.xyDist).p y := Finset.sum_comm
  unfold mCondY; rw [condSnd_p_of_pos D.ymDist (hfst ▸ hpos), hfst, D.yMarg_p y]
  have hpy : (sndMarginal D.p).p y ≠ 0 := fun h0 => by
    rw [D.yMarg_p, h0, zero_mul, zero_div] at hpos; exact lt_irrefl _ hpos
  have hα : D.αy y ≠ 0 := fun h0 => by rw [D.yMarg_p, h0, mul_zero, zero_div] at hpos; exact lt_irrefl _ hpos
  have hym : D.ymDist.p (y, m) = (sndMarginal D.p).p y * D.uy y m * D.vy y m / D.q := by
    unfold ymDist jointXYM vy; dsimp only; rw [← Finset.sum_div]; simp only [hpy, ↓reduceIte]; congr 1
    rw [show (sndMarginal D.p).p y * D.uy y m * ((∑ x : X, D.p.p (x, y) * D.ux x m) / (sndMarginal D.p).p y) =
      D.uy y m * ∑ x : X, D.p.p (x, y) * D.ux x m by field_simp [hpy], Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hym]; field_simp [hpy, hα, ne_of_gt D.q_pos_val]
private theorem xyDist_absCont_p (D : SubnormData X Y M) : AbsCont D.xyDist D.p := fun ⟨x, y⟩ hxy => by
  rw [D.xyDist_p] at hxy; by_contra hle
  rw [le_antisymm (not_lt.mp hle) (D.p.nonneg (x, y)), zero_mul, zero_div] at hxy; exact lt_irrefl _ hxy
private theorem pos_of_mul_div_pos {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (h : 0 < a * b / c) : 0 < b := by
  by_contra hle; linarith [div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha (not_lt.mp hle)) hc.le]
private theorem mCondXY_absCont_mCondX [Nonempty M] (D : SubnormData X Y M) {xy : X × Y}
    (hpos : 0 < D.xyDist.p xy) : AbsCont (D.mCondXY xy) (D.mCondX xy.1) := fun m hm => by
  rcases xy with ⟨x, y⟩; have hqx := lt_of_lt_of_le hpos (le_fstMarginal D.xyDist x y)
  have hp := D.xyDist_absCont_p (x, y) hpos; rw [D.mCondXY_p hpos m] at hm; rw [D.mCondX_p hqx m]
  have hαxy := pos_of_mul_div_pos hp.le D.q_pos_val (D.xyDist_p x y ▸ hpos)
  have hαx := pos_of_mul_div_pos ((fstMarginal D.p).nonneg x) D.q_pos_val (D.xMarg_p x ▸ hqx)
  have hnum : 0 < D.ux x m * D.uy y m := by have := mul_pos hm hαxy; rwa [div_mul_cancel₀ _ (ne_of_gt hαxy)] at this
  have hpx := lt_of_lt_of_le hp (le_fstMarginal D.p x y)
  exact div_pos (mul_pos (pos_of_mul_pos_left hnum (D.uy_bounds _ _).1) (by
    unfold vx; simp only [ne_of_gt hpx, ↓reduceIte]
    exact div_pos (lt_of_lt_of_le (mul_pos hp (pos_of_mul_pos_right hnum (D.ux_bounds _ _).1))
      (Finset.single_le_sum (fun y' _ => mul_nonneg (D.p.nonneg (x, y')) (D.uy_bounds y' m).1) (Finset.mem_univ y)))
      hpx)) hαx
private theorem mCondXY_absCont_mCondY [Nonempty M] (D : SubnormData X Y M) {xy : X × Y}
    (hpos : 0 < D.xyDist.p xy) : AbsCont (D.mCondXY xy) (D.mCondY xy.2) := fun m hm => by
  rcases xy with ⟨x, y⟩; have hqy := lt_of_lt_of_le hpos (le_sndMarginal D.xyDist x y)
  have hp := D.xyDist_absCont_p (x, y) hpos; rw [D.mCondXY_p hpos m] at hm; rw [D.mCondY_p hqy m]
  have hαxy := pos_of_mul_div_pos hp.le D.q_pos_val (D.xyDist_p x y ▸ hpos)
  have hαy := pos_of_mul_div_pos ((sndMarginal D.p).nonneg y) D.q_pos_val (D.yMarg_p y ▸ hqy)
  have hnum : 0 < D.ux x m * D.uy y m := by have := mul_pos hm hαxy; rwa [div_mul_cancel₀ _ (ne_of_gt hαxy)] at this
  have hpy := lt_of_lt_of_le hp (le_sndMarginal D.p x y)
  exact div_pos (mul_pos (pos_of_mul_pos_right hnum (D.ux_bounds _ _).1) (by
    unfold vy; simp only [ne_of_gt hpy, ↓reduceIte]
    exact div_pos (lt_of_lt_of_le (mul_pos hp (pos_of_mul_pos_left hnum (D.uy_bounds _ _).1))
      (Finset.single_le_sum (fun x' _ => mul_nonneg (D.p.nonneg (x', y)) (D.ux_bounds x' m).1) (Finset.mem_univ x)))
      hpy)) hαy
/-- Good-information set `G₂` (`JY12` Eq. 13). -/
def goodG2 [Nonempty M] (D : SubnormData X Y M) (c ε : ℝ) (xy : X × Y) : Prop :=
  0 < D.xyDist.p xy ∧ kl2 (D.mCondXY xy) (D.mCondX xy.1) + kl2 (D.mCondXY xy) (D.mCondY xy.2) ≤ c / ε
/-- Clipped overlap weight `w_{xy}(m) = min(u_x(m), 2^Δ v_y(m)) · min(u_y(m), 2^Δ v_x(m))`. -/
noncomputable def wxy (D : SubnormData X Y M) (Δ : ℕ) (x : X) (y : Y) (m : M) : ℝ :=
  min (D.ux x m) ((2 : ℝ) ^ Δ * D.vy y m) * min (D.uy y m) ((2 : ℝ) ^ Δ * D.vx x m)
/-- Good-ratio set `G` (`JY12` Eq. 14). -/
def goodG [Nonempty M] (D : SubnormData X Y M) (Δ : ℕ) (ε : ℝ) (xy : X × Y) : Prop :=
  1 - 2 * ε ≤ evProb (D.mCondXY xy)
    (fun m => D.ux xy.1 m ≤ (2 : ℝ) ^ Δ * D.vy xy.2 m ∧ D.uy xy.2 m ≤ (2 : ℝ) ^ Δ * D.vx xy.1 m)
/-- **`JY12` Claim 1(4):** If `Δ ≥ (c / ε + 1) / ε + 2`, then `G₁ ∩ G₂ ⊆ G`. -/
theorem claim1_G1_inter_G2_sub_G [Nonempty M] (D : SubnormData X Y M) {c ε : ℝ} {Δ : ℕ}
    (_hc : 0 ≤ c) (hε0 : 0 < ε) (hε1 : ε < 1) (hΔ : (c / ε + 1) / ε + 2 ≤ (Δ : ℝ))
    {xy : X × Y} (h1 : D.goodG1 xy) (h2 : D.goodG2 c ε xy) : D.goodG Δ ε xy := by
  have hq := D.q_pos_val; obtain ⟨_, hαxy_b, hαx_b, hαy_b⟩ := h1; obtain ⟨hxy_pos, hkl_sum⟩ := h2
  have hqx := lt_of_lt_of_le hxy_pos (le_fstMarginal _ _ _); have hqy := lt_of_lt_of_le hxy_pos (le_sndMarginal _ _ _)
  have hacX := D.mCondXY_absCont_mCondX hxy_pos; have hacY := D.mCondXY_absCont_mCondY hxy_pos
  have hα_lu : ∀ {a : ℝ}, |1 - a / D.q| ≤ 1 / 2 → (1 / 2) * D.q ≤ a ∧ a ≤ (3 / 2) * D.q := fun {a} hb => by
    have ha := abs_le.mp hb
    exact ⟨by linarith [(le_div_iff₀ hq).mp (by linarith : 1 / 2 ≤ a / D.q)],
           by linarith [(div_le_iff₀ hq).mp (by linarith : a / D.q ≤ 3 / 2)]⟩
  have hαxy_lu := hα_lu hαxy_b; have hαx_lu := hα_lu hαx_b; have hαy_lu := hα_lu hαy_b
  have hαxy_pos : 0 < D.αxy xy.1 xy.2 := by linarith
  have ⟨hαx_pos, hαy_pos⟩ : 0 < D.αx xy.1 ∧ 0 < D.αy xy.2 := ⟨by linarith, by linarith⟩
  have hside : ∀ (Q : ProbDist M) (u1 u2 v : M → ℝ) (α : ℝ),
      AbsCont (D.mCondXY xy) Q → kl2 (D.mCondXY xy) Q ≤ c / ε → 0 < α → D.αxy xy.1 xy.2 / α ≤ 4 →
      (∀ m, 0 ≤ u1 m) → (∀ m, 0 ≤ u2 m) → (∀ m, 0 ≤ v m) →
      (∀ m, (D.mCondXY xy).p m = u1 m * u2 m / D.αxy xy.1 xy.2) → (∀ m, Q.p m = u1 m * v m / α) →
      1 - ε ≤ evProb (D.mCondXY xy) (fun m => u2 m ≤ (2 : ℝ) ^ Δ * v m) := by
    intro Q u1 u2 v α hac hkl hα hrat hu1 hu2 hv hp hq'
    refine (jy12_fact6_substate hac hε0 hε1).trans (Finset.sum_le_sum fun m _ => ?_)
    rcases ((D.mCondXY xy).nonneg m).eq_or_lt with h0 | hpos; simp [← h0]
    split_ifs with hratio hgoal; exact le_rfl
    · exfalso; apply hgoal; dsimp only at hratio; rw [hp m, hq' m] at hratio; rw [hp m] at hpos
      have hnum : 0 < u1 m * u2 m := by
        have := mul_pos hpos hαxy_pos; rwa [div_mul_cancel₀ _ (ne_of_gt hαxy_pos)] at this
      have hmul := mul_le_mul_of_nonneg_left hratio hαxy_pos.le; rw [mul_div_cancel₀ _ (ne_of_gt hαxy_pos)] at hmul
      have h1' : u2 m ≤ (D.αxy xy.1 xy.2 / α) * (2 : ℝ) ^ ((kl2 (D.mCondXY xy) Q + 1) / ε) * v m :=
        le_of_mul_le_mul_left (by
          have : D.αxy xy.1 xy.2 * ((2 : ℝ) ^ ((kl2 (D.mCondXY xy) Q + 1) / ε) * (u1 m * v m / α)) =
              u1 m * ((D.αxy xy.1 xy.2 / α) * (2 : ℝ) ^ ((kl2 (D.mCondXY xy) Q + 1) / ε) * v m) := by ring
          linarith) (pos_of_mul_pos_left hnum (hu2 m))
      have hpow : 4 * (2 : ℝ) ^ ((kl2 (D.mCondXY xy) Q + 1) / ε) ≤ (2 : ℝ) ^ Δ := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [div_le_div_of_nonneg_right (by linarith : kl2 (D.mCondXY xy) Q + 1 ≤ c / ε + 1) hε0.le])
      exact h1'.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hrat (by positivity)).trans hpow) (hv m))
    · exact hpos.le
    · exact le_rfl
  have hEX := hside (D.mCondX xy.1) (D.ux xy.1) (D.uy xy.2) (D.vx xy.1) (D.αx xy.1) hacX
    (by linarith [kl2_nonneg hacY]) hαx_pos ((div_le_iff₀ hαx_pos).mpr (by linarith))
    (fun m => (D.ux_bounds _ m).1) (fun m => (D.uy_bounds _ m).1) (fun m => (D.vx_bounds _ m).1)
    (fun m => D.mCondXY_p hxy_pos m) (fun m => D.mCondX_p hqx m)
  have hEY := hside (D.mCondY xy.2) (D.uy xy.2) (D.ux xy.1) (D.vy xy.2) (D.αy xy.2) hacY
    (by linarith [kl2_nonneg hacX]) hαy_pos ((div_le_iff₀ hαy_pos).mpr (by linarith))
    (fun m => (D.uy_bounds _ m).1) (fun m => (D.ux_bounds _ m).1) (fun m => (D.vy_bounds _ m).1)
    (fun m => by rw [D.mCondXY_p hxy_pos m, mul_comm]) (fun m => D.mCondY_p hqy m)
  have hor := evProb_or_le (D.mCondXY xy) (fun m => ¬ (D.ux xy.1 m ≤ (2 : ℝ) ^ Δ * D.vy xy.2 m))
    (fun m => ¬ (D.uy xy.2 m ≤ (2 : ℝ) ^ Δ * D.vx xy.1 m))
  have hm := evProb_mono (D.mCondXY xy) (E₁ := fun m => ¬ (D.ux xy.1 m ≤ (2 : ℝ) ^ Δ * D.vy xy.2 m ∧
      D.uy xy.2 m ≤ (2 : ℝ) ^ Δ * D.vx xy.1 m))
    (E₂ := fun m => ¬ (D.ux xy.1 m ≤ (2 : ℝ) ^ Δ * D.vy xy.2 m) ∨ ¬ (D.uy xy.2 m ≤ (2 : ℝ) ^ Δ * D.vx xy.1 m))
    fun _ h => not_and_or.mp h
  unfold goodG; rw [evProb_not, evProb_not] at hor; rw [evProb_not] at hm; linarith
private noncomputable def finMinOpt {T : ℕ} (P : Fin T → Prop) [DecidablePred P] : Option (Fin T) :=
  if h : (Finset.univ.filter P).Nonempty then some ((Finset.univ.filter P).min' h) else none
private theorem finMinOpt_eq_some_iff {T : ℕ} (P : Fin T → Prop) [DecidablePred P] (i : Fin T) :
    finMinOpt P = some i ↔ P i ∧ ∀ j : Fin T, j < i → ¬ P j := by
  unfold finMinOpt; split_ifs with h
  · simp only [Option.some.injEq]
    refine ⟨fun heq => by subst heq; exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ h)).2, fun j hj hPj =>
      not_le_of_gt hj (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPj⟩))⟩, fun ⟨hPi, hmin⟩ =>
      le_antisymm (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩))
        (by by_contra hlt; exact hmin _ (not_le.mp hlt) (Finset.mem_filter.mp (Finset.min'_mem _ h)).2)⟩
  · exact ⟨fun hc => (by cases hc), fun ⟨hPi, _⟩ => (h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩⟩).elim⟩
private theorem card_filter_lt_fin {T : ℕ} (i : Fin T) : (Finset.univ.filter fun l : Fin T => l < i).card = i.1 := by
  have hbi := Finset.card_bij (s := Finset.univ.filter fun l : Fin T => l < i) (t := Finset.range i.1) (fun l _ => l.1)
    (fun l hl => Finset.mem_range.mpr (Finset.mem_filter.mp hl).2) (fun _ _ _ _ h => Fin.ext h)
    (fun n hn => ⟨⟨n, lt_trans (Finset.mem_range.mp hn) i.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
  rwa [Finset.card_range] at hbi
private theorem geom_sum_fin {a : ℝ} (ha : a ≠ 0) (T : ℕ) : (∑ i : Fin T, (1 - a) ^ i.1) = (1 - (1 - a) ^ T) / a := by
  have h := geom_sum_mul (1 - a) T; rw [← Fin.sum_univ_eq_sum_range] at h; rw [eq_div_iff ha]; linarith
/-- Product distribution over `T` i.i.d. copies of `D`. -/
noncomputable def iidProbDist {Ω : Type*} [Fintype Ω] (T : ℕ) (D : ProbDist Ω) : ProbDist (Fin T → Ω) :=
  ⟨fun f => ∏ i : Fin T, D.p (f i), fun _ => Finset.prod_nonneg fun _ _ => D.nonneg _,
   by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => D.sum_one⟩
/-- Independence factorization for `iidProbDist`. -/
theorem iidProbDist_evProb_forall {Ω : Type*} [Fintype Ω] (T : ℕ) (D : ProbDist Ω) (P : Fin T → Ω → Prop) :
    evProb (iidProbDist T D) (fun f => ∀ i : Fin T, P i (f i)) = ∏ i : Fin T, evProb D (P i) := by
  classical
  rw [evProb_eq_probEvent]; simp_rw [evProb_eq_probEvent]; unfold probEvent iidProbDist; dsimp only
  simp_rw [show ∀ f : Fin T → Ω, (if ∀ i, P i (f i) then ∏ i : Fin T, D.p (f i) else 0) =
      ∏ i : Fin T, if P i (f i) then D.p (f i) else 0 from fun f => by
    by_cases h : ∀ i, P i (f i); simp [h]
    simp only [h, ↓reduceIte]; push Not at h; obtain ⟨i0, hi0⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])).symm]
  exact (Fintype.prod_sum fun i ω => if P i ω then D.p ω else 0).symm
private noncomputable def criticalSet (D : SubnormData X Y M) (Δ : ℕ) : Finset ℝ := by
  classical
  exact (Finset.univ.image fun xm : X × M => D.ux xm.1 xm.2) ∪
        (Finset.univ.image fun ym : Y × M => D.uy ym.1 ym.2) ∪
        (Finset.univ.image fun xm : X × M => (2 : ℝ) ^ Δ * D.vx xm.1 xm.2) ∪
        (Finset.univ.image fun ym : Y × M => (2 : ℝ) ^ Δ * D.vy ym.1 ym.2)
private theorem criticalSet_bounds (D : SubnormData X Y M) (Δ : ℕ) :
    ∀ r ∈ D.criticalSet Δ, 0 ≤ r ∧ r ≤ (2 : ℝ) ^ Δ := by
  classical
  intro r hr; have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ Δ := one_le_pow₀ (by norm_num)
  unfold criticalSet at hr; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hr
  rcases hr with (((⟨⟨x, m⟩, rfl⟩ | ⟨⟨y, m⟩, rfl⟩) | ⟨⟨x, m⟩, rfl⟩) | ⟨⟨y, m⟩, rfl⟩)
  · exact ⟨(D.ux_bounds x m).1, (D.ux_bounds x m).2.trans h1le⟩
  · exact ⟨(D.uy_bounds y m).1, (D.uy_bounds y m).2.trans h1le⟩
  · have hb := D.vx_bounds x m; exact ⟨mul_nonneg (by positivity) hb.1, by nlinarith⟩
  · have hb := D.vy_bounds y m; exact ⟨mul_nonneg (by positivity) hb.1, by nlinarith⟩
/-- Exact sorted threshold grid `st` for `(D, Δ)` on `[0, 2^Δ]` (`[JY12-E2]`). -/
noncomputable def thresholdGrid (D : SubnormData X Y M) (Δ : ℕ) : SortedThresholds ((2 : ℝ) ^ Δ) :=
  (mkSortedThresholds (by positivity : (0 : ℝ) < (2 : ℝ) ^ Δ) (D.criticalSet Δ) (D.criticalSet_bounds Δ)).1
private theorem thresholdGrid_mem (D : SubnormData X Y M) (Δ : ℕ) (x : X) (y : Y) (m : M) :
    (∃ k, (D.thresholdGrid Δ).pts k = D.ux x m) ∧ (∃ k, (D.thresholdGrid Δ).pts k = D.uy y m) ∧
    (∃ k, (D.thresholdGrid Δ).pts k = (2 : ℝ) ^ Δ * D.vx x m) ∧
    (∃ k, (D.thresholdGrid Δ).pts k = (2 : ℝ) ^ Δ * D.vy y m) := by
  classical
  have hmem := (mkSortedThresholds (by positivity : (0 : ℝ) < (2 : ℝ) ^ Δ)
    (D.criticalSet Δ) (D.criticalSet_bounds Δ)).2
  exact ⟨hmem _ (by simp [criticalSet]), hmem _ (by simp [criticalSet]),
    hmem _ (by simp [criticalSet]), hmem _ (by simp [criticalSet])⟩
/-- Single trial distribution `(m, α, β) ~ Unif(M) ⊗ st ⊗ st`. -/
noncomputable def singleTrialDist [Nonempty M] (D : SubnormData X Y M) (Δ : ℕ) :
    ProbDist (M × Fin (D.thresholdGrid Δ).L × Fin (D.thresholdGrid Δ).L) :=
  let td := (D.thresholdGrid Δ).toProbDist (by positivity); prodProbDist (unifProbDist M) (prodProbDist td td)
/-- Alice's acceptance predicate on a single trial `(m, jα, jβ)`. -/
def aliceAcc (D : SubnormData X Y M) (Δ : ℕ) (x : X)
    (tr : M × Fin (D.thresholdGrid Δ).L × Fin (D.thresholdGrid Δ).L) : Prop :=
  (D.thresholdGrid Δ).pts tr.2.1.succ ≤ D.ux x tr.1 ∧ (D.thresholdGrid Δ).pts tr.2.2.succ ≤ (2 : ℝ) ^ Δ * D.vx x tr.1
/-- Bob's acceptance predicate on a single trial `(m, jα, jβ)`. -/
def bobAcc (D : SubnormData X Y M) (Δ : ℕ) (y : Y)
    (tr : M × Fin (D.thresholdGrid Δ).L × Fin (D.thresholdGrid Δ).L) : Prop :=
  (D.thresholdGrid Δ).pts tr.2.1.succ ≤ (2 : ℝ) ^ Δ * D.vy y tr.1 ∧ (D.thresholdGrid Δ).pts tr.2.2.succ ≤ D.uy y tr.1
/-- Exact single-trial probabilities (`JY12` Claim 2(1), zero discretization error). -/
theorem singleTrial_probs [Nonempty M] (D : SubnormData X Y M) (Δ : ℕ) (x : X) (y : Y) :
    evProb (D.singleTrialDist Δ) (D.aliceAcc Δ x) = D.αx x / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ) ∧
    evProb (D.singleTrialDist Δ) (D.bobAcc Δ y) = D.αy y / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ) ∧
    ∀ m : M, evProb (D.singleTrialDist Δ) (fun tr => D.aliceAcc Δ x tr ∧ D.bobAcc Δ y tr ∧ tr.1 = m) =
      D.wxy Δ x y m / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ) := by
  classical
  have hB : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
  have hM : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set st := D.thresholdGrid Δ; set td := st.toProbDist hB
  have hsplit : ∀ (P : M × (Fin st.L × Fin st.L) → Prop), evProb (D.singleTrialDist Δ) P =
      (Fintype.card M : ℝ)⁻¹ * ∑ m : M, evProb (prodProbDist td td) (fun ab => P (m, ab)) := fun P => by
    unfold singleTrialDist; rw [evProb_prod_eq_sum]; unfold unifProbDist; dsimp only; rw [← Finset.mul_sum]
  have hpair_avg : ∀ (a b : M → ℝ), (∀ m, ∃ k, st.pts k = a m) → (∀ m, ∃ k, st.pts k = b m) →
      evProb (D.singleTrialDist Δ) (fun tr => st.pts tr.2.1.succ ≤ a tr.1 ∧ st.pts tr.2.2.succ ≤ b tr.1) =
        (∑ m : M, a m * b m) / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ) := fun a b ha hb => by
    rw [hsplit]
    simp_rw [show ∀ m : M, evProb (prodProbDist td td)
        (fun ab => st.pts ab.1.succ ≤ a m ∧ st.pts ab.2.succ ≤ b m) = a m * b m / ((2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ) from
      fun m => by
        rw [evProb_prod_and td td (fun j => st.pts j.succ ≤ a m) (fun j => st.pts j.succ ≤ b m)]
        obtain ⟨k1, hk1⟩ := ha m; obtain ⟨k2, hk2⟩ := hb m
        rw [← hk1, ← hk2, st.prob_le_pt hB k1, st.prob_le_pt hB k2, hk1, hk2]; field_simp [ne_of_gt hB],
      ← Finset.sum_div]; field_simp [hM, ne_of_gt hB]
  refine ⟨?_, ?_, fun m => ?_⟩
  · rw [show D.aliceAcc Δ x = fun tr => st.pts tr.2.1.succ ≤ D.ux x tr.1 ∧
        st.pts tr.2.2.succ ≤ (2 : ℝ) ^ Δ * D.vx x tr.1 from rfl,
      hpair_avg _ _ (fun m => (D.thresholdGrid_mem Δ x y m).1) (fun m => (D.thresholdGrid_mem Δ x y m).2.2.1),
      show (∑ m : M, D.ux x m * ((2 : ℝ) ^ Δ * D.vx x m)) = (2 : ℝ) ^ Δ * D.αx x by
        rw [← D.sum_ux_vx_eq_αx x, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    field_simp [hM, ne_of_gt hB]
  · rw [show D.bobAcc Δ y = fun tr => st.pts tr.2.1.succ ≤ (2 : ℝ) ^ Δ * D.vy y tr.1 ∧
        st.pts tr.2.2.succ ≤ D.uy y tr.1 from rfl,
      hpair_avg _ _ (fun m => (D.thresholdGrid_mem Δ x y m).2.2.2) (fun m => (D.thresholdGrid_mem Δ x y m).2.1),
      show (∑ m : M, (2 : ℝ) ^ Δ * D.vy y m * D.uy y m) = (2 : ℝ) ^ Δ * D.αy y by
        rw [← D.sum_uy_vy_eq_αy y, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    field_simp [hM, ne_of_gt hB]
  · rw [hsplit, Finset.sum_congr rfl fun m' _ => show evProb (prodProbDist td td)
        (fun ab => D.aliceAcc Δ x (m', ab) ∧ D.bobAcc Δ y (m', ab) ∧ m' = m) =
        if m' = m then evProb (prodProbDist td td) (fun ab =>
          (st.pts ab.1.succ ≤ D.ux x m ∧ st.pts ab.1.succ ≤ (2 : ℝ) ^ Δ * D.vy y m) ∧
          (st.pts ab.2.succ ≤ D.uy y m ∧ st.pts ab.2.succ ≤ (2 : ℝ) ^ Δ * D.vx x m)) else 0 by
      by_cases hm : m' = m
      · subst hm; simp only [↓reduceIte]; exact evProb_congr _ fun ab => by unfold aliceAcc bobAcc; tauto
      · simp only [hm, ↓reduceIte]; rw [evProb_eq_probEvent]; unfold probEvent
        exact Finset.sum_eq_zero fun _ _ => by simp,
      Finset.sum_ite_eq' Finset.univ m]; simp only [Finset.mem_univ, ↓reduceIte]
    rw [evProb_prod_and td td
      (fun j => st.pts j.succ ≤ D.ux x m ∧ st.pts j.succ ≤ (2 : ℝ) ^ Δ * D.vy y m)
      (fun j => st.pts j.succ ≤ D.uy y m ∧ st.pts j.succ ≤ (2 : ℝ) ^ Δ * D.vx x m)]
    have hm := D.thresholdGrid_mem Δ x y m
    rw [st.prob_le_min hB hm.1 hm.2.2.2, st.prob_le_min hB hm.2.1 hm.2.2.1]; unfold wxy; field_simp [hM, ne_of_gt hB]
/-- Sub-normalized rejection-sampling protocol `Π'` (`JY12 Figure 1`, `0` `MeasureTheory`). -/
noncomputable def piPrime [Nonempty M] {Z : Type} (D : SubnormData X Y M) (out : M → Z) (Δ T k : ℕ) :
    ZeroCommProto X Y Z where
  Coin := (Fin T → M × Fin (D.thresholdGrid Δ).L × Fin (D.thresholdGrid Δ).L) × ((Fin T → ZMod (2 ^ k)) × ZMod (2 ^ k))
  coinFintype := by letI : NeZero (2 ^ k) := ⟨two_pow_ne_zero k⟩; infer_instance
  coinDist := prodProbDist (iidProbDist T (D.singleTrialDist Δ)) (zmodHashDist T k)
  alice x ω := by
    classical exact match finMinOpt (fun i : Fin T => D.aliceAcc Δ x (ω.1 i)) with
      | some i => if ω.2.1 i = ω.2.2 then some (out (ω.1 i).1) else none | none => none
  bob y ω := by
    classical exact match finMinOpt (fun j : Fin T => D.bobAcc Δ y (ω.1 j) ∧ ω.2.1 j = ω.2.2) with
      | some j => some (out (ω.1 j).1) | none => none
/-- Event `E(x, y)`: smallest accepted Alice trial `i` also satisfies `i ∈ B(y) ∧ h i = r`. -/
def eventE [Nonempty M] {Z : Type} (D : SubnormData X Y M) (out : M → Z) (Δ T k : ℕ) (x : X) (y : Y)
    (ω : (D.piPrime out Δ T k).Coin) : Prop :=
  ∃ i : Fin T, D.aliceAcc Δ x (ω.1 i) ∧ (∀ j < i, ¬ D.aliceAcc Δ x (ω.1 j)) ∧ D.bobAcc Δ y (ω.1 i) ∧ ω.2.1 i = ω.2.2
/-- Collision event `B_{c,A}(x, y)`: `i = min A` with `h i = r` and some `j ≠ i` in `B` has `h j = r`. -/
def eventBcA [Nonempty M] {Z : Type} (D : SubnormData X Y M) (out : M → Z) (Δ T k : ℕ) (x : X) (y : Y)
    (ω : (D.piPrime out Δ T k).Coin) : Prop :=
  ∃ i : Fin T, D.aliceAcc Δ x (ω.1 i) ∧ (∀ j < i, ¬ D.aliceAcc Δ x (ω.1 j)) ∧ ω.2.1 i = ω.2.2 ∧
    ∃ j : Fin T, j ≠ i ∧ D.bobAcc Δ y (ω.1 j) ∧ ω.2.1 j = ω.2.2
/-- Exact set sandwich `H := (E ∧ ¬ B_{c,A}) ⊆ Agree ⊆ E ∪ B_{c,A}`. -/
theorem piPrime_agree_sandwich [Nonempty M] {Z : Type} (D : SubnormData X Y M) (out : M → Z) (Δ T k : ℕ) (x : X)
    (y : Y) (ω : (D.piPrime out Δ T k).Coin) :
    ((D.eventE out Δ T k x y ω ∧ ¬ D.eventBcA out Δ T k x y ω) → (D.piPrime out Δ T k).agree x y ω) ∧
    ((D.piPrime out Δ T k).agree x y ω → D.eventE out Δ T k x y ω ∨ D.eventBcA out Δ T k x y ω) := by
  classical
  refine ⟨fun ⟨⟨i, hAi, hmin, hBi, hhi⟩, hnoBc⟩ => ?_, fun ⟨heq, hsome⟩ => ?_⟩
  · have hfA := (finMinOpt_eq_some_iff (fun l : Fin T => D.aliceAcc Δ x (ω.1 l)) i).mpr ⟨hAi, hmin⟩
    have hfB := (finMinOpt_eq_some_iff (fun j : Fin T => D.bobAcc Δ y (ω.1 j) ∧ ω.2.1 j = ω.2.2) i).mpr
      ⟨⟨hBi, hhi⟩, fun j hj ⟨hBj, hhj⟩ => hnoBc ⟨i, hAi, hmin, hhi, j, ne_of_lt hj, hBj, hhj⟩⟩
    unfold ZeroCommProto.agree piPrime; dsimp only; rw [hfA, hfB]; simp [hhi]
  · unfold piPrime at heq hsome; dsimp only at heq hsome
    cases hfA : finMinOpt (fun l : Fin T => D.aliceAcc Δ x (ω.1 l)) with
    | none => rw [hfA] at hsome; simp at hsome
    | some i =>
        rw [hfA] at heq hsome; have hhi : ω.2.1 i = ω.2.2 := by by_contra hne; simp [hne] at hsome
        obtain ⟨hAi, hmin⟩ := (finMinOpt_eq_some_iff _ i).mp hfA; simp only [hhi, ↓reduceIte] at heq
        cases hfB : finMinOpt (fun j : Fin T => D.bobAcc Δ y (ω.1 j) ∧ ω.2.1 j = ω.2.2) with
        | none => rw [hfB] at heq; cases heq
        | some j =>
            obtain ⟨⟨hBj, hhj⟩, _⟩ := (finMinOpt_eq_some_iff _ j).mp hfB
            by_cases hji : j = i; subst hji; exact Or.inl ⟨j, hAi, hmin, hBj, hhi⟩
            exact Or.inr ⟨i, hAi, hmin, hhi, j, hji, hBj, hhj⟩
private theorem evProb_exists_unique_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι] (D : ProbDist Ω) (P : ι → Ω → Prop)
    (huniq : ∀ ω i₁ i₂, P i₁ ω → P i₂ ω → i₁ = i₂) : evProb D (fun ω => ∃ i : ι, P i ω) = ∑ i : ι, evProb D (P i) := by
  classical
  rw [evProb_eq_probEvent]; simp_rw [evProb_eq_probEvent]; unfold probEvent; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_; by_cases hex : ∃ i : ι, P i ω
  · obtain ⟨i0, hi0⟩ := hex; simp only [show ∃ i : ι, P i ω from ⟨i0, hi0⟩, ↓reduceIte]; symm
    rw [Finset.sum_eq_single i0]; simp [hi0]
    · intro i _ hne; split_ifs with h; exact absurd (huniq ω i i0 h hi0) hne; rfl
    · intro hm; exact absurd (Finset.mem_univ i0) hm
  · simp only [hex, ↓reduceIte]
    exact (Finset.sum_eq_zero fun i _ => by simp [show ¬ P i ω from fun h => hex ⟨i, h⟩]).symm
private theorem prod_ite_lt_fin {T : ℕ} (s : Finset (Fin T)) (i : Fin T) (a : ℝ) :
    (∏ l ∈ s, if l < i then a else 1) = a ^ (s.filter (· < i)).card := by rw [← Finset.prod_filter, Finset.prod_const]
private theorem piPrime_evProb_prod_and [Nonempty M] {Z : Type} (D : SubnormData X Y M) (out : M → Z)
    (Δ T k : ℕ) (E₁ : (Fin T → M × Fin (D.thresholdGrid Δ).L × Fin (D.thresholdGrid Δ).L) → Prop)
    (E₂ : ((Fin T → ZMod (2 ^ k)) × ZMod (2 ^ k)) → Prop) :
    evProb (D.piPrime out Δ T k).coinDist (fun ω => E₁ ω.1 ∧ E₂ ω.2) =
      evProb (iidProbDist T (D.singleTrialDist Δ)) E₁ * evProb (zmodHashDist T k) E₂ := by
  rw [← evProb_prod_and]; unfold evProb probEvent piPrime; dsimp only
/-- Exact formula for `Pr[eventE ∧ (ω.1 i).1 = m | x, y]`. -/
theorem piPrime_eventE_prob_eq [Nonempty M] {Z : Type} (D : SubnormData X Y M) (out : M → Z)
    (Δ T k : ℕ) (x : X) (y : Y) (m : M) :
    evProb (D.piPrime out Δ T k).coinDist (fun ω =>
      ∃ i : Fin T, D.aliceAcc Δ x (ω.1 i) ∧ (∀ j < i, ¬ D.aliceAcc Δ x (ω.1 j)) ∧
        D.bobAcc Δ y (ω.1 i) ∧ ω.2.1 i = ω.2.2 ∧ (ω.1 i).1 = m) =
      ((2 : ℝ) ^ k)⁻¹ * (∑ i : Fin T, (1 - D.αx x / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ)) ^ i.1) *
        (D.wxy Δ x y m / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ)) := by
  set pA := D.αx x / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ)
  have h1 := (D.singleTrial_probs Δ x y).1; have h3 := (D.singleTrial_probs Δ x y).2.2 m
  rw [evProb_exists_unique_sum (D.piPrime out Δ T k).coinDist _ fun ω i₁ i₂ h1' h2' => by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd h1'.1 (h2'.2.1 i₁ hlt)
    · rfl
    · exact absurd h2'.1 (h1'.2.1 i₂ hgt)]
  rw [Finset.sum_congr rfl fun i _ => show evProb (D.piPrime out Δ T k).coinDist (fun ω =>
      D.aliceAcc Δ x (ω.1 i) ∧ (∀ j < i, ¬ D.aliceAcc Δ x (ω.1 j)) ∧
      D.bobAcc Δ y (ω.1 i) ∧ ω.2.1 i = ω.2.2 ∧ (ω.1 i).1 = m) = ((2 : ℝ) ^ k)⁻¹ * (1 - pA) ^ i.1 *
        (D.wxy Δ x y m / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ)) by
    let P1 : Fin T → M × Fin (D.thresholdGrid Δ).L × Fin (D.thresholdGrid Δ).L → Prop := fun l tr =>
      if l < i then ¬ D.aliceAcc Δ x tr else if l = i then D.aliceAcc Δ x tr ∧ D.bobAcc Δ y tr ∧ tr.1 = m else True
    rw [evProb_congr (D.piPrime out Δ T k).coinDist (E₂ := fun ω => (∀ l : Fin T, P1 l (ω.1 l)) ∧ ω.2.1 i = ω.2.2)
        fun ω => ⟨fun ⟨hAi, hmin, hBi, hhi, hm⟩ => ⟨fun l => by
          dsimp only [P1]; by_cases hlt : l < i; simp [hlt, hmin l hlt]
          by_cases heq : l = i; subst heq; simp [hAi, hBi, hm]; simp [hlt, heq], hhi⟩,
        fun ⟨hall, hhi⟩ => by
          have hi := hall i; dsimp only [P1] at hi; simp only [lt_irrefl, ↓reduceIte] at hi
          exact ⟨hi.1, fun j hj => by simpa [P1, hj] using hall j, hi.2.1, hhi, hi.2.2⟩⟩,
      D.piPrime_evProb_prod_and out Δ T k (fun f => ∀ l : Fin T, P1 l (f l)) (fun hr => hr.1 i = hr.2),
      iidProbDist_evProb_forall T (D.singleTrialDist Δ) P1, zmodHashDist_prob_eq]
    simp_rw [show ∀ l : Fin T, evProb (D.singleTrialDist Δ) (P1 l) = if l < i then 1 - pA
        else if l = i then D.wxy Δ x y m / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ) else 1 from fun l => by
      dsimp only [P1]; split_ifs; rw [evProb_not, h1]; exact h3; exact evProb_true _]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; simp only [lt_irrefl, ↓reduceIte]
    rw [show (∏ l ∈ Finset.univ.erase i, if l < i then 1 - pA else if l = i then
          D.wxy Δ x y m / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ) else 1) =
        ∏ l ∈ Finset.univ.erase i, if l < i then 1 - pA else 1 from
          Finset.prod_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1], prod_ite_lt_fin,
      show (Finset.univ.erase i).filter (· < i) = Finset.univ.filter (fun l : Fin T => l < i) by
        ext l; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
          and_iff_right_iff_imp]; exact ne_of_lt, card_filter_lt_fin]; ring,
    ← Finset.sum_mul, ← Finset.mul_sum]
/-- Exact `[JY12-E4]` global collision upper bound on `B_{c,A}` (`Δ ≥ 2`, `T ≥ 1`). -/
theorem piPrime_eventBcA_global_le [Nonempty M] {Z : Type} (D : SubnormData X Y M) (out : M → Z)
    {Δ T k : ℕ} (hΔ2 : 2 ≤ Δ) (_hT : 1 ≤ T) :
    evProb (prodProbDist D.p (D.piPrime out Δ T k).coinDist) (fun ω => D.eventBcA out Δ T k ω.1.1 ω.1.2 ω.2) ≤
      ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * ((T - 1 : ℕ) : ℝ) *
        ((4 / 3 : ℝ) * D.q / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ)) := by
  classical
  have hB : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
  have hMpos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ x y, evProb (D.piPrime out Δ T k).coinDist (D.eventBcA out Δ T k x y) ≤
      ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * ((T - 1 : ℕ) : ℝ) *
        ((4 / 3 : ℝ) * D.αy y / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ)) := fun x y => by
    set pA := D.αx x / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ)
    set pB := D.αy y / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ)
    have hpA_eq := (D.singleTrial_probs Δ x y).1; have hpB_eq := (D.singleTrial_probs Δ x y).2.1
    have hpA_nn : 0 ≤ pA := by dsimp only [pA]; rw [← hpA_eq]; exact evProb_nonneg _ _
    have hpB_nn : 0 ≤ pB := by dsimp only [pB]; rw [← hpB_eq]; exact evProb_nonneg _ _
    have hpA_le : pA ≤ 1 / 4 := by
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ Δ := (by norm_num : (4 : ℝ) = 2 ^ 2) ▸ pow_le_pow_right₀ (by norm_num) hΔ2
      dsimp only [pA]; rw [div_le_iff₀ (mul_pos hMpos hB)]; nlinarith [(D.αx_bounds x).2]
    let Qij : Fin T → Fin T → (D.piPrime out Δ T k).Coin → Prop := fun i j ω =>
      D.aliceAcc Δ x (ω.1 i) ∧ (∀ l < i, ¬ D.aliceAcc Δ x (ω.1 l)) ∧
      D.bobAcc Δ y (ω.1 j) ∧ ω.2.1 i = ω.2.2 ∧ ω.2.1 j = ω.2.2
    have hunion : evProb (D.piPrime out Δ T k).coinDist (D.eventBcA out Δ T k x y) ≤
        ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, evProb (D.piPrime out Δ T k).coinDist (Qij i j) :=
      (evProb_mono _ (E₂ := fun ω => ∃ i ∈ Finset.univ, ∃ j ∈ Finset.univ.erase i, Qij i j ω)
        fun ω ⟨i, hAi, hmin, hhi, j, hji, hBj, hhj⟩ =>
          ⟨i, Finset.mem_univ _, j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hAi, hmin, hBj, hhi, hhj⟩).trans
        ((evProb_exists_le_sum _ _ _).trans (Finset.sum_le_sum fun i _ => evProb_exists_le_sum _ _ _))
    have hpair_le : ∀ i : Fin T, ∀ j ∈ Finset.univ.erase i, evProb (D.piPrime out Δ T k).coinDist (Qij i j) ≤
        ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * (pA * (1 - pA) ^ i.1 * ((4 / 3 : ℝ) * pB)) := fun i j hj => by
      have hji := (Finset.mem_erase.mp hj).1
      let P1 : Fin T → M × Fin (D.thresholdGrid Δ).L × Fin (D.thresholdGrid Δ).L → Prop := fun l tr =>
        if l = i then D.aliceAcc Δ x tr else if l = j then D.bobAcc Δ y tr
        else if l < i then ¬ D.aliceAcc Δ x tr else True
      refine (evProb_mono (D.piPrime out Δ T k).coinDist (E₂ := fun ω => (∀ l : Fin T, P1 l (ω.1 l)) ∧
          (ω.2.1 i = ω.2.2 ∧ ω.2.1 j = ω.2.2)) fun ω ⟨hAi, hmin, hBj, hhi, hhj⟩ => ⟨fun l => by
            dsimp only [P1]; by_cases h1 : l = i; subst h1; simpa using hAi
            by_cases h2 : l = j; subst h2; simp [h1, hBj]
            by_cases h3 : l < i; simp [h1, h2, h3, hmin l h3]; simp [h1, h2, h3], hhi, hhj⟩).trans ?_
      rw [D.piPrime_evProb_prod_and out Δ T k (fun f => ∀ l : Fin T, P1 l (f l))
          (fun hr => hr.1 i = hr.2 ∧ hr.1 j = hr.2),
        iidProbDist_evProb_forall T (D.singleTrialDist Δ) P1, zmodHashDist_prob_pair T k hji.symm]
      simp_rw [show ∀ l : Fin T, evProb (D.singleTrialDist Δ) (P1 l) =
          if l = i then pA else if l = j then pB else if l < i then 1 - pA else 1 from fun l => by
        dsimp only [P1]; split_ifs; exact hpA_eq; exact hpB_eq; rw [evProb_not, hpA_eq]; exact evProb_true _]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]; simp only [↓reduceIte, hji]
      rw [show (∏ l ∈ (Finset.univ.erase i).erase j, if l = i then pA else if l = j then pB
            else if l < i then 1 - pA else 1) = ∏ l ∈ (Finset.univ.erase i).erase j, if l < i then 1 - pA else 1 from
          Finset.prod_congr rfl fun l hl => by
            simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1, (Finset.mem_erase.mp hl).1],
        prod_ite_lt_fin, show ((Finset.univ.erase i).erase j).filter (· < i) =
            (Finset.univ.filter (fun l : Fin T => l < i)).erase j by
          ext l; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, ne_of_lt h2⟩, h2⟩⟩]
      have hcard : ((Finset.univ.filter (fun l : Fin T => l < i)).erase j).card = if j < i then i.1 - 1 else i.1 := by
        split_ifs with hjlt
        · rw [Finset.card_erase_of_mem (s := Finset.univ.filter (fun l : Fin T => l < i)) (a := j)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩), card_filter_lt_fin]
        · rw [Finset.erase_eq_of_notMem (by simp [hjlt]), card_filter_lt_fin]
      rw [hcard]
      have hprod_le : pA * (pB * (1 - pA) ^ (if j < i then i.1 - 1 else i.1)) ≤
          pA * (1 - pA) ^ i.1 * ((4 / 3 : ℝ) * pB) := by
        split_ifs with hjlt
        · rw [show (1 - pA) ^ i.1 = (1 - pA) * (1 - pA) ^ (i.1 - 1) by
            conv_lhs => rw [show i.1 = (i.1 - 1) + 1 by omega, pow_succ']]
          nlinarith [mul_nonneg (mul_nonneg hpA_nn hpB_nn) (pow_nonneg (by linarith : 0 ≤ 1 - pA) (i.1 - 1))]
        · nlinarith [mul_nonneg (mul_nonneg hpA_nn hpB_nn) (pow_nonneg (by linarith : 0 ≤ 1 - pA) i.1)]
      linarith [mul_le_mul_of_nonneg_right hprod_le (by positivity : 0 ≤ ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹)]
    have hsum_i : ∑ i : Fin T, pA * (1 - pA) ^ i.1 ≤ 1 := by
      have hgeom := geom_sum_mul (1 - pA) T; rw [← Fin.sum_univ_eq_sum_range] at hgeom
      rw [← Finset.mul_sum, mul_comm]; linarith [pow_nonneg (by linarith : 0 ≤ 1 - pA) T]
    have h1 := hunion.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpair_le i j hj)
    simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    rw [show (∑ i : Fin T, ((T - 1 : ℕ) : ℝ) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * (pA * (1 - pA) ^ i.1 *
        ((4 / 3 : ℝ) * pB)))) = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * ((T - 1 : ℕ) : ℝ) * ((4 / 3 : ℝ) * pB) *
        ∑ i : Fin T, pA * (1 - pA) ^ i.1 by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring] at h1
    have h2 := mul_le_mul_of_nonneg_left hsum_i (by positivity :
      0 ≤ ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * ((T - 1 : ℕ) : ℝ) * ((4 / 3 : ℝ) * pB))
    exact (h1.trans h2).trans (le_of_eq (by dsimp only [pB]; ring))
  have hsum_αy : ∑ xy : X × Y, D.p.p xy * D.αy xy.2 = D.q := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [show ∀ y : Y, (∑ x : X, D.p.p (x, y) * D.αy y) = ∑ x : X, D.p.p (x, y) * D.αxy x y from fun y => by
      rw [← Finset.sum_mul]; change (sndMarginal D.p).p y * D.αy y = _; unfold αy; split_ifs with h0
      · simp [fun x => le_antisymm ((le_sndMarginal D.p x y).trans h0.le) (D.p.nonneg _)]
      · exact mul_div_cancel₀ _ h0]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun xy : X × Y => D.p.p xy * D.αxy xy.1 xy.2)]
    unfold q αxy
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [evProb_prod_eq_sum]; dsimp only
  refine (Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hpt xy.1 xy.2) (D.p.nonneg xy)).trans (le_of_eq ?_)
  rw [show (∑ xy : X × Y, D.p.p xy * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * ((T - 1 : ℕ) : ℝ) *
        ((4 / 3 : ℝ) * D.αy xy.2 / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ)))) = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ *
      ((T - 1 : ℕ) : ℝ) * ((4 / 3 : ℝ) / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ)) *
      ∑ xy : X × Y, D.p.p xy * D.αy xy.2 by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
    hsum_αy]; ring
private theorem evProb_split_and {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (A B : Ω → Prop) :
    evProb D (fun ω => A ω ∧ B ω) + evProb D (fun ω => A ω ∧ ¬ B ω) = evProb D A := by
  classical
  simp_rw [evProb_eq_probEvent]; unfold probEvent; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by by_cases h1 : A ω <;> by_cases h2 : B ω <;> simp [h1, h2]
private theorem evProb_and4_ge {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (A B C E : Ω → Prop) :
    evProb D A + evProb D B + evProb D C + evProb D E - 3 ≤
      evProb D (fun ω => A ω ∧ B ω ∧ C ω ∧ E ω) := by
  have h1 := evProb_or_le D (fun ω => ¬ A ω) (fun ω => ¬ B ω)
  have h2 := evProb_or_le D (fun ω => ¬ C ω) (fun ω => ¬ E ω)
  have h3 := evProb_or_le D (fun ω => ¬ A ω ∨ ¬ B ω) (fun ω => ¬ C ω ∨ ¬ E ω)
  have hm := evProb_mono D (E₁ := fun ω => ¬ (A ω ∧ B ω ∧ C ω ∧ E ω)) (E₂ := fun ω => (¬ A ω ∨ ¬ B ω) ∨ (¬ C ω ∨ ¬ E ω))
    fun _ h => by tauto
  rw [evProb_not] at hm; rw [evProb_not, evProb_not] at h1 h2; linarith
private theorem jy12_param_exponent_bound {c ε : ℝ} (hc : 0 ≤ c) (hε0 : 0 < ε) (hε33 : ε < 1 / 33) :
    let Δ : ℕ := Nat.ceil ((c / ε + 1) / ε + 2)
    let k : ℕ := Nat.ceil (Real.logb 2 ((2 : ℝ) ^ Δ * (16 / ε) * Real.log (4 / ε)))
    (Δ : ℝ) + (k : ℝ) + 1 + Real.logb 2 (1 / (11 * ε)) < 2 * c / ε ^ 2 + 5 / ε := by
  dsimp only; set u : ℝ := 1 / ε; have hu33 : 33 < u := (lt_div_iff₀ hε0).mpr (by linarith)
  have hln2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_u : Real.logb 2 u ≤ 3 + u / 4 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < u / 8 by linarith)
    have h2 : Real.log u = 3 * Real.log 2 + Real.log (u / 8) := by
      rw [show (3 : ℝ) * Real.log 2 = Real.log 8 by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring,
        ← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
    unfold Real.logb; rw [div_le_iff₀ (by linarith)]; nlinarith
  set Δ : ℕ := Nat.ceil ((c / ε + 1) / ε + 2)
  have hΔ_lt : (Δ : ℝ) < c / ε ^ 2 + u + 3 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (c / ε + 1) / ε + 2 by positivity)
    linarith [show (c / ε + 1) / ε = c / ε ^ 2 + u by dsimp only [u]; field_simp [ne_of_gt hε0]]
  have hk_lt : (Nat.ceil (Real.logb 2 ((2 : ℝ) ^ Δ * (16 / ε) * Real.log (4 / ε))) : ℝ) <
      (Δ : ℝ) + 7 + 2 * Real.logb 2 u := by
    rw [show (4 : ℝ) / ε = 4 * u by dsimp only [u]; ring, show (16 : ℝ) / ε = 16 * u by dsimp only [u]; ring]
    have hln1 : (1 : ℝ) ≤ Real.log (4 * u) :=
      (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by linarith)).le
    have harg1 : (1 : ℝ) ≤ (2 : ℝ) ^ Δ * (16 * u) * Real.log (4 * u) := by
      have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ Δ := one_le_pow₀ (by norm_num)
      have h16 : (1 : ℝ) ≤ (2 : ℝ) ^ Δ * (16 * u) := by nlinarith
      nlinarith
    have h1 := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) harg1)
    have hln4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * u by linarith)
    have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (show (2 : ℝ) ^ Δ * (16 * u) * Real.log (4 * u) ≤ (2 : ℝ) ^ Δ * (64 * u * u) by
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ Δ * (16 * u) by positivity])
    have hlog_rhs : Real.logb 2 ((2 : ℝ) ^ Δ * (64 * u * u)) = (Δ : ℝ) + 6 + 2 * Real.logb 2 u := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num) (by positivity),
        show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    linarith
  have hlog11 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (show 0 < 1 / (11 * ε) by positivity)
    (show 1 / (11 * ε) ≤ u by dsimp only [u]; rw [div_le_div_iff₀ (by positivity) hε0]; linarith)
  linarith [show 2 * c / ε ^ 2 = 2 * (c / ε ^ 2) by ring, show (5 : ℝ) / ε = 5 * u by dsimp only [u]; ring]
private theorem tilde_prob_G1_inter_G2 [Nonempty Y] [Nonempty M] (D : SubnormData X Y M)
    {c ε : ℝ} (hc : 0 ≤ c) (hε0 : 0 < ε) (hε33 : ε < 1 / 33) (hkl_xy : kl2 D.xyDist D.p ≤ ε ^ 2 / 4)
    (hinfo : ∑ xy : X × Y, D.xyDist.p xy *
      (kl2 (D.mCondXY xy) (D.mCondX xy.1) + kl2 (D.mCondXY xy) (D.mCondY xy.2)) ≤ c) :
    1 - 20 * ε / 3 ≤ evProb (fstMarginal D.tildeDist) (fun xy => D.goodG1 xy ∧ D.goodG2 c ε xy) := by
  have htv_p_xy : tvDist D.p D.xyDist ≤ ε / 3 :=
    tvDist_symm D.p D.xyDist ▸ tvDist_le_eps_div_three D.xyDist_absCont_p hε0.le hkl_xy
  have htv_px_x := (tvDist_fstMarginal_le D.p D.xyDist).trans htv_p_xy
  have htv_py_y := (tvDist_sndMarginal_le D.p D.xyDist).trans htv_p_xy
  have htv_tilde_xy : tvDist (fstMarginal D.tildeDist) D.xyDist ≤ ε / 3 :=
    (tvDist_fstMarginal_le D.tildeDist D.jointXYM).trans (by rw [D.tvDist_tildeDist_jointXYM]; exact htv_px_x)
  have hrat : (ε / 3) / (2 * ε / 3) = 1 / 2 := by field_simp [ne_of_gt hε0]
  have hlem_xy := jy12_lemma1_ratio_tail D.p D.xyDist (ε := ε / 3) (r := 2 * ε / 3)
    (by linarith) (by linarith) (by linarith) htv_p_xy
  have hlem_x := jy12_lemma1_ratio_tail (fstMarginal D.p) (fstMarginal D.xyDist) (ε := ε / 3) (r := 2 * ε / 3)
    (by linarith) (by linarith) (by linarith) htv_px_x
  have hlem_y := jy12_lemma1_ratio_tail (sndMarginal D.p) (sndMarginal D.xyDist) (ε := ε / 3) (r := 2 * ε / 3)
    (by linarith) (by linarith) (by linarith) htv_py_y
  rw [hrat] at hlem_xy hlem_x hlem_y
  have h1 : ∀ {ι : Type} [Fintype ι] (P1 P2 : ProbDist ι) (α : ι → ℝ), (∀ i, P2.p i = P1.p i * α i / D.q) →
      evProb P1 (fun i => |P1.p i - P2.p i| ≤ 1 / 2 * P1.p i) ≤ evProb P1 (fun i => |1 - α i / D.q| ≤ 1 / 2) ∧
      evProb P2 (fun i => |P1.p i - P2.p i| ≤ 1 / 2 * P1.p i) ≤
        evProb P2 (fun i => 0 < P1.p i ∧ |1 - α i / D.q| ≤ 1 / 2) := fun P1 P2 α hform => by
    have haux : ∀ i, 0 < P1.p i → |P1.p i - P2.p i| ≤ 1 / 2 * P1.p i → |1 - α i / D.q| ≤ 1 / 2 := fun i hp h1 => by
      rw [hform i, show P1.p i - P1.p i * α i / D.q = P1.p i * (1 - α i / D.q) by ring, abs_mul, abs_of_pos hp] at h1
      nlinarith
    refine ⟨Finset.sum_le_sum fun i _ => ?_, Finset.sum_le_sum fun i _ => ?_⟩
    · rcases (P1.nonneg i).eq_or_lt with h0 | hpos; simp [← h0]
      split_ifs with h1 h2; exact le_rfl; exact absurd (haux i hpos h1) h2; exact hpos.le; exact le_rfl
    · rcases (P2.nonneg i).eq_or_lt with h0 | hpos; simp [← h0]
      have hp : 0 < P1.p i := by
        rw [hform i] at hpos; by_contra hle
        rw [le_antisymm (not_lt.mp hle) (P1.nonneg i), zero_mul, zero_div] at hpos; exact lt_irrefl _ hpos
      split_ifs with h1 h2; exact le_rfl; exact absurd ⟨hp, haux i hp h1⟩ h2; exact hpos.le; exact le_rfl
  have hG1x : 1 - 4 * ε / 3 ≤ evProb (fstMarginal D.tildeDist) (fun xy => |1 - D.αx xy.1 / D.q| ≤ 1 / 2) := by
    rw [evProb_fst _ (fun x => |1 - D.αx x / D.q| ≤ 1 / 2), D.fstMarginal_tildeDist_xy]
    linarith [hlem_x.1, (h1 (fstMarginal D.p) (fstMarginal D.xyDist) D.αx D.xMarg_p).1]
  have hG1xy : 1 - 2 * ε ≤ evProb (fstMarginal D.tildeDist)
      (fun xy => 0 < D.p.p xy ∧ |1 - D.αxy xy.1 xy.2 / D.q| ≤ 1 / 2) := by
    have hm := (h1 D.p D.xyDist (fun xy => D.αxy xy.1 xy.2) fun xy => D.xyDist_p xy.1 xy.2).2
    linarith [hlem_xy.2, (abs_le.mp (tvDist_event_abs_le (fstMarginal D.tildeDist) D.xyDist
      (fun xy => 0 < D.p.p xy ∧ |1 - D.αxy xy.1 xy.2 / D.q| ≤ 1 / 2))).1]
  have hG1y : 1 - 2 * ε ≤ evProb (fstMarginal D.tildeDist) (fun xy => |1 - D.αy xy.2 / D.q| ≤ 1 / 2) := by
    have hm := (h1 (sndMarginal D.p) (sndMarginal D.xyDist) D.αy D.yMarg_p).2.trans
      (evProb_mono (sndMarginal D.xyDist) fun _ h => h.2)
    have hd := (abs_le.mp (tvDist_event_abs_le (fstMarginal D.tildeDist) D.xyDist
      (fun xy => |1 - D.αy xy.2 / D.q| ≤ 1 / 2))).1
    rw [evProb_snd D.xyDist (fun y => |1 - D.αy y / D.q| ≤ 1 / 2)] at hd; linarith [hlem_y.2]
  have hG2 : 1 - 4 * ε / 3 ≤ evProb (fstMarginal D.tildeDist) (D.goodG2 c ε) := by
    have hkl_nn : ∀ xy, 0 < D.xyDist.p xy →
        0 ≤ kl2 (D.mCondXY xy) (D.mCondX xy.1) + kl2 (D.mCondXY xy) (D.mCondY xy.2) := fun xy hp =>
      add_nonneg (kl2_nonneg (D.mCondXY_absCont_mCondX hp)) (kl2_nonneg (D.mCondXY_absCont_mCondY hp))
    have hbad : evProb D.xyDist (fun xy => ¬ D.goodG2 c ε xy) ≤ ε := by
      rcases hc.eq_or_lt with rfl | hcpos
      · refine (le_of_eq (Finset.sum_eq_zero fun xy _ => ?_)).trans hε0.le
        rcases (D.xyDist.nonneg xy).eq_or_lt with h0 | hpos; simp [← h0]
        split_ifs with hng
        · exfalso; apply hng; refine ⟨hpos, ?_⟩
          have hle0 := (Finset.single_le_sum (f := fun z => D.xyDist.p z *
            (kl2 (D.mCondXY z) (D.mCondX z.1) + kl2 (D.mCondXY z) (D.mCondY z.2)))
            (fun z _ => by
              rcases (D.xyDist.nonneg z).eq_or_lt with hz | hzp
              · simp [← hz]
              · exact mul_nonneg hzp.le (hkl_nn z hzp)) (Finset.mem_univ xy)).trans hinfo
          simpa using nonpos_of_mul_nonpos_right hle0 hpos
        · rfl
      · have hmark : (c / ε) * evProb D.xyDist (fun xy => ¬ D.goodG2 c ε xy) ≤ c := by
          refine le_trans ?_ hinfo; unfold evProb probEvent; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun xy _ => ?_
          rcases (D.xyDist.nonneg xy).eq_or_lt with h0 | hpos; simp [← h0]
          split_ifs with hng
          · have : c / ε < kl2 (D.mCondXY xy) (D.mCondX xy.1) + kl2 (D.mCondXY xy) (D.mCondY xy.2) :=
              by_contra fun hle => hng ⟨hpos, not_lt.mp hle⟩
            nlinarith
          · rw [mul_zero]; exact mul_nonneg hpos.le (hkl_nn xy hpos)
        exact le_of_mul_le_mul_left (by rw [div_mul_cancel₀ _ (ne_of_gt hε0)]; exact hmark) (div_pos hcpos hε0)
    rw [evProb_not] at hbad
    linarith [(abs_le.mp (tvDist_event_abs_le (fstMarginal D.tildeDist) D.xyDist (D.goodG2 c ε))).1]
  have h4 := evProb_and4_ge (fstMarginal D.tildeDist) (fun xy => 0 < D.p.p xy ∧ |1 - D.αxy xy.1 xy.2 / D.q| ≤ 1 / 2)
    (fun xy => |1 - D.αx xy.1 / D.q| ≤ 1 / 2) (fun xy => |1 - D.αy xy.2 / D.q| ≤ 1 / 2) (D.goodG2 c ε)
  linarith [evProb_mono (fstMarginal D.tildeDist)
    (E₁ := fun xy => (0 < D.p.p xy ∧ |1 - D.αxy xy.1 xy.2 / D.q| ≤ 1 / 2) ∧
      |1 - D.αx xy.1 / D.q| ≤ 1 / 2 ∧ |1 - D.αy xy.2 / D.q| ≤ 1 / 2 ∧ D.goodG2 c ε xy)
    (E₂ := fun xy => D.goodG1 xy ∧ D.goodG2 c ε xy) fun _ ⟨⟨a, b⟩, c', d, e⟩ => ⟨⟨a, b, c', d⟩, e⟩]
private theorem wxy_bounds (D : SubnormData X Y M) (Δ : ℕ) (x : X) (y : Y) (m : M) :
    0 ≤ D.wxy Δ x y m ∧ D.wxy Δ x y m ≤ D.ux x m * D.uy y m :=
  ⟨mul_nonneg (le_min (D.ux_bounds _ _).1 (mul_nonneg (by positivity) (D.vy_bounds y m).1))
      (le_min (D.uy_bounds _ _).1 (mul_nonneg (by positivity) (D.vx_bounds x m).1)),
   mul_le_mul (min_le_left _ _) (min_le_left _ _)
      (le_min (D.uy_bounds _ _).1 (mul_nonneg (by positivity) (D.vx_bounds x m).1)) (D.ux_bounds _ _).1⟩
private theorem piPrime_eventE_ub_and_lb [Nonempty Y] [Nonempty M] {Z : Type}
    (D : SubnormData X Y M) (out : M → Z) {c ε : ℝ} {Δ T k : ℕ}
    (hc : 0 ≤ c) (hε0 : 0 < ε) (hε33 : ε < 1 / 33) (hΔ_ge : (c / ε + 1) / ε + 2 ≤ (Δ : ℝ))
    (hT_ge : (2 * (Fintype.card M : ℝ) * (2 : ℝ) ^ Δ / D.q) * Real.log (4 / ε) ≤ (T : ℝ))
    (hG12 : 1 - 20 * ε / 3 ≤ evProb (fstMarginal D.tildeDist) (fun xy => D.goodG1 xy ∧ D.goodG2 c ε xy)) :
    (∀ x y m, ((2 : ℝ) ^ k * (2 : ℝ) ^ Δ) * (D.p.p (x, y) * evProb (D.piPrime out Δ T k).coinDist
      (fun ω => ∃ i : Fin T, D.aliceAcc Δ x (ω.1 i) ∧ (∀ j < i, ¬ D.aliceAcc Δ x (ω.1 j)) ∧
        D.bobAcc Δ y (ω.1 i) ∧ ω.2.1 i = ω.2.2 ∧ (ω.1 i).1 = m)) ≤ D.tildeDist.p ((x, y), m)) ∧
    1 - 107 * ε / 12 ≤ ((2 : ℝ) ^ k * (2 : ℝ) ^ Δ) * evProb ((D.piPrime out Δ T k).jointDist D.p)
      (fun ω => D.eventE out Δ T k ω.1.1 ω.1.2 ω.2) := by
  classical
  have hq := D.q_pos_val; have hε1 : ε < 1 := by linarith
  have hMpos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hscale_pos : (0 : ℝ) < (2 : ℝ) ^ k * (2 : ℝ) ^ Δ := by positivity
  constructor
  · intro x y m; rw [D.piPrime_eventE_prob_eq out Δ T k x y m]
    set pA := D.αx x / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ)
    have hpA_le1 : pA ≤ 1 := by dsimp only [pA]; rw [← (D.singleTrial_probs Δ x y).1]; exact evProb_le_one _ _
    obtain ⟨hwnn, hw_le⟩ := D.wxy_bounds Δ x y m
    by_cases hα : D.αx x = 0
    · have hm0 : D.jointXYM.p ((x, y), m) = 0 := le_antisymm ((le_fstMarginal D.jointXYM (x, y) m).trans
        ((le_fstMarginal D.xyDist x y).trans (by rw [D.xMarg_p, hα]; simp))) (D.jointXYM.nonneg _)
      have hnum0 : D.p.p (x, y) * (D.ux x m * D.uy y m) = 0 := by
        have hq0 := (div_eq_zero_iff.mp (show D.p.p (x, y) * D.ux x m * D.uy y m / D.q = 0 from hm0)).resolve_right
          (ne_of_gt hq)
        linarith [show D.p.p (x, y) * (D.ux x m * D.uy y m) = D.p.p (x, y) * D.ux x m * D.uy y m by ring]
      have hpw0 : D.p.p (x, y) * D.wxy Δ x y m = 0 := le_antisymm
        (by nlinarith [mul_le_mul_of_nonneg_left hw_le (D.p.nonneg (x, y))]) (mul_nonneg (D.p.nonneg _) hwnn)
      rw [show ((2 : ℝ) ^ k * (2 : ℝ) ^ Δ) * (D.p.p (x, y) * (((2 : ℝ) ^ k)⁻¹ * (∑ i : Fin T, (1 - pA) ^ i.1) *
          (D.wxy Δ x y m / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ)))) = (D.p.p (x, y) * D.wxy Δ x y m) *
          (((2 : ℝ) ^ k * (2 : ℝ) ^ Δ) * ((2 : ℝ) ^ k)⁻¹ * (∑ i : Fin T, (1 - pA) ^ i.1) /
            ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ)) by ring, hpw0, zero_mul]; exact D.tildeDist.nonneg _
    · have hα_pos : 0 < D.αx x := lt_of_le_of_ne (D.αx_bounds x).1 (Ne.symm hα)
      rw [geom_sum_fin (ne_of_gt (div_pos hα_pos (by positivity) : 0 < pA)) T,
        show ((2 : ℝ) ^ k * (2 : ℝ) ^ Δ) * (D.p.p (x, y) * (((2 : ℝ) ^ k)⁻¹ * ((1 - (1 - pA) ^ T) / pA) *
            (D.wxy Δ x y m / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ)))) =
          (1 - (1 - pA) ^ T) * (D.p.p (x, y) * D.wxy Δ x y m / D.αx x) by
            dsimp only [pA]; field_simp [ne_of_gt hMpos, ne_of_gt hα_pos]]
      unfold tildeDist; dsimp only; simp only [hα, ↓reduceIte]
      have hle := mul_le_mul (show 1 - (1 - pA) ^ T ≤ 1 by linarith [pow_nonneg (by linarith : 0 ≤ 1 - pA) T])
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le (D.p.nonneg (x, y))) hα_pos.le)
        (div_nonneg (mul_nonneg (D.p.nonneg (x, y)) hwnn) hα_pos.le) (by norm_num)
      linarith [show 1 * (D.p.p (x, y) * (D.ux x m * D.uy y m) / D.αx x) =
        D.p.p (x, y) * D.ux x m * D.uy y m / D.αx x by ring]
  · have hpt_G12 : ∀ xy : X × Y, D.goodG1 xy → D.goodG2 c ε xy →
        (1 - ε / 4) * (1 - 2 * ε) * (fstMarginal D.tildeDist).p xy ≤ ((2 : ℝ) ^ k * (2 : ℝ) ^ Δ) *
          (D.p.p xy * evProb (D.piPrime out Δ T k).coinDist (D.eventE out Δ T k xy.1 xy.2)) := fun xy h1 h2 => by
      have hG := D.claim1_G1_inter_G2_sub_G hc hε0 hε1 hΔ_ge h1 h2
      have hαx_ge : D.q / 2 ≤ D.αx xy.1 := by
        linarith [(le_div_iff₀ hq).mp (by linarith [(abs_le.mp h1.2.2.1).2] : 1 / 2 ≤ D.αx xy.1 / D.q)]
      have hαx_pos : 0 < D.αx xy.1 := by linarith
      set pA := D.αx xy.1 / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ)
      have hpA_ge : D.q / (2 * (Fintype.card M : ℝ) * (2 : ℝ) ^ Δ) ≤ pA := by
        dsimp only [pA]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hMpos (show (0 : ℝ) < (2 : ℝ) ^ Δ by positivity)]
      have hpow_le : (1 - pA) ^ T ≤ ε / 4 := by
        have hpA_le1 : pA ≤ 1 := by dsimp only [pA]; rw [← (D.singleTrial_probs Δ xy.1 xy.2).1]; exact evProb_le_one _ _
        calc (1 - pA) ^ T ≤ Real.exp (-pA) ^ T :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-pA)]) T
          _ = Real.exp (-(T : ℝ) * pA) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.mpr (by
              have : (2 * (Fintype.card M : ℝ) * (2 : ℝ) ^ Δ / D.q) * Real.log (4 / ε) *
                  (D.q / (2 * (Fintype.card M : ℝ) * (2 : ℝ) ^ Δ)) = Real.log (4 / ε) := by
                field_simp [ne_of_gt hq, ne_of_gt hMpos]
              linarith [mul_le_mul hT_ge hpA_ge
                (by positivity : 0 ≤ D.q / (2 * (Fintype.card M : ℝ) * (2 : ℝ) ^ Δ)) (Nat.cast_nonneg T)])
          _ = ε / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [evProb_congr _ (E₂ := fun ω => ∃ m : M, ∃ i : Fin T, D.aliceAcc Δ xy.1 (ω.1 i) ∧
            (∀ j < i, ¬ D.aliceAcc Δ xy.1 (ω.1 j)) ∧ D.bobAcc Δ xy.2 (ω.1 i) ∧ ω.2.1 i = ω.2.2 ∧ (ω.1 i).1 = m)
          fun ω => ⟨fun ⟨i, a, b, c, d⟩ => ⟨(ω.1 i).1, i, a, b, c, d, rfl⟩,
            fun ⟨_, i, a, b, c, d, _⟩ => ⟨i, a, b, c, d⟩⟩,
        evProb_exists_unique_sum _ _ fun ω m₁ m₂ ⟨i₁, hA1, hmin1, _, _, hm1⟩ ⟨i₂, hA2, hmin2, _, _, hm2⟩ => by
          have hieq : i₁ = i₂ := by rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
                                    · exact absurd hA1 (hmin2 i₁ hlt)
                                    · rfl
                                    · exact absurd hA2 (hmin1 i₂ hgt)
          rw [← hm1, ← hm2, hieq]]
      simp_rw [D.piPrime_eventE_prob_eq out Δ T k xy.1 xy.2]
      rw [show ((2 : ℝ) ^ k * (2 : ℝ) ^ Δ) * (D.p.p xy * ∑ m : M, ((2 : ℝ) ^ k)⁻¹ *
          (∑ i : Fin T, (1 - pA) ^ i.1) * (D.wxy Δ xy.1 xy.2 m / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ))) =
          (1 - (1 - pA) ^ T) * (D.p.p xy / D.αx xy.1) * ∑ m : M, D.wxy Δ xy.1 xy.2 m by
            rw [geom_sum_fin (ne_of_gt (div_pos hαx_pos (by positivity) : 0 < pA)) T, ← Finset.mul_sum,
              ← Finset.sum_div]; dsimp only [pA]; field_simp [ne_of_gt hMpos, ne_of_gt hαx_pos]]
      have hαxy_pos : 0 < D.αxy xy.1 xy.2 := by
        linarith [(le_div_iff₀ hq).mp (by linarith [(abs_le.mp h1.2.1).2] : 1 / 2 ≤ D.αxy xy.1 xy.2 / D.q)]
      have hsum_w : (1 - 2 * ε) * D.αxy xy.1 xy.2 ≤ ∑ m : M, D.wxy Δ xy.1 xy.2 m := by
        refine (mul_le_mul_of_nonneg_right hG hαxy_pos.le).trans ?_
        unfold evProb probEvent; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ => ?_
        split_ifs with hgood
        · rw [D.mCondXY_p h2.1 m, div_mul_cancel₀ _ (ne_of_gt hαxy_pos)]; unfold wxy
          rw [min_eq_left hgood.1, min_eq_left hgood.2]
        · rw [zero_mul]; exact (D.wxy_bounds Δ xy.1 xy.2 m).1
      rw [show (fstMarginal D.tildeDist).p xy = D.p.p xy * D.αxy xy.1 xy.2 / D.αx xy.1 by
        unfold fstMarginal tildeDist αxy; dsimp only
        simp only [ne_of_gt hαx_pos, ↓reduceIte, ← Finset.sum_div, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : 1 - ε / 4 ≤ 1 - (1 - pA) ^ T) hsum_w
        (mul_nonneg (by linarith) hαxy_pos.le) (by linarith)) (div_nonneg (D.p.nonneg xy) hαx_pos.le)
      linarith [show (1 - ε / 4) * (1 - 2 * ε) * (D.p.p xy * D.αxy xy.1 xy.2 / D.αx xy.1) =
          (1 - ε / 4) * ((1 - 2 * ε) * D.αxy xy.1 xy.2) * (D.p.p xy / D.αx xy.1) by ring,
        show (1 - (1 - pA) ^ T) * (∑ m : M, D.wxy Δ xy.1 xy.2 m) * (D.p.p xy / D.αx xy.1) =
          (1 - (1 - pA) ^ T) * (D.p.p xy / D.αx xy.1) * ∑ m : M, D.wxy Δ xy.1 xy.2 m by ring]
    unfold ZeroCommProto.jointDist; rw [evProb_prod_eq_sum, Finset.mul_sum]; dsimp only
    have hsum_lb : (1 - ε / 4) * (1 - 2 * ε) *
        evProb (fstMarginal D.tildeDist) (fun xy => D.goodG1 xy ∧ D.goodG2 c ε xy) ≤
        ∑ xy : X × Y, ((2 : ℝ) ^ k * (2 : ℝ) ^ Δ) *
          (D.p.p xy * evProb (D.piPrime out Δ T k).coinDist (D.eventE out Δ T k xy.1 xy.2)) := by
      unfold evProb probEvent; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun xy _ => ?_
      split_ifs with h12; exact hpt_G12 xy h12.1 h12.2
      rw [mul_zero]; exact mul_nonneg hscale_pos.le (mul_nonneg (D.p.nonneg xy) (evProb_nonneg _ _))
    refine le_trans ?_ hsum_lb
    nlinarith [mul_le_mul (by nlinarith : 1 - 9 * ε / 4 ≤ (1 - ε / 4) * (1 - 2 * ε))
      hG12 (by linarith) (by nlinarith)]
private theorem fstMarginal_map_snd_eq {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (P : ProbDist (α × β)) (g : α × β → γ) :
    fstMarginal (mapProbDist (fun ab => (ab.1, g ab)) P) = fstMarginal P := by
  ext a; unfold fstMarginal mapProbDist; dsimp only; simp_rw [Fintype.sum_prod_type]
  simp_rw [show ∀ c : γ, (∑ a' : α, ∑ b : β, if (a', g (a', b)) = (a, c) then P.p (a', b) else 0) =
    ∑ b : β, if g (a, b) = c then P.p (a, b) else 0 from fun c => by
      simp_rw [show ∀ a' : α, (∑ b : β, if (a', g (a', b)) = (a, c) then P.p (a', b) else 0) =
        if a' = a then ∑ b : β, if g (a, b) = c then P.p (a, b) else 0 else 0 from fun a' => by
          by_cases h : a' = a; subst h; simp; simp [h]]; simp]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by simp
/-- **`JY12` Main Lemma 5 (Zero-Communication Rejection-Sampling Protocol, `[JY12-E1, E2, E4]`):**
Given `D : SubnormData X Y M` with `S(XY ‖ p) ≤ ε² / 4`, `I(X : M | Y) + I(Y : M | X) ≤ c`, and
`err_R(XYM) ≤ ε` (`c ≥ 0`, `0 < ε < 1/33`), constructs a finite zero-`MeasureTheory` zero-communication
protocol `prot` with `Pr[agree] ≥ 2^(-c')`, `c' + log₂(1 / (11 ε)) < 2 c / ε² + 5 / ε`,
`tvDist (X¹ Y¹) p ≤ 11 ε`, and `Pr[(X¹, Y¹, A¹) ∈ R] ≥ 1 - 11 ε`. -/
theorem jy12_main_lemma5_zeroComm {X Y M Z : Type} [Fintype X] [Fintype Y] [Fintype M]
    [Nonempty X] [Nonempty Y] [Nonempty M] (R : X → Y → Z → Prop) (out : M → Z) (D : SubnormData X Y M)
    {c ε : ℝ} (hc : 0 ≤ c) (hε0 : 0 < ε) (hε33 : ε < 1 / 33) (hkl_xy : kl2 D.xyDist D.p ≤ ε ^ 2 / 4)
    (hinfo : ∑ xy : X × Y, D.xyDist.p xy *
      (kl2 (D.mCondXY xy) (D.mCondX xy.1) + kl2 (D.mCondXY xy) (D.mCondY xy.2)) ≤ c)
    (herr : evProb D.jointXYM (fun xym => ¬ R xym.1.1 xym.1.2 (out xym.2)) ≤ ε) :
    ∃ (prot : ZeroCommProto X Y Z) (c' : ℝ)
      (hpos : 0 < evProb (prot.jointDist D.p) (fun ω => prot.agree ω.1.1 ω.1.2 ω.2)),
      c' + Real.logb 2 (1 / (11 * ε)) < 2 * c / ε ^ 2 + 5 / ε ∧
      (2 : ℝ) ^ (-c') ≤ evProb (prot.jointDist D.p) (fun ω => prot.agree ω.1.1 ω.1.2 ω.2) ∧
      tvDist (fstMarginal (prot.condAgreeDist D.p hpos)) D.p ≤ 11 * ε ∧
      1 - 11 * ε ≤ evProb (prot.condAgreeDist D.p hpos)
        (fun ω => ∃ a, prot.alice ω.1.1 ω.2 = some a ∧ R ω.1.1 ω.1.2 a) := by
  classical
  have hq := D.q_pos_val; have hMpos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htv_xyp : tvDist D.xyDist D.p ≤ ε / 3 := tvDist_le_eps_div_three D.xyDist_absCont_p hε0.le hkl_xy
  have htv_tilde : tvDist D.tildeDist D.jointXYM ≤ ε / 3 := by
    rw [D.tvDist_tildeDist_jointXYM]
    exact (tvDist_fstMarginal_le D.p D.xyDist).trans (tvDist_symm D.p D.xyDist ▸ htv_xyp)
  set Δ : ℕ := Nat.ceil ((c / ε + 1) / ε + 2); have hΔ_ge : (c / ε + 1) / ε + 2 ≤ (Δ : ℝ) := Nat.le_ceil _
  have hΔ_ge2 : 2 ≤ Δ := by exact_mod_cast (by linarith [show (0 : ℝ) < (c / ε + 1) / ε by positivity] : (2 : ℝ) ≤ Δ)
  have hln4_pos : 0 < Real.log (4 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  set X_T : ℝ := (2 * (Fintype.card M : ℝ) * (2 : ℝ) ^ Δ / D.q) * Real.log (4 / ε)
  have hXT_pos : 0 < X_T := by positivity
  set T : ℕ := Nat.ceil X_T; have hT_ge1 : 1 ≤ T := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hXT_pos)
  have hTm1_lt : ((T - 1 : ℕ) : ℝ) < X_T := by
    rw [Nat.cast_sub hT_ge1, Nat.cast_one]; linarith [Nat.ceil_lt_add_one hXT_pos.le]
  set k : ℕ := Nat.ceil (Real.logb 2 ((2 : ℝ) ^ Δ * (16 / ε) * Real.log (4 / ε)))
  have h2k_ge : (2 : ℝ) ^ Δ * (16 / ε) * Real.log (4 / ε) ≤ (2 : ℝ) ^ k := calc
    _ = (2 : ℝ) ^ Real.logb 2 ((2 : ℝ) ^ Δ * (16 / ε) * Real.log (4 / ε)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
  set prot := D.piPrime out Δ T k; set scale : ℝ := (2 : ℝ) ^ k * (2 : ℝ) ^ Δ
  have hscale_pos : 0 < scale := by positivity
  obtain ⟨hE_ub, hE_lb⟩ := D.piPrime_eventE_ub_and_lb out hc hε0 hε33 hΔ_ge (Nat.le_ceil X_T)
    (D.tilde_prob_G1_inter_G2 hc hε0 hε33 hkl_xy hinfo)
  have hBc_bound : scale * evProb (prot.jointDist D.p) (fun ω => D.eventBcA out Δ T k ω.1.1 ω.1.2 ω.2) ≤ ε / 6 := by
    have hglob := mul_le_mul_of_nonneg_left (D.piPrime_eventBcA_global_le out (k := k) hΔ_ge2 hT_ge1) hscale_pos.le
    have hs1 : scale * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * ((T - 1 : ℕ) : ℝ) *
        ((4 / 3 : ℝ) * D.q / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ))) ≤
        (8 / 3 : ℝ) * (2 : ℝ) ^ Δ * Real.log (4 / ε) / (2 : ℝ) ^ k := by
      rw [show scale * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * ((T - 1 : ℕ) : ℝ) *
          ((4 / 3 : ℝ) * D.q / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ))) = ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ Δ *
          ((T - 1 : ℕ) : ℝ) * ((4 / 3 : ℝ) * D.q / ((Fintype.card M : ℝ) * (2 : ℝ) ^ Δ)) by
            dsimp only [scale]; field_simp]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hTm1_lt.le (by positivity)) (by positivity)).trans ?_
      dsimp only [X_T]; field_simp [ne_of_gt hq, ne_of_gt hMpos]; norm_num
    have hs2 : (8 / 3 : ℝ) * (2 : ℝ) ^ Δ * Real.log (4 / ε) / (2 : ℝ) ^ k ≤ ε / 6 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show (ε / 6) * ((2 : ℝ) ^ Δ * (16 / ε) * Real.log (4 / ε)) =
        (8 / 3 : ℝ) * (2 : ℝ) ^ Δ * Real.log (4 / ε) by field_simp [ne_of_gt hε0]; ring]
    exact hglob.trans (hs1.trans hs2)
  have hH_lb : 1 - 109 * ε / 12 ≤ scale * evProb (prot.jointDist D.p)
      (fun ω => prot.agree ω.1.1 ω.1.2 ω.2 ∧ D.eventE out Δ T k ω.1.1 ω.1.2 ω.2) := by
    have hor := evProb_or_le (prot.jointDist D.p)
      (fun ω => prot.agree ω.1.1 ω.1.2 ω.2 ∧ D.eventE out Δ T k ω.1.1 ω.1.2 ω.2)
      (fun ω => D.eventBcA out Δ T k ω.1.1 ω.1.2 ω.2)
    have hcov := evProb_mono (prot.jointDist D.p) (E₁ := fun ω => D.eventE out Δ T k ω.1.1 ω.1.2 ω.2)
      (E₂ := fun ω => (prot.agree ω.1.1 ω.1.2 ω.2 ∧ D.eventE out Δ T k ω.1.1 ω.1.2 ω.2) ∨
        D.eventBcA out Δ T k ω.1.1 ω.1.2 ω.2) fun ω hE => by
          by_cases h : D.eventBcA out Δ T k ω.1.1 ω.1.2 ω.2; exact Or.inr h
          exact Or.inl ⟨(D.piPrime_agree_sandwich out Δ T k ω.1.1 ω.1.2 ω.2).1 ⟨hE, h⟩, hE⟩
    nlinarith
  have hAgree_ge : (2 : ℝ) ^ (-((Δ : ℝ) + (k : ℝ) + 1)) ≤
      evProb (prot.jointDist D.p) (fun ω => prot.agree ω.1.1 ω.1.2 ω.2) := by
    have hle := evProb_mono (prot.jointDist D.p)
      (E₁ := fun ω => prot.agree ω.1.1 ω.1.2 ω.2 ∧ D.eventE out Δ T k ω.1.1 ω.1.2 ω.2)
      (E₂ := fun ω => prot.agree ω.1.1 ω.1.2 ω.2) fun _ h => h.1
    have hpow : (2 : ℝ) ^ (-((Δ : ℝ) + (k : ℝ) + 1)) = (1 / 2) / scale := by
      dsimp only [scale]; have h2pos : (0 : ℝ) < 2 := by norm_num
      rw [show -((Δ : ℝ) + (k : ℝ) + 1) = -(1 : ℝ) + (-(Δ : ℝ) + -(k : ℝ)) by ring, Real.rpow_add h2pos,
        Real.rpow_add h2pos, Real.rpow_neg h2pos.le, Real.rpow_neg h2pos.le, Real.rpow_neg h2pos.le,
        Real.rpow_one, Real.rpow_natCast, Real.rpow_natCast]; field_simp
    rw [hpow, div_le_iff₀ hscale_pos]; nlinarith
  have hAgree_pos : 0 < evProb (prot.jointDist D.p) (fun ω => prot.agree ω.1.1 ω.1.2 ω.2) :=
    lt_of_lt_of_le (by positivity) hAgree_ge
  let aliceMsg : X → prot.Coin → M := fun x ω =>
    match finMinOpt (fun i : Fin T => D.aliceAcc Δ x (ω.1 i)) with | some i => (ω.1 i).1 | none => Classical.arbitrary M
  have halice_agree : ∀ x y ω, prot.agree x y ω → prot.alice x ω = some (out (aliceMsg x ω)) := fun x y ω ⟨_, hs⟩ => by
    unfold prot piPrime at hs ⊢; dsimp only [aliceMsg] at hs ⊢
    cases hf : finMinOpt (fun i : Fin T => D.aliceAcc Δ x (ω.1 i)) with
    | none => rw [hf] at hs; simp at hs
    | some i => rw [hf] at hs; dsimp only at hs ⊢; by_cases h : ω.2.1 i = ω.2.2 <;> simp [h] at hs ⊢
  let proj : (X × Y) × prot.Coin → (X × Y) × M := fun ω => (ω.1, aliceMsg ω.1.1 ω.2)
  let P_agree := mapProbDist proj (prot.condAgreeDist D.p hAgree_pos)
  let Q0 : (X × Y) × M → ℝ := fun xym => scale * evProb (prot.jointDist D.p)
    (fun ω => (prot.agree ω.1.1 ω.1.2 ω.2 ∧ D.eventE out Δ T k ω.1.1 ω.1.2 ω.2) ∧ proj ω = xym)
  let Q1 : (X × Y) × M → ℝ := fun xym => scale * evProb (prot.jointDist D.p)
    (fun ω => (prot.agree ω.1.1 ω.1.2 ω.2 ∧ ¬ D.eventE out Δ T k ω.1.1 ω.1.2 ω.2) ∧ proj ω = xym)
  have hQ0_nn : ∀ xym, 0 ≤ Q0 xym := fun _ => mul_nonneg hscale_pos.le (evProb_nonneg _ _)
  have hQ1_nn : ∀ xym, 0 ≤ Q1 xym := fun _ => mul_nonneg hscale_pos.le (evProb_nonneg _ _)
  have hQsum : ∀ E : (X × Y) × prot.Coin → Prop, (∑ xym : (X × Y) × M, scale * evProb (prot.jointDist D.p)
      (fun ω => E ω ∧ proj ω = xym)) = scale * evProb (prot.jointDist D.p) E := fun E => by
    rw [← Finset.mul_sum]; congr 1; simp_rw [evProb_eq_probEvent]; unfold probEvent; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ => by
      by_cases h : E ω
      · rw [Finset.sum_eq_single (proj ω)]; simp [h]; intro _ _ hne; simp [hne.symm]
        intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [h]
  have hQ0_sum := hQsum (fun ω => prot.agree ω.1.1 ω.1.2 ω.2 ∧ D.eventE out Δ T k ω.1.1 ω.1.2 ω.2)
  have hQ1_sum := hQsum (fun ω => prot.agree ω.1.1 ω.1.2 ω.2 ∧ ¬ D.eventE out Δ T k ω.1.1 ω.1.2 ω.2)
  have hQ0_le_tilde : ∀ xym, Q0 xym ≤ D.tildeDist.p xym := fun ⟨⟨x, y⟩, m⟩ => by
    refine le_trans ?_ (hE_ub x y m)
    let Em : prot.Coin → Prop := fun r => ∃ i : Fin T, D.aliceAcc Δ x (r.1 i) ∧
      (∀ j < i, ¬ D.aliceAcc Δ x (r.1 j)) ∧ D.bobAcc Δ y (r.1 i) ∧ r.2.1 i = r.2.2 ∧ (r.1 i).1 = m
    have hsub := evProb_mono (prot.jointDist D.p) (E₁ := fun ω => (prot.agree ω.1.1 ω.1.2 ω.2 ∧
        D.eventE out Δ T k ω.1.1 ω.1.2 ω.2) ∧ proj ω = ((x, y), m)) (E₂ := fun ω => ω.1 = (x, y) ∧ Em ω.2)
      fun ω ⟨⟨_, hE⟩, hproj⟩ => by
        have hxy : ω.1 = (x, y) := congrArg Prod.fst hproj; have hA : aliceMsg ω.1.1 ω.2 = m := congrArg Prod.snd hproj
        rw [hxy] at hE hA; obtain ⟨i, hAi, hmin, hBi, hhi⟩ := hE; dsimp only [aliceMsg] at hA
        rw [(finMinOpt_eq_some_iff (fun l : Fin T => D.aliceAcc Δ x (ω.2.1 l)) i).mpr ⟨hAi, hmin⟩] at hA
        exact ⟨hxy, i, hAi, hmin, hBi, hhi, hA⟩
    refine (mul_le_mul_of_nonneg_left hsub hscale_pos.le).trans (le_of_eq ?_)
    rw [show prot.jointDist D.p = prodProbDist D.p prot.coinDist from rfl,
      evProb_prod_and D.p prot.coinDist (fun xy' => xy' = (x, y)) Em,
      show evProb D.p (fun xy' => xy' = (x, y)) = D.p.p (x, y) by rw [evProb_eq_probEvent]; unfold probEvent; simp]
  have hQ1_le : ∑ xym : (X × Y) × M, Q1 xym ≤ ε / 6 := by
    rw [hQ1_sum]; exact (mul_le_mul_of_nonneg_left (evProb_mono _ fun ω ⟨hag, hnE⟩ =>
      ((D.piPrime_agree_sandwich out Δ T k ω.1.1 ω.1.2 ω.2).2 hag).resolve_left hnE) hscale_pos.le).trans hBc_bound
  have hC0_pos : 0 < ∑ xym : (X × Y) × M, Q0 xym := by rw [hQ0_sum]; linarith
  have hQ1_sum_nn : 0 ≤ ∑ w : (X × Y) × M, Q1 w := Finset.sum_nonneg fun w _ => hQ1_nn w
  have hCtot_pos : 0 < (∑ w, Q0 w) + ∑ w, Q1 w := by linarith
  have htv_agree_xym : tvDist P_agree D.jointXYM ≤ 39 * ε / 4 := by
    let P0 : ProbDist ((X × Y) × M) := ⟨fun xym => Q0 xym / ∑ w, Q0 w,
      fun xym => div_nonneg (hQ0_nn xym) hC0_pos.le, by rw [← Finset.sum_div]; exact div_self (ne_of_gt hC0_pos)⟩
    have hPeq : P_agree = ⟨fun xym => (Q0 xym + Q1 xym) / ((∑ w, Q0 w) + ∑ w, Q1 w),
        fun xym => div_nonneg (add_nonneg (hQ0_nn xym) (hQ1_nn xym)) hCtot_pos.le,
        by rw [← Finset.sum_div, Finset.sum_add_distrib]; exact div_self (ne_of_gt hCtot_pos)⟩ := by
      ext xym; dsimp only
      rw [show Q0 xym + Q1 xym = scale * evProb (prot.jointDist D.p)
            (fun ω => prot.agree ω.1.1 ω.1.2 ω.2 ∧ proj ω = xym) by
          dsimp only [Q0, Q1]; rw [← mul_add, ← evProb_split_and (prot.jointDist D.p)
            (fun ω => prot.agree ω.1.1 ω.1.2 ω.2 ∧ proj ω = xym) (fun ω => D.eventE out Δ T k ω.1.1 ω.1.2 ω.2)]
          congr 1; congr 1 <;> exact evProb_congr _ fun _ => by tauto,
        show (∑ w, Q0 w) + (∑ w, Q1 w) = scale * evProb (prot.jointDist D.p) (fun ω => prot.agree ω.1.1 ω.1.2 ω.2) by
          change (∑ _, _) + (∑ _, _) = _; rw [hQ0_sum, hQ1_sum, ← mul_add, evProb_split_and],
        mul_div_mul_left _ _ (ne_of_gt hscale_pos)]
      unfold P_agree mapProbDist; dsimp only; rw [evProb_eq_probEvent]; unfold probEvent; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ω _ => by
        by_cases h1 : prot.agree ω.1.1 ω.1.2 ω.2 <;> by_cases h2 : proj ω = xym <;>
          simp [h1, h2, prot.condAgreeDist_p_of_agree D.p hAgree_pos, prot.condAgreeDist_p_of_not D.p hAgree_pos]
    have htv_P0 : tvDist P0 D.tildeDist ≤ 109 * ε / 12 := tvDist_symm P0 D.tildeDist ▸
      (jy12_claim4_core D.tildeDist Q0 hQ0_nn hQ0_le_tilde hC0_pos).trans (by rw [hQ0_sum]; linarith)
    have htv_add : tvDist P_agree P0 ≤ ε / 3 := by
      rw [hPeq]; refine (tvDist_add_subdist_le Q0 Q1 hQ0_nn hQ1_nn hC0_pos hCtot_pos).trans ?_
      have hden : (1 / 2 : ℝ) < (∑ w, Q0 w) + ∑ w, Q1 w := by change _ < (∑ _, _) + _; rw [hQ0_sum]; linarith
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith [tvDist_triangle P_agree P0 D.tildeDist, tvDist_triangle P_agree D.tildeDist D.jointXYM]
  refine ⟨prot, (Δ : ℝ) + (k : ℝ) + 1, hAgree_pos, jy12_param_exponent_bound hc hε0 hε33, hAgree_ge, ?_, ?_⟩
  · have htv1 := (tvDist_fstMarginal_le P_agree D.jointXYM).trans htv_agree_xym
    rw [fstMarginal_map_snd_eq (prot.condAgreeDist D.p hAgree_pos) (fun ω => aliceMsg ω.1.1 ω.2)] at htv1
    change tvDist (fstMarginal (prot.condAgreeDist D.p hAgree_pos)) D.xyDist ≤ _ at htv1
    linarith [tvDist_triangle (fstMarginal (prot.condAgreeDist D.p hAgree_pos)) D.xyDist D.p]
  · let Good : (X × Y) × M → Prop := fun xym => R xym.1.1 xym.1.2 (out xym.2)
    have h1 : evProb P_agree Good ≤ evProb (prot.condAgreeDist D.p hAgree_pos)
        (fun ω => ∃ a, prot.alice ω.1.1 ω.2 = some a ∧ R ω.1.1 ω.1.2 a) := by
      rw [evProb_map_eq proj _ Good]; unfold evProb probEvent; refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hag : prot.agree ω.1.1 ω.1.2 ω.2
      · split_ifs with hG hE; exact le_rfl; exact absurd ⟨out (aliceMsg ω.1.1 ω.2), halice_agree _ _ _ hag, hG⟩ hE
        exact (prot.condAgreeDist D.p hAgree_pos).nonneg ω; exact le_rfl
      · simp [prot.condAgreeDist_p_of_not D.p hAgree_pos hag]
    rw [evProb_not] at herr; linarith [(abs_le.mp (tvDist_event_abs_le P_agree D.jointXYM Good)).1]
end SubnormData
end SubnormRejectionAndMainLemma5
end PNP.JY12SmoothRectRejectionCore

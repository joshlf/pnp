/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Vector
import PNP.DruckerMinimaxSymmetricDistCore
import PNP.YapThirdLevelCollapseCore

/-!
# Drucker (2015) `AND`/`OR`-Distillation Statistical Gap and Collapse Bridge

This module turns the minimax concealing distribution of
`PNP.DruckerMinimaxSymmetricDistCore` into Drucker's statistical characterization of any
language possessing an `AND`-compression (or `OR`-compression) with short outputs, following
Andrew Drucker, *New Limits to Classical and Quantum Instance Compression* (SIAM J. Comput.
44(5), 2015, doi:10.1137/130927115), Sections 4–5.

Let `R : I^t → Δ(Y)` be a bounded-error `AND`-compression of `L ⊆ I` into `B ⊆ Y` (all `t`
inputs in `L` ⇒ `R ∈ B` with probability `≥ 1 - δ`; some input outside `L` ⇒ `R ∈ B` with
probability `≤ δ`). Apply the minimax theorem to the channel restricted to `YES`-tuples
`U^t = (L)^t`, obtaining `P*`. For an arbitrary instance `a ∈ I`, compare
`R(P*)` with `R(P*[I ← a])` (plant `a` at a uniformly random coordinate):
* `a ∈ L` ⇒ the two output laws are `√(log |Y| / t)`-close (concealing);
* `a ∉ L` ⇒ every planted tuple contains a `NO`-instance, so the laws are `(1 - 2δ)`-far
  (they put mass `≥ 1 - δ` and `≤ δ` on `B`, respectively).

Main contents:
1. **Compression notions (`Section 1`):** `IsANDCompression`, `IsORCompression` (bounded-error
   randomized), deterministic `IsDetANDDistillation` / `IsDetORDistillation` (Dirac case, error
   `0`), and `OR`/`AND` duality `IsORCompression.toAND_not` (an `OR`-compression of `L` into `B`
   is an `AND`-compression of `¬L` into `Bᶜ`).
2. **Planting arbitrary instances into `YES`-tuples (`Section 2`):** `restrictCh`, `plantCh`,
   `druckerGap`.
3. **Statistical gap theorems (`Section 3`):** `drucker_and_gap`, `drucker_and_gap_quarter`
   (`a ∈ L ↔ gap ≤ 1/4`, and `a ∉ L ⇒ gap ≥ 1/2`), and the symmetric `drucker_or_gap`.
4. **Language-level families and the collapse bridge (`Section 4`):** `ANDCompressionFamily`,
   `ORCompressionFamily` over `List.Vector Bool n`, the advice characterizations
   `HasDruckerANDAdvice` / `HasDruckerORAdvice`, and `drucker_and_collapse_of_coAM`: if the
   statistical-gap advice compiles into a non-uniform co-Arthur–Merlin verifier for `SAT`
   (`InCoreCoAMPoly`, the protocol step of Drucker §5), then by Bogdanov–Trevisan/Adleman
   derandomization (`inCoreAMPoly_implies_inNPPoly`) `SAT ∈ coNP/poly`, and Yap's theorem
   collapses `Σ₃ᵖ = Π₃ᵖ`.

**Scope.** The information-theoretic and game-theoretic content (concealing lemma, minimax,
statistical gap) is proved here. The compilation of the statistical gap into an explicit
polynomial-time Arthur–Merlin verifier (sampling from the advice multiset, Goldwasser–Sipser
set-lower-bound hashing, Adleman sparsification of `P*`) is taken as an explicit hypothesis of
the collapse bridge rather than proved.
-/

set_option autoImplicit false

namespace PNP.DruckerANDDistillationCollapseTheorem

open Finset Real PNP.DruckerStatisticalConcealingCore PNP.DruckerMinimaxSymmetricDistCore

/-! ## Section 1: `AND`/`OR`-Compression and Distillation -/

section Compression

variable {I Y : Type*} [Fintype I] [Fintype Y] [DecidableEq Y] {t : ℕ}

/-- Bounded-error randomized `AND`-compression of `L` into the target set `B` with error `δ`:
`R` is a channel; if every input lies in `L`, then `R x ∈ B` with probability `≥ 1 - δ`; if
some input lies outside `L`, then `R x ∈ B` with probability `≤ δ`. -/
def IsANDCompression (L : I → Bool) (B : Finset Y) (R : (Fin t → I) → Y → ℝ) (δ : ℝ) : Prop :=
  IsChannel R ∧ ∀ x : Fin t → I,
    ((∀ i, L (x i) = true) → 1 - δ ≤ ∑ y ∈ B, R x y) ∧
    ((∃ i, L (x i) = false) → ∑ y ∈ B, R x y ≤ δ)

/-- Bounded-error randomized `OR`-compression of `L` into `B` with error `δ`. -/
def IsORCompression (L : I → Bool) (B : Finset Y) (R : (Fin t → I) → Y → ℝ) (δ : ℝ) : Prop :=
  IsChannel R ∧ ∀ x : Fin t → I,
    ((∃ i, L (x i) = true) → 1 - δ ≤ ∑ y ∈ B, R x y) ∧
    ((∀ i, L (x i) = false) → ∑ y ∈ B, R x y ≤ δ)

/-- Deterministic `AND`-distillation: `f x ∈ B ↔ ∀ i, x i ∈ L`. -/
def IsDetANDDistillation (L : I → Bool) (B : Finset Y) (f : (Fin t → I) → Y) : Prop :=
  ∀ x, f x ∈ B ↔ ∀ i, L (x i) = true

/-- Deterministic `OR`-distillation: `f x ∈ B ↔ ∃ i, x i ∈ L`. -/
def IsDetORDistillation (L : I → Bool) (B : Finset Y) (f : (Fin t → I) → Y) : Prop :=
  ∀ x, f x ∈ B ↔ ∃ i, L (x i) = true

omit [Fintype I] [Fintype Y] in
/-- The `B`-mass of a Dirac row is the indicator of `f x ∈ B`. -/
theorem sum_diracChannel (f : (Fin t → I) → Y) (B : Finset Y) (x : Fin t → I) :
    ∑ y ∈ B, diracChannel f x y = if f x ∈ B then 1 else 0 := by
  unfold diracChannel
  exact sum_ite_eq B (f x) fun _ => (1 : ℝ)

omit [Fintype I] in
/-- A deterministic `AND`-distillation is an `AND`-compression with error `0`. -/
theorem IsDetANDDistillation.isANDCompression {L : I → Bool} {B : Finset Y}
    {f : (Fin t → I) → Y} (hf : IsDetANDDistillation L B f) :
    IsANDCompression L B (diracChannel f) 0 := by
  refine ⟨isChannel_diracChannel f, fun x => ⟨fun hall => ?_, fun ⟨i, hi⟩ => ?_⟩⟩
  · rw [sum_diracChannel]; simp [(hf x).mpr hall]
  · have : f x ∉ B := fun h => by have := (hf x).mp h i; simp [hi] at this
    rw [sum_diracChannel]; simp [this]

omit [Fintype I] in
/-- A deterministic `OR`-distillation is an `OR`-compression with error `0`. -/
theorem IsDetORDistillation.isORCompression {L : I → Bool} {B : Finset Y}
    {f : (Fin t → I) → Y} (hf : IsDetORDistillation L B f) :
    IsORCompression L B (diracChannel f) 0 := by
  refine ⟨isChannel_diracChannel f, fun x => ⟨fun hex => ?_, fun hall => ?_⟩⟩
  · rw [sum_diracChannel]; simp [(hf x).mpr hex]
  · have : f x ∉ B := fun h => by
      obtain ⟨i, hi⟩ := (hf x).mp h
      simp [hall i] at hi
    rw [sum_diracChannel]; simp [this]

omit [Fintype I] in
/-- The masses of `B` and `Bᶜ` under a distribution sum to `1`. -/
theorem sum_compl_eq {p : Y → ℝ} (hp : IsDist p) (B : Finset Y) :
    ∑ y ∈ Bᶜ, p y = 1 - ∑ y ∈ B, p y := by
  rw [← hp.sum_eq_one, ← sum_compl_add_sum B]
  ring

omit [Fintype I] in
/-- **`OR`/`AND` duality:** an `OR`-compression of `L` into `B` is an `AND`-compression of the
complement language `¬L` into the complement target `Bᶜ`, with the same error. -/
theorem IsORCompression.toAND_not {L : I → Bool} {B : Finset Y} {R : (Fin t → I) → Y → ℝ}
    {δ : ℝ} (h : IsORCompression L B R δ) :
    IsANDCompression (fun a => !L a) Bᶜ R δ := by
  refine ⟨h.1, fun x => ⟨fun hall => ?_, fun ⟨i, hi⟩ => ?_⟩⟩
  · have hno : ∀ i, L (x i) = false := fun i => by simpa using hall i
    rw [sum_compl_eq (h.1 x)]
    linarith [(h.2 x).2 hno]
  · have hyes : ∃ i, L (x i) = true := ⟨i, by simpa using hi⟩
    rw [sum_compl_eq (h.1 x)]
    linarith [(h.2 x).1 hyes]

end Compression

/-! ## Section 2: Planting Arbitrary Instances into `YES`-Tuples -/

section Planting

variable {I Y : Type*} [Fintype I] [Fintype Y] {t : ℕ}

/-- The finite type of `YES`-instances of `L`. -/
abbrev Yes (L : I → Bool) : Type _ :=
  {a : I // L a = true}

/-- The channel `R` restricted to tuples of `YES`-instances. -/
def restrictCh (L : I → Bool) (R : (Fin t → I) → Y → ℝ) : (Fin t → Yes L) → Y → ℝ :=
  fun x => R (fun i => (x i).1)

/-- Plant an arbitrary instance `a ∈ I` at a uniformly random coordinate of a `YES`-tuple and
apply `R`: `plantCh L R a x y = (1/t) ∑ᵢ R (x[i ← a]) y`. -/
noncomputable def plantCh (L : I → Bool) (R : (Fin t → I) → Y → ℝ) (a : I) :
    (Fin t → Yes L) → Y → ℝ :=
  fun x y => (∑ i, R (Function.update (fun j => (x j).1) i a) y) / t

/-- Drucker's statistical gap quantity for advice `P` on `YES`-tuples and instance `a`:
`TV(R(P), R(P[I ← a]))`. -/
noncomputable def druckerGap (L : I → Bool) (R : (Fin t → I) → Y → ℝ)
    (P : (Fin t → Yes L) → ℝ) (a : I) : ℝ :=
  tv (push (restrictCh L R) P) (push (plantCh L R a) P)

omit [Fintype I] in
/-- Restricting a channel keeps it a channel. -/
theorem isChannel_restrictCh {L : I → Bool} {R : (Fin t → I) → Y → ℝ} (hR : IsChannel R) :
    IsChannel (restrictCh L R) :=
  fun _ => hR _

omit [Fintype I] in
/-- For `t > 0`, planting keeps a channel a channel. -/
theorem isChannel_plantCh (ht : 0 < t) {L : I → Bool} {R : (Fin t → I) → Y → ℝ}
    (hR : IsChannel R) (a : I) : IsChannel (plantCh L R a) := by
  intro x
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  refine IsDist.mk (fun y => div_nonneg (sum_nonneg fun i _ => (hR _).nonneg y) htR.le) ?_
  unfold plantCh
  rw [← sum_div, sum_comm]
  simp_rw [(hR _).sum_eq_one]
  simp [htR.ne']

omit [Fintype I] [Fintype Y] in
/-- Planting a `YES`-instance agrees with the uniformly planted restricted channel. -/
theorem plantCh_val (L : I → Bool) (R : (Fin t → I) → Y → ℝ) (u : Yes L) :
    plantCh L R u.1 = mixChannel (restrictCh L R) u := by
  funext x y
  unfold plantCh mixChannel restrictCh
  congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

omit [Fintype Y] in
/-- The `B`-mass of a pushed-forward law: `∑_{y ∈ B} push R P y = ∑ₓ P x · ∑_{y ∈ B} R x y`. -/
theorem sum_push {α : Type*} [Fintype α] (R : α → Y → ℝ) (P : α → ℝ) (B : Finset Y) :
    ∑ y ∈ B, push R P y = ∑ x, P x * ∑ y ∈ B, R x y := by
  unfold PNP.DruckerStatisticalConcealingCore.push
  rw [sum_comm]
  simp_rw [mul_sum]

end Planting

/-! ## Section 3: Drucker's Statistical Gap -/

section Gap

variable {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] {t : ℕ}

omit [DecidableEq I] [DecidableEq Y] in
/-- `NO`-side lower bound: if `R` is an `AND`-compression with error `δ` and `a ∉ L`, then for
every advice distribution `P` on `YES`-tuples, `druckerGap ≥ 1 - 2δ`. -/
theorem druckerGap_ge_of_not_mem (ht : 0 < t) {L : I → Bool} {B : Finset Y}
    {R : (Fin t → I) → Y → ℝ} {δ : ℝ} (hC : IsANDCompression L B R δ)
    {P : (Fin t → Yes L) → ℝ} (hP : IsDist P) {a : I} (ha : L a = false) :
    1 - 2 * δ ≤ druckerGap L R P a := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hle := sum_sub_le_tv (IsDist.push (isChannel_restrictCh hC.1) hP)
    (IsDist.push (isChannel_plantCh ht hC.1 a) hP) B
  rw [sum_sub_distrib, sum_push, sum_push] at hle
  have hyes : ∀ x : Fin t → Yes L, 1 - δ ≤ ∑ y ∈ B, restrictCh L R x y :=
    fun x => (hC.2 _).1 fun i => (x i).2
  have hno : ∀ x : Fin t → Yes L, ∑ y ∈ B, plantCh L R a x y ≤ δ := by
    intro x
    unfold plantCh
    rw [← sum_div, sum_comm, div_le_iff₀ htR]
    calc ∑ i, ∑ y ∈ B, R (Function.update (fun j => (x j).1) i a) y ≤ ∑ _i : Fin t, δ :=
          sum_le_sum fun i _ => (hC.2 _).2 ⟨i, by simpa using ha⟩
      _ = δ * t := by simp [mul_comm]
  have h1 : 1 - δ ≤ ∑ x, P x * ∑ y ∈ B, restrictCh L R x y := by
    calc 1 - δ = ∑ x, P x * (1 - δ) := by rw [← sum_mul, hP.sum_eq_one, one_mul]
      _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hyes x) (hP.nonneg x)
  have h2 : ∑ x, P x * ∑ y ∈ B, plantCh L R a x y ≤ δ := by
    calc ∑ x, P x * ∑ y ∈ B, plantCh L R a x y ≤ ∑ x, P x * δ :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hno x) (hP.nonneg x)
      _ = δ := by rw [← sum_mul, hP.sum_eq_one, one_mul]
  unfold druckerGap
  linarith

omit [DecidableEq Y] in
/-- **Drucker's `AND`-compression statistical gap** (Drucker 2015, Sections 4–5): if `R` is a
bounded-error `AND`-compression of `L` with error `δ` and `L` has a `YES`-instance, then there
is a single advice distribution `P*` on `YES`-tuples such that for every instance `a`:
`a ∈ L ⇒ druckerGap ≤ √(log |Y| / t)` and `a ∉ L ⇒ druckerGap ≥ 1 - 2δ`. -/
theorem drucker_and_gap (ht : 0 < t) {L : I → Bool} (hyes : ∃ a, L a = true) {B : Finset Y}
    {R : (Fin t → I) → Y → ℝ} {δ : ℝ} (hC : IsANDCompression L B R δ) :
    ∃ P : (Fin t → Yes L) → ℝ, IsDist P ∧ ∀ a : I,
      (L a = true → druckerGap L R P a ≤ √(Real.log (Fintype.card Y) / t)) ∧
      (L a = false → 1 - 2 * δ ≤ druckerGap L R P a) := by
  obtain ⟨a₀, ha₀⟩ := hyes
  have : Nonempty (Yes L) := ⟨⟨a₀, ha₀⟩⟩
  obtain ⟨P, hP, hconc⟩ := drucker_universal_concealing_dist ht (isChannel_restrictCh (L := L) hC.1)
  refine ⟨P, hP, fun a => ⟨fun ha => ?_, fun ha => druckerGap_ge_of_not_mem ht hC hP ha⟩⟩
  have := hconc ⟨a, ha⟩
  rw [← plantCh_val] at this
  exact this

omit [DecidableEq Y] in
/-- **Quarter-gap form:** with at most `2^m` outputs, `t ≥ 16 m` (`t > 0`) and error
`δ ≤ 1/4`, the advice `P*` decides `L` exactly: `a ∈ L ↔ druckerGap ≤ 1/4`, and
`a ∉ L ⇒ druckerGap ≥ 1/2`. -/
theorem drucker_and_gap_quarter (ht : 0 < t) {m : ℕ} (hY : Fintype.card Y ≤ 2 ^ m)
    (hmt : 16 * m ≤ t) {L : I → Bool} (hyes : ∃ a, L a = true) {B : Finset Y}
    {R : (Fin t → I) → Y → ℝ} {δ : ℝ} (hδ : δ ≤ 1 / 4) (hC : IsANDCompression L B R δ) :
    ∃ P : (Fin t → Yes L) → ℝ, IsDist P ∧ ∀ a : I,
      (L a = true ↔ druckerGap L R P a ≤ 1 / 4) ∧
      (L a = false → 1 / 2 ≤ druckerGap L R P a) := by
  obtain ⟨a₀, ha₀⟩ := hyes
  have : Nonempty (Yes L) := ⟨⟨a₀, ha₀⟩⟩
  obtain ⟨P, hP, hconc⟩ :=
    drucker_universal_concealing_quarter ht (isChannel_restrictCh (L := L) hC.1) hY hmt
  have hfar : ∀ a, L a = false → 1 / 2 ≤ druckerGap L R P a := fun a ha => by
    have := druckerGap_ge_of_not_mem ht hC hP ha
    linarith
  refine ⟨P, hP, fun a => ⟨⟨fun ha => ?_, fun hg => ?_⟩, hfar a⟩⟩
  · have := hconc ⟨a, ha⟩
    rw [← plantCh_val] at this
    exact this
  · by_contra hne
    have := hfar a (by simpa using hne)
    linarith

/-- **Drucker's `OR`-compression statistical gap** (symmetric form via duality): if `R` is a
bounded-error `OR`-compression of `L` with error `δ` and `L` has a `NO`-instance, then there is
a single advice distribution `P*` on `NO`-tuples such that for every instance `a`:
`a ∉ L ⇒ gap ≤ √(log |Y| / t)` and `a ∈ L ⇒ gap ≥ 1 - 2δ`. -/
theorem drucker_or_gap (ht : 0 < t) {L : I → Bool} (hno : ∃ a, L a = false) {B : Finset Y}
    {R : (Fin t → I) → Y → ℝ} {δ : ℝ} (hC : IsORCompression L B R δ) :
    ∃ P : (Fin t → Yes (fun a => !L a)) → ℝ, IsDist P ∧ ∀ a : I,
      (L a = false → druckerGap (fun a => !L a) R P a ≤ √(Real.log (Fintype.card Y) / t)) ∧
      (L a = true → 1 - 2 * δ ≤ druckerGap (fun a => !L a) R P a) := by
  obtain ⟨a₀, ha₀⟩ := hno
  obtain ⟨P, hP, h⟩ := drucker_and_gap ht ⟨a₀, by simp [ha₀]⟩ hC.toAND_not
  exact ⟨P, hP, fun a => ⟨fun ha => (h a).1 (by simp [ha]), fun ha => (h a).2 (by simp [ha])⟩⟩

/-- **Quarter-gap `OR` form:** with at most `2^m` outputs, `t ≥ 16 m` (`t > 0`), `δ ≤ 1/4`, and
a `NO`-instance, there is advice `P*` on `NO`-tuples with `a ∉ L ↔ gap ≤ 1/4` and
`a ∈ L ⇒ gap ≥ 1/2`. -/
theorem drucker_or_gap_quarter (ht : 0 < t) {m : ℕ} (hY : Fintype.card Y ≤ 2 ^ m)
    (hmt : 16 * m ≤ t) {L : I → Bool} (hno : ∃ a, L a = false) {B : Finset Y}
    {R : (Fin t → I) → Y → ℝ} {δ : ℝ} (hδ : δ ≤ 1 / 4) (hC : IsORCompression L B R δ) :
    ∃ P : (Fin t → Yes (fun a => !L a)) → ℝ, IsDist P ∧ ∀ a : I,
      (L a = false ↔ druckerGap (fun a => !L a) R P a ≤ 1 / 4) ∧
      (L a = true → 1 / 2 ≤ druckerGap (fun a => !L a) R P a) := by
  obtain ⟨a₀, ha₀⟩ := hno
  obtain ⟨P, hP, h⟩ := drucker_and_gap_quarter ht hY hmt ⟨a₀, by simp [ha₀]⟩ hδ hC.toAND_not
  refine ⟨P, hP, fun a => ⟨?_, fun ha => (h a).2 (by simp [ha])⟩⟩
  have := (h a).1
  simp only [Bool.not_eq_true'] at this
  exact this

/-- **Deterministic `AND`-distillation gap:** a deterministic `AND`-distillation
`f : I^t → Y` with `|Y| ≤ 2^m`, `t ≥ 16 m`, `t > 0` yields advice `P*` on `YES`-tuples with
`a ∈ L ↔ TV(f(P*), f(P*[I ← a])) ≤ 1/4` and `a ∉ L ⇒ TV(f(P*), f(P*[I ← a])) = 1`. -/
theorem drucker_det_and_gap (ht : 0 < t) {m : ℕ} (hY : Fintype.card Y ≤ 2 ^ m)
    (hmt : 16 * m ≤ t) {L : I → Bool} (hyes : ∃ a, L a = true) {B : Finset Y}
    {f : (Fin t → I) → Y} (hf : IsDetANDDistillation L B f) :
    ∃ P : (Fin t → Yes L) → ℝ, IsDist P ∧ ∀ a : I,
      (L a = true ↔ druckerGap L (diracChannel f) P a ≤ 1 / 4) ∧
      (L a = false → druckerGap L (diracChannel f) P a = 1) := by
  obtain ⟨P, hP, h⟩ := drucker_and_gap_quarter ht hY hmt hyes (by norm_num : (0 : ℝ) ≤ 1 / 4)
    hf.isANDCompression
  refine ⟨P, hP, fun a => ⟨(h a).1, fun ha => le_antisymm ?_ ?_⟩⟩
  · exact tv_le_one (IsDist.push (isChannel_restrictCh (isChannel_diracChannel f)) hP)
      (IsDist.push (isChannel_plantCh ht (isChannel_diracChannel f) a) hP)
  · have := druckerGap_ge_of_not_mem ht hf.isANDCompression hP ha
    linarith

end Gap

/-! ## Section 4: Language-Level Families and the Collapse Bridge -/

section Language

/-- The length-`n` slice of a language `L` on binary words, as a predicate on
`List.Vector Bool n`. -/
def slice (L : List Bool → Bool) (n : ℕ) : List.Vector Bool n → Bool :=
  fun v => L v.toList

/-- A family of bounded-error `AND`-compressions of `L`: at input length `n`, `t n` instances
of length `n` are compressed into an `m n`-bit output word (outputs of length `≤ m` embed into
`m + 1` bits) with target set `B n` and uniform error `δ`. -/
structure ANDCompressionFamily (L : List Bool → Bool) where
  -- Number of instances combined at input length `n`.
  t : ℕ → ℕ
  -- Output bit-length at input length `n`.
  m : ℕ → ℕ
  -- Target set of output words.
  B : ∀ n, Finset (List.Vector Bool (m n))
  -- The randomized compression channel.
  R : ∀ n, (Fin (t n) → List.Vector Bool n) → List.Vector Bool (m n) → ℝ
  -- Uniform error bound.
  δ : ℝ
  -- Each slice is an `AND`-compression of `L` into `B n` with error `δ`.
  compress : ∀ n, IsANDCompression (slice L n) (B n) (R n) δ

/-- A family of bounded-error `OR`-compressions of `L` (same shape as
`ANDCompressionFamily`). -/
structure ORCompressionFamily (L : List Bool → Bool) where
  -- Number of instances combined at input length `n`.
  t : ℕ → ℕ
  -- Output bit-length at input length `n`.
  m : ℕ → ℕ
  -- Target set of output words.
  B : ∀ n, Finset (List.Vector Bool (m n))
  -- The randomized compression channel.
  R : ∀ n, (Fin (t n) → List.Vector Bool n) → List.Vector Bool (m n) → ℝ
  -- Uniform error bound.
  δ : ℝ
  -- Each slice is an `OR`-compression of `L` into `B n` with error `δ`.
  compress : ∀ n, IsORCompression (slice L n) (B n) (R n) δ

/-- Drucker's statistical-gap advice for an `AND`-compression family: at every length with a
`YES`-instance there is advice `P*` on `YES`-tuples such that every word `x` of length `n`
satisfies `L x ↔ druckerGap ≤ 1/4`, and `¬L x ⇒ druckerGap ≥ 1/2`. -/
def HasDruckerANDAdvice {L : List Bool → Bool} (F : ANDCompressionFamily L) : Prop :=
  ∀ n, (∃ v : List.Vector Bool n, L v.toList = true) →
    ∃ P : (Fin (F.t n) → Yes (slice L n)) → ℝ, IsDist P ∧
      ∀ v : List.Vector Bool n,
        (L v.toList = true ↔ druckerGap (slice L n) (F.R n) P v ≤ 1 / 4) ∧
        (L v.toList = false → 1 / 2 ≤ druckerGap (slice L n) (F.R n) P v)

/-- Drucker's statistical-gap advice for an `OR`-compression family: at every length with a
`NO`-instance there is advice `P*` on `NO`-tuples such that every word `x` of length `n`
satisfies `¬L x ↔ gap ≤ 1/4`, and `L x ⇒ gap ≥ 1/2`. -/
def HasDruckerORAdvice {L : List Bool → Bool} (F : ORCompressionFamily L) : Prop :=
  ∀ n, (∃ v : List.Vector Bool n, L v.toList = false) →
    ∃ P : (Fin (F.t n) → Yes (fun v => !slice L n v)) → ℝ, IsDist P ∧
      ∀ v : List.Vector Bool n,
        (L v.toList = false ↔ druckerGap (fun v => !slice L n v) (F.R n) P v ≤ 1 / 4) ∧
        (L v.toList = true → 1 / 2 ≤ druckerGap (fun v => !slice L n v) (F.R n) P v)

/-- **Drucker's `AND`-compression theorem, statistical form:** every `AND`-compression family
with `t n > 0`, `t n ≥ 16 · m n` and error `δ ≤ 1/4` has statistical-gap advice. -/
theorem andCompressionFamily_hasDruckerANDAdvice {L : List Bool → Bool}
    (F : ANDCompressionFamily L) (ht : ∀ n, 0 < F.t n) (hmt : ∀ n, 16 * F.m n ≤ F.t n)
    (hδ : F.δ ≤ 1 / 4) : HasDruckerANDAdvice F := by
  intro n ⟨v₀, hv₀⟩
  have hY : Fintype.card (List.Vector Bool (F.m n)) ≤ 2 ^ F.m n := by simp
  exact drucker_and_gap_quarter (ht n) hY (hmt n) ⟨v₀, hv₀⟩ hδ (F.compress n)

/-- **Drucker's `OR`-compression theorem, statistical form:** every `OR`-compression family
with `t n > 0`, `t n ≥ 16 · m n` and error `δ ≤ 1/4` has statistical-gap advice. -/
theorem orCompressionFamily_hasDruckerORAdvice {L : List Bool → Bool}
    (F : ORCompressionFamily L) (ht : ∀ n, 0 < F.t n) (hmt : ∀ n, 16 * F.m n ≤ F.t n)
    (hδ : F.δ ≤ 1 / 4) : HasDruckerORAdvice F := by
  intro n ⟨v₀, hv₀⟩
  have hY : Fintype.card (List.Vector Bool (F.m n)) ≤ 2 ^ F.m n := by simp
  exact drucker_or_gap_quarter (ht n) hY (hmt n) ⟨v₀, hv₀⟩ hδ (F.compress n)

open PNP.BogdanovTrevisanAMDerandCore in
/-- **Collapse bridge for `AND`-distillation of `SAT`:** suppose `SAT` has an
`AND`-compression family with `t n ≥ 16 · m n` and error `≤ 1/4`, and suppose the resulting
statistical-gap advice compiles into a non-uniform co-Arthur–Merlin verifier for `SAT`
(`InCoreCoAMPoly`, the Arthur–Merlin protocol step of Drucker §5). Then
`SAT ∈ coNP/poly` (Bogdanov–Trevisan/Adleman, `inCoreAMPoly_implies_inNPPoly`) and the clocked
third level of the polynomial hierarchy collapses (Yap): `Σ₃ᵖ = Π₃ᵖ`. -/
theorem drucker_and_collapse_of_coAM (F : ANDCompressionFamily SATCertificate.satWord)
    (ht : ∀ n, 0 < F.t n) (hmt : ∀ n, 16 * F.m n ≤ F.t n) (hδ : F.δ ≤ 1 / 4)
    (hcompile : HasDruckerANDAdvice F → InCoreCoAMPoly SATCertificate.satWord)
    (L : List Bool → Bool) :
    ClockedAlternationCore.InBM_Sigma3 L ↔ YapThirdLevelCollapseCore.InBM_Pi3 L := by
  have hAM := hcompile (andCompressionFamily_hasDruckerANDAdvice F ht hmt hδ)
  have hcoNP : InCoNPPoly SATCertificate.satWord := inCoreAMPoly_implies_inNPPoly hAM
  exact YapThirdLevelCollapseCore.satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3 hcoNP L

open PNP.BogdanovTrevisanAMDerandCore in
/-- **Collapse bridge for `OR`-distillation of `SAT`:** the symmetric statement for
`OR`-compression families (the protocol step compiles the `OR` statistical-gap advice into a
co-Arthur–Merlin verifier for `SAT`). -/
theorem drucker_or_collapse_of_coAM (F : ORCompressionFamily SATCertificate.satWord)
    (ht : ∀ n, 0 < F.t n) (hmt : ∀ n, 16 * F.m n ≤ F.t n) (hδ : F.δ ≤ 1 / 4)
    (hcompile : HasDruckerORAdvice F → InCoreCoAMPoly SATCertificate.satWord)
    (L : List Bool → Bool) :
    ClockedAlternationCore.InBM_Sigma3 L ↔ YapThirdLevelCollapseCore.InBM_Pi3 L := by
  have hAM := hcompile (orCompressionFamily_hasDruckerORAdvice F ht hmt hδ)
  have hcoNP : InCoNPPoly SATCertificate.satWord := inCoreAMPoly_implies_inNPPoly hAM
  exact YapThirdLevelCollapseCore.satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3 hcoNP L

end Language

end PNP.DruckerANDDistillationCollapseTheorem

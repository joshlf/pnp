/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellQuasiOrder

/-!
# Vector Addition Systems, `ℕ_ω` Markings, Acceleration, and Dickson's Lemma

This module formalizes the foundational objects of Richard M. Karp and Raymond E. Miller,
*Parallel program schemata*, *Journal of Computer and System Sciences* 3(2):147–195 (May 1969),
`doi:10.1016/s0022-0000(69)80011-5`:

1. **Concrete Vector Addition Systems (`KMVAS k`):**
   - A `k`-dimensional VAS consists of a finite list of integer transition vectors
     `W : List (Fin k → ℤ)` and an initial nonnegative marking `v₀ : Fin k → ℕ`.
   - Firing semantics (`Enabled`, `applyTrans`, `Fires`), reachability (`Reachable`),
     coverability (`Covers`), per-coordinate place-boundedness (`PlaceBounded`), and global
     boundedness (`IsBounded`), together with shift-monotonicity (`Fires.add_right`), loop pumping
     (`Fires.pump`), and the finite-reachability equivalence (`isBounded_iff_finite_reachable`).
2. **Extended `ℕ_ω = ℕ ∪ {ω}` Markings (`NatOmega`, `OmegaVec k`):**
   - Total well-founded linear order on `NatOmega` with `fin a ≤ fin b ↔ a ≤ b` and `x ≤ omega`,
     componentwise order on `OmegaVec k := Fin k → NatOmega`, embedding `embed : (Fin k → ℕ) →
     OmegaVec k`, and monotone extended transition semantics (`OmegaEnabled`, `omegaStep`).
   - The Karp–Miller **acceleration operator** `accelerate anc m`, which promotes every coordinate
     `i` with `a ≤ m` and `a i < m i` for some ancestor `a ∈ anc` to `ω`, together with exact
     `ω`-count monotonicity (`omegaCount_le_accelerate`) and fixed-point characterization when no
     new `ω` is introduced (`accelerate_eq_self_of_omegaCount_eq`).
3. **Dickson's Lemma for `ℕ_ω^k` (`omegaVec_wqo`):**
   - Establishes `WellFoundedLT NatOmega`, `WellQuasiOrderedLE NatOmega`, and Dickson's Lemma
     `omegaVec_wqo` for `(Fin k → NatOmega)` under componentwise `≤`, along with the stabilizing
     `ω`-set corollary (`exists_le_same_omegaSet_of_mono_omegaSet`) used to prove unconditional
     termination of the Karp–Miller coverability tree.
-/

namespace PNP.KM69OmegaMarkingAndVASCore

/-! ## Section 1: Concrete Vector Addition Systems and Firing Semantics -/

/-- A `k`-dimensional Vector Addition System (VAS) given by a finite list of integer transition
vectors `W` and an initial nonnegative marking `v₀`. -/
structure KMVAS (k : ℕ) : Type where
  -- Finite list of integer transition displacement vectors.
  W : List (Fin k → ℤ)
  -- Initial nonnegative marking.
  v₀ : Fin k → ℕ

/-- A transition vector `w : Fin k → ℤ` is enabled at marking `v : Fin k → ℕ` iff adding `w`
keeps every coordinate nonnegative. -/
def Enabled {k : ℕ} (v : Fin k → ℕ) (w : Fin k → ℤ) : Prop :=
  ∀ i : Fin k, (0 : ℤ) ≤ (v i : ℤ) + w i

instance instDecidableEnabled {k : ℕ} (v : Fin k → ℕ) (w : Fin k → ℤ) :
    Decidable (Enabled v w) :=
  Fintype.decidableForallFintype

/-- Applies an integer transition vector `w` to a natural marking `v` by clamping at `0`
via `Int.toNat`; exact whenever `Enabled v w`. -/
def applyTrans {k : ℕ} (v : Fin k → ℕ) (w : Fin k → ℤ) : Fin k → ℕ :=
  fun i => ((v i : ℤ) + w i).toNat

/-- When `Enabled v w` holds, casting `applyTrans v w i` back to `ℤ` recovers `v i + w i`. -/
theorem applyTrans_coe {k : ℕ} {v : Fin k → ℕ} {w : Fin k → ℤ}
    (hen : Enabled v w) (i : Fin k) :
    (applyTrans v w i : ℤ) = (v i : ℤ) + w i :=
  Int.toNat_of_nonneg (hen i)

/-- Shifting a marking upward by `Δ : Fin k → ℕ` preserves enablement of any transition `w`. -/
theorem Enabled.add_right {k : ℕ} {v Δ : Fin k → ℕ} {w : Fin k → ℤ}
    (hen : Enabled v w) : Enabled (fun i => v i + Δ i) w := by
  intro i
  have h := hen i
  change (0 : ℤ) ≤ ((v i + Δ i : ℕ) : ℤ) + w i
  rw [Int.natCast_add]
  omega

/-- Shifting an enabled marking upward by `Δ` commutes exactly with `applyTrans`. -/
theorem applyTrans_add_right {k : ℕ} {v Δ : Fin k → ℕ} {w : Fin k → ℤ}
    (hen : Enabled v w) :
    applyTrans (fun i => v i + Δ i) w = fun i => applyTrans v w i + Δ i := by
  funext i
  have h1 := applyTrans_coe hen i
  have h2 := applyTrans_coe (hen.add_right (Δ := Δ)) i
  change applyTrans (fun j => v j + Δ j) w i = applyTrans v w i + Δ i
  have hcast : ((v i + Δ i : ℕ) : ℤ) = (v i : ℤ) + (Δ i : ℤ) := Int.natCast_add (v i) (Δ i)
  have hcast' : ((applyTrans v w i + Δ i : ℕ) : ℤ) = (applyTrans v w i : ℤ) + (Δ i : ℤ) :=
    Int.natCast_add (applyTrans v w i) (Δ i)
  omega

/-- Componentwise monotonicity of `Enabled`. -/
theorem Enabled.mono {k : ℕ} {u v : Fin k → ℕ} {w : Fin k → ℤ}
    (huv : u ≤ v) (hen : Enabled u w) : Enabled v w := by
  intro i
  have hle : (u i : ℤ) ≤ (v i : ℤ) := Int.ofNat_le.mpr (huv i)
  have h := hen i
  omega

/-- Componentwise monotonicity of `applyTrans`. -/
theorem applyTrans_mono {k : ℕ} {u v : Fin k → ℕ} {w : Fin k → ℤ}
    (huv : u ≤ v) : applyTrans u w ≤ applyTrans v w := by
  intro i
  have hle : (u i : ℤ) ≤ (v i : ℤ) := Int.ofNat_le.mpr (huv i)
  exact Int.toNat_le_toNat (by omega)

/-- Valid finite firing sequence relation: `Fires W u seq v` means that firing the transitions
in `seq` sequentially from `u` stays nonnegative at every intermediate step and ends at `v`. -/
inductive Fires {k : ℕ} (W : List (Fin k → ℤ)) :
    (Fin k → ℕ) → List (Fin k → ℤ) → (Fin k → ℕ) → Prop
  | nil (u : Fin k → ℕ) : Fires W u [] u
  | cons {u v : Fin k → ℕ} {w : Fin k → ℤ} {ws : List (Fin k → ℤ)}
      (hw : w ∈ W) (hen : Enabled u w)
      (hrest : Fires W (applyTrans u w) ws v) :
      Fires W u (w :: ws) v

/-- Single-step firing constructor. -/
theorem Fires.single {k : ℕ} {W : List (Fin k → ℤ)} {u : Fin k → ℕ} {w : Fin k → ℤ}
    (hw : w ∈ W) (hen : Enabled u w) :
    Fires W u [w] (applyTrans u w) :=
  Fires.cons hw hen (Fires.nil _)

/-- Concatenation of two valid firing sequences. -/
theorem Fires.append {k : ℕ} {W : List (Fin k → ℤ)} {u v x : Fin k → ℕ}
    {s₁ s₂ : List (Fin k → ℤ)}
    (h₁ : Fires W u s₁ v) (h₂ : Fires W v s₂ x) :
    Fires W u (s₁ ++ s₂) x := by
  induction h₁ with
  | nil => exact h₂
  | cons hw hen _ ih => exact Fires.cons hw hen (ih h₂)

/-- Every transition appearing in a valid firing sequence belongs to `W`. -/
theorem Fires.mem_W {k : ℕ} {W : List (Fin k → ℤ)} {u v : Fin k → ℕ}
    {seq : List (Fin k → ℤ)} (h : Fires W u seq v) :
    ∀ w ∈ seq, w ∈ W := by
  induction h with
  | nil => intro w hw; cases hw
  | cons hw _ _ ih =>
    intro w' hw'
    rcases List.mem_cons.mp hw' with rfl | hmem
    · exact hw
    · exact ih w' hmem

/-- **VAS Shift Monotonicity:** Adding a nonnegative offset `Δ : Fin k → ℕ` to the starting
marking of a valid firing sequence keeps the exact same sequence valid and shifts the final
marking by `Δ`. -/
theorem Fires.add_right {k : ℕ} {W : List (Fin k → ℤ)} {u v Δ : Fin k → ℕ}
    {seq : List (Fin k → ℤ)} (h : Fires W u seq v) :
    Fires W (fun i => u i + Δ i) seq (fun i => v i + Δ i) := by
  induction h with
  | nil => exact Fires.nil _
  | cons hw hen _ ih =>
    refine Fires.cons hw (hen.add_right (Δ := Δ)) ?_
    rw [applyTrans_add_right hen]
    exact ih

/-- **VAS Monotone Lifting:** If `u ≤ u'` and `Fires W u seq v`, then `seq` also fires from `u'`
and lands at `fun i => v i + (u' i - u i)`. -/
theorem Fires.lift_le {k : ℕ} {W : List (Fin k → ℤ)} {u u' v : Fin k → ℕ}
    {seq : List (Fin k → ℤ)} (hle : u ≤ u') (h : Fires W u seq v) :
    Fires W u' seq (fun i => v i + (u' i - u i)) := by
  have hshift := h.add_right (Δ := fun i => u' i - u i)
  have hu : (fun i => u i + (u' i - u i)) = u' := by
    funext i
    exact Nat.add_sub_of_le (hle i)
  rw [hu] at hshift
  exact hshift

/-- Repeats a firing sequence `seq` exactly `q` times. -/
def repeatSeq {k : ℕ} (seq : List (Fin k → ℤ)) : ℕ → List (Fin k → ℤ)
  | 0 => []
  | q + 1 => repeatSeq seq q ++ seq

/-- Length of `repeatSeq seq q` is `q * seq.length`. -/
@[simp] theorem repeatSeq_length {k : ℕ} (seq : List (Fin k → ℤ)) (q : ℕ) :
    (repeatSeq seq q).length = q * seq.length := by
  induction q with
  | zero => simp [repeatSeq]
  | succ q ih =>
    simp [repeatSeq, List.length_append, ih, Nat.succ_mul]

/-- **VAS Loop Pumping Lemma:** If `Fires W u seq v` with `u ≤ v`, then repeating `seq` `q`
times from `u` fires validly and reaches `fun i => u i + q * (v i - u i)`. -/
theorem Fires.pump {k : ℕ} {W : List (Fin k → ℤ)} {u v : Fin k → ℕ}
    {seq : List (Fin k → ℤ)} (hle : u ≤ v) (h : Fires W u seq v) (q : ℕ) :
    Fires W u (repeatSeq seq q) (fun i => u i + q * (v i - u i)) := by
  induction q with
  | zero =>
    have h0 : (fun i => u i + 0 * (v i - u i)) = u := by funext i; simp
    rw [repeatSeq, h0]
    exact Fires.nil u
  | succ q ih =>
    rw [repeatSeq]
    have hstep := h.add_right (Δ := fun i => q * (v i - u i))
    have hfin : (fun i => v i + q * (v i - u i)) =
        (fun i => u i + (q + 1) * (v i - u i)) := by
      funext i
      have hi : u i ≤ v i := hle i
      rw [Nat.succ_mul]
      omega
    rw [hfin] at hstep
    exact ih.append hstep

/-- Reachability in a VAS: `v` is reachable from `v₀` under transitions `W`. -/
def Reachable {k : ℕ} (W : List (Fin k → ℤ)) (v₀ v : Fin k → ℕ) : Prop :=
  ∃ seq, Fires W v₀ seq v

/-- Initial marking is always reachable via the empty sequence. -/
theorem Reachable.refl {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    Reachable W v₀ v₀ :=
  ⟨[], Fires.nil v₀⟩

/-- Reachability is closed under single enabled transitions from `W`. -/
theorem Reachable.step {k : ℕ} {W : List (Fin k → ℤ)} {v₀ u : Fin k → ℕ} {w : Fin k → ℤ}
    (hr : Reachable W v₀ u) (hw : w ∈ W) (hen : Enabled u w) :
    Reachable W v₀ (applyTrans u w) := by
  rcases hr with ⟨seq, hseq⟩
  exact ⟨seq ++ [w], hseq.append (Fires.single hw hen)⟩

/-- Reachability is closed under finite firing sequences. -/
theorem Reachable.trans_fires {k : ℕ} {W : List (Fin k → ℤ)} {v₀ u v : Fin k → ℕ}
    {seq : List (Fin k → ℤ)} (hr : Reachable W v₀ u) (hf : Fires W u seq v) :
    Reachable W v₀ v := by
  rcases hr with ⟨s₀, hs₀⟩
  exact ⟨s₀ ++ seq, hs₀.append hf⟩

/-- Coverability in a VAS: there exists a reachable marking `v ≥ t` componentwise. -/
def Covers {k : ℕ} (W : List (Fin k → ℤ)) (v₀ t : Fin k → ℕ) : Prop :=
  ∃ v, Reachable W v₀ v ∧ t ≤ v

/-- Per-coordinate place-boundedness: coordinate `i` stays below a finite ceiling across all
reachable markings. -/
def PlaceBounded {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) (i : Fin k) : Prop :=
  ∃ B : ℕ, ∀ v, Reachable W v₀ v → v i ≤ B

/-- Global boundedness of a VAS: every coordinate `i : Fin k` is place-bounded. -/
def IsBounded {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) : Prop :=
  ∀ i : Fin k, PlaceBounded W v₀ i

/-- A VAS is globally bounded iff there is a single uniform ceiling `B` bounding every
coordinate of every reachable marking. -/
theorem isBounded_iff_uniform_bound {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    IsBounded W v₀ ↔ ∃ B : ℕ, ∀ v, Reachable W v₀ v → ∀ i : Fin k, v i ≤ B := by
  constructor
  · intro hb
    choose f hf using hb
    refine ⟨Finset.univ.sup f, fun v hv i => ?_⟩
    exact le_trans (hf i v hv) (Finset.le_sup (Finset.mem_univ i))
  · rintro ⟨B, hB⟩ i
    exact ⟨B, fun v hv => hB v hv i⟩

/-- A VAS is globally bounded iff its set of reachable markings is finite. -/
theorem isBounded_iff_finite_reachable {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    IsBounded W v₀ ↔ {v : Fin k → ℕ | Reachable W v₀ v}.Finite := by
  rw [isBounded_iff_uniform_bound]
  constructor
  · rintro ⟨B, hB⟩
    have hsub : {v : Fin k → ℕ | Reachable W v₀ v} ⊆
        Set.pi Set.univ (fun _ : Fin k => Set.Iic B) := by
      intro v hv i _
      exact hB v hv i
    exact (Set.Finite.pi fun _ => Set.finite_Iic B).subset hsub
  · intro hfin
    refine ⟨hfin.toFinset.sup (fun v => Finset.univ.sup v), fun v hv i => ?_⟩
    have hmem : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr hv
    exact le_trans (Finset.le_sup (f := v) (Finset.mem_univ i))
      (Finset.le_sup (f := fun u => Finset.univ.sup u) hmem)

/-- Convenience wrapper for reachability on a bundled `KMVAS`. -/
def KMVAS.Reachable {k : ℕ} (V : KMVAS k) (v : Fin k → ℕ) : Prop :=
  KM69OmegaMarkingAndVASCore.Reachable V.W V.v₀ v

/-- Convenience wrapper for coverability on a bundled `KMVAS`. -/
def KMVAS.Covers {k : ℕ} (V : KMVAS k) (t : Fin k → ℕ) : Prop :=
  KM69OmegaMarkingAndVASCore.Covers V.W V.v₀ t

/-- Convenience wrapper for per-place boundedness on a bundled `KMVAS`. -/
def KMVAS.PlaceBounded {k : ℕ} (V : KMVAS k) (i : Fin k) : Prop :=
  KM69OmegaMarkingAndVASCore.PlaceBounded V.W V.v₀ i

/-- Convenience wrapper for global boundedness on a bundled `KMVAS`. -/
def KMVAS.IsBounded {k : ℕ} (V : KMVAS k) : Prop :=
  KM69OmegaMarkingAndVASCore.IsBounded V.W V.v₀

/-! ## Section 2: Extended `ℕ_ω = ℕ ∪ {ω}` Markings and Linear Well-Order -/

/-- Extended natural numbers `ℕ_ω = ℕ ∪ {ω}` used in Karp–Miller coverability trees. -/
inductive NatOmega : Type
  | fin : ℕ → NatOmega
  | omega : NatOmega
  deriving DecidableEq, Repr

namespace NatOmega

/-- Componentwise order on `NatOmega`: `fin a ≤ fin b ↔ a ≤ b`, and `x ≤ omega` for all `x`. -/
def le : NatOmega → NatOmega → Prop
  | fin a, fin b => a ≤ b
  | fin _, omega => True
  | omega, fin _ => False
  | omega, omega => True

/-- Strict order on `NatOmega`: `fin a < fin b ↔ a < b`, and `fin a < omega`. -/
def lt : NatOmega → NatOmega → Prop
  | fin a, fin b => a < b
  | fin _, omega => True
  | omega, fin _ => False
  | omega, omega => False

instance instLE : LE NatOmega := ⟨NatOmega.le⟩
instance instLT : LT NatOmega := ⟨NatOmega.lt⟩

instance instDecidableLE (x y : NatOmega) : Decidable (x ≤ y) :=
  match x, y with
  | fin a, fin b => inferInstanceAs (Decidable (a ≤ b))
  | fin _, omega => isTrue trivial
  | omega, fin _ => isFalse id
  | omega, omega => isTrue trivial

instance instDecidableLT (x y : NatOmega) : Decidable (x < y) :=
  match x, y with
  | fin a, fin b => inferInstanceAs (Decidable (a < b))
  | fin _, omega => isTrue trivial
  | omega, fin _ => isFalse id
  | omega, omega => isFalse id

/-- Maximum of two `NatOmega` values. -/
def maxVal : NatOmega → NatOmega → NatOmega
  | fin a, fin b => fin (max a b)
  | _, omega => omega
  | omega, _ => omega

/-- Minimum of two `NatOmega` values. -/
def minVal : NatOmega → NatOmega → NatOmega
  | fin a, fin b => fin (min a b)
  | fin a, omega => fin a
  | omega, fin b => fin b
  | omega, omega => omega

instance instLinearOrder : LinearOrder NatOmega where
  le := NatOmega.le
  lt := NatOmega.lt
  le_refl x := by
    cases x with
    | fin a => exact Nat.le_refl a
    | omega => trivial
  le_trans x y z hxy hyz := by
    cases x with
    | fin a =>
      cases y with
      | fin b =>
        cases z with
        | fin c => exact Nat.le_trans hxy hyz
        | omega => trivial
      | omega =>
        cases z with
        | fin c => exact False.elim hyz
        | omega => trivial
    | omega =>
      cases y with
      | fin b => exact False.elim hxy
      | omega =>
        cases z with
        | fin c => exact False.elim hyz
        | omega => trivial
  lt_iff_le_not_ge x y := by
    cases x <;> cases y <;> simp only [NatOmega.lt, NatOmega.le]
    · exact Nat.lt_iff_le_and_not_ge
    · simp
    · simp
    · simp
  le_antisymm x y hxy hyx := by
    cases x with
    | fin a =>
      cases y with
      | fin b => exact congrArg fin (Nat.le_antisymm hxy hyx)
      | omega => exact False.elim hyx
    | omega =>
      cases y with
      | fin b => exact False.elim hxy
      | omega => rfl
  le_total x y := by
    cases x <;> cases y <;> simp only [NatOmega.le]
    · exact Nat.le_total _ _
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact Or.inl trivial
  toDecidableLE := instDecidableLE
  toDecidableEq := inferInstance
  toDecidableLT := instDecidableLT
  max := maxVal
  min := minVal
  max_def x y := by
    cases x with
    | fin a =>
      cases y with
      | fin b =>
        simp only [maxVal, LE.le, NatOmega.le]
        by_cases h : a ≤ b <;> simp [h, max_def]
      | omega => simp [maxVal, NatOmega.le]
    | omega =>
      cases y <;> simp [maxVal, NatOmega.le]
  min_def x y := by
    cases x with
    | fin a =>
      cases y with
      | fin b =>
        simp only [minVal, LE.le, NatOmega.le]
        by_cases h : a ≤ b <;> simp [h, min_def]
      | omega => simp [minVal, NatOmega.le]
    | omega =>
      cases y <;> simp [minVal, NatOmega.le]

/-- Simp lemma: `fin a ≤ fin b ↔ a ≤ b`. -/
@[simp] theorem fin_le_fin (a b : ℕ) : fin a ≤ fin b ↔ a ≤ b := Iff.rfl

/-- Simp lemma: `fin a < fin b ↔ a < b`. -/
@[simp] theorem fin_lt_fin (a b : ℕ) : fin a < fin b ↔ a < b := Iff.rfl

/-- Every `NatOmega` element is `≤ omega`. -/
@[simp] theorem le_omega (x : NatOmega) : x ≤ omega := by
  cases x <;> trivial

/-- Every finite element is strictly less than `omega`. -/
@[simp] theorem fin_lt_omega (a : ℕ) : fin a < omega := trivial

/-- `omega` is never `≤ fin a`. -/
@[simp] theorem not_omega_le_fin (a : ℕ) : ¬ (omega ≤ fin a) := by
  intro h; exact h

/-- `omega ≤ x` implies `x = omega`. -/
theorem eq_omega_of_omega_le {x : NatOmega} (h : omega ≤ x) : x = omega := by
  cases x with
  | fin a => exact False.elim h
  | omega => rfl

/-- Extracts the underlying natural number from `fin a`, mapping `omega` to `0`. -/
def toNat : NatOmega → ℕ
  | fin a => a
  | omega => 0

/-- Boolean check for whether a `NatOmega` value equals `omega`. -/
def isOmega : NatOmega → Bool
  | fin _ => false
  | omega => true

/-- `isOmega x = true ↔ x = omega`. -/
@[simp] theorem isOmega_eq_true_iff (x : NatOmega) : x.isOmega = true ↔ x = omega := by
  cases x <;> simp [isOmega]

/-- `isOmega x = false ↔ x ≠ omega`. -/
@[simp] theorem isOmega_eq_false_iff (x : NatOmega) : x.isOmega = false ↔ x ≠ omega := by
  cases x <;> simp [isOmega]

/-- Accessibility of every finite element `fin n` under `(<)` on `NatOmega`. -/
private theorem acc_fin : ∀ n : ℕ, Acc (· < ·) (fin n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine Acc.intro _ fun y hy => ?_
    cases y with
    | fin m => exact ih m hy
    | omega => exact False.elim hy

/-- `(<)` on `NatOmega` is well-founded (every descending chain has finite length). -/
instance instWellFoundedLT : WellFoundedLT NatOmega :=
  ⟨fun x => by
    cases x with
    | fin n => exact acc_fin n
    | omega =>
      refine Acc.intro _ fun y hy => ?_
      cases y with
      | fin m => exact acc_fin m
      | omega => exact False.elim hy⟩

/-- `NatOmega` is a well-quasi-order under `≤`. -/
instance instWellQuasiOrderedLE : WellQuasiOrderedLE NatOmega :=
  inferInstance

/-- Coordinatewise enablement of an integer displacement `z` on a `NatOmega` value:
always enabled at `omega`, and enabled at `fin n` iff `0 ≤ n + z`. -/
def enabled : NatOmega → ℤ → Prop
  | fin n, z => (0 : ℤ) ≤ (n : ℤ) + z
  | omega, _ => True

instance instDecidableNatOmegaEnabled (x : NatOmega) (z : ℤ) : Decidable (x.enabled z) := by
  cases x <;> simp only [enabled] <;> infer_instance

/-- Extended addition `x + z` on `NatOmega`: `omega + z = omega` and
`fin n + z = fin ((n : ℤ) + z).toNat`. -/
def addInt : NatOmega → ℤ → NatOmega
  | fin n, z => fin ((n : ℤ) + z).toNat
  | omega, _ => omega

/-- Adding an integer to `omega` always returns `omega`. -/
@[simp] theorem addInt_omega (z : ℤ) : omega.addInt z = omega := rfl

/-- `addInt` preserves `= omega` in both directions. -/
theorem addInt_eq_omega_iff (x : NatOmega) (z : ℤ) : x.addInt z = omega ↔ x = omega := by
  cases x <;> simp [addInt]

/-- Monotonicity of `NatOmega.enabled` in the `NatOmega` argument. -/
theorem enabled_mono {x y : NatOmega} {z : ℤ} (hxy : x ≤ y) (hx : x.enabled z) :
    y.enabled z := by
  cases x with
  | omega =>
    have hy := eq_omega_of_omega_le hxy
    subst hy
    trivial
  | fin a =>
    cases y with
    | omega => trivial
    | fin b =>
      simp only [enabled] at hx ⊢
      have hab : (a : ℤ) ≤ (b : ℤ) := Int.ofNat_le.mpr hxy
      omega

/-- Monotonicity of `NatOmega.addInt` in the `NatOmega` argument. -/
theorem addInt_mono {x y : NatOmega} {z : ℤ} (hxy : x ≤ y) :
    x.addInt z ≤ y.addInt z := by
  cases x with
  | omega =>
    have hy := eq_omega_of_omega_le hxy
    subst hy
    exact le_rfl
  | fin a =>
    cases y with
    | omega => exact le_omega _
    | fin b =>
      simp only [addInt, fin_le_fin]
      have hab : (a : ℤ) ≤ (b : ℤ) := Int.ofNat_le.mpr hxy
      exact Int.toNat_le_toNat (by omega)

end NatOmega

/-! ## Section 3: `OmegaVec k`, Extended Firing, and Acceleration -/

/-- A `k`-dimensional extended marking in `ℕ_ω^k`. -/
abbrev OmegaVec (k : ℕ) : Type := Fin k → NatOmega

/-- Embeds a concrete finite marking `v : Fin k → ℕ` into `OmegaVec k`. -/
def embed {k : ℕ} (v : Fin k → ℕ) : OmegaVec k :=
  fun i => NatOmega.fin (v i)

/-- `embed` is order-reflecting and order-preserving (`embed u ≤ embed v ↔ u ≤ v`). -/
@[simp] theorem embed_le_embed_iff {k : ℕ} (u v : Fin k → ℕ) :
    embed u ≤ embed v ↔ u ≤ v := by
  constructor
  · intro h i
    exact h i
  · intro h i
    exact h i

/-- `embed` is injective. -/
theorem embed_injective {k : ℕ} : Function.Injective (@embed k) := by
  intro u v h
  funext i
  have hi := congrFun h i
  simp only [embed, NatOmega.fin.injEq] at hi
  exact hi

/-- No coordinate of `embed v` equals `omega`. -/
@[simp] theorem embed_ne_omega {k : ℕ} (v : Fin k → ℕ) (i : Fin k) :
    embed v i ≠ NatOmega.omega := by
  simp [embed]

/-- A transition vector `w` is enabled at extended marking `m : OmegaVec k` iff every
coordinate satisfies `(m i).enabled (w i)`. -/
def OmegaEnabled {k : ℕ} (m : OmegaVec k) (w : Fin k → ℤ) : Prop :=
  ∀ i : Fin k, (m i).enabled (w i)

instance instDecidableOmegaEnabled {k : ℕ} (m : OmegaVec k) (w : Fin k → ℤ) :
    Decidable (OmegaEnabled m w) :=
  Fintype.decidableForallFintype

/-- Extended firing step on `OmegaVec k`: adds `w i` to finite coordinates and keeps `ω` fixed. -/
def omegaStep {k : ℕ} (m : OmegaVec k) (w : Fin k → ℤ) : OmegaVec k :=
  fun i => (m i).addInt (w i)

/-- `OmegaEnabled` agrees with `Enabled` on embedded finite markings. -/
@[simp] theorem omegaEnabled_embed_iff {k : ℕ} (v : Fin k → ℕ) (w : Fin k → ℤ) :
    OmegaEnabled (embed v) w ↔ Enabled v w :=
  Iff.rfl

/-- `omegaStep` agrees with `embed ∘ applyTrans` on embedded finite markings. -/
@[simp] theorem omegaStep_embed {k : ℕ} (v : Fin k → ℕ) (w : Fin k → ℤ) :
    omegaStep (embed v) w = embed (applyTrans v w) :=
  rfl

/-- Monotonicity of `OmegaEnabled` in the extended marking. -/
theorem OmegaEnabled.mono {k : ℕ} {m₁ m₂ : OmegaVec k} {w : Fin k → ℤ}
    (hle : m₁ ≤ m₂) (hen : OmegaEnabled m₁ w) : OmegaEnabled m₂ w :=
  fun i => NatOmega.enabled_mono (hle i) (hen i)

/-- Monotonicity of `omegaStep` in the extended marking. -/
theorem omegaStep_mono {k : ℕ} {m₁ m₂ : OmegaVec k} {w : Fin k → ℤ}
    (hle : m₁ ≤ m₂) : omegaStep m₁ w ≤ omegaStep m₂ w :=
  fun i => NatOmega.addInt_mono (hle i)

/-- `omegaStep` preserves the exact set of `ω` coordinates. -/
theorem omegaStep_eq_omega_iff {k : ℕ} (m : OmegaVec k) (w : Fin k → ℤ) (i : Fin k) :
    omegaStep m w i = NatOmega.omega ↔ m i = NatOmega.omega :=
  NatOmega.addInt_eq_omega_iff (m i) (w i)

/-- The finite set of coordinates of `m : OmegaVec k` equal to `ω`. -/
def omegaSet {k : ℕ} (m : OmegaVec k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => m i = NatOmega.omega)

/-- The number of `ω` coordinates in `m : OmegaVec k`. -/
def omegaCount {k : ℕ} (m : OmegaVec k) : ℕ :=
  (omegaSet m).card

/-- Membership characterization of `omegaSet`. -/
@[simp] theorem mem_omegaSet {k : ℕ} (m : OmegaVec k) (i : Fin k) :
    i ∈ omegaSet m ↔ m i = NatOmega.omega := by
  simp [omegaSet]

/-- `omegaCount` is always bounded by the dimension `k`. -/
theorem omegaCount_le_dim {k : ℕ} (m : OmegaVec k) : omegaCount m ≤ k := by
  calc
    omegaCount m = (omegaSet m).card := rfl
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = k := Fintype.card_fin k

/-- An embedded finite marking has `omegaCount = 0`. -/
@[simp] theorem omegaCount_embed {k : ℕ} (v : Fin k → ℕ) : omegaCount (embed v) = 0 := by
  unfold omegaCount omegaSet
  simp [embed]

/-- `omegaStep` leaves `omegaSet` unchanged. -/
@[simp] theorem omegaSet_omegaStep {k : ℕ} (m : OmegaVec k) (w : Fin k → ℤ) :
    omegaSet (omegaStep m w) = omegaSet m := by
  ext i
  simp [omegaSet, omegaStep_eq_omega_iff]

/-- `omegaStep` leaves `omegaCount` unchanged. -/
@[simp] theorem omegaCount_omegaStep {k : ℕ} (m : OmegaVec k) (w : Fin k → ℤ) :
    omegaCount (omegaStep m w) = omegaCount m := by
  simp [omegaCount]

/-- Decidability of componentwise `≤` on `OmegaVec k`. -/
instance instDecidableLEOmegaVec {k : ℕ} (a b : OmegaVec k) : Decidable (a ≤ b) :=
  Fintype.decidableForallFintype

/-- **Karp–Miller Acceleration Operator (`accelerate anc m`):**
For every coordinate `i : Fin k`, if there exists an ancestor `a ∈ anc` with `a ≤ m` and
`a i < m i` (which automatically implies `a ≠ m`), promote coordinate `i` to `ω`; otherwise
keep `m i`. -/
def accelerate {k : ℕ} (anc : List (OmegaVec k)) (m : OmegaVec k) : OmegaVec k :=
  fun i =>
    if ∃ a ∈ anc, a ≤ m ∧ a i < m i then NatOmega.omega else m i

/-- Acceleration never decreases any coordinate: `m ≤ accelerate anc m`. -/
theorem le_accelerate {k : ℕ} (anc : List (OmegaVec k)) (m : OmegaVec k) :
    m ≤ accelerate anc m := by
  intro i
  unfold accelerate
  split_ifs
  · exact NatOmega.le_omega _
  · exact le_rfl

/-- Acceleration against the empty ancestor list is the identity. -/
@[simp] theorem accelerate_nil {k : ℕ} (m : OmegaVec k) :
    accelerate [] m = m := by
  funext i
  simp [accelerate]

/-- Acceleration preserves all existing `ω` coordinates (`omegaSet m ⊆ omegaSet (accelerate anc m)`). -/
theorem omegaSet_subset_accelerate {k : ℕ} (anc : List (OmegaVec k)) (m : OmegaVec k) :
    omegaSet m ⊆ omegaSet (accelerate anc m) := by
  intro i hi
  rw [mem_omegaSet] at hi ⊢
  exact NatOmega.eq_omega_of_omega_le (hi ▸ le_accelerate anc m i)

/-- Acceleration never decreases `omegaCount`. -/
theorem omegaCount_le_accelerate {k : ℕ} (anc : List (OmegaVec k)) (m : OmegaVec k) :
    omegaCount m ≤ omegaCount (accelerate anc m) :=
  Finset.card_le_card (omegaSet_subset_accelerate anc m)

/-- If coordinate `i` of `accelerate anc m` is finite `fin y`, then `m i = fin y` and no
ancestor `a ∈ anc` with `a ≤ m` satisfies `a i < m i`. -/
theorem accelerate_eq_fin_iff {k : ℕ} (anc : List (OmegaVec k)) (m : OmegaVec k)
    (i : Fin k) (y : ℕ) :
    accelerate anc m i = NatOmega.fin y ↔
      m i = NatOmega.fin y ∧ ∀ a ∈ anc, a ≤ m → ¬ (a i < m i) := by
  unfold accelerate
  split_ifs with h
  · constructor
    · intro heq; cases heq
    · rintro ⟨_, hno⟩
      rcases h with ⟨a, ha, hle, hlt⟩
      exact False.elim (hno a ha hle hlt)
  · exact ⟨fun hm => ⟨hm, fun a ha hle hlt => h ⟨a, ha, hle, hlt⟩⟩, fun ⟨hm, _⟩ => hm⟩

/-- If coordinate `i` of `accelerate anc m` is `ω`, then either `m i = ω` already or some
ancestor `a ∈ anc` satisfies `a ≤ m` and `a i < m i`. -/
theorem accelerate_eq_omega_iff {k : ℕ} (anc : List (OmegaVec k)) (m : OmegaVec k)
    (i : Fin k) :
    accelerate anc m i = NatOmega.omega ↔
      m i = NatOmega.omega ∨ ∃ a ∈ anc, a ≤ m ∧ a i < m i := by
  unfold accelerate
  split_ifs with h
  · exact ⟨fun _ => Or.inr h, fun _ => rfl⟩
  · exact ⟨fun hm => Or.inl hm, fun h' => h'.elim id (fun hc => False.elim (h hc))⟩

/-- If `omegaCount (accelerate anc m) = omegaCount m`, then `omegaSet` is unchanged and
`accelerate anc m = m` (no coordinate was promoted from finite to `ω`). -/
theorem accelerate_eq_self_of_omegaCount_eq {k : ℕ} {anc : List (OmegaVec k)} {m : OmegaVec k}
    (hcard : omegaCount (accelerate anc m) = omegaCount m) :
    accelerate anc m = m := by
  unfold omegaCount at hcard
  have hset : omegaSet (accelerate anc m) = omegaSet m :=
    (Finset.eq_of_subset_of_card_le (omegaSet_subset_accelerate anc m) (by omega)).symm
  funext i
  unfold accelerate
  split_ifs with h
  · have hmem : i ∈ omegaSet (accelerate anc m) := by
      rw [mem_omegaSet]
      unfold accelerate
      simp [h]
    rw [hset, mem_omegaSet] at hmem
    exact hmem.symm
  · rfl

/-- If an ancestor `a ∈ anc` has `a ≤ m`, `a ≠ m`, and `omegaSet a = omegaSet m`, then
acceleration strictly increases `omegaCount`. -/
theorem omegaCount_lt_accelerate_of_strict_same_omegaSet {k : ℕ}
    {anc : List (OmegaVec k)} {a m : OmegaVec k}
    (ha : a ∈ anc) (hle : a ≤ m) (hne : a ≠ m) (hsame : omegaSet a = omegaSet m) :
    omegaCount m < omegaCount (accelerate anc m) := by
  have hex : ∃ i : Fin k, a i < m i := by
    by_contra hno
    push Not at hno
    apply hne
    funext i
    exact le_antisymm (hle i) (hno i)
  rcases hex with ⟨i, hlt⟩
  have hnot_omega : m i ≠ NatOmega.omega := by
    intro hmi
    have hai : a i = NatOmega.omega := by
      have : i ∈ omegaSet m := (mem_omegaSet m i).mpr hmi
      rw [← hsame, mem_omegaSet] at this
      exact this
    rw [hai, hmi] at hlt
    exact lt_irrefl _ hlt
  have hacc_i : accelerate anc m i = NatOmega.omega := by
    rw [accelerate_eq_omega_iff]
    exact Or.inr ⟨a, ha, hle, hlt⟩
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr
      ⟨omegaSet_subset_accelerate anc m, fun heq =>
        hnot_omega ((mem_omegaSet m i).mp (heq ▸ (mem_omegaSet _ i).mpr hacc_i))⟩)

/-- Every `a ≤ m` implies `omegaSet a ⊆ omegaSet m`. -/
theorem omegaSet_subset_of_le {k : ℕ} {a m : OmegaVec k} (hle : a ≤ m) :
    omegaSet a ⊆ omegaSet m := by
  intro i hi
  rw [mem_omegaSet] at hi ⊢
  exact NatOmega.eq_omega_of_omega_le (hi ▸ hle i)

/-! ## Section 4: Dickson's Lemma on `ℕ_ω^k` and Stabilizing `ω`-Chains -/

/-- **Dickson's Lemma for `ℕ_ω^k` (`omegaVec_wqo`):**
`OmegaVec k = Fin k → NatOmega` is well-quasi-ordered under componentwise `≤`. -/
theorem omegaVec_wqo (k : ℕ) :
    WellQuasiOrdered (fun (a b : OmegaVec k) => a ≤ b) :=
  wellQuasiOrdered_le

/-- Sequence form of Dickson's Lemma on `ℕ_ω^k`: every infinite sequence `f : ℕ → OmegaVec k`
contains indices `i < j` with `f i ≤ f j`. -/
theorem omegaVec_exists_le_pair {k : ℕ} (f : ℕ → OmegaVec k) :
    ∃ i j : ℕ, i < j ∧ f i ≤ f j :=
  omegaVec_wqo k f

/-- **Dickson's Lemma for `ℕ^k` (`natVec_wqo`):**
`Fin k → ℕ` is well-quasi-ordered under componentwise `≤`. -/
theorem natVec_wqo (k : ℕ) :
    WellQuasiOrdered (fun (a b : Fin k → ℕ) => a ≤ b) :=
  wellQuasiOrdered_le

/-- Any bounded nondecreasing sequence of natural numbers eventually stabilizes. -/
theorem nat_mono_bounded_eventually_const (g : ℕ → ℕ) (B : ℕ)
    (hmono : ∀ n, g n ≤ g (n + 1)) (hbd : ∀ n, g n ≤ B) :
    ∃ T : ℕ, ∀ n, T ≤ n → g n = g T := by
  have hmono_le : ∀ {a b}, a ≤ b → g a ≤ g b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hmono _)
  by_contra hno
  push Not at hno
  have hstep : ∀ n, ∃ m, n < m ∧ g n < g m := by
    intro n
    rcases hno n with ⟨m, hnm, hne⟩
    have hle := hmono_le hnm
    have hlt : g n < g m := lt_of_le_of_ne hle hne.symm
    have hlt_idx : n < m := by
      rcases eq_or_lt_of_le hnm with rfl | hlt'
      · exact False.elim (lt_irrefl _ hlt)
      · exact hlt'
    exact ⟨m, hlt_idx, hlt⟩
  choose nxt hnxt using hstep
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ acc => nxt acc)
  have hgrow : ∀ r, r ≤ g (idx r) := by
    intro r
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      have hgt : g (idx r) < g (idx (r + 1)) := (hnxt (idx r)).2
      omega
  have hcontra := hgrow (B + 1)
  have hleB := hbd (idx (B + 1))
  omega

/-- **Stabilizing `ω`-Set Dickson Corollary:**
Along any infinite sequence `f : ℕ → OmegaVec k` whose `ω`-sets are monotonically nondecreasing,
there exist indices `T ≤ i < j` such that `f i ≤ f j` AND every term from `T` onward shares the
exact same `ω`-set (so no `ω`-increase occurs between `i` and `j`). -/
theorem exists_le_same_omegaSet_of_mono_omegaSet {k : ℕ} (f : ℕ → OmegaVec k)
    (hmono : ∀ n, omegaSet (f n) ⊆ omegaSet (f (n + 1))) :
    ∃ T i j : ℕ, T ≤ i ∧ i < j ∧ f i ≤ f j ∧
      ∀ n, T ≤ n → omegaSet (f n) = omegaSet (f T) := by
  have hcard_mono : ∀ n, omegaCount (f n) ≤ omegaCount (f (n + 1)) :=
    fun n => Finset.card_le_card (hmono n)
  obtain ⟨T, hT⟩ := nat_mono_bounded_eventually_const
    (fun n => omegaCount (f n)) k hcard_mono (fun n => omegaCount_le_dim (f n))
  have hsub_le : ∀ {a b}, a ≤ b → omegaSet (f a) ⊆ omegaSet (f b) := by
    intro a b hab
    induction hab with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact Finset.Subset.trans ih (hmono _)
  have hsame : ∀ n, T ≤ n → omegaSet (f n) = omegaSet (f T) := by
    intro n hTn
    have hcard_le : (omegaSet (f n)).card ≤ (omegaSet (f T)).card := by
      change omegaCount (f n) ≤ omegaCount (f T)
      rw [hT n hTn]
    exact (Finset.eq_of_subset_of_card_le (hsub_le hTn) hcard_le).symm
  obtain ⟨a, b, hab, hle⟩ := omegaVec_exists_le_pair (fun n => f (T + n))
  exact ⟨T, T + a, T + b, Nat.le_add_right T a, Nat.add_lt_add_left hab T, hle, hsame⟩

end PNP.KM69OmegaMarkingAndVASCore

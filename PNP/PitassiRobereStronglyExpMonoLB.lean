/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PitassiRobereNSLiftingCore

/-!
# Strongly Exponential Monotone Span Program Lower Bounds from Algebraic Gaps

This module draws the quantitative consequences of the lifting framework in
`PNP.PitassiRobereNSLiftingCore`, following Pitassi and Robere (STOC 2017) and Robere, Pitassi,
Rossman, and Cook (FOCS 2016). It proves both directions of the connection between algebraic
proofs and monotone span programs that hold unconditionally. It isolates the remaining step as an
explicit hypothesis.

1. **Typed span programs (Section 1).** Span programs whose rows and columns are indexed by
   arbitrary finite types, with re-indexing into `MonotoneSpanProgram`
   (`TypedSpanProgram.toMSP_accepts_iff`).
2. **Nullstellensatz certificates give small span programs (Section 2).** A degree-`d`
   certificate over `F` with at most `M` monomials per constraint yields a monotone span program
   over `F` with at most `|C| * M * |X₀| ^ (w + d)` rows. It accepts every Alice input and rejects
   every Bob input of the lifted search problem (`ns_upper_bound`). Its columns are Bob inputs, its
   target is the all-ones vector, and each row is a lifted monomial times the violation indicator
   of its constraint. A refutation also certifies unsatisfiability (`unsat_of_nsRefutation`).
3. **Tseitin (Section 3).** `tseitinCSP G χ` has one parity constraint per vertex. Over `𝔽₂` each
   violation indicator is affine, and with odd total charge the indicators sum to `1`
   (`tseitin_sum_violInd`). This degree-one certificate (`tseitinNSCert`) gives polynomial-size
   span programs over `𝔽₂` for lifted Tseitin of bounded degree (`tseitin_f2_upper_bound`).
   By `gap_degree_le_of_nsRefutation`, it also rules out algebraic gaps of degree above
   `1 + Δ + d` over `𝔽₂` (`tseitin_f2_gap_degree_le`).
4. **Strongly exponential lower bounds (Section 4).** With the three-symbol index gadget, an
   algebraic gap witness with parameters `(D, d, M)` forces `2 ^ (D - 2 * d) ≤ size * (B * M)`
   for every separating program over `F` (`gap_lifting_ind3`). The lifted function has at most
   `|C| * 3 ^ w` variables (`liftNumVars_fin3_le`). A gap of degree linear in the number of
   constraints therefore yields a `2 ^ Ω(n)` lower bound for span programs over `F`
   (`strongly_exponential_of_gap`) and for monotone formulas
   (`strongly_exponential_formula_of_gap`).
5. **Characteristic contrast and the remaining step (Section 5).** For lifted Tseitin, the
   program over `𝔽₂` from Section 3 has polynomial size. Any field `F` with a large gap witness
   forces every program over `F` computing the same function to be exponentially large
   (`tseitin_characteristic_contrast`). `NSGapStep F a b M` states the step of Pitassi and Robere
   that turns Nullstellensatz degree lower bounds into gap witnesses. Given that step, a
   Nullstellensatz degree lower bound over `F` lifts to a span program lower bound over `F`
   (`msp_lb_of_ns_degree`).
6. **A counting lower bound (Section 6).** Over every finite field, a program with at most `s`
   rows is equivalent to one with `s` rows and `s + 1` columns (`exists_msp_cols_le`,
   `exists_params_of_size_le`). The middle layer of the Boolean lattice generates
   `2 ^ C(n, ⌊n / 2⌋)` distinct monotone functions (`generatedFn_injOn_layer`). Hence some
   monotone function needs more than `s` rows whenever `n * s + ℓ * (s + 1) ^ 2 < 2 ^ n / (n + 1)`
   and `|F| ≤ 2 ^ ℓ` (`exists_monotone_msp_size_gt_of_le`). This gives `2 ^ Ω(n)` rows for a
   function that is not explicit.

## Scope

The unconditional results here are the upper bound of Section 2, the Tseitin results of Section 3,
the counting bound of Section 6, and the implications of Sections 4 and 5. The explicit lower
bounds are stated relative to an explicitly given algebraic gap witness, or to the hypothesis
`NSGapStep`. Constructing such a witness from a Nullstellensatz degree lower bound (for example for
Tseitin on expanders over fields of characteristic other than `2`) is not mechanized here. So this
module does not by itself prove an unconditional exponential lower bound for an explicit function,
nor the separation of span programs over `𝔽₂` and over `𝔽₃`.

## References

- Toniann Pitassi and Robert Robere, *Strongly exponential lower bounds for monotone computation*,
  STOC 2017, 1246–1255, `doi:10.1145/3055399.3055478`.
- Robert Robere, Toniann Pitassi, Benjamin Rossman, and Stephen A. Cook, *Exponential lower bounds
  for monotone span programs*, FOCS 2016, 406–415, `doi:10.1109/focs.2016.51`.
-/

namespace PNP.PitassiRobereStronglyExpMonoLB

open PNP.FiniteSearch
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps (MonotoneSpanProgram mspAccepts)
open PNP.MonotoneSpanProgramAndKWCore
open PNP.PitassiRobereNSLiftingCore

/-! ## Section 1: Span programs with arbitrary row and column index types -/

section Typed

variable {F : Type} [Field F] {n : Nat}

/-- A span program whose rows are indexed by `ρ` and whose columns are indexed by `κ`. -/
structure TypedSpanProgram (F : Type) [Field F] (n : Nat) (ρ κ : Type) where
  -- The input variable labelling each row.
  label : ρ → Fin n
  -- The row vectors.
  mat : ρ → κ → F
  -- The target vector.
  target : κ → F

/-- A typed span program accepts `u` when a combination of the rows active on `u` equals the
target. -/
def TypedSpanProgram.Accepts {ρ κ : Type} [Fintype ρ] (P : TypedSpanProgram F n ρ κ)
    (u : Assignment n) : Prop :=
  ∃ c : ρ → F, (∀ i, u (P.label i) = false → c i = 0) ∧
    ∀ k, (∑ i, c i * P.mat i k) = P.target k

/-- Re-index a typed span program by `Fin` rows and columns. -/
noncomputable def TypedSpanProgram.toMSP {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (P : TypedSpanProgram F n ρ κ) : MonotoneSpanProgram F n where
  rows := Fintype.card ρ
  cols := Fintype.card κ
  label := fun i => P.label ((Fintype.equivFin ρ).symm i)
  mat := fun i k => P.mat ((Fintype.equivFin ρ).symm i) ((Fintype.equivFin κ).symm k)
  target := fun k => P.target ((Fintype.equivFin κ).symm k)

/-- Re-indexing preserves acceptance. -/
theorem TypedSpanProgram.toMSP_accepts_iff {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (P : TypedSpanProgram F n ρ κ) (u : Assignment n) :
    mspAccepts P.toMSP u ↔ P.Accepts u := by
  have hsum : ∀ (c : Fin (Fintype.card ρ) → F) (k : κ),
      (∑ i : Fin (Fintype.card ρ), c i * P.mat ((Fintype.equivFin ρ).symm i) k) =
        ∑ i : ρ, c (Fintype.equivFin ρ i) * P.mat i k := by
    intro c k
    rw [← Equiv.sum_comp (Fintype.equivFin ρ)]
    simp
  constructor
  · rintro ⟨c, hsupp, hspan⟩
    have hspan' : ∀ k : Fin (Fintype.card κ),
        (∑ i : Fin (Fintype.card ρ),
          c i * P.mat ((Fintype.equivFin ρ).symm i) ((Fintype.equivFin κ).symm k)) =
        P.target ((Fintype.equivFin κ).symm k) := hspan
    refine ⟨fun i => c (Fintype.equivFin ρ i), fun i hi => hsupp _ ?_, fun k => ?_⟩
    · simpa [TypedSpanProgram.toMSP] using hi
    · have h1 := hspan' (Fintype.equivFin κ k)
      rw [Equiv.symm_apply_apply] at h1
      exact (hsum (fun i => c i) k).symm.trans h1
  · rintro ⟨c, hsupp, hspan⟩
    refine ⟨fun i => c ((Fintype.equivFin ρ).symm i), fun i hi => hsupp _ ?_, fun k => ?_⟩
    · simpa [TypedSpanProgram.toMSP] using hi
    · show (∑ i : Fin (Fintype.card ρ), c ((Fintype.equivFin ρ).symm i) *
          P.mat ((Fintype.equivFin ρ).symm i) ((Fintype.equivFin κ).symm k)) =
        P.target ((Fintype.equivFin κ).symm k)
      rw [hsum (fun i => c ((Fintype.equivFin ρ).symm i))]
      simp only [Equiv.symm_apply_apply]
      exact hspan _

end Typed

/-! ## Section 2: Nullstellensatz certificates give small span programs -/

section Upper

variable {F : Type} [Field F] {N : Nat} {C : Type} [Fintype C]

/-- A **Nullstellensatz certificate** of degree `d` with at most `M` monomials per constraint: an
`NSRefutation` together with explicit monomial representations of the products
`p_c · [c violated]`. -/
structure NSCert (F : Type) [Field F] (Φ : LocalCSP N C) (d M : Nat) where
  -- The coefficient function of each constraint.
  p : C → (Fin N → Bool) → F
  -- The refutation identity `∑_c p_c · [c violated] = 1`.
  sum_eq : ∀ z, ∑ c, p c z * violInd Φ c z = 1
  -- The monomial family of each product.
  S : C → Finset (Finset (Fin N))
  -- The coefficients of each product.
  coef : C → Finset (Fin N) → F
  -- The representation of each product.
  rep : ∀ c z, p c z * violInd Φ c z = ∑ T ∈ S c, coef c T * boolMonomial T z
  -- Every monomial has degree at most `d`.
  deg_le : ∀ c, ∀ T ∈ S c, T.card ≤ d
  -- Every product uses at most `M` monomials.
  card_le : ∀ c, (S c).card ≤ M

/-- A Nullstellensatz certificate is a Nullstellensatz refutation. -/
theorem NSCert.nsRefutation {Φ : LocalCSP N C} {d M : Nat} (W : NSCert F Φ d M) :
    NSRefutation F Φ d :=
  ⟨W.p, W.sum_eq, fun c => ⟨W.S c, W.deg_le c, ⟨W.coef c, W.rep c⟩⟩⟩

/-- A constraint problem with a Nullstellensatz refutation over a field is unsatisfiable. -/
theorem unsat_of_nsRefutation {Φ : LocalCSP N C} {d : Nat} (hNS : NSRefutation F Φ d) :
    Φ.Unsat := by
  obtain ⟨p, hsum, -⟩ := hNS
  intro z
  by_contra hno
  push Not at hno
  have h0 : ∑ c, p c z * violInd Φ c z = 0 :=
    Finset.sum_eq_zero fun c _ => by simp [violInd, hno c]
  rw [hsum z] at h0
  exact one_ne_zero h0

variable {X₀ Y₀ : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Y₀]

/-- The rows of the span program built from a Nullstellensatz certificate: a constraint `c`, a
monomial `T` of its product, Alice symbols `ξ` on the scope of `c`, and Alice symbols `η` on `T`. -/
abbrev NSRow (Φ : LocalCSP N C) {d M : Nat} (W : NSCert F Φ d M) (X₀ : Type) : Type :=
  Σ c : C, Σ T : W.S c, (Φ.scope c → X₀) × (T.1 → X₀)

/-- The **span program of a Nullstellensatz certificate** for the lifted search problem
`Search(Φ) ∘ g^N`. Its columns are Bob inputs and its target is the all-ones vector. Row
`⟨c, T, ξ, η⟩` carries the label `⟨c, ξ⟩` and the vector
`y ↦ coef_c(T) · ∏_{i ∈ T} g(η i, y i) · [c is violated by g(ξ, y)]`. -/
noncomputable def nsSpanProgram (Φ : LocalCSP N C) {d M : Nat} (W : NSCert F Φ d M) (g : X₀ → Y₀ → Bool) :
    TypedSpanProgram F (liftNumVars Φ X₀) (NSRow Φ W X₀) (Fin N → Y₀) where
  label := fun r => Fintype.equivFin (LiftVar Φ X₀) ⟨r.1, r.2.2.1⟩
  mat := fun r y => W.coef r.1 r.2.1.1 * (∏ i : r.2.1.1, if g (r.2.2.2 i) (y i) then 1 else 0) *
    (if Φ.bad r.1 (fun i => g (r.2.2.1 i) (y i)) = true then 1 else 0)
  target := fun _ => 1

/-- Summing an indicator against a function picks out one value. -/
private theorem sum_ite_eq_mul {α : Type} [Fintype α] [DecidableEq α] (a : α) (f : α → F) :
    (∑ p, (if p = a then (1 : F) else 0) * f p) = f a := by
  simp

omit [Fintype Y₀] in
/-- The certificate program accepts every Alice input. -/
theorem nsSpanProgram_accepts_alice (Φ : LocalCSP N C) {d M : Nat} (W : NSCert F Φ d M)
    (g : X₀ → Y₀ → Bool) (x : Fin N → X₀) :
    (nsSpanProgram Φ W g).Accepts (aliceInput Φ x) := by
  classical
  refine ⟨fun r => if (r.2.2.1, r.2.2.2) =
      ((fun i : Φ.scope r.1 => x i), (fun i : (r.2.1 : Finset (Fin N)) => x i)) then 1 else 0,
    fun r hr => ?_, fun y => ?_⟩
  · have hne : r.2.2.1 ≠ fun i : Φ.scope r.1 => x i := by
      intro heq
      have : aliceInput Φ x (Fintype.equivFin (LiftVar Φ X₀) ⟨r.1, r.2.2.1⟩) = true := by
        rw [aliceInput_equivFin]
        simp [aliceBit, heq]
      simp only [nsSpanProgram] at hr
      rw [hr] at this
      exact Bool.false_ne_true this
    simp only [Prod.mk.injEq]
    rw [ite_eq_right (fun h => hne h.1)]
  · set z := liftZ g x y
    simp only [nsSpanProgram, Fintype.sum_sigma, Fintype.sum_prod_type]
    have hinner : ∀ (c : C) (T : W.S c),
        (∑ ξ : Φ.scope c → X₀, ∑ η : T.1 → X₀,
          (if (ξ, η) = ((fun i : Φ.scope c => x i), (fun i : T.1 => x i)) then (1 : F) else 0) *
            (W.coef c T.1 * (∏ i : T.1, if g (η i) (y i) then 1 else 0) *
              (if Φ.bad c (fun i => g (ξ i) (y i)) = true then 1 else 0))) =
        W.coef c T.1 * boolMonomial T.1 z * violInd Φ c z := by
      intro c T
      rw [← Fintype.sum_prod_type' (f := fun ξ η =>
        (if (ξ, η) = ((fun i : Φ.scope c => x i), (fun i : T.1 => x i)) then (1 : F) else 0) *
          (W.coef c T.1 * (∏ i : T.1, if g (η i) (y i) then 1 else 0) *
            (if Φ.bad c (fun i => g (ξ i) (y i)) = true then 1 else 0)))]
      rw [sum_ite_eq_mul ((fun i : Φ.scope c => x i), (fun i : T.1 => x i))
        (fun p : (Φ.scope c → X₀) × (T.1 → X₀) =>
          W.coef c T.1 * (∏ i : T.1, if g (p.2 i) (y i) then 1 else 0) *
            (if Φ.bad c (fun i => g (p.1 i) (y i)) = true then 1 else 0))]
      congr 2
      exact Finset.prod_coe_sort T.1 fun i => if z i then (1 : F) else 0
    simp only [hinner]
    have hc : ∀ c : C, (∑ T : W.S c, W.coef c T.1 * boolMonomial T.1 z * violInd Φ c z) =
        W.p c z * violInd Φ c z := by
      intro c
      rw [← Finset.sum_mul, Finset.sum_coe_sort (W.S c) fun T => W.coef c T * boolMonomial T z,
        ← W.rep c z, mul_assoc]
      unfold violInd
      split_ifs <;> simp
    simp only [hc]
    exact W.sum_eq z

omit [Fintype Y₀] in
/-- The certificate program rejects every Bob input: each active row vanishes at Bob's column,
because its constraint is satisfied there. -/
theorem nsSpanProgram_rejects_bob (Φ : LocalCSP N C) {d M : Nat} (W : NSCert F Φ d M)
    (g : X₀ → Y₀ → Bool) (y : Fin N → Y₀) :
    ¬ (nsSpanProgram Φ W g).Accepts (bobInput Φ g y) := by
  rintro ⟨c, hsupp, hspan⟩
  have hy := hspan y
  have hzero : ∀ r, c r * (nsSpanProgram Φ W g).mat r y = 0 := by
    intro r
    cases hb : bobInput Φ g y ((nsSpanProgram Φ W g).label r) with
    | false => rw [hsupp r hb, zero_mul]
    | true =>
        simp only [nsSpanProgram, bobInput_equivFin, bobBit, Bool.not_eq_true'] at hb
        simp [nsSpanProgram, hb]
  rw [Finset.sum_eq_zero fun r _ => hzero r] at hy
  exact zero_ne_one (hy.trans (by simp [nsSpanProgram]))

omit [DecidableEq X₀] in
/-- The number of rows of the certificate program. -/
theorem card_nsRow_le (Φ : LocalCSP N C) {d M : Nat} (W : NSCert F Φ d M) {w : Nat}
    (hw : ∀ c, (Φ.scope c).card ≤ w) (hX : 0 < Fintype.card X₀) :
    Fintype.card (NSRow Φ W X₀) ≤ Fintype.card C * (M * Fintype.card X₀ ^ (w + d)) := by
  classical
  simp only [NSRow, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe]
  calc ∑ c, ∑ T : W.S c, Fintype.card X₀ ^ (Φ.scope c).card * Fintype.card X₀ ^ T.1.card
      ≤ ∑ _c : C, ∑ _T : W.S _c, Fintype.card X₀ ^ (w + d) := by
        refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun T _ => ?_
        rw [pow_add]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hX (hw c))
          (Nat.pow_le_pow_right hX (W.deg_le c T.1 T.2))
    _ = ∑ c : C, (W.S c).card * Fintype.card X₀ ^ (w + d) := by simp
    _ ≤ ∑ _c : C, M * Fintype.card X₀ ^ (w + d) :=
        Finset.sum_le_sum fun c _ => Nat.mul_le_mul_right _ (W.card_le c)
    _ = Fintype.card C * (M * Fintype.card X₀ ^ (w + d)) := by simp

/-- **Nullstellensatz upper bound for lifted search problems.** A degree-`d` Nullstellensatz
certificate over `F` with at most `M` monomials per constraint yields a monotone span program over
`F` that separates `Search(Φ) ∘ g^N` and has at most `|C| * M * |X₀| ^ (w + d)` rows, where `w`
bounds the scope sizes. This is the upper-bound direction of the Pitassi–Robere lifting theorem. -/
theorem ns_upper_bound (Φ : LocalCSP N C) {d M : Nat} (W : NSCert F Φ d M)
    (g : X₀ → Y₀ → Bool) {w : Nat} (hw : ∀ c, (Φ.scope c).card ≤ w)
    (hX : 0 < Fintype.card X₀) :
    ∃ P : MonotoneSpanProgram F (liftNumVars Φ X₀), MSPSeparatesLift Φ g P ∧
      P.size ≤ Fintype.card C * (M * Fintype.card X₀ ^ (w + d)) := by
  refine ⟨(nsSpanProgram Φ W g).toMSP, ⟨fun x => ?_, fun y h => ?_⟩, ?_⟩
  · exact ((nsSpanProgram Φ W g).toMSP_accepts_iff _).mpr (nsSpanProgram_accepts_alice Φ W g x)
  · exact nsSpanProgram_rejects_bob Φ W g y (((nsSpanProgram Φ W g).toMSP_accepts_iff _).mp h)
  · exact card_nsRow_le Φ W hw hX

end Upper

/-! ## Section 3: Tseitin constraint problems and their degree-one refutation over `𝔽₂` -/

section Tseitin

open PNP.DAGResolutionWidthSize (TseitinGraph)

/-- The edges incident to vertex `v`. -/
def incident (G : TseitinGraph) (v : Fin G.numV) : Finset (Fin G.numE) :=
  Finset.univ.filter fun e => (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v

/-- The **Tseitin constraint problem** of `G` with charge `χ`. It has one constraint per vertex `v`,
reading the edges incident to `v`. The constraint is violated exactly when the parity of the
incident edges set to `true` differs from `χ v`. -/
def tseitinCSP (G : TseitinGraph) (χ : Fin G.numV → Bool) : LocalCSP G.numE (Fin G.numV) where
  scope := incident G
  bad := fun v β =>
    decide ((∑ e, (if β e then (1 : ZMod 2) else 0)) + (if χ v then 1 else 0) = 1)

/-- In `𝔽₂`, the indicator of `s = 1` is `s` itself. -/
private theorem zmod2_ite_eq_one (s : ZMod 2) : (if s = 1 then (1 : ZMod 2) else 0) = s := by
  revert s
  decide

/-- In `𝔽₂`, the violation indicator of a Tseitin constraint is the affine function
`∑_{e ∋ v} z_e + χ(v)` of degree one. -/
theorem tseitin_violInd (G : TseitinGraph) (χ : Fin G.numV → Bool) (v : Fin G.numV)
    (z : Fin G.numE → Bool) :
    violInd (tseitinCSP G χ) v z =
      (∑ e ∈ incident G v, if z e then (1 : ZMod 2) else 0) + (if χ v then 1 else 0) := by
  have hsum : (∑ e : incident G v, if (tseitinCSP G χ).restrict v z e then (1 : ZMod 2) else 0) =
      ∑ e ∈ incident G v, if z e then (1 : ZMod 2) else 0 :=
    Finset.sum_coe_sort (incident G v) fun e => if z e then (1 : ZMod 2) else 0
  have hV : (tseitinCSP G χ).Violates z v ↔
      (∑ e ∈ incident G v, if z e then (1 : ZMod 2) else 0) + (if χ v then 1 else 0) = 1 := by
    show decide ((∑ e : incident G v, if (tseitinCSP G χ).restrict v z e then (1 : ZMod 2) else 0) +
      (if χ v then 1 else 0) = 1) = true ↔ _
    rw [decide_eq_true_iff, hsum]
  unfold violInd
  by_cases h : (tseitinCSP G χ).Violates z v
  · simp only [h, ↓reduceIte]
    exact (hV.mp h).symm
  · simp only [h, ↓reduceIte]
    have h01 : ∀ s : ZMod 2, s ≠ 1 → s = 0 := by decide
    exact (h01 _ fun h' => h (hV.mpr h')).symm

/-- Every edge is incident to exactly its two distinct endpoints. -/
theorem filter_incident_eq (G : TseitinGraph) (e : Fin G.numE) :
    (Finset.univ.filter fun v => e ∈ incident G v) =
      {(G.endpoints e).1, (G.endpoints e).2} := by
  ext v
  simp [incident, eq_comm]

/-- **The Tseitin refutation over `𝔽₂`.** If the total charge is odd, the violation indicators of
the vertex constraints sum to `1`, because every edge contributes to exactly two of them. -/
theorem tseitin_sum_violInd (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (hχ : (∑ v, if χ v then (1 : ZMod 2) else 0) = 1) (z : Fin G.numE → Bool) :
    ∑ v, (violInd (tseitinCSP G χ) v z : ZMod 2) = 1 := by
  simp only [tseitin_violInd, Finset.sum_add_distrib, hχ]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have hdouble : (∑ v, ∑ e ∈ incident G v, if z e then (1 : ZMod 2) else 0) = 0 := by
    simp only [incident, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← Finset.sum_filter]
    have hfe := filter_incident_eq G e
    simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and] at hfe
    rw [hfe, Finset.sum_pair (G.no_self_loop e)]
    exact h2 _
  rw [hdouble, zero_add]

/-- The embedding `e ↦ {e}` of edges into edge sets. -/
def singletonEmb (E : Nat) : Fin E ↪ Finset (Fin E) :=
  ⟨fun e => {e}, Finset.singleton_injective⟩

/-- `singletonEmb` sends an edge to its singleton. -/
@[simp] theorem singletonEmb_apply {E : Nat} (e : Fin E) : singletonEmb E e = {e} :=
  rfl

/-- The monomial family of the degree-one Tseitin certificate at vertex `v`: the empty monomial and
the singletons of the incident edges. -/
def tseitinMonomials (G : TseitinGraph) (v : Fin G.numV) : Finset (Finset (Fin G.numE)) :=
  insert ∅ ((incident G v).map (singletonEmb G.numE))

/-- The **degree-one Nullstellensatz certificate** for Tseitin over `𝔽₂` (odd total charge). Every
coefficient function is `1`, and each violation indicator is the affine function of
`tseitin_violInd`. -/
def tseitinNSCert (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (hχ : (∑ v, if χ v then (1 : ZMod 2) else 0) = 1) {Δ : Nat}
    (hΔ : ∀ v, (incident G v).card ≤ Δ) : NSCert (ZMod 2) (tseitinCSP G χ) 1 (Δ + 1) where
  p := fun _ _ => 1
  sum_eq := fun z => by simpa using tseitin_sum_violInd G χ hχ z
  S := tseitinMonomials G
  coef := fun v T => if T = ∅ then (if χ v then 1 else 0) else 1
  rep := fun v z => by
    have hnot : (∅ : Finset (Fin G.numE)) ∉
        (incident G v).map (singletonEmb G.numE) := by simp
    rw [one_mul, tseitin_violInd, tseitinMonomials, Finset.sum_insert hnot, Finset.sum_map]
    simp [boolMonomial, add_comm]
  deg_le := fun v T hT => by
    rw [tseitinMonomials, Finset.mem_insert, Finset.mem_map] at hT
    rcases hT with rfl | ⟨e, -, rfl⟩ <;> simp
  card_le := fun v => by
    calc (tseitinMonomials G v).card
        ≤ ((incident G v).map (singletonEmb G.numE)).card + 1 :=
          Finset.card_insert_le _ _
      _ = (incident G v).card + 1 := by rw [Finset.card_map]
      _ ≤ Δ + 1 := Nat.add_le_add_right (hΔ v) 1

/-- With odd total charge, the Tseitin constraint problem is unsatisfiable. -/
theorem tseitinCSP_unsat (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (hχ : (∑ v, if χ v then (1 : ZMod 2) else 0) = 1) : (tseitinCSP G χ).Unsat :=
  unsat_of_nsRefutation (tseitinNSCert G χ hχ (Δ := G.numE) fun v =>
    (Finset.card_le_univ _).trans (by simp)).nsRefutation

/-- **Small span programs over `𝔽₂` for lifted Tseitin.** If every vertex has degree at most `Δ`
and the total charge is odd, then for every gadget there is a monotone span program over `𝔽₂`
separating the lifted Tseitin search problem with at most
`numV * ((Δ + 1) * |X₀| ^ (Δ + 1))` rows. -/
theorem tseitin_f2_upper_bound (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (hχ : (∑ v, if χ v then (1 : ZMod 2) else 0) = 1) {Δ : Nat}
    (hΔ : ∀ v, (incident G v).card ≤ Δ) {X₀ Y₀ : Type} [Fintype X₀] [DecidableEq X₀]
    [Fintype Y₀] (g : X₀ → Y₀ → Bool) (hX : 0 < Fintype.card X₀) :
    ∃ P : MonotoneSpanProgram (ZMod 2) (liftNumVars (tseitinCSP G χ) X₀),
      MSPSeparatesLift (tseitinCSP G χ) g P ∧
        P.size ≤ G.numV * ((Δ + 1) * Fintype.card X₀ ^ (Δ + 1)) := by
  simpa using ns_upper_bound (tseitinCSP G χ) (tseitinNSCert G χ hχ hΔ) g (w := Δ) hΔ hX

/-- **No large algebraic gaps for Tseitin over `𝔽₂`.** Every algebraic gap witness over `𝔽₂` for a
Tseitin problem of maximum degree `Δ` (odd total charge) has `D ≤ 1 + Δ + d`. This is because
Tseitin has a degree-one refutation over `𝔽₂`. -/
theorem tseitin_f2_gap_degree_le (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (hχ : (∑ v, if χ v then (1 : ZMod 2) else 0) = 1) {Δ : Nat}
    (hΔ : ∀ v, (incident G v).card ≤ Δ) {D d M : Nat}
    (W : AlgebraicGapWitness (ZMod 2) (tseitinCSP G χ) D d M) : D ≤ 1 + Δ + d :=
  gap_degree_le_of_nsRefutation (tseitinNSCert G χ hχ hΔ).nsRefutation hΔ W

end Tseitin

/-! ## Section 4: Strongly exponential lower bounds from algebraic gaps -/

section StronglyExp

variable {F : Type} [Field F] {N : Nat} {C : Type} [Fintype C]

/-- **Gap lifting with the three-symbol index gadget.** If `P` over `F` separates
`Search(Φ) ∘ Ind_3^N` and `Φ` has an algebraic gap witness with parameters `(D, d, M)` and at most
`B` bad scope assignments per constraint, then `2 ^ (D - 2 * d) ≤ size P * (B * M)`. -/
theorem gap_lifting_ind3 {Φ : LocalCSP N C} {D d M : Nat} (W : AlgebraicGapWitness F Φ D d M)
    {B : Nat} (hB : ∀ c, (badPatterns Φ c).card ≤ B)
    {P : MonotoneSpanProgram F (liftNumVars Φ (Fin 3))}
    (hP : MSPSeparatesLift Φ (indexGadget 2) P) : 2 ^ (D - 2 * d) ≤ P.size * (B * M) := by
  have h := gap_lifting_of_separates W hB 2 hP
  have h3 : 3 ^ d ≤ 2 ^ (2 * d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) d
  have h' : 2 ^ D ≤ P.size * (B * M) * 2 ^ (2 * d) := by
    calc 2 ^ D ≤ P.size * (B * (M * (2 + 1) ^ d)) := h
      _ = P.size * (B * M) * 3 ^ d := by ring
      _ ≤ P.size * (B * M) * 2 ^ (2 * d) := Nat.mul_le_mul_left _ h3
  by_cases hD : 2 * d ≤ D
  · have hsplit : 2 ^ D = 2 ^ (D - 2 * d) * 2 ^ (2 * d) := by
      rw [← pow_add, Nat.sub_add_cancel hD]
    rw [hsplit] at h'
    exact Nat.le_of_mul_le_mul_right h' (pow_pos (by norm_num) _)
  · rw [show D - 2 * d = 0 by omega, pow_zero]
    rcases Nat.eq_zero_or_pos (P.size * (B * M)) with h0 | h0
    · rw [h0, zero_mul] at h'
      exact absurd h' (Nat.not_le.mpr (pow_pos (by norm_num) _))
    · exact h0

/-- The lifted function with the three-symbol index gadget has at most `|C| * 3 ^ w` input
variables when every scope has size at most `w`. -/
theorem liftNumVars_fin3_le (Φ : LocalCSP N C) {w : Nat} (hw : ∀ c, (Φ.scope c).card ≤ w) :
    liftNumVars Φ (Fin 3) ≤ Fintype.card C * 3 ^ w := by
  rw [liftNumVars_eq]
  calc ∑ c, Fintype.card (Fin 3) ^ (Φ.scope c).card ≤ ∑ _c : C, 3 ^ w :=
        Finset.sum_le_sum fun c _ => by simpa using Nat.pow_le_pow_right (by norm_num) (hw c)
    _ = Fintype.card C * 3 ^ w := by simp

/-- **Strongly exponential lower bound from a linear algebraic gap.** Let `Φ` have width at most `w`,
at most `B` bad scope assignments per constraint, and an algebraic gap witness with parameters
`(D, d, M)`. Every monotone span program over `F` separating `Search(Φ) ∘ Ind_3^N` satisfies
`2 ^ (D - 2 * d) ≤ size * (B * M)`, while the lifted function has `n ≤ |C| * 3 ^ w` variables.
When `D ≥ |C| / κ` for constants `κ, w, d, B, M`, this is a `2 ^ Ω(n)` lower bound. -/
theorem strongly_exponential_of_gap {Φ : LocalCSP N C} {w : Nat}
    (hw : ∀ c, (Φ.scope c).card ≤ w) {D d M : Nat} (W : AlgebraicGapWitness F Φ D d M) {B : Nat}
    (hB : ∀ c, (badPatterns Φ c).card ≤ B) {P : MonotoneSpanProgram F (liftNumVars Φ (Fin 3))}
    (hP : MSPSeparatesLift Φ (indexGadget 2) P) :
    2 ^ (D - 2 * d) ≤ P.size * (B * M) ∧ liftNumVars Φ (Fin 3) ≤ Fintype.card C * 3 ^ w :=
  ⟨gap_lifting_ind3 W hB hP, liftNumVars_fin3_le Φ hw⟩

/-- **Strongly exponential lower bound for monotone formulas.** Under the hypotheses of
`strongly_exponential_of_gap`, if `Φ` is unsatisfiable then every monotone formula computing the
lifted function has at least `2 ^ (D - 2 * d) / (B * M)` variable leaves. -/
theorem strongly_exponential_formula_of_gap {Φ : LocalCSP N C} (hU : Φ.Unsat) {D d M : Nat}
    (W : AlgebraicGapWitness F Φ D d M) {B : Nat} (hB : ∀ c, (badPatterns Φ c).card ≤ B)
    (φ : PNP.MonotoneKWAndRazborovBarrier.MonoFormula (liftNumVars Φ (Fin 3)))
    (hφ : ∀ u, φ.eval u = liftedFn Φ (Fin 3) u) :
    2 ^ (D - 2 * d) ≤ varLeaves φ * (B * M) := by
  obtain ⟨P, hP, hsize⟩ := formula_to_msp F φ
  have hPf : MSPComputes P (liftedFn Φ (Fin 3)) := fun u => (hP u).trans (by rw [hφ u])
  exact (gap_lifting_ind3 W hB (separatesLift_of_computes hU (indexGadget 2) hPf)).trans
    (Nat.mul_le_mul_right _ hsize)

end StronglyExp

/-! ## Section 5: Characteristic contrast and the Nullstellensatz-to-gap step -/

section Contrast

open PNP.DAGResolutionWidthSize (TseitinGraph)

/-- A Tseitin constraint has at most `2 ^ Δ` bad scope assignments when its vertex has degree at
most `Δ`. -/
theorem tseitin_badPatterns_card_le (G : TseitinGraph) (χ : Fin G.numV → Bool) {Δ : Nat}
    (hΔ : ∀ v, (incident G v).card ≤ Δ) (v : Fin G.numV) :
    (badPatterns (tseitinCSP G χ) v).card ≤ 2 ^ Δ := by
  calc (badPatterns (tseitinCSP G χ) v).card ≤ Fintype.card ((tseitinCSP G χ).scope v → Bool) :=
        Finset.card_le_univ _
    _ = 2 ^ (incident G v).card := by simp [tseitinCSP]
    _ ≤ 2 ^ Δ := Nat.pow_le_pow_right (by norm_num) (hΔ v)

/-- **Characteristic contrast for lifted Tseitin.** Let `G` have maximum degree `Δ` and odd total
charge, and suppose a field `F` has an algebraic gap witness for Tseitin with parameters
`(D, d, M)`. Then there is a monotone span program `P₂` over `𝔽₂` that separates the lifted Tseitin
search problem with at most `numV * ((Δ + 1) * 3 ^ (Δ + 1))` rows. Every monotone span program over
`F` computing the same monotone function as `P₂` has size at least `2 ^ (D - 2 * d) / (2 ^ Δ * M)`.

Over `𝔽₂` itself no such witness has `D > 1 + Δ + d` (`tseitin_f2_gap_degree_le`). The witness over
a field of characteristic other than `2` is a hypothesis here. -/
theorem tseitin_characteristic_contrast {F : Type} [Field F] (G : TseitinGraph)
    (χ : Fin G.numV → Bool) (hχ : (∑ v, if χ v then (1 : ZMod 2) else 0) = 1) {Δ : Nat}
    (hΔ : ∀ v, (incident G v).card ≤ Δ) {D d M : Nat}
    (W : AlgebraicGapWitness F (tseitinCSP G χ) D d M) :
    ∃ P₂ : MonotoneSpanProgram (ZMod 2) (liftNumVars (tseitinCSP G χ) (Fin 3)),
      MSPSeparatesLift (tseitinCSP G χ) (indexGadget 2) P₂ ∧
      P₂.size ≤ G.numV * ((Δ + 1) * 3 ^ (Δ + 1)) ∧
      ∀ Q : MonotoneSpanProgram F (liftNumVars (tseitinCSP G χ) (Fin 3)),
        (∀ u, mspAccepts Q u ↔ mspAccepts P₂ u) → 2 ^ (D - 2 * d) ≤ Q.size * (2 ^ Δ * M) := by
  obtain ⟨P₂, hsep, hsize⟩ := tseitin_f2_upper_bound G χ hχ hΔ (indexGadget 2) (by simp)
  refine ⟨P₂, hsep, by simpa using hsize, fun Q hQ => ?_⟩
  have hQsep : MSPSeparatesLift (tseitinCSP G χ) (indexGadget 2) Q :=
    ⟨fun x => (hQ _).mpr (hsep.1 x), fun y h => hsep.2 y ((hQ _).mp h)⟩
  exact gap_lifting_ind3 W (tseitin_badPatterns_card_le G χ hΔ) hQsep

/-- The **Nullstellensatz-to-gap step** with constants `(a, b, M)`, as an explicit hypothesis on a
field `F`. Whenever an unsatisfiable `Φ` has no Nullstellensatz refutation of degree `d` over `F`,
it has an algebraic gap witness of some degree `D ≥ d / a` with restriction degree at most `b` and
at most `M` monomials per restriction. Pitassi and Robere derive gap witnesses of this kind from
Nullstellensatz degree. That derivation is not mechanized here. Its converse direction, up to the
width of `Φ`, is `gap_degree_le_of_nsRefutation`. -/
def NSGapStep (F : Type) [Field F] (a b M : Nat) : Prop :=
  ∀ {N : Nat} {C : Type} [Fintype C] (Φ : LocalCSP N C) (d : Nat), Φ.Unsat →
    ¬ NSRefutation F Φ d → ∃ D, d ≤ a * D ∧ Nonempty (AlgebraicGapWitness F Φ D b M)

/-- **Nullstellensatz degree lower bounds lift to span program lower bounds, given the
Nullstellensatz-to-gap step.** If `F` satisfies `NSGapStep F a b M` and an unsatisfiable `Φ` has
no degree-`d` refutation over `F`, then for some `D ≥ d / a`, every program over `F` separating
`Search(Φ) ∘ Ind_3^N` has size at least `2 ^ (D - 2 * b) / (B * M)`. -/
theorem msp_lb_of_ns_degree {F : Type} [Field F] {a b M : Nat} (hstep : NSGapStep F a b M)
    {N : Nat} {C : Type} [Fintype C] {Φ : LocalCSP N C} (hU : Φ.Unsat) {d : Nat}
    (hNS : ¬ NSRefutation F Φ d) {B : Nat} (hB : ∀ c, (badPatterns Φ c).card ≤ B) :
    ∃ D, d ≤ a * D ∧ ∀ P : MonotoneSpanProgram F (liftNumVars Φ (Fin 3)),
      MSPSeparatesLift Φ (indexGadget 2) P → 2 ^ (D - 2 * b) ≤ P.size * (B * M) := by
  obtain ⟨D, hD, ⟨W⟩⟩ := hstep Φ d hU hNS
  exact ⟨D, hD, fun P hP => gap_lifting_ind3 W hB hP⟩

end Contrast

/-! ## Section 6: A counting lower bound over every finite field -/

section Counting

variable {F : Type} [Field F] {n : Nat}

/-- Acceptance of a monotone span program as a vector identity. -/
theorem mspAccepts_iff_vec (P : MonotoneSpanProgram F n) (u : Assignment n) :
    mspAccepts P u ↔ ∃ c : Fin P.rows → F, (∀ i, u (P.label i) = false → c i = 0) ∧
      ∑ i, c i • P.mat i = P.target := by
  constructor
  · rintro ⟨c, hsupp, hsum⟩
    refine ⟨c, hsupp, funext fun k => ?_⟩
    rw [← hsum k, Finset.sum_apply]
    rfl
  · rintro ⟨c, hsupp, hsum⟩
    refine ⟨c, hsupp, fun k => ?_⟩
    rw [← hsum, Finset.sum_apply]
    rfl

/-- **Column reduction.** Every monotone span program is equivalent to one with the same rows and
at most `rows + 1` columns: express the rows and the target in a basis of their span. -/
theorem exists_msp_cols_le (P : MonotoneSpanProgram F n) :
    ∃ Q : MonotoneSpanProgram F n, Q.rows = P.rows ∧ Q.cols ≤ P.rows + 1 ∧
      ∀ u, mspAccepts Q u ↔ mspAccepts P u := by
  classical
  let vecs : Option (Fin P.rows) → (Fin P.cols → F) := fun o => o.elim P.target P.mat
  let W := Submodule.span F (Set.range vecs)
  let e := (Module.finBasis F W).equivFun
  let rowW : Fin P.rows → W := fun i => ⟨P.mat i, Submodule.subset_span ⟨some i, rfl⟩⟩
  let tW : W := ⟨P.target, Submodule.subset_span ⟨none, rfl⟩⟩
  have hk : Module.finrank F W ≤ P.rows + 1 := by
    have := finrank_range_le_card (R := F) vecs
    simpa [Set.finrank] using this
  let Q : MonotoneSpanProgram F n :=
    { rows := P.rows
      cols := Module.finrank F W
      label := P.label
      mat := fun i => e (rowW i)
      target := e tW }
  refine ⟨Q, rfl, hk, fun u => ?_⟩
  rw [mspAccepts_iff_vec, mspAccepts_iff_vec]
  refine exists_congr fun c => and_congr Iff.rfl ?_
  show ∑ i, c i • e (rowW i) = e tW ↔ ∑ i, c i • P.mat i = P.target
  constructor
  · intro h
    have h' : ∑ i, c i • rowW i = tW := e.injective (by simpa [map_sum] using h)
    have := congrArg Subtype.val h'
    simpa [rowW, tW] using this
  · intro h
    have h' : ∑ i, c i • rowW i = tW := Subtype.ext (by simpa [rowW, tW] using h)
    rw [← h', map_sum]
    simp

/-- The parameters of a span program with exactly `s` rows and `s + 1` columns. -/
abbrev MSPParams (F : Type) (n s : Nat) : Type :=
  (Fin s → Fin n) × (Fin s → Fin (s + 1) → F) × (Fin (s + 1) → F)

/-- The span program described by a parameter triple. -/
def MSPParams.toMSP {s : Nat} (p : MSPParams F n s) : MonotoneSpanProgram F n where
  rows := s
  cols := s + 1
  label := p.1
  mat := p.2.1
  target := p.2.2

/-- **Padding.** If `0 < n`, every program with at most `s` rows is equivalent to the program of
some parameter triple with exactly `s` rows and `s + 1` columns. -/
theorem exists_params_of_size_le (hn : 0 < n) (P : MonotoneSpanProgram F n) {s : Nat}
    (hs : P.size ≤ s) : ∃ p : MSPParams F n s, ∀ u, mspAccepts p.toMSP u ↔ mspAccepts P u := by
  classical
  obtain ⟨Q, hQr, hQc, hQ⟩ := exists_msp_cols_le P
  have hrs : Q.rows ≤ s := hQr ▸ hs
  have hcs : Q.cols ≤ s + 1 := hQc.trans (Nat.add_le_add_right hs 1)
  let ri : Fin Q.rows → Fin s := Fin.castLE hrs
  let ci : Fin Q.cols → Fin (s + 1) := Fin.castLE hcs
  let p : MSPParams F n s :=
    (fun i => if h : i.1 < Q.rows then Q.label ⟨i.1, h⟩ else ⟨0, hn⟩,
     fun i j => if h : i.1 < Q.rows then (if h' : j.1 < Q.cols then Q.mat ⟨i.1, h⟩ ⟨j.1, h'⟩
       else 0) else 0,
     fun j => if h' : j.1 < Q.cols then Q.target ⟨j.1, h'⟩ else 0)
  refine ⟨p, fun u => ?_⟩
  rw [← hQ u]
  have hsum : ∀ (c : Fin s → F) (j : Fin (s + 1)) (hj : j.1 < Q.cols),
      (∑ i, c i * p.2.1 i j) = ∑ i : Fin Q.rows, c (ri i) * Q.mat i ⟨j.1, hj⟩ := by
    intro c j hj
    refine (Fintype.sum_of_injective ri (Fin.castLE_injective hrs) _ _ ?_ ?_).symm
    · intro i hi
      have hi' : ¬ i.1 < Q.rows := fun h => hi ⟨⟨i.1, h⟩, rfl⟩
      simp [p, hi']
    · intro i
      simp [p, ri, hj]
  constructor
  · rintro ⟨c, hsupp, hspan⟩
    refine ⟨fun i => c (ri i), fun i hi => hsupp (ri i) ?_, fun k => ?_⟩
    · simpa [MSPParams.toMSP, p, ri] using hi
    · have h1 : (∑ i : Fin s, c i * p.2.1 i (ci k)) = p.2.2 (ci k) := hspan (ci k)
      rw [hsum c (ci k) (by simp [ci])] at h1
      simpa [p, ci] using h1
  · rintro ⟨c, hsupp, hspan⟩
    refine ⟨fun i => if h : i.1 < Q.rows then c ⟨i.1, h⟩ else 0, fun i hi => ?_, fun j => ?_⟩
    · by_cases h : i.1 < Q.rows
      · simp only [h, dite_true]
        exact hsupp _ (by simpa [MSPParams.toMSP, p, h] using hi)
      · simp [h]
    · show (∑ i : Fin s, (if h : i.1 < Q.rows then c ⟨i.1, h⟩ else 0) * p.2.1 i j) = p.2.2 j
      by_cases hj : j.1 < Q.cols
      · rw [hsum _ j hj]
        simpa [ri, p, hj] using hspan ⟨j.1, hj⟩
      · refine (Finset.sum_eq_zero fun i _ => ?_).trans (by simp [p, hj])
        simp [p, hj]

/-- The monotone function generated by a family `𝒜` of variable sets: it accepts `u` when `u`
sets every variable of some member of `𝒜` to `true`. -/
def generatedFn (𝒜 : Finset (Finset (Fin n))) (u : Assignment n) : Bool :=
  decide (∃ A ∈ 𝒜, ∀ i ∈ A, u i = true)

/-- Generated functions are monotone. -/
theorem generatedFn_isMonotone (𝒜 : Finset (Finset (Fin n))) : IsMonotoneFn (generatedFn 𝒜) := by
  intro x y hle hx
  simp only [generatedFn, decide_eq_true_eq] at hx ⊢
  obtain ⟨A, hA, hAx⟩ := hx
  exact ⟨A, hA, fun i hi => hle i (hAx i hi)⟩

/-- On families inside one layer of the Boolean lattice, `generatedFn` is injective: the indicator
input of a member of the layer is accepted exactly when it belongs to the family. -/
theorem generatedFn_injOn_layer (m : Nat) :
    Set.InjOn (generatedFn (n := n))
      ((Finset.univ : Finset (Fin n)).powersetCard m).powerset := by
  intro 𝒜 h𝒜 𝒜' h𝒜' heq
  have key : ∀ (ℬ : Finset (Finset (Fin n))),
      ℬ ⊆ (Finset.univ : Finset (Fin n)).powersetCard m →
      ∀ B ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        generatedFn ℬ (fun i => decide (i ∈ B)) = true ↔ B ∈ ℬ := by
    intro ℬ hℬ B hB
    simp only [generatedFn, decide_eq_true_eq]
    constructor
    · rintro ⟨A, hA, hAB⟩
      have hsub : A ⊆ B := fun i hi => by simpa using hAB i hi
      have hcardA := (Finset.mem_powersetCard.mp (hℬ hA)).2
      have hcardB := (Finset.mem_powersetCard.mp hB).2
      rwa [Finset.eq_of_subset_of_card_le hsub (by omega)] at hA
    · intro hB'
      exact ⟨B, hB', fun i hi => by simpa using hi⟩
  have h1 : 𝒜 ⊆ _ := Finset.mem_powerset.mp h𝒜
  have h2 : 𝒜' ⊆ _ := Finset.mem_powerset.mp h𝒜'
  ext B
  constructor
  · intro hB
    have hBL := h1 hB
    exact (key 𝒜' h2 B hBL).mp (heq ▸ (key 𝒜 h1 B hBL).mpr hB)
  · intro hB
    have hBL := h2 hB
    exact (key 𝒜 h1 B hBL).mp (heq.symm ▸ (key 𝒜' h2 B hBL).mpr hB)

/-- The central binomial coefficient is at least `2 ^ n / (n + 1)`. -/
theorem two_pow_div_le_choose_middle (n : Nat) : 2 ^ n / (n + 1) ≤ n.choose (n / 2) := by
  apply Nat.div_le_of_le_mul
  calc 2 ^ n = ∑ k ∈ Finset.range (n + 1), n.choose k := (Nat.sum_range_choose n).symm
    _ ≤ ∑ _k ∈ Finset.range (n + 1), n.choose (n / 2) :=
        Finset.sum_le_sum fun k _ => Nat.choose_le_middle k n
    _ = (n + 1) * n.choose (n / 2) := by simp

/-- **Counting lower bound for monotone span programs over a finite field.** If
`n ^ s * (|F| ^ (s + 1)) ^ s * |F| ^ (s + 1) < 2 ^ C(n, ⌊n / 2⌋)`, then some monotone function on
`n` inputs has no monotone span program over `F` with at most `s` rows. The generated functions of
the families inside the middle layer are pairwise distinct. A program with at most `s` rows is
determined, up to equivalence, by a parameter triple, and there are too few triples. -/
theorem exists_monotone_msp_size_gt [Fintype F] (hn : 0 < n) {s : Nat}
    (hcount : n ^ s * (Fintype.card F ^ (s + 1)) ^ s * Fintype.card F ^ (s + 1) <
      2 ^ n.choose (n / 2)) :
    ∃ f : Assignment n → Bool, IsMonotoneFn f ∧
      ∀ P : MonotoneSpanProgram F n, MSPComputes P f → s < P.size := by
  classical
  by_contra hcon
  push Not at hcon
  let L := (Finset.univ : Finset (Fin n)).powersetCard (n / 2)
  let paramFn : MSPParams F n s → (Assignment n → Bool) :=
    fun p u => @decide (mspAccepts p.toMSP u) (Classical.propDecidable _)
  have hmaps : Set.MapsTo (generatedFn (n := n)) (L.powerset : Set (Finset (Finset (Fin n))))
      ((Finset.univ : Finset (MSPParams F n s)).image paramFn : Set (Assignment n → Bool)) := by
    intro 𝒜 _
    obtain ⟨P, hP, hsize⟩ := hcon (generatedFn 𝒜) (generatedFn_isMonotone 𝒜)
    obtain ⟨p, hp⟩ := exists_params_of_size_le hn P hsize
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    refine ⟨p, funext fun u => ?_⟩
    have := (hp u).trans (hP u)
    simp only [paramFn]
    by_cases h : generatedFn 𝒜 u = true
    · rw [h]
      exact decide_eq_true (this.mpr h)
    · rw [Bool.not_eq_true] at h
      rw [h]
      exact decide_eq_false fun h' => by simp_all
  have hle := Finset.card_le_card_of_injOn _ hmaps (generatedFn_injOn_layer (n / 2))
  have himg := Finset.card_image_le (s := (Finset.univ : Finset (MSPParams F n s))) (f := paramFn)
  rw [Finset.card_powerset] at hle
  rw [Finset.card_univ] at himg
  have hL : L.card = n.choose (n / 2) := by simp [L]
  rw [hL] at hle
  have hcardP : Fintype.card (MSPParams F n s) =
      n ^ s * (Fintype.card F ^ (s + 1)) ^ s * Fintype.card F ^ (s + 1) := by
    simp [MSPParams, Fintype.card_prod, mul_assoc]
  omega

/-- **Strongly exponential counting bound.** Let `|F| ≤ 2 ^ ℓ`. If
`n * s + ℓ * (s + 1) ^ 2 < 2 ^ n / (n + 1)`, then some monotone function on `n` inputs has no
monotone span program over `F` with at most `s` rows. Any `s ≤ 2 ^ (n / 2) / (2 * (n + 1) * ℓ)`
with `ℓ ≥ 1` and `n` large qualifies, so most monotone functions need `2 ^ Ω(n)` rows. The
witness function is not explicit. -/
theorem exists_monotone_msp_size_gt_of_le [Fintype F] (hn : 0 < n) {s ℓ : Nat}
    (hF : Fintype.card F ≤ 2 ^ ℓ) (hs : n * s + ℓ * (s + 1) ^ 2 < 2 ^ n / (n + 1)) :
    ∃ f : Assignment n → Bool, IsMonotoneFn f ∧
      ∀ P : MonotoneSpanProgram F n, MSPComputes P f → s < P.size := by
  refine exists_monotone_msp_size_gt hn ?_
  have hn2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  calc n ^ s * (Fintype.card F ^ (s + 1)) ^ s * Fintype.card F ^ (s + 1)
      = n ^ s * Fintype.card F ^ ((s + 1) ^ 2) := by ring
    _ ≤ (2 ^ n) ^ s * (2 ^ ℓ) ^ ((s + 1) ^ 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hn2 s) (Nat.pow_le_pow_left hF _)
    _ = 2 ^ (n * s + ℓ * (s + 1) ^ 2) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ < 2 ^ n.choose (n / 2) :=
        Nat.pow_lt_pow_right (by norm_num) (hs.trans_le (two_pow_div_le_choose_middle n))

end Counting

end PNP.PitassiRobereStronglyExpMonoLB

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GUV09ParvareshVardyCodeCore
import PNP.NisanZuckermanExtractorCore

/-!
# Explicit GUV Unbalanced Vertex Expanders & Lossless Condensers (`GUV09UnbalancedExpanderCore`)

This module builds the unbalanced bipartite vertex-expansion and lossless-condenser layers of
Venkatesan Guruswami, Christopher Umans, and Salil Vadhan, *"Unbalanced Expanders and Randomness
Extractors from Parvaresh–Vardy Codes"*, *J. ACM* 56(4):Article 20 (2009),
`doi:10.1145/1538902.1538904` (preliminary *CCC 2007*, `doi:10.1109/ccc.2007.38`):

1. **Unbalanced Bipartite Vertex Expansion (GUV Theorem 3.3, `Section 1`):**
   - Defines `neighborSet`, `IsNatVertexExpander`, and `IsVertexExpander` for any bipartite
     neighbor map `Γ : L → D → R`.
   - Proves the exact closed-form GUV expansion theorem (`guv09_pv_isNatVertexExpander`): for every
     left subset `S` of size `≤ h ^ m`,
     `(q - (n - 1) * (h - 1) * m) * |S| ≤ |Γ_PV(S)|`,
     together with the `(1 - ε) * D` rational form (`guv09_pv_isVertexExpander_of_eps`) and
     non-vacuous finite-field instantiations over `ZMod p`, `GaloisField p r`, and concrete
     `ZMod 3` with `E = X ^ 2 + 1`.
2. **Excess-Mass Redistribution & Flat-Source Condensing (`Section 2`):**
   - For any output distribution `Y : Dist R` and threshold `τ > 0` with `1 ≤ τ * |R|`, constructs
     an explicit distribution `Z : Dist R` with `HasMaxProb Z τ` and
     `tvDist Y Z = excessMass Y τ` (`exists_close_hasMaxProb_of_excessMass`).
   - Proves the exact flat-source excess-mass identity
     `excessMass (condenseOutput Γ (unifOn S hS)) (1 / (|S| * |D|)) = 1 - |Γ(S)| / (|S| * |D|)`
     (`excessMass_condenseOutput_unifOn`).
3. **Convex Decomposition of `K`-Sources into Flat `K`-Sources (`Section 3`):**
   - Proves by greedy strong induction on the count of strictly interior probabilities that every
     distribution `X : Dist L` with `HasMaxProb X (1 / K)` is an exact finite convex combination
     of uniform distributions on `K`-element subsets (`exists_flat_source_decomp`).
   - Lifts the flat-source excess-mass bound to arbitrary `K`-sources by convexity of
     `t ↦ max (t - τ) 0` (`excessMass_condenseOutput_le_of_expander`).
4. **Expander–Condenser Equivalence (GUV Theorem 2.5) & Explicit PV Condenser (`Section 4`):**
   - Proves `expander_to_lossless_condenser` (every `(K, (1 - ε) * |D|)`-vertex expander is an
     exact zero-entropy-loss `(K, K * |D|, ε)`-condenser for ALL `K`-sources), the converse
     `lossless_condenser_to_expander`, the flat-source equivalence
     `guv09_expander_iff_flat_lossless_condenser`, and the explicit Parvaresh–Vardy lossless
     condenser `guv09_pv_lossless_condenser`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GUV09UnbalancedExpanderCore

open scoped BigOperators
open PNP.GUV09ParvareshVardyCodeCore
open PNP.NisanZuckermanExtractorCore

/-! ## Section 1: Bipartite Vertex Expansion & Explicit GUV Unbalanced Expander -/

section VertexExpansion

/-- Right-side neighborhood `Γ(S) = { Γ x d | x ∈ S, d ∈ D }` of a left subset `S : Finset L`. -/
def neighborSet {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (S : Finset L) : Finset R :=
  S.biUnion fun x => Finset.univ.image (Γ x)

/-- Membership characterization of `neighborSet Γ S`. -/
theorem mem_neighborSet_iff {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (S : Finset L) (r : R) :
    r ∈ neighborSet Γ S ↔ ∃ x ∈ S, ∃ d : D, Γ x d = r := by
  unfold neighborSet
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]

/-- Every neighbor `Γ x d` of `x ∈ S` belongs to `neighborSet Γ S`. -/
theorem mem_neighborSet_of_mem {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) {S : Finset L} {x : L} (hx : x ∈ S) (d : D) :
    Γ x d ∈ neighborSet Γ S :=
  (mem_neighborSet_iff Γ S (Γ x d)).mpr ⟨x, hx, d, rfl⟩

/-- Integer-parameter bipartite `(K, A)`-vertex expansion: every left subset `S` of size `≤ K`
has at least `A * |S|` distinct right neighbors. -/
def IsNatVertexExpander {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (K A : Nat) : Prop :=
  ∀ S : Finset L, S.card ≤ K → A * S.card ≤ (neighborSet Γ S).card

/-- Rational-parameter bipartite `(K, A)`-vertex expansion: every left subset `S` of size `≤ K`
has `|Γ(S)| ≥ A * |S|`. -/
def IsVertexExpander {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (K : Nat) (A : ℚ) : Prop :=
  ∀ S : Finset L, S.card ≤ K → A * (S.card : ℚ) ≤ ((neighborSet Γ S).card : ℚ)

/-- Monotonicity of `IsVertexExpander` in the expansion factor `A`. -/
theorem IsVertexExpander.mono_factor {L D R : Type} [Fintype D] [DecidableEq R]
    {Γ : L → D → R} {K : Nat} {A₁ A₂ : ℚ}
    (h : IsVertexExpander Γ K A₁) (hle : A₂ ≤ A₁) :
    IsVertexExpander Γ K A₂ := by
  intro S hS
  exact le_trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) (h S hS)

/-- Monotonicity of `IsVertexExpander` in the subset-size threshold `K`. -/
theorem IsVertexExpander.mono_K {L D R : Type} [Fintype D] [DecidableEq R]
    {Γ : L → D → R} {K₁ K₂ : Nat} {A : ℚ}
    (h : IsVertexExpander Γ K₁ A) (hle : K₂ ≤ K₁) :
    IsVertexExpander Γ K₂ A :=
  fun S hS => h S (le_trans hS hle)

/-- **Explicit GUV Unbalanced Vertex Expander (Exact Closed-Form Bound, Theorem 3.3):**
For any finite field `F`, irreducible polynomial `E : Polynomial F` of degree `n = E.natDegree`,
`1 ≤ h`, and `m : Nat` with `(n - 1) * (h - 1) * m < |F|`, the Parvaresh–Vardy graph
`Γ_PV = pvNeighbor E h m` is a `(h ^ m, |F| - (n - 1) * (h - 1) * m)`-vertex expander:
every left subset `S` with `|S| ≤ h ^ m` has
`|Γ_PV(S)| ≥ (|F| - (n - 1) * (h - 1) * m) * |S|`. -/
theorem guv09_pv_isNatVertexExpander {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {E : Polynomial F} (hE : Irreducible E) {h m : Nat} (hh : 1 ≤ h)
    (hq : (E.natDegree - 1) * (h - 1) * m < Fintype.card F) :
    IsNatVertexExpander (pvNeighbor (n := E.natDegree) E h m) (h ^ m)
      (Fintype.card F - (E.natDegree - 1) * (h - 1) * m) := by
  intro S hS
  by_cases hS0 : S.card = 0
  · simp [hS0]
  · let dY : Nat := Fintype.card F - (E.natDegree - 1) * (h - 1) * m
    have hdY : 1 ≤ dY := by omega
    have hq' : dY + (E.natDegree - 1) * (h - 1) * m ≤ Fintype.card F := by omega
    by_contra hlt
    push Not at hlt
    have hT : (neighborSet (pvNeighbor (n := E.natDegree) E h m) S).card < S.card * dY := by
      have hlt' : (neighborSet (pvNeighbor (n := E.natDegree) E h m) S).card < dY * S.card := hlt
      simpa only [mul_comm dY S.card] using hlt'
    have hlist := guv09_pv_full_neighborhood_list_size_lt hE hh hdY hS hq'
      (neighborSet (pvNeighbor (n := E.natDegree) E h m) S) hT
    have hsub : S ⊆ Finset.univ.filter fun f : MsgPoly F E.natDegree =>
        ∀ y : F, pvNeighbor E h m f y ∈ neighborSet (pvNeighbor (n := E.natDegree) E h m) S := by
      intro f hf
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ f, fun y => mem_neighborSet_of_mem (pvNeighbor (n := E.natDegree) E h m) hf y⟩
    have hle : S.card ≤ (Finset.univ.filter fun f : MsgPoly F E.natDegree =>
        ∀ y : F, pvNeighbor E h m f y ∈ neighborSet (pvNeighbor (n := E.natDegree) E h m) S).card :=
      Finset.card_le_card hsub
    omega

/-- **Exact Rational GUV Expansion Form:**
`|Γ_PV(S)| ≥ (1 - ((n - 1) * (h - 1) * m) / q) * q * |S|` for every `|S| ≤ h ^ m`. -/
theorem guv09_pv_isVertexExpander_exact {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {E : Polynomial F} (hE : Irreducible E) {h m : Nat} (hh : 1 ≤ h)
    (hq : (E.natDegree - 1) * (h - 1) * m < Fintype.card F) :
    IsVertexExpander (pvNeighbor (n := E.natDegree) E h m) (h ^ m)
      ((1 - (((E.natDegree - 1) * (h - 1) * m : Nat) : ℚ) / (Fintype.card F : ℚ)) *
        (Fintype.card F : ℚ)) := by
  intro S hS
  have hnat := guv09_pv_isNatVertexExpander hE hh hq S hS
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcast : (((Fintype.card F - (E.natDegree - 1) * (h - 1) * m) * S.card : Nat) : ℚ) ≤
      ((neighborSet (pvNeighbor (n := E.natDegree) E h m) S).card : ℚ) := by
    exact_mod_cast hnat
  have hsub : ((Fintype.card F - (E.natDegree - 1) * (h - 1) * m : Nat) : ℚ) =
      (Fintype.card F : ℚ) - (((E.natDegree - 1) * (h - 1) * m : Nat) : ℚ) := by
    rw [Nat.cast_sub (le_of_lt hq)]
  have hfactor :
      (1 - (((E.natDegree - 1) * (h - 1) * m : Nat) : ℚ) / (Fintype.card F : ℚ)) *
          (Fintype.card F : ℚ) =
        (Fintype.card F : ℚ) - (((E.natDegree - 1) * (h - 1) * m : Nat) : ℚ) := by
    field_simp [hq0]
  rw [hfactor]
  push_cast at hcast
  rw [hsub] at hcast
  exact hcast

/-- **`(1 - ε) * D` GUV Vertex Expansion Theorem:**
Whenever `((n - 1) * (h - 1) * m : ℚ) ≤ ε * q` with `ε < 1` (or even `ε ≤ 1`), `pvNeighbor E h m`
is a `(h ^ m, (1 - ε) * q)`-vertex expander. -/
theorem guv09_pv_isVertexExpander_of_eps {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {E : Polynomial F} (hE : Irreducible E) {h m : Nat} (hh : 1 ≤ h)
    {ε : ℚ} (hε_bound : (((E.natDegree - 1) * (h - 1) * m : Nat) : ℚ) ≤ ε * (Fintype.card F : ℚ)) :
    IsVertexExpander (pvNeighbor (n := E.natDegree) E h m) (h ^ m) ((1 - ε) * (Fintype.card F : ℚ)) := by
  by_cases hlt : (E.natDegree - 1) * (h - 1) * m < Fintype.card F
  · refine (guv09_pv_isVertexExpander_exact hE hh hlt).mono_factor ?_
    have hq_pos : (0 : ℚ) < (Fintype.card F : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have hdiv : (((E.natDegree - 1) * (h - 1) * m : Nat) : ℚ) / (Fintype.card F : ℚ) ≤ ε :=
      (div_le_iff₀ hq_pos).mpr hε_bound
    nlinarith
  · intro S _
    have hge : (Fintype.card F : ℚ) ≤ (((E.natDegree - 1) * (h - 1) * m : Nat) : ℚ) := by
      exact_mod_cast (not_lt.mp hlt)
    have hq_pos : (0 : ℚ) < (Fintype.card F : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1 : (1 : ℚ) ≤ ε := by nlinarith
    have hnonpos : (1 - ε) * (Fintype.card F : ℚ) * (S.card : ℚ) ≤ 0 := by
      have hSc : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
      have h1e : 1 - ε ≤ 0 := by linarith
      have hmul : (1 - ε) * (Fintype.card F : ℚ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1e (le_of_lt hq_pos)
      exact mul_nonpos_of_nonpos_of_nonneg hmul hSc
    exact le_trans hnonpos (Nat.cast_nonneg _)

/-- Corollary with the coarser paper bound `q ≥ n * h * m / ε` (`(n * h * m : ℚ) ≤ ε * q`). -/
theorem guv09_pv_isVertexExpander_of_nhm {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {E : Polynomial F} (hE : Irreducible E) {h m : Nat} (hh : 1 ≤ h)
    {ε : ℚ} (hnhm : ((E.natDegree * h * m : Nat) : ℚ) ≤ ε * (Fintype.card F : ℚ)) :
    IsVertexExpander (pvNeighbor (n := E.natDegree) E h m) (h ^ m) ((1 - ε) * (Fintype.card F : ℚ)) := by
  refine guv09_pv_isVertexExpander_of_eps hE hh (le_trans ?_ hnhm)
  have hle : (E.natDegree - 1) * (h - 1) * m ≤ E.natDegree * h * m :=
    Nat.mul_le_mul_right m (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  exact_mod_cast hle

/-- **Non-Vacuous Prime-Field Expander Instantiation (`ZMod p`):**
For every prime `p`, `n ≥ 1`, `h ≥ 1`, and `m` with `(n - 1) * (h - 1) * m < p`, there exists an
irreducible `E : Polynomial (ZMod p)` of degree `n` whose Parvaresh–Vardy graph is an explicit
`(h ^ m, p - (n - 1) * (h - 1) * m)`-vertex expander. -/
theorem guv09_pv_expander_exists_zmod (p : Nat) [Fact p.Prime] {n h m : Nat}
    (hn : 1 ≤ n) (hh : 1 ≤ h) (hp : (n - 1) * (h - 1) * m < p) :
    ∃ E : Polynomial (ZMod p), Irreducible E ∧ E.natDegree = n ∧
      IsNatVertexExpander (pvNeighbor (n := E.natDegree) E h m) (h ^ m) (p - (n - 1) * (h - 1) * m) := by
  obtain ⟨E, hE, hdeg⟩ := exists_irreducible_zmod p n hn
  refine ⟨E, hE, hdeg, ?_⟩
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hq : (E.natDegree - 1) * (h - 1) * m < Fintype.card (ZMod p) := by
    rw [hdeg, hcard]; exact hp
  have hexp := guv09_pv_isNatVertexExpander hE hh hq
  have hA : Fintype.card (ZMod p) - (E.natDegree - 1) * (h - 1) * m =
      p - (n - 1) * (h - 1) * m := by
    rw [hdeg, hcard]
  rwa [hA] at hexp

/-- **Non-Vacuous Prime-Power Field Expander Instantiation (`GaloisField p r`):**
For every prime `p`, `r ≥ 1`, `n ≥ 1`, `h ≥ 1`, `m` with `(n - 1) * (h - 1) * m < p ^ r`, there
exists an irreducible `E : Polynomial (GaloisField p r)` of degree `n` whose Parvaresh–Vardy graph
is a `(h ^ m, p ^ r - (n - 1) * (h - 1) * m)`-vertex expander. -/
theorem guv09_pv_expander_exists_galoisField (p r : Nat) [Fact p.Prime]
    [Fintype (GaloisField p r)] [DecidableEq (GaloisField p r)] {n h m : Nat}
    (hr : 1 ≤ r) (hn : 1 ≤ n) (hh : 1 ≤ h) (hp : (n - 1) * (h - 1) * m < p ^ r) :
    ∃ E : Polynomial (GaloisField p r), Irreducible E ∧ E.natDegree = n ∧
      IsNatVertexExpander (pvNeighbor (n := E.natDegree) E h m) (h ^ m) (p ^ r - (n - 1) * (h - 1) * m) := by
  obtain ⟨E, hE, hdeg⟩ := exists_irreducible_galoisField p r n hr hn
  refine ⟨E, hE, hdeg, ?_⟩
  have hcard : Fintype.card (GaloisField p r) = p ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r (by omega)
  have hq : (E.natDegree - 1) * (h - 1) * m < Fintype.card (GaloisField p r) := by
    rw [hdeg, hcard]; exact hp
  have hexp := guv09_pv_isNatVertexExpander hE hh hq
  have hA : Fintype.card (GaloisField p r) - (E.natDegree - 1) * (h - 1) * m =
      p ^ r - (n - 1) * (h - 1) * m := by
    rw [hdeg, hcard]
  rwa [hA] at hexp

/-- Concrete finite-field non-vacuity witness over `ZMod 3` with `E = X ^ 2 + 1`, `h = 2`, `m = 2`:
`pvNeighbor (X ^ 2 + 1) 2 2` is an explicit `(4, 1)`-vertex expander on `3 ^ 2 = 9` left vertices
and `3 ^ 3 = 27` right vertices. -/
theorem guv09_pv_expander_concrete_zmod3 :
    IsNatVertexExpander
      (pvNeighbor (n := (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)).natDegree)
        (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)) 2 2) 4 1 := by
  obtain ⟨hE, hdeg⟩ := irreducible_X_sq_add_one_zmod3
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hexp := guv09_pv_isNatVertexExpander hE (h := 2) (m := 2) (by omega) (by rw [hdeg, hcard]; omega)
  simpa [hdeg, hcard] using hexp

end VertexExpansion

/-! ## Section 2: Excess-Mass Redistribution & Flat-Source Lossless Condensing -/

section ExcessMassAndFlatSources

/-- Uniform probability distribution `unifOn S hS` supported on a nonempty finite set `S`. -/
def unifOn {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (hS : S.Nonempty) : Dist α where
  p x := if x ∈ S then (S.card : ℚ)⁻¹ else 0
  nonneg x := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_one := by
    have hpos : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
    simp [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hpos]

/-- Point mass of `unifOn S hS`. -/
@[simp] theorem unifOn_apply {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (x : α) :
    (unifOn S hS).p x = if x ∈ S then (S.card : ℚ)⁻¹ else 0 := rfl

/-- `unifOn S hS` has max-probability `1 / S.card`. -/
theorem unifOn_hasMaxProb {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) :
    HasMaxProb (unifOn S hS) ((1 : ℚ) / (S.card : ℚ)) := by
  intro x
  rw [unifOn_apply, one_div]
  split_ifs
  · exact le_rfl
  · positivity

/-- Output distribution `Γ(X, U_D)` of a bipartite condenser/expander `Γ : L → D → R` on input
distribution `X : Dist L` and uniform independent seed `U_D`. -/
def condenseOutput {L D R : Type} [Fintype L] [Fintype D] [Fintype R]
    [Nonempty D] [DecidableEq R] (Γ : L → D → R) (X : Dist L) : Dist R :=
  mapDist (fun p : L × D => Γ p.1 p.2) (prodDist X (unifDist D))

/-- Explicit formula for `(condenseOutput Γ X).p r`. -/
theorem condenseOutput_apply {L D R : Type} [Fintype L] [Fintype D] [Fintype R]
    [Nonempty D] [DecidableEq R] (Γ : L → D → R) (X : Dist L) (r : R) :
    (condenseOutput Γ X).p r =
      ∑ x : L, ∑ d : D, if Γ x d = r then X.p x * (Fintype.card D : ℚ)⁻¹ else 0 := by
  unfold condenseOutput mapDist prodDist unifDist
  dsimp only
  rw [Fintype.sum_prod_type]

/-- Total probability mass exceeding threshold `τ` under `Y : Dist R`:
`excessMass Y τ = ∑ r : R, max (Y.p r - τ) 0`. -/
def excessMass {R : Type} [Fintype R] (Y : Dist R) (τ : ℚ) : ℚ :=
  ∑ r : R, max (Y.p r - τ) 0

/-- `excessMass Y τ` is nonnegative. -/
theorem excessMass_nonneg {R : Type} [Fintype R] (Y : Dist R) (τ : ℚ) :
    0 ≤ excessMass Y τ :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- Pointwise decomposition `min a τ + max (a - τ) 0 = a`. -/
private theorem min_add_max_sub (a τ : ℚ) : min a τ + max (a - τ) 0 = a := by
  rcases le_total a τ with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : a - τ ≤ 0), add_zero]
  · rw [min_eq_right h, max_eq_left (by linarith : 0 ≤ a - τ)]
    ring

/-- **Excess-Mass Redistribution Lemma:**
For any distribution `Y : Dist R` and threshold `τ > 0` satisfying `1 ≤ τ * |R|` (so the uniform
distribution on `R` has max-probability `≤ τ`), there exists a distribution `Z : Dist R` with
`HasMaxProb Z τ` and `tvDist Y Z = excessMass Y τ`. -/
theorem exists_close_hasMaxProb_of_excessMass {R : Type} [Fintype R] (Y : Dist R)
    {τ : ℚ} (hτ : 0 < τ) (hcap : 1 ≤ τ * (Fintype.card R : ℚ)) :
    ∃ Z : Dist R, HasMaxProb Z τ ∧ tvDist Y Z = excessMass Y τ := by
  let Δ : ℚ := excessMass Y τ
  have hΔ_nonneg : 0 ≤ Δ := excessMass_nonneg Y τ
  by_cases hΔ0 : Δ = 0
  · refine ⟨Y, ?_, ?_⟩
    · intro r
      have hterm0 : max (Y.p r - τ) 0 = 0 := by
        have hle : max (Y.p r - τ) 0 ≤ Δ :=
          Finset.single_le_sum (f := fun x : R => max (Y.p x - τ) 0)
            (fun x _ => le_max_right _ _) (Finset.mem_univ r)
        have hge : 0 ≤ max (Y.p r - τ) 0 := le_max_right _ _
        linarith
      have hsub : Y.p r - τ ≤ 0 := by
        have := le_max_left (Y.p r - τ) 0
        linarith
      linarith
    · change tvDist Y Y = Δ
      rw [hΔ0, (tvDist_eq_zero_iff Y Y).mpr rfl]
  · have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nonneg (Ne.symm hΔ0)
    have hmin_sum : ∑ r : R, min (Y.p r) τ = 1 - Δ := by
      have hsum : (∑ r : R, min (Y.p r) τ) + Δ = 1 := by
        unfold Δ excessMass
        rw [← Finset.sum_add_distrib, ← Y.sum_one]
        exact Finset.sum_congr rfl fun r _ => min_add_max_sub (Y.p r) τ
      linarith
    let S_tot : ℚ := ∑ r : R, (τ - min (Y.p r) τ)
    have hStot_eq : S_tot = τ * (Fintype.card R : ℚ) - (1 - Δ) := by
      unfold S_tot
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hmin_sum]
      ring
    have hΔ_le_Stot : Δ ≤ S_tot := by linarith
    have hStot_pos : 0 < S_tot := lt_of_lt_of_le hΔ_pos hΔ_le_Stot
    have hratio_pos : 0 ≤ Δ / S_tot := div_nonneg hΔ_nonneg (le_of_lt hStot_pos)
    have hratio_le_one : Δ / S_tot ≤ 1 := (div_le_one hStot_pos).mpr hΔ_le_Stot
    let Z : Dist R :=
      { p := fun r => min (Y.p r) τ + (Δ / S_tot) * (τ - min (Y.p r) τ)
        nonneg := fun r => by
          have h1 : 0 ≤ min (Y.p r) τ := le_min (Y.nonneg r) (le_of_lt hτ)
          have h2 : 0 ≤ τ - min (Y.p r) τ := sub_nonneg.mpr (min_le_right _ _)
          exact add_nonneg h1 (mul_nonneg hratio_pos h2)
        sum_one := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmin_sum]
          change (1 - Δ) + (Δ / S_tot) * S_tot = 1
          have hne : S_tot ≠ 0 := ne_of_gt hStot_pos
          field_simp [hne]
          ring }
    refine ⟨Z, ?_, ?_⟩
    · intro r
      have hslack : 0 ≤ τ - min (Y.p r) τ := sub_nonneg.mpr (min_le_right _ _)
      have hmul : (Δ / S_tot) * (τ - min (Y.p r) τ) ≤ 1 * (τ - min (Y.p r) τ) :=
        mul_le_mul_of_nonneg_right hratio_le_one hslack
      change min (Y.p r) τ + (Δ / S_tot) * (τ - min (Y.p r) τ) ≤ τ
      linarith
    · rw [← posPartSum_eq_tvDist Y Z]
      unfold excessMass
      refine Finset.sum_congr rfl fun r _ => ?_
      change max (Y.p r - (min (Y.p r) τ + (Δ / S_tot) * (τ - min (Y.p r) τ))) 0 =
        max (Y.p r - τ) 0
      rcases le_total (Y.p r) τ with hle | hge
      · rw [min_eq_left hle]
        have h1 : 0 ≤ (Δ / S_tot) * (τ - Y.p r) := mul_nonneg hratio_pos (by linarith)
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      · rw [min_eq_right hge, sub_self, mul_zero, add_zero]

/-- **Exact Flat-Source Excess-Mass Identity:**
For any nonempty subset `S : Finset L` and neighbor map `Γ : L → D → R`, the excess probability mass
of `Γ(U_S, U_D)` above `τ = 1 / (|S| * |D|)` equals `1 - |Γ(S)| / (|S| * |D|)`. -/
theorem excessMass_condenseOutput_unifOn {L D R : Type} [Fintype L] [Fintype D] [Fintype R]
    [Nonempty D] [DecidableEq L] [DecidableEq R]
    (Γ : L → D → R) (S : Finset L) (hS : S.Nonempty) :
    excessMass (condenseOutput Γ (unifOn S hS))
      ((1 : ℚ) / ((S.card : ℚ) * (Fintype.card D : ℚ))) =
      1 - ((neighborSet Γ S).card : ℚ) / ((S.card : ℚ) * (Fintype.card D : ℚ)) := by
  let τ : ℚ := (1 : ℚ) / ((S.card : ℚ) * (Fintype.card D : ℚ))
  have hSpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hDpos : (0 : ℚ) < (Fintype.card D : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hτ_eq : τ = (S.card : ℚ)⁻¹ * (Fintype.card D : ℚ)⁻¹ := by
    unfold τ
    rw [one_div, mul_inv]
  have hterm : ∀ r : R,
      max ((condenseOutput Γ (unifOn S hS)).p r - τ) 0 =
        if r ∈ neighborSet Γ S then (condenseOutput Γ (unifOn S hS)).p r - τ else 0 := by
    intro r
    by_cases hr : r ∈ neighborSet Γ S
    · simp only [hr, ↓reduceIte]
      obtain ⟨x₀, hx₀, d₀, hΓ⟩ := (mem_neighborSet_iff Γ S r).mp hr
      have hge : τ ≤ (condenseOutput Γ (unifOn S hS)).p r := by
        rw [condenseOutput_apply]
        have hinner : ∀ x : L,
            0 ≤ ∑ d : D, if Γ x d = r then (unifOn S hS).p x * (Fintype.card D : ℚ)⁻¹ else 0 := by
          intro x
          refine Finset.sum_nonneg fun d _ => ?_
          split_ifs
          · exact mul_nonneg ((unifOn S hS).nonneg x) (by positivity)
          · exact le_rfl
        have hstep1 :
            (∑ d : D, if Γ x₀ d = r then (unifOn S hS).p x₀ * (Fintype.card D : ℚ)⁻¹ else 0) ≤
              ∑ x : L, ∑ d : D,
                if Γ x d = r then (unifOn S hS).p x * (Fintype.card D : ℚ)⁻¹ else 0 :=
          Finset.single_le_sum (fun x _ => hinner x) (Finset.mem_univ x₀)
        have hstep2 :
            (if Γ x₀ d₀ = r then (unifOn S hS).p x₀ * (Fintype.card D : ℚ)⁻¹ else 0) ≤
              ∑ d : D, if Γ x₀ d = r then (unifOn S hS).p x₀ * (Fintype.card D : ℚ)⁻¹ else 0 := by
          refine Finset.single_le_sum
            (f := fun d : D => if Γ x₀ d = r then (unifOn S hS).p x₀ * (Fintype.card D : ℚ)⁻¹ else 0)
            (fun d _ => ?_) (Finset.mem_univ d₀)
          split_ifs
          · exact mul_nonneg ((unifOn S hS).nonneg x₀) (by positivity)
          · exact le_rfl
        have hval : (if Γ x₀ d₀ = r then (unifOn S hS).p x₀ * (Fintype.card D : ℚ)⁻¹ else 0) = τ := by
          simp [hΓ, hx₀, hτ_eq]
        linarith
      exact max_eq_left (sub_nonneg.mpr hge)
    · simp only [hr, ↓reduceIte]
      have hzero : (condenseOutput Γ (unifOn S hS)).p r = 0 := by
        rw [condenseOutput_apply]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun d _ => ?_
        by_cases hx : x ∈ S
        · have hne : Γ x d ≠ r := fun heq => hr ((mem_neighborSet_iff Γ S r).mpr ⟨x, hx, d, heq⟩)
          simp [hne]
        · simp [hx]
      rw [hzero]
      have hτ_nn : (0 : ℚ) ≤ τ := by
        rw [hτ_eq]
        positivity
      exact max_eq_right (by linarith)
  have hsupp_sum :
      (∑ r : R, if r ∈ neighborSet Γ S then (condenseOutput Γ (unifOn S hS)).p r else 0) = 1 := by
    rw [← (condenseOutput Γ (unifOn S hS)).sum_one]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ neighborSet Γ S
    · simp [hr]
    · simp only [hr, ↓reduceIte]
      rw [condenseOutput_apply]
      symm
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun d _ => ?_
      by_cases hx : x ∈ S
      · have hne : Γ x d ≠ r := fun heq => hr ((mem_neighborSet_iff Γ S r).mpr ⟨x, hx, d, heq⟩)
        simp [hne]
      · simp [hx]
  unfold excessMass
  change (∑ r : R, max ((condenseOutput Γ (unifOn S hS)).p r - τ) 0) = _
  simp_rw [hterm]
  have hsplit :
      (∑ r : R, if r ∈ neighborSet Γ S then (condenseOutput Γ (unifOn S hS)).p r - τ else 0) =
        (∑ r : R, if r ∈ neighborSet Γ S then (condenseOutput Γ (unifOn S hS)).p r else 0) -
          ∑ r : R, if r ∈ neighborSet Γ S then τ else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  rw [hsplit, hsupp_sum]
  have hconst : (∑ r : R, if r ∈ neighborSet Γ S then τ else 0) =
      ((neighborSet Γ S).card : ℚ) * τ := by
    simp [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  unfold τ
  ring

end ExcessMassAndFlatSources

/-! ## Section 3: Convex Decomposition of `K`-Sources into Flat `K`-Sources -/

section FlatSourceDecomposition

/-- Greedy decomposition of any bounded nonnegative weight function `w : L → ℚ` with
`0 ≤ w x ≤ U` and `∑ x, w x = K * U` (`1 ≤ K`, `0 < U`) into a finite nonnegative linear
combination of indicator vectors of `K`-element subsets. -/
private theorem exists_flat_source_decomp_aux {L : Type} [Fintype L] [DecidableEq L]
    {K : Nat} :
    ∀ (m : Nat) (w : L → ℚ) (U : ℚ),
      0 < U →
      (∀ x : L, 0 ≤ w x) →
      (∀ x : L, w x ≤ U) →
      (∑ x : L, w x = (K : ℚ) * U) →
      (Finset.univ.filter fun x : L => 0 < w x ∧ w x < U).card ≤ m →
      ∃ dec : List (ℚ × Finset L),
        (∀ p ∈ dec, 0 ≤ p.1 ∧ p.2.card = K) ∧
        (dec.map Prod.fst).sum = U ∧
        ∀ x : L, w x = (dec.map fun p => if x ∈ p.2 then p.1 else 0).sum := by
  intro m
  induction m with
  | zero =>
    intro w U hU hw0 hwU hsum hP0
    let T : Finset L := Finset.univ.filter fun x : L => w x = U
    have hPempty : (Finset.univ.filter fun x : L => 0 < w x ∧ w x < U) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hP0)
    have hwx : ∀ x : L, w x = if x ∈ T then U else 0 := by
      intro x
      by_cases hx : w x = U
      · simp [T, hx]
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hx, ↓reduceIte]
        have hlt : w x < U := lt_of_le_of_ne (hwU x) hx
        by_contra hne
        have hpos : 0 < w x := lt_of_le_of_ne (hw0 x) (Ne.symm hne)
        have hmem : x ∈ Finset.univ.filter fun y : L => 0 < w y ∧ w y < U := by
          simp [hpos, hlt]
        rw [hPempty] at hmem
        exact Finset.notMem_empty x hmem
    have hTcard : T.card = K := by
      have h1 : ∑ x : L, w x = (T.card : ℚ) * U := by
        simp_rw [hwx]
        simp [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have h2 : (T.card : ℚ) * U = (K : ℚ) * U := by linarith
      have h3 : (T.card : ℚ) = (K : ℚ) := mul_right_cancel₀ (ne_of_gt hU) h2
      exact_mod_cast h3
    refine ⟨[(U, T)], ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨le_of_lt hU, hTcard⟩
    · simp
    · intro x
      simpa using hwx x
  | succ m ih =>
    intro w U hU hw0 hwU hsum hPcard
    let T : Finset L := Finset.univ.filter fun x : L => w x = U
    let P : Finset L := Finset.univ.filter fun x : L => 0 < w x ∧ w x < U
    by_cases hPemp : P = ∅
    · refine ih w U hU hw0 hwU hsum ?_
      change P.card ≤ m
      rw [hPemp, Finset.card_empty]
      exact Nat.zero_le m
    · have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPemp
      have hdisj : Disjoint T P := by
        rw [Finset.disjoint_left]
        intro x hxT hxP
        have h1 : w x = U := (Finset.mem_filter.mp hxT).2
        have h2 : w x < U := (Finset.mem_filter.mp hxP).2.2
        linarith
      have hT_lt_K : T.card < K := by
        by_contra hge
        push Not at hge
        obtain ⟨x₀, hx₀P⟩ := hPne
        have hx₀_pos : 0 < w x₀ := (Finset.mem_filter.mp hx₀P).2.1
        have hx₀_notT : x₀ ∉ T := Finset.disjoint_right.mp hdisj hx₀P
        have hsum_ge : (T.card : ℚ) * U + w x₀ ≤ ∑ x : L, w x := by
          have hsub : insert x₀ T ⊆ Finset.univ := Finset.subset_univ _
          have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw0 x)
          rw [Finset.sum_insert hx₀_notT] at hle1
          have hTsum : ∑ x ∈ T, w x = (T.card : ℚ) * U := by
            have : ∀ x ∈ T, w x = U := fun x hx => (Finset.mem_filter.mp hx).2
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
          linarith
        have hK_le : (K : ℚ) * U ≤ (T.card : ℚ) * U :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hge) (le_of_lt hU)
        linarith
      have hK_lt_TP : K < T.card + P.card := by
        by_contra hle
        push Not at hle
        have hsupp : ∀ x : L, x ∉ T ∪ P → w x = 0 := by
          intro x hx
          by_contra hne
          have hpos : 0 < w x := lt_of_le_of_ne (hw0 x) (Ne.symm hne)
          by_cases hEq : w x = U
          · exact hx (Finset.mem_union_left P (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hEq⟩))
          · exact hx (Finset.mem_union_right T
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos, lt_of_le_of_ne (hwU x) hEq⟩))
        have hsum_eq : ∑ x : L, w x = (∑ x ∈ T, w x) + ∑ x ∈ P, w x := by
          have h1 : ∑ x : L, w x = ∑ x ∈ T ∪ P, w x := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hsupp x hx
          rw [h1, Finset.sum_union hdisj]
        have hTsum : ∑ x ∈ T, w x = (T.card : ℚ) * U := by
          have : ∀ x ∈ T, w x = U := fun x hx => (Finset.mem_filter.mp hx).2
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        have hPsum_lt : ∑ x ∈ P, w x < (P.card : ℚ) * U := by
          have hlt := Finset.sum_lt_sum_of_nonempty hPne (f := w) (g := fun _ => U)
            (fun x hx => (Finset.mem_filter.mp hx).2.2)
          simpa [Finset.sum_const, nsmul_eq_mul] using hlt
        have hTP_le : ((T.card + P.card : Nat) : ℚ) * U ≤ (K : ℚ) * U :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hU)
        push_cast at hTP_le
        linarith
      have hneed : K - T.card ≤ P.card := by omega
      obtain ⟨A, hAP, hAcard⟩ := Finset.exists_subset_card_eq hneed
      let S : Finset L := T ∪ A
      have hdisjTA : Disjoint T A := Disjoint.mono_right hAP hdisj
      have hScard : S.card = K := by
        rw [Finset.card_union_of_disjoint hdisjTA, hAcard]
        omega
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega : 0 < A.card)
      let B : Finset L := P \ A
      have hBcard : B.card = P.card - A.card := Finset.card_sdiff_of_subset hAP
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega : 0 < B.card)
      let δ₁ : ℚ := (A.image w).min' (hAne.image w)
      let δ₂ : ℚ := (B.image (fun x => U - w x)).min' (hBne.image (fun x => U - w x))
      let δ : ℚ := min δ₁ δ₂
      have hδ₁_mem : δ₁ ∈ A.image w := Finset.min'_mem _ _
      obtain ⟨x₁, hx₁A, hx₁_eq⟩ := Finset.mem_image.mp hδ₁_mem
      have hδ₂_mem : δ₂ ∈ B.image (fun x => U - w x) := Finset.min'_mem _ _
      obtain ⟨x₂, hx₂B, hx₂_eq⟩ := Finset.mem_image.mp hδ₂_mem
      have hδ₁_pos : 0 < δ₁ := by
        rw [← hx₁_eq]
        exact (Finset.mem_filter.mp (hAP hx₁A)).2.1
      have hδ₁_lt_U : δ₁ < U := by
        rw [← hx₁_eq]
        exact (Finset.mem_filter.mp (hAP hx₁A)).2.2
      have hδ₂_pos : 0 < δ₂ := by
        rw [← hx₂_eq]
        have hx₂P : x₂ ∈ P := (Finset.mem_sdiff.mp hx₂B).1
        have := (Finset.mem_filter.mp hx₂P).2.2
        linarith
      have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
      have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
      have hδ_le_δ₂ : δ ≤ δ₂ := min_le_right _ _
      have hδ_lt_U : δ < U := lt_of_le_of_lt hδ_le_δ₁ hδ₁_lt_U
      have hδ_le_A : ∀ x ∈ A, δ ≤ w x := fun x hx =>
        le_trans hδ_le_δ₁ (Finset.min'_le _ _ (Finset.mem_image_of_mem w hx))
      have hδ_le_B : ∀ x ∈ B, δ ≤ U - w x := fun x hx =>
        le_trans hδ_le_δ₂ (Finset.min'_le _ _ (Finset.mem_image_of_mem (fun y => U - w y) hx))
      let w' : L → ℚ := fun x => w x - if x ∈ S then δ else 0
      let U' : ℚ := U - δ
      have hU' : 0 < U' := by linarith
      have hw'0 : ∀ x : L, 0 ≤ w' x := by
        intro x
        dsimp only [w']
        by_cases hxS : x ∈ S
        · simp only [hxS, ↓reduceIte]
          rcases Finset.mem_union.mp hxS with hxT | hxA
          · have : w x = U := (Finset.mem_filter.mp hxT).2
            linarith
          · have := hδ_le_A x hxA
            linarith
        · simp only [hxS, ↓reduceIte, sub_zero]
          exact hw0 x
      have hw'U' : ∀ x : L, w' x ≤ U' := by
        intro x
        dsimp only [w', U']
        by_cases hxS : x ∈ S
        · simp only [hxS, ↓reduceIte]
          have := hwU x
          linarith
        · simp only [hxS, ↓reduceIte, sub_zero]
          by_cases hxP : x ∈ P
          · have hxnotA : x ∉ A := fun h => hxS (Finset.mem_union_right T h)
            have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨hxP, hxnotA⟩
            have := hδ_le_B x hxB
            linarith
          · have hxnotT : x ∉ T := fun h => hxS (Finset.mem_union_left A h)
            have hwx0 : w x = 0 := by
              by_contra hne
              have hpos : 0 < w x := lt_of_le_of_ne (hw0 x) (Ne.symm hne)
              have hlt : w x < U := lt_of_le_of_ne (hwU x) (fun heq =>
                hxnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ x, heq⟩))
              exact hxP (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos, hlt⟩)
            linarith
      have hsum' : ∑ x : L, w' x = (K : ℚ) * U' := by
        dsimp only [w', U']
        rw [Finset.sum_sub_distrib, hsum]
        have hSsum : (∑ x : L, if x ∈ S then δ else 0) = (S.card : ℚ) * δ := by
          simp [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        rw [hSsum, hScard]
        ring
      let P' : Finset L := Finset.univ.filter fun x : L => 0 < w' x ∧ w' x < U'
      have hP'_sub : P' ⊆ P := by
        intro x hxP'
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hxP').2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ x, ?_, ?_⟩
        · dsimp only [w'] at h1
          split_ifs at h1 <;> linarith
        · dsimp only [w', U'] at h2
          by_cases hxS : x ∈ S
          · simp only [hxS, ↓reduceIte] at h2
            linarith
          · simp only [hxS, ↓reduceIte, sub_zero] at h2
            linarith
      have hP'_ssub : P' ⊂ P := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hP'_sub, fun heq => ?_⟩
        rcases le_total δ₁ δ₂ with h12 | h21
        · have hδeq : δ = w x₁ := by
            dsimp only [δ]
            rw [min_eq_left h12, ← hx₁_eq]
          have hx₁P : x₁ ∈ P := hAP hx₁A
          rw [← heq] at hx₁P
          have hx₁S : x₁ ∈ S := Finset.mem_union_right T hx₁A
          have hpos := (Finset.mem_filter.mp hx₁P).2.1
          dsimp only [w'] at hpos
          simp only [hx₁S, ↓reduceIte] at hpos
          linarith
        · have hδeq : δ = U - w x₂ := by
            dsimp only [δ]
            rw [min_eq_right h21, ← hx₂_eq]
          have hx₂P : x₂ ∈ P := (Finset.mem_sdiff.mp hx₂B).1
          rw [← heq] at hx₂P
          have hx₂notA : x₂ ∉ A := (Finset.mem_sdiff.mp hx₂B).2
          have hx₂notT : x₂ ∉ T := Finset.disjoint_right.mp hdisj (Finset.mem_sdiff.mp hx₂B).1
          have hx₂notS : x₂ ∉ S := fun h => by
            rcases Finset.mem_union.mp h with ht | ha
            · exact hx₂notT ht
            · exact hx₂notA ha
          have hlt := (Finset.mem_filter.mp hx₂P).2.2
          dsimp only [w', U'] at hlt
          simp only [hx₂notS, ↓reduceIte, sub_zero] at hlt
          linarith
      have hP'_card : P'.card ≤ m := by
        have hlt := Finset.card_lt_card hP'_ssub
        change P.card ≤ m + 1 at hPcard
        omega
      obtain ⟨dec', hdec'_valid, hdec'_sum, hdec'_eq⟩ := ih w' U' hU' hw'0 hw'U' hsum' hP'_card
      refine ⟨(δ, S) :: dec', ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨le_of_lt hδ_pos, hScard⟩
        · exact hdec'_valid p hp'
      · simp only [List.map_cons, List.sum_cons, hdec'_sum, U']
        ring
      · intro x
        simp only [List.map_cons, List.sum_cons, ← hdec'_eq x, w']
        ring

/-- **Convex Decomposition of `K`-Sources into Flat `K`-Sources:**
Every distribution `X : Dist L` satisfying `HasMaxProb X (1 / K)` (`1 ≤ K`) is a finite convex
combination of uniform distributions on `K`-element subsets of `L`. -/
theorem exists_flat_source_decomp {L : Type} [Fintype L] [DecidableEq L]
    {K : Nat} (hK : 1 ≤ K) (X : Dist L) (hX : HasMaxProb X ((1 : ℚ) / (K : ℚ))) :
    ∃ dec : List (ℚ × Finset L),
      (∀ p ∈ dec, 0 ≤ p.1 ∧ p.2.card = K) ∧
      (dec.map Prod.fst).sum = 1 ∧
      ∀ x : L, X.p x = (dec.map fun p => p.1 * (if x ∈ p.2 then (K : ℚ)⁻¹ else 0)).sum := by
  have hKpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr (by omega)
  have hUpos : (0 : ℚ) < (1 : ℚ) / (K : ℚ) := by positivity
  have hsum : ∑ x : L, X.p x = (K : ℚ) * ((1 : ℚ) / (K : ℚ)) := by
    rw [X.sum_one]
    have hKne : (K : ℚ) ≠ 0 := ne_of_gt hKpos
    field_simp [hKne]
  obtain ⟨raw, hraw_valid, hraw_sum, hraw_eq⟩ :=
    exists_flat_source_decomp_aux (K := K) (Fintype.card L) X.p ((1 : ℚ) / (K : ℚ))
      hUpos X.nonneg hX hsum (Finset.card_le_univ _)
  refine ⟨raw.map fun p => ((K : ℚ) * p.1, p.2), ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hp0, hpK⟩ := hraw_valid p hp
    exact ⟨mul_nonneg (le_of_lt hKpos) hp0, hpK⟩
  · have hmap : ((raw.map fun p => ((K : ℚ) * p.1, p.2)).map Prod.fst).sum =
        (K : ℚ) * (raw.map Prod.fst).sum := by
      clear hraw_valid hraw_sum hraw_eq
      induction raw with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    rw [hmap, hraw_sum]
    have hKne : (K : ℚ) ≠ 0 := ne_of_gt hKpos
    field_simp [hKne]
  · intro x
    rw [hraw_eq x]
    have hKne : (K : ℚ) ≠ 0 := ne_of_gt hKpos
    clear hraw_valid hraw_sum hraw_eq
    induction raw with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      split_ifs
      · field_simp [hKne]
      · ring

/-- Convexity of `t ↦ max (t - τ) 0` over finite lists of nonnegative weights summing to `1`. -/
private theorem max_sub_list_convex {ι : Type*} (l : List ι) (w f : ι → ℚ) (τ : ℚ)
    (hw : ∀ a ∈ l, 0 ≤ w a) (hsum : (l.map w).sum = 1) :
    max ((l.map fun a => w a * f a).sum - τ) 0 ≤
      (l.map fun a => w a * max (f a - τ) 0).sum := by
  have h1 : (l.map fun a => w a * f a).sum - τ =
      (l.map fun a => w a * (f a - τ)).sum := by
    have hlin : (l.map fun a => w a * (f a - τ)).sum =
        (l.map fun a => w a * f a).sum - (l.map w).sum * τ := by
      clear hw hsum
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    rw [hlin, hsum, one_mul]
  rw [h1]
  refine max_le ?_ ?_
  · clear h1 hsum
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha0 : 0 ≤ w a := hw a (List.mem_cons_self ..)
      have hterm : w a * (f a - τ) ≤ w a * max (f a - τ) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) ha0
      have htl := ih (fun b hb => hw b (List.mem_cons_of_mem a hb))
      linarith
  · clear h1 hsum
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha0 : 0 ≤ w a := hw a (List.mem_cons_self ..)
      have hterm : 0 ≤ w a * max (f a - τ) 0 := mul_nonneg ha0 (le_max_right _ _)
      have htl := ih (fun b hb => hw b (List.mem_cons_of_mem a hb))
      linarith

/-- **Excess-Mass Bound for Arbitrary `K`-Sources Under a `(K, (1 - ε) * |D|)`-Vertex Expander:**
Combining convex decomposition into flat `K`-sources with the exact flat-source excess-mass
identity yields `excessMass (condenseOutput Γ X) (1 / (K * |D|)) ≤ ε` for EVERY `K`-source `X`. -/
theorem excessMass_condenseOutput_le_of_expander {L D R : Type}
    [Fintype L] [Fintype D] [Fintype R] [Nonempty D] [DecidableEq L] [DecidableEq R]
    {Γ : L → D → R} {K : Nat} {ε : ℚ} (hK : 1 ≤ K)
    (hexp : IsVertexExpander Γ K ((1 - ε) * (Fintype.card D : ℚ)))
    (X : Dist L) (hX : HasMaxProb X ((1 : ℚ) / (K : ℚ))) :
    excessMass (condenseOutput Γ X) ((1 : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ))) ≤ ε := by
  let τ : ℚ := (1 : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ))
  obtain ⟨dec, hdec_valid, hdec_sum, hdec_eq⟩ := exists_flat_source_decomp hK X hX
  have hKpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr (by omega)
  have hDpos : (0 : ℚ) < (Fintype.card D : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  let fFlat : ℚ × Finset L → R → ℚ := fun p r =>
    ∑ x : L, ∑ d : D, if Γ x d = r then (if x ∈ p.2 then (K : ℚ)⁻¹ else 0) *
      (Fintype.card D : ℚ)⁻¹ else 0
  have hY_decomp : ∀ r : R,
      (condenseOutput Γ X).p r = (dec.map fun p => p.1 * fFlat p r).sum := by
    intro r
    rw [condenseOutput_apply]
    have hinner : ∀ x : L, ∀ d : D,
        (if Γ x d = r then X.p x * (Fintype.card D : ℚ)⁻¹ else 0) =
          (dec.map fun p => p.1 * (if Γ x d = r then
            (if x ∈ p.2 then (K : ℚ)⁻¹ else 0) * (Fintype.card D : ℚ)⁻¹ else 0)).sum := by
      intro x d
      by_cases hΓ : Γ x d = r
      · simp only [hΓ, ↓reduceIte, hdec_eq x]
        clear hdec_valid hdec_sum hdec_eq
        induction dec with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, add_mul, ih]
          ring
      · simp [hΓ]
    simp_rw [hinner]
    have hsum_comm : ∀ (l : List (ℚ × Finset L)),
        (∑ x : L, ∑ d : D, (l.map fun p => p.1 * (if Γ x d = r then
          (if x ∈ p.2 then (K : ℚ)⁻¹ else 0) * (Fintype.card D : ℚ)⁻¹ else 0)).sum) =
        (l.map fun p => p.1 * fFlat p r).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
        rfl
    exact hsum_comm dec
  have hpt : ∀ r : R,
      max ((condenseOutput Γ X).p r - τ) 0 ≤
        (dec.map fun p => p.1 * max (fFlat p r - τ) 0).sum := by
    intro r
    rw [hY_decomp r]
    exact max_sub_list_convex dec Prod.fst (fun p => fFlat p r) τ
      (fun p hp => (hdec_valid p hp).1) hdec_sum
  have hsum_le :
      excessMass (condenseOutput Γ X) τ ≤
        (dec.map fun p => p.1 * ∑ r : R, max (fFlat p r - τ) 0).sum := by
    unfold excessMass
    calc
      ∑ r : R, max ((condenseOutput Γ X).p r - τ) 0
          ≤ ∑ r : R, (dec.map fun p => p.1 * max (fFlat p r - τ) 0).sum :=
            Finset.sum_le_sum fun r _ => hpt r
      _ = (dec.map fun p => p.1 * ∑ r : R, max (fFlat p r - τ) 0).sum := by
            clear hpt hY_decomp hdec_valid hdec_sum hdec_eq
            induction dec with
            | nil => simp
            | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
  have hflat_le : ∀ p ∈ dec, ∑ r : R, max (fFlat p r - τ) 0 ≤ ε := by
    intro p hp
    have hpK : p.2.card = K := (hdec_valid p hp).2
    have hpne : p.2.Nonempty := Finset.card_pos.mp (by omega : 0 < p.2.card)
    have hfEq : ∀ r : R, fFlat p r = (condenseOutput Γ (unifOn p.2 hpne)).p r := by
      intro r
      rw [condenseOutput_apply]
      dsimp only [fFlat]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      simp [hpK]
    simp_rw [hfEq]
    have hτ' : τ = (1 : ℚ) / ((p.2.card : ℚ) * (Fintype.card D : ℚ)) := by
      simp [τ, hpK]
    rw [hτ']
    have hex := excessMass_condenseOutput_unifOn Γ p.2 hpne
    unfold excessMass at hex
    rw [hex]
    have hexp_p := hexp p.2 (le_of_eq hpK)
    rw [hpK] at hexp_p
    have hKDpos : (0 : ℚ) < (K : ℚ) * (Fintype.card D : ℚ) := mul_pos hKpos hDpos
    have hdiv : 1 - ε ≤ ((neighborSet Γ p.2).card : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ)) := by
      rw [le_div_iff₀ hKDpos]
      linarith
    rw [hpK]
    linarith
  calc
    excessMass (condenseOutput Γ X) τ
        ≤ (dec.map fun p => p.1 * ∑ r : R, max (fFlat p r - τ) 0).sum := hsum_le
    _ ≤ (dec.map fun p => p.1 * ε).sum := by
          clear hsum_le hpt hY_decomp hdec_sum hdec_eq
          induction dec with
          | nil => simp
          | cons a tl ih =>
            simp only [List.map_cons, List.sum_cons]
            have ha0 : 0 ≤ a.1 := (hdec_valid a (List.mem_cons_self ..)).1
            have haε : ∑ r : R, max (fFlat a r - τ) 0 ≤ ε := hflat_le a (List.mem_cons_self ..)
            have h1 : a.1 * (∑ r : R, max (fFlat a r - τ) 0) ≤ a.1 * ε :=
              mul_le_mul_of_nonneg_left haε ha0
            have h2 := ih (fun b hb => hdec_valid b (List.mem_cons_of_mem a hb))
              (fun b hb => hflat_le b (List.mem_cons_of_mem a hb))
            linarith
    _ = (dec.map Prod.fst).sum * ε := by
          clear hsum_le hpt hY_decomp hdec_valid hdec_sum hdec_eq hflat_le
          induction dec with
          | nil => simp
          | cons a tl ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            ring
    _ = ε := by rw [hdec_sum, one_mul]

end FlatSourceDecomposition

/-! ## Section 4: GUV Theorem 2.5 Equivalence & Explicit PV Lossless Condenser -/

section ExpanderCondenserEquivalence

/-- **GUV Theorem 2.5 (Forward — Expander to Lossless Condenser):**
Every `(K, (1 - ε) * |D|)`-unbalanced vertex expander `Γ : L → D → R` with `1 ≤ K` and
`K * |D| ≤ |R|` is an exact zero-entropy-loss condenser: for EVERY `K`-source `X : Dist L`
(`HasMaxProb X (1 / K)`), there exists `Z : Dist R` with `HasMaxProb Z (1 / (K * |D|))` and
`tvDist (condenseOutput Γ X) Z ≤ ε`. -/
theorem expander_to_lossless_condenser {L D R : Type}
    [Fintype L] [Fintype D] [Fintype R] [Nonempty D] [DecidableEq L] [DecidableEq R]
    {Γ : L → D → R} {K : Nat} {ε : ℚ} (hK : 1 ≤ K)
    (hcap : K * Fintype.card D ≤ Fintype.card R)
    (hexp : IsVertexExpander Γ K ((1 - ε) * (Fintype.card D : ℚ)))
    (X : Dist L) (hX : HasMaxProb X ((1 : ℚ) / (K : ℚ))) :
    ∃ Z : Dist R,
      HasMaxProb Z ((1 : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ))) ∧
      tvDist (condenseOutput Γ X) Z ≤ ε := by
  have hKpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr (by omega)
  have hDpos : (0 : ℚ) < (Fintype.card D : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hτ_pos : (0 : ℚ) < (1 : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ)) := by positivity
  have hcap_q : (1 : ℚ) ≤ ((1 : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ))) * (Fintype.card R : ℚ) := by
    have hKDpos : (0 : ℚ) < (K : ℚ) * (Fintype.card D : ℚ) := mul_pos hKpos hDpos
    rw [one_div_mul_eq_div, one_le_div hKDpos]
    exact_mod_cast hcap
  obtain ⟨Z, hZmax, hZtv⟩ := exists_close_hasMaxProb_of_excessMass (condenseOutput Γ X) hτ_pos hcap_q
  refine ⟨Z, hZmax, ?_⟩
  rw [hZtv]
  exact excessMass_condenseOutput_le_of_expander hK hexp X hX

/-- Relaxed min-entropy corollary: `HasMaxProb Z (1 / ((1 - ε) * K * |D|))` when `0 ≤ ε < 1`. -/
theorem expander_to_condenser_relaxed {L D R : Type}
    [Fintype L] [Fintype D] [Fintype R] [Nonempty D] [DecidableEq L] [DecidableEq R]
    {Γ : L → D → R} {K : Nat} {ε : ℚ} (hK : 1 ≤ K) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcap : K * Fintype.card D ≤ Fintype.card R)
    (hexp : IsVertexExpander Γ K ((1 - ε) * (Fintype.card D : ℚ)))
    (X : Dist L) (hX : HasMaxProb X ((1 : ℚ) / (K : ℚ))) :
    ∃ Z : Dist R,
      HasMaxProb Z ((1 : ℚ) / ((1 - ε) * (K : ℚ) * (Fintype.card D : ℚ))) ∧
      tvDist (condenseOutput Γ X) Z ≤ ε := by
  obtain ⟨Z, hZmax, hZtv⟩ := expander_to_lossless_condenser hK hcap hexp X hX
  refine ⟨Z, hZmax.mono ?_, hZtv⟩
  have hKpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr (by omega)
  have hDpos : (0 : ℚ) < (Fintype.card D : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1e : (0 : ℚ) < 1 - ε := by linarith
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hle : (1 - ε) * ((K : ℚ) * (Fintype.card D : ℚ)) ≤ 1 * ((K : ℚ) * (Fintype.card D : ℚ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **GUV Theorem 2.5 (Converse — Lossless Condenser to Vertex Expander):**
If `Γ(U_S, U_D)` is `ε`-close in `tvDist` to some `Z : Dist R` with
`HasMaxProb Z (1 / (K * |D|))` for a `K`-element subset `S`, then
`((1 - ε) * |D|) * K ≤ |Γ(S)|`. -/
theorem lossless_condenser_to_expander {L D R : Type}
    [Fintype L] [Fintype D] [Fintype R] [Nonempty D] [DecidableEq L] [DecidableEq R]
    {Γ : L → D → R} {K : Nat} {ε : ℚ} (hK : 1 ≤ K)
    (S : Finset L) (hScard : S.card = K)
    (hcond : ∃ Z : Dist R,
      HasMaxProb Z ((1 : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ))) ∧
      tvDist (condenseOutput Γ (unifOn S (Finset.card_pos.mp (by omega)))) Z ≤ ε) :
    ((1 - ε) * (Fintype.card D : ℚ)) * (K : ℚ) ≤ ((neighborSet Γ S).card : ℚ) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Z, hZmax, hZtv⟩ := hcond
  let E : R → Bool := fun r => decide (r ∈ neighborSet Γ S)
  have hprobY : probEvent (condenseOutput Γ (unifOn S hSne)) E = 1 := by
    unfold probEvent
    rw [← (condenseOutput Γ (unifOn S hSne)).sum_one]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ neighborSet Γ S
    · simp [E, hr]
    · simp only [E, hr, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [condenseOutput_apply]
      symm
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun d _ => ?_
      by_cases hx : x ∈ S
      · have hne : Γ x d ≠ r := fun heq => hr ((mem_neighborSet_iff Γ S r).mpr ⟨x, hx, d, heq⟩)
        simp [hne]
      · simp [hx]
  have hprobZ : probEvent Z E ≤ ((neighborSet Γ S).card : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ)) := by
    unfold probEvent
    calc
      ∑ r : R, (if E r = true then Z.p r else 0)
          ≤ ∑ r : R, (if E r = true then (1 : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ)) else 0) := by
            refine Finset.sum_le_sum fun r _ => ?_
            split_ifs
            · exact hZmax r
            · exact le_rfl
      _ = ((neighborSet Γ S).card : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ)) := by
            have hdec : ∀ r : R, (E r = true) ↔ r ∈ neighborSet Γ S := fun r => by simp [E]
            simp_rw [hdec]
            simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
            ring
  have hdiff := (abs_le.mp (abs_probEvent_sub_le_tvDist (condenseOutput Γ (unifOn S hSne)) Z E)).2
  rw [hprobY] at hdiff
  have h1 : 1 - ε ≤ ((neighborSet Γ S).card : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ)) := by linarith
  have hKpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr (by omega)
  have hDpos : (0 : ℚ) < (Fintype.card D : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hKDpos : (0 : ℚ) < (K : ℚ) * (Fintype.card D : ℚ) := mul_pos hKpos hDpos
  have hmul := (le_div_iff₀ hKDpos).mp h1
  linarith

/-- **GUV Theorem 2.5 Exact Equivalence on `K`-Element Sets:**
A bipartite graph `Γ : L → D → R` (with `1 ≤ K`, `K * |D| ≤ |R|`) satisfies
`((1 - ε) * |D|) * K ≤ |Γ(S)|` for every `K`-element subset `S` if and only if for every flat
`K`-source `unifOn S`, `Γ(U_S, U_D)` is `ε`-close to a distribution of max-probability
`≤ 1 / (K * |D|)`. -/
theorem guv09_expander_iff_flat_lossless_condenser {L D R : Type}
    [Fintype L] [Fintype D] [Fintype R] [Nonempty D] [DecidableEq L] [DecidableEq R]
    (Γ : L → D → R) {K : Nat} {ε : ℚ} (hK : 1 ≤ K)
    (hcap : K * Fintype.card D ≤ Fintype.card R) :
    (∀ S : Finset L, S.card = K →
        ((1 - ε) * (Fintype.card D : ℚ)) * (K : ℚ) ≤ ((neighborSet Γ S).card : ℚ)) ↔
      (∀ (S : Finset L) (hScard : S.card = K),
        ∃ Z : Dist R,
          HasMaxProb Z ((1 : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ))) ∧
          tvDist (condenseOutput Γ (unifOn S (Finset.card_pos.mp (by omega)))) Z ≤ ε) := by
  constructor
  · intro hexp S hScard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hKpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr (by omega)
    have hDpos : (0 : ℚ) < (Fintype.card D : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have hKDpos : (0 : ℚ) < (K : ℚ) * (Fintype.card D : ℚ) := mul_pos hKpos hDpos
    have hτ_pos : (0 : ℚ) < (1 : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ)) := by positivity
    have hcap_q : (1 : ℚ) ≤ ((1 : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ))) * (Fintype.card R : ℚ) := by
      rw [one_div_mul_eq_div, one_le_div hKDpos]
      exact_mod_cast hcap
    obtain ⟨Z, hZmax, hZtv⟩ :=
      exists_close_hasMaxProb_of_excessMass (condenseOutput Γ (unifOn S hSne)) hτ_pos hcap_q
    refine ⟨Z, hZmax, ?_⟩
    rw [hZtv]
    have hex := excessMass_condenseOutput_unifOn Γ S hSne
    rw [hScard] at hex
    rw [hex]
    have h1 := hexp S hScard
    have hdiv : 1 - ε ≤ ((neighborSet Γ S).card : ℚ) / ((K : ℚ) * (Fintype.card D : ℚ)) := by
      rw [le_div_iff₀ hKDpos]
      linarith
    linarith
  · intro hcond S hScard
    exact lossless_condenser_to_expander hK S hScard (hcond S hScard)

/-- **Explicit GUV Parvaresh–Vardy Lossless Condenser:**
For any finite field `F`, irreducible `E : Polynomial F`, `1 ≤ h ≤ |F|`, `1 ≤ K ≤ h ^ m`, and
`((E.natDegree - 1) * (h - 1) * m : ℚ) ≤ ε * |F|`, the Parvaresh–Vardy map `pvNeighbor E h m`
condenses EVERY `K`-source `X : Dist (MsgPoly F E.natDegree)` to within `tvDist ≤ ε` of a
distribution `Z : Dist (F × (Fin m → F))` of max-probability `≤ 1 / (K * |F|)` (zero entropy loss). -/
theorem guv09_pv_lossless_condenser {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {E : Polynomial F} (hE : Irreducible E) {h m K : Nat}
    (hh : 1 ≤ h) (hhq : h ≤ Fintype.card F) (hK1 : 1 ≤ K) (hK : K ≤ h ^ m)
    {ε : ℚ} (hε : (((E.natDegree - 1) * (h - 1) * m : Nat) : ℚ) ≤ ε * (Fintype.card F : ℚ))
    (X : Dist (MsgPoly F E.natDegree)) (hX : HasMaxProb X ((1 : ℚ) / (K : ℚ))) :
    ∃ Z : Dist (F × (Fin m → F)),
      HasMaxProb Z ((1 : ℚ) / ((K : ℚ) * (Fintype.card F : ℚ))) ∧
      tvDist (condenseOutput (pvNeighbor E h m) X) Z ≤ ε := by
  have hexp : IsVertexExpander (pvNeighbor E h m) K ((1 - ε) * (Fintype.card F : ℚ)) :=
    (guv09_pv_isVertexExpander_of_eps hE hh hε).mono_K hK
  have hcap : K * Fintype.card F ≤ Fintype.card (F × (Fin m → F)) := by
    rw [card_pvRight, pow_succ]
    exact Nat.mul_le_mul_right (Fintype.card F) (le_trans hK (Nat.pow_le_pow_left hhq m))
  exact expander_to_lossless_condenser hK1 hcap hexp X hX

end ExpanderCondenserEquivalence

end PNP.GUV09UnbalancedExpanderCore

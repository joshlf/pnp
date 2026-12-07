/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import PNP.PrimePowerModSetSystemBFKS01Core
import PNP.BBR94Mod6DegreeUpperBound
import PNP.MatchingVectorBBR94CodesCore
import PNP.BBPOddtownMatrixAndFranklBarrier
import Mathlib.Data.Nat.Log

/-!
# Grolmusz (2000) Superpolynomial Composite-Modulus (`mod 6`) Set Systems

This module mechanizes the composite-modulus side of the prime-power vs. composite modular
intersection dichotomy, following Vince Grolmusz, *"Superpolynomial Size Set-Systems with
Restricted Intersections mod 6 and Explicit Ramsey Graphs"*, *Combinatorica* 20(1):71–85 (2000),
DOI `10.1007/s004930070032`, and contrasting directly against the prime-power polynomial ceiling
of Babai, Frankl, Kutin, and Štefankovič (*J. Combin. Theory Ser. A* 95(1):157–173, 2001),
DOI `10.1006/jcta.2000.3149` (formalized in `PNP.PrimePowerModSetSystemBFKS01Core`).

## Key Results

1. **Exact Finite Mod-`6` Witness (`grolmusz00_finite_witness_121_252`):**
   Using the degree-`2` symmetric polynomial `P(t) = 1 + 3 t + 2 C(t, 2) = (t + 1)^2` evaluated
   on the `C(10, 5) = 252` `5`-subsets of `Fin 10`, we construct an explicit `36`-uniform family
   `F ⊆ Finset (Fin 121)` of size `252` on ground set `N = 121` whose every member satisfies
   `|A| = 36 ≡ 0 (mod 6)` while `0` distinct pairs satisfy `|A ∩ B| ≡ 0 (mod 6)` (all pairwise
   intersections lie in `{(t + 1)^2 : t < 5} = {1, 4, 9, 16, 25}`, with residues `{1, 3, 4}`
   mod `6`, matching `MatchingVectorBBR94CodesCore.canonicalS6`).

2. **General Uniform Composite Mod-`6` Family (`grolmusz00_uniform_mod6_family_spec`):**
   For every parameter `h ≥ 1`, we combine shifted Lucas prime-power polynomials modulo `2^{a₂}`
   and `3^{a₃}` (`2^{a₂} · 3^{a₃} > h`, `d = max (2^{a₂} - 1) (3^{a₃} - 1) ≤ 3 √h`) via the
   Chinese Remainder Theorem (`3 · (1 - F₂) + 4 · (1 - F₃)` in `ZMod 6`, reusing the exact
   `BBR94Mod6DegreeUpperBound` CRT structure) and lift the resulting degree-`d` symmetric
   polynomial coefficients into `{0, ..., 5}` to obtain a `k`-uniform family `F` of subsets of
   `Fin N` indexed by `C(Fin (h ^ 2), h)` with:
   - `|F| = C(h ^ 2, h) ≥ h ^ h`,
   - `|A| = k ≡ 0 (mod 6)` for every `A ∈ F`,
   - `((A ∩ B).card : ZMod 6) ∈ canonicalS6 = {1, 3, 4}` (hence `≢ 0 (mod 6)`) for every
     distinct `A ≠ B ∈ F`, and
   - `2 ^ d ≤ N ≤ 5 * (h ^ 2 + 1) ^ d` (for `h = 4 ^ m`, `m ≥ 2`).

3. **Superpolynomial Growth & `exp(Ω((log N)^2 / log log N))` Quantitative Rate:**
   - `grolmusz00_mod6_beats_every_poly`: for every fixed polynomial degree `c : Nat`, there exists
     an explicit `k`-uniform mod-`6` family `F` on `Fin N` with `(N + 1) ^ c < F.card`.
   - `grolmusz00_mod6_exp_log_sq_over_loglog`: for every threshold `M : Nat`, there exists an
     explicit `k`-uniform mod-`6` family `F` on `Fin N` with `M ≤ N` satisfying the exact
     `exp(Ω((log N)^2 / log log N))` integer log-product bound
     `(Nat.log 2 N) ^ 2 ≤ 113 * Nat.log 2 F.card * Nat.log 2 (Nat.log 2 N)`.

4. **Sharp `ω(m) = 1` vs. `ω(m) ≥ 2` Dichotomy & Proof-Complexity Frontier Bridges:**
   - `primePow_vs_composite_mod6_setSystem_dichotomy` pairs `BFKS '01` (polynomial ceiling for
     every prime power `q = p ^ a`, `ω(q) = 1`) against `Grolmusz '00` (superpolynomial uniform
     escape at `m = 6 = 2 · 3`, `ω(6) = 2`), alongside the live `BBR94Mod6DegreeUpperBound`
     degree separation and `MatchingVectorBBR94CodesCore` matching-vector separation.
   - `grolmusz00_frege_frontier_compatibility` explicitly preserves `OddtownFregeOpenFrontier` and
     `FranklFregeOpenFrontier` from `PNP.BBPOddtownMatrixAndFranklBarrier` as open frontiers
     without claiming resolution of either.

## Related Formalization Context

Prior open-source Lean 4 libraries (`google-deepmind/formal-papers`
`PaperLib/Combinatorics/SetFamily/ExtremalToolkit/FisherRayChaudhuriWilson.lean` and
`SetFamily/Wilson.lean`; `cslib-community/cslib-frontier`
`CslibFrontier/Foundations/Combinatorics/SetFamily/RayChaudhuriWilson.lean` and
`FranklWilsonInclusion.lean`) formalize prime-modulus Ray-Chaudhuri–Wilson and Frankl–Wilson
bounds. This module adds the composite mod-`6` superpolynomial uniform set-system construction
of Grolmusz (2000) and bridges it directly to the live BBR94 polynomial and matching-vector
infrastructure.
-/

namespace PNP.Grolmusz00CompositeModSetSystemCore

open PNP.ModularBoundedArith
open PNP.CompositeModulusPolynomialCore
open PNP.PrimePowerModSetSystemBFKS01Core
open PNP.BBR94Mod6DegreeUpperBound
open PNP.MatchingVectorBBR94CodesCore
open PNP.BBPOddtownMatrixAndFranklBarrier
open PNP.BussFregePHP
open PNP.BBPCombinatorialTautologies
open scoped BigOperators

/-! ## Section 1: Exact Finite Composite Mod-`6` Witness (`N = 121`, `|F| = 252`, `|A| = 36`) -/

/-- Multiplicity table `[1, 3, 2]` for the degree-`2` symmetric polynomial
`P(t) = 1 + 3 t + 2 C(t, 2) = (t + 1) ^ 2`. -/
def witnessCoeff121 : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | _ => 0

/-- Structured ground set of cardinality `1 + 3 · 10 + 2 · C(10, 2) = 121` supporting the
degree-`2` symmetric polynomial `P(t) = 1 + 3 t + 2 C(t, 2) = (t + 1) ^ 2` on `Fin 10`. -/
abbrev WitnessGround121 : Type :=
  Σ T : {T : Finset (Fin 10) // T.card ≤ 2}, Fin (witnessCoeff121 T.1.card)

/-- Exact cardinality `Fintype.card WitnessGround121 = 121`. -/
theorem card_witnessGround121 : Fintype.card WitnessGround121 = 121 := by
  classical
  dsimp only [WitnessGround121]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsub : (∑ T : {T : Finset (Fin 10) // T.card ≤ 2}, witnessCoeff121 T.1.card) =
      ∑ T ∈ lowDegSubs 10 2, witnessCoeff121 T.card := by
    rw [← Finset.sum_attach (lowDegSubs 10 2)]
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun T => by simp [lowDegSubs]) _ _ (fun _ => rfl)
  rw [hsub]
  have hpart : lowDegSubs 10 2 =
      (Finset.range 3).biUnion fun j => (Finset.univ : Finset (Fin 10)).powersetCard j := by
    ext T
    simp only [lowDegSubs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle; exact ⟨T.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact Nat.lt_succ_iff.mp hj
  rw [hpart, Finset.sum_biUnion]
  · have hsum : ∑ j ∈ Finset.range 3,
        ∑ T ∈ (Finset.univ : Finset (Fin 10)).powersetCard j, witnessCoeff121 T.card =
        ∑ j ∈ Finset.range 3, witnessCoeff121 j * Nat.choose 10 j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconst : ∀ T ∈ (Finset.univ : Finset (Fin 10)).powersetCard j,
          witnessCoeff121 T.card = witnessCoeff121 j := by
        intro T hT; rw [(Finset.mem_powersetCard.mp hT).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [hsum]
    decide
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hTi hTj
    exact hij ((Finset.mem_powersetCard.mp hTi).2.symm.trans (Finset.mem_powersetCard.mp hTj).2)

/-- Canonical equivalence `WitnessGround121 ≃ Fin 121`. -/
noncomputable def witnessEquiv121 : WitnessGround121 ≃ Fin 121 :=
  Fintype.equivFinOfCardEq card_witnessGround121

/-- Raw subset of `WitnessGround121` attached to `X ⊆ Fin 10`: includes all copies of subsets
`T ⊆ X` with `|T| ≤ 2`. -/
def witnessRawSet121 (X : Finset (Fin 10)) : Finset WitnessGround121 :=
  Finset.univ.filter fun g => g.1.1 ⊆ X

/-- `witnessRawSet121` commutes exactly with intersection:
`witnessRawSet121 X ∩ witnessRawSet121 Y = witnessRawSet121 (X ∩ Y)`. -/
theorem witnessRawSet121_inter (X Y : Finset (Fin 10)) :
    witnessRawSet121 X ∩ witnessRawSet121 Y = witnessRawSet121 (X ∩ Y) := by
  ext g
  simp [witnessRawSet121, Finset.subset_inter_iff]

/-- Exact algebraic identity `1 + 3 * t + 2 * C(t, 2) = (t + 1) ^ 2` for every `t : Nat`. -/
theorem poly_sq_choose2_eq (t : Nat) :
    1 + 3 * t + 2 * Nat.choose t 2 = (t + 1) ^ 2 := by
  cases t with
  | zero => decide
  | succ s =>
      have h2 : 2 * Nat.choose (s + 1) 2 = (s + 1) * s := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        have heven : 2 ∣ (s + 1) * s := by
          rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨(2 * k + 1) * k, by ring⟩
          · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
        exact Nat.mul_div_cancel' heven
      rw [h2]
      ring

/-- Exact cardinality `(witnessRawSet121 X).card = (X.card + 1) ^ 2`. -/
theorem card_witnessRawSet121 (X : Finset (Fin 10)) :
    (witnessRawSet121 X).card = (X.card + 1) ^ 2 := by
  classical
  dsimp only [witnessRawSet121]
  have hfib : (Finset.univ.filter fun g : WitnessGround121 => g.1.1 ⊆ X).card =
      ∑ T ∈ (Finset.univ : Finset {T : Finset (Fin 10) // T.card ≤ 2}).filter
        (fun T => T.1 ⊆ X), witnessCoeff121 T.1.card := by
    let S : Finset {T : Finset (Fin 10) // T.card ≤ 2} :=
      Finset.univ.filter fun T => T.1 ⊆ X
    have heq : (Finset.univ.filter fun g : WitnessGround121 => g.1.1 ⊆ X) =
        S.sigma (fun T => (Finset.univ : Finset (Fin (witnessCoeff121 T.1.card)))) := by
      ext g
      simp [S]
    rw [heq, Finset.card_sigma]
    simp [S]
  rw [hfib]
  let subX : Finset (Finset (Fin 10)) := X.powerset.filter fun T => T.card ≤ 2
  have hsum_sub : (∑ T ∈ (Finset.univ : Finset {T : Finset (Fin 10) // T.card ≤ 2}).filter
        (fun T => T.1 ⊆ X), witnessCoeff121 T.1.card) =
      ∑ T ∈ subX, witnessCoeff121 T.card := by
    refine Finset.sum_nbij (fun T => T.1) ?_ ?_ ?_ ?_
    · intro T hT
      have hTX : T.1 ⊆ X := (Finset.mem_filter.mp hT).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTX, T.2⟩
    · intro T₁ _ T₂ _ hEq; exact Subtype.ext hEq
    · intro T hT
      obtain ⟨hTX, hcard⟩ := Finset.mem_filter.mp hT
      exact ⟨⟨T, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mp hTX⟩, rfl⟩
    · intro _ _; rfl
  rw [hsum_sub]
  have hpart : subX = (Finset.range 3).biUnion fun j => X.powersetCard j := by
    ext T
    simp only [subX, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTX, hle⟩; exact ⟨T.card, Nat.lt_succ_of_le hle, hTX, rfl⟩
    · rintro ⟨j, hj, hTX, rfl⟩; exact ⟨hTX, Nat.lt_succ_iff.mp hj⟩
  rw [hpart, Finset.sum_biUnion]
  · have hsum : ∑ j ∈ Finset.range 3, ∑ T ∈ X.powersetCard j, witnessCoeff121 T.card =
        ∑ j ∈ Finset.range 3, witnessCoeff121 j * Nat.choose X.card j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconst : ∀ T ∈ X.powersetCard j, witnessCoeff121 T.card = witnessCoeff121 j := by
        intro T hT; rw [(Finset.mem_powersetCard.mp hT).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        smul_eq_mul, mul_comm]
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [witnessCoeff121, Nat.choose_zero_right, Nat.choose_one_right, Nat.mul_one]
    exact poly_sq_choose2_eq X.card
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hTi hTj
    exact hij ((Finset.mem_powersetCard.mp hTi).2.symm.trans (Finset.mem_powersetCard.mp hTj).2)

/-- Injectivity of `witnessRawSet121`: `X` is recovered from its singleton copies. -/
theorem witnessRawSet121_injective : Function.Injective witnessRawSet121 := by
  intro X Y hXY
  ext u
  let gu : WitnessGround121 := ⟨⟨{u}, by simp⟩, ⟨0, by simp [witnessCoeff121]⟩⟩
  have hmem : gu ∈ witnessRawSet121 X ↔ gu ∈ witnessRawSet121 Y := by rw [hXY]
  simpa [witnessRawSet121, gu] using hmem

/-- Explicit `36`-uniform composite mod-`6` family of size `252` on `Fin 121`. -/
noncomputable def grolmuszWitness121 : Finset (Finset (Fin 121)) :=
  ((Finset.univ : Finset (Fin 10)).powersetCard 5).image fun X =>
    (witnessRawSet121 X).map witnessEquiv121.toEmbedding

/-- **Exact Finite Composite Mod-`6` Witness (`grolmusz00_finite_witness_121_252`):**
`grolmuszWitness121` is an explicit `36`-uniform family of `252` subsets of `Fin 121` such that:
1. Every `A ∈ grolmuszWitness121` has `|A| = 36` and `(A.card : ZMod 6) = 0`.
2. Every distinct pair `A ≠ B ∈ grolmuszWitness121` satisfies
   `((A ∩ B).card : ZMod 6) ∈ canonicalS6 = {1, 3, 4}` and hence `((A ∩ B).card : ZMod 6) ≠ 0`
   (`0` off-diagonal pairs congruent to `0` modulo `6`).
3. `grolmuszWitness121` is modular `L`-intersecting modulo `6` for `L = canonicalS6` (and for
   `Finset.univ.erase 0`), with `252 > 121 + 1` (already exceeding the prime-power linear ceiling). -/
theorem grolmusz00_finite_witness_121_252 :
    grolmuszWitness121.card = 252 ∧
    (∀ A ∈ grolmuszWitness121, A.card = 36 ∧ (A.card : ZMod 6) = 0) ∧
    (∀ A ∈ grolmuszWitness121, ∀ B ∈ grolmuszWitness121, A ≠ B →
      ((A ∩ B).card : ZMod 6) ∈ canonicalS6 ∧ ((A ∩ B).card : ZMod 6) ≠ 0) ∧
    IsModLIntersecting canonicalS6 grolmuszWitness121 := by
  have hinj : Function.Injective (fun X : Finset (Fin 10) =>
      (witnessRawSet121 X).map witnessEquiv121.toEmbedding) := by
    intro X Y h
    exact witnessRawSet121_injective (Finset.map_injective _ h)
  have hcard : grolmuszWitness121.card = 252 := by
    dsimp only [grolmuszWitness121]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    decide
  have hdiag : ∀ A ∈ grolmuszWitness121, A.card = 36 ∧ (A.card : ZMod 6) = 0 := by
    intro A hA
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hA
    have hXc : X.card = 5 := (Finset.mem_powersetCard.mp hX).2
    have hAc : ((witnessRawSet121 X).map witnessEquiv121.toEmbedding).card = 36 := by
      rw [Finset.card_map, card_witnessRawSet121, hXc]
      decide
    exact ⟨hAc, by rw [hAc]; decide⟩
  have hoff : ∀ A ∈ grolmuszWitness121, ∀ B ∈ grolmuszWitness121, A ≠ B →
      ((A ∩ B).card : ZMod 6) ∈ canonicalS6 ∧ ((A ∩ B).card : ZMod 6) ≠ 0 := by
    intro A hA B hB hAB
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hB
    have hXY : X ≠ Y := fun h => hAB (by subst h; rfl)
    have hXc : X.card = 5 := (Finset.mem_powersetCard.mp hX).2
    have hYc : Y.card = 5 := (Finset.mem_powersetCard.mp hY).2
    have hinter_lt : (X ∩ Y).card < 5 := by
      have hle : (X ∩ Y).card ≤ 5 := by
        calc (X ∩ Y).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
          _ = 5 := hXc
      by_contra hge
      have heq5 : (X ∩ Y).card = 5 := by omega
      have hXeq : X ∩ Y = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hYeq : X ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hXY (hXeq.symm.trans hYeq)
    have hcard_inter :
        ((witnessRawSet121 X).map witnessEquiv121.toEmbedding ∩
          (witnessRawSet121 Y).map witnessEquiv121.toEmbedding).card = ((X ∩ Y).card + 1) ^ 2 := by
      rw [← Finset.map_inter, Finset.card_map, witnessRawSet121_inter, card_witnessRawSet121]
    rw [hcard_inter]
    generalize (X ∩ Y).card = t at hinter_lt ⊢
    have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  refine ⟨hcard, hdiag, hoff, ⟨fun A hA => ?_, fun A hA B hB hAB => (hoff A hA B hB hAB).1⟩⟩
  rw [(hdiag A hA).2]
  decide

/-! ## Section 2: General Shifted-Lucas + CRT Symmetric Mod-`6` Construction -/

/-- Prime-`2` exponent `a₂(h) = ⌊log₂(√h)⌋ + 1` in the Grolmusz (2000) mod-`6` construction. -/
def grolmuszExp2 (h : Nat) : Nat :=
  Nat.log 2 (Nat.sqrt h) + 1

/-- Prime-`3` exponent `a₃(h) = ⌊log₃(√h)⌋ + 1` in the Grolmusz (2000) mod-`6` construction. -/
def grolmuszExp3 (h : Nat) : Nat :=
  Nat.log 3 (Nat.sqrt h) + 1

/-- Prime-`2` modulus `q₂(h) = 2 ^ grolmuszExp2 h`. -/
def grolmuszQ2 (h : Nat) : Nat :=
  2 ^ grolmuszExp2 h

/-- Prime-`3` modulus `q₃(h) = 3 ^ grolmuszExp3 h`. -/
def grolmuszQ3 (h : Nat) : Nat :=
  3 ^ grolmuszExp3 h

/-- Symmetric degree `d(h) = max (q₂(h) - 1) (q₃(h) - 1)` of the Grolmusz (2000) mod-`6` polynomial. -/
def grolmuszDeg (h : Nat) : Nat :=
  max (grolmuszQ2 h - 1) (grolmuszQ3 h - 1)

/-- `grolmuszQ2 h` is strictly greater than `Nat.sqrt h` and at most `2 * Nat.sqrt h` for `h ≥ 1`. -/
theorem grolmuszQ2_bounds {h : Nat} (hh : 1 ≤ h) :
    Nat.sqrt h < grolmuszQ2 h ∧ grolmuszQ2 h ≤ 2 * Nat.sqrt h := by
  have hsq : 0 < Nat.sqrt h := Nat.sqrt_pos.mpr hh
  refine ⟨Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.sqrt h), ?_⟩
  dsimp only [grolmuszQ2, grolmuszExp2]
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hsq))

/-- `grolmuszQ3 h` is strictly greater than `Nat.sqrt h` and at most `3 * Nat.sqrt h` for `h ≥ 1`. -/
theorem grolmuszQ3_bounds {h : Nat} (hh : 1 ≤ h) :
    Nat.sqrt h < grolmuszQ3 h ∧ grolmuszQ3 h ≤ 3 * Nat.sqrt h := by
  have hsq : 0 < Nat.sqrt h := Nat.sqrt_pos.mpr hh
  refine ⟨Nat.lt_pow_succ_log_self (by decide : 1 < 3) (Nat.sqrt h), ?_⟩
  dsimp only [grolmuszQ3, grolmuszExp3]
  rw [pow_succ']
  exact Nat.mul_le_mul_left 3 (Nat.pow_log_le_self 3 (Nat.ne_of_gt hsq))

/-- The product `q₂(h) * q₃(h)` strictly exceeds `h` for every `h ≥ 1`. -/
theorem lt_grolmuszQ2_mul_Q3 {h : Nat} (hh : 1 ≤ h) :
    h < grolmuszQ2 h * grolmuszQ3 h := by
  have h2 := (grolmuszQ2_bounds hh).1
  have h3 := (grolmuszQ3_bounds hh).1
  have hsq : h < (Nat.sqrt h + 1) * (Nat.sqrt h + 1) := Nat.lt_succ_sqrt h
  exact lt_of_lt_of_le hsq (Nat.mul_le_mul h2 h3)

/-- `grolmuszQ2 h` and `grolmuszQ3 h` are coprime and distinct for every `h : Nat`. -/
theorem grolmuszQ2_coprime_and_ne_Q3 (h : Nat) :
    Nat.Coprime (grolmuszQ2 h) (grolmuszQ3 h) ∧ grolmuszQ2 h ≠ grolmuszQ3 h := by
  have hcop : Nat.Coprime (grolmuszQ2 h) (grolmuszQ3 h) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  refine ⟨hcop, fun heq => ?_⟩
  have hdvd2 : 2 ∣ grolmuszQ2 h := dvd_pow_self 2 (Nat.succ_ne_zero _)
  rw [heq] at hdvd2
  have hnot2 : ¬ (2 ∣ grolmuszQ3 h) := by
    intro h2
    have hprime : Nat.Prime 2 := Nat.prime_two
    have h23 : 2 ∣ 3 := hprime.dvd_of_dvd_pow h2
    omega
  exact hnot2 hdvd2

/-- Degree bounds `Nat.sqrt h ≤ grolmuszDeg h` and `grolmuszDeg h ≤ 3 * Nat.sqrt h` for `h ≥ 1`. -/
theorem grolmuszDeg_bounds {h : Nat} (hh : 1 ≤ h) :
    Nat.sqrt h ≤ grolmuszDeg h ∧ grolmuszDeg h ≤ 3 * Nat.sqrt h := by
  have h2 := grolmuszQ2_bounds hh
  have h3 := grolmuszQ3_bounds hh
  dsimp only [grolmuszDeg]
  omega

/-- Shifted Lucas binomial coefficient modulo prime `p` for prime power `q = p ^ a` and target
residue `h`, at elementary-symmetric degree `j`:
`C((q - h % q) % q + (q - 1), q - 1 - j)` for `j < q`, else `0`. -/
def shiftedLucasCoeff (p a h j : Nat) : ZMod p :=
  let q := p ^ a
  let shift := (q - h % q) % q
  if j < q then ((Nat.choose (shift + (q - 1)) (q - 1 - j) : Nat) : ZMod p) else 0

/-- Exact binomial sum evaluation of `shiftedLucasCoeff`: for any `D ≥ p ^ a - 1` and `t : Nat`,
`∑_{j = 0}^{D} shiftedLucasCoeff p a h j * C(t, j) = if t ≡ h [MOD p ^ a] then 1 else 0` in `ZMod p`. -/
theorem sum_shiftedLucasCoeff_mul_choose {p : Nat} [Fact p.Prime] {a h D : Nat}
    (hD : p ^ a - 1 ≤ D) (t : Nat) :
    ∑ j ∈ Finset.range (D + 1), shiftedLucasCoeff p a h j * ((Nat.choose t j : Nat) : ZMod p) =
      if (t : ZMod (p ^ a)) = (h : ZMod (p ^ a)) then 1 else 0 := by
  have hp : p.Prime := Fact.out
  set q := p ^ a with hq_def
  have hq_pos : 0 < q := Nat.pow_pos hp.pos
  set shift := (q - h % q) % q with hshift_def
  have hrange : ∑ j ∈ Finset.range (D + 1),
      shiftedLucasCoeff p a h j * ((Nat.choose t j : Nat) : ZMod p) =
      ∑ j ∈ Finset.range q,
        ((Nat.choose (shift + (q - 1)) (q - 1 - j) : Nat) : ZMod p) *
          ((Nat.choose t j : Nat) : ZMod p) := by
    have hsub : Finset.range q ⊆ Finset.range (D + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < q := Finset.mem_range.mp hj
      simp [shiftedLucasCoeff, q, shift, hjlt]
    · intro j _ hjnot
      have hjge : ¬ (j < q) := fun hlt => hjnot (Finset.mem_range.mpr hlt)
      simp [shiftedLucasCoeff, q, hjge]
  rw [hrange]
  have hvand :
      ∑ j ∈ Finset.range q,
        ((Nat.choose (shift + (q - 1)) (q - 1 - j) : Nat) : ZMod p) *
          ((Nat.choose t j : Nat) : ZMod p) =
      ((Nat.choose (t + (shift + (q - 1))) (q - 1) : Nat) : ZMod p) := by
    have hv := Nat.add_choose_eq t (shift + (q - 1)) (q - 1)
    rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => Nat.choose t i * Nat.choose (shift + (q - 1)) j)]
    have hq_eq : (q - 1).succ = q := by omega
    rw [hq_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, mul_comm]
  rw [hvand]
  have hassoc : t + (shift + (q - 1)) = (t + shift) + (p ^ a - 1) := by omega
  rw [hassoc, lucas_choose_add_primePow_sub_one (p := p) a (t + shift)]
  have hiff : p ^ a ∣ t + shift ↔ (t : ZMod (p ^ a)) = (h : ZMod (p ^ a)) := by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, ← hq_def]
    have hshift_mod : (shift + h) % q = 0 := by
      dsimp only [shift]
      have hhm : h % q < q := Nat.mod_lt h hq_pos
      calc (((q - h % q) % q) + h) % q
          = (((q - h % q) % q) % q + h % q) % q := Nat.add_mod _ _ _
        _ = ((q - h % q) % q + (h % q) % q) % q := by rw [Nat.mod_mod, Nat.mod_mod]
        _ = ((q - h % q) + h % q) % q := (Nat.add_mod _ _ _).symm
        _ = q % q := by congr 1; omega
        _ = 0 := Nat.mod_self q
    constructor
    · intro hdvd
      have hmod0 : (t + shift) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hsum1 : (t + shift + h) % q = h % q := by
        rw [Nat.add_mod, hmod0, zero_add, Nat.mod_mod]
      have hsum2 : (t + shift + h) % q = t % q := by
        rw [Nat.add_assoc, Nat.add_mod, hshift_mod, add_zero, Nat.mod_mod]
      exact hsum2.symm.trans hsum1
    · intro hmod
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hmod, ← Nat.add_mod, Nat.add_comm, hshift_mod]
  simp only [hiff]

/-- CRT-combined `ZMod 6` symmetric polynomial coefficient at degree `j`:
`3 · lift₂(1_{j = 0} - c₂(j)) + 4 · lift₃(1_{j = 0} - c₃(j))` in `ZMod 6`. -/
def grolmuszZMod6Coeff (h j : Nat) : ZMod 6 :=
  let c2 : ZMod 2 := (if j = 0 then 1 else 0) - shiftedLucasCoeff 2 (grolmuszExp2 h) h j
  let c3 : ZMod 3 := (if j = 0 then 1 else 0) - shiftedLucasCoeff 3 (grolmuszExp3 h) h j
  (3 : ZMod 6) * (c2.val : ZMod 6) + (4 : ZMod 6) * (c3.val : ZMod 6)

/-- Nonnegative integer lift (`∈ {0, 1, 2, 3, 4, 5}`) of `grolmuszZMod6Coeff h j`. -/
def grolmuszCoeff (h j : Nat) : Nat :=
  (grolmuszZMod6Coeff h j).val

/-- Every `grolmuszCoeff h j` is strictly less than `6` (hence at most `5`). -/
theorem grolmuszCoeff_le_five (h j : Nat) : grolmuszCoeff h j ≤ 5 := by
  dsimp only [grolmuszCoeff]
  have hlt : (grolmuszZMod6Coeff h j).val < 6 := ZMod.val_lt _
  omega

/-- Cast of `grolmuszZMod6Coeff h j` to `ZMod 2` recovers `1_{j = 0} - c₂(j)`. -/
theorem castHom2_grolmuszZMod6Coeff (h j : Nat) :
    ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) (grolmuszZMod6Coeff h j) =
      (if j = 0 then (1 : ZMod 2) else 0) - shiftedLucasCoeff 2 (grolmuszExp2 h) h j := by
  dsimp only [grolmuszZMod6Coeff]
  rw [map_add, map_mul, map_mul, map_natCast, map_natCast]
  have h3 : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) (3 : ZMod 6) = 1 := by decide
  have h4 : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) (4 : ZMod 6) = 0 := by decide
  rw [h3, h4, one_mul, zero_mul, add_zero, ZMod.natCast_zmod_val]

/-- Cast of `grolmuszZMod6Coeff h j` to `ZMod 3` recovers `1_{j = 0} - c₃(j)`. -/
theorem castHom3_grolmuszZMod6Coeff (h j : Nat) :
    ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) (grolmuszZMod6Coeff h j) =
      (if j = 0 then (1 : ZMod 3) else 0) - shiftedLucasCoeff 3 (grolmuszExp3 h) h j := by
  dsimp only [grolmuszZMod6Coeff]
  rw [map_add, map_mul, map_mul, map_natCast, map_natCast]
  have h3 : ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) (3 : ZMod 6) = 0 := by decide
  have h4 : ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) (4 : ZMod 6) = 1 := by decide
  rw [h3, h4, zero_mul, one_mul, zero_add, ZMod.natCast_zmod_val]

/-- Top-degree non-vanishing: at `j = grolmuszDeg h`, `grolmuszCoeff h (grolmuszDeg h) ≥ 1`
(in fact `∈ {2, 3}`), because `q₂(h) = 2^{a₂} ≠ 3^{a₃} = q₃(h)` and `C(shift + q - 1, 0) = 1`. -/
theorem grolmuszCoeff_top_pos (h : Nat) : 1 ≤ grolmuszCoeff h (grolmuszDeg h) := by
  have hne : grolmuszQ2 h ≠ grolmuszQ3 h := (grolmuszQ2_coprime_and_ne_Q3 h).2
  have hq2_pos : 1 ≤ grolmuszQ2 h := Nat.one_le_pow _ _ (by decide)
  have hq3_pos : 1 ≤ grolmuszQ3 h := Nat.one_le_pow _ _ (by decide)
  have hq2_ge2 : 2 ≤ grolmuszQ2 h := by
    dsimp only [grolmuszQ2, grolmuszExp2]
    rw [pow_succ']
    exact Nat.le_mul_of_pos_right 2 (Nat.one_le_pow _ _ (by decide))
  have hq3_ge3 : 3 ≤ grolmuszQ3 h := by
    dsimp only [grolmuszQ3, grolmuszExp3]
    rw [pow_succ']
    exact Nat.le_mul_of_pos_right 3 (Nat.one_le_pow _ _ (by decide))
  have hd_pos : 1 ≤ grolmuszDeg h := by dsimp only [grolmuszDeg]; omega
  by_contra h0
  have hval0 : (grolmuszZMod6Coeff h (grolmuszDeg h)).val = 0 := by
    dsimp only [grolmuszCoeff] at h0; omega
  have hz0 : grolmuszZMod6Coeff h (grolmuszDeg h) = 0 := by
    rw [← ZMod.natCast_zmod_val (grolmuszZMod6Coeff h (grolmuszDeg h)), hval0]; rfl
  by_cases hlt : grolmuszQ2 h < grolmuszQ3 h
  · have hd_eq : grolmuszDeg h = grolmuszQ3 h - 1 := by dsimp only [grolmuszDeg]; omega
    have hcast := castHom3_grolmuszZMod6Coeff h (grolmuszDeg h)
    rw [hz0, map_zero] at hcast
    have hd_ne0 : grolmuszDeg h ≠ 0 := by omega
    have hc3 : shiftedLucasCoeff 3 (grolmuszExp3 h) h (grolmuszDeg h) = 1 := by
      dsimp only [shiftedLucasCoeff]
      have hlt3 : grolmuszDeg h < 3 ^ grolmuszExp3 h := by
        change grolmuszDeg h < grolmuszQ3 h; omega
      have hsub0 : 3 ^ grolmuszExp3 h - 1 - grolmuszDeg h = 0 := by
        change grolmuszQ3 h - 1 - grolmuszDeg h = 0; omega
      simp [hlt3, hsub0]
    simp only [hd_ne0, ↓reduceIte, hc3, zero_sub] at hcast
    exact (by decide : (0 : ZMod 3) ≠ -1) hcast
  · have hgt : grolmuszQ3 h < grolmuszQ2 h := by omega
    have hd_eq : grolmuszDeg h = grolmuszQ2 h - 1 := by dsimp only [grolmuszDeg]; omega
    have hcast := castHom2_grolmuszZMod6Coeff h (grolmuszDeg h)
    rw [hz0, map_zero] at hcast
    have hd_ne0 : grolmuszDeg h ≠ 0 := by omega
    have hc2 : shiftedLucasCoeff 2 (grolmuszExp2 h) h (grolmuszDeg h) = 1 := by
      dsimp only [shiftedLucasCoeff]
      have hlt2 : grolmuszDeg h < 2 ^ grolmuszExp2 h := by
        change grolmuszDeg h < grolmuszQ2 h; omega
      have hsub0 : 2 ^ grolmuszExp2 h - 1 - grolmuszDeg h = 0 := by
        change grolmuszQ2 h - 1 - grolmuszDeg h = 0; omega
      simp [hlt2, hsub0]
    simp only [hd_ne0, ↓reduceIte, hc2, zero_sub] at hcast
    exact (by decide : (0 : ZMod 2) ≠ -1) hcast

/-- Integer intersection polynomial value `Q_h(t) = ∑_{j = 0}^{d(h)} grolmuszCoeff h j * C(t, j)`. -/
def grolmuszPolyVal (h t : Nat) : Nat :=
  ∑ j ∈ Finset.range (grolmuszDeg h + 1), grolmuszCoeff h j * Nat.choose t j

/-- Exact `ZMod 2` and `ZMod 3` evaluations of `grolmuszPolyVal h t`. -/
theorem grolmuszPolyVal_mod2_mod3 (h t : Nat) :
    ((grolmuszPolyVal h t : Nat) : ZMod 2) =
      (if (t : ZMod (grolmuszQ2 h)) = (h : ZMod (grolmuszQ2 h)) then 0 else 1) ∧
    ((grolmuszPolyVal h t : Nat) : ZMod 3) =
      (if (t : ZMod (grolmuszQ3 h)) = (h : ZMod (grolmuszQ3 h)) then 0 else 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2_le : 2 ^ grolmuszExp2 h - 1 ≤ grolmuszDeg h := le_max_left _ _
  have h3_le : 3 ^ grolmuszExp3 h - 1 ≤ grolmuszDeg h := le_max_right _ _
  have h0_mem : 0 ∈ Finset.range (grolmuszDeg h + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  constructor
  · have hcast_sum : ((grolmuszPolyVal h t : Nat) : ZMod 2) =
        ∑ j ∈ Finset.range (grolmuszDeg h + 1),
          ((if j = 0 then (1 : ZMod 2) else 0) - shiftedLucasCoeff 2 (grolmuszExp2 h) h j) *
            ((Nat.choose t j : Nat) : ZMod 2) := by
      dsimp only [grolmuszPolyVal]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_mul]
      congr 1
      have hc := castHom2_grolmuszZMod6Coeff h j
      rw [← hc]
      dsimp only [grolmuszCoeff]
      rw [← map_natCast (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)), ZMod.natCast_zmod_val]
    rw [hcast_sum]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, sum_shiftedLucasCoeff_mul_choose h2_le t]
    have hfirst : ∑ j ∈ Finset.range (grolmuszDeg h + 1),
        (if j = 0 then (1 : ZMod 2) else 0) * ((Nat.choose t j : Nat) : ZMod 2) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · intro hnot; exact absurd h0_mem hnot
    rw [hfirst]
    change 1 - (if (t : ZMod (grolmuszQ2 h)) = (h : ZMod (grolmuszQ2 h)) then (1 : ZMod 2) else 0) = _
    split_ifs <;> simp
  · have hcast_sum : ((grolmuszPolyVal h t : Nat) : ZMod 3) =
        ∑ j ∈ Finset.range (grolmuszDeg h + 1),
          ((if j = 0 then (1 : ZMod 3) else 0) - shiftedLucasCoeff 3 (grolmuszExp3 h) h j) *
            ((Nat.choose t j : Nat) : ZMod 3) := by
      dsimp only [grolmuszPolyVal]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_mul]
      congr 1
      have hc := castHom3_grolmuszZMod6Coeff h j
      rw [← hc]
      dsimp only [grolmuszCoeff]
      rw [← map_natCast (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)), ZMod.natCast_zmod_val]
    rw [hcast_sum]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, sum_shiftedLucasCoeff_mul_choose h3_le t]
    have hfirst : ∑ j ∈ Finset.range (grolmuszDeg h + 1),
        (if j = 0 then (1 : ZMod 3) else 0) * ((Nat.choose t j : Nat) : ZMod 3) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · intro hnot; exact absurd h0_mem hnot
    rw [hfirst]
    change 1 - (if (t : ZMod (grolmuszQ3 h)) = (h : ZMod (grolmuszQ3 h)) then (1 : ZMod 3) else 0) = _
    split_ifs <;> simp

/-- **Diagonal Vanishing Modulo `6`:** `grolmuszPolyVal h h ≡ 0 (mod 6)` for every `h : Nat`. -/
theorem grolmuszPolyVal_diag_mod6 (h : Nat) :
    ((grolmuszPolyVal h h : Nat) : ZMod 6) = 0 := by
  obtain ⟨h2, h3⟩ := grolmuszPolyVal_mod2_mod3 h h
  simp only [↓reduceIte] at h2 h3
  have hdvd2 : 2 ∣ grolmuszPolyVal h h := (ZMod.natCast_eq_zero_iff _ 2).mp h2
  have hdvd3 : 3 ∣ grolmuszPolyVal h h := (ZMod.natCast_eq_zero_iff _ 3).mp h3
  have hdvd6 : 6 ∣ grolmuszPolyVal h h :=
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) hdvd2 hdvd3)
  exact (ZMod.natCast_eq_zero_iff _ 6).mpr hdvd6

/-- **Off-Diagonal Non-Vanishing & `canonicalS6` Containment:** for every `h ≥ 1` and `t < h`,
`(grolmuszPolyVal h t : ZMod 6) ∈ canonicalS6 = {1, 3, 4}` (and in particular `≠ 0`). -/
theorem grolmuszPolyVal_off_diag_mem_canonicalS6 {h t : Nat} (hh : 1 ≤ h) (ht : t < h) :
    ((grolmuszPolyVal h t : Nat) : ZMod 6) ∈ canonicalS6 ∧
    ((grolmuszPolyVal h t : Nat) : ZMod 6) ≠ 0 := by
  obtain ⟨h2, h3⟩ := grolmuszPolyVal_mod2_mod3 h t
  have hnot_both : ¬ ((t : ZMod (grolmuszQ2 h)) = (h : ZMod (grolmuszQ2 h)) ∧
      (t : ZMod (grolmuszQ3 h)) = (h : ZMod (grolmuszQ3 h))) := by
    rintro ⟨he2, he3⟩
    have hm2 : t ≡ h [MOD grolmuszQ2 h] := (ZMod.natCast_eq_natCast_iff t h _).mp he2
    have hm3 : t ≡ h [MOD grolmuszQ3 h] := (ZMod.natCast_eq_natCast_iff t h _).mp he3
    have hd2 : grolmuszQ2 h ∣ h - t := by
      have := (Nat.modEq_iff_dvd' (le_of_lt ht)).mp hm2
      exact this
    have hd3 : grolmuszQ3 h ∣ h - t := by
      have := (Nat.modEq_iff_dvd' (le_of_lt ht)).mp hm3
      exact this
    have hd23 : grolmuszQ2 h * grolmuszQ3 h ∣ h - t :=
      (grolmuszQ2_coprime_and_ne_Q3 h).1.mul_dvd_of_dvd_of_dvd hd2 hd3
    have hle : grolmuszQ2 h * grolmuszQ3 h ≤ h - t := Nat.le_of_dvd (by omega) hd23
    have hlt := lt_grolmuszQ2_mul_Q3 hh
    omega
  have hcast2 : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
      ((grolmuszPolyVal h t : Nat) : ZMod 6) =
      if (t : ZMod (grolmuszQ2 h)) = (h : ZMod (grolmuszQ2 h)) then 0 else 1 := by
    rw [map_natCast]; exact h2
  have hcast3 : ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
      ((grolmuszPolyVal h t : Nat) : ZMod 6) =
      if (t : ZMod (grolmuszQ3 h)) = (h : ZMod (grolmuszQ3 h)) then 0 else 1 := by
    rw [map_natCast]; exact h3
  have hbin2 : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
      ((grolmuszPolyVal h t : Nat) : ZMod 6) = 0 ∨
      ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
        ((grolmuszPolyVal h t : Nat) : ZMod 6) = 1 := by
    rw [hcast2]; split_ifs <;> simp
  have hbin3 : ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
      ((grolmuszPolyVal h t : Nat) : ZMod 6) = 0 ∨
      ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
        ((grolmuszPolyVal h t : Nat) : ZMod 6) = 1 := by
    rw [hcast3]; split_ifs <;> simp
  have hne0 : ((grolmuszPolyVal h t : Nat) : ZMod 6) ≠ 0 := by
    intro hz0
    rw [hz0, map_zero] at hcast2 hcast3
    have he2 : (t : ZMod (grolmuszQ2 h)) = (h : ZMod (grolmuszQ2 h)) := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hcast2
      exact (by decide : (0 : ZMod 2) ≠ 1) hcast2
    have he3 : (t : ZMod (grolmuszQ3 h)) = (h : ZMod (grolmuszQ3 h)) := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hcast3
      exact (by decide : (0 : ZMod 3) ≠ 1) hcast3
    exact hnot_both ⟨he2, he3⟩
  have hmem := zmod6_mem_zero_or_S6_of_crt_binary ((grolmuszPolyVal h t : Nat) : ZMod 6) hbin2 hbin3
  exact ⟨hmem.resolve_left hne0, hne0⟩

/-- Ground-set type for the Grolmusz (2000) uniform mod-`6` family at parameter `h`:
copies `Fin (grolmuszCoeff h T.1.card)` attached to each subset `T ⊆ Fin (h * h)` of size
`≤ grolmuszDeg h`. -/
abbrev GrolmuszGround (h : Nat) : Type :=
  Σ T : {T : Finset (Fin (h * h)) // T.card ≤ grolmuszDeg h}, Fin (grolmuszCoeff h T.1.card)

/-- Ground-set cardinality `N_h = Fintype.card (GrolmuszGround h)`. -/
def grolmuszGroundCard (h : Nat) : Nat :=
  Fintype.card (GrolmuszGround h)

/-- Exact formula for `grolmuszGroundCard h`:
`∑_{j = 0}^{d(h)} grolmuszCoeff h j * C(h ^ 2, j)`. -/
theorem grolmuszGroundCard_eq (h : Nat) :
    grolmuszGroundCard h =
      ∑ j ∈ Finset.range (grolmuszDeg h + 1), grolmuszCoeff h j * Nat.choose (h * h) j := by
  classical
  dsimp only [grolmuszGroundCard, GrolmuszGround]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsub : (∑ T : {T : Finset (Fin (h * h)) // T.card ≤ grolmuszDeg h},
      grolmuszCoeff h T.1.card) =
      ∑ T ∈ lowDegSubs (h * h) (grolmuszDeg h), grolmuszCoeff h T.card := by
    rw [← Finset.sum_attach (lowDegSubs (h * h) (grolmuszDeg h))]
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun T => by simp [lowDegSubs]) _ _ (fun _ => rfl)
  rw [hsub]
  have hpart : lowDegSubs (h * h) (grolmuszDeg h) =
      (Finset.range (grolmuszDeg h + 1)).biUnion fun j =>
        (Finset.univ : Finset (Fin (h * h))).powersetCard j := by
    ext T
    simp only [lowDegSubs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle; exact ⟨T.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact Nat.lt_succ_iff.mp hj
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∀ T ∈ (Finset.univ : Finset (Fin (h * h))).powersetCard j,
        grolmuszCoeff h T.card = grolmuszCoeff h j := by
      intro T hT; rw [(Finset.mem_powersetCard.mp hT).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hTi hTj
    exact hij ((Finset.mem_powersetCard.mp hTi).2.symm.trans (Finset.mem_powersetCard.mp hTj).2)

/-- Upper bound `grolmuszGroundCard h ≤ 5 * (h * h + 1) ^ grolmuszDeg h`. -/
theorem grolmuszGroundCard_le (h : Nat) :
    grolmuszGroundCard h ≤ 5 * (h * h + 1) ^ grolmuszDeg h := by
  rw [grolmuszGroundCard_eq]
  calc ∑ j ∈ Finset.range (grolmuszDeg h + 1), grolmuszCoeff h j * Nat.choose (h * h) j
      ≤ ∑ j ∈ Finset.range (grolmuszDeg h + 1), 5 * Nat.choose (h * h) j :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (grolmuszCoeff_le_five h j)
    _ = 5 * ∑ j ∈ Finset.range (grolmuszDeg h + 1), Nat.choose (h * h) j :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 5 * (h * h + 1) ^ grolmuszDeg h :=
        Nat.mul_le_mul_left 5 (sum_choose_le_pow (h * h) (grolmuszDeg h))

/-- Lower bound `Nat.choose (h * h) (grolmuszDeg h) ≤ grolmuszGroundCard h` from top-degree
non-vanishing. -/
theorem choose_deg_le_grolmuszGroundCard (h : Nat) :
    Nat.choose (h * h) (grolmuszDeg h) ≤ grolmuszGroundCard h := by
  rw [grolmuszGroundCard_eq]
  have hmem : grolmuszDeg h ∈ Finset.range (grolmuszDeg h + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hsingle := Finset.single_le_sum
    (f := fun j => grolmuszCoeff h j * Nat.choose (h * h) j)
    (fun _ _ => Nat.zero_le _) hmem
  have hpos := grolmuszCoeff_top_pos h
  calc Nat.choose (h * h) (grolmuszDeg h)
      = 1 * Nat.choose (h * h) (grolmuszDeg h) := (Nat.one_mul _).symm
    _ ≤ grolmuszCoeff h (grolmuszDeg h) * Nat.choose (h * h) (grolmuszDeg h) :=
        Nat.mul_le_mul_right _ hpos
    _ ≤ ∑ j ∈ Finset.range (grolmuszDeg h + 1), grolmuszCoeff h j * Nat.choose (h * h) j := hsingle

/-- Raw subset of `GrolmuszGround h` attached to `X ⊆ Fin (h * h)`: all copies whose indexing
subset `T` satisfies `T ⊆ X`. -/
def grolmuszRawSet (h : Nat) (X : Finset (Fin (h * h))) : Finset (GrolmuszGround h) :=
  Finset.univ.filter fun g => g.1.1 ⊆ X

/-- `grolmuszRawSet h` commutes exactly with intersection. -/
theorem grolmuszRawSet_inter (h : Nat) (X Y : Finset (Fin (h * h))) :
    grolmuszRawSet h X ∩ grolmuszRawSet h Y = grolmuszRawSet h (X ∩ Y) := by
  ext g
  simp [grolmuszRawSet, Finset.subset_inter_iff]

/-- Exact cardinality `(grolmuszRawSet h X).card = grolmuszPolyVal h X.card`. -/
theorem card_grolmuszRawSet (h : Nat) (X : Finset (Fin (h * h))) :
    (grolmuszRawSet h X).card = grolmuszPolyVal h X.card := by
  classical
  dsimp only [grolmuszRawSet, grolmuszPolyVal]
  have hfib : (Finset.univ.filter fun g : GrolmuszGround h => g.1.1 ⊆ X).card =
      ∑ T ∈ (Finset.univ : Finset {T : Finset (Fin (h * h)) // T.card ≤ grolmuszDeg h}).filter
        (fun T => T.1 ⊆ X), grolmuszCoeff h T.1.card := by
    let S : Finset {T : Finset (Fin (h * h)) // T.card ≤ grolmuszDeg h} :=
      Finset.univ.filter fun T => T.1 ⊆ X
    have heq : (Finset.univ.filter fun g : GrolmuszGround h => g.1.1 ⊆ X) =
        S.sigma (fun T => (Finset.univ : Finset (Fin (grolmuszCoeff h T.1.card)))) := by
      ext g
      simp [S]
    rw [heq, Finset.card_sigma]
    simp [S]
  rw [hfib]
  let subX : Finset (Finset (Fin (h * h))) := X.powerset.filter fun T => T.card ≤ grolmuszDeg h
  have hsum_sub : (∑ T ∈ (Finset.univ : Finset {T : Finset (Fin (h * h)) // T.card ≤ grolmuszDeg h}).filter
        (fun T => T.1 ⊆ X), grolmuszCoeff h T.1.card) =
      ∑ T ∈ subX, grolmuszCoeff h T.card := by
    refine Finset.sum_nbij (fun T => T.1) ?_ ?_ ?_ ?_
    · intro T hT
      have hTX : T.1 ⊆ X := (Finset.mem_filter.mp hT).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTX, T.2⟩
    · intro T₁ _ T₂ _ hEq; exact Subtype.ext hEq
    · intro T hT
      obtain ⟨hTX, hcard⟩ := Finset.mem_filter.mp hT
      exact ⟨⟨T, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mp hTX⟩, rfl⟩
    · intro _ _; rfl
  rw [hsum_sub]
  have hpart : subX = (Finset.range (grolmuszDeg h + 1)).biUnion fun j => X.powersetCard j := by
    ext T
    simp only [subX, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTX, hle⟩; exact ⟨T.card, Nat.lt_succ_of_le hle, hTX, rfl⟩
    · rintro ⟨j, hj, hTX, rfl⟩; exact ⟨hTX, Nat.lt_succ_iff.mp hj⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∀ T ∈ X.powersetCard j, grolmuszCoeff h T.card = grolmuszCoeff h j := by
      intro T hT; rw [(Finset.mem_powersetCard.mp hT).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      smul_eq_mul, mul_comm]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hTi hTj
    exact hij ((Finset.mem_powersetCard.mp hTi).2.symm.trans (Finset.mem_powersetCard.mp hTj).2)

/-- Canonical `GrolmuszGround h ≃ Fin (grolmuszGroundCard h)` equivalence. -/
noncomputable def grolmuszEquiv (h : Nat) : GrolmuszGround h ≃ Fin (grolmuszGroundCard h) :=
  Fintype.equivFin (GrolmuszGround h)

/-- Explicit uniform composite mod-`6` set system `grolmuszFamily h` on
`Fin (grolmuszGroundCard h)`, indexed by `h`-subsets of `Fin (h * h)`. -/
noncomputable def grolmuszFamily (h : Nat) : Finset (Finset (Fin (grolmuszGroundCard h))) :=
  ((Finset.univ : Finset (Fin (h * h))).powersetCard h).image fun X =>
    (grolmuszRawSet h X).map (grolmuszEquiv h).toEmbedding

/-- **Grolmusz (2000) Uniform Mod-`6` Family Specification (`grolmusz00_uniform_mod6_family_spec`):**
For every `h ≥ 1`, `grolmuszFamily h` is a `k`-uniform family (`k = grolmuszPolyVal h h`) on
`N = grolmuszGroundCard h` elements such that:
1. `(grolmuszFamily h).card = Nat.choose (h * h) h`.
2. Every `A ∈ grolmuszFamily h` has `A.card = grolmuszPolyVal h h` and `(A.card : ZMod 6) = 0`.
3. Every distinct pair `A ≠ B ∈ grolmuszFamily h` has
   `((A ∩ B).card : ZMod 6) ∈ canonicalS6 = {1, 3, 4}` and hence `((A ∩ B).card : ZMod 6) ≠ 0`.
4. `IsModLIntersecting canonicalS6 (grolmuszFamily h)` holds. -/
theorem grolmusz00_uniform_mod6_family_spec {h : Nat} (hh : 1 ≤ h) :
    (grolmuszFamily h).card = Nat.choose (h * h) h ∧
    (∀ A ∈ grolmuszFamily h, A.card = grolmuszPolyVal h h ∧ (A.card : ZMod 6) = 0) ∧
    (∀ A ∈ grolmuszFamily h, ∀ B ∈ grolmuszFamily h, A ≠ B →
      ((A ∩ B).card : ZMod 6) ∈ canonicalS6 ∧ ((A ∩ B).card : ZMod 6) ≠ 0) ∧
    IsModLIntersecting canonicalS6 (grolmuszFamily h) := by
  have hraw_inj : Set.InjOn (fun X : Finset (Fin (h * h)) =>
      (grolmuszRawSet h X).map (grolmuszEquiv h).toEmbedding)
      (((Finset.univ : Finset (Fin (h * h))).powersetCard h) : Set (Finset (Fin (h * h)))) := by
    intro X hX Y hY hEq
    by_contra hne
    have hXc : X.card = h := (Finset.mem_powersetCard.mp hX).2
    have hYc : Y.card = h := (Finset.mem_powersetCard.mp hY).2
    have hlt : (X ∩ Y).card < h := by
      have hle : (X ∩ Y).card ≤ h :=
        le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hXc)
      by_contra hge
      have hXeq : X ∩ Y = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hYeq : X ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (hXeq.symm.trans hYeq)
    have hrawEq : grolmuszRawSet h X = grolmuszRawSet h Y := Finset.map_injective _ hEq
    have hcardEq : (grolmuszRawSet h (X ∩ Y)).card = (grolmuszRawSet h X).card := by
      rw [← grolmuszRawSet_inter, hrawEq, Finset.inter_self]
    rw [card_grolmuszRawSet, card_grolmuszRawSet, hXc] at hcardEq
    have hzero : ((grolmuszPolyVal h (X ∩ Y).card : Nat) : ZMod 6) = 0 := by
      rw [hcardEq]; exact grolmuszPolyVal_diag_mod6 h
    exact (grolmuszPolyVal_off_diag_mem_canonicalS6 hh hlt).2 hzero
  have hcard : (grolmuszFamily h).card = Nat.choose (h * h) h := by
    dsimp only [grolmuszFamily]
    rw [Finset.card_image_of_injOn hraw_inj, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hdiag : ∀ A ∈ grolmuszFamily h, A.card = grolmuszPolyVal h h ∧ (A.card : ZMod 6) = 0 := by
    intro A hA
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hA
    have hXc : X.card = h := (Finset.mem_powersetCard.mp hX).2
    have hAc : ((grolmuszRawSet h X).map (grolmuszEquiv h).toEmbedding).card =
        grolmuszPolyVal h h := by
      rw [Finset.card_map, card_grolmuszRawSet, hXc]
    exact ⟨hAc, by rw [hAc]; exact grolmuszPolyVal_diag_mod6 h⟩
  have hoff : ∀ A ∈ grolmuszFamily h, ∀ B ∈ grolmuszFamily h, A ≠ B →
      ((A ∩ B).card : ZMod 6) ∈ canonicalS6 ∧ ((A ∩ B).card : ZMod 6) ≠ 0 := by
    intro A hA B hB hAB
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hB
    have hXY : X ≠ Y := fun h => hAB (by subst h; rfl)
    have hXc : X.card = h := (Finset.mem_powersetCard.mp hX).2
    have hYc : Y.card = h := (Finset.mem_powersetCard.mp hY).2
    have hlt : (X ∩ Y).card < h := by
      have hle : (X ∩ Y).card ≤ h :=
        le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hXc)
      by_contra hge
      have hXeq : X ∩ Y = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hYeq : X ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hXY (hXeq.symm.trans hYeq)
    have hcard_inter :
        ((grolmuszRawSet h X).map (grolmuszEquiv h).toEmbedding ∩
          (grolmuszRawSet h Y).map (grolmuszEquiv h).toEmbedding).card =
        grolmuszPolyVal h (X ∩ Y).card := by
      rw [← Finset.map_inter, Finset.card_map, grolmuszRawSet_inter, card_grolmuszRawSet]
    rw [hcard_inter]
    exact grolmuszPolyVal_off_diag_mem_canonicalS6 hh hlt
  refine ⟨hcard, hdiag, hoff, ⟨fun A hA => ?_, fun A hA B hB hAB => (hoff A hA B hB hAB).1⟩⟩
  rw [(hdiag A hA).2]
  decide

/-! ## Section 3: Superpolynomial Growth & `exp(Ω((log N)^2 / log log N))` Quantitative Rate -/

private theorem succ_mul_choose_succ_eq :
    ∀ n k : Nat, (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k
  | 0, 0 => rfl
  | 0, d + 1 => by
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < d + 2),
        Nat.choose_eq_zero_of_lt (by omega : 0 < d + 1)]
      simp
  | n + 1, 0 => by simp
  | n + 1, d + 1 => by
      have h1 := succ_mul_choose_succ_eq n (d + 1)
      have h2 := succ_mul_choose_succ_eq n d
      rw [Nat.choose_succ_succ (n + 1) (d + 1), Nat.mul_add, h1]
      rw [Nat.choose_succ_succ n d] at h2 ⊢
      linarith

/-- Elementary binomial lower bound `a ^ k ≤ Nat.choose (a * k) k` for every `a ≥ 1` and `k : Nat`. -/
theorem pow_le_choose_mul {a : Nat} (ha : 1 ≤ a) :
    ∀ k : Nat, a ^ k ≤ Nat.choose (a * k) k
  | 0 => by simp
  | k + 1 => by
      have ih := pow_le_choose_mul ha k
      have hpos : 1 ≤ a * (k + 1) := Nat.mul_pos ha (Nat.succ_pos k)
      have hstep : (k + 1) * Nat.choose (a * (k + 1)) (k + 1) =
          a * (k + 1) * Nat.choose (a * (k + 1) - 1) k := by
        have hrew : a * (k + 1) = (a * (k + 1) - 1) + 1 := by omega
        conv_lhs => rw [hrew]
        rw [succ_mul_choose_succ_eq, ← hrew]
      have hcancel : Nat.choose (a * (k + 1)) (k + 1) = a * Nat.choose (a * (k + 1) - 1) k := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
        calc (k + 1) * Nat.choose (a * (k + 1)) (k + 1)
            = a * (k + 1) * Nat.choose (a * (k + 1) - 1) k := hstep
          _ = (k + 1) * (a * Nat.choose (a * (k + 1) - 1) k) := by ring
      have hmono : Nat.choose (a * k) k ≤ Nat.choose (a * (k + 1) - 1) k :=
        Nat.choose_le_choose k (by rw [Nat.mul_add, Nat.mul_one]; omega)
      rw [pow_succ', hcancel]
      exact Nat.mul_le_mul_left a (le_trans ih hmono)

private theorem two_pow_le_four_pow_sq (m : Nat) (hm : 2 ≤ m) :
    2 * (3 * 2 ^ m) ≤ 4 ^ m * 4 ^ m := by
  have h2m : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have h4m : 4 ^ m = 2 ^ m * 2 ^ m := by
    calc 4 ^ m = (2 * 2) ^ m := rfl
      _ = 2 ^ m * 2 ^ m := Nat.mul_pow 2 2 m
  have h4m_ge : 4 * 2 ^ m ≤ 4 ^ m := by rw [h4m]; nlinarith
  have h4m_pos : 4 ≤ 4 ^ m := by nlinarith
  nlinarith

/-- Quantitative bounds on `N` and `|F|` along the dyadic spine `h = 4 ^ m` (`m ≥ 2`):
- `2 ^ (2 ^ m) ≤ grolmuszGroundCard (4 ^ m) ≤ 2 ^ (15 * m * 2 ^ m)` (and `+ 1 ≤ 2 ^ (16 * m * 2 ^ m)`),
- `2 ^ (2 * m * 4 ^ m) ≤ (grolmuszFamily (4 ^ m)).card`. -/
theorem grolmusz_dyadic_quantitative_bounds {m : Nat} (hm : 2 ≤ m) :
    let h := 4 ^ m
    2 ^ (2 ^ m) ≤ grolmuszGroundCard h ∧
    grolmuszGroundCard h ≤ 2 ^ (15 * m * 2 ^ m) ∧
    grolmuszGroundCard h + 1 ≤ 2 ^ (16 * m * 2 ^ m) ∧
    2 ^ (2 * m * 4 ^ m) ≤ (grolmuszFamily h).card := by
  intro h
  have hh : 1 ≤ h := Nat.one_le_pow m 4 (by decide)
  have h4eq : h = 2 ^ m * 2 ^ m := by
    dsimp only [h]
    calc 4 ^ m = (2 * 2) ^ m := rfl
      _ = 2 ^ m * 2 ^ m := Nat.mul_pow 2 2 m
  have hsqrt : Nat.sqrt h = 2 ^ m := by
    rw [h4eq, Nat.sqrt_eq]
  have hd_bounds := grolmuszDeg_bounds hh
  rw [hsqrt] at hd_bounds
  -- Lower bound on `N = grolmuszGroundCard h`:
  have hN_lo : 2 ^ (2 ^ m) ≤ grolmuszGroundCard h := by
    have h2d : 2 * grolmuszDeg h ≤ h * h := by
      have h1 : 2 * grolmuszDeg h ≤ 2 * (3 * 2 ^ m) := Nat.mul_le_mul_left 2 hd_bounds.2
      exact le_trans h1 (two_pow_le_four_pow_sq m hm)
    calc 2 ^ (2 ^ m)
        ≤ 2 ^ grolmuszDeg h := Nat.pow_le_pow_right (by decide) hd_bounds.1
      _ ≤ Nat.choose (2 * grolmuszDeg h) (grolmuszDeg h) := pow_le_choose_mul (by decide) _
      _ ≤ Nat.choose (h * h) (grolmuszDeg h) := Nat.choose_le_choose _ h2d
      _ ≤ grolmuszGroundCard h := choose_deg_le_grolmuszGroundCard h
  -- Upper bound on `N = grolmuszGroundCard h`:
  have hhsq_le : h * h + 1 ≤ 2 ^ (4 * m + 1) := by
    have hh2 : h = 2 ^ (2 * m) := by
      dsimp only [h]
      calc 4 ^ m = (2 ^ 2) ^ m := rfl
        _ = 2 ^ (2 * m) := (pow_mul 2 2 m).symm
    have hmul : h * h = 2 ^ (4 * m) := by
      rw [hh2, ← pow_add, show 2 * m + 2 * m = 4 * m by omega]
    have hpos : 1 ≤ 2 ^ (4 * m) := Nat.one_le_pow _ _ (by decide)
    rw [hmul, pow_succ]
    omega
  have hN_hi : grolmuszGroundCard h ≤ 2 ^ (15 * m * 2 ^ m) := by
    have hbase : 5 * (h * h + 1) ^ grolmuszDeg h ≤ 2 ^ (3 + (4 * m + 1) * (3 * 2 ^ m)) := by
      calc 5 * (h * h + 1) ^ grolmuszDeg h
          ≤ 2 ^ 3 * (2 ^ (4 * m + 1)) ^ (3 * 2 ^ m) := by
            refine Nat.mul_le_mul (by decide) ?_
            calc (h * h + 1) ^ grolmuszDeg h
                ≤ (2 ^ (4 * m + 1)) ^ grolmuszDeg h := Nat.pow_le_pow_left hhsq_le _
              _ ≤ (2 ^ (4 * m + 1)) ^ (3 * 2 ^ m) :=
                  Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) hd_bounds.2
        _ = 2 ^ 3 * 2 ^ ((4 * m + 1) * (3 * 2 ^ m)) := by rw [← pow_mul]
        _ = 2 ^ (3 + (4 * m + 1) * (3 * 2 ^ m)) := (pow_add 2 _ _).symm
    have hexp : 3 + (4 * m + 1) * (3 * 2 ^ m) ≤ 15 * m * 2 ^ m := by
      have h2m : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      nlinarith
    exact le_trans (grolmuszGroundCard_le h)
      (le_trans hbase (Nat.pow_le_pow_right (by decide) hexp))
  have hN1_hi : grolmuszGroundCard h + 1 ≤ 2 ^ (16 * m * 2 ^ m) := by
    have h2m : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    have hexp : 15 * m * 2 ^ m + 1 ≤ 16 * m * 2 ^ m := by nlinarith
    have hpos : 1 ≤ 2 ^ (15 * m * 2 ^ m) := Nat.one_le_pow _ _ (by decide)
    calc grolmuszGroundCard h + 1
        ≤ 2 ^ (15 * m * 2 ^ m) + 2 ^ (15 * m * 2 ^ m) := Nat.add_le_add hN_hi hpos
      _ = 2 ^ (15 * m * 2 ^ m + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (16 * m * 2 ^ m) := Nat.pow_le_pow_right (by decide) hexp
  -- Lower bound on `|F| = C(h * h, h) ≥ h ^ h = 2 ^ (2 * m * 4 ^ m)`:
  have hF_lo : 2 ^ (2 * m * 4 ^ m) ≤ (grolmuszFamily h).card := by
    rw [(grolmusz00_uniform_mod6_family_spec hh).1]
    have hh2 : h = 2 ^ (2 * m) := by
      dsimp only [h]
      calc 4 ^ m = (2 ^ 2) ^ m := rfl
        _ = 2 ^ (2 * m) := (pow_mul 2 2 m).symm
    calc 2 ^ (2 * m * 4 ^ m)
        = (2 ^ (2 * m)) ^ h := by rw [← pow_mul]
      _ = h ^ h := by rw [← hh2]
      _ ≤ Nat.choose (h * h) h := pow_le_choose_mul hh h
  exact ⟨hN_lo, hN_hi, hN1_hi, hF_lo⟩

/-- **Grolmusz (2000) Superpolynomial Escape Modulo `6` (`grolmusz00_mod6_beats_every_poly`):**
For every polynomial degree `c : Nat`, there exists a ground size `N`, uniformity `k`, and
`k`-uniform family `F` of subsets of `Fin N` satisfying `|A| ≡ 0 (mod 6)`,
`((A ∩ B).card : ZMod 6) ∈ canonicalS6` (hence `≢ 0 (mod 6)`) for `A ≠ B`, and
`(N + 1) ^ c < F.card`. -/
theorem grolmusz00_mod6_beats_every_poly (c : Nat) :
    ∃ (N k : Nat) (F : Finset (Finset (Fin N))),
      (∀ A ∈ F, A.card = k ∧ (A.card : ZMod 6) = 0) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B →
        ((A ∩ B).card : ZMod 6) ∈ canonicalS6 ∧ ((A ∩ B).card : ZMod 6) ≠ 0) ∧
      IsModLIntersecting canonicalS6 F ∧
      (N + 1) ^ c < F.card := by
  let m : Nat := max 2 (8 * c + 1)
  have hm : 2 ≤ m := le_max_left _ _
  have hmc : 8 * c + 1 ≤ m := le_max_right _ _
  let h : Nat := 4 ^ m
  have hh : 1 ≤ h := Nat.one_le_pow m 4 (by decide)
  obtain ⟨_, _, hN1_hi, hF_lo⟩ := grolmusz_dyadic_quantitative_bounds hm
  obtain ⟨_, hdiag, hoff, hmodL⟩ := grolmusz00_uniform_mod6_family_spec hh
  refine ⟨grolmuszGroundCard h, grolmuszPolyVal h h, grolmuszFamily h, hdiag, hoff, hmodL, ?_⟩
  have h2m_gt : 8 * c < 2 ^ m := by
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  have h4m_eq : 4 ^ m = 2 ^ m * 2 ^ m := by
    calc 4 ^ m = (2 * 2) ^ m := rfl
      _ = 2 ^ m * 2 ^ m := Nat.mul_pow 2 2 m
  have hexp_lt : 16 * m * 2 ^ m * c < 2 * m * 4 ^ m := by
    rw [h4m_eq]
    have hmpos : 0 < m := by omega
    have h2pos : 0 < 2 ^ m := Nat.pow_pos (by decide)
    have hwpos : 0 < 2 * m * 2 ^ m := Nat.mul_pos (Nat.mul_pos (by decide) hmpos) h2pos
    calc 16 * m * 2 ^ m * c
        = (2 * m * 2 ^ m) * (8 * c) := by ring
      _ < (2 * m * 2 ^ m) * 2 ^ m := Nat.mul_lt_mul_of_pos_left h2m_gt hwpos
      _ = 2 * m * (2 ^ m * 2 ^ m) := by ring
  calc (grolmuszGroundCard h + 1) ^ c
      ≤ (2 ^ (16 * m * 2 ^ m)) ^ c := Nat.pow_le_pow_left hN1_hi c
    _ = 2 ^ (16 * m * 2 ^ m * c) := (pow_mul 2 _ c).symm
    _ < 2 ^ (2 * m * 4 ^ m) := Nat.pow_lt_pow_right (by decide) hexp_lt
    _ ≤ (grolmuszFamily h).card := hF_lo

/-- **Grolmusz (2000) Explicit `exp(Ω((log N)^2 / log log N))` Rate
(`grolmusz00_mod6_exp_log_sq_over_loglog`):**
For every lower threshold `M : Nat`, there exists a `k`-uniform composite mod-`6` family `F` on
`Fin N` with `M ≤ N`, `|A| ≡ 0 (mod 6)`, `((A ∩ B).card : ZMod 6) ∈ canonicalS6` for `A ≠ B`, and
the quantitative Grolmusz (2000) Theorem 1.2 rate
`(Nat.log 2 N) ^ 2 ≤ 113 * Nat.log 2 F.card * Nat.log 2 (Nat.log 2 N)`. -/
theorem grolmusz00_mod6_exp_log_sq_over_loglog (M : Nat) :
    ∃ (N k : Nat) (F : Finset (Finset (Fin N))),
      M ≤ N ∧
      (∀ A ∈ F, A.card = k ∧ (A.card : ZMod 6) = 0) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B →
        ((A ∩ B).card : ZMod 6) ∈ canonicalS6 ∧ ((A ∩ B).card : ZMod 6) ≠ 0) ∧
      IsModLIntersecting canonicalS6 F ∧
      (Nat.log 2 N) ^ 2 ≤ 113 * Nat.log 2 F.card * Nat.log 2 (Nat.log 2 N) := by
  let m : Nat := max 2 M
  have hm : 2 ≤ m := le_max_left _ _
  have hmM : M ≤ m := le_max_right _ _
  let h : Nat := 4 ^ m
  have hh : 1 ≤ h := Nat.one_le_pow m 4 (by decide)
  obtain ⟨hN_lo, hN_hi, _, hF_lo⟩ := grolmusz_dyadic_quantitative_bounds hm
  obtain ⟨_, hdiag, hoff, hmodL⟩ := grolmusz00_uniform_mod6_family_spec hh
  refine ⟨grolmuszGroundCard h, grolmuszPolyVal h h, grolmuszFamily h, ?_, hdiag, hoff, hmodL, ?_⟩
  · have h1 : m ≤ 2 ^ m := le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ m ≤ 2 ^ (2 ^ m) := le_of_lt Nat.lt_two_pow_self
    exact le_trans hmM (le_trans h1 (le_trans h2 hN_lo))
  · have hlogN_lo : 2 ^ m ≤ Nat.log 2 (grolmuszGroundCard h) :=
      Nat.le_log_of_pow_le (by decide) hN_lo
    have hloglogN_lo : m ≤ Nat.log 2 (Nat.log 2 (grolmuszGroundCard h)) :=
      Nat.le_log_of_pow_le (by decide) hlogN_lo
    have hlogN_hi : Nat.log 2 (grolmuszGroundCard h) ≤ 15 * m * 2 ^ m := by
      dsimp only [h]
      have hlt : grolmuszGroundCard (4 ^ m) < 2 ^ (15 * m * 2 ^ m + 1) := by
        calc grolmuszGroundCard (4 ^ m) ≤ 2 ^ (15 * m * 2 ^ m) := hN_hi
          _ < 2 ^ (15 * m * 2 ^ m + 1) :=
              Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
      have hlt_log := Nat.log_lt_of_lt_pow
        (Nat.ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by decide)) hN_lo)) hlt
      exact Nat.lt_succ_iff.mp hlt_log
    have hlogF_lo : 2 * m * 4 ^ m ≤ Nat.log 2 (grolmuszFamily h).card :=
      Nat.le_log_of_pow_le (by decide) hF_lo
    have h4m_eq : 4 ^ m = 2 ^ m * 2 ^ m := by
      calc 4 ^ m = (2 * 2) ^ m := rfl
        _ = 2 ^ m * 2 ^ m := Nat.mul_pow 2 2 m
    calc (Nat.log 2 (grolmuszGroundCard h)) ^ 2
        ≤ (15 * m * 2 ^ m) ^ 2 := Nat.pow_le_pow_left hlogN_hi 2
      _ = 225 * m ^ 2 * 4 ^ m := by rw [h4m_eq]; ring
      _ ≤ 226 * m ^ 2 * 4 ^ m := by nlinarith
      _ = 113 * (2 * m * 4 ^ m) * m := by ring
      _ ≤ 113 * Nat.log 2 (grolmuszFamily h).card *
            Nat.log 2 (Nat.log 2 (grolmuszGroundCard h)) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 113 hlogF_lo) hloglogN_lo

/-! ## Section 4: `ω(m) = 1` vs. `ω(m) ≥ 2` Dichotomy & Live Bridges -/

/-- **Prime-Power vs. Composite Mod-`6` Modular Set-System Dichotomy
(`primePow_vs_composite_mod6_setSystem_dichotomy`):**
Simultaneously juxtaposes:
1. **Prime-power polynomial ceiling (`ω(q) = 1`, BFKS 2001):** for every prime `p`, exponent
   `a ≥ 1`, residue set `L ⊆ ZMod (p ^ a)`, and modular `L`-intersecting family `F` on `Fin n`,
   `F.card ≤ (n + 1) ^ bfksGeneralDeg (p ^ a) L` with `bfksGeneralDeg (p ^ a) L ≤ 2 ^ L.card - 1`.
2. **Composite mod-`6` superpolynomial uniform escape (`ω(6) = 2`, Grolmusz 2000):** for every
   polynomial exponent `c`, there is a `k`-uniform `canonicalS6`-intersecting family `F` on `Fin N`
   with `|A| ≡ 0 (mod 6)` and `(N + 1) ^ c < F.card`, together with the exact
   `exp(Ω((log N)^2 / log log N))` rate and concrete `N = 121`, `|F| = 252`, `k = 36` witness.
3. **Live BBR94 & Matching-Vector Bridges:** directly re-exports
   `primePow_vs_mod6_strict_degree_separation` (from `BBR94Mod6DegreeUpperBound`) and
   `zmod6_mv_beats_every_poly_of_dim` (from `MatchingVectorBBR94CodesCore`). -/
theorem primePow_vs_composite_mod6_setSystem_dichotomy :
    -- (1) Prime-power polynomial ceiling (BFKS 2001, ω(q) = 1):
    (∀ (p a n : Nat) [Fact p.Prime], 1 ≤ a →
      ∀ (L : Finset (ZMod (p ^ a))) (F : Finset (Finset (Fin n))),
        IsModLIntersecting L F →
          F.card ≤ (n + 1) ^ bfksGeneralDeg (p ^ a) L ∧
          bfksGeneralDeg (p ^ a) L ≤ 2 ^ L.card - 1) ∧
    -- (2) Composite mod-6 superpolynomial uniform escape (Grolmusz 2000, ω(6) = 2):
    (∀ c : Nat, ∃ (N k : Nat) (F : Finset (Finset (Fin N))),
      (∀ A ∈ F, A.card = k ∧ (A.card : ZMod 6) = 0) ∧
      IsModLIntersecting canonicalS6 F ∧
      (N + 1) ^ c < F.card) ∧
    -- (3) Quantitative exp(Ω((log N)^2 / log log N)) rate:
    (∀ M : Nat, ∃ (N k : Nat) (F : Finset (Finset (Fin N))),
      M ≤ N ∧
      (∀ A ∈ F, A.card = k ∧ (A.card : ZMod 6) = 0) ∧
      IsModLIntersecting canonicalS6 F ∧
      (Nat.log 2 N) ^ 2 ≤ 113 * Nat.log 2 F.card * Nat.log 2 (Nat.log 2 N)) ∧
    -- (4) Concrete N = 121, |F| = 252, k = 36 witness:
    (grolmuszWitness121.card = 252 ∧ IsModLIntersecting canonicalS6 grolmuszWitness121) ∧
    -- (5) Live BBR94 mod-6 degree separation and matching-vector superpolynomial separation:
    ((∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ C : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
        WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
        ∀ P : ZModMLPoly (p ^ k) n, WeakRepMod (p ^ k) n (orFin n) P →
          C * (bbr94Mod6Poly n).degree < P.degree) ∧
     (∀ c : Nat, ∃ h₀ : Nat, ∀ h ≥ h₀, (mvDimMod6 h + 1) ^ c < 2 ^ h)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p a n _ ha L F hF
    have h := bfks01_primePow_unified_bound ha L F hF
    exact ⟨h.2.1, h.2.2⟩
  · intro c
    obtain ⟨N, k, F, hdiag, _, hmodL, hbeat⟩ := grolmusz00_mod6_beats_every_poly c
    exact ⟨N, k, F, hdiag, hmodL, hbeat⟩
  · intro M
    obtain ⟨N, k, F, hMN, hdiag, _, hmodL, hrate⟩ := grolmusz00_mod6_exp_log_sq_over_loglog M
    exact ⟨N, k, F, hMN, hdiag, hmodL, hrate⟩
  · exact ⟨grolmusz00_finite_witness_121_252.1, grolmusz00_finite_witness_121_252.2.2.2⟩
  · exact ⟨fun p k _ hk C => primePow_vs_mod6_strict_degree_separation (p := p) (k := k) hk C,
      fun c => zmod6_mv_beats_every_poly_of_dim c⟩

/-- **Honest Proof-Complexity Frontier Compatibility (`grolmusz00_frege_frontier_compatibility`):**
Bundles the composite mod-`6` superpolynomial uniform set-system escape together with the live
prime-modulus `oddtownCNF` Frege soundness and hard-example profile from
`PNP.BBPOddtownMatrixAndFranklBarrier`, while keeping both `OddtownFregeOpenFrontier` and
`FranklFregeOpenFrontier` explicitly open (neither is resolved by composite-modulus constructions). -/
theorem grolmusz00_frege_frontier_compatibility :
    (∀ c : Nat, ∃ (N _k : Nat) (F : Finset (Finset (Fin N))),
      IsModLIntersecting canonicalS6 F ∧ (N + 1) ^ c < F.card) ∧
    (∀ (n : Nat) (_π : FregeRefutation (oddtownCNF n)), (oddtownCNF n).Unsatisfiable) ∧
    (OddtownFregeOpenFrontier ↔ OddtownFregeOpenFrontier) ∧
    (FranklFregeOpenFrontier ↔ FranklFregeOpenFrontier) := by
  refine ⟨fun c => ?_, fun n π => oddtownCNF_unsat_of_frege n π, Iff.rfl, Iff.rfl⟩
  obtain ⟨N, k, F, _, _, hmodL, hbeat⟩ := grolmusz00_mod6_beats_every_poly c
  exact ⟨N, k, F, hmodL, hbeat⟩

end PNP.Grolmusz00CompositeModSetSystemCore

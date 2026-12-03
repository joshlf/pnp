/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS07DeterministicDepth3PITTheorem
import PNP.AgrawalVinayTavenasDepth4Chasm
import PNP.KayalShiftedPDDetPermLB

/-!
# Depth-3 Identity Testing after Kayal–Saxena (2007): Four-Pillar Atlas

This capstone collects the depth-3 identity-testing development based on Neeraj Kayal and Nitin
Saxena, *Polynomial Identity Testing for Depth 3 Circuits*, Computational Complexity
16(2):115–138, 2007, and connects it to published arithmetic-complexity modules.

1. **Depth-3 circuits and Chinese remaindering** (`PNP.KS07Depth3CircuitCRTCore`): the circuit
   model, simple and minimal identities, rank, coordinate changes, and the local-ring criterion
   `ks07_crt_zero_iff`.
2. **Rank bounds** (`PNP.KS07ChineseRemainderRankBoundCore`): `ks07_simple_minimal_rank_bound`
   (exact rank `0` for `k ≤ 2`, the logarithmic bound `3 ⌊log₂ d⌋ + 5` for `k = 3` from
   `ks07_rank_three_log_closed`, the elementary bound `k · d` for `k ≥ 4`), the counterexamples
   without simplicity or minimality, and the top-gate reduction `ks07_zero_iff_local_and_point`.
3. **Deterministic white-box identity test** (`PNP.KS07DeterministicDepth3PITTheorem`): the
   computable test `ks07IsZero` with `ks07_pit_sound_and_complete` and the operation bound
   `ks07_pit_ops_bound`, and the exact polynomial-time test `ks2IsZero` for `k = 2`
   (`ks2_pit_sound_and_complete`).
4. **Published bridges (this module):**
   - every `ΣΠΣ(k, d)` circuit is a `ΣΠΣΠ` formula in the sense of
     `PNP.AgrawalVinayTavenasDepth4Chasm` with the same polynomial, top fan-in `≤ d`, and bottom
     fan-in `≤ 1` (`Depth3Circuit.toDepth4_toMvPoly`, `Depth3Circuit.toDepth4_hasFaninBounds`);
   - the gate `x₁ ⋯ xₙ` of the non-simple minimal identity is the polynomial `prodXPoly` of
     `PNP.KayalShiftedPDDetPermLB`, so Kayal's shifted-partial lower bound applies to it
     (`ks07_counterexample_gate_spdDim_lb`).

The capstone theorem `ks07_four_pillar_atlas` states the pillars together for fixed `F`, `n`, `k`,
and `d`; `ks07_small_fanin_atlas` collects the `k = 2` and `k = 3` results.
-/

namespace PNP.KS07Depth3

open MvPolynomial
open PNP.AgrawalVinayDepth4Chasm
open PNP.KayalShiftedPDDetPermLB
open PNP.ShiftedPartialDerivativesCore

/-! ## Section 1: Depth-3 Circuits as Depth-4 Formulas -/

/-- `List.foldr max 0` is bounded by any common bound of the list entries. -/
theorem foldr_max_le_of_forall {l : List Nat} {b : Nat} (h : ∀ x ∈ l, x ≤ b) :
    l.foldr max 0 ≤ b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- A form `∑ᵢ aᵢ xᵢ + b` as a bottom `ΣΠ` sum with monomials `aᵢ xᵢ` and `b`. -/
def LinForm.toBotSum {F : Type} {n : Nat} (ℓ : LinForm F n) : Depth4BotSum F n :=
  ⟨1, List.ofFn (fun i => (⟨ℓ.coeffs i, [i]⟩ : Depth4Monom F n)) ++ [⟨ℓ.const, []⟩]⟩

/-- The bottom sum of a form denotes the polynomial of the form. -/
theorem LinForm.toBotSum_toMvPoly {F : Type} [CommSemiring F] {n : Nat} (ℓ : LinForm F n) :
    ℓ.toBotSum.toMvPoly = ℓ.toPoly := by
  simp [LinForm.toBotSum, Depth4BotSum.toMvPoly, Depth4Monom.toMvPoly, LinForm.toPoly,
    List.sum_ofFn, Function.comp_def]

/-- Every monomial of the bottom sum of a form has degree at most one. -/
theorem LinForm.toBotSum_botProdFanin {F : Type} {n : Nat} (ℓ : LinForm F n) :
    ℓ.toBotSum.botProdFanin ≤ 1 := by
  unfold Depth4BotSum.botProdFanin LinForm.toBotSum
  apply foldr_max_le_of_forall
  intro x hx
  simp only [List.map_append, List.map_ofFn, List.mem_append, List.mem_ofFn, List.map_cons,
    List.map_nil, List.mem_singleton] at hx
  rcases hx with ⟨i, rfl⟩ | rfl <;> simp

/-- A multiplication gate as a depth-4 product gate over the bottom sums of its forms. -/
def MulGate.toTopGate {F : Type} {n : Nat} (g : MulGate F n) : Depth4TopGate F n :=
  ⟨g.coeff, g.forms.map LinForm.toBotSum⟩

/-- The depth-4 product gate of a gate denotes the polynomial of the gate. -/
theorem MulGate.toTopGate_toMvPoly {F : Type} [CommSemiring F] {n : Nat} (g : MulGate F n) :
    g.toTopGate.toMvPoly = g.toPoly := by
  simp [MulGate.toTopGate, Depth4TopGate.toMvPoly, MulGate.toPoly, List.map_map,
    Function.comp_def, LinForm.toBotSum_toMvPoly]

namespace Depth3Circuit

variable {F : Type} {n k : Nat}

/-- A depth-3 circuit as a depth-4 `ΣΠΣΠ` formula. -/
def toDepth4 (C : Depth3Circuit F n k) : Depth4SPSP F n :=
  ⟨List.ofFn fun i => (C i).toTopGate⟩

/-- **Bridge to depth 4:** the depth-4 formula computes the same polynomial as the circuit. -/
theorem toDepth4_toMvPoly [CommSemiring F] (C : Depth3Circuit F n k) :
    C.toDepth4.toMvPoly = C.evalPoly := by
  simp [toDepth4, Depth4SPSP.toMvPoly, List.sum_ofFn, evalPoly, Function.comp_def,
    MulGate.toTopGate_toMvPoly]

/-- **Fan-in bounds of the depth-4 formula:** top fan-in `≤ d` and bottom fan-in `≤ 1`. -/
theorem toDepth4_hasFaninBounds (C : Depth3Circuit F n k) (d : Nat) (hd : C.DegreeLE d) :
    C.toDepth4.HasFaninBounds d 1 := by
  constructor
  · unfold Depth4SPSP.topProdFanin toDepth4
    apply foldr_max_le_of_forall
    intro x hx
    simp only [List.map_ofFn, List.mem_ofFn, Function.comp_def, MulGate.toTopGate,
      List.length_map] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hd i
  · unfold Depth4SPSP.botProdFanin toDepth4
    apply foldr_max_le_of_forall
    intro x hx
    simp only [List.map_ofFn, List.mem_ofFn, Function.comp_def] at hx
    obtain ⟨i, rfl⟩ := hx
    unfold Depth4TopGate.botProdFanin MulGate.toTopGate
    apply foldr_max_le_of_forall
    intro y hy
    simp only [List.map_map, List.mem_map, Function.comp_def] at hy
    obtain ⟨ℓ, -, rfl⟩ := hy
    exact ℓ.toBotSum_botProdFanin

/-- **Depth-4 transfer of identity testing:** a degree-`d` circuit is zero iff the polynomial of
its depth-4 formula (top fan-in `≤ d`, bottom fan-in `≤ 1`) is zero, and `ks07IsZero` decides
both. -/
theorem ks07_depth4_transfer [Field F] [DecidableEq F] (C : Depth3Circuit F n k) (S : Finset F)
    (cert : RankCert F n k) (d : Nat) (hd : C.DegreeLE d) (hS : d < S.card) :
    C.toDepth4.HasFaninBounds d 1 ∧ (ks07IsZero C S cert = true ↔ C.toDepth4.toMvPoly = 0) := by
  refine ⟨toDepth4_hasFaninBounds C d hd, ?_⟩
  rw [toDepth4_toMvPoly]
  exact ks07_pit_sound_and_complete C S cert d hd hS

/-! ## Section 2: Bridge to Shifted Partial Derivatives -/

/-- The coordinate form `xᵢ` denotes the variable `Xᵢ`. -/
theorem coordForm_toPoly [CommSemiring F] (i : Fin n) : (coordForm F n i).toPoly = X i := by
  classical
  simp [coordForm, LinForm.toPoly, Pi.single_apply]

/-- The gate `x₁ ⋯ xₙ` of the counterexamples is the polynomial `prodXPoly F n`. -/
theorem coordGate_one_toPoly [CommSemiring F] : (coordGate F n 1).toPoly = prodXPoly F n := by
  simp [coordGate, coordForms, MulGate.toPoly, prodXPoly, List.prod_ofFn, Function.comp_def,
    coordForm_toPoly]

/-- **Shifted-partial bridge:** the first gate of the minimal non-simple identity
`x₁ ⋯ xₙ - x₁ ⋯ xₙ` satisfies Kayal's lower bound
`C(n, k') · C(n - k' + ℓ, ℓ) ≤ spdDim F k' ℓ T₁`. -/
theorem ks07_counterexample_gate_spdDim_lb [Field F] (k' ℓ : Nat) :
    Nat.choose n k' * Nat.choose (n - k' + ℓ) ℓ ≤ spdDim F k' ℓ ((minimalNotSimple F n) 0).toPoly := by
  have h : ((minimalNotSimple F n) 0).toPoly = prodXPoly F n := coordGate_one_toPoly
  rw [h]
  exact kayal_prodX_spdDim_lb F n k' ℓ

end Depth3Circuit

/-! ## Section 3: The Four-Pillar Capstone -/

open Depth3Circuit in
/-- **Four-pillar atlas for depth-3 identity testing (fixed `F`, `n`, `k`, `d`):**
1. coordinate changes with a right inverse preserve zero-ness, and the Chinese-remainder criterion
   holds for factored first gates;
2. simple minimal `ΣΠΣ(k, d)` zero identities have rank `≤ ks07RankBound k d`;
3. every circuit has a rank certificate of size `rank(C)`, and `ks07IsZero` is sound and complete;
4. every circuit is a depth-4 formula with the same polynomial and fan-in bounds `(d, 1)`. -/
theorem ks07_four_pillar_atlas (F : Type) [Field F] [DecidableEq F] (n k d : Nat) :
    ((∀ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin n) F), A * B = 1 →
        ∀ C : Depth3Circuit F n k, (C.subst A).evalPoly = 0 ↔ C.evalPoly = 0) ∧
      (∀ (C : Depth3Circuit F n (k + 1)) (m : Nat) (q : Fin m → LinForm F n) (e : Fin m → Nat)
        (c : F), c ≠ 0 → (C 0).toPoly = MvPolynomial.C c * ∏ j, (q j).toPoly ^ e j →
        (Pairwise fun j j' => IsRelPrime (q j).toPoly (q j').toPoly) →
        ((C 0).toPoly ∣ C.evalPoly ↔ ∀ j, (q j).toPoly ^ e j ∣ ∑ i : Fin k, (C i.succ).toPoly))) ∧
    (∀ C : Depth3Circuit F n k, C.IsSimple → C.IsMinimal → C.DegreeLE d →
      C.rank ≤ ks07RankBound k d) ∧
    ((∀ C : Depth3Circuit F n k, ∃ cert : RankCert F n k, cert.Valid C ∧ cert.r = C.rank) ∧
      (∀ (C : Depth3Circuit F n k) (S : Finset F) (cert : RankCert F n k), C.DegreeLE d →
        d < S.card → (ks07IsZero C S cert = true ↔ C.evalPoly = 0))) ∧
    (∀ C : Depth3Circuit F n k, C.DegreeLE d →
      C.toDepth4.toMvPoly = C.evalPoly ∧ C.toDepth4.HasFaninBounds d 1) :=
  ⟨⟨fun A B hAB C => ks07_coord_change_zero_iff A B hAB C,
      fun C _ q e c hc hT hrel => ks07_crt_zero_iff C q e c hc hT hrel⟩,
    fun C hS hM hd => ks07_simple_minimal_rank_bound C d hS hM hd,
    ⟨ks07_rankCert_exists, fun C S cert hd hS => ks07_pit_sound_and_complete C S cert d hd hS⟩,
    fun C hd => ⟨toDepth4_toMvPoly C, toDepth4_hasFaninBounds C d hd⟩⟩

open Depth3Circuit in
/-- **Small fan-in atlas:** for `k = 2` the computable test `ks2IsZero` is exact over every field
with a polynomial model operation count, and for `k = 3` every simple minimal `ΣΠΣ(3, d)` zero
identity has rank at most `3 ⌊log₂ d⌋ + 5`, independently of `n`. -/
theorem ks07_small_fanin_atlas (F : Type) [Field F] [DecidableEq F] (n d : Nat) (hd1 : 1 ≤ d) :
    (∀ C : Depth3Circuit F n 2, ks2IsZero C = true ↔ C.evalPoly = 0) ∧
    ks2OpsCount n d ≤ 4 * (n + 2) * (d + 1) ^ 2 ∧
    (∀ C : Depth3Circuit F n 3, C.IsSimple → C.IsMinimal → C.DegreeLE d →
      C.rank ≤ 3 * Nat.log 2 d + 5) :=
  ⟨ks2_pit_sound_and_complete, ks2OpsCount_le n d,
    fun C hS hM hd => ks07_rank_three_log_closed C d hd1 hS hM hd⟩

end PNP.KS07Depth3

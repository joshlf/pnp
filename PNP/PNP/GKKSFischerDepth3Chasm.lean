/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AgrawalVinayTavenasDepth4Chasm
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# GKKS / Fischer Characteristic-Zero Depth-3 (`ΣΠΣ`) Algebraic Chasm

This module formalizes the **Gupta–Kamath–Kayal–Saptharishi (`GKKS`, *FOCS 2013* / *SICOMP* 2016)**
**Chasm at Depth 3** over the rational field `ℚ`, collapsing any degree-`d`, size-`s` arithmetic
circuit (and any bounded-fanin `Depth4SPSP ℚ n` formula) into a (possibly non-homogeneous)
depth-3 `ΣΠΣ` arithmetic circuit (`Depth3SPS ℚ n`) of size `2^{O(√d · log(s + d))}`:

1. **`Depth3SPS` Combinators & Wire Size (`Section 1`):**
   - Formalizes `Depth3SPS.add`, `Depth3SPS.sumList`, `Depth3SPS.wireSize`, `LinearForm.mapRingHom`,
     and `Depth3SPS.mapRingHom`, proving exact polynomial preservation and size bounds.
2. **Ryser & Fischer Characteristic-Zero Polarization (`Section 2`):**
   - Proves both **Ryser's inclusion–exclusion polarization identity**
     `k! • ∏ i : Fin k, p i = ∑ S : Finset (Fin k), (-1)^(k - |S|) • (∑ i ∈ S, p i)^k`
     and **Fischer's `{±1}^k` polarization identity** over any `ℚ`-algebra (`ryser_prod_identity`,
     `fischer_prod_identity`), and converts any `Depth4SPSP ℚ n` with fan-in bounds `(a, b)` into
     a linear combination of `a`-th powers of sums of `b`-th powers of linear forms (`Σ∧^[a]Σ∧^[b]Σ`).
3. **Saxena's Duality Identity (`Section 3`):**
   - Proves the truncated-exponential product identity and **Lagrange coefficient extraction**
     to express `(∑ v, u v)^a` as a rational linear combination of `M * a + 1` evaluations
     `∏ v, E_a(α_i * u v)` (`saxena_power_sum_duality`).
4. **Cyclotomic–Radical Splitting Tower (`Section 4`):**
   - Builds the finite extension `GKKSField a b` over `ℚ` splitting `(X^(2b) - 1)` and `E_a(X^b)`
     with explicit degree bound `Module.finrank ℚ (GKKSField a b) ≤ (2 * b)! * (a * b)^a`,
     factoring every `E_a(α_i * ε_v * L_v^b)` into `a * b` linear forms over `GKKSField a b`.
5. **Primitive-Element Field Descent (`Section 5`):**
   - Uses `Field.exists_primitive_element` and Lagrange interpolation to descend any `Depth3SPS K n`
     computing a `ℚ`-polynomial (`FiniteDimensional ℚ K`) back down to `Depth3SPS ℚ n` with
     polynomial overhead in `Module.finrank ℚ K` and formal product fan-in (`gkks_field_descent`).
6. **Main GKKS Depth-3 Chasm & Conditional `VP ≠ VNP` (`Section 6`):**
   - `gkks_depth4_to_depth3_collapse`, `gkks_depth3_chasm_over_rat`,
     `gkks_nonhomog_depth3_chasm_over_rat`, and `gkks_depth3_chasm_implies_vp_ne_vnp`.
-/

namespace PNP.GKKSFischerDepth3Chasm

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.AgrawalVinayDepth4Chasm

/-! ## Section 1: `Depth3SPS` Combinators, Wire Size, and Ring Homomorphisms -/

namespace LinearFormExt

/-- Constant `LinearForm` representing scalar `c`. -/
def const {F : Type} [Zero F] (n : Nat) (c : F) : LinearForm F n :=
  ⟨c, fun _ => 0⟩

/-- Variable `LinearForm` representing `X v`. -/
def var {F : Type} [Zero F] [One F] (n : Nat) (v : Fin n) : LinearForm F n :=
  ⟨0, fun i => if i = v then 1 else 0⟩

/-- Sum of two `LinearForm`s. -/
def add {F : Type} [Add F] {n : Nat} (A B : LinearForm F n) : LinearForm F n :=
  ⟨A.const + B.const, fun i => A.coeffs i + B.coeffs i⟩

/-- Left scalar multiple of a `LinearForm`. -/
def smul {F : Type} [Mul F] {n : Nat} (c : F) (A : LinearForm F n) : LinearForm F n :=
  ⟨c * A.const, fun i => c * A.coeffs i⟩

/-- Map a `LinearForm` along a ring homomorphism `φ : F →+* K`. -/
def mapRingHom {F K : Type} [NonAssocSemiring F] [NonAssocSemiring K]
    (φ : F →+* K) {n : Nat} (L : LinearForm F n) : LinearForm K n :=
  ⟨φ L.const, fun i => φ (L.coeffs i)⟩

/-- `const` evaluates to `MvPolynomial.C c`. -/
@[simp] theorem const_toMvPoly {F : Type} [CommSemiring F] (n : Nat) (c : F) :
    (const n c).toMvPoly = MvPolynomial.C c := by
  simp [LinearForm.toMvPoly, const]

/-- `var` evaluates to `MvPolynomial.X v`. -/
@[simp] theorem var_toMvPoly {F : Type} [CommSemiring F] (n : Nat) (v : Fin n) :
    (var (F := F) n v).toMvPoly = MvPolynomial.X v := by
  simp [LinearForm.toMvPoly, var]

/-- `add` preserves `toMvPoly`. -/
@[simp] theorem add_toMvPoly {F : Type} [CommSemiring F] {n : Nat} (A B : LinearForm F n) :
    (add A B).toMvPoly = A.toMvPoly + B.toMvPoly := by
  simp only [LinearForm.toMvPoly, add, map_add, add_mul, Finset.sum_add_distrib]
  ring

/-- `smul` preserves `toMvPoly`. -/
@[simp] theorem smul_toMvPoly {F : Type} [CommSemiring F] {n : Nat} (c : F) (A : LinearForm F n) :
    (smul c A).toMvPoly = MvPolynomial.C c * A.toMvPoly := by
  simp only [LinearForm.toMvPoly, smul, map_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `mapRingHom φ` commutes with `MvPolynomial.map φ`. -/
@[simp] theorem mapRingHom_toMvPoly {F K : Type} [CommSemiring F] [CommSemiring K]
    (φ : F →+* K) {n : Nat} (L : LinearForm F n) :
    (mapRingHom φ L).toMvPoly = MvPolynomial.map φ L.toMvPoly := by
  simp [LinearForm.toMvPoly, mapRingHom]

end LinearFormExt

/-- Sum a list of `LinearForm`s via `foldr`. -/
def sumLinearForms {F : Type} [Zero F] [Add F] {n : Nat} (ls : List (LinearForm F n)) :
    LinearForm F n :=
  ls.foldr LinearFormExt.add (LinearFormExt.const n 0)

/-- `sumLinearForms` evaluates to the sum of `toMvPoly`. -/
theorem sumLinearForms_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (ls : List (LinearForm F n)) :
    (sumLinearForms ls).toMvPoly = (ls.map LinearForm.toMvPoly).sum := by
  induction ls with
  | nil => simp [sumLinearForms]
  | cons l ls ih =>
      simp only [sumLinearForms, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
      rw [LinearFormExt.add_toMvPoly, ih]

/-- Concatenate two `Depth3SPS` circuits. -/
def depth3Add {F : Type} {n : Nat} (A B : Depth3SPS F n) : Depth3SPS F n :=
  ⟨A.gates ++ B.gates⟩

/-- `depth3Add` computes `A.toMvPoly + B.toMvPoly`. -/
theorem depth3Add_toMvPoly {F : Type} [CommSemiring F] {n : Nat} (A B : Depth3SPS F n) :
    (depth3Add A B).toMvPoly = A.toMvPoly + B.toMvPoly := by
  simp [depth3Add, Depth3SPS.toMvPoly, List.map_append, List.sum_append]

/-- Concatenate a list of `Depth3SPS` circuits. -/
def depth3SumList {F : Type} {n : Nat} (cs : List (Depth3SPS F n)) : Depth3SPS F n :=
  ⟨cs.flatMap Depth3SPS.gates⟩

/-- `depth3SumList` computes `(cs.map toMvPoly).sum`. -/
theorem depth3SumList_toMvPoly {F : Type} [CommSemiring F] {n : Nat} (cs : List (Depth3SPS F n)) :
    (depth3SumList cs).toMvPoly = (cs.map Depth3SPS.toMvPoly).sum := by
  induction cs with
  | nil => simp [depth3SumList, Depth3SPS.toMvPoly]
  | cons C cs ih =>
      simp only [depth3SumList, List.flatMap_cons, Depth3SPS.toMvPoly, List.map_append,
        List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

/-- Size of `depth3SumList cs` is the sum of sizes. -/
theorem depth3SumList_size {F : Type} {n : Nat} (cs : List (Depth3SPS F n)) :
    (depth3SumList cs).size = (cs.map Depth3SPS.size).sum := by
  induction cs with
  | nil => simp [depth3SumList, Depth3SPS.size]
  | cons C cs ih =>
      simp only [depth3SumList, Depth3SPS.size, List.flatMap_cons, List.length_append,
        List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- `HasProdDegreeBound` is preserved by `depth3SumList`. -/
theorem depth3SumList_hasProdDegreeBound {F : Type} {n : Nat}
    (cs : List (Depth3SPS F n)) (d : Nat)
    (h : ∀ C ∈ cs, C.HasProdDegreeBound d) :
    (depth3SumList cs).HasProdDegreeBound d := by
  intro G hG
  simp only [depth3SumList, List.mem_flatMap] at hG
  obtain ⟨C, hC, hGC⟩ := hG
  exact h C hC G hGC

/-- Full wire size of a `Depth3SPS F n` circuit, counting root addition, product gates, and
`(n + 1)` wires per linear form factor. -/
def depth3WireSize {F : Type} {n : Nat} (C : Depth3SPS F n) : Nat :=
  1 + C.gates.length + (C.gates.map fun G => 1 + G.factors.length * (n + 1)).sum

/-- Upper bound on `depth3WireSize C` in terms of `C.size` and `HasProdDegreeBound D`. -/
theorem depth3WireSize_le_of_bound {F : Type} {n : Nat} (C : Depth3SPS F n) {D : Nat}
    (hD : C.HasProdDegreeBound D) :
    depth3WireSize C ≤ 1 + C.size * (2 + D * (n + 1)) := by
  unfold depth3WireSize Depth3SPS.size
  have hsum : ∀ gs : List (Depth3ProdGate F n),
      (∀ G ∈ gs, G.factors.length ≤ D) →
      (gs.map fun G => 1 + G.factors.length * (n + 1)).sum ≤
        gs.length * (1 + D * (n + 1)) := by
    intro gs hgs
    induction gs with
    | nil => simp
    | cons G gs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 : G.factors.length ≤ D := hgs G (by simp)
        have h2 := ih fun G' hG' => hgs G' (by simp [hG'])
        have hmul : G.factors.length * (n + 1) ≤ D * (n + 1) := Nat.mul_le_mul_right _ h1
        nlinarith
  have hs := hsum C.gates hD
  nlinarith

/-- Scale a `Depth3ProdGate` by a scalar `c`. -/
def depth3ProdGateScale {F : Type} [Mul F] {n : Nat} (c : F) (G : Depth3ProdGate F n) :
    Depth3ProdGate F n :=
  ⟨c * G.coeff, G.factors⟩

/-- Scaling a `Depth3ProdGate` scales its formal polynomial. -/
@[simp] theorem depth3ProdGateScale_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (c : F) (G : Depth3ProdGate F n) :
    (depth3ProdGateScale c G).toMvPoly = MvPolynomial.C c * G.toMvPoly := by
  simp only [depth3ProdGateScale, Depth3ProdGate.toMvPoly, map_mul, mul_assoc]

/-- Map a `Depth3ProdGate` along a ring homomorphism `φ : F →+* K`. -/
def depth3ProdGateMap {F K : Type} [NonAssocSemiring F] [NonAssocSemiring K]
    (φ : F →+* K) {n : Nat} (G : Depth3ProdGate F n) : Depth3ProdGate K n :=
  ⟨φ G.coeff, G.factors.map (LinearFormExt.mapRingHom φ)⟩

/-- Mapping a `Depth3ProdGate` along `φ` commutes with `MvPolynomial.map φ`. -/
theorem depth3ProdGateMap_toMvPoly {F K : Type} [CommSemiring F] [CommSemiring K]
    (φ : F →+* K) {n : Nat} (G : Depth3ProdGate F n) :
    (depth3ProdGateMap φ G).toMvPoly = MvPolynomial.map φ G.toMvPoly := by
  simp only [depth3ProdGateMap, Depth3ProdGate.toMvPoly, map_mul, MvPolynomial.map_C,
    List.map_map, map_list_prod]
  congr 2
  refine List.map_congr_left fun L _ => ?_
  exact LinearFormExt.mapRingHom_toMvPoly φ L

/-- Map a `Depth3SPS` circuit along a ring homomorphism `φ : F →+* K`. -/
def depth3SPSMap {F K : Type} [NonAssocSemiring F] [NonAssocSemiring K]
    (φ : F →+* K) {n : Nat} (C : Depth3SPS F n) : Depth3SPS K n :=
  ⟨C.gates.map (depth3ProdGateMap φ)⟩

/-- Mapping a `Depth3SPS` circuit along `φ` preserves `toMvPoly` up to `MvPolynomial.map φ`. -/
theorem depth3SPSMap_toMvPoly {F K : Type} [CommSemiring F] [CommSemiring K]
    (φ : F →+* K) {n : Nat} (C : Depth3SPS F n) :
    (depth3SPSMap φ C).toMvPoly = MvPolynomial.map φ C.toMvPoly := by
  simp only [depth3SPSMap, Depth3SPS.toMvPoly, List.map_map, map_list_sum]
  congr 1
  refine List.map_congr_left fun G _ => ?_
  exact depth3ProdGateMap_toMvPoly φ G

/-! ## Section 2: Ryser's & Fischer's Characteristic-Zero Polarization Identities -/

private noncomputable def dropVarEndo (k : Nat) (j : Fin k) :
    MvPolynomial (Fin k) ℚ →ₐ[ℚ] MvPolynomial (Fin k) ℚ :=
  MvPolynomial.aeval fun i => if i = j then 0 else MvPolynomial.X i

private theorem dropVarEndo_coeff_of_eq_zero {k : Nat} (j : Fin k)
    (P : MvPolynomial (Fin k) ℚ) (μ : Fin k →₀ Nat) (hμ : μ j = 0) :
    (dropVarEndo k j P).coeff μ = P.coeff μ := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial ν a =>
      have hC : MvPolynomial.monomial ν a = a • MvPolynomial.monomial ν (1 : ℚ) := by
        ext ξ; simp [MvPolynomial.coeff_monomial]
      rw [hC]
      simp only [map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
      congr 1
      have hmon : MvPolynomial.monomial ν (1 : ℚ) =
          ∏ i : Fin k, MvPolynomial.X i ^ ν i := by
        rw [← MvPolynomial.prod_X_pow_eq_monomial]
        refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hi0 : ν i = 0 := Finsupp.notMem_support_iff.mp hi
        simp [hi0]
      rw [hmon, map_prod]
      by_cases hνj : ν j = 0
      · have hprod : (∏ i : Fin k, dropVarEndo k j (MvPolynomial.X i ^ ν i)) =
            ∏ i : Fin k, MvPolynomial.X i ^ ν i := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_pow]
          dsimp only [dropVarEndo]
          rw [MvPolynomial.aeval_X]
          split_ifs with hij
          · subst hij; simp [hνj]
          · rfl
        rw [hprod]
      · have hzero : (∏ i : Fin k, dropVarEndo k j (MvPolynomial.X i ^ ν i)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          rw [map_pow]
          dsimp only [dropVarEndo]
          rw [MvPolynomial.aeval_X]
          simp only [↓reduceIte]
          exact zero_pow hνj
        rw [hzero, AddMonoidAlgebra.coeff_zero]
        rw [← hmon, MvPolynomial.coeff_monomial]
        have hne : ν ≠ μ := fun heq => hνj (heq ▸ hμ)
        simp [hne]

private theorem dropVarEndo_sum_subset {k : Nat} (j : Fin k) (S : Finset (Fin k)) :
    dropVarEndo k j (∑ i ∈ S, MvPolynomial.X i) =
      ∑ i ∈ S.erase j, MvPolynomial.X i := by
  rw [map_sum]
  by_cases hj : j ∈ S
  · have hsplit : S = insert j (S.erase j) := (Finset.insert_erase hj).symm
    conv_lhs => rw [hsplit, Finset.sum_insert (Finset.notMem_erase j S)]
    dsimp only [dropVarEndo]
    simp only [MvPolynomial.aeval_X, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ j := Finset.ne_of_mem_erase hi
    simp [hne]
  · rw [Finset.erase_eq_of_notMem hj]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [dropVarEndo]
    have hne : i ≠ j := fun heq => hj (heq ▸ hi)
    simp [hne]

private theorem coeff_sum_X_pow_card {k : Nat} :
    ∀ (s : Finset (Fin k)),
      ((∑ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ s.card).coeff
        (∑ i ∈ s, Finsupp.single i 1) = (s.card.factorial : ℚ) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
      set m := s.card
      set S := ∑ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)
      set μ := ∑ i ∈ s, Finsupp.single i 1
      have hμa : μ a = 0 := by
        dsimp only [μ]
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : a ≠ i := fun heq => ha (heq ▸ hi)
        simp [hne]
      rw [add_pow]
      rw [MvPolynomial.coeff_sum]
      have hterm : ∀ r ∈ Finset.range (m + 2),
          ((MvPolynomial.X a ^ r * S ^ (m + 1 - r) *
              (((m + 1).choose r : Nat) : MvPolynomial (Fin k) ℚ)).coeff
            (Finsupp.single a 1 + μ)) =
          if r = 1 then ((m + 1 : Nat) : ℚ) * (m.factorial : ℚ) else 0 := by
        intro r _
        by_cases hr1 : r = 1
        · subst hr1
          simp only [↓reduceIte, pow_one, Nat.add_sub_cancel]
          have hC : (MvPolynomial.X a * S ^ m *
                (((m + 1).choose 1 : Nat) : MvPolynomial (Fin k) ℚ)) =
              MvPolynomial.C ((m + 1 : Nat) : ℚ) * (MvPolynomial.X a * S ^ m) := by
            rw [Nat.choose_one_right, mul_comm, map_natCast]
          rw [hC, MvPolynomial.coeff_C_mul]
          have hc : (MvPolynomial.X a * S ^ m).coeff (Finsupp.single a 1 + μ) = (m.factorial : ℚ) := by
            rw [← pow_one (MvPolynomial.X a : MvPolynomial (Fin k) ℚ),
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul, one_mul, ih]
          rw [hc]
        · simp only [hr1, ↓reduceIte]
          have hC : (MvPolynomial.X a ^ r * S ^ (m + 1 - r) *
                (((m + 1).choose r : Nat) : MvPolynomial (Fin k) ℚ)) =
              MvPolynomial.C (((m + 1).choose r : Nat) : ℚ) * (MvPolynomial.X a ^ r * S ^ (m + 1 - r)) := by
            rw [mul_comm, map_natCast]
          rw [hC, MvPolynomial.coeff_C_mul]
          have hc0 : (MvPolynomial.X a ^ r * S ^ (m + 1 - r)).coeff (Finsupp.single a 1 + μ) = 0 := by
            have hX : (MvPolynomial.X a ^ r : MvPolynomial (Fin k) ℚ) =
                MvPolynomial.monomial (Finsupp.single a r) 1 := by
              rw [MvPolynomial.X_pow_eq_monomial]
            rw [hX, MvPolynomial.coeff_monomial_mul']
            split_ifs with hle
            · have hle_a := hle a
              simp only [Finsupp.single_apply, ↓reduceIte, Finsupp.add_apply, hμa, add_zero] at hle_a
              have hr0 : r = 0 := by omega
              subst hr0
              have hS_deg : ∀ ν ∈ S.support, ν a = 0 := by
                intro ν hν
                by_contra hne
                have hcoeff : S.coeff ν ≠ 0 := MvPolynomial.mem_support_iff.mp hν
                apply hcoeff
                dsimp only [S]
                rw [MvPolynomial.coeff_sum]
                refine Finset.sum_eq_zero fun i hi => ?_
                rw [← pow_one (MvPolynomial.X i : MvPolynomial (Fin k) ℚ),
                  MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
                split_ifs with heq
                · exfalso; apply hne
                  have hne_ia : i ≠ a := fun e => ha (e ▸ hi)
                  rw [← heq, Finsupp.single_apply]
                  simp [hne_ia]
                · rfl
              have hSp_deg : ∀ ν ∈ (S ^ (m + 1 - 0)).support, ν a = 0 := by
                clear hle hle_a hr1
                intro ν hν
                suffices h : ∀ t (ν : Fin k →₀ Nat), ν ∈ (S ^ t).support → ν a = 0 from
                  h (m + 1 - 0) ν hν
                intro t
                induction t with
                | zero =>
                    intro ξ hξ
                    simp only [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hξ
                    subst hξ; rfl
                | succ t iht =>
                    intro ξ hξ
                    rw [pow_succ'] at hξ
                    have hsub := MvPolynomial.support_mul S (S ^ t) hξ
                    rw [Finset.mem_add] at hsub
                    obtain ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩ := hsub
                    simp [hS_deg ν₁ hν₁, iht ν₂ hν₂]
              by_contra hne0
              simp only [one_mul] at hne0
              have hmem : Finsupp.single a 1 + μ - Finsupp.single a 0 ∈ (S ^ (m + 1 - 0)).support :=
                MvPolynomial.mem_support_iff.mpr hne0
              have hzero := hSp_deg _ hmem
              simp [hμa] at hzero
            · rfl
          rw [hc0, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem : 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
      simp only [hmem, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul]

private theorem coeff_prod_X {k : Nat} (μ : Fin k →₀ Nat) :
    (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)).coeff μ =
      if μ = ∑ i : Fin k, Finsupp.single i 1 then 1 else 0 := by
  have hprod : (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) =
      MvPolynomial.monomial (∑ i : Fin k, Finsupp.single i 1) 1 := by
    let s1 : Fin k →₀ Nat := ∑ i : Fin k, Finsupp.single i 1
    have hs1 : ∀ i : Fin k, s1 i = 1 := by
      intro i; dsimp only [s1]; rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    have hsupp : s1.support = Finset.univ := by
      ext i; simp [Finsupp.mem_support_iff, hs1 i]
    have hpow : (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) =
        ∏ i ∈ s1.support, MvPolynomial.X i ^ s1 i := by
      rw [hsupp]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hs1 i, pow_one]
    rw [hpow, MvPolynomial.prod_X_pow_eq_monomial]
  rw [hprod, MvPolynomial.coeff_monomial]
  by_cases heq : μ = ∑ i : Fin k, Finsupp.single i 1
  · simp [heq]
  · simp [heq, Ne.symm heq]

private theorem sum_X_pow_totalDegree_coeff_ne {k : Nat} (S : Finset (Fin k)) (d : Nat)
    (μ : Fin k →₀ Nat) (hμ : (∑ i : Fin k, μ i) ≠ d) :
    ((∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ d).coeff μ = 0 := by
  have hhom : ((∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ d).IsHomogeneous d := by
    have hs : (∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)).IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum S _ 1 fun i _ => MvPolynomial.isHomogeneous_X ℚ i
    simpa [one_mul] using hs.pow d
  refine MvPolynomial.IsHomogeneous.coeff_eq_zero hhom ?_
  have hdeg_eq : μ.degree = ∑ i : Fin k, μ i := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  rw [hdeg_eq]
  exact hμ

private theorem support_sum_X_pow_subset {k : Nat} (S : Finset (Fin k)) :
    ∀ (d : Nat) {μ : Fin k →₀ Nat},
      μ ∈ ((∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ d).support →
      ∀ {j : Fin k}, j ∉ S → μ j = 0 := by
  intro d
  induction d with
  | zero =>
      intro μ hμ j _
      simp only [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hμ
      subst hμ; rfl
  | succ d ih =>
      intro μ hμ j hj
      rw [pow_succ'] at hμ
      have hmul := MvPolynomial.support_mul
        (∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ))
        ((∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ d) hμ
      rw [Finset.mem_add] at hmul
      obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := hmul
      have h1 : μ₁ j = 0 := by
        by_contra hne
        apply MvPolynomial.mem_support_iff.mp hμ₁
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [← pow_one (MvPolynomial.X i : MvPolynomial (Fin k) ℚ),
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso; apply hne
          have hne_ij : i ≠ j := fun e => hj (e.symm ▸ hi)
          rw [← heq, Finsupp.single_apply]
          simp [hne_ij]
        · rfl
      simp [h1, ih hμ₂ hj]

/-- **Ryser's Inclusion–Exclusion Polarization Identity (`ryser_prod_identity`):**
For any `ℚ`-algebra `R` and any `k` elements `p : Fin k → R`,
`k! • ∏ i, p i = ∑ S : Finset (Fin k), (-1)^(k - |S|) • (∑ i ∈ S, p i)^k`. -/
theorem ryser_prod_identity {k : Nat} {R : Type} [CommRing R] [Algebra ℚ R] (p : Fin k → R) :
    ((k.factorial : ℚ) • ∏ i : Fin k, p i) =
      ∑ S : Finset (Fin k), ((-1 : ℚ) ^ (k - S.card)) • (∑ i ∈ S, p i) ^ k := by
  classical
  suffices hgen :
      ((k.factorial : ℚ) • ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) =
        ∑ S : Finset (Fin k), ((-1 : ℚ) ^ (k - S.card)) •
          (∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k by
    have hmap := congrArg (MvPolynomial.aeval p) hgen
    simp only [map_smul, map_prod, map_sum, map_pow, MvPolynomial.aeval_X] at hmap
    exact hmap
  ext μ
  rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_prod_X μ, MvPolynomial.coeff_sum]
  by_cases hμ1 : μ = ∑ i : Fin k, Finsupp.single i 1
  · simp only [hμ1, ↓reduceIte, mul_one]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))),
        (((-1 : ℚ) ^ (k - S.card)) •
          (∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff
            (∑ i : Fin k, Finsupp.single i 1) =
        if S = Finset.univ then (k.factorial : ℚ) else 0 := by
      intro S _
      by_cases hS : S = Finset.univ
      · subst hS
        simp only [↓reduceIte, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero,
          one_smul]
        have hc := coeff_sum_X_pow_card (Finset.univ : Finset (Fin k))
        simpa [Finset.card_univ, Fintype.card_fin] using hc
      · simp only [hS, ↓reduceIte, MvPolynomial.coeff_smul, smul_eq_mul]
        have hnot : ∃ j : Fin k, j ∉ S := by
          by_contra hnone; push Not at hnone
          exact hS (Finset.eq_univ_iff_forall.mpr hnone)
        obtain ⟨j, hj⟩ := hnot
        have hcoeff0 :
            ((∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff
              (∑ i : Fin k, Finsupp.single i 1) = 0 := by
          by_contra hne
          have hzero := support_sum_X_pow_subset S k (MvPolynomial.mem_support_iff.mpr hne) hj
          rw [Finsupp.finsetSum_apply] at hzero
          have h1 : (∑ i : Fin k, (Finsupp.single i 1 : Fin k →₀ Nat) j) = 1 := by
            simp [Finsupp.single_apply]
          omega
        rw [hcoeff0, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  · simp only [hμ1, ↓reduceIte, mul_zero]
    symm
    by_cases hdeg : (∑ i : Fin k, μ i) = k
    · have hzero_idx : ∃ j : Fin k, μ j = 0 := by
        by_contra hall
        push Not at hall
        apply hμ1
        have hge : ∀ j : Fin k, 1 ≤ μ j := fun j => Nat.pos_of_ne_zero (hall j)
        have hle_sum : ∀ j : Fin k, μ j = 1 := by
          intro j
          by_contra hne
          have hgej : 1 ≤ μ j := hge j
          have hj2 : 2 ≤ μ j := by omega
          have hlt : k < ∑ i : Fin k, μ i := by
            calc k = ∑ _i : Fin k, (1 : Nat) := by simp
              _ < ∑ i : Fin k, μ i :=
                  Finset.sum_lt_sum (fun i _ => hge i) ⟨j, Finset.mem_univ j, by omega⟩
          omega
        ext j
        simp [hle_sum j, Finsupp.finsetSum_apply, Finsupp.single_apply]
      obtain ⟨j, hj⟩ := hzero_idx
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin k)))
        (fun S => j ∈ S)]
      have hbij : ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => j ∈ S),
            (((-1 : ℚ) ^ (k - S.card)) •
              (∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => j ∉ S),
            (((-1 : ℚ) ^ (k - (insert j S).card)) •
              (∑ i ∈ insert j S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ := by
        refine Finset.sum_bij (fun T _ => T.erase j) ?_ ?_ ?_ ?_
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          exact Finset.notMem_erase j T
        · intro T₁ hT₁ T₂ hT₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
          rw [← Finset.insert_erase hT₁, heq, Finset.insert_erase hT₂]
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          refine ⟨insert j S, by simp, ?_⟩
          exact Finset.erase_insert hS
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          rw [Finset.insert_erase hT]
      rw [hbij, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun S hS => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hcoeff_eq :
          ((∑ i ∈ insert j S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ =
          ((∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ := by
        calc ((∑ i ∈ insert j S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ
            = (dropVarEndo k j
                ((∑ i ∈ insert j S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k)).coeff μ :=
              (dropVarEndo_coeff_of_eq_zero j _ μ hj).symm
          _ = ((∑ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ := by
              rw [map_pow, dropVarEndo_sum_subset j (insert j S), Finset.erase_insert hS]
      have hcard_lt : S.card < k := by
        have hsub : S ⊆ (Finset.univ : Finset (Fin k)).erase j := by
          intro x hx; exact Finset.mem_erase.mpr ⟨fun e => hS (e ▸ hx), Finset.mem_univ x⟩
        have hpos : 0 < k := Fin.pos j
        calc S.card ≤ ((Finset.univ : Finset (Fin k)).erase j).card := Finset.card_le_card hsub
          _ = k - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
          _ < k := by omega
      have hcard_ins : (insert j S).card = S.card + 1 := Finset.card_insert_of_notMem hS
      have hexp : k - S.card = (k - (insert j S).card) + 1 := by omega
      simp only [MvPolynomial.coeff_smul, smul_eq_mul, hcoeff_eq]
      rw [hexp, pow_succ]
      ring
    · refine Finset.sum_eq_zero fun S _ => ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul, sum_X_pow_totalDegree_coeff_ne S k μ hdeg, mul_zero]

/-- **Fischer's `{±1}^k` Polarization Identity (`fischer_prod_identity`):**
For any `ℚ`-algebra `R` and any `k` elements `p : Fin k → R`,
`(2^k * k!) • ∏ i, p i = ∑ ε : Fin k → Bool, (∏ i, sgn (ε i)) • (∑ i, (sgn (ε i)) • p i)^k`. -/
theorem fischer_prod_identity {k : Nat} {R : Type} [CommRing R] [Algebra ℚ R] (p : Fin k → R) :
    (((2 ^ k * k.factorial : Nat) : ℚ) • ∏ i : Fin k, p i) =
      ∑ ε : Fin k → Bool,
        (∏ i : Fin k, if ε i then (1 : ℚ) else -1) •
          (∑ i : Fin k, (if ε i then (1 : ℚ) else -1) • p i) ^ k := by
  classical
  suffices hgen :
      (((2 ^ k * k.factorial : Nat) : ℚ) •
        ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) =
      ∑ ε : Fin k → Bool,
        (∏ i : Fin k, if ε i then (1 : ℚ) else -1) •
          (∑ i : Fin k, (if ε i then (1 : ℚ) else -1) •
            (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k by
    have hmap := congrArg (MvPolynomial.aeval p) hgen
    simp only [map_smul, map_prod, map_sum, map_pow, MvPolynomial.aeval_X] at hmap
    exact hmap
  -- Expand `(∑ ε_i X_i)^k` via `ryser` or compare monomial coefficients via `{±1}` involution
  ext μ
  rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_prod_X μ, MvPolynomial.coeff_sum]
  by_cases hμ1 : μ = ∑ i : Fin k, Finsupp.single i 1
  · simp only [hμ1, ↓reduceIte, mul_one]
    have hterm : ∀ ε ∈ (Finset.univ : Finset (Fin k → Bool)),
        ((∏ i : Fin k, if ε i then (1 : ℚ) else -1) •
          (∑ i : Fin k, (if ε i then (1 : ℚ) else -1) •
            (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff
            (∑ i : Fin k, Finsupp.single i 1) = (k.factorial : ℚ) := by
      intro ε _
      let sgn : Fin k → ℚ := fun i => if ε i then 1 else -1
      let φ : MvPolynomial (Fin k) ℚ →ₐ[ℚ] MvPolynomial (Fin k) ℚ :=
        MvPolynomial.aeval fun i => sgn i • MvPolynomial.X i
      have hφ_sum : φ (∑ i : Fin k, MvPolynomial.X i) =
          ∑ i : Fin k, sgn i • (MvPolynomial.X i : MvPolynomial (Fin k) ℚ) := by
        simp [φ, map_sum]
      have hφ_coeff : ∀ P : MvPolynomial (Fin k) ℚ,
          (φ P).coeff (∑ i : Fin k, Finsupp.single i 1) =
            (∏ i : Fin k, sgn i) * P.coeff (∑ i : Fin k, Finsupp.single i 1) := by
        intro P
        induction P using MvPolynomial.induction_on' with
        | add a b ha hb =>
            simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, mul_add]
        | monomial ν c =>
            have hC : MvPolynomial.monomial ν c = c • MvPolynomial.monomial ν (1 : ℚ) := by
              ext ξ; simp [MvPolynomial.coeff_monomial]
            rw [hC, map_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul,
              smul_eq_mul]
            have hmon : MvPolynomial.monomial ν (1 : ℚ) = ∏ i : Fin k, MvPolynomial.X i ^ ν i := by
              rw [← MvPolynomial.prod_X_pow_eq_monomial]
              refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
              simp [Finsupp.notMem_support_iff.mp hi]
            rw [hmon, map_prod]
            have hprod_eq : (∏ i : Fin k, φ (MvPolynomial.X i ^ ν i)) =
                (∏ i : Fin k, sgn i ^ ν i) • ∏ i : Fin k, MvPolynomial.X i ^ ν i := by
              have heach : ∀ i : Fin k, φ (MvPolynomial.X i ^ ν i) =
                  MvPolynomial.C (sgn i ^ ν i) * MvPolynomial.X i ^ ν i := by
                intro i
                rw [map_pow]
                dsimp only [φ]
                rw [MvPolynomial.aeval_X, MvPolynomial.smul_eq_C_mul, mul_pow, ← map_pow]
              rw [Finset.prod_congr rfl fun i _ => heach i, Finset.prod_mul_distrib,
                ← map_prod, MvPolynomial.smul_eq_C_mul]
            rw [hprod_eq, ← hmon, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
            by_cases hν : ν = ∑ i : Fin k, Finsupp.single i 1
            · subst hν
              have hνi : ∀ i : Fin k, (∑ j : Fin k, Finsupp.single j 1) i = 1 := by
                intro i; rw [Finsupp.finsetSum_apply]; simp [Finsupp.single_apply]
              simp only [↓reduceIte, hνi, pow_one]; ring
            · simp [hν]
      rw [MvPolynomial.coeff_smul, smul_eq_mul, ← hφ_sum, ← map_pow, hφ_coeff]
      have hc := coeff_sum_X_pow_card (Finset.univ : Finset (Fin k))
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      rw [hc]
      have hsq : (∏ i : Fin k, sgn i) * (∏ i : Fin k, sgn i) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ => ?_
        dsimp only [sgn]; cases ε i <;> norm_num
      calc (∏ i : Fin k, sgn i) * ((∏ i : Fin k, sgn i) * (k.factorial : ℚ))
          = ((∏ i : Fin k, sgn i) * (∏ i : Fin k, sgn i)) * (k.factorial : ℚ) := by ring
        _ = (k.factorial : ℚ) := by rw [hsq, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  · simp only [hμ1, ↓reduceIte, mul_zero]
    symm
    by_cases hdeg : (∑ i : Fin k, μ i) = k
    · have hzero_idx : ∃ j : Fin k, μ j = 0 := by
        by_contra hall; push Not at hall; apply hμ1
        have hge : ∀ j : Fin k, 1 ≤ μ j := fun j => Nat.pos_of_ne_zero (hall j)
        have hle_sum : ∀ j : Fin k, μ j = 1 := by
          intro j; by_contra hne
          have hgej : 1 ≤ μ j := hge j
          have hj2 : 2 ≤ μ j := by omega
          have hlt : k < ∑ i : Fin k, μ i := by
            calc k = ∑ _i : Fin k, (1 : Nat) := by simp
              _ < ∑ i : Fin k, μ i :=
                  Finset.sum_lt_sum (fun i _ => hge i) ⟨j, Finset.mem_univ j, by omega⟩
          omega
        ext j; simp [hle_sum j, Finsupp.finsetSum_apply, Finsupp.single_apply]
      obtain ⟨j, hj⟩ := hzero_idx
      let flip : (Fin k → Bool) → (Fin k → Bool) := fun ε i => if i = j then !ε j else ε i
      have hflip_inv : ∀ ε, flip (flip ε) = ε := by
        intro ε; ext i; dsimp only [flip]; by_cases h : i = j <;> simp [h]
      have hflip_ne : ∀ ε, flip ε ≠ ε := by
        intro ε heq
        have h := congrFun heq j
        dsimp only [flip] at h; simp at h
      have hsum_flip :
          (∑ ε : Fin k → Bool,
            ((∏ i : Fin k, if ε i then (1 : ℚ) else -1) •
              (∑ i : Fin k, (if ε i then (1 : ℚ) else -1) •
                (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ) =
          ∑ ε : Fin k → Bool,
            ((∏ i : Fin k, if flip ε i then (1 : ℚ) else -1) •
              (∑ i : Fin k, (if flip ε i then (1 : ℚ) else -1) •
                (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ := by
        refine Finset.sum_bij (fun ε _ => flip ε) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => by simpa [hflip_inv] using congrArg flip hab)
          (fun ε _ => ⟨flip ε, Finset.mem_univ _, by simp [hflip_inv]⟩)
          (fun ε _ => by simp [hflip_inv])
      have hpair : ∀ ε : Fin k → Bool,
          ((∏ i : Fin k, if flip ε i then (1 : ℚ) else -1) •
            (∑ i : Fin k, (if flip ε i then (1 : ℚ) else -1) •
              (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ =
          - ((∏ i : Fin k, if ε i then (1 : ℚ) else -1) •
            (∑ i : Fin k, (if ε i then (1 : ℚ) else -1) •
              (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ := by
        intro ε
        have hprod_sign :
            (∏ i : Fin k, if flip ε i then (1 : ℚ) else -1) =
              - (∏ i : Fin k, if ε i then (1 : ℚ) else -1) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hrest : (∏ i ∈ Finset.univ.erase j, if flip ε i then (1 : ℚ) else -1) =
              ∏ i ∈ Finset.univ.erase j, if ε i then (1 : ℚ) else -1 := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [flip, hne]
          rw [hrest]
          dsimp only [flip]; simp only [↓reduceIte]
          cases ε j <;> simp
        have hcoeff_same :
            ((∑ i : Fin k, (if flip ε i then (1 : ℚ) else -1) •
              (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ =
            ((∑ i : Fin k, (if ε i then (1 : ℚ) else -1) •
              (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ := by
          have hdrop1 : dropVarEndo k j
              (∑ i : Fin k, (if flip ε i then (1 : ℚ) else -1) •
                (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) =
              dropVarEndo k j
              (∑ i : Fin k, (if ε i then (1 : ℚ) else -1) •
                (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) := by
            simp only [map_sum, map_smul]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            have h0 : dropVarEndo k j (MvPolynomial.X j) = 0 := by
              simp [dropVarEndo]
            simp only [h0, smul_zero, zero_add]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [flip, hne]
          calc ((∑ i : Fin k, (if flip ε i then (1 : ℚ) else -1) •
                  (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ
              = (dropVarEndo k j ((∑ i : Fin k, (if flip ε i then (1 : ℚ) else -1) •
                  (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k)).coeff μ :=
                (dropVarEndo_coeff_of_eq_zero j _ μ hj).symm
            _ = (dropVarEndo k j ((∑ i : Fin k, (if ε i then (1 : ℚ) else -1) •
                  (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k)).coeff μ := by
                rw [map_pow, hdrop1, ← map_pow]
            _ = ((∑ i : Fin k, (if ε i then (1 : ℚ) else -1) •
                  (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ :=
                dropVarEndo_coeff_of_eq_zero j _ μ hj
        simp only [MvPolynomial.coeff_smul, smul_eq_mul, hprod_sign, hcoeff_same]
        ring
      have hdouble :
          (2 : ℚ) * (∑ ε : Fin k → Bool,
            ((∏ i : Fin k, if ε i then (1 : ℚ) else -1) •
              (∑ i : Fin k, (if ε i then (1 : ℚ) else -1) •
                (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).coeff μ) = 0 := by
        conv_lhs => rw [two_mul]
        conv_lhs => rhs; rw [hsum_flip]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun ε _ => ?_
        rw [hpair ε]; ring
      linarith
    · refine Finset.sum_eq_zero fun ε _ => ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      have hhom : ((∑ i : Fin k, (if ε i then (1 : ℚ) else -1) •
          (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)) ^ k).IsHomogeneous k := by
        have hs : (∑ i : Fin k, (if ε i then (1 : ℚ) else -1) •
            (MvPolynomial.X i : MvPolynomial (Fin k) ℚ)).IsHomogeneous 1 := by
          refine MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun i _ => ?_
          rw [MvPolynomial.smul_eq_C_mul]
          exact (MvPolynomial.isHomogeneous_X ℚ i).C_mul _
        simpa [one_mul] using hs.pow k
      have hc0 := MvPolynomial.IsHomogeneous.coeff_eq_zero hhom (d := μ) (by
        have hdeg_eq : μ.degree = ∑ i : Fin k, μ i := by
          rw [Finsupp.degree_apply]
          exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
        rw [hdeg_eq]; exact hdeg)
      rw [hc0, mul_zero]

/-! ## Section 3: Saxena's Duality Identity over Characteristic Zero -/

/-- Truncated exponential polynomial `E_a(X) = ∑_{r=0}^a X^r / r!` over `ℚ`. -/
noncomputable def truncExpPoly (a : Nat) : Polynomial ℚ :=
  ∑ r ∈ Finset.range (a + 1), Polynomial.C ((r.factorial : ℚ)⁻¹) * Polynomial.X ^ r

/-- `truncExpPoly a` has `coeff r = (r!)⁻¹` for `r ≤ a` and `0` otherwise. -/
theorem truncExpPoly_coeff (a r : Nat) :
    (truncExpPoly a).coeff r = if r ≤ a then (r.factorial : ℚ)⁻¹ else 0 := by
  unfold truncExpPoly
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (a + 1),
      (Polynomial.C ((j.factorial : ℚ)⁻¹) * Polynomial.X ^ j).coeff r =
        if r = j then (r.factorial : ℚ)⁻¹ else 0 := by
    intro j _
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [Finset.sum_congr rfl hterm]
  have hite : (∑ j ∈ Finset.range (a + 1), if r = j then (r.factorial : ℚ)⁻¹ else 0) =
      if r ∈ Finset.range (a + 1) then (r.factorial : ℚ)⁻¹ else 0 := by
    simp [Finset.sum_ite_eq]
  rw [hite]
  by_cases hra : r ≤ a
  · simp [hra, Nat.lt_succ_of_le hra]
  · simp [hra, show ¬ (r < a + 1) by omega]

/-- `truncExpPoly a` is nonzero and has `natDegree = a`. -/
theorem truncExpPoly_natDegree (a : Nat) :
    truncExpPoly a ≠ 0 ∧ (truncExpPoly a).natDegree = a := by
  have hca : (truncExpPoly a).coeff a ≠ 0 := by
    simp only [truncExpPoly_coeff, le_refl, ↓reduceIte]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))
  have hne : truncExpPoly a ≠ 0 := fun h => hca (by simp [h])
  have hle : (truncExpPoly a).natDegree ≤ a := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    have hnot : ¬ m ≤ a := by omega
    simp [truncExpPoly_coeff, hnot]
  have hge : a ≤ (truncExpPoly a).natDegree := Polynomial.le_natDegree_of_ne_zero hca
  exact ⟨hne, le_antisymm hle hge⟩

/-- Rescaled exponential factor `E_a(u * X) ∈ R[X]` for any `ℚ`-algebra `R`. -/
noncomputable def expFactorPoly {R : Type} [CommRing R] [Algebra ℚ R] (a : Nat) (u : R) :
    Polynomial R :=
  ∑ r ∈ Finset.range (a + 1), Polynomial.C (((r.factorial : ℚ)⁻¹) • u ^ r) * Polynomial.X ^ r

/-- `expFactorPoly a u` equals `((truncExpPoly a).map (algebraMap ℚ R)).comp (C u * X)`. -/
theorem expFactorPoly_eq_comp {R : Type} [CommRing R] [Algebra ℚ R] (a : Nat) (u : R) :
    expFactorPoly a u = ((truncExpPoly a).map (algebraMap ℚ R)).comp (Polynomial.C u * Polynomial.X) := by
  unfold expFactorPoly truncExpPoly
  rw [Polynomial.map_sum, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Algebra.smul_def]

/-- `expFactorPoly a u` has `coeff r = (r!)⁻¹ • u ^ r` for `r ≤ a` and `0` otherwise. -/
theorem expFactorPoly_coeff {R : Type} [CommRing R] [Algebra ℚ R] (a : Nat) (u : R) (r : Nat) :
    (expFactorPoly a u).coeff r = if r ≤ a then ((r.factorial : ℚ)⁻¹) • u ^ r else 0 := by
  unfold expFactorPoly
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (a + 1),
      (Polynomial.C (((j.factorial : ℚ)⁻¹) • u ^ j) * Polynomial.X ^ j).coeff r =
        if r = j then ((r.factorial : ℚ)⁻¹) • u ^ r else 0 := by
    intro j _
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [Finset.sum_congr rfl hterm]
  have hite : (∑ j ∈ Finset.range (a + 1),
        if r = j then ((r.factorial : ℚ)⁻¹) • u ^ r else 0) =
      if r ∈ Finset.range (a + 1) then ((r.factorial : ℚ)⁻¹) • u ^ r else 0 := by
    simp [Finset.sum_ite_eq]
  rw [hite]
  by_cases hra : r ≤ a
  · simp [hra, Nat.lt_succ_of_le hra]
  · simp [hra, show ¬ (r < a + 1) by omega]

/-- `natDegree (expFactorPoly a u) ≤ a`. -/
theorem expFactorPoly_natDegree_le {R : Type} [CommRing R] [Algebra ℚ R] (a : Nat) (u : R) :
    (expFactorPoly a u).natDegree ≤ a := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  have hnot : ¬ m ≤ a := by omega
  simp [expFactorPoly_coeff, hnot]

private theorem factorial_choose_rat_identity {k r l : Nat} (hrl : r + l = k) :
    ((k.factorial : ℚ) * ((r.factorial : ℚ)⁻¹ * (l.factorial : ℚ)⁻¹)) =
      ((k.choose r : Nat) : ℚ) := by
  have h1 : (r.factorial : ℚ) * (l.factorial : ℚ) * (k.choose r : ℚ) = (k.factorial : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show r ≤ k by omega)
    rw [show k - r = l by omega] at hnat
    exact_mod_cast (by linarith : r.factorial * l.factorial * k.choose r = k.factorial)
  have hr0 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp [hr0, hl0]
  linarith

/-- **Truncated Exponential Product Identity:**
For every `s : Finset ι` and `k ≤ a`, the `k`-th coefficient of `∏ v ∈ s, expFactorPoly a (u v)`
is `(k!)⁻¹ • (∑ v ∈ s, u v) ^ k`. -/
theorem prod_expFactorPoly_coeff {ι R : Type} [CommRing R] [Algebra ℚ R]
    (s : Finset ι) (a : Nat) (u : ι → R) :
    ∀ k ≤ a, (∏ v ∈ s, expFactorPoly a (u v)).coeff k =
      ((k.factorial : ℚ)⁻¹) • (∑ v ∈ s, u v) ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro k hk
      simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
      cases k with
      | zero => simp
      | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  | insert x s hx ih =>
      intro k hk
      rw [Finset.prod_insert hx, Finset.sum_insert hx, Polynomial.coeff_mul]
      have hterm : ∀ ij ∈ Finset.antidiagonal k,
          (expFactorPoly a (u x)).coeff ij.1 * (∏ v ∈ s, expFactorPoly a (u v)).coeff ij.2 =
          ((k.factorial : ℚ)⁻¹) •
            (((k.choose ij.1 : Nat) : ℚ) • (u x ^ ij.1 * (∑ v ∈ s, u v) ^ ij.2)) := by
        intro ij hij
        rw [Finset.mem_antidiagonal] at hij
        have h1 : ij.1 ≤ a := by omega
        have h2 : ij.2 ≤ a := by omega
        simp only [expFactorPoly_coeff, h1, ↓reduceIte, ih ij.2 h2]
        have hrat := factorial_choose_rat_identity hij
        have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        calc (((ij.1.factorial : ℚ)⁻¹) • u x ^ ij.1) *
              (((ij.2.factorial : ℚ)⁻¹) • (∑ v ∈ s, u v) ^ ij.2)
            = (((ij.1.factorial : ℚ)⁻¹ * (ij.2.factorial : ℚ)⁻¹)) •
                (u x ^ ij.1 * (∑ v ∈ s, u v) ^ ij.2) := by
              simp [Algebra.smul_def, mul_assoc, mul_left_comm]
          _ = (((k.factorial : ℚ)⁻¹) * ((k.factorial : ℚ) *
                ((ij.1.factorial : ℚ)⁻¹ * (ij.2.factorial : ℚ)⁻¹))) •
                (u x ^ ij.1 * (∑ v ∈ s, u v) ^ ij.2) := by
              rw [← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
          _ = ((k.factorial : ℚ)⁻¹) •
                (((k.choose ij.1 : Nat) : ℚ) • (u x ^ ij.1 * (∑ v ∈ s, u v) ^ ij.2)) := by
              rw [hrat, ← mul_smul]
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]
      congr 1
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun r l => ((k.choose r : Nat) : ℚ) • (u x ^ r * (∑ v ∈ s, u v) ^ l))]
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Algebra.smul_def, mul_assoc, mul_comm]

/-- **Lagrange Coefficient Extraction Lemma:**
Any polynomial `P : Polynomial R` over a `ℚ`-algebra domain `R` with `P.degree < N` is recovered
coefficientwise from its evaluations at `N` distinct rational points `v : Fin N → ℚ`. -/
theorem poly_coeff_eq_lagrange_sum {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
    (N : Nat) (v : Fin N → ℚ) (hv : Function.Injective v)
    (P : Polynomial R) (hdeg : P.degree < (N : WithBot Nat)) (k : Nat) :
    P.coeff k = ∑ i : Fin N, ((Lagrange.basis Finset.univ v i).coeff k) •
      P.eval (algebraMap ℚ R (v i)) := by
  classical
  let s : Finset (Fin N) := Finset.univ
  let w : Fin N → R := fun i => algebraMap ℚ R (v i)
  have hw_inj : Set.InjOn w s := by
    intro a _ b _ hab
    exact hv ((algebraMap ℚ R).injective hab)
  let Q : Polynomial R :=
    ∑ i ∈ s, Polynomial.C (P.eval (w i)) * (Lagrange.basis s v i).map (algebraMap ℚ R)
  have hQ_deg : Q.degree < (s.card : WithBot Nat) := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hs0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun x => Fin.elim0 x
      simp [Q, hs0]
    · refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe s.card)).mpr fun i hi => ?_)
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have hc : (Polynomial.C (P.eval (w i))).degree ≤ 0 := Polynomial.degree_C_le
      have hb : ((Lagrange.basis s v i).map (algebraMap ℚ R)).degree ≤ ↑(s.card - 1) := by
        refine (Polynomial.degree_map_le).trans ?_
        exact (Lagrange.degree_basis hv.injOn hi).le
      have hcard : s.card = N := Finset.card_fin N
      calc (Polynomial.C (P.eval (w i))).degree +
            ((Lagrange.basis s v i).map (algebraMap ℚ R)).degree
          ≤ 0 + ↑(s.card - 1) := add_le_add hc hb
        _ = ((s.card - 1 : Nat) : WithBot Nat) := zero_add _
        _ < (s.card : WithBot Nat) :=
          WithBot.coe_lt_coe.mpr (Nat.sub_lt (by rw [hcard]; exact hNpos) Nat.zero_lt_one)
  have hP_deg : P.degree < (s.card : WithBot Nat) := by
    simpa [s, Finset.card_fin] using hdeg
  have heval : ∀ j ∈ s, P.eval (w j) = Q.eval (w j) := by
    intro j hj
    dsimp only [Q]
    rw [Polynomial.eval_finsetSum]
    symm
    rw [← Finset.add_sum_erase s _ hj]
    have hself : (Polynomial.C (P.eval (w j)) *
        ((Lagrange.basis s v j).map (algebraMap ℚ R))).eval (w j) = P.eval (w j) := by
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      dsimp only [w]
      rw [Polynomial.eval_map, Polynomial.eval₂_hom,
        Lagrange.eval_basis_self hv.injOn hj, map_one, mul_one]
    have hrest : ∑ i ∈ s.erase j, (Polynomial.C (P.eval (w i)) *
        ((Lagrange.basis s v i).map (algebraMap ℚ R))).eval (w j) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      rw [Polynomial.eval_mul]
      dsimp only [w]
      rw [Polynomial.eval_map, Polynomial.eval₂_hom,
        Lagrange.eval_basis_of_ne hne hj, map_zero, mul_zero]
    rw [hself, hrest, add_zero]
  have hPQ : P = Q := Polynomial.eq_of_degrees_lt_of_eval_index_eq s hw_inj hP_deg hQ_deg heval
  conv_lhs => rw [hPQ]
  dsimp only [Q]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm, ← Algebra.smul_def]

/-- Rational interpolation nodes `α_i = (i + 1) ^ b` used in Saxena's duality identity. -/
def saxenaNodes (N b : Nat) : Fin N → ℚ :=
  fun i => ((i.val + 1 : Nat) : ℚ) ^ b

/-- `saxenaNodes N b` is injective whenever `1 ≤ b`. -/
theorem saxenaNodes_injective (N b : Nat) (hb : 1 ≤ b) :
    Function.Injective (saxenaNodes N b) := by
  intro i j hij
  dsimp only [saxenaNodes] at hij
  have hpow : (i.val + 1) ^ b = (j.val + 1) ^ b := by exact_mod_cast hij
  have heq : i.val + 1 = j.val + 1 := Nat.pow_left_injective (by omega) hpow
  exact Fin.ext (by omega)

/-- Lagrange interpolation weights `β_i` for extracting `[Z^a]` in Saxena's duality identity. -/
noncomputable def saxenaWeights (M a b : Nat) : Fin (M * a + 1) → ℚ :=
  fun i => (a.factorial : ℚ) * (Lagrange.basis Finset.univ (saxenaNodes (M * a + 1) b) i).coeff a

/-- **Saxena's Power-Sum Duality Identity (`saxena_power_sum_duality`):**
For any `M : Nat`, `a : Nat`, `1 ≤ b`, any `ℚ`-algebra `R`, and any `u : Fin M → R`,
`(∑ v : Fin M, u v) ^ a` equals
`∑ i : Fin (M * a + 1), (saxenaWeights M a b i) • ∏ v, (expFactorPoly a (u v)).eval (...)`. -/
theorem saxena_power_sum_duality {M a b : Nat} (hb : 1 ≤ b) {R : Type} [CommRing R] [Algebra ℚ R]
    (u : Fin M → R) :
    (∑ v : Fin M, u v) ^ a =
      ∑ i : Fin (M * a + 1),
        (saxenaWeights M a b i) •
          ∏ v : Fin M, (expFactorPoly a (u v)).eval
            (algebraMap ℚ R (saxenaNodes (M * a + 1) b i)) := by
  classical
  suffices hgen :
      (∑ v : Fin M, (MvPolynomial.X v : MvPolynomial (Fin M) ℚ)) ^ a =
        ∑ i : Fin (M * a + 1),
          (saxenaWeights M a b i) •
            ∏ v : Fin M, (expFactorPoly a (MvPolynomial.X v : MvPolynomial (Fin M) ℚ)).eval
              (algebraMap ℚ (MvPolynomial (Fin M) ℚ) (saxenaNodes (M * a + 1) b i)) by
    have hmap := congrArg (MvPolynomial.aeval u) hgen
    have hmap_eval : ∀ (x : MvPolynomial (Fin M) ℚ) (q : ℚ),
        MvPolynomial.aeval u ((expFactorPoly a x).eval (MvPolynomial.C q)) =
          (expFactorPoly a (MvPolynomial.aeval u x)).eval (algebraMap ℚ R q) := by
      intro x q
      unfold expFactorPoly
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_smul, map_mul, map_pow,
        MvPolynomial.aeval_C]
    simpa [map_sum, map_pow, map_smul, map_prod, MvPolynomial.algebraMap_eq, hmap_eval] using hmap
  set P : Polynomial (MvPolynomial (Fin M) ℚ) :=
    ∏ v : Fin M, expFactorPoly a (MvPolynomial.X v : MvPolynomial (Fin M) ℚ)
  have hdegP : P.degree < ((M * a + 1 : Nat) : WithBot Nat) := by
    have hnat : P.natDegree ≤ M * a := by
      calc P.natDegree ≤ ∑ _v : Fin M, a := by
            refine (Polynomial.natDegree_prod_le _ _).trans ?_
            refine Finset.sum_le_sum fun v _ => expFactorPoly_natDegree_le a _
        _ = M * a := by simp
    rcases eq_or_ne P 0 with hP0 | hP0
    · rw [hP0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hP0]
      exact_mod_cast (by omega : P.natDegree < M * a + 1)
  have hcoeff := poly_coeff_eq_lagrange_sum (M * a + 1) (saxenaNodes (M * a + 1) b)
    (saxenaNodes_injective (M * a + 1) b hb) P hdegP a
  have hprod_coeff := prod_expFactorPoly_coeff (Finset.univ : Finset (Fin M)) a
    (fun v => (MvPolynomial.X v : MvPolynomial (Fin M) ℚ)) a (le_refl a)
  change P.coeff a = _ at hprod_coeff
  rw [hprod_coeff] at hcoeff
  have hsmul := congrArg (fun z : MvPolynomial (Fin M) ℚ => (a.factorial : ℚ) • z) hcoeff
  have ha0 : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  rw [← mul_smul, mul_inv_cancel₀ ha0, one_smul] at hsmul
  rw [hsmul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_smul]
  dsimp only [saxenaWeights, P]
  rw [Polynomial.eval_prod]

/-! ## Section 4: Cyclotomic–Radical Splitting Tower & Linear Factorization -/

private theorem finrank_splittingFieldAux_le :
    ∀ (n : Nat) {K : Type} [Field K] (f : Polynomial K), f ≠ 0 → f.natDegree = n →
      Module.finrank K (Polynomial.SplittingFieldAux n f) ≤ n.factorial
  | 0, K, _, f, _, _ => by
      change Module.finrank K K ≤ 1
      rw [Module.finrank_self]
  | n + 1, K, _, f, hf0, hfn => by
      have : Fact (Irreducible f.factor) := Polynomial.fact_irreducible_factor f
      have hdvd : f.factor ∣ f := Polynomial.factor_dvd_of_natDegree_ne_zero (by omega)
      have hfac0 : f.factor ≠ 0 := (Polynomial.irreducible_factor f).ne_zero
      have hfac_le : f.factor.natDegree ≤ n + 1 := by
        calc f.factor.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hdvd hf0
          _ = n + 1 := hfn
      have hfin_fac : Module.finrank K (AdjoinRoot f.factor) = f.factor.natDegree := by
        rw [PowerBasis.finrank (AdjoinRoot.powerBasis hfac0), AdjoinRoot.powerBasis_dim]
      have hrem0 : f.removeFactor ≠ 0 := by
        intro hrem
        have hmul := Polynomial.X_sub_C_mul_removeFactor f (by omega)
        rw [hrem, mul_zero] at hmul
        exact (Polynomial.map_ne_zero_iff (AdjoinRoot.of f.factor).injective).mpr hf0 hmul.symm
      have hih := finrank_splittingFieldAux_le n f.removeFactor hrem0
        (Polynomial.natDegree_removeFactor' hfn)
      have hmul_fin := Module.finrank_mul_finrank K (AdjoinRoot f.factor)
        (Polynomial.SplittingFieldAux n f.removeFactor)
      change Module.finrank K (Polynomial.SplittingFieldAux n f.removeFactor) ≤ _
      rw [← hmul_fin, hfin_fac]
      rw [Nat.factorial_succ]
      exact Nat.mul_le_mul hfac_le hih

private theorem finrank_splittingField_le {K : Type} [Field K] (f : Polynomial K) (hf0 : f ≠ 0) :
    Module.finrank K f.SplittingField ≤ f.natDegree.factorial := by
  have heq : Module.finrank K f.SplittingField =
      Module.finrank K (Polynomial.SplittingFieldAux f.natDegree f) :=
    (Polynomial.SplittingField.algEquivSplittingFieldAux f).toLinearEquiv.finrank_eq
  rw [heq]
  exact finrank_splittingFieldAux_le f.natDegree f hf0 rfl

private theorem X_pow_sub_C_eq_prod_of_root {L : Type} [Field L] {b : Nat} (hb : 1 ≤ b)
    {ω s : L} (hω : IsPrimitiveRoot ω b) :
    (Polynomial.X ^ b - Polynomial.C (s ^ b) : Polynomial L) =
      ∏ j : Fin b, (Polynomial.X - Polynomial.C (s * ω ^ j.val)) := by
  classical
  by_cases hs : s = 0
  · subst hs
    rw [zero_pow (by omega), map_zero, sub_zero]
    have hconst : (∏ j : Fin b, (Polynomial.X - Polynomial.C (0 * ω ^ j.val) : Polynomial L)) =
        ∏ _j : Fin b, Polynomial.X := by
      refine Finset.prod_congr rfl fun j _ => by simp
    rw [hconst, Finset.prod_const, Finset.card_fin]
  · let P : Polynomial L := Polynomial.X ^ b - Polynomial.C (s ^ b)
    have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C (s ^ b) (by omega)
    have hP_deg : P.natDegree = b := Polynomial.natDegree_X_pow_sub_C
    let f : Fin b → L := fun j => s * ω ^ j.val
    have hinj : Function.Injective f := by
      intro i j hij
      dsimp only [f] at hij
      have hpow : ω ^ i.val = ω ^ j.val := mul_left_cancel₀ hs hij
      exact Fin.ext (hω.pow_inj i.isLt j.isLt hpow)
    let M : Finset L := Finset.univ.map ⟨f, hinj⟩
    have hM_card : M.card = b := by simp [M]
    have hM_roots : ∀ x ∈ M, x ∈ P.roots := by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      rw [Polynomial.mem_roots hP_monic.ne_zero, Polynomial.IsRoot.def]
      dsimp only [P, f, Function.Embedding.coeFn_mk]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        mul_pow]
      rw [← pow_mul, mul_comm j.val b, pow_mul, hω.pow_eq_one, one_pow, mul_one, sub_self]
    have hM_le : M.val ≤ P.roots := Multiset.le_iff_subset M.nodup |>.mpr hM_roots
    have hM_val : M.val.card = b := hM_card
    have hcard_le : b ≤ P.roots.card := by
      simpa [hM_val] using Multiset.card_le_card hM_le
    have hcard_ge : P.roots.card ≤ b := by
      rw [← hP_deg]
      exact Polynomial.card_roots' P
    have hroots_eq : P.roots = M.val :=
      (Multiset.eq_of_le_of_card_le hM_le (by omega)).symm
    have hsplits : P.Splits := Polynomial.splits_iff_card_roots.mpr (by omega)
    change P = ∏ j : Fin b, (Polynomial.X - Polynomial.C (s * ω ^ j.val))
    rw [hsplits.eq_prod_roots_of_monic hP_monic, hroots_eq]
    have hmap : (M.val.map (fun a => Polynomial.X - Polynomial.C a)).prod =
        ∏ x ∈ M, (Polynomial.X - Polynomial.C x) := rfl
    rw [hmap, Finset.prod_map]
    rfl

private structure RootTower (Kbase : Type) [Field Kbase] [Algebra ℚ Kbase] where
  carrier : Type
  [field : Field carrier]
  [algebraBase : Algebra Kbase carrier]
  [algebraQ : Algebra ℚ carrier]
  [towerQ : IsScalarTower ℚ Kbase carrier]
  [fin : FiniteDimensional Kbase carrier]
  [charZero : CharZero carrier]

attribute [instance] RootTower.field RootTower.algebraBase RootTower.algebraQ
  RootTower.towerQ RootTower.fin RootTower.charZero

private noncomputable def adjoinSingleBthRoot {Kbase : Type} [Field Kbase] [Algebra ℚ Kbase]
    (b : Nat) (hb : 1 ≤ b) (T : RootTower Kbase) (r : Kbase) :
    Σ T' : RootTower Kbase,
      { _φ : T.carrier →ₐ[Kbase] T'.carrier //
        Module.finrank Kbase T'.carrier ≤ b * Module.finrank Kbase T.carrier ∧
        ∃ s : T'.carrier, s ^ b = algebraMap Kbase T'.carrier r } :=
  let g : Polynomial T.carrier := Polynomial.X ^ b - Polynomial.C (algebraMap Kbase T.carrier r)
  have hg_deg : g.natDegree = b := Polynomial.natDegree_X_pow_sub_C
  have hg_ne0 : g ≠ 0 := by
    intro h0
    have : g.natDegree = 0 := by rw [h0, Polynomial.natDegree_zero]
    omega
  have hirr : Irreducible g.factor := Polynomial.irreducible_factor g
  letI : Fact (Irreducible g.factor) := ⟨hirr⟩
  let T' : RootTower Kbase :=
    { carrier := AdjoinRoot g.factor
      field := inferInstance
      algebraBase := inferInstance
      algebraQ := inferInstance
      towerQ := inferInstance
      fin := by
        have : FiniteDimensional Kbase T.carrier := inferInstance
        have : FiniteDimensional T.carrier (AdjoinRoot g.factor) :=
          (AdjoinRoot.powerBasis hirr.ne_zero).finite
        exact Module.Finite.trans (R := Kbase) (A := T.carrier) (M := AdjoinRoot g.factor)
      charZero := charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot g.factor)).injective }
  have hfin_step : Module.finrank T.carrier (AdjoinRoot g.factor) ≤ b := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hirr.ne_zero), AdjoinRoot.powerBasis_dim,
      ← hg_deg]
    exact Polynomial.natDegree_le_of_dvd
      (Polynomial.factor_dvd_of_natDegree_ne_zero (by omega)) hg_ne0
  have hfin_total : Module.finrank Kbase (AdjoinRoot g.factor) ≤
      b * Module.finrank Kbase T.carrier := by
    rw [← Module.finrank_mul_finrank Kbase T.carrier (AdjoinRoot g.factor), mul_comm]
    exact Nat.mul_le_mul_right _ hfin_step
  have hroot : (AdjoinRoot.root g.factor) ^ b = algebraMap Kbase (AdjoinRoot g.factor) r := by
    have hdvd : g.factor ∣ g := Polynomial.factor_dvd_of_natDegree_ne_zero (by omega)
    have hmk : AdjoinRoot.mk g.factor g = 0 :=
      AdjoinRoot.mk_eq_zero.mpr hdvd
    have hev : Polynomial.eval₂ (AdjoinRoot.of g.factor) (AdjoinRoot.root g.factor) g = 0 := by
      change Polynomial.aeval (AdjoinRoot.root g.factor) g = 0
      rw [AdjoinRoot.aeval_eq]
      exact hmk
    dsimp only [g] at hev
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hev
    rw [sub_eq_zero] at hev
    have halg : AdjoinRoot.of g.factor (algebraMap Kbase T.carrier r) =
        algebraMap Kbase (AdjoinRoot g.factor) r :=
      (IsScalarTower.algebraMap_apply Kbase T.carrier (AdjoinRoot g.factor) r).symm
    exact hev.trans halg
  ⟨T', ⟨IsScalarTower.toAlgHom Kbase T.carrier (AdjoinRoot g.factor),
    hfin_total, AdjoinRoot.root g.factor, hroot⟩⟩

private noncomputable def adjoinRootsList {Kbase : Type} [Field Kbase] [Algebra ℚ Kbase]
    (b : Nat) (hb : 1 ≤ b) :
    (rs : List Kbase) →
      Σ T : RootTower Kbase,
        PLift (Module.finrank Kbase T.carrier ≤ b ^ rs.length ∧
          ∀ r ∈ rs, ∃ s : T.carrier, s ^ b = algebraMap Kbase T.carrier r)
  | [] =>
      let T0 : RootTower Kbase :=
        { carrier := Kbase
          field := inferInstance
          algebraBase := inferInstance
          algebraQ := inferInstance
          towerQ := inferInstance
          fin := inferInstance
          charZero := charZero_of_injective_algebraMap (algebraMap ℚ Kbase).injective }
      ⟨T0, ⟨by simp [T0, Module.finrank_self], fun _ h => by cases h⟩⟩
  | r :: rs =>
      let prev := adjoinRootsList b hb rs
      let step := adjoinSingleBthRoot b hb prev.1 r
      let φ := step.2.val
      have hfin : Module.finrank Kbase step.1.carrier ≤ b ^ (r :: rs).length := by
        calc Module.finrank Kbase step.1.carrier
            ≤ b * Module.finrank Kbase prev.1.carrier := step.2.property.1
          _ ≤ b * b ^ rs.length := Nat.mul_le_mul_left b prev.2.down.1
          _ = b ^ (r :: rs).length := by simp [List.length_cons, pow_succ, mul_comm]
      have hroots : ∀ r' ∈ r :: rs, ∃ s : step.1.carrier, s ^ b = algebraMap Kbase step.1.carrier r' := by
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hmem
        · exact step.2.property.2
        · obtain ⟨s0, hs0⟩ := prev.2.down.2 r' hmem
          refine ⟨φ s0, ?_⟩
          rw [← map_pow, hs0, φ.commutes]
      ⟨step.1, ⟨hfin, hroots⟩⟩

/-- Splitting field tower `GKKSField a b` over `ℚ`: adjoins a `(2 * b)`-th root of unity,
all roots `γ₁, ..., γ_a` of `E_a`, and one `b`-th root of each `γ_m`. -/
noncomputable def GKKSField (a b : Nat) (hb : 1 ≤ b) : Type :=
  let K₀ := CyclotomicField (2 * b) ℚ
  let K₁ := ((truncExpPoly a).map (algebraMap ℚ K₀)).SplittingField
  (adjoinRootsList b hb
    (((truncExpPoly a).map (algebraMap ℚ K₁)).roots.toList)).1.carrier

private noncomputable def gkksTower (a b : Nat) (hb : 1 ≤ b) :
    RootTower ((truncExpPoly a).map (algebraMap ℚ (CyclotomicField (2 * b) ℚ))).SplittingField :=
  (adjoinRootsList b hb
    (((truncExpPoly a).map
      (algebraMap ℚ ((truncExpPoly a).map (algebraMap ℚ (CyclotomicField (2 * b) ℚ))).SplittingField)).roots.toList)).1

noncomputable instance (a b : Nat) (hb : 1 ≤ b) : Field (GKKSField a b hb) :=
  (gkksTower a b hb).field

noncomputable instance (a b : Nat) (hb : 1 ≤ b) : Algebra ℚ (GKKSField a b hb) :=
  (gkksTower a b hb).algebraQ

private noncomputable instance (a b : Nat) (hb : 1 ≤ b) :
    Algebra (((truncExpPoly a).map (algebraMap ℚ (CyclotomicField (2 * b) ℚ))).SplittingField)
      (GKKSField a b hb) :=
  (gkksTower a b hb).algebraBase

private noncomputable instance (a b : Nat) (hb : 1 ≤ b) :
    IsScalarTower ℚ
      (((truncExpPoly a).map (algebraMap ℚ (CyclotomicField (2 * b) ℚ))).SplittingField)
      (GKKSField a b hb) :=
  (gkksTower a b hb).towerQ

private instance (a b : Nat) (hb : 1 ≤ b) :
    FiniteDimensional
      (((truncExpPoly a).map (algebraMap ℚ (CyclotomicField (2 * b) ℚ))).SplittingField)
      (GKKSField a b hb) :=
  (gkksTower a b hb).fin

instance (a b : Nat) (hb : 1 ≤ b) : CharZero (GKKSField a b hb) :=
  (gkksTower a b hb).charZero

instance (a b : Nat) (hb : 1 ≤ b) : FiniteDimensional ℚ (GKKSField a b hb) := by
  let K₁ := ((truncExpPoly a).map (algebraMap ℚ (CyclotomicField (2 * b) ℚ))).SplittingField
  have : FiniteDimensional ℚ (CyclotomicField (2 * b) ℚ) := inferInstance
  have : FiniteDimensional (CyclotomicField (2 * b) ℚ) K₁ := inferInstance
  have : FiniteDimensional ℚ K₁ :=
    Module.Finite.trans (R := ℚ) (A := CyclotomicField (2 * b) ℚ) (M := K₁)
  exact Module.Finite.trans (R := ℚ) (A := K₁) (M := GKKSField a b hb)

/-- Explicit dimension bound `[GKKSField a b hb : ℚ] ≤ (2 * b) * (a + 1)^a * b^a`. -/
theorem gkksField_finrank_le (a b : Nat) (hb : 1 ≤ b) :
    Module.finrank ℚ (GKKSField a b hb) ≤ 2 * b * a.factorial * b ^ a := by
  let f₁ : Polynomial (CyclotomicField (2 * b) ℚ) :=
    (truncExpPoly a).map (algebraMap ℚ (CyclotomicField (2 * b) ℚ))
  let K₁ := f₁.SplittingField
  have hK₀ : Module.finrank ℚ (CyclotomicField (2 * b) ℚ) ≤ 2 * b := by
    have : NeZero (2 * b) := ⟨by omega⟩
    have : NeZero ((2 * b : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
    have : IsCyclotomicExtension {2 * b} ℚ (CyclotomicField (2 * b) ℚ) :=
      CyclotomicField.isCyclotomicExtension (n := 2 * b) (K := ℚ)
    rw [IsCyclotomicExtension.finrank (n := 2 * b) (CyclotomicField (2 * b) ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by omega))]
    exact Nat.totient_le (2 * b)
  have hf₁_ne0 : f₁ ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ (CyclotomicField (2 * b) ℚ)).injective).mpr
      (truncExpPoly_natDegree a).1
  have hf₁_deg : f₁.natDegree = a := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ (CyclotomicField (2 * b) ℚ)).injective]
    exact (truncExpPoly_natDegree a).2
  have hK₁ : Module.finrank (CyclotomicField (2 * b) ℚ) K₁ ≤ a.factorial := by
    have h := finrank_splittingField_le f₁ hf₁_ne0
    rw [hf₁_deg] at h
    exact h
  have hK₂_deg : (((truncExpPoly a).map (algebraMap ℚ K₁)).roots.toList).length ≤ a := by
    rw [Multiset.length_toList]
    calc ((truncExpPoly a).map (algebraMap ℚ K₁)).roots.card
        ≤ ((truncExpPoly a).map (algebraMap ℚ K₁)).natDegree := Polynomial.card_roots' _
      _ = a := by
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K₁).injective]
          exact (truncExpPoly_natDegree a).2
  have hK₂ : Module.finrank K₁ (GKKSField a b hb) ≤ b ^ a := by
    have h := (adjoinRootsList b hb
      (((truncExpPoly a).map (algebraMap ℚ K₁)).roots.toList)).2.down.1
    exact h.trans (Nat.pow_le_pow_right hb hK₂_deg)
  have h12 : Module.finrank ℚ K₁ =
      Module.finrank ℚ (CyclotomicField (2 * b) ℚ) *
        Module.finrank (CyclotomicField (2 * b) ℚ) K₁ :=
    (Module.finrank_mul_finrank ℚ (CyclotomicField (2 * b) ℚ) K₁).symm
  have h012 : Module.finrank ℚ (GKKSField a b hb) =
      Module.finrank ℚ K₁ * Module.finrank K₁ (GKKSField a b hb) :=
    (Module.finrank_mul_finrank ℚ K₁ (GKKSField a b hb)).symm
  rw [h012, h12]
  exact Nat.mul_le_mul (Nat.mul_le_mul hK₀ hK₁) hK₂

/-- Every polynomial `E_a(s * q^b * L^b)` over `GKKSField a b hb` (for `s ∈ {+1, -1}` and `q : ℚ`)
factors as a scalar multiple of a product of `a * b` linear forms over `GKKSField a b hb`. -/
theorem expFactor_splits_over_gkksField (a b : Nat) (hb : 1 ≤ b) {n : Nat}
    (s : ℚ) (hs : s = 1 ∨ s = -1) (q : ℚ) (L : LinearForm ℚ n) :
    ∃ (c : GKKSField a b hb) (ls : List (LinearForm (GKKSField a b hb) n)),
      ls.length = a * b ∧
      (expFactorPoly a (MvPolynomial.C (algebraMap ℚ (GKKSField a b hb) s) *
        (MvPolynomial.C (algebraMap ℚ (GKKSField a b hb) q) *
          (LinearFormExt.mapRingHom (algebraMap ℚ (GKKSField a b hb)) L).toMvPoly) ^ b)).eval 1 =
        MvPolynomial.C c * (ls.map LinearForm.toMvPoly).prod := by
  classical
  let f₁ : Polynomial (CyclotomicField (2 * b) ℚ) :=
    (truncExpPoly a).map (algebraMap ℚ (CyclotomicField (2 * b) ℚ))
  let K₁ := f₁.SplittingField
  let K := GKKSField a b hb
  have : NeZero (2 * b) := ⟨by omega⟩
  have : NeZero ((2 * b : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  have : IsCyclotomicExtension {2 * b} ℚ (CyclotomicField (2 * b) ℚ) :=
    CyclotomicField.isCyclotomicExtension (n := 2 * b) (K := ℚ)
  let ζ₀ : CyclotomicField (2 * b) ℚ := IsCyclotomicExtension.zeta (2 * b) ℚ (CyclotomicField (2 * b) ℚ)
  have hζ₀ : IsPrimitiveRoot ζ₀ (2 * b) :=
    IsCyclotomicExtension.zeta_spec (2 * b) ℚ (CyclotomicField (2 * b) ℚ)
  have hζ₀_b : ζ₀ ^ b = -1 := by
    have hsq : (ζ₀ ^ b) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm b 2]
      exact hζ₀.pow_eq_one
    have hne1 : ζ₀ ^ b ≠ 1 := hζ₀.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have hfac : (ζ₀ ^ b - 1) * (ζ₀ ^ b + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hne1
    · exact eq_neg_of_add_eq_zero_left h
  have hω₀ : IsPrimitiveRoot (ζ₀ ^ 2) b := hζ₀.pow (by omega : 0 < 2 * b) rfl
  let ι₀ : CyclotomicField (2 * b) ℚ →+* K₁ := algebraMap (CyclotomicField (2 * b) ℚ) K₁
  let ι₁ : K₁ →+* K := algebraMap K₁ K
  let ζ : K := ι₁ (ι₀ ζ₀)
  let ω : K := ζ ^ 2
  have hζ_b : ζ ^ b = -1 := by
    dsimp only [ζ]
    rw [← map_pow, ← map_pow, hζ₀_b, map_neg, map_one, map_neg, map_one]
  have hω : IsPrimitiveRoot ω b := by
    have h01 : IsPrimitiveRoot (ι₁ (ι₀ (ζ₀ ^ 2))) b :=
      (hω₀.map_of_injective ι₀.injective).map_of_injective ι₁.injective
    simpa [ω, ζ] using h01
  -- Factor `(truncExpPoly a).map (algebraMap ℚ K₁)` over `K₁`
  have hsplits₁ : ((truncExpPoly a).map (algebraMap ℚ K₁)).Splits := by
    have heq : (truncExpPoly a).map (algebraMap ℚ K₁) = f₁.map ι₀ := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ (CyclotomicField (2 * b) ℚ) K₁]
    rw [heq]
    exact Polynomial.SplittingField.splits f₁
  let roots₁ : List K₁ := ((truncExpPoly a).map (algebraMap ℚ K₁)).roots.toList
  have hroots₁_len : roots₁.length = a := by
    rw [Multiset.length_toList, ← hsplits₁.natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K₁).injective]
    exact (truncExpPoly_natDegree a).2
  have hE_eq₁ : (truncExpPoly a).map (algebraMap ℚ K₁) =
      Polynomial.C ((truncExpPoly a).map (algebraMap ℚ K₁)).leadingCoeff *
        (roots₁.map fun r => Polynomial.X - Polynomial.C r).prod := by
    have hmult := hsplits₁.eq_prod_roots
    have hto : ((truncExpPoly a).map (algebraMap ℚ K₁)).roots = (roots₁ : Multiset K₁) :=
      (Multiset.coe_toList _).symm
    conv_lhs => rw [hmult, hto]
    rfl
  let c₁ : K₁ := ((truncExpPoly a).map (algebraMap ℚ K₁)).leadingCoeff
  have hE_eq_K : (truncExpPoly a).map (algebraMap ℚ K) =
      Polynomial.C (ι₁ c₁) * (roots₁.map fun r => Polynomial.X - Polynomial.C (ι₁ r)).prod := by
    have hmap := congrArg (Polynomial.map ι₁) hE_eq₁
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ K₁ K] at hmap
    rw [hmap, Polynomial.map_mul, Polynomial.map_C]
    congr 1
    rw [Polynomial.map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ => by simp
  have hchoose_root : ∀ r ∈ roots₁, ∃ u : K, u ^ b = ι₁ r :=
    (adjoinRootsList b hb roots₁).2.down.2
  let factorRoot : K₁ → K := fun r =>
    if hr : r ∈ roots₁ then Classical.choose (hchoose_root r hr) else 0
  have hfactorRoot_pow : ∀ r ∈ roots₁, factorRoot r ^ b = ι₁ r := by
    intro r hr
    simp only [factorRoot, hr, ↓reduceDIte]
    exact Classical.choose_spec (hchoose_root r hr)
  let signFactor : K := if s = 1 then 1 else ζ
  let Lq : LinearForm K n :=
    LinearFormExt.smul (algebraMap ℚ K q) (LinearFormExt.mapRingHom (algebraMap ℚ K) L)
  let mkFactor (r : K₁) (j : Fin b) : LinearForm K n :=
    LinearFormExt.add Lq (LinearFormExt.const n (- (signFactor * factorRoot r * ω ^ j.val)))
  let ls : List (LinearForm K n) :=
    roots₁.flatMap fun r => (List.finRange b).map fun j => mkFactor r j
  have hls_len : ls.length = a * b := by
    dsimp only [ls]
    clear * - hroots₁_len
    have hfl : ∀ (xs : List K₁),
        (xs.flatMap fun r => (List.finRange b).map fun j => mkFactor r j).length =
          xs.length * b := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
          simp [List.flatMap_cons, List.length_map, List.length_finRange, ih, Nat.add_mul]; omega
    rw [hfl, hroots₁_len]
  let Z : MvPolynomial (Fin n) K := Lq.toMvPoly
  have hZ : Z = MvPolynomial.C (algebraMap ℚ K q) *
      (LinearFormExt.mapRingHom (algebraMap ℚ K) L).toMvPoly := by
    simp [Z, Lq]
  let sK : K := algebraMap ℚ K s
  have hsK_sq : sK * sK = 1 := by
    rcases hs with rfl | rfl
    · simp [sK]
    · simp [sK]; ring
  have hsign_pow : signFactor ^ b = sK := by
    rcases hs with rfl | rfl
    · simp [signFactor, sK]
    · have hne : (-1 : ℚ) ≠ 1 := by norm_num
      simp only [signFactor, hne, ↓reduceIte, hζ_b, sK, map_neg, map_one]
  refine ⟨ι₁ c₁ * sK ^ a, ls, hls_len, ?_⟩
  rw [expFactorPoly_eq_comp]
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one]
  rw [← hZ]
  have hmap_poly : (truncExpPoly a).map (algebraMap ℚ (MvPolynomial (Fin n) K)) =
      ((truncExpPoly a).map (algebraMap ℚ K)).map MvPolynomial.C := by
    rw [Polynomial.map_map]
    rfl
  rw [hmap_poly, hE_eq_K, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_list_prod,
    List.map_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_list_prod, List.map_map]
  have hfactor : ∀ r ∈ roots₁,
      Polynomial.eval (MvPolynomial.C sK * Z ^ b)
        (Polynomial.map MvPolynomial.C (Polynomial.X - Polynomial.C (ι₁ r))) =
      MvPolynomial.C sK * ((List.finRange b).map fun j => (mkFactor r j).toMvPoly).prod := by
    intro r hr
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hs_eq : MvPolynomial.C sK * Z ^ b - MvPolynomial.C (ι₁ r) =
        MvPolynomial.C sK * (Z ^ b - MvPolynomial.C (sK * ι₁ r)) := by
      calc MvPolynomial.C sK * Z ^ b - MvPolynomial.C (ι₁ r)
          = MvPolynomial.C sK * Z ^ b - MvPolynomial.C (sK * sK * ι₁ r) := by
            rw [hsK_sq, one_mul]
        _ = MvPolynomial.C sK * (Z ^ b - MvPolynomial.C (sK * ι₁ r)) := by
            rw [mul_assoc, map_mul, mul_sub]
    rw [hs_eq]
    congr 1
    have hpow_root : (signFactor * factorRoot r) ^ b = sK * ι₁ r := by
      rw [mul_pow, hsign_pow, hfactorRoot_pow r hr]
    have hsplit := X_pow_sub_C_eq_prod_of_root hb hω (s := signFactor * factorRoot r)
    rw [hpow_root] at hsplit
    have hev := congrArg (fun p : Polynomial K => (p.map MvPolynomial.C).eval Z) hsplit
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.map_prod, Polynomial.eval_prod] at hev
    rw [hev]
    have hfin_prod :
        (∏ j : Fin b, (Z - MvPolynomial.C (signFactor * factorRoot r * ω ^ j.val))) =
        ((List.finRange b).map fun j => (mkFactor r j).toMvPoly).prod := by
      rw [Fin.prod_univ_def]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [mkFactor, LinearFormExt.add_toMvPoly, LinearFormExt.const_toMvPoly,
        map_neg, ← sub_eq_add_neg, Z]
    exact hfin_prod
  have hprod_roots :
      (roots₁.map fun r => Polynomial.eval (MvPolynomial.C sK * Z ^ b)
        (Polynomial.map MvPolynomial.C (Polynomial.X - Polynomial.C (ι₁ r)))).prod =
      MvPolynomial.C (sK ^ a) * (ls.map LinearForm.toMvPoly).prod := by
    have haux : ∀ (xs : List K₁), (∀ r ∈ xs, r ∈ roots₁) →
        (xs.map fun r => Polynomial.eval (MvPolynomial.C sK * Z ^ b)
          (Polynomial.map MvPolynomial.C (Polynomial.X - Polynomial.C (ι₁ r)))).prod =
        MvPolynomial.C (sK ^ xs.length) *
          ((xs.flatMap fun r => (List.finRange b).map fun j => mkFactor r j).map
            LinearForm.toMvPoly).prod := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, List.flatMap_cons,
            List.map_append, List.prod_append, List.map_map, Function.comp_def]
          rw [hfactor x (hxs x (by simp)), ih (fun y hy => hxs y (by simp [hy]))]
          rw [pow_succ', map_mul]
          ring
    rw [haux roots₁ (fun _ h => h), hroots₁_len]
  simp only [Function.comp_def]
  rw [hprod_roots]
  rw [map_mul]
  ring

/-! ## Section 5: Primitive-Element Field Descent from `K/ℚ` to `ℚ` -/

private noncomputable def mvMapHom {F K : Type} [CommSemiring F] [CommSemiring K]
    (φ : F →+* K) (n : Nat) : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) K where
  toFun := MvPolynomial.map φ
  map_one' := map_one _
  map_mul' := fun _ _ => map_mul _ _ _
  map_zero' := map_zero _
  map_add' := fun _ _ => map_add _ _ _

@[simp] private lemma mvMapHom_apply {F K : Type} [CommSemiring F] [CommSemiring K]
    (φ : F →+* K) (n : Nat) (p : MvPolynomial (Fin n) F) :
    mvMapHom φ n p = MvPolynomial.map φ p :=
  rfl

private lemma natDegree_lt_of_degree_lt_coe {R : Type*} [Semiring R]
    {p : Polynomial R} {N : Nat} (hN : 0 < N) (hp : p.degree < (N : WithBot Nat)) :
    p.natDegree < N := by
  by_cases hp0 : p = 0
  · simp [hp0, hN]
  · rw [Polynomial.degree_eq_natDegree hp0] at hp
    exact WithBot.coe_lt_coe.mp hp

/-- Over any finite-dimensional field extension `K / ℚ`, there exists a `ℚ`-linear retraction
`π : K →ₗ[ℚ] ℚ` satisfying `π (algebraMap ℚ K q) = q` for every `q : ℚ`. -/
theorem exists_rat_retraction {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] :
    ∃ π : K →ₗ[ℚ] ℚ, ∀ q : ℚ, π (algebraMap ℚ K q) = q := by
  have : Algebra.IsSeparable ℚ K :=
    ⟨fun x => (minpoly.irreducible (IsIntegral.of_finite ℚ x)).separable⟩
  let pb : PowerBasis ℚ K := Field.powerBasisOfFiniteOfSeparable ℚ K
  refine ⟨pb.basis.coord ⟨0, pb.dim_pos⟩, fun q => ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
  have h0 : (1 : K) = pb.basis ⟨0, pb.dim_pos⟩ := by
    rw [pb.basis_eq_pow]
    simp
  rw [h0, pb.basis.coord_apply, pb.basis.repr_self, Finsupp.single_eq_same, mul_one]

private noncomputable def scalarLiftPoly {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) (z : K) : Polynomial ℚ :=
  ∑ t : Fin pb.dim, Polynomial.C (pb.basis.coord t z) * Polynomial.X ^ t.val

private lemma scalarLiftPoly_degree_lt {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) (z : K) :
    (scalarLiftPoly pb z).degree < (pb.dim : WithBot Nat) := by
  unfold scalarLiftPoly
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe pb.dim)]
  intro t _
  refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr t.isLt

private lemma scalarLiftPoly_aeval {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) (z : K) :
    Polynomial.aeval pb.gen (scalarLiftPoly pb z) = z := by
  unfold scalarLiftPoly
  rw [map_sum]
  conv_rhs => rw [← pb.basis.sum_repr z]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    pb.basis_eq_pow, Algebra.smul_def]
  rfl

private noncomputable def linearFormSlice {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n : Nat} (L : LinearForm K n) (t : Fin pb.dim) : LinearForm ℚ n :=
  ⟨pb.basis.coord t L.const, fun i => pb.basis.coord t (L.coeffs i)⟩

private noncomputable def linearFormEvalAt {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n : Nat} (L : LinearForm K n) (y : ℚ) : LinearForm ℚ n :=
  sumLinearForms ((List.finRange pb.dim).map fun t =>
    LinearFormExt.smul (y ^ t.val) (linearFormSlice pb L t))

private noncomputable def linearFormPoly {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n : Nat} (L : LinearForm K n) :
    Polynomial (MvPolynomial (Fin n) ℚ) :=
  ∑ t : Fin pb.dim, Polynomial.C (linearFormSlice pb L t).toMvPoly * Polynomial.X ^ t.val

private lemma linearFormPoly_degree_lt {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n : Nat} (L : LinearForm K n) :
    (linearFormPoly pb L).degree ≤ ((pb.dim - 1 : Nat) : WithBot Nat) := by
  unfold linearFormPoly
  refine (Polynomial.degree_sum_le _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro t _
  refine (Polynomial.degree_C_mul_X_pow_le _ _).trans ?_
  exact WithBot.coe_le_coe.mpr (Nat.le_pred_of_lt t.isLt)

private lemma linearFormPoly_eval_rat {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n : Nat} (L : LinearForm K n) (y : ℚ) :
    (linearFormPoly pb L).eval (MvPolynomial.C y) = (linearFormEvalAt pb L y).toMvPoly := by
  have h1 : (linearFormEvalAt pb L y).toMvPoly =
      ∑ t : Fin pb.dim, MvPolynomial.C (y ^ t.val) * (linearFormSlice pb L t).toMvPoly := by
    unfold linearFormEvalAt
    rw [sumLinearForms_toMvPoly, List.map_map, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun t _ => by simp
  rw [h1]
  unfold linearFormPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← map_pow]
  ring

private lemma linearFormPoly_eval_gen {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n : Nat} (L : LinearForm K n) :
    ((linearFormPoly pb L).map (mvMapHom (algebraMap ℚ K) n)).eval
        (MvPolynomial.C pb.gen) = L.toMvPoly := by
  unfold linearFormPoly
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  have hterm : ∀ t : Fin pb.dim,
      ((Polynomial.C (linearFormSlice pb L t).toMvPoly * Polynomial.X ^ t.val).map
          (mvMapHom (algebraMap ℚ K) n)).eval (MvPolynomial.C pb.gen) =
        MvPolynomial.C (algebraMap ℚ K (pb.basis.coord t L.const) * pb.gen ^ t.val) +
          ∑ i : Fin n,
            MvPolynomial.C (algebraMap ℚ K (pb.basis.coord t (L.coeffs i)) * pb.gen ^ t.val) *
              MvPolynomial.X i := by
    intro t
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mvMapHom_apply]
    simp only [LinearForm.toMvPoly, linearFormSlice, map_add, MvPolynomial.map_C,
      map_sum, map_mul, MvPolynomial.map_X, add_mul, Finset.sum_mul, mul_assoc]
    congr 1
    · rw [← map_pow, ← MvPolynomial.C_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_pow, mul_comm (MvPolynomial.X i), ← mul_assoc, ← MvPolynomial.C_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← map_sum, ← Finset.sum_mul]
  have hconst : ∑ t : Fin pb.dim, algebraMap ℚ K (pb.basis.coord t L.const) * pb.gen ^ t.val =
      L.const := by
    conv_rhs => rw [← pb.basis.sum_repr L.const]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pb.basis_eq_pow, Algebra.smul_def]
    rfl
  have hcoeff : ∀ i : Fin n,
      ∑ t : Fin pb.dim, algebraMap ℚ K (pb.basis.coord t (L.coeffs i)) * pb.gen ^ t.val =
        L.coeffs i := by
    intro i
    conv_rhs => rw [← pb.basis.sum_repr (L.coeffs i)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pb.basis_eq_pow, Algebra.smul_def]
    rfl
  simp only [LinearForm.toMvPoly, hconst]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by rw [hcoeff i]

private noncomputable def gatePoly {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n : Nat} (G : Depth3ProdGate K n) :
    Polynomial (MvPolynomial (Fin n) ℚ) :=
  (scalarLiftPoly pb G.coeff).map MvPolynomial.C * (G.factors.map (linearFormPoly pb)).prod

private noncomputable def gateEvalAt {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n : Nat} (G : Depth3ProdGate K n) (y : ℚ) : Depth3ProdGate ℚ n :=
  ⟨(scalarLiftPoly pb G.coeff).eval y, G.factors.map fun L => linearFormEvalAt pb L y⟩

private lemma gatePoly_degree_le {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n D : Nat} (G : Depth3ProdGate K n) (hG : G.factors.length ≤ D) :
    (gatePoly pb G).degree ≤ (((D + 1) * (pb.dim - 1) : Nat) : WithBot Nat) := by
  unfold gatePoly
  have hs1 : ((scalarLiftPoly pb G.coeff).map
      (MvPolynomial.C : ℚ →+* MvPolynomial (Fin n) ℚ)).degree ≤
      ((pb.dim - 1 : Nat) : WithBot Nat) := by
    refine Polynomial.degree_map_le.trans ?_
    by_cases h0 : scalarLiftPoly pb G.coeff = 0
    · simp [h0]
    · have hlt := scalarLiftPoly_degree_lt pb G.coeff
      rw [Polynomial.degree_eq_natDegree h0] at hlt
      have hnat : (scalarLiftPoly pb G.coeff).natDegree < pb.dim := by
        exact_mod_cast hlt
      rw [Polynomial.degree_eq_natDegree h0]
      exact_mod_cast Nat.le_pred_of_lt hnat
  have hs2 : ((G.factors.map (linearFormPoly pb)).prod).degree ≤
      ((G.factors.length * (pb.dim - 1) : Nat) : WithBot Nat) := by
    have haux : ∀ (ls : List (LinearForm K n)),
        ((ls.map (linearFormPoly pb)).prod).degree ≤
          ((ls.length * (pb.dim - 1) : Nat) : WithBot Nat) := by
      intro ls
      induction ls with
      | nil => simp
      | cons L ls ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons]
          refine (Polynomial.degree_mul_le _ _).trans ?_
          have h1 := linearFormPoly_degree_lt pb L
          refine (add_le_add h1 ih).trans ?_
          exact_mod_cast (by nlinarith : (pb.dim - 1) + ls.length * (pb.dim - 1) ≤
            (ls.length + 1) * (pb.dim - 1))
    exact haux G.factors
  refine (Polynomial.degree_mul_le _ _).trans ?_
  refine (add_le_add hs1 hs2).trans ?_
  exact_mod_cast (by nlinarith : (pb.dim - 1) + G.factors.length * (pb.dim - 1) ≤
    (D + 1) * (pb.dim - 1))

private lemma gatePoly_eval_rat {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n : Nat} (G : Depth3ProdGate K n) (y : ℚ) :
    (gatePoly pb G).eval (MvPolynomial.C y) = (gateEvalAt pb G y).toMvPoly := by
  unfold gatePoly gateEvalAt Depth3ProdGate.toMvPoly
  rw [Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval_list_prod, List.map_map,
    List.map_map]
  simp only [Function.comp_def, linearFormPoly_eval_rat]
  congr 1
  exact (Polynomial.hom_eval₂ (scalarLiftPoly pb G.coeff) (RingHom.id ℚ) MvPolynomial.C y).symm

private lemma gatePoly_eval_gen {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n : Nat} (G : Depth3ProdGate K n) :
    ((gatePoly pb G).map (mvMapHom (algebraMap ℚ K) n)).eval
        (MvPolynomial.C pb.gen) = G.toMvPoly := by
  unfold gatePoly Depth3ProdGate.toMvPoly
  rw [Polynomial.map_mul, Polynomial.map_map, Polynomial.map_list_prod, List.map_map,
    Polynomial.eval_mul, Polynomial.eval_list_prod, List.map_map]
  simp only [Function.comp_def, linearFormPoly_eval_gen]
  congr 1
  have hcomp : (mvMapHom (algebraMap ℚ K) n).comp MvPolynomial.C =
      RingHom.comp MvPolynomial.C (algebraMap ℚ K) := by
    ext q
    simp [mvMapHom_apply]
  rw [hcomp, ← Polynomial.eval₂_eq_eval_map]
  have haev := scalarLiftPoly_aeval pb G.coeff
  rw [Polynomial.aeval_def] at haev
  have hhom := Polynomial.hom_eval₂ (scalarLiftPoly pb G.coeff)
    (algebraMap ℚ K) (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) pb.gen
  simpa [haev] using hhom.symm

private noncomputable def circuitPoly {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n : Nat} (C : Depth3SPS K n) :
    Polynomial (MvPolynomial (Fin n) ℚ) :=
  (C.gates.map (gatePoly pb)).sum

private lemma circuitPoly_degree_lt {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n D : Nat} (C : Depth3SPS K n) (hD : C.HasProdDegreeBound D) :
    (circuitPoly pb C).degree < (((D + 1) * pb.dim + 1 : Nat) : WithBot Nat) := by
  unfold circuitPoly
  have haux : ∀ gs : List (Depth3ProdGate K n),
      (∀ G ∈ gs, G.factors.length ≤ D) →
      (gs.map (gatePoly pb)).sum.degree ≤
        (((D + 1) * (pb.dim - 1) : Nat) : WithBot Nat) := by
    intro gs hgs
    induction gs with
    | nil => simp
    | cons G gs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (Polynomial.degree_add_le _ _).trans
          (max_le (gatePoly_degree_le pb G (hgs G (by simp)))
            (ih fun G' hG' => hgs G' (by simp [hG'])))
  refine (haux C.gates hD).trans_lt ?_
  have hle : (D + 1) * (pb.dim - 1) < (D + 1) * pb.dim + 1 :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.sub_le pb.dim 1))
  exact WithBot.coe_lt_coe.mpr hle

private lemma circuitPoly_eval_rat {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n : Nat} (C : Depth3SPS K n) (y : ℚ) :
    (circuitPoly pb C).eval (MvPolynomial.C y) =
      ((C.gates.map fun G => gateEvalAt pb G y).map Depth3ProdGate.toMvPoly).sum := by
  unfold circuitPoly
  change Polynomial.evalRingHom (MvPolynomial.C y) (C.gates.map (gatePoly pb)).sum = _
  rw [map_list_sum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun G _ => ?_
  exact gatePoly_eval_rat pb G y

private lemma circuitPoly_eval_gen {K : Type} [Field K] [Algebra ℚ K]
    (pb : PowerBasis ℚ K) {n : Nat} (C : Depth3SPS K n) :
    ((circuitPoly pb C).map (mvMapHom (algebraMap ℚ K) n)).eval
        (MvPolynomial.C pb.gen) = C.toMvPoly := by
  unfold circuitPoly Depth3SPS.toMvPoly
  change Polynomial.evalRingHom (MvPolynomial.C pb.gen)
    (Polynomial.mapRingHom (mvMapHom (algebraMap ℚ K) n) (C.gates.map (gatePoly pb)).sum) = _
  rw [map_list_sum, List.map_map, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun G _ => ?_
  exact gatePoly_eval_gen pb G

/-- **GKKS Primitive-Element Field Descent:** any `Depth3SPS K n` circuit over a finite-dimensional
extension `K / ℚ` whose formal polynomial lies in `ℚ[X₁, ..., Xₙ]` (as `MvPolynomial.map (algebraMap ℚ K) P`)
descends to a `Depth3SPS ℚ n` circuit computing `P` with the same product degree bound `D` and
multiplicative size overhead at most `(D + 1) * [K : ℚ] + 1`. -/
theorem gkks_field_descent {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {n D : Nat} (P : MvPolynomial (Fin n) ℚ) (C : Depth3SPS K n)
    (hC : C.toMvPoly = MvPolynomial.map (algebraMap ℚ K) P)
    (hD : C.HasProdDegreeBound D) :
    ∃ C_Q : Depth3SPS ℚ n,
      C_Q.toMvPoly = P ∧
      C_Q.HasProdDegreeBound D ∧
      C_Q.size ≤ C.size * ((D + 1) * Module.finrank ℚ K + 1) := by
  have : Algebra.IsSeparable ℚ K :=
    ⟨fun x => (minpoly.irreducible (IsIntegral.of_finite ℚ x)).separable⟩
  let pb : PowerBasis ℚ K := Field.powerBasisOfFiniteOfSeparable ℚ K
  obtain ⟨π, hπ⟩ := exists_rat_retraction (K := K)
  let N : Nat := (D + 1) * pb.dim + 1
  have hN_pos : 0 < N := by omega
  let Q : Polynomial (MvPolynomial (Fin n) ℚ) := circuitPoly pb C
  have hQ_deg : Q.degree < (N : WithBot Nat) := circuitPoly_degree_lt pb C hD
  have hQ_nat : Q.natDegree < N := natDegree_lt_of_degree_lt_coe hN_pos hQ_deg
  let nodes : Fin N → ℚ := fun i => (i.val : ℚ)
  have hnodes_inj : Set.InjOn nodes ↑(Finset.univ : Finset (Fin N)) := by
    intro i _ j _ hij
    ext
    exact Nat.cast_injective hij
  let w : Fin N → ℚ := fun i =>
    ∑ r ∈ Finset.range N, (Lagrange.basis Finset.univ nodes i).coeff r * π (pb.gen ^ r)
  let sliceCircuit (i : Fin N) : Depth3SPS ℚ n :=
    ⟨C.gates.map fun G => depth3ProdGateScale (w i) (gateEvalAt pb G (nodes i))⟩
  let C_Q : Depth3SPS ℚ n := depth3SumList ((List.finRange N).map sliceCircuit)
  refine ⟨C_Q, ?_, ?_, ?_⟩
  · -- Polynomial identity `C_Q.toMvPoly = P`
    have hCQ_poly : C_Q.toMvPoly =
        ∑ i : Fin N, MvPolynomial.C (w i) * Q.eval (MvPolynomial.C (nodes i)) := by
      dsimp only [C_Q]
      rw [depth3SumList_toMvPoly, List.map_map, Function.comp_def, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [sliceCircuit]
      rw [Depth3SPS.toMvPoly, List.map_map, Function.comp_def]
      simp only [depth3ProdGateScale_toMvPoly]
      have hsum_mul : (C.gates.map fun G => MvPolynomial.C (w i) * (gateEvalAt pb G (nodes i)).toMvPoly).sum =
          MvPolynomial.C (w i) * (C.gates.map fun G => (gateEvalAt pb G (nodes i)).toMvPoly).sum := by
        induction C.gates with
        | nil => simp
        | cons G gs ih =>
            simp only [List.map_cons, List.sum_cons, ih, mul_add]
      rw [hsum_mul, circuitPoly_eval_rat pb C (nodes i), List.map_map]
      rfl
    rw [hCQ_poly]
    ext u
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul]
    let f_u : Polynomial ℚ :=
      ∑ r ∈ Finset.range N, Polynomial.C ((Q.coeff r).coeff u) * Polynomial.X ^ r
    have hf_deg : f_u.degree < ((Finset.univ : Finset (Fin N)).card : WithBot Nat) := by
      rw [Finset.card_fin]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun r hr => ?_
      refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
      exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hr)
    have hf_coeff : ∀ r ∈ Finset.range N, f_u.coeff r = (Q.coeff r).coeff u := by
      intro r hr
      dsimp only [f_u]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'
        simp [hr'.symm]
      · intro hr_nmem
        exact absurd hr hr_nmem
    have hf_eval : ∀ y : ℚ, f_u.eval y = (Q.eval (MvPolynomial.C y)).coeff u := by
      intro y
      have hQ_ev : Q.eval (MvPolynomial.C y) =
          ∑ r ∈ Finset.range N, Q.coeff r * (MvPolynomial.C y) ^ r := by
        rw [Polynomial.eval_eq_sum_range' hQ_nat]
      rw [hQ_ev, MvPolynomial.coeff_sum]
      dsimp only [f_u]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ← map_pow]
      rw [mul_comm (Q.coeff r), MvPolynomial.coeff_C_mul, mul_comm]
    have hlag := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin N))) hnodes_inj hf_deg
    have hcoeff_lag : ∀ r ∈ Finset.range N,
        (Q.coeff r).coeff u =
          ∑ i : Fin N, f_u.eval (nodes i) * (Lagrange.basis Finset.univ nodes i).coeff r := by
      intro r hr
      rw [← hf_coeff r hr]
      conv_lhs => rw [hlag]
      simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul]
    calc ∑ i : Fin N, w i * (Q.eval (MvPolynomial.C (nodes i))).coeff u
        = ∑ i : Fin N, f_u.eval (nodes i) *
            (∑ r ∈ Finset.range N, (Lagrange.basis Finset.univ nodes i).coeff r * π (pb.gen ^ r)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hf_eval (nodes i), mul_comm]
      _ = ∑ i : Fin N, ∑ r ∈ Finset.range N,
            (f_u.eval (nodes i) * (Lagrange.basis Finset.univ nodes i).coeff r) * π (pb.gen ^ r) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r ∈ Finset.range N,
            (∑ i : Fin N, f_u.eval (nodes i) * (Lagrange.basis Finset.univ nodes i).coeff r) *
              π (pb.gen ^ r) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
      _ = ∑ r ∈ Finset.range N, (Q.coeff r).coeff u * π (pb.gen ^ r) := by
            refine Finset.sum_congr rfl fun r hr => by rw [hcoeff_lag r hr]
      _ = π (∑ r ∈ Finset.range N, algebraMap ℚ K ((Q.coeff r).coeff u) * pb.gen ^ r) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
      _ = π (((Q.map (mvMapHom (algebraMap ℚ K) n)).eval
              (MvPolynomial.C pb.gen)).coeff u) := by
            have hQ_map_deg : (Q.map (mvMapHom (algebraMap ℚ K) n)).natDegree < N :=
              Polynomial.natDegree_map_le.trans_lt hQ_nat
            rw [Polynomial.eval_eq_sum_range' hQ_map_deg, MvPolynomial.coeff_sum]
            congr 1
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Polynomial.coeff_map, ← map_pow, mvMapHom_apply,
              mul_comm (MvPolynomial.map (algebraMap ℚ K) (Q.coeff r)),
              MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm]
      _ = π ((MvPolynomial.map (algebraMap ℚ K) P).coeff u) := by
            rw [circuitPoly_eval_gen, hC]
      _ = P.coeff u := by
            rw [MvPolynomial.coeff_map, hπ]
  · -- `HasProdDegreeBound D`
    refine depth3SumList_hasProdDegreeBound _ D fun C' hC' => ?_
    simp only [List.mem_map, List.mem_finRange, true_and] at hC'
    obtain ⟨i, rfl⟩ := hC'
    intro G' hG'
    simp only [sliceCircuit, List.mem_map] at hG'
    obtain ⟨G, hG, rfl⟩ := hG'
    simpa [depth3ProdGateScale, gateEvalAt] using hD G hG
  · -- `size` bound
    dsimp only [C_Q]
    rw [depth3SumList_size, List.map_map, Function.comp_def]
    have hmap : ((List.finRange N).map fun i => (sliceCircuit i).size) =
        List.replicate N C.size := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun m hm => ?_⟩
      simp only [List.mem_map, List.mem_finRange, true_and] at hm
      obtain ⟨i, rfl⟩ := hm
      simp [sliceCircuit, Depth3SPS.size]
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm, pb.finrank]

/-! ## Section 6: GKKS Depth-4 (`ΣΠΣΠ`) → Depth-3 (`ΣΠΣ`) Collapse & Depth-3 Chasm over `ℚ` -/

/-- Algebra homomorphism `MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin n) F` setting
the auxiliary homogenization variable `Fin.last n` to `1` and preserving `Fin.castSucc i`. -/
noncomputable def substLastOneHom (F : Type) [CommRing F] (n : Nat) :
    MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval fun i : Fin (n + 1) =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else 1

/-- `substLastOneHom F n` preserves scalar constants. -/
@[simp] theorem substLastOneHom_C {F : Type} [CommRing F] (n : Nat) (c : F) :
    substLastOneHom F n (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]

/-- `substLastOneHom F n` maps `X (Fin.castSucc j)` to `X j`. -/
@[simp] theorem substLastOneHom_castSucc {F : Type} [CommRing F] (n : Nat) (j : Fin n) :
    substLastOneHom F n (MvPolynomial.X (Fin.castSucc j)) = MvPolynomial.X j := by
  unfold substLastOneHom
  simp [Fin.castSucc, j.isLt]

/-- `substLastOneHom F n` maps the trailing variable `X (Fin.last n)` to `1`. -/
@[simp] theorem substLastOneHom_last {F : Type} [CommRing F] (n : Nat) :
    substLastOneHom F n (MvPolynomial.X (Fin.last n)) = 1 := by
  unfold substLastOneHom
  simp [Fin.last]

/-- Specialize the trailing auxiliary variable `X_{n}` to `1` inside a `LinearForm F (n + 1)`. -/
def linearFormSubstLastOne {F : Type} [Add F] {n : Nat} (L : LinearForm F (n + 1)) :
    LinearForm F n :=
  ⟨L.const + L.coeffs (Fin.last n), fun j => L.coeffs (Fin.castSucc j)⟩

/-- `linearFormSubstLastOne L` realizes `substLastOneHom F n L.toMvPoly`. -/
theorem linearFormSubstLastOne_toMvPoly {F : Type} [CommRing F] {n : Nat}
    (L : LinearForm F (n + 1)) :
    (linearFormSubstLastOne L).toMvPoly = substLastOneHom F n L.toMvPoly := by
  symm
  unfold linearFormSubstLastOne LinearForm.toMvPoly
  rw [map_add, substLastOneHom_C, map_sum, Fin.sum_univ_castSucc]
  simp only [map_mul, substLastOneHom_C, substLastOneHom_castSucc, substLastOneHom_last, mul_one,
    map_add]
  ring

/-- Specialize the trailing auxiliary variable `X_{n}` to `1` inside a `Depth3ProdGate`. -/
def depth3ProdGateSubstLastOne {F : Type} [Add F] {n : Nat} (G : Depth3ProdGate F (n + 1)) :
    Depth3ProdGate F n :=
  ⟨G.coeff, G.factors.map linearFormSubstLastOne⟩

/-- Specialize the trailing auxiliary variable `X_{n}` to `1` inside a `Depth3SPS` circuit,
preserving `size` and `HasProdDegreeBound`. -/
def depth3SubstLastOne {F : Type} [Add F] {n : Nat} (C : Depth3SPS F (n + 1)) : Depth3SPS F n :=
  ⟨C.gates.map depth3ProdGateSubstLastOne⟩

/-- `depth3SubstLastOne C` evaluates to `substLastOneHom F n C.toMvPoly`. -/
theorem depth3SubstLastOne_toMvPoly {F : Type} [CommRing F] {n : Nat}
    (C : Depth3SPS F (n + 1)) :
    (depth3SubstLastOne C).toMvPoly = substLastOneHom F n C.toMvPoly := by
  unfold depth3SubstLastOne Depth3SPS.toMvPoly
  rw [map_list_sum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun G _ => ?_
  dsimp only [Function.comp_def, depth3ProdGateSubstLastOne, Depth3ProdGate.toMvPoly]
  rw [map_mul, substLastOneHom_C, map_list_prod, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun L _ => ?_
  exact linearFormSubstLastOne_toMvPoly L

/-- `depth3SubstLastOne` preserves syntactic circuit size. -/
theorem depth3SubstLastOne_size {F : Type} [Add F] {n : Nat} (C : Depth3SPS F (n + 1)) :
    (depth3SubstLastOne C).size = C.size := by
  simp [depth3SubstLastOne, Depth3SPS.size]

/-- `depth3SubstLastOne` preserves `HasProdDegreeBound`. -/
theorem depth3SubstLastOne_hasProdDegreeBound {F : Type} [Add F] {n D : Nat}
    (C : Depth3SPS F (n + 1)) (hD : C.HasProdDegreeBound D) :
    (depth3SubstLastOne C).HasProdDegreeBound D := by
  intro G hG
  simp only [depth3SubstLastOne, List.mem_map] at hG
  obtain ⟨G', hG', rfl⟩ := hG
  simpa [depth3ProdGateSubstLastOne] using hD G' hG'

private noncomputable def monomPadVec {n : Nat} (m : Depth4Monom ℚ n) (b₀ : Nat) :
    Fin b₀ → MvPolynomial (Fin (n + 1)) ℚ := fun j =>
  let v := if h : j.val < m.vars.length then Fin.castSucc m.vars[j.val] else Fin.last n
  if j.val = 0 then MvPolynomial.C m.coeff * MvPolynomial.X v else MvPolynomial.X v

private lemma substLastOneHom_monomPadVec_prod {n : Nat} (m : Depth4Monom ℚ n) (b₀ : Nat)
    (hb : 1 ≤ b₀) (hlen : m.vars.length ≤ b₀) :
    substLastOneHom ℚ n (∏ j : Fin b₀, monomPadVec m b₀ j) = m.toMvPoly := by
  have hprod_split : ∀ (k : Nat) (hk : k ≤ b₀),
      (∏ j : Fin b₀,
        substLastOneHom ℚ n
          (if j.val < k then
            if h : j.val < m.vars.length then MvPolynomial.X (Fin.castSucc m.vars[j.val]) else 1
          else 1)) =
      ((m.vars.take k).map MvPolynomial.X).prod := by
    intro k
    induction k with
    | zero =>
        intro _
        simp
    | succ k ih =>
        intro hk
        have ihk := ih (by omega)
        have hklt : k < b₀ := by omega
        let idx : Fin b₀ := ⟨k, hklt⟩
        have hstep : (∏ j : Fin b₀,
            substLastOneHom ℚ n
              (if j.val < k + 1 then
                if h : j.val < m.vars.length then MvPolynomial.X (Fin.castSucc m.vars[j.val]) else 1
              else 1)) =
            (∏ j : Fin b₀,
              substLastOneHom ℚ n
                (if j.val < k then
                  if h : j.val < m.vars.length then MvPolynomial.X (Fin.castSucc m.vars[j.val]) else 1
                else 1)) *
            (if h : k < m.vars.length then MvPolynomial.X m.vars[k] else (1 : MvPolynomial (Fin n) ℚ)) := by
          let f1 : Fin b₀ → MvPolynomial (Fin n) ℚ := fun j =>
            substLastOneHom ℚ n
              (if j.val < k + 1 then
                if h : j.val < m.vars.length then MvPolynomial.X (Fin.castSucc m.vars[j.val]) else 1
              else 1)
          let f0 : Fin b₀ → MvPolynomial (Fin n) ℚ := fun j =>
            substLastOneHom ℚ n
              (if j.val < k then
                if h : j.val < m.vars.length then MvPolynomial.X (Fin.castSucc m.vars[j.val]) else 1
              else 1)
          have hrest : (∏ j ∈ Finset.univ.erase idx, f1 j) = ∏ j ∈ Finset.univ.erase idx, f0 j := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hiff : (j.val < k + 1) ↔ (j.val < k) := by omega
            simp only [f1, f0, hiff]
          have hf1_idx : f1 idx =
              if h : k < m.vars.length then MvPolynomial.X m.vars[k] else 1 := by
            have hk1 : idx.val < k + 1 := by dsimp [idx]; omega
            simp only [f1, hk1, ↓reduceIte, idx]
            split_ifs with h
            · exact substLastOneHom_castSucc n _
            · exact map_one _
          have hf0_idx : f0 idx = 1 := by
            have hnk : ¬ idx.val < k := by dsimp [idx]; omega
            simp [f0, hnk]
          calc ∏ j : Fin b₀, f1 j
              = (∏ j ∈ Finset.univ.erase idx, f1 j) * f1 idx :=
                (Finset.prod_erase_mul Finset.univ f1 (Finset.mem_univ idx)).symm
            _ = (∏ j ∈ Finset.univ.erase idx, f0 j) * f0 idx *
                  (if h : k < m.vars.length then MvPolynomial.X m.vars[k] else 1) := by
                rw [hrest, hf0_idx, hf1_idx, mul_one]
            _ = (∏ j : Fin b₀, f0 j) *
                  (if h : k < m.vars.length then MvPolynomial.X m.vars[k] else 1) := by
                rw [Finset.prod_erase_mul Finset.univ f0 (Finset.mem_univ idx)]
        rw [hstep, ihk]
        by_cases hm : k < m.vars.length
        · simp only [hm, ↓reduceDIte]
          rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
            List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
        · have htake : m.vars.take (k + 1) = m.vars.take k := by
            rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
          simp only [hm, ↓reduceDIte, mul_one, htake]
  have h1 : substLastOneHom ℚ n (∏ j : Fin b₀, monomPadVec m b₀ j) =
      MvPolynomial.C m.coeff *
        ∏ j : Fin b₀, substLastOneHom ℚ n
          (if h : j.val < m.vars.length then MvPolynomial.X (Fin.castSucc m.vars[j.val]) else 1) := by
    let idx0 : Fin b₀ := ⟨0, hb⟩
    let g0 : Fin b₀ → MvPolynomial (Fin n) ℚ := fun j =>
      substLastOneHom ℚ n
        (if h : j.val < m.vars.length then MvPolynomial.X (Fin.castSucc m.vars[j.val]) else 1)
    have h0 : substLastOneHom ℚ n (monomPadVec m b₀ idx0) = MvPolynomial.C m.coeff * g0 idx0 := by
      simp only [monomPadVec, idx0, ↓reduceIte, map_mul, substLastOneHom_C, g0]
      congr 1
      by_cases h : (0 : Nat) < m.vars.length
      · simp [h]
      · simp [h, substLastOneHom_last]
    have hrest : (∏ j ∈ Finset.univ.erase idx0, substLastOneHom ℚ n (monomPadVec m b₀ j)) =
        ∏ j ∈ Finset.univ.erase idx0, g0 j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp only [monomPadVec, hne0, ↓reduceIte, g0]
      by_cases h : j.val < m.vars.length
      · simp [h]
      · simp [h, substLastOneHom_last]
    calc substLastOneHom ℚ n (∏ j : Fin b₀, monomPadVec m b₀ j)
        = ∏ j : Fin b₀, substLastOneHom ℚ n (monomPadVec m b₀ j) := map_prod _ _ _
      _ = (∏ j ∈ Finset.univ.erase idx0, substLastOneHom ℚ n (monomPadVec m b₀ j)) *
            substLastOneHom ℚ n (monomPadVec m b₀ idx0) :=
          (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ idx0)).symm
      _ = MvPolynomial.C m.coeff * ((∏ j ∈ Finset.univ.erase idx0, g0 j) * g0 idx0) := by
          rw [hrest, h0]; ring
      _ = MvPolynomial.C m.coeff * ∏ j : Fin b₀, g0 j := by
          rw [Finset.prod_erase_mul Finset.univ g0 (Finset.mem_univ idx0)]
  rw [h1]
  have htake := hprod_split b₀ (le_refl b₀)
  have htake_all : m.vars.take b₀ = m.vars := List.take_of_length_le hlen
  rw [htake_all] at htake
  have heq_b : (∏ j : Fin b₀, substLastOneHom ℚ n
        (if h : j.val < m.vars.length then MvPolynomial.X (Fin.castSucc m.vars[j.val]) else 1)) =
      ∏ j : Fin b₀, substLastOneHom ℚ n
        (if j.val < b₀ then
          if h : j.val < m.vars.length then MvPolynomial.X (Fin.castSucc m.vars[j.val]) else 1
        else 1) := by
    refine Finset.prod_congr rfl fun j _ => by simp [j.isLt]
  rw [heq_b, htake]
  rfl

private def monomFischerLinForm {n : Nat} (m : Depth4Monom ℚ n) (b₀ : Nat)
    (ε : Fin b₀ → Bool) : LinearForm ℚ (n + 1) :=
  sumLinearForms ((List.finRange b₀).map fun j =>
    let v : Fin (n + 1) :=
      if h : j.val < m.vars.length then Fin.castSucc m.vars[j.val] else Fin.last n
    let c : ℚ := (if ε j then (1 : ℚ) else -1) * (if j.val = 0 then m.coeff else 1)
    LinearFormExt.smul c (LinearFormExt.var (n + 1) v))

private lemma monomFischerLinForm_toMvPoly {n : Nat} (m : Depth4Monom ℚ n) (b₀ : Nat)
    (ε : Fin b₀ → Bool) :
    (monomFischerLinForm m b₀ ε).toMvPoly =
      ∑ j : Fin b₀, (if ε j then (1 : ℚ) else -1) • monomPadVec m b₀ j := by
  unfold monomFischerLinForm
  rw [sumLinearForms_toMvPoly, List.map_map, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_def, LinearFormExt.smul_toMvPoly, LinearFormExt.var_toMvPoly,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, monomPadVec]
  split_ifs <;> simp only [map_mul, map_one, mul_one] <;> ring

private noncomputable def monomFischerTerms {n : Nat} (m : Depth4Monom ℚ n) (b₀ : Nat) :
    List (ℚ × LinearForm ℚ (n + 1)) :=
  (Finset.univ : Finset (Fin b₀ → Bool)).toList.map fun ε =>
    (∏ i : Fin b₀, (if ε i then (1 : ℚ) else -1), monomFischerLinForm m b₀ ε)

private lemma monomFischerTerms_mem {n : Nat} (m : Depth4Monom ℚ n) (b₀ : Nat) :
    ∀ p ∈ monomFischerTerms m b₀, p.1 = 1 ∨ p.1 = -1 := by
  intro p hp
  simp only [monomFischerTerms, List.mem_map, Finset.mem_toList] at hp
  obtain ⟨ε, _, rfl⟩ := hp
  change (∏ i ∈ (Finset.univ : Finset (Fin b₀)), if ε i = true then (1 : ℚ) else -1) = 1 ∨
    (∏ i ∈ (Finset.univ : Finset (Fin b₀)), if ε i = true then (1 : ℚ) else -1) = -1
  have haux : ∀ s : Finset (Fin b₀),
      (∏ i ∈ s, if ε i = true then (1 : ℚ) else -1) = 1 ∨
      (∏ i ∈ s, if ε i = true then (1 : ℚ) else -1) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        rcases ih with ih | ih <;> cases ε a <;> simp [ih]
  exact haux Finset.univ

private lemma monomFischerTerms_length {n : Nat} (m : Depth4Monom ℚ n) (b₀ : Nat) :
    (monomFischerTerms m b₀).length ≤ 2 ^ b₀ := by
  simp only [monomFischerTerms, List.length_map, Finset.length_toList, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, le_refl]

private lemma finset_toList_sum_eq {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← List.sum_toFinset f s.nodup_toList, Finset.toList_toFinset]

private lemma monomFischerTerms_sum {n : Nat} (m : Depth4Monom ℚ n) (b₀ : Nat) :
    (((2 ^ b₀ * b₀.factorial : Nat) : ℚ)) • (∏ j : Fin b₀, monomPadVec m b₀ j) =
      ((monomFischerTerms m b₀).map fun p =>
        MvPolynomial.C p.1 * p.2.toMvPoly ^ b₀).sum := by
  have hf := fischer_prod_identity (monomPadVec m b₀)
  rw [hf]
  dsimp only [monomFischerTerms]
  rw [List.map_map, Function.comp_def, finset_toList_sum_eq]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [monomFischerLinForm_toMvPoly, Algebra.smul_def, MvPolynomial.algebraMap_eq]

private noncomputable def botSumFischerTerms {n : Nat} (S : Depth4BotSum ℚ n) (b₀ : Nat) :
    List (ℚ × LinearForm ℚ (n + 1)) :=
  S.terms.flatMap fun m => monomFischerTerms m b₀

private lemma botSumFischerTerms_mem {n : Nat} (S : Depth4BotSum ℚ n) (b₀ : Nat) :
    ∀ p ∈ botSumFischerTerms S b₀, p.1 = 1 ∨ p.1 = -1 := by
  intro p hp
  simp only [botSumFischerTerms, List.mem_flatMap] at hp
  obtain ⟨m, _, hm⟩ := hp
  exact monomFischerTerms_mem m b₀ p hm

private lemma botSumFischerTerms_length {n : Nat} (S : Depth4BotSum ℚ n) (b₀ : Nat) :
    (botSumFischerTerms S b₀).length ≤ S.terms.length * 2 ^ b₀ := by
  unfold botSumFischerTerms
  induction S.terms with
  | nil => simp
  | cons m ms ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hm := monomFischerTerms_length m b₀
      omega

private lemma foldr_max_mem (xs : List Nat) (x : Nat) (hx : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact le_max_left _ _
      · exact (ih hx').trans (le_max_right _ _)

private lemma botSumFischerTerms_subst {n : Nat} (S : Depth4BotSum ℚ n) (b₀ : Nat)
    (hb : 1 ≤ b₀) (hfan : S.botProdFanin ≤ b₀) :
    substLastOneHom ℚ n
        ((botSumFischerTerms S b₀).map fun p => MvPolynomial.C p.1 * p.2.toMvPoly ^ b₀).sum =
      (((2 ^ b₀ * b₀.factorial : Nat) : ℚ)) • S.toMvPoly := by
  unfold botSumFischerTerms Depth4BotSum.toMvPoly
  have haux : ∀ (ts : List (Depth4Monom ℚ n)),
      (∀ m ∈ ts, m.vars.length ≤ b₀) →
      substLastOneHom ℚ n
          ((ts.flatMap fun m => monomFischerTerms m b₀).map fun p =>
            MvPolynomial.C p.1 * p.2.toMvPoly ^ b₀).sum =
        (((2 ^ b₀ * b₀.factorial : Nat) : ℚ)) • (ts.map Depth4Monom.toMvPoly).sum := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons m ts ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, map_add,
          List.map_cons, List.sum_cons, smul_add]
        have hm := hts m (by simp)
        have hhead : substLastOneHom ℚ n
            ((monomFischerTerms m b₀).map fun p => MvPolynomial.C p.1 * p.2.toMvPoly ^ b₀).sum =
            (((2 ^ b₀ * b₀.factorial : Nat) : ℚ)) • m.toMvPoly := by
          rw [← monomFischerTerms_sum m b₀, map_smul, substLastOneHom_monomPadVec_prod m b₀ hb hm]
        rw [hhead, ih fun m' hm' => hts m' (by simp [hm'])]
  refine haux S.terms fun m hm => ?_
  have hle : m.vars.length ≤ S.botProdFanin := by
    unfold Depth4BotSum.botProdFanin
    exact foldr_max_mem (S.terms.map fun m => m.vars.length) m.vars.length
      (List.mem_map.mpr ⟨m, hm, rfl⟩)
  exact hle.trans hfan

private noncomputable def topGateFactorTerms {n : Nat} (g : Depth4TopGate ℚ n) (a₀ b₀ : Nat)
    (t : Fin a₀) : List (ℚ × LinearForm ℚ (n + 1)) :=
  if h : t.val < g.factors.length then
    botSumFischerTerms g.factors[t.val] b₀
  else
    [(1, LinearFormExt.var (n + 1) (Fin.last n))]

private lemma topGateFactorTerms_mem {n : Nat} (g : Depth4TopGate ℚ n) (a₀ b₀ : Nat)
    (t : Fin a₀) :
    ∀ p ∈ topGateFactorTerms g a₀ b₀ t, p.1 = 1 ∨ p.1 = -1 := by
  intro p hp
  unfold topGateFactorTerms at hp
  split_ifs at hp with h
  · exact botSumFischerTerms_mem _ b₀ p hp
  · simp only [List.mem_singleton] at hp
    rw [hp]
    left; rfl

private lemma topGateFactorTerms_length_le {n : Nat} (g : Depth4TopGate ℚ n) (a₀ b₀ : Nat)
    (t : Fin a₀) :
    (topGateFactorTerms g a₀ b₀ t).length ≤
      (if h : t.val < g.factors.length then g.factors[t.val].terms.length * 2 ^ b₀ else 1) := by
  unfold topGateFactorTerms
  split_ifs with h
  · exact botSumFischerTerms_length _ b₀
  · simp

private noncomputable def topGateFactorSum {n : Nat} (g : Depth4TopGate ℚ n) (a₀ b₀ : Nat)
    (t : Fin a₀) : MvPolynomial (Fin (n + 1)) ℚ :=
  ((topGateFactorTerms g a₀ b₀ t).map fun p => MvPolynomial.C p.1 * p.2.toMvPoly ^ b₀).sum

private lemma topGateFactorSum_prod_subst {n : Nat} (g : Depth4TopGate ℚ n) (a₀ b₀ : Nat)
    (hb : 1 ≤ b₀) (hfan_top : g.factors.length ≤ a₀) (hfan_bot : g.botProdFanin ≤ b₀) :
    substLastOneHom ℚ n (∏ t : Fin a₀, topGateFactorSum g a₀ b₀ t) =
      ((((2 ^ b₀ * b₀.factorial : Nat) : ℚ) ^ g.factors.length)) •
        (g.factors.map Depth4BotSum.toMvPoly).prod := by
  let D_b : ℚ := ((2 ^ b₀ * b₀.factorial : Nat) : ℚ)
  have hS_bot : ∀ (k : Nat) (hk : k < g.factors.length),
      g.factors[k].botProdFanin ≤ b₀ := by
    intro k hk
    have hmem : g.factors[k] ∈ g.factors := List.getElem_mem hk
    have hle : g.factors[k].botProdFanin ≤ g.botProdFanin :=
      foldr_max_mem (g.factors.map Depth4BotSum.botProdFanin) g.factors[k].botProdFanin
        (List.mem_map.mpr ⟨g.factors[k], hmem, rfl⟩)
    exact hle.trans hfan_bot
  have hprefix : ∀ (k : Nat) (hk : k ≤ a₀),
      (∏ t : Fin a₀, if t.val < k then substLastOneHom ℚ n (topGateFactorSum g a₀ b₀ t) else 1) =
        if k ≤ g.factors.length then
          (D_b ^ k) • ((g.factors.take k).map Depth4BotSum.toMvPoly).prod
        else
          (D_b ^ g.factors.length) • (g.factors.map Depth4BotSum.toMvPoly).prod := by
    intro k
    induction k with
    | zero =>
        intro _
        simp
    | succ k ih =>
        intro hk
        have ihk := ih (by omega)
        have hklt : k < a₀ := by omega
        let idx : Fin a₀ := ⟨k, hklt⟩
        let f1 : Fin a₀ → MvPolynomial (Fin n) ℚ := fun t =>
          if t.val < k + 1 then substLastOneHom ℚ n (topGateFactorSum g a₀ b₀ t) else 1
        let f0 : Fin a₀ → MvPolynomial (Fin n) ℚ := fun t =>
          if t.val < k then substLastOneHom ℚ n (topGateFactorSum g a₀ b₀ t) else 1
        have hstep : (∏ t : Fin a₀, f1 t) =
            (∏ t : Fin a₀, f0 t) * substLastOneHom ℚ n (topGateFactorSum g a₀ b₀ idx) := by
          have hrest : (∏ t ∈ Finset.univ.erase idx, f1 t) = ∏ t ∈ Finset.univ.erase idx, f0 t := by
            refine Finset.prod_congr rfl fun t ht => ?_
            have hne : t.val ≠ k := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
            have hiff : (t.val < k + 1) ↔ (t.val < k) := by omega
            simp only [f1, f0, hiff]
          have hf1 : f1 idx = substLastOneHom ℚ n (topGateFactorSum g a₀ b₀ idx) := by
            dsimp only [f1]
            split_ifs with h
            · rfl
            · exfalso; apply h; dsimp [idx]; omega
          have hf0 : f0 idx = 1 := by
            dsimp only [f0]
            split_ifs with h
            · exfalso; dsimp [idx] at h; omega
            · rfl
          calc ∏ t : Fin a₀, f1 t
              = (∏ t ∈ Finset.univ.erase idx, f1 t) * f1 idx :=
                (Finset.prod_erase_mul Finset.univ f1 (Finset.mem_univ idx)).symm
            _ = (∏ t ∈ Finset.univ.erase idx, f0 t) * f0 idx *
                  substLastOneHom ℚ n (topGateFactorSum g a₀ b₀ idx) := by
                rw [hrest, hf0, hf1, mul_one]
            _ = (∏ t : Fin a₀, f0 t) * substLastOneHom ℚ n (topGateFactorSum g a₀ b₀ idx) := by
                rw [Finset.prod_erase_mul Finset.univ f0 (Finset.mem_univ idx)]
        rw [hstep, ihk]
        by_cases hlt : k < g.factors.length
        · have hle_k : k ≤ g.factors.length := by omega
          have hle_k1 : k + 1 ≤ g.factors.length := by omega
          simp only [hle_k, hle_k1, ↓reduceIte]
          have hterm : substLastOneHom ℚ n (topGateFactorSum g a₀ b₀ idx) =
              D_b • g.factors[k].toMvPoly := by
            unfold topGateFactorSum topGateFactorTerms
            have hidx : idx.val < g.factors.length := hlt
            simp only [hidx, ↓reduceDIte]
            exact botSumFischerTerms_subst g.factors[k] b₀ hb (hS_bot k hlt)
          rw [hterm, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
            List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
            smul_mul_smul_comm, pow_succ]
        · have hterm : substLastOneHom ℚ n (topGateFactorSum g a₀ b₀ idx) = 1 := by
            unfold topGateFactorSum topGateFactorTerms
            have hidx : ¬ idx.val < g.factors.length := hlt
            simp only [hidx, ↓reduceDIte, List.map_singleton, List.sum_singleton, map_one,
              one_mul, map_pow, LinearFormExt.var_toMvPoly, substLastOneHom_last, one_pow]
          rw [hterm, mul_one]
          split_ifs with h1 h2
          · exfalso; omega
          · have hkeq : k = g.factors.length := by omega
            rw [hkeq, List.take_length]
          · exfalso; omega
          · rfl
  have hp := hprefix a₀ (le_refl a₀)
  have hlhs : (∏ t : Fin a₀, if t.val < a₀ then
      substLastOneHom ℚ n (topGateFactorSum g a₀ b₀ t) else 1) =
      substLastOneHom ℚ n (∏ t : Fin a₀, topGateFactorSum g a₀ b₀ t) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun t _ => by simp [t.isLt]
  rw [hlhs] at hp
  rw [hp]
  split_ifs with hle_a
  · have heq : g.factors.length = a₀ := by omega
    rw [← heq, List.take_length]
  · rfl

private noncomputable def combinePairList {K : Type} [Field K] {n : Nat} :
    List (K × List (LinearForm K n)) → K × List (LinearForm K n)
  | [] => (1, [])
  | p :: ps =>
      let rest := combinePairList ps
      (p.1 * rest.1, p.2 ++ rest.2)

private lemma combinePairList_spec {K : Type} [Field K] {n : Nat}
    (ps : List (K × List (LinearForm K n))) :
    let res := combinePairList ps
    MvPolynomial.C res.1 * (res.2.map LinearForm.toMvPoly).prod =
      (ps.map fun p => MvPolynomial.C p.1 * (p.2.map LinearForm.toMvPoly).prod).prod := by
  induction ps with
  | nil => simp [combinePairList]
  | cons p ps ih =>
      simp only [combinePairList, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
        map_mul] at ih ⊢
      rw [← ih]
      ring

private lemma combinePairList_length {K : Type} [Field K] {n : Nat}
    (ps : List (K × List (LinearForm K n))) :
    (combinePairList ps).2.length = (ps.map fun p => p.2.length).sum := by
  induction ps with
  | nil => simp [combinePairList]
  | cons p ps ih =>
      simp [combinePairList, List.length_append, ih]

private noncomputable def splitSingleTermFactor (a₀ b₀ : Nat) (hb : 1 ≤ b₀) {n : Nat}
    (s : ℚ) (hs : s = 1 ∨ s = -1) (q : ℚ) (L : LinearForm ℚ n) :
    GKKSField a₀ b₀ hb × List (LinearForm (GKKSField a₀ b₀ hb) n) :=
  let h := expFactor_splits_over_gkksField a₀ b₀ hb s hs q L
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma splitSingleTermFactor_spec (a₀ b₀ : Nat) (hb : 1 ≤ b₀) {n : Nat}
    (s : ℚ) (hs : s = 1 ∨ s = -1) (q : ℚ) (L : LinearForm ℚ n) :
    let res := splitSingleTermFactor a₀ b₀ hb s hs q L
    res.2.length = a₀ * b₀ ∧
    (expFactorPoly a₀ (MvPolynomial.C (algebraMap ℚ (GKKSField a₀ b₀ hb) s) *
      (MvPolynomial.C (algebraMap ℚ (GKKSField a₀ b₀ hb) q) *
        (LinearFormExt.mapRingHom (algebraMap ℚ (GKKSField a₀ b₀ hb)) L).toMvPoly) ^ b₀)).eval 1 =
      MvPolynomial.C res.1 * (res.2.map LinearForm.toMvPoly).prod :=
  Classical.choose_spec (Classical.choose_spec (expFactor_splits_over_gkksField a₀ b₀ hb s hs q L))

private lemma mv_map_rat_smul {K : Type} [Field K] [Algebra ℚ K] {n : Nat}
    (q : ℚ) (p : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.map (algebraMap ℚ K) (q • p) =
      MvPolynomial.C (algebraMap ℚ K q) * MvPolynomial.map (algebraMap ℚ K) p := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C]

private lemma map_eval_expFactorPoly_node {K : Type} [Field K] [Algebra ℚ K]
    {n a₀ b₀ : Nat} (s q : ℚ) (L : LinearForm ℚ (n + 1)) :
    mvMapHom (algebraMap ℚ K) (n + 1)
      ((expFactorPoly a₀ (MvPolynomial.C s * L.toMvPoly ^ b₀)).eval
        (algebraMap ℚ (MvPolynomial (Fin (n + 1)) ℚ) (q ^ b₀))) =
    (expFactorPoly a₀ (MvPolynomial.C (algebraMap ℚ K s) *
      (MvPolynomial.C (algebraMap ℚ K q) *
        (LinearFormExt.mapRingHom (algebraMap ℚ K) L).toMvPoly) ^ b₀)).eval 1 := by
  unfold expFactorPoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow,
    one_pow, mul_one, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    mvMapHom_apply, MvPolynomial.map_C, LinearFormExt.mapRingHom_toMvPoly]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [IsScalarTower.algebraMap_eq ℚ K (MvPolynomial (Fin (n + 1)) K), RingHom.comp_apply,
    MvPolynomial.algebraMap_eq]
  simp only [mul_pow]
  ring

private noncomputable def topGateSubsetTerms {n : Nat} (g : Depth4TopGate ℚ n) (a₀ b₀ : Nat)
    (T : Finset (Fin a₀)) : List (ℚ × LinearForm ℚ (n + 1)) :=
  T.toList.flatMap fun t => topGateFactorTerms g a₀ b₀ t

private lemma topGateSubsetTerms_mem {n : Nat} (g : Depth4TopGate ℚ n) (a₀ b₀ : Nat)
    (T : Finset (Fin a₀)) :
    ∀ p ∈ topGateSubsetTerms g a₀ b₀ T, p.1 = 1 ∨ p.1 = -1 := by
  intro p hp
  simp only [topGateSubsetTerms, List.mem_flatMap, Finset.mem_toList] at hp
  obtain ⟨t, _, ht⟩ := hp
  exact topGateFactorTerms_mem g a₀ b₀ t p ht

private lemma topGateSubsetTerms_sum {n : Nat} (g : Depth4TopGate ℚ n) (a₀ b₀ : Nat)
    (T : Finset (Fin a₀)) :
    ((topGateSubsetTerms g a₀ b₀ T).map fun p => MvPolynomial.C p.1 * p.2.toMvPoly ^ b₀).sum =
      ∑ t ∈ T, topGateFactorSum g a₀ b₀ t := by
  unfold topGateSubsetTerms topGateFactorSum
  have hflat : ∀ (xs : List (Fin a₀)),
      ((xs.flatMap fun t => topGateFactorTerms g a₀ b₀ t).map fun p =>
        MvPolynomial.C p.1 * p.2.toMvPoly ^ b₀).sum =
      (xs.map fun t => ((topGateFactorTerms g a₀ b₀ t).map fun p =>
        MvPolynomial.C p.1 * p.2.toMvPoly ^ b₀).sum).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons t ts ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, ih]
  rw [hflat T.toList]
  exact finset_toList_sum_eq T _

private lemma topGateSubsetTerms_length_le {n : Nat} (g : Depth4TopGate ℚ n) (a₀ b₀ : Nat)
    (hga : g.factors.length ≤ a₀) (T : Finset (Fin a₀)) :
    (topGateSubsetTerms g a₀ b₀ T).length ≤
      ((g.factors.map fun S => S.terms.length).sum + a₀) * 2 ^ b₀ := by
  have hflat : ∀ (xs : List (Fin a₀)),
      (xs.flatMap fun t => topGateFactorTerms g a₀ b₀ t).length =
      (xs.map fun t => (topGateFactorTerms g a₀ b₀ t).length).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons t ts ih => simp [List.flatMap_cons, List.length_append, ih]
  unfold topGateSubsetTerms
  rw [hflat T.toList, finset_toList_sum_eq]
  have hsub : ∑ t ∈ T, (topGateFactorTerms g a₀ b₀ t).length ≤
      ∑ t : Fin a₀, (topGateFactorTerms g a₀ b₀ t).length :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hfac : ∑ t : Fin a₀, (topGateFactorTerms g a₀ b₀ t).length ≤
      ∑ t : Fin a₀, (if h : t.val < g.factors.length then
        g.factors[t.val].terms.length * 2 ^ b₀ else 1) :=
    Finset.sum_le_sum fun t _ => topGateFactorTerms_length_le g a₀ b₀ t
  have hpow : (1 : Nat) ≤ 2 ^ b₀ := Nat.one_le_pow b₀ 2 (by omega)
  have hpart : (∑ t : Fin a₀, (if h : t.val < g.factors.length then
      g.factors[t.val].terms.length * 2 ^ b₀ else 1)) ≤
      (∑ t : Fin a₀, (if h : t.val < g.factors.length then
        g.factors[t.val].terms.length else 0) * 2 ^ b₀) + a₀ * 2 ^ b₀ := by
    calc (∑ t : Fin a₀, (if h : t.val < g.factors.length then
            g.factors[t.val].terms.length * 2 ^ b₀ else 1))
        ≤ ∑ t : Fin a₀, ((if h : t.val < g.factors.length then
            g.factors[t.val].terms.length else 0) * 2 ^ b₀ + 2 ^ b₀) := by
            refine Finset.sum_le_sum fun t _ => ?_
            split_ifs <;> omega
      _ = (∑ t : Fin a₀, (if h : t.val < g.factors.length then
            g.factors[t.val].terms.length else 0) * 2 ^ b₀) + ∑ _t : Fin a₀, 2 ^ b₀ :=
            Finset.sum_add_distrib
      _ = (∑ t : Fin a₀, (if h : t.val < g.factors.length then
            g.factors[t.val].terms.length else 0) * 2 ^ b₀) + a₀ * 2 ^ b₀ := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlist_sum : (∑ t : Fin a₀, (if h : t.val < g.factors.length then
      g.factors[t.val].terms.length else 0)) =
      (g.factors.map fun S => S.terms.length).sum := by
    have hpref : ∀ (k : Nat) (hk : k ≤ a₀),
        (∑ t : Fin a₀, (if t.val < k then
          if h : t.val < g.factors.length then g.factors[t.val].terms.length else 0
        else 0)) = ((g.factors.take k).map fun S => S.terms.length).sum := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          have ihk := ih (by omega)
          let idx : Fin a₀ := ⟨k, by omega⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
          have hrest : (∑ t ∈ Finset.univ.erase idx,
              (if t.val < k + 1 then
                if h : t.val < g.factors.length then g.factors[t.val].terms.length else 0
              else 0)) =
              ∑ t : Fin a₀, (if t.val < k then
                if h : t.val < g.factors.length then g.factors[t.val].terms.length else 0
              else 0) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
            have hz : (if idx.val < k then
                if h : idx.val < g.factors.length then g.factors[idx.val].terms.length else 0
              else 0) = 0 := by
              have : ¬ idx.val < k := by dsimp [idx]; omega
              simp [this]
            rw [hz, zero_add]
            refine Finset.sum_congr rfl fun t ht => ?_
            have hne : t.val ≠ k := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
            have hiff : (t.val < k + 1) ↔ (t.val < k) := by omega
            simp only [hiff]
          rw [hrest, ihk]
          by_cases hlt : k < g.factors.length
          · have h1 : idx.val < k + 1 := by dsimp [idx]; omega
            simp only [h1, ↓reduceIte, idx, hlt, ↓reduceDIte]
            rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
              List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            omega
          · have h1 : idx.val < k + 1 := by dsimp [idx]; omega
            simp only [h1, ↓reduceIte, idx, hlt, ↓reduceDIte, zero_add]
            rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    have hp := hpref a₀ (le_refl a₀)
    have hlhs : (∑ t : Fin a₀, (if t.val < a₀ then
        if h : t.val < g.factors.length then g.factors[t.val].terms.length else 0 else 0)) =
        ∑ t : Fin a₀, (if h : t.val < g.factors.length then g.factors[t.val].terms.length else 0) :=
      Finset.sum_congr rfl fun t _ => by simp [t.isLt]
    rw [hlhs, List.take_of_length_le hga] at hp
    exact hp
  calc ∑ t ∈ T, (topGateFactorTerms g a₀ b₀ t).length
      ≤ ∑ t : Fin a₀, (topGateFactorTerms g a₀ b₀ t).length := hsub
    _ ≤ ∑ t : Fin a₀, (if h : t.val < g.factors.length then
          g.factors[t.val].terms.length * 2 ^ b₀ else 1) := hfac
    _ ≤ (∑ t : Fin a₀, (if h : t.val < g.factors.length then
          g.factors[t.val].terms.length else 0) * 2 ^ b₀) + a₀ * 2 ^ b₀ := hpart
    _ = ((g.factors.map fun S => S.terms.length).sum + a₀) * 2 ^ b₀ := by
          rw [← Finset.sum_mul, hlist_sum, Nat.add_mul]

private lemma list_map_sum_fin {M : Type*} [AddCommMonoid M] {α : Type*}
    (xs : List α) (f : α → M) :
    (xs.map f).sum = ∑ v : Fin xs.length, f xs[v.val] := by
  rw [Fin.sum_univ_def]
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 _ => ?_
  simp [List.getElem_finRange]

private lemma list_map_prod_fin {M : Type*} [CommMonoid M] {α : Type*}
    (xs : List α) (f : α → M) :
    (xs.map f).prod = ∏ v : Fin xs.length, f xs[v.val] := by
  rw [Fin.prod_univ_def]
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 _ => ?_
  simp [List.getElem_finRange]

private lemma topGateCollapseK {n a₀ b₀ : Nat} (hb : 1 ≤ b₀)
    (g : Depth4TopGate ℚ n) (hga : g.factors.length ≤ a₀) (hgb : g.botProdFanin ≤ b₀) :
    ∃ (P_g : MvPolynomial (Fin (n + 1)) ℚ)
      (gs_K : List (Depth3ProdGate (GKKSField a₀ b₀ hb) (n + 1))),
      substLastOneHom ℚ n P_g = g.toMvPoly ∧
      (gs_K.map Depth3ProdGate.toMvPoly).sum =
        MvPolynomial.map (algebraMap ℚ (GKKSField a₀ b₀ hb)) P_g ∧
      gs_K.length ≤
        2 ^ a₀ * (((g.factors.map fun S => S.terms.length).sum + a₀) * 2 ^ b₀ * a₀ + 1) ∧
      ∀ G ∈ gs_K, G.factors.length ≤
        ((g.factors.map fun S => S.terms.length).sum + a₀) * 2 ^ b₀ * (a₀ * b₀) := by
  classical
  let K := GKKSField a₀ b₀ hb
  let D_b : ℚ := ((2 ^ b₀ * b₀.factorial : Nat) : ℚ)
  let c_scale : ℚ := g.coeff * ((a₀.factorial : ℚ) * D_b ^ g.factors.length)⁻¹
  have hDb_ne0 : D_b ≠ 0 := by
    dsimp only [D_b]
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero _))
  have ha_ne0 : (a₀.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let P_g : MvPolynomial (Fin (n + 1)) ℚ :=
    MvPolynomial.C c_scale * ((a₀.factorial : ℚ) • ∏ t : Fin a₀, topGateFactorSum g a₀ b₀ t)
  have hsubst : substLastOneHom ℚ n P_g = g.toMvPoly := by
    dsimp only [P_g, Depth4TopGate.toMvPoly]
    rw [map_mul, substLastOneHom_C, map_smul, topGateFactorSum_prod_subst g a₀ b₀ hb hga hgb,
      Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      ← mul_assoc, ← mul_assoc, ← MvPolynomial.C_mul, ← MvPolynomial.C_mul]
    congr 2
    dsimp only [c_scale, D_b]
    have hpow_ne0 : ((2 ^ b₀ * b₀.factorial : Nat) : ℚ) ^ g.factors.length ≠ 0 :=
      pow_ne_zero _ hDb_ne0
    have hne : (a₀.factorial : ℚ) * ((2 ^ b₀ * b₀.factorial : Nat) : ℚ) ^ g.factors.length ≠ 0 :=
      mul_ne_zero ha_ne0 hpow_ne0
    calc g.coeff * ((a₀.factorial : ℚ) * ((2 ^ b₀ * b₀.factorial : Nat) : ℚ) ^ g.factors.length)⁻¹ *
          (a₀.factorial : ℚ) * ((2 ^ b₀ * b₀.factorial : Nat) : ℚ) ^ g.factors.length
        = g.coeff * (((a₀.factorial : ℚ) * ((2 ^ b₀ * b₀.factorial : Nat) : ℚ) ^ g.factors.length)⁻¹ *
            ((a₀.factorial : ℚ) * ((2 ^ b₀ * b₀.factorial : Nat) : ℚ) ^ g.factors.length)) := by
            ring
      _ = g.coeff := by rw [inv_mul_cancel₀ hne, mul_one]
  let mkGateFor (T : Finset (Fin a₀)) (i : Fin ((topGateSubsetTerms g a₀ b₀ T).length * a₀ + 1)) :
      Depth3ProdGate K (n + 1) :=
    let uList : List (ℚ × LinearForm ℚ (n + 1)) := topGateSubsetTerms g a₀ b₀ T
    let q : ℚ := ((i.val + 1 : Nat) : ℚ)
    let pairs : List (K × List (LinearForm K (n + 1))) :=
      (List.finRange uList.length).map fun v =>
        let p : ℚ × LinearForm ℚ (n + 1) := uList[v.val]
        let hp : p.1 = 1 ∨ p.1 = -1 := topGateSubsetTerms_mem g a₀ b₀ T p (List.getElem_mem v.isLt)
        splitSingleTermFactor a₀ b₀ hb p.1 hp q p.2
    let combined := combinePairList pairs
    let c_front : ℚ :=
      c_scale * ((-1 : ℚ) ^ (a₀ - T.card)) * saxenaWeights uList.length a₀ b₀ i
    ⟨algebraMap ℚ K c_front * combined.1, combined.2⟩
  let gsFor (T : Finset (Fin a₀)) : List (Depth3ProdGate K (n + 1)) :=
    (List.finRange ((topGateSubsetTerms g a₀ b₀ T).length * a₀ + 1)).map (mkGateFor T)
  let gs_K : List (Depth3ProdGate K (n + 1)) :=
    (Finset.univ : Finset (Finset (Fin a₀))).toList.flatMap gsFor
  refine ⟨P_g, gs_K, hsubst, ?_, ?_, ?_⟩
  · -- Polynomial identity over `K`
    have hT_eq : ∀ T : Finset (Fin a₀),
        ((gsFor T).map Depth3ProdGate.toMvPoly).sum =
          MvPolynomial.map (algebraMap ℚ K)
            (MvPolynomial.C (c_scale * ((-1 : ℚ) ^ (a₀ - T.card))) *
              (∑ t ∈ T, topGateFactorSum g a₀ b₀ t) ^ a₀) := by
      intro T
      let uList : List (ℚ × LinearForm ℚ (n + 1)) := topGateSubsetTerms g a₀ b₀ T
      let uVec : Fin uList.length → MvPolynomial (Fin (n + 1)) ℚ :=
        fun v => MvPolynomial.C (uList[v.val]).1 * (uList[v.val]).2.toMvPoly ^ b₀
      have hsum_u : ∑ t ∈ T, topGateFactorSum g a₀ b₀ t = ∑ v : Fin uList.length, uVec v := by
        rw [← topGateSubsetTerms_sum g a₀ b₀ T]
        exact list_map_sum_fin uList (fun p => MvPolynomial.C p.1 * p.2.toMvPoly ^ b₀)
      have hsax := saxena_power_sum_duality (M := uList.length) (a := a₀) (b := b₀) hb uVec
      rw [hsum_u, hsax]
      dsimp only [gsFor]
      rw [List.map_map, ← Fin.sum_univ_def, map_mul, MvPolynomial.map_C, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Function.comp_def, mkGateFor, Depth3ProdGate.toMvPoly]
      let q : ℚ := ((i.val + 1 : Nat) : ℚ)
      let pairs : List (K × List (LinearForm K (n + 1))) :=
        (List.finRange uList.length).map fun v =>
          splitSingleTermFactor a₀ b₀ hb (uList[v.val]).1
            (topGateSubsetTerms_mem g a₀ b₀ T _ (List.getElem_mem v.isLt)) q (uList[v.val]).2
      have hcomb := combinePairList_spec pairs
      have hprod_eq :
          (pairs.map fun p => MvPolynomial.C p.1 * (p.2.map LinearForm.toMvPoly).prod).prod =
          MvPolynomial.map (algebraMap ℚ K)
            (∏ v : Fin uList.length, (expFactorPoly a₀ (uVec v)).eval
              (algebraMap ℚ (MvPolynomial (Fin (n + 1)) ℚ)
                (saxenaNodes (uList.length * a₀ + 1) b₀ i))) := by
        rw [map_prod]
        dsimp only [pairs]
        rw [List.map_map, Function.comp_def, ← Fin.prod_univ_def]
        refine Finset.prod_congr rfl fun v _ => ?_
        have hv := (splitSingleTermFactor_spec a₀ b₀ hb (uList[v.val]).1
          (topGateSubsetTerms_mem g a₀ b₀ T _ (List.getElem_mem v.isLt)) q (uList[v.val]).2).2
        rw [← hv]
        exact (map_eval_expFactorPoly_node (uList[v.val]).1 q (uList[v.val]).2).symm
      calc MvPolynomial.C (algebraMap ℚ K
              (c_scale * (-1 : ℚ) ^ (a₀ - T.card) * saxenaWeights uList.length a₀ b₀ i) *
              (combinePairList pairs).1) *
            ((combinePairList pairs).2.map LinearForm.toMvPoly).prod
          = MvPolynomial.C (algebraMap ℚ K
              (c_scale * (-1 : ℚ) ^ (a₀ - T.card) * saxenaWeights uList.length a₀ b₀ i)) *
            (MvPolynomial.C (combinePairList pairs).1 *
              ((combinePairList pairs).2.map LinearForm.toMvPoly).prod) := by
              rw [MvPolynomial.C_mul, mul_assoc]
        _ = MvPolynomial.C (algebraMap ℚ K (c_scale * (-1 : ℚ) ^ (a₀ - T.card))) *
            (MvPolynomial.C (algebraMap ℚ K (saxenaWeights uList.length a₀ b₀ i)) *
              MvPolynomial.map (algebraMap ℚ K)
                (∏ v : Fin uList.length, (expFactorPoly a₀ (uVec v)).eval
                  (algebraMap ℚ (MvPolynomial (Fin (n + 1)) ℚ)
                    (saxenaNodes (uList.length * a₀ + 1) b₀ i)))) := by
              rw [hcomb, hprod_eq]
              rw [show algebraMap ℚ K
                    (c_scale * (-1 : ℚ) ^ (a₀ - T.card) * saxenaWeights uList.length a₀ b₀ i) =
                  algebraMap ℚ K (c_scale * (-1 : ℚ) ^ (a₀ - T.card)) *
                    algebraMap ℚ K (saxenaWeights uList.length a₀ b₀ i) from map_mul _ _ _]
              rw [MvPolynomial.C_mul, mul_assoc]
        _ = MvPolynomial.C (algebraMap ℚ K (c_scale * (-1 : ℚ) ^ (a₀ - T.card))) *
            MvPolynomial.map (algebraMap ℚ K)
              ((saxenaWeights uList.length a₀ b₀ i) •
                ∏ v : Fin uList.length, (expFactorPoly a₀ (uVec v)).eval
                  (algebraMap ℚ (MvPolynomial (Fin (n + 1)) ℚ)
                    (saxenaNodes (uList.length * a₀ + 1) b₀ i))) := by
              rw [mv_map_rat_smul]
    have hflat : ∀ (xs : List (Finset (Fin a₀))),
        ((xs.flatMap gsFor).map Depth3ProdGate.toMvPoly).sum =
          (xs.map fun T => ((gsFor T).map Depth3ProdGate.toMvPoly).sum).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons T ts ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    dsimp only [gs_K]
    rw [hflat, finset_toList_sum_eq]
    have hryser := ryser_prod_identity (topGateFactorSum g a₀ b₀)
    dsimp only [P_g]
    rw [hryser, map_mul, MvPolynomial.map_C, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hT_eq T, mv_map_rat_smul, map_mul, MvPolynomial.map_C]
    rw [show algebraMap ℚ K (c_scale * (-1 : ℚ) ^ (a₀ - T.card)) =
        algebraMap ℚ K c_scale * algebraMap ℚ K ((-1 : ℚ) ^ (a₀ - T.card)) from map_mul _ _ _]
    rw [MvPolynomial.C_mul, mul_assoc]
  · -- Gate count bound
    have hflat_len : ∀ (xs : List (Finset (Fin a₀))),
        (xs.flatMap gsFor).length = (xs.map fun T => (gsFor T).length).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons T ts ih => simp [List.flatMap_cons, List.length_append, ih]
    dsimp only [gs_K]
    rw [hflat_len, finset_toList_sum_eq]
    have hbound : ∀ T ∈ (Finset.univ : Finset (Finset (Fin a₀))),
        (gsFor T).length ≤ ((g.factors.map fun S => S.terms.length).sum + a₀) * 2 ^ b₀ * a₀ + 1 := by
      intro T _
      simp only [gsFor, List.length_map, List.length_finRange]
      have hlen := topGateSubsetTerms_length_le g a₀ b₀ hga T
      nlinarith
    calc ∑ T : Finset (Fin a₀), (gsFor T).length
        ≤ ∑ _T : Finset (Fin a₀),
            (((g.factors.map fun S => S.terms.length).sum + a₀) * 2 ^ b₀ * a₀ + 1) :=
          Finset.sum_le_sum hbound
      _ = 2 ^ a₀ * (((g.factors.map fun S => S.terms.length).sum + a₀) * 2 ^ b₀ * a₀ + 1) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            smul_eq_mul]
  · -- Factor length bound
    intro G hG
    simp only [gs_K, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hG
    obtain ⟨T, hGT⟩ := hG
    simp only [gsFor, List.mem_map, List.mem_finRange, true_and] at hGT
    obtain ⟨i, rfl⟩ := hGT
    dsimp only [mkGateFor]
    rw [combinePairList_length, List.map_map]
    let uList : List (ℚ × LinearForm ℚ (n + 1)) := topGateSubsetTerms g a₀ b₀ T
    let q : ℚ := ((i.val + 1 : Nat) : ℚ)
    have hterm_len : ∀ v : Fin uList.length,
        (splitSingleTermFactor a₀ b₀ hb (uList[v.val]).1
          (topGateSubsetTerms_mem g a₀ b₀ T (uList[v.val]) (List.getElem_mem v.isLt))
          q (uList[v.val]).2).2.length = a₀ * b₀ :=
      fun v => (splitSingleTermFactor_spec a₀ b₀ hb _ _ _ _).1
    have hmap_const : (List.finRange uList.length).map (fun v : Fin uList.length =>
        (splitSingleTermFactor a₀ b₀ hb (uList[v.val]).1
          (topGateSubsetTerms_mem g a₀ b₀ T (uList[v.val]) (List.getElem_mem v.isLt))
          q (uList[v.val]).2).2.length) =
        List.replicate uList.length (a₀ * b₀) := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun m hm => ?_⟩
      simp only [List.mem_map, List.mem_finRange, true_and] at hm
      obtain ⟨v, rfl⟩ := hm
      exact hterm_len v
    change ((List.finRange uList.length).map fun v : Fin uList.length =>
        (splitSingleTermFactor a₀ b₀ hb (uList[v.val]).1
          (topGateSubsetTerms_mem g a₀ b₀ T (uList[v.val]) (List.getElem_mem v.isLt))
          q (uList[v.val]).2).2.length).sum ≤ _
    rw [hmap_const, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (topGateSubsetTerms_length_le g a₀ b₀ hga T)

private lemma gatesCollapseK {n a₀ b₀ M_terms : Nat} (hb : 1 ≤ b₀)
    (gs : List (Depth4TopGate ℚ n))
    (hgs : ∀ g ∈ gs, g.factors.length ≤ a₀ ∧ g.botProdFanin ≤ b₀ ∧
      (g.factors.map fun S => S.terms.length).sum ≤ M_terms) :
    ∃ (P_gs : MvPolynomial (Fin (n + 1)) ℚ)
      (gs_K : List (Depth3ProdGate (GKKSField a₀ b₀ hb) (n + 1))),
      substLastOneHom ℚ n P_gs = (gs.map Depth4TopGate.toMvPoly).sum ∧
      (gs_K.map Depth3ProdGate.toMvPoly).sum =
        MvPolynomial.map (algebraMap ℚ (GKKSField a₀ b₀ hb)) P_gs ∧
      gs_K.length ≤ gs.length * (2 ^ a₀ * ((M_terms + a₀) * 2 ^ b₀ * a₀ + 1)) ∧
      ∀ G ∈ gs_K, G.factors.length ≤ (M_terms + a₀) * 2 ^ b₀ * (a₀ * b₀) := by
  induction gs with
  | nil =>
      refine ⟨0, [], by simp, by simp, by simp, fun _ h => by simp at h⟩
  | cons g gs ih =>
      have hg := hgs g (by simp)
      obtain ⟨P_g, gs_g, hsubst_g, hmap_g, hlen_g, hfac_g⟩ :=
        topGateCollapseK hb g hg.1 hg.2.1
      obtain ⟨P_rest, gs_rest, hsubst_rest, hmap_rest, hlen_rest, hfac_rest⟩ :=
        ih fun g' hg' => hgs g' (by simp [hg'])
      refine ⟨P_g + P_rest, gs_g ++ gs_rest, ?_, ?_, ?_, ?_⟩
      · simp only [map_add, List.map_cons, List.sum_cons, hsubst_g, hsubst_rest]
      · simp only [List.map_append, List.sum_append, map_add, hmap_g, hmap_rest]
      · simp only [List.length_append, List.length_cons]
        have hsum_le : (g.factors.map fun S => S.terms.length).sum ≤ M_terms := hg.2.2
        have hlen_g' : gs_g.length ≤ 2 ^ a₀ * ((M_terms + a₀) * 2 ^ b₀ * a₀ + 1) :=
          hlen_g.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.add_le_add_right hsum_le _)))))
        calc gs_g.length + gs_rest.length
            ≤ 2 ^ a₀ * ((M_terms + a₀) * 2 ^ b₀ * a₀ + 1) +
                gs.length * (2 ^ a₀ * ((M_terms + a₀) * 2 ^ b₀ * a₀ + 1)) :=
              Nat.add_le_add hlen_g' hlen_rest
          _ = (gs.length + 1) * (2 ^ a₀ * ((M_terms + a₀) * 2 ^ b₀ * a₀ + 1)) := by ring
      · intro G hG
        simp only [List.mem_append] at hG
        rcases hG with h1 | h2
        · have hsum_le : (g.factors.map fun S => S.terms.length).sum ≤ M_terms := hg.2.2
          exact (hfac_g G h1).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.add_le_add_right hsum_le _)))
        · exact hfac_rest G h2

/-- **GKKS Depth-4 (`ΣΠΣΠ`) → Depth-3 (`ΣΠΣ`) Collapse (`gkks_depth4_to_depth3_collapse`):**
Over `ℚ`, any `Depth4SPSP ℚ n` circuit `D4` with top product fan-in `≤ a` and bottom product
fan-in `≤ b` collapses to an equivalent `Depth3SPS ℚ n` circuit `C3` computing `D4.toMvPoly`
with `HasProdDegreeBound ((D4.size + a₀) * 2^b₀ * (a₀ * b₀))` and size at most
`D4.size * 2^a₀ * ((D4.size + a₀) * 2^b₀ * a₀ + 1) * (((D4.size + a₀) * ... + 1) * ... + 1)`. -/
theorem gkks_depth4_to_depth3_collapse {n a b : Nat} (D4 : Depth4SPSP ℚ n)
    (hfan : D4.HasFaninBounds a b) :
    let a₀ := max 1 a
    let b₀ := max 1 b
    ∃ C3 : Depth3SPS ℚ n,
      C3.toMvPoly = D4.toMvPoly ∧
      C3.HasProdDegreeBound ((D4.size + a₀) * 2 ^ b₀ * (a₀ * b₀)) ∧
      C3.size ≤ D4.size * 2 ^ a₀ * ((D4.size + a₀) * 2 ^ b₀ * a₀ + 1) *
        (((D4.size + a₀) * 2 ^ b₀ * (a₀ * b₀) + 1) *
          (2 * b₀ * a₀.factorial * b₀ ^ a₀) + 1) := by
  let a₀ : Nat := max 1 a
  let b₀ : Nat := max 1 b
  have hb₀ : 1 ≤ b₀ := le_max_left 1 b
  have hgates_hyp : ∀ g ∈ D4.gates, g.factors.length ≤ a₀ ∧ g.botProdFanin ≤ b₀ ∧
      (g.factors.map fun S => S.terms.length).sum ≤ D4.size := by
    intro g hg
    refine ⟨?_, ?_, ?_⟩
    · have hle : g.factors.length ≤ D4.topProdFanin := by
        unfold Depth4SPSP.topProdFanin
        exact foldr_max_mem (D4.gates.map fun g => g.factors.length) g.factors.length
          (List.mem_map.mpr ⟨g, hg, rfl⟩)
      exact hle.trans (hfan.1.trans (le_max_right 1 a))
    · have hle : g.botProdFanin ≤ D4.botProdFanin := by
        unfold Depth4SPSP.botProdFanin
        exact foldr_max_mem (D4.gates.map Depth4TopGate.botProdFanin) g.botProdFanin
          (List.mem_map.mpr ⟨g, hg, rfl⟩)
      exact hle.trans (hfan.2.trans (le_max_right 1 b))
    · have hterm_le : (1 + g.factors.length + (g.factors.map fun S => S.terms.length).sum) ≤
          (D4.gates.map fun g =>
            1 + g.factors.length + (g.factors.map fun S => S.terms.length).sum).sum := by
        have hmem : 1 + g.factors.length + (g.factors.map fun S => S.terms.length).sum ∈
            D4.gates.map fun g =>
              1 + g.factors.length + (g.factors.map fun S => S.terms.length).sum :=
          List.mem_map.mpr ⟨g, hg, rfl⟩
        exact List.le_sum_of_mem hmem
      unfold Depth4SPSP.size
      omega
  obtain ⟨P_hat, gs_K, hsubst, hmap, hlen, hfac⟩ :=
    gatesCollapseK (M_terms := D4.size) hb₀ D4.gates hgates_hyp
  let C_K : Depth3SPS (GKKSField a₀ b₀ hb₀) (n + 1) := ⟨gs_K⟩
  let D_bound : Nat := (D4.size + a₀) * 2 ^ b₀ * (a₀ * b₀)
  have hCK_poly : C_K.toMvPoly = MvPolynomial.map (algebraMap ℚ _) P_hat := hmap
  have hCK_deg : C_K.HasProdDegreeBound D_bound := hfac
  obtain ⟨C_Q1, hCQ1_poly, hCQ1_deg, hCQ1_sz⟩ := gkks_field_descent P_hat C_K hCK_poly hCK_deg
  let C3 : Depth3SPS ℚ n := depth3SubstLastOne C_Q1
  refine ⟨C3, ?_, ?_, ?_⟩
  · rw [depth3SubstLastOne_toMvPoly, hCQ1_poly, hsubst]
    rfl
  · exact depth3SubstLastOne_hasProdDegreeBound C_Q1 hCQ1_deg
  · rw [depth3SubstLastOne_size]
    have hgates_len : D4.gates.length ≤ D4.size := by unfold Depth4SPSP.size; omega
    have hCK_sz : C_K.size ≤ D4.size * 2 ^ a₀ * ((D4.size + a₀) * 2 ^ b₀ * a₀ + 1) := by
      change gs_K.length ≤ _
      calc gs_K.length
          ≤ D4.gates.length * (2 ^ a₀ * ((D4.size + a₀) * 2 ^ b₀ * a₀ + 1)) := hlen
        _ ≤ D4.size * (2 ^ a₀ * ((D4.size + a₀) * 2 ^ b₀ * a₀ + 1)) :=
            Nat.mul_le_mul_right _ hgates_len
        _ = D4.size * 2 ^ a₀ * ((D4.size + a₀) * 2 ^ b₀ * a₀ + 1) := by ring
    have hfin := gkksField_finrank_le a₀ b₀ hb₀
    calc C_Q1.size
        ≤ C_K.size * ((D_bound + 1) * Module.finrank ℚ (GKKSField a₀ b₀ hb₀) + 1) := hCQ1_sz
      _ ≤ (D4.size * 2 ^ a₀ * ((D4.size + a₀) * 2 ^ b₀ * a₀ + 1)) *
            ((D_bound + 1) * (2 * b₀ * a₀.factorial * b₀ ^ a₀) + 1) :=
          Nat.mul_le_mul hCK_sz (Nat.succ_le_succ (Nat.mul_le_mul_left _ hfin))

private lemma factorial_le_pow_self (k : Nat) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.factorial_succ]
      calc (k + 1) * k.factorial
          ≤ (k + 1) * k ^ k := Nat.mul_le_mul_left _ ih
        _ ≤ (k + 1) * (k + 1) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
        _ = (k + 1) ^ (k + 1) := by rw [pow_succ']

private lemma nat_sqrt_le_self (d : Nat) : Nat.sqrt d ≤ d := by
  by_cases h0 : Nat.sqrt d = 0
  · simp [h0]
  · calc Nat.sqrt d = 1 * Nat.sqrt d := (one_mul _).symm
      _ ≤ Nat.sqrt d * Nat.sqrt d := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero h0)
      _ ≤ d := Nat.sqrt_le d

private lemma gkks_exp_collapse_pow_core (M r K_d4 a₀ b₀ e4 : Nat) (hM2 : 2 ≤ M)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) (he4 : 4 ≤ e4)
    (hK : K_d4 ≤ M ^ (e4 * r)) (ha : a₀ ≤ 6 * r) (hb : b₀ ≤ r) :
    (K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀) ≤ M ^ ((e4 + 8) * r) ∧
    K_d4 * 2 ^ a₀ * ((K_d4 + a₀) * 2 ^ b₀ * a₀ + 1) *
      (((K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀) + 1) * (2 * b₀ * a₀.factorial * b₀ ^ a₀) + 1) ≤
      M ^ ((3 * e4 + 55) * r) := by
  have hMpos : 1 ≤ M := by omega
  have hbM : b₀ ≤ M := hb.trans hrM
  have haM4 : a₀ ≤ M ^ 4 := by
    have h6 : 6 ≤ M ^ 3 := by
      have h23 : (2 : Nat) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hM2 3
      norm_num at h23; omega
    calc a₀ ≤ 6 * r := ha
      _ ≤ M ^ 3 * M := Nat.mul_le_mul h6 hrM
      _ = M ^ 4 := by ring
  have h2a : 2 ^ a₀ ≤ M ^ (6 * r) :=
    (Nat.pow_le_pow_left hM2 a₀).trans (Nat.pow_le_pow_right hMpos ha)
  have h2b : 2 ^ b₀ ≤ M ^ r :=
    (Nat.pow_le_pow_left hM2 b₀).trans (Nat.pow_le_pow_right hMpos hb)
  have hfac : a₀.factorial ≤ M ^ (24 * r) := by
    calc a₀.factorial ≤ a₀ ^ a₀ := factorial_le_pow_self a₀
      _ ≤ (M ^ 4) ^ a₀ := Nat.pow_le_pow_left haM4 a₀
      _ ≤ (M ^ 4) ^ (6 * r) := Nat.pow_le_pow_right (Nat.one_le_pow 4 M hMpos) ha
      _ = M ^ (24 * r) := by rw [← pow_mul]; congr 1; ring
  have hba : b₀ ^ a₀ ≤ M ^ (6 * r) :=
    (Nat.pow_le_pow_left hbM a₀).trans (Nat.pow_le_pow_right hMpos ha)
  have hKa : K_d4 + a₀ ≤ M ^ ((e4 + 1) * r) := by
    have h4e : 4 ≤ e4 * r := by
      calc 4 = 4 * 1 := (mul_one 4).symm
        _ ≤ e4 * r := Nat.mul_le_mul he4 hr1
    have hr_step : e4 * r + 1 ≤ (e4 + 1) * r := by
      calc e4 * r + 1 ≤ e4 * r + r := Nat.add_le_add_left hr1 _
        _ = (e4 + 1) * r := by ring
    calc K_d4 + a₀ ≤ M ^ (e4 * r) + M ^ 4 := Nat.add_le_add hK haM4
      _ ≤ M ^ (e4 * r) + M ^ (e4 * r) := Nat.add_le_add_left (Nat.pow_le_pow_right hMpos h4e) _
      _ = 2 * M ^ (e4 * r) := (two_mul _).symm
      _ ≤ M * M ^ (e4 * r) := Nat.mul_le_mul_right _ hM2
      _ = M ^ (e4 * r + 1) := (pow_succ' M _).symm
      _ ≤ M ^ ((e4 + 1) * r) := Nat.pow_le_pow_right hMpos hr_step
  have hD : (K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀) ≤ M ^ ((e4 + 7) * r) := by
    have h5e : (e4 + 2) * r + 5 ≤ (e4 + 7) * r := by
      have h5r : 5 ≤ 5 * r := Nat.le_mul_of_pos_right 5 hr1
      calc (e4 + 2) * r + 5 ≤ (e4 + 2) * r + 5 * r := Nat.add_le_add_left h5r _
        _ = (e4 + 7) * r := by ring
    have hexp5 : (e4 + 1) * r + r + 5 = (e4 + 2) * r + 5 := by ring
    calc (K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀)
        ≤ M ^ ((e4 + 1) * r) * M ^ r * (M ^ 4 * M) :=
          Nat.mul_le_mul (Nat.mul_le_mul hKa h2b) (Nat.mul_le_mul haM4 hbM)
      _ = M ^ ((e4 + 2) * r + 5) := by
          rw [← pow_succ M 4, ← pow_add, ← pow_add, hexp5]
      _ ≤ M ^ ((e4 + 7) * r) := Nat.pow_le_pow_right hMpos h5e
  have hD1 : (K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀) + 1 ≤ M ^ ((e4 + 8) * r) := by
    have hpow1 : 1 ≤ M ^ ((e4 + 7) * r) := Nat.one_le_pow _ _ hMpos
    have hr_step : (e4 + 7) * r + 1 ≤ (e4 + 8) * r := by
      calc (e4 + 7) * r + 1 ≤ (e4 + 7) * r + r := Nat.add_le_add_left hr1 _
        _ = (e4 + 8) * r := by ring
    calc (K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀) + 1
        ≤ M ^ ((e4 + 7) * r) + M ^ ((e4 + 7) * r) := Nat.add_le_add hD hpow1
      _ = 2 * M ^ ((e4 + 7) * r) := (two_mul _).symm
      _ ≤ M * M ^ ((e4 + 7) * r) := Nat.mul_le_mul_right _ hM2
      _ = M ^ ((e4 + 7) * r + 1) := (pow_succ' M _).symm
      _ ≤ M ^ ((e4 + 8) * r) := Nat.pow_le_pow_right hMpos hr_step
  have hDa1 : (K_d4 + a₀) * 2 ^ b₀ * a₀ + 1 ≤ M ^ ((e4 + 8) * r) := by
    by_cases hb0 : b₀ = 0
    · have h1 : (K_d4 + a₀) * 2 ^ b₀ * a₀ + 1 ≤ M ^ ((e4 + 7) * r) + 1 := by
        rw [hb0, pow_zero, mul_one]
        have hlt : (K_d4 + a₀) * a₀ ≤ M ^ ((e4 + 1) * r) * M ^ 4 :=
          Nat.mul_le_mul hKa haM4
        have hexp : (e4 + 1) * r + 4 ≤ (e4 + 7) * r := by
          have h6r : 4 ≤ 6 * r := by
            have := Nat.le_mul_of_pos_right 6 hr1
            omega
          calc (e4 + 1) * r + 4 ≤ (e4 + 1) * r + 6 * r := Nat.add_le_add_left h6r _
            _ = (e4 + 7) * r := by ring
        refine Nat.succ_le_succ (hlt.trans ?_)
        rw [← pow_add]
        exact Nat.pow_le_pow_right hMpos hexp
      have hpow1 : 1 ≤ M ^ ((e4 + 7) * r) := Nat.one_le_pow _ _ hMpos
      have hr_step : (e4 + 7) * r + 1 ≤ (e4 + 8) * r := by
        calc (e4 + 7) * r + 1 ≤ (e4 + 7) * r + r := Nat.add_le_add_left hr1 _
          _ = (e4 + 8) * r := by ring
      calc (K_d4 + a₀) * 2 ^ b₀ * a₀ + 1
          ≤ M ^ ((e4 + 7) * r) + M ^ ((e4 + 7) * r) := h1.trans (Nat.add_le_add_left hpow1 _)
        _ = 2 * M ^ ((e4 + 7) * r) := (two_mul _).symm
        _ ≤ M * M ^ ((e4 + 7) * r) := Nat.mul_le_mul_right _ hM2
        _ = M ^ ((e4 + 7) * r + 1) := (pow_succ' M _).symm
        _ ≤ M ^ ((e4 + 8) * r) := Nat.pow_le_pow_right hMpos hr_step
    · have hb1 : 1 ≤ b₀ := Nat.pos_of_ne_zero hb0
      have hle : (K_d4 + a₀) * 2 ^ b₀ * a₀ ≤ (K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hb1)
      exact (Nat.succ_le_succ hle).trans hD1
  have hfin_bnd : 2 * b₀ * a₀.factorial * b₀ ^ a₀ ≤ M ^ (32 * r) := by
    have h32 : 30 * r + 2 ≤ 32 * r := by
      have h2r : 2 ≤ 2 * r := Nat.le_mul_of_pos_right 2 hr1
      calc 30 * r + 2 ≤ 30 * r + 2 * r := Nat.add_le_add_left h2r _
        _ = 32 * r := by ring
    have hp2 : M * M = M ^ 2 := by ring
    have hexp30 : 2 + 24 * r + 6 * r = 30 * r + 2 := by ring
    calc 2 * b₀ * a₀.factorial * b₀ ^ a₀
        ≤ M * M * M ^ (24 * r) * M ^ (6 * r) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM2 hbM) hfac) hba
      _ = M ^ (30 * r + 2) := by rw [hp2, ← pow_add, ← pow_add, hexp30]
      _ ≤ M ^ (32 * r) := Nat.pow_le_pow_right hMpos h32
  have hdesc : ((K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀) + 1) * (2 * b₀ * a₀.factorial * b₀ ^ a₀) + 1 ≤
      M ^ ((e4 + 41) * r) := by
    have hprod : ((K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀) + 1) * (2 * b₀ * a₀.factorial * b₀ ^ a₀) ≤
        M ^ ((e4 + 40) * r) := by
      have hexp40 : (e4 + 8) * r + 32 * r = (e4 + 40) * r := by ring
      calc ((K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀) + 1) * (2 * b₀ * a₀.factorial * b₀ ^ a₀)
          ≤ M ^ ((e4 + 8) * r) * M ^ (32 * r) := Nat.mul_le_mul hD1 hfin_bnd
        _ = M ^ ((e4 + 40) * r) := by rw [← pow_add, hexp40]
    have hpow1 : 1 ≤ M ^ ((e4 + 40) * r) := Nat.one_le_pow _ _ hMpos
    have hr_step : (e4 + 40) * r + 1 ≤ (e4 + 41) * r := by
      calc (e4 + 40) * r + 1 ≤ (e4 + 40) * r + r := Nat.add_le_add_left hr1 _
        _ = (e4 + 41) * r := by ring
    calc ((K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀) + 1) * (2 * b₀ * a₀.factorial * b₀ ^ a₀) + 1
        ≤ M ^ ((e4 + 40) * r) + M ^ ((e4 + 40) * r) := Nat.add_le_add hprod hpow1
      _ = 2 * M ^ ((e4 + 40) * r) := (two_mul _).symm
      _ ≤ M * M ^ ((e4 + 40) * r) := Nat.mul_le_mul_right _ hM2
      _ = M ^ ((e4 + 40) * r + 1) := (pow_succ' M _).symm
      _ ≤ M ^ ((e4 + 41) * r) := Nat.pow_le_pow_right hMpos hr_step
  have hD_fin : (e4 + 7) * r ≤ (e4 + 8) * r := Nat.mul_le_mul_right r (by omega)
  refine ⟨hD.trans (Nat.pow_le_pow_right hMpos hD_fin), ?_⟩
  have hexp55 : e4 * r + 6 * r + (e4 + 8) * r + (e4 + 41) * r = (3 * e4 + 55) * r := by ring
  calc K_d4 * 2 ^ a₀ * ((K_d4 + a₀) * 2 ^ b₀ * a₀ + 1) *
        (((K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀) + 1) * (2 * b₀ * a₀.factorial * b₀ ^ a₀) + 1)
      ≤ M ^ (e4 * r) * M ^ (6 * r) * M ^ ((e4 + 8) * r) * M ^ ((e4 + 41) * r) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hK h2a) hDa1) hdesc
    _ = M ^ ((3 * e4 + 55) * r) := by rw [← pow_add, ← pow_add, ← pow_add, hexp55]

private lemma gkks_exp_collapse_bound' (s d K_d4 a₀ b₀ e4 : Nat) (he4 : 4 ≤ e4)
    (hK : K_d4 ≤ (s + d + 2) ^ (e4 * (Nat.sqrt d + 1)))
    (ha : a₀ ≤ 6 * (Nat.sqrt d + 1))
    (hb : b₀ ≤ Nat.sqrt d + 1) :
    (K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀) ≤ (s + d + 2) ^ ((e4 + 8) * (Nat.sqrt d + 1)) ∧
    K_d4 * 2 ^ a₀ * ((K_d4 + a₀) * 2 ^ b₀ * a₀ + 1) *
      (((K_d4 + a₀) * 2 ^ b₀ * (a₀ * b₀) + 1) * (2 * b₀ * a₀.factorial * b₀ ^ a₀) + 1) ≤
      (s + d + 2) ^ ((3 * e4 + 55) * (Nat.sqrt d + 1)) :=
  gkks_exp_collapse_pow_core (s + d + 2) (Nat.sqrt d + 1) K_d4 a₀ b₀ e4
    (by omega) (by omega) (by have := nat_sqrt_le_self d; omega) he4 hK ha hb

/-- **GKKS Depth-3 Chasm over `ℚ` (Homogeneous Circuits, `gkks_depth3_chasm_over_rat`):**
Every well-formed `ArithDAG ℚ n` of size `s` computing a homogeneous degree-`d` polynomial
compiles to an equivalent depth-3 `Depth3SPS ℚ n` circuit `C3` of gate count
`≤ (s + d + 2) ^ (600 * (Nat.sqrt d + 1))` (`2^{O(√d · log(s + d))}`) and product fan-in
`≤ (s + d + 2) ^ (190 * (Nat.sqrt d + 1))`. -/
theorem gkks_depth3_chasm_over_rat {n : Nat} (C : ArithDAG ℚ n) (hWF : C.WellFormed)
    (d : Nat) (hhom : C.toMvPoly.IsHomogeneous d) :
    ∃ C3 : Depth3SPS ℚ n,
      C3.toMvPoly = C.toMvPoly ∧
      C3.HasProdDegreeBound ((C.size + d + 2) ^ (190 * (Nat.sqrt d + 1))) ∧
      C3.size ≤ (C.size + d + 2) ^ (600 * (Nat.sqrt d + 1)) := by
  have h4 := agrawal_vinay_tavenas_sqrt_chasm C hWF d hhom
  dsimp only at h4
  obtain ⟨_, h4_fan, h4_sz, _, h4_pol⟩ := h4
  obtain ⟨C3, hC3_pol, hC3_deg, hC3_sz⟩ := gkks_depth4_to_depth3_collapse _ h4_fan
  have h1 : 1 ≤ 2 * Nat.sqrt d + 6 := by omega
  have h2 : 1 ≤ Nat.sqrt d + 1 := by omega
  have ha_le : max 1 (2 * Nat.sqrt d + 6) ≤ 6 * (Nat.sqrt d + 1) := by omega
  have hb_le : max 1 (Nat.sqrt d + 1) ≤ Nat.sqrt d + 1 := by omega
  have hbnd := gkks_exp_collapse_bound' C.size d _ (max 1 (2 * Nat.sqrt d + 6))
    (max 1 (Nat.sqrt d + 1)) 180 (by omega) h4_sz ha_le hb_le
  have hMpos : 1 ≤ C.size + d + 2 := by omega
  have h190 : (180 + 8) * (Nat.sqrt d + 1) ≤ 190 * (Nat.sqrt d + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h600 : (3 * 180 + 55) * (Nat.sqrt d + 1) ≤ 600 * (Nat.sqrt d + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨C3, hC3_pol.trans h4_pol, ?_, ?_⟩
  · intro G hG
    exact (hC3_deg G hG).trans (hbnd.1.trans (Nat.pow_le_pow_right hMpos h190))
  · exact hC3_sz.trans (hbnd.2.trans (Nat.pow_le_pow_right hMpos h600))

private lemma tavenas_nonhomog_fanin_le (d : Nat) :
    max 1 (Nat.sqrt d) ≤ Nat.sqrt d + 1 ∧
    2 * d / max 1 (Nat.sqrt d) + 2 ≤ 2 * Nat.sqrt d + 6 ∧
    48 * (d / max 1 (Nat.sqrt d)) + 24 * max 1 (Nat.sqrt d) + 60 ≤ 156 * (Nat.sqrt d + 1) := by
  by_cases hsq : Nat.sqrt d = 0
  · have hd0 : d = 0 := by
      have hlt := Nat.lt_succ_sqrt d
      rw [hsq] at hlt
      omega
    subst hd0
    simp
  · have hpos : 0 < Nat.sqrt d := Nat.pos_of_ne_zero hsq
    have hmax : max 1 (Nat.sqrt d) = Nat.sqrt d := max_eq_right hpos
    rw [hmax]
    have hlt := Nat.lt_succ_sqrt d
    have hdiv1 : d / Nat.sqrt d ≤ Nat.sqrt d + 2 := by
      refine Nat.div_le_of_le_mul ?_
      nlinarith
    have hdiv2 : 2 * d / Nat.sqrt d ≤ 2 * Nat.sqrt d + 4 := by
      refine Nat.div_le_of_le_mul ?_
      nlinarith
    omega

private lemma nonhomog_d4_sz_pow_core (M r d sz exp4 : Nat) (hM2 : 2 ≤ M)
    (hr1 : 1 ≤ r) (hdM : d + 1 ≤ M) (hexp : exp4 ≤ 156 * r)
    (hsz : sz ≤ (d + 1) * M ^ exp4 + 1) :
    sz ≤ M ^ (180 * r) := by
  have hMpos : 1 ≤ M := by omega
  have hpow_le : M ^ exp4 ≤ M ^ (156 * r) := Nat.pow_le_pow_right hMpos hexp
  have h157 : 156 * r + 2 ≤ 180 * r := by
    have h24 : 2 ≤ 24 * r := by omega
    omega
  calc sz
      ≤ (d + 1) * M ^ exp4 + 1 := hsz
    _ ≤ M * M ^ (156 * r) + 1 := Nat.succ_le_succ (Nat.mul_le_mul hdM hpow_le)
    _ = M ^ (156 * r + 1) + 1 := by rw [pow_succ']
    _ ≤ M ^ (156 * r + 1) + M ^ (156 * r + 1) :=
        Nat.add_le_add_left (Nat.one_le_pow _ _ hMpos) _
    _ = 2 * M ^ (156 * r + 1) := (two_mul _).symm
    _ ≤ M * M ^ (156 * r + 1) := Nat.mul_le_mul_right _ hM2
    _ = M ^ (156 * r + 2) := (pow_succ' M _).symm
    _ ≤ M ^ (180 * r) := Nat.pow_le_pow_right hMpos h157

/-- **GKKS General (Non-Homogeneous) Depth-3 Chasm over `ℚ` (`gkks_nonhomog_depth3_chasm_over_rat`):**
Every well-formed `ArithDAG ℚ n` of size `s` computing any polynomial of `totalDegree ≤ d`
compiles to an equivalent depth-3 `Depth3SPS ℚ n` circuit `C3` of gate count
`≤ (s + d + 2) ^ (600 * (Nat.sqrt d + 1))` and product fan-in
`≤ (s + d + 2) ^ (190 * (Nat.sqrt d + 1))`. -/
theorem gkks_nonhomog_depth3_chasm_over_rat {n : Nat} (C : ArithDAG ℚ n) (hWF : C.WellFormed)
    (d : Nat) (hdeg : C.toMvPoly.totalDegree ≤ d) :
    ∃ C3 : Depth3SPS ℚ n,
      C3.toMvPoly = C.toMvPoly ∧
      C3.HasProdDegreeBound ((C.size + d + 2) ^ (190 * (Nat.sqrt d + 1))) ∧
      C3.size ≤ (C.size + d + 2) ^ (600 * (Nat.sqrt d + 1)) := by
  have ht : 1 ≤ max 1 (Nat.sqrt d) := le_max_left 1 _
  obtain ⟨h4_fan, h4_sz, h4_pol⟩ :=
    tavenas_nonhomog_depth4_chasm C hWF d hdeg (max 1 (Nat.sqrt d)) ht
  obtain ⟨ht_le, hfan_a, hexp⟩ := tavenas_nonhomog_fanin_le d
  have h4_fan' : (nonhomogArithDAGToDepth4 C d (max 1 (Nat.sqrt d))).HasFaninBounds
      (2 * Nat.sqrt d + 6) (Nat.sqrt d + 1) :=
    ⟨h4_fan.1.trans hfan_a, h4_fan.2.trans ht_le⟩
  have h4_sz' : (nonhomogArithDAGToDepth4 C d (max 1 (Nat.sqrt d))).size ≤
      (C.size + d + 2) ^ (180 * (Nat.sqrt d + 1)) :=
    nonhomog_d4_sz_pow_core (C.size + d + 2) (Nat.sqrt d + 1) d _
      (48 * (d / max 1 (Nat.sqrt d)) + 24 * max 1 (Nat.sqrt d) + 60)
      (by omega) (by omega) (by omega) hexp h4_sz
  obtain ⟨C3, hC3_pol, hC3_deg, hC3_sz⟩ := gkks_depth4_to_depth3_collapse _ h4_fan'
  have ha_le : max 1 (2 * Nat.sqrt d + 6) ≤ 6 * (Nat.sqrt d + 1) := by omega
  have hb_le : max 1 (Nat.sqrt d + 1) ≤ Nat.sqrt d + 1 := by omega
  have hbnd := gkks_exp_collapse_bound' C.size d _ (max 1 (2 * Nat.sqrt d + 6))
    (max 1 (Nat.sqrt d + 1)) 180 (by omega) h4_sz' ha_le hb_le
  have hMpos : 1 ≤ C.size + d + 2 := by omega
  have h190 : (180 + 8) * (Nat.sqrt d + 1) ≤ 190 * (Nat.sqrt d + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h600 : (3 * 180 + 55) * (Nat.sqrt d + 1) ≤ 600 * (Nat.sqrt d + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨C3, hC3_pol.trans h4_pol, ?_, ?_⟩
  · intro G hG
    exact (hC3_deg G hG).trans (hbnd.1.trans (Nat.pow_le_pow_right hMpos h190))
  · exact hC3_sz.trans (hbnd.2.trans (Nat.pow_le_pow_right hMpos h600))

private theorem chasm_depth3_base_bound (N d s cs ks : Nat) (hs : s ≤ cs * (N + 2) ^ ks) :
    s + d + 2 ≤ (N + d + 2) ^ (ceilLog2 cs + ks + 2) := by
  set M := N + d + 2
  have hM2 : 2 ≤ M := by omega
  have hcs_pow : cs ≤ M ^ ceilLog2 cs :=
    (le_pow_ceilLog2 cs).trans (Nat.pow_le_pow_left hM2 _)
  have hN2_pow : (N + 2) ^ ks ≤ M ^ ks := Nat.pow_le_pow_left (by omega) ks
  have hMpos : 1 ≤ M ^ (ceilLog2 cs + ks) := Nat.one_le_pow _ _ (by omega)
  have hs_pow : s ≤ M ^ (ceilLog2 cs + ks) := by
    calc s ≤ cs * (N + 2) ^ ks := hs
      _ ≤ M ^ ceilLog2 cs * M ^ ks := Nat.mul_le_mul hcs_pow hN2_pow
      _ = M ^ (ceilLog2 cs + ks) := (Nat.pow_add _ _ _).symm
  have hdM : d + 2 ≤ M := by omega
  have hM_mul : M ≤ M ^ (ceilLog2 cs + ks) * M := Nat.le_mul_of_pos_left M hMpos
  have h2p : M ^ (ceilLog2 cs + ks + 2) = M ^ (ceilLog2 cs + ks) * M * M := by
    rw [pow_succ', pow_succ']; ring
  calc s + d + 2
      = s + (d + 2) := Nat.add_assoc _ _ _
    _ ≤ M ^ (ceilLog2 cs + ks) + M := Nat.add_le_add hs_pow hdM
    _ ≤ M ^ (ceilLog2 cs + ks) * M + M ^ (ceilLog2 cs + ks) * M :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) hM_mul
    _ = 2 * (M ^ (ceilLog2 cs + ks) * M) := (two_mul _).symm
    _ ≤ M * (M ^ (ceilLog2 cs + ks) * M) := Nat.mul_le_mul_right _ hM2
    _ = M ^ (ceilLog2 cs + ks + 2) := by rw [h2p]; ring

private theorem chasm_depth3_nat_bound (N d s cs ks mult : Nat) (hs : s ≤ cs * (N + 2) ^ ks) :
    (s + d + 2) ^ (mult * (Nat.sqrt d + 1)) ≤
      (N + d + 2) ^ (mult * (ceilLog2 cs + ks + 2) * (Nat.sqrt d + 1)) := by
  have hbase := chasm_depth3_base_bound N d s cs ks hs
  calc (s + d + 2) ^ (mult * (Nat.sqrt d + 1))
      ≤ ((N + d + 2) ^ (ceilLog2 cs + ks + 2)) ^ (mult * (Nat.sqrt d + 1)) :=
        Nat.pow_le_pow_left hbase _
    _ = (N + d + 2) ^ (mult * (ceilLog2 cs + ks + 2) * (Nat.sqrt d + 1)) := by
        rw [← Nat.pow_mul]; congr 1; ring

/-- **Conditional `VP ≠ VNP` via the GKKS General Depth-3 Chasm (`gkks_nonhomog_depth3_chasm_implies_vp_ne_vnp`):**
If `P ∈ InVNP ℚ` has `totalDegree ≤ d N` and every (possibly non-homogeneous) `Depth3SPS ℚ (P.numVars N)`
circuit computing `P` at index `N` requires gate count `> (N + d N + 2) ^ (c * (√(d N) + 1))`
for every constant `c`, then `¬ InVP ℚ P` and hence `VPNeVNP ℚ`. -/
theorem gkks_nonhomog_depth3_chasm_implies_vp_ne_vnp
    (P : PNP.IdealProofSystem.PolyFamily ℚ) (hVNP : PNP.IdealProofSystem.InVNP ℚ P)
    (d : Nat → Nat)
    (hdeg : ∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N)
    (hlb : ∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
      C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
      (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < C3.size) :
    ¬ PNP.IdealProofSystem.InVP ℚ P ∧ PNP.IdealProofSystem.VPNeVNP ℚ := by
  have hnot : ¬ PNP.IdealProofSystem.InVP ℚ P := by
    intro hVP
    obtain ⟨_, C, cs, ks, _, _, hsize, _, hcomp⟩ := hVP
    let c := 600 * (ceilLog2 cs + ks + 2)
    obtain ⟨N, hN⟩ := hlb c
    have hCs := sanitizeAlgCircuit_spec (C N)
    have hA := algCircuitToArithDAG_spec (sanitizeAlgCircuit (C N))
    have hP_eq : (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).toMvPoly =
        P.evalHom MvPolynomial.C N MvPolynomial.X :=
      hA.2.2.2.2.trans (hCs.2.2.trans
        ((PNP.IdealProofSystem.computesAt_iff_toMvPoly_eq P N (C N)).mp (hcomp N)))
    have hdegA : (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).toMvPoly.totalDegree ≤ d N :=
      hP_eq ▸ hdeg N
    obtain ⟨C3, hC3_pol, _, hC3_sz⟩ :=
      gkks_nonhomog_depth3_chasm_over_rat (algCircuitToArithDAG (sanitizeAlgCircuit (C N)))
        (hA.1 hCs.1) (d N) hdegA
    have hstrict := hN C3 (hC3_pol.trans hP_eq)
    have hAsz : (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).size ≤ cs * (N + 2) ^ ks := by
      rw [hA.2.1, hCs.2.1]
      exact hsize N
    have hfin := chasm_depth3_nat_bound N (d N)
      (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).size cs ks 600 hAsz
    exact absurd (lt_of_le_of_lt (hC3_sz.trans hfin) hstrict) (lt_irrefl _)
  exact ⟨hnot, P, hVNP, hnot⟩

/-- **Conditional `VP ≠ VNP` via the GKKS Depth-3 Chasm (`gkks_depth3_chasm_implies_vp_ne_vnp`):**
Specialization of `gkks_nonhomog_depth3_chasm_implies_vp_ne_vnp` to homogeneous polynomial
families `P ∈ InVNP ℚ` of degree `d N`. -/
theorem gkks_depth3_chasm_implies_vp_ne_vnp
    (P : PNP.IdealProofSystem.PolyFamily ℚ) (hVNP : PNP.IdealProofSystem.InVNP ℚ P)
    (d : Nat → Nat)
    (hhom : ∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).IsHomogeneous (d N))
    (hlb : ∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
      C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
      (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < C3.size) :
    ¬ PNP.IdealProofSystem.InVP ℚ P ∧ PNP.IdealProofSystem.VPNeVNP ℚ :=
  gkks_nonhomog_depth3_chasm_implies_vp_ne_vnp P hVNP d
    (fun N => (hhom N).totalDegree_le) hlb

private lemma gkks_wireSize_pow_core (M r K C3_sz D_sz n : Nat) (hM2 : 2 ≤ M)
    (hr1 : 1 ≤ r) (hK2 : 2 ≤ K) (hC3 : C3_sz ≤ M ^ (600 * K * r))
    (hD : D_sz ≤ M ^ (190 * K * r)) (hn : n + 1 ≤ M ^ K) :
    1 + C3_sz * (2 + D_sz * (n + 1)) ≤ M ^ (800 * K * r) := by
  have hMpos : 1 ≤ M := by omega
  have hmul_2D : 2 + D_sz * (n + 1) ≤ M ^ (192 * K * r) := by
    let P := M ^ (190 * K * r) * M ^ K
    have hpos1 : 1 ≤ P :=
      Nat.mul_pos (Nat.one_le_pow _ _ hMpos) (Nat.one_le_pow _ _ hMpos)
    have h3M : 3 ≤ M ^ 2 := by
      have h22 : (2 : Nat) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hM2 2
      norm_num at h22; omega
    have hKr : 2 ≤ K * r := by
      calc 2 = 2 * 1 := (mul_one 2).symm
        _ ≤ K * r := Nat.mul_le_mul hK2 hr1
    have hkle : K ≤ K * r := Nat.le_mul_of_pos_right K hr1
    have hexp : 190 * K * r + K + 2 ≤ 192 * K * r := by
      calc 190 * K * r + K + 2
          ≤ 190 * (K * r) + K * r + K * r := by rw [mul_assoc 190 K r]; omega
        _ = 192 * K * r := by ring
    have hmul_le : 2 + D_sz * (n + 1) ≤ 3 * P := by
      have hdn : D_sz * (n + 1) ≤ P := Nat.mul_le_mul hD hn
      omega
    have hP_eq : M ^ 2 * P = M ^ (190 * K * r + K + 2) := by
      dsimp only [P]
      rw [← pow_add, mul_comm (M ^ 2), ← pow_add]
    calc 2 + D_sz * (n + 1)
        ≤ 3 * P := hmul_le
      _ ≤ M ^ 2 * P := Nat.mul_le_mul_right P h3M
      _ = M ^ (190 * K * r + K + 2) := hP_eq
      _ ≤ M ^ (192 * K * r) := Nat.pow_le_pow_right hMpos hexp
  have h1pow : 1 ≤ M ^ (792 * K * r) := Nat.one_le_pow _ _ hMpos
  have hK1 : 1 ≤ K := by omega
  have hKr1 : 1 ≤ K * r := Nat.mul_pos hK1 hr1
  have hexp_fin : 792 * K * r + 1 ≤ 800 * K * r := by
    calc 792 * K * r + 1
        ≤ 792 * (K * r) + 8 * (K * r) := by rw [mul_assoc 792 K r]; omega
      _ = 800 * K * r := by ring
  have hpow_792 : M ^ (600 * K * r) * M ^ (192 * K * r) = M ^ (792 * K * r) := by
    rw [← pow_add]
    congr 1; ring
  have hsum_1 : 1 + M ^ (792 * K * r) ≤ 2 * M ^ (792 * K * r) := by
    rw [two_mul]; exact Nat.add_le_add_right h1pow _
  calc 1 + C3_sz * (2 + D_sz * (n + 1))
      ≤ 1 + M ^ (600 * K * r) * M ^ (192 * K * r) :=
        Nat.add_le_add_left (Nat.mul_le_mul hC3 hmul_2D) 1
    _ = 1 + M ^ (792 * K * r) := by rw [hpow_792]
    _ ≤ 2 * M ^ (792 * K * r) := hsum_1
    _ ≤ M * M ^ (792 * K * r) := Nat.mul_le_mul_right _ hM2
    _ = M ^ (792 * K * r + 1) := (pow_succ' M _).symm
    _ ≤ M ^ (800 * K * r) := Nat.pow_le_pow_right hMpos hexp_fin

private lemma gkks_wireSize_nat_bound (N d A_sz n C3_sz cs ks cv kv : Nat)
    (hAsz : A_sz ≤ cs * (N + 2) ^ ks) (hnv : n ≤ cv * (N + 2) ^ kv)
    (hC3 : C3_sz ≤ (A_sz + d + 2) ^ (600 * (Nat.sqrt d + 1))) :
    1 + C3_sz * (2 + (A_sz + d + 2) ^ (190 * (Nat.sqrt d + 1)) * (n + 1)) ≤
      (N + d + 2) ^ (800 * (ceilLog2 cs + ks + ceilLog2 cv + kv + 4) * (Nat.sqrt d + 1)) := by
  let M : Nat := N + d + 2
  let r : Nat := Nat.sqrt d + 1
  let K : Nat := ceilLog2 cs + ks + ceilLog2 cv + kv + 4
  have hM2 : 2 ≤ M := by dsimp [M]; omega
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have hK2 : 2 ≤ K := by dsimp [K]; omega
  have hbaseA : A_sz + d + 2 ≤ M ^ K :=
    (chasm_depth3_base_bound N d A_sz cs ks hAsz).trans
      (Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega))
  have hn_K : n + 1 ≤ M ^ K := by
    have h1 := chasm_depth3_base_bound N d n cv kv hnv
    calc n + 1 ≤ n + d + 2 := by omega
      _ ≤ M ^ (ceilLog2 cv + kv + 2) := h1
      _ ≤ M ^ K := Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
  have hC3_K : C3_sz ≤ M ^ (600 * K * r) := by
    calc C3_sz ≤ (A_sz + d + 2) ^ (600 * r) := hC3
      _ ≤ (M ^ K) ^ (600 * r) := Nat.pow_le_pow_left hbaseA _
      _ = M ^ (600 * K * r) := by rw [← pow_mul]; congr 1; ring
  have hD_K : (A_sz + d + 2) ^ (190 * r) ≤ M ^ (190 * K * r) := by
    calc (A_sz + d + 2) ^ (190 * r) ≤ (M ^ K) ^ (190 * r) := Nat.pow_le_pow_left hbaseA _
      _ = M ^ (190 * K * r) := by rw [← pow_mul]; congr 1; ring
  exact gkks_wireSize_pow_core M r K C3_sz ((A_sz + d + 2) ^ (190 * r)) n
    hM2 hr1 hK2 hC3_K hD_K hn_K

/-- **Conditional `VP ≠ VNP` via Depth-3 Wire-Size Lower Bounds (`gkks_wireSize_chasm_implies_vp_ne_vnp`):**
Wire-size version using `depth3WireSize C3`: any `> (N + d N + 2) ^ (c * (√(d N) + 1))`
lower bound for `depth3WireSize C3` over `ℚ` also implies `¬ InVP ℚ P ∧ VPNeVNP ℚ`. -/
theorem gkks_wireSize_chasm_implies_vp_ne_vnp
    (P : PNP.IdealProofSystem.PolyFamily ℚ) (hVNP : PNP.IdealProofSystem.InVNP ℚ P)
    (d : Nat → Nat)
    (hdeg : ∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).totalDegree ≤ d N)
    (hlb : ∀ c : Nat, ∃ N : Nat, ∀ C3 : Depth3SPS ℚ (P.numVars N),
      C3.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
      (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < depth3WireSize C3) :
    ¬ PNP.IdealProofSystem.InVP ℚ P ∧ PNP.IdealProofSystem.VPNeVNP ℚ := by
  have hnot : ¬ PNP.IdealProofSystem.InVP ℚ P := by
    intro hVP
    obtain ⟨⟨cv, kv, hVars⟩, C, cs, ks, _, _, hsize, _, hcomp⟩ := hVP
    let exp_mult := 800 * (ceilLog2 cs + ks + ceilLog2 cv + kv + 4)
    obtain ⟨N, hN⟩ := hlb exp_mult
    have hCs := sanitizeAlgCircuit_spec (C N)
    have hA := algCircuitToArithDAG_spec (sanitizeAlgCircuit (C N))
    have hP_eq : (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).toMvPoly =
        P.evalHom MvPolynomial.C N MvPolynomial.X :=
      hA.2.2.2.2.trans (hCs.2.2.trans
        ((PNP.IdealProofSystem.computesAt_iff_toMvPoly_eq P N (C N)).mp (hcomp N)))
    have hdegA : (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).toMvPoly.totalDegree ≤ d N :=
      hP_eq ▸ hdeg N
    obtain ⟨C3, hC3_pol, hC3_deg, hC3_sz⟩ :=
      gkks_nonhomog_depth3_chasm_over_rat (algCircuitToArithDAG (sanitizeAlgCircuit (C N)))
        (hA.1 hCs.1) (d N) hdegA
    have hwire := depth3WireSize_le_of_bound C3 hC3_deg
    have hAsz : (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).size ≤ cs * (N + 2) ^ ks := by
      rw [hA.2.1, hCs.2.1]
      exact hsize N
    have hwire_K : depth3WireSize C3 ≤
        (N + d N + 2) ^ (exp_mult * (Nat.sqrt (d N) + 1)) :=
      hwire.trans (gkks_wireSize_nat_bound N (d N)
        (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).size (P.numVars N)
        C3.size cs ks cv kv hAsz (hVars N) hC3_sz)
    have hstrict := hN C3 (hC3_pol.trans hP_eq)
    exact absurd (lt_of_le_of_lt hwire_K hstrict) (lt_irrefl _)
  exact ⟨hnot, P, hVNP, hnot⟩

end PNP.GKKSFischerDepth3Chasm





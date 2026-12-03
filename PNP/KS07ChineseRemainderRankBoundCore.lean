/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS07Depth3CircuitCRTCore
import Mathlib.Data.List.Prime
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank Bounds and the Top-Gate Reduction for `ΣΠΣ(k)` Zero Identities (Kayal–Saxena 2007)

This module develops the structural side of depth-3 identity testing in the style of Neeraj Kayal
and Nitin Saxena, *Polynomial Identity Testing for Depth 3 Circuits*, Computational Complexity
16(2):115–138, 2007, on top of the circuit model of `PNP.KS07Depth3CircuitCRTCore`.

1. **Units and constant forms (`Section 1`):** a gate whose polynomial is a unit has only
   constant forms (`MulGate.coeffs_eq_zero_of_isUnit`), because every form with a nonzero linear
   part is irreducible.
2. **Small fan-in (`Section 2`):** a simple zero identity needs at least two gates
   (`simple_zero_two_le`), and a simple `ΣΠΣ(2)` zero identity has rank zero
   (`ks07_rank_two_simple_zero`): from `T₁ = -T₂` the gate `T₁` divides every gate, so it is a
   unit, by unique factorization in `F[x₁, …, xₙ]`.
3. **Reduction modulo a form (`Sections 6–8`):** the substitution `elimHom ℓ t` solves `ℓ = 0`
   for one variable; its kernel is `(ℓ)` (`dvd_iff_elimHom_eq_zero`), and it sends each form `m`
   to `m - (mₜ/ℓₜ) ℓ` (`elimHom_form`). Unique factorization then matches the forms of two gates
   modulo a form of the third (`match_forms`, `exists_match`).
4. **Logarithmic rank for `k = 3` (`Sections 9–11`):** every simple minimal `ΣΠΣ(3, d)` zero
   identity satisfies `2 ^ rank(C) ≤ 8 d³` (`ks07_rank_three_log`), i.e.
   `rank(C) ≤ 3 ⌊log₂ d⌋ + 5` (`ks07_rank_three_log_closed`), over every field. A subspace grows
   one pivot at a time; reducing modulo the pivot matches the other two gates, which at least
   doubles the potential `(a + b)(b + c)(c + a)` of the counts of pairwise non-proportional forms
   inside the subspace, while the potential never exceeds `8 d³`.
5. **The rank bound for every `k` (`Section 12`):** `ks07_simple_minimal_rank_bound` gives
   `rank(C) ≤ ks07RankBound k d`: `0` for `k ≤ 2`, `O(log d)` for `k = 3`, and the elementary
   count `k · d` for `k ≥ 4`. All bounds are independent of `n` and hold over every field. The
   `2^{O(k²)} (log d)^{k-2}`-type bounds for `k ≥ 4` (Dvir–Shpilka and later work) are **not**
   formalized here.
6. **Necessity of both hypotheses (`Section 4`):** without simplicity
   (`ks07_minimal_not_simple_rank`, `k = 2`) or without minimality
   (`ks07_simple_not_minimal_rank`, `k = 4`) there are zero identities of degree `d = n` and rank
   `n`. For fixed `k` their rank grows linearly in `d` (and with `n`), which rules out any bound
   sublinear in `d` and, for `k = 2`, contrasts with the exact bound `0` for simple circuits.
7. **Top-gate reduction (`Section 5`):** when `T₁ = c · ∏ⱼ ℓⱼ^{eⱼ}` has maximal degree and does
   not vanish at a point `a`, `C ≡ 0` iff `T₂ + ⋯ + Tₖ ≡ 0 (mod ℓⱼ^{eⱼ})` for every `j` and
   `C(a) = 0` (`ks07_zero_iff_local_and_point`). This is the Chinese-remaindering step through
   which Kayal and Saxena reduce identity testing to the local rings `F[x]/(ℓⱼ^{eⱼ})`.
-/

namespace PNP.KS07Depth3

open MvPolynomial

/-! ## Section 1: Units and Constant Forms -/

/-- If the polynomial of a form is a unit, its linear part vanishes. -/
theorem LinForm.coeffs_eq_zero_of_isUnit {F : Type} [Field F] {n : Nat} (ℓ : LinForm F n)
    (h : IsUnit ℓ.toPoly) : ℓ.coeffs = 0 := by
  funext i
  by_contra hi
  exact (ℓ.irreducible_toPoly i hi).not_isUnit h

/-- If the polynomial of a gate is a unit, all of its forms have zero linear part. -/
theorem MulGate.coeffs_eq_zero_of_isUnit {F : Type} [Field F] {n : Nat} (g : MulGate F n)
    (h : IsUnit g.toPoly) : ∀ ℓ ∈ g.forms, ℓ.coeffs = 0 := by
  intro ℓ hℓ
  have hprod : IsUnit (g.forms.map LinForm.toPoly).prod := by
    unfold MulGate.toPoly at h
    exact isUnit_of_mul_isUnit_right h
  exact ℓ.coeffs_eq_zero_of_isUnit
    (List.prod_isUnit_iff.mp hprod _ (List.mem_map_of_mem hℓ))

namespace Depth3Circuit

variable {F : Type} {n k : Nat}

/-- A circuit all of whose gates are units has rank zero. -/
theorem rank_eq_zero_of_isUnit [Field F] (C : Depth3Circuit F n k)
    (h : ∀ i, IsUnit (C i).toPoly) : C.rank = 0 :=
  C.rank_eq_zero_of_coeffs_zero fun i => (C i).coeffs_eq_zero_of_isUnit (h i)

/-! ## Section 2: Small Fan-In -/

/-- A simple circuit computing zero has at least two gates. -/
theorem simple_zero_two_le [Field F] (C : Depth3Circuit F n k) (hS : C.IsSimple)
    (hZ : C.evalPoly = 0) : 2 ≤ k := by
  by_contra hk
  have hk1 : k ≤ 1 := by omega
  have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.mpr hk1
  obtain ⟨i, hi⟩ := hS.exists_ne_zero
  apply hi
  rw [← hZ, evalPoly, Fintype.sum_subsingleton _ i]

/-- **The case `k = 2`:** a simple `ΣΠΣ(2)` zero identity `T₁ + T₂ ≡ 0` has rank zero. Both gates
are units: `T₁` divides `T₁` and `T₂ = -T₁`, so simplicity forces `T₁` (hence `T₂`) to be a unit. -/
theorem ks07_rank_two_simple_zero [Field F] (C : Depth3Circuit F n 2) (hS : C.IsSimple)
    (hZ : C.evalPoly = 0) : C.rank = 0 := by
  have hsum : (C 0).toPoly + (C 1).toPoly = 0 := by
    rw [← hZ, evalPoly, Fin.sum_univ_two]
  have h1 : (C 1).toPoly = -(C 0).toPoly := eq_neg_of_add_eq_zero_right hsum
  have hu0 : IsUnit (C 0).toPoly := hS _ fun i => by
    fin_cases i
    · exact dvd_refl _
    · simp [h1]
  apply rank_eq_zero_of_isUnit
  intro i
  fin_cases i
  · exact hu0
  · simpa [h1] using hu0.neg

/-- The `k = 2` case under the hypotheses of the general theorem (simple and minimal). -/
theorem ks07_rank_two [Field F] (C : Depth3Circuit F n 2) (hS : C.IsSimple) (hM : C.IsMinimal) :
    C.rank = 0 :=
  ks07_rank_two_simple_zero C hS hM.1

/-! ## Section 4: Both Hypotheses Are Necessary -/

/-- The coordinate form `xᵢ`. -/
def coordForm (F : Type) [Zero F] [One F] (n : Nat) (i : Fin n) : LinForm F n :=
  ⟨Pi.single i 1, 0⟩

/-- The list of all coordinate forms `x₁, …, xₙ`. -/
def coordForms (F : Type) [Zero F] [One F] (n : Nat) : List (LinForm F n) :=
  List.ofFn (coordForm F n)

/-- A circuit whose linear parts contain every standard basis vector has rank exactly `n`. -/
theorem rank_eq_of_basis_mem [Field F] (C : Depth3Circuit F n k)
    (h : ∀ i : Fin n, (Pi.single i 1 : Fin n → F) ∈ C.linearParts) : C.rank = n := by
  have htop : Submodule.span F (C.linearParts : Set (Fin n → F)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun F (Fin n)).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    simpa using h i
  unfold rank Set.finrank
  rw [htop, finrank_top, Module.finrank_fin_fun]

/-- A gate whose forms are all the coordinate forms. -/
def coordGate (F : Type) [Zero F] [One F] (n : Nat) (c : F) : MulGate F n :=
  ⟨c, coordForms F n⟩

/-- The polynomial of `coordGate` is `c · x₁ ⋯ xₙ`, which is nonzero for `c ≠ 0`. -/
theorem coordGate_toPoly_ne_zero [Field F] (c : F) (hc : c ≠ 0) :
    (coordGate F n c).toPoly ≠ 0 := by
  unfold coordGate MulGate.toPoly
  refine mul_ne_zero (by simpa using hc) ?_
  refine List.prod_ne_zero fun hmem => ?_
  obtain ⟨ℓ, hℓ, hz⟩ := List.mem_map.mp hmem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hℓ
  exact LinForm.toPoly_ne_zero (coordForm F n i) i (by simp [coordForm]) hz

/-- Every standard basis vector is the linear part of a form of `coordGate`. -/
theorem single_mem_coordGate (c : F) [Zero F] [One F] (i : Fin n) :
    ∃ ℓ ∈ (coordGate F n c).forms, ℓ.coeffs = Pi.single i 1 :=
  ⟨coordForm F n i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩

/-- A minimal but non-simple `ΣΠΣ(2)` zero identity: `x₁ ⋯ xₙ - x₁ ⋯ xₙ`. -/
def minimalNotSimple (F : Type) [Field F] (n : Nat) : Depth3Circuit F n 2 :=
  ![coordGate F n 1, coordGate F n (-1)]

/-- `minimalNotSimple` is a minimal zero identity of rank `n` (so it is not simple when
`n ≥ 1`, by `ks07_rank_two`). -/
theorem ks07_minimal_not_simple_rank [Field F] :
    (minimalNotSimple F n).IsMinimal ∧ (minimalNotSimple F n).rank = n := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [evalPoly, minimalNotSimple, coordGate, MulGate.toPoly]
  · intro S hne hS
    have hcard : S.card = 1 := by
      have h1 := Finset.card_pos.mpr hne
      have h2 : S.card < 2 := by
        simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS)
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [subSum, Finset.sum_singleton]
    fin_cases i
    · exact coordGate_toPoly_ne_zero 1 one_ne_zero
    · exact coordGate_toPoly_ne_zero (-1) (neg_ne_zero.mpr one_ne_zero)
  · apply rank_eq_of_basis_mem
    intro i
    rw [mem_linearParts]
    exact ⟨0, single_mem_coordGate 1 i⟩

/-- A simple but non-minimal `ΣΠΣ(4)` zero identity: `x₁ ⋯ xₙ - x₁ ⋯ xₙ + 1 - 1`. -/
def simpleNotMinimal (F : Type) [Field F] (n : Nat) : Depth3Circuit F n 4 :=
  ![coordGate F n 1, coordGate F n (-1), ⟨1, []⟩, ⟨-1, []⟩]

/-- `simpleNotMinimal` is a simple zero identity of rank `n` that is not minimal. -/
theorem ks07_simple_not_minimal_rank [Field F] :
    (simpleNotMinimal F n).IsSimple ∧ (simpleNotMinimal F n).evalPoly = 0 ∧
      ¬ (simpleNotMinimal F n).IsMinimal ∧ (simpleNotMinimal F n).rank = n := by
  have hZ : (simpleNotMinimal F n).evalPoly = 0 := by
    simp [evalPoly, simpleNotMinimal, coordGate, MulGate.toPoly, Fin.sum_univ_four]
  refine ⟨?_, hZ, ?_, ?_⟩
  · intro p hp
    have h2 := hp 2
    simp only [simpleNotMinimal, MulGate.toPoly] at h2
    simp at h2
    exact isUnit_of_dvd_one h2
  · rintro ⟨-, hmin⟩
    apply hmin {0, 1} (by simp) (by decide)
    simp [subSum, simpleNotMinimal, coordGate, MulGate.toPoly]
  · apply rank_eq_of_basis_mem
    intro i
    rw [mem_linearParts]
    exact ⟨0, single_mem_coordGate 1 i⟩

/-! ## Section 5: The Top-Gate Reduction to Local Rings -/

/-- If `T ≠ 0`, `T ∣ S`, and `deg S ≤ deg T`, then `S` is a scalar multiple of `T`. -/
theorem eq_C_mul_of_dvd_of_totalDegree_le [Field F] {T S : MvPolynomial (Fin n) F} (hT : T ≠ 0)
    (hdvd : T ∣ S) (hdeg : S.totalDegree ≤ T.totalDegree) : ∃ c : F, S = MvPolynomial.C c * T := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : q.totalDegree = 0 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [totalDegree_mul_of_isDomain hT hq0] at hdeg
      omega
  rw [totalDegree_eq_zero_iff_eq_C] at hq
  exact ⟨q.coeff 0, by rw [mul_comm, ← hq]⟩

/-- **Top-gate reduction (Kayal–Saxena):** let `T₁ = c · ∏ⱼ ℓⱼ^{eⱼ}` with `c ≠ 0` and pairwise
relatively prime `ℓⱼ`, let `T₁` have degree at least that of `S = T₂ + ⋯ + Tₖ`, and let `a` be a
point with `T₁(a) ≠ 0`. Then `C ≡ 0` iff `S ≡ 0 (mod ℓⱼ^{eⱼ})` for every `j` and `C(a) = 0`. -/
theorem ks07_zero_iff_local_and_point [Field F] (C : Depth3Circuit F n (k + 1)) {m : Nat}
    (q : Fin m → LinForm F n) (e : Fin m → Nat) (c : F) (hc : c ≠ 0)
    (hT : (C 0).toPoly = MvPolynomial.C c * ∏ j, (q j).toPoly ^ e j)
    (hrel : Pairwise fun j j' => IsRelPrime (q j).toPoly (q j').toPoly)
    (hdeg : (∑ i : Fin k, (C i.succ).toPoly).totalDegree ≤ (C 0).toPoly.totalDegree)
    (a : Fin n → F) (ha : eval a (C 0).toPoly ≠ 0) :
    C.evalPoly = 0 ↔ (∀ j, (q j).toPoly ^ e j ∣ ∑ i : Fin k, (C i.succ).toPoly) ∧ C.evalAt a = 0 := by
  have hcrt := ks07_crt_zero_iff C q e c hc hT hrel
  constructor
  · intro hZ
    refine ⟨hcrt.mp (by rw [hZ]; exact dvd_zero _), ?_⟩
    rw [← eval_evalPoly, hZ, map_zero]
  · rintro ⟨hloc, hpt⟩
    have hT0 : (C 0).toPoly ≠ 0 := fun h => ha (by rw [h, map_zero])
    have hdvd : (C 0).toPoly ∣ ∑ i : Fin k, (C i.succ).toPoly := by
      have := hcrt.mpr hloc
      rwa [evalPoly, Fin.sum_univ_succ, dvd_add_right (dvd_refl _)] at this
    obtain ⟨c', hc'⟩ := eq_C_mul_of_dvd_of_totalDegree_le hT0 hdvd hdeg
    have hpoly : C.evalPoly = MvPolynomial.C (1 + c') * (C 0).toPoly := by
      rw [evalPoly, Fin.sum_univ_succ, hc', map_add, map_one, add_mul, one_mul]
    rw [← eval_evalPoly, hpoly, map_mul, eval_C] at hpt
    have h1 : 1 + c' = 0 := (mul_eq_zero.mp hpt).resolve_right ha
    rw [hpoly, h1, map_zero, zero_mul]

/-! ## Section 6: Eliminating a Linear Form (Reduction Modulo `ℓ`) -/

/-- The form `m - (mₚ / ℓₚ) · ℓ`: the image of `m` after solving `ℓ = 0` for the variable `xₚ`. -/
def reduceForm (ℓ : LinForm F n) (p : Fin n) (m : LinForm F n) [Field F] : LinForm F n :=
  ⟨fun i => m.coeffs i - m.coeffs p * (ℓ.coeffs p)⁻¹ * ℓ.coeffs i,
    m.const - m.coeffs p * (ℓ.coeffs p)⁻¹ * ℓ.const⟩

/-- The substitution `xₚ ↦ xₚ - ℓ / ℓₚ`, which maps `ℓ` to zero and fixes every other variable;
its kernel is the ideal `(ℓ)`, so it realizes reduction modulo `ℓ` inside `F[x₁, …, xₙ]`. -/
noncomputable def elimHom [Field F] (ℓ : LinForm F n) (p : Fin n) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  aeval fun i => X i - if i = p then MvPolynomial.C (ℓ.coeffs p)⁻¹ * ℓ.toPoly else 0

/-- The polynomial of `reduceForm` is `m - (mₚ / ℓₚ) · ℓ`. -/
theorem reduceForm_toPoly [Field F] (ℓ : LinForm F n) (p : Fin n) (m : LinForm F n) :
    (reduceForm ℓ p m).toPoly =
      m.toPoly - MvPolynomial.C (m.coeffs p * (ℓ.coeffs p)⁻¹) * ℓ.toPoly := by
  simp only [reduceForm, LinForm.toPoly, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib,
    mul_add, Finset.mul_sum, mul_assoc]
  ring

/-- `elimHom` maps every form `m` to the polynomial of `reduceForm ℓ p m`. -/
theorem elimHom_form [Field F] (ℓ : LinForm F n) (p : Fin n) (m : LinForm F n) :
    elimHom ℓ p m.toPoly = (reduceForm ℓ p m).toPoly := by
  rw [reduceForm_toPoly]
  simp only [elimHom, LinForm.toPoly, map_add, map_sum, map_mul, aeval_C, aeval_X,
    algebraMap_eq, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, map_mul]
  ring

/-- `elimHom ℓ p` maps `ℓ` to zero. -/
theorem elimHom_self [Field F] (ℓ : LinForm F n) (p : Fin n) (hp : ℓ.coeffs p ≠ 0) :
    elimHom ℓ p ℓ.toPoly = 0 := by
  rw [elimHom_form, reduceForm_toPoly, mul_inv_cancel₀ hp, map_one, one_mul, sub_self]

/-- Every polynomial differs from its image under `elimHom ℓ p` by a multiple of `ℓ`. -/
theorem dvd_sub_elimHom [Field F] (ℓ : LinForm F n) (p : Fin n) (P : MvPolynomial (Fin n) F) :
    ℓ.toPoly ∣ P - elimHom ℓ p P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [elimHom]
  | add P Q hP hQ =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P i hP =>
    have hX : ℓ.toPoly ∣ X i - elimHom ℓ p (X i) := by
      simp only [elimHom, aeval_X, sub_sub_cancel]
      split_ifs
      · exact dvd_mul_left _ _
      · exact dvd_zero _
    have : P * X i - elimHom ℓ p (P * X i) =
        (P - elimHom ℓ p P) * X i + elimHom ℓ p P * (X i - elimHom ℓ p (X i)) := by
      rw [map_mul]
      ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left hP _) (dvd_mul_of_dvd_right hX _)

/-- **Reduction modulo `ℓ`:** `ℓ ∣ P` iff `elimHom ℓ p P = 0`. -/
theorem dvd_iff_elimHom_eq_zero [Field F] (ℓ : LinForm F n) (p : Fin n) (hp : ℓ.coeffs p ≠ 0)
    (P : MvPolynomial (Fin n) F) : ℓ.toPoly ∣ P ↔ elimHom ℓ p P = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul, elimHom_self ℓ p hp, zero_mul]
  · intro h
    have := dvd_sub_elimHom ℓ p P
    rwa [h, sub_zero] at this

/-- The image of a gate under `elimHom` is the gate built from the reduced forms. -/
theorem elimHom_gate [Field F] (ℓ : LinForm F n) (p : Fin n) (g : MulGate F n) :
    elimHom ℓ p g.toPoly =
      MvPolynomial.C g.coeff * (g.forms.map fun m => (reduceForm ℓ p m).toPoly).prod := by
  simp only [MulGate.toPoly, map_mul, elimHom, aeval_C, algebraMap_eq, map_list_prod,
    List.map_map]
  congr 2
  apply List.map_congr_left
  intro m _
  exact elimHom_form ℓ p m

/-! ## Section 7: The Matching Step and a Rank Bound for `k = 3` -/

/-- The set of linear parts of the forms of a gate. -/
def gateLin (g : MulGate F n) : Set (Fin n → F) :=
  {v | ∃ m ∈ g.forms, m.coeffs = v}

/-- **Matching step (Chinese remaindering modulo one form):** let `A + T_B + T_D = 0` where `ℓ`
divides `A`, `ℓ` has a nonzero linear part, and `A, T_B, T_D` have no common non-unit divisor.
Reducing modulo `ℓ` gives `T_B ≡ -T_D`, and unique factorization matches every form of `T_B`
with a form of `T_D` up to a multiple of `ℓ`. Hence every linear part of `T_B` lies in the span
of the linear part of `ℓ` and the linear parts of `T_D`. -/
theorem match_forms [Field F] (ℓ : LinForm F n) (p : Fin n) (hp : ℓ.coeffs p ≠ 0)
    (A : MvPolynomial (Fin n) F) (gB gD : MulGate F n)
    (hsum : A + gB.toPoly + gD.toPoly = 0) (hA : ℓ.toPoly ∣ A)
    (hsimp : ∀ q, q ∣ A → q ∣ gB.toPoly → q ∣ gD.toPoly → IsUnit q) :
    ∀ m ∈ gB.forms, m.coeffs ∈ Submodule.span F (insert ℓ.coeffs (gateLin gD)) := by
  classical
  set φ := elimHom ℓ p
  have hφA : φ A = 0 := (dvd_iff_elimHom_eq_zero ℓ p hp A).mp hA
  have hBD : φ gB.toPoly = -φ gD.toPoly := by
    have := congrArg φ hsum
    rw [map_add, map_add, hφA, zero_add, map_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have hBne : φ gB.toPoly ≠ 0 := by
    intro h0
    have hD0 : φ gD.toPoly = 0 := by rw [← neg_eq_zero, ← hBD, h0]
    have hu := hsimp ℓ.toPoly hA ((dvd_iff_elimHom_eq_zero ℓ p hp _).mpr h0)
      ((dvd_iff_elimHom_eq_zero ℓ p hp _).mpr hD0)
    exact (ℓ.irreducible_toPoly p hp).not_isUnit hu
  have hDne : φ gD.toPoly ≠ 0 := fun h0 => hBne (by rw [hBD, h0, neg_zero])
  intro m hm
  set μ := m.coeffs p * (ℓ.coeffs p)⁻¹
  by_cases hconst : ∀ i, (reduceForm ℓ p m).coeffs i = 0
  · -- the reduced form is constant: `m` is a multiple of `ℓ` up to a constant
    have heq : m.coeffs = μ • ℓ.coeffs := by
      funext i
      have := hconst i
      simp only [reduceForm, sub_eq_zero] at this
      simpa [Pi.smul_apply, smul_eq_mul] using this
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  · push Not at hconst
    obtain ⟨i, hi⟩ := hconst
    set R := (reduceForm ℓ p m).toPoly with hRdef
    have hRirr : Irreducible R := (reduceForm ℓ p m).irreducible_toPoly i hi
    have hRprime : Prime R := UniqueFactorizationMonoid.irreducible_iff_prime.mp hRirr
    have hRB : R ∣ φ gB.toPoly := by
      rw [elimHom_gate]
      exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem hm)) _
    have hRD : R ∣ φ gD.toPoly := by
      rw [← dvd_neg, ← hBD]
      exact hRB
    rw [elimHom_gate] at hRD hDne
    have hcD : gD.coeff ≠ 0 := by
      rintro h0
      exact hDne (by rw [h0, map_zero, zero_mul])
    rcases hRprime.dvd_or_dvd hRD with hC | hprod
    · exact absurd (isUnit_of_dvd_unit hC ((Ne.isUnit hcD).map MvPolynomial.C)) hRirr.not_isUnit
    obtain ⟨x, hx, hRx⟩ := (hRprime.dvd_prod_iff).mp hprod
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hx
    have hxne : (reduceForm ℓ p m').toPoly ≠ 0 := by
      intro h0
      apply hDne
      have hmem : (0 : MvPolynomial (Fin n) F) ∈ gD.forms.map fun m => (reduceForm ℓ p m).toPoly :=
        h0 ▸ List.mem_map_of_mem hm'
      rw [List.prod_eq_zero hmem, mul_zero]
    have hRne : R ≠ 0 := hRirr.ne_zero
    have hdeg : (reduceForm ℓ p m').toPoly.totalDegree ≤ R.totalDegree := by
      rw [LinForm.totalDegree_toPoly_eq_one _ i hi]
      exact LinForm.totalDegree_toPoly_le _
    obtain ⟨u, hu⟩ := eq_C_mul_of_dvd_of_totalDegree_le hRne hRx hdeg
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hxne (by rw [hu, map_zero, zero_mul])
    have hcoef : ∀ j, (reduceForm ℓ p m').coeffs j = u * (reduceForm ℓ p m).coeffs j := by
      intro j
      have := congrArg (fun P => P.coeff (Finsupp.single j 1)) hu
      rw [hRdef] at this
      simpa only [LinForm.coeff_single_toPoly, coeff_C_mul] using this
    set μ' := m'.coeffs p * (ℓ.coeffs p)⁻¹
    have heq : m.coeffs = u⁻¹ • m'.coeffs + (μ - u⁻¹ * μ') • ℓ.coeffs := by
      funext j
      have h := hcoef j
      simp only [reduceForm] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h' : m'.coeffs j - μ' * ℓ.coeffs j = u * (m.coeffs j - μ * ℓ.coeffs j) := h
      have h'' : u⁻¹ * (m'.coeffs j - μ' * ℓ.coeffs j) = m.coeffs j - μ * ℓ.coeffs j := by
        rw [h', ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      linear_combination (-1 : F) * h''
    rw [heq]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    exact Set.mem_insert_of_mem _ ⟨m', hm', rfl⟩


/-! ## Section 8: Proportional Forms and the Reduction Map -/

/-- Associated polynomials over a field differ by a nonzero scalar factor. -/
theorem exists_C_of_associated [Field F] {P Q : MvPolynomial (Fin n) F} (h : Associated P Q) :
    ∃ u : F, u ≠ 0 ∧ Q = MvPolynomial.C u * P := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨r, hr, hvr⟩ := (isUnit_iff_eq_C_of_isReduced (P := (v : MvPolynomial (Fin n) F))).mp
    v.isUnit
  exact ⟨r, hr.ne_zero, by rw [← hv, hvr, mul_comm]⟩

/-- The constant coefficient of the polynomial of a form is its constant term. -/
theorem LinForm.coeff_zero_toPoly [CommSemiring F] (ℓ : LinForm F n) :
    ℓ.toPoly.coeff 0 = ℓ.const := by
  classical
  have h : ∀ i : Fin n, Finsupp.single i 1 ≠ (0 : Fin n →₀ ℕ) := fun i =>
    Finsupp.single_ne_zero.mpr one_ne_zero
  simp [LinForm.toPoly, coeff_X, coeff_C, h]

/-- Associated forms are proportional: `Q = u · P` coefficientwise for some `u ≠ 0`. -/
theorem forms_proportional [Field F] {P Q : LinForm F n} (h : Associated P.toPoly Q.toPoly) :
    ∃ u : F, u ≠ 0 ∧ Q.coeffs = u • P.coeffs ∧ Q.const = u * P.const := by
  obtain ⟨u, hu, hQ⟩ := exists_C_of_associated h
  refine ⟨u, hu, ?_, ?_⟩
  · funext i
    have := congrArg (fun R => R.coeff (Finsupp.single i 1)) hQ
    simpa only [LinForm.coeff_single_toPoly, coeff_C_mul, Pi.smul_apply, smul_eq_mul] using this
  · have := congrArg (fun R => R.coeff 0) hQ
    simpa only [LinForm.coeff_zero_toPoly, coeff_C_mul] using this

/-- Proportional forms are associated. -/
theorem associated_of_proportional [Field F] {P Q : LinForm F n} (u : F) (hu : u ≠ 0)
    (hc : Q.coeffs = u • P.coeffs) (hk : Q.const = u * P.const) :
    Associated P.toPoly Q.toPoly := by
  have hQ : Q.toPoly = P.toPoly * MvPolynomial.C u := by
    obtain ⟨qc, qk⟩ := Q
    simp only at hc hk
    subst hc hk
    simp only [LinForm.toPoly, Pi.smul_apply, smul_eq_mul, map_mul, add_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  rw [hQ]
  exact associated_mul_unit_right _ _ ((Ne.isUnit hu).map MvPolynomial.C)

/-- The linear part of `reduceForm ℓ t m` is `m.coeffs - μ • ℓ.coeffs` with `μ = mₜ / ℓₜ`. -/
theorem reduceForm_coeffs [Field F] (ℓ : LinForm F n) (t : Fin n) (m : LinForm F n) :
    (reduceForm ℓ t m).coeffs = m.coeffs - (m.coeffs t * (ℓ.coeffs t)⁻¹) • ℓ.coeffs := by
  funext i
  simp [reduceForm]

/-- Reduction preserves association of forms. -/
theorem reduce_associated [Field F] (ℓ : LinForm F n) (t : Fin n) {a b : LinForm F n}
    (h : Associated a.toPoly b.toPoly) :
    Associated (reduceForm ℓ t a).toPoly (reduceForm ℓ t b).toPoly := by
  obtain ⟨u, hu, hb⟩ := exists_C_of_associated h
  have hC : elimHom ℓ t (MvPolynomial.C u) = MvPolynomial.C u := by simp [elimHom]
  rw [← elimHom_form, ← elimHom_form, hb, map_mul, hC, mul_comm]
  exact associated_mul_unit_right _ _ ((Ne.isUnit hu).map MvPolynomial.C)

/-- A nonconstant form whose linear part lies in `U` stays nonconstant after reduction modulo a
form whose linear part is outside `U`. -/
theorem reduce_coeffs_ne_zero [Field F] (U : Submodule F (Fin n → F)) (ℓ : LinForm F n)
    (t : Fin n) (hℓ : ℓ.coeffs ∉ U) {m : LinForm F n} (hm : m.coeffs ∈ U) (hm0 : m.coeffs ≠ 0) :
    (reduceForm ℓ t m).coeffs ≠ 0 := by
  rw [reduceForm_coeffs, sub_ne_zero]
  set μ := m.coeffs t * (ℓ.coeffs t)⁻¹ with hμdef
  intro h
  by_cases hμ : μ = 0
  · rw [hμ, zero_smul] at h
    exact hm0 h
  · apply hℓ
    have : ℓ.coeffs = μ⁻¹ • m.coeffs := by
      rw [h, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    rw [this]
    exact U.smul_mem _ hm

/-- **Injectivity of reduction on `U`:** if two forms with linear parts in `U` have associated
reductions modulo a form whose linear part is outside `U`, the forms themselves are associated. -/
theorem associated_of_reduce_associated [Field F] (U : Submodule F (Fin n → F))
    (ℓ : LinForm F n) (t : Fin n) (hℓ : ℓ.coeffs ∉ U) {a b : LinForm F n} (ha : a.coeffs ∈ U)
    (hb : b.coeffs ∈ U) (h : Associated (reduceForm ℓ t a).toPoly (reduceForm ℓ t b).toPoly) :
    Associated a.toPoly b.toPoly := by
  obtain ⟨u, hu, hc, hk⟩ := forms_proportional h
  rw [reduceForm_coeffs, reduceForm_coeffs] at hc
  simp only [reduceForm] at hk
  have hlin : b.coeffs - u • a.coeffs =
      (b.coeffs t * (ℓ.coeffs t)⁻¹ - u * (a.coeffs t * (ℓ.coeffs t)⁻¹)) • ℓ.coeffs := by
    funext j
    have := congrFun hc j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination this
  have hμ : b.coeffs t * (ℓ.coeffs t)⁻¹ - u * (a.coeffs t * (ℓ.coeffs t)⁻¹) = 0 := by
    by_contra hne
    apply hℓ
    have : ℓ.coeffs = (b.coeffs t * (ℓ.coeffs t)⁻¹ - u * (a.coeffs t * (ℓ.coeffs t)⁻¹))⁻¹ •
        (b.coeffs - u • a.coeffs) := by
      rw [hlin, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [this]
    exact U.smul_mem _ (U.sub_mem hb (U.smul_mem _ ha))
  have hcoef : b.coeffs = u • a.coeffs := by
    rw [hμ, zero_smul, sub_eq_zero] at hlin
    exact hlin
  have hconst : b.const = u * a.const := by
    linear_combination hk + ℓ.const * hμ
  exact associated_of_proportional u hu hcoef hconst

/-- If the reduction of `y` is associated to the reduction of `x` and the linear part of `x` lies in
`U`, then the linear part of `y` lies in `U ⊔ span {ℓ.coeffs}`. -/
theorem lin_mem_sup_of_reduce_associated [Field F] (U : Submodule F (Fin n → F))
    (ℓ : LinForm F n) (t : Fin n) {x y : LinForm F n} (hx : x.coeffs ∈ U)
    (h : Associated (reduceForm ℓ t x).toPoly (reduceForm ℓ t y).toPoly) :
    y.coeffs ∈ U ⊔ Submodule.span F {ℓ.coeffs} := by
  obtain ⟨u, -, hc, -⟩ := forms_proportional h
  rw [reduceForm_coeffs, reduceForm_coeffs] at hc
  have hy : y.coeffs = u • x.coeffs +
      (y.coeffs t * (ℓ.coeffs t)⁻¹ - u * (x.coeffs t * (ℓ.coeffs t)⁻¹)) • ℓ.coeffs := by
    funext j
    have := congrFun hc j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination this
  rw [hy]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (U.smul_mem _ hx))
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

/-- A form of a gate divides the gate. -/
theorem form_dvd_gate [CommSemiring F] {g : MulGate F n} {m : LinForm F n} (hm : m ∈ g.forms) :
    m.toPoly ∣ g.toPoly :=
  dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem hm)) _

/-- **Matching modulo one form (existence form):** under the hypotheses of `match_forms`, every
form of `T_B` with nonconstant reduction is matched by a form of `T_D` with associated
reduction. -/
theorem exists_match [Field F] (ℓ : LinForm F n) (t : Fin n) (ht : ℓ.coeffs t ≠ 0)
    (A : MvPolynomial (Fin n) F) (gB gD : MulGate F n)
    (hsum : A + gB.toPoly + gD.toPoly = 0) (hA : ℓ.toPoly ∣ A)
    (hsimp : ∀ q, q ∣ A → q ∣ gB.toPoly → q ∣ gD.toPoly → IsUnit q)
    {x : LinForm F n} (hx : x ∈ gB.forms) (hx0 : (reduceForm ℓ t x).coeffs ≠ 0) :
    ∃ y ∈ gD.forms, Associated (reduceForm ℓ t x).toPoly (reduceForm ℓ t y).toPoly := by
  classical
  set φ := elimHom ℓ t
  have hφA : φ A = 0 := (dvd_iff_elimHom_eq_zero ℓ t ht A).mp hA
  have hBD : φ gB.toPoly = -φ gD.toPoly := by
    have := congrArg φ hsum
    rw [map_add, map_add, hφA, zero_add, map_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  have hBne : φ gB.toPoly ≠ 0 := by
    intro h0
    have hD0 : φ gD.toPoly = 0 := by rw [← neg_eq_zero, ← hBD, h0]
    have hu := hsimp ℓ.toPoly hA ((dvd_iff_elimHom_eq_zero ℓ t ht _).mpr h0)
      ((dvd_iff_elimHom_eq_zero ℓ t ht _).mpr hD0)
    exact (ℓ.irreducible_toPoly t ht).not_isUnit hu
  have hDne : φ gD.toPoly ≠ 0 := fun h0 => hBne (by rw [hBD, h0, neg_zero])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  have hRirr : Irreducible (reduceForm ℓ t x).toPoly := (reduceForm ℓ t x).irreducible_toPoly i hi
  have hRprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hRirr
  have hRB : (reduceForm ℓ t x).toPoly ∣ φ gB.toPoly := by
    rw [elimHom_gate]
    exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem hx)) _
  have hRD : (reduceForm ℓ t x).toPoly ∣ φ gD.toPoly := by
    rw [← dvd_neg, ← hBD]
    exact hRB
  rw [elimHom_gate] at hRD hDne
  have hcD : gD.coeff ≠ 0 := by
    rintro h0
    exact hDne (by rw [h0, map_zero, zero_mul])
  rcases hRprime.dvd_or_dvd hRD with hC | hprod
  · exact absurd (isUnit_of_dvd_unit hC ((Ne.isUnit hcD).map MvPolynomial.C)) hRirr.not_isUnit
  obtain ⟨z, hz, hRz⟩ := (hRprime.dvd_prod_iff).mp hprod
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hzne : (reduceForm ℓ t y).toPoly ≠ 0 := by
    intro h0
    apply hDne
    have hmem : (0 : MvPolynomial (Fin n) F) ∈ gD.forms.map fun m => (reduceForm ℓ t m).toPoly :=
      h0 ▸ List.mem_map_of_mem hy
    rw [List.prod_eq_zero hmem, mul_zero]
  have hdeg : (reduceForm ℓ t y).toPoly.totalDegree ≤ (reduceForm ℓ t x).toPoly.totalDegree := by
    rw [LinForm.totalDegree_toPoly_eq_one _ i hi]
    exact LinForm.totalDegree_toPoly_le _
  obtain ⟨u, hu⟩ := eq_C_mul_of_dvd_of_totalDegree_le hRirr.ne_zero hRz hdeg
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hzne (by rw [hu, map_zero, zero_mul])
  refine ⟨y, hy, ?_⟩
  rw [hu, mul_comm]
  exact associated_mul_unit_right _ _ ((Ne.isUnit hu0).map MvPolynomial.C)

/-- In a three-term identity without common non-unit divisors, a nonconstant form of `T_B` is not
associated to any form of `T_D`. -/
theorem not_associated_across [Field F] (A : MvPolynomial (Fin n) F) (gB gD : MulGate F n)
    (hsum : A + gB.toPoly + gD.toPoly = 0)
    (hsimp : ∀ q, q ∣ A → q ∣ gB.toPoly → q ∣ gD.toPoly → IsUnit q)
    {x y : LinForm F n} (hx : x ∈ gB.forms) (hy : y ∈ gD.forms) (hx0 : x.coeffs ≠ 0)
    (h : Associated x.toPoly y.toPoly) : False := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  have hB := form_dvd_gate hx
  have hD := h.dvd.trans (form_dvd_gate hy)
  have hA : x.toPoly ∣ A := by
    have : A = -(gB.toPoly + gD.toPoly) := by linear_combination hsum
    rw [this, dvd_neg]
    exact dvd_add hB hD
  exact (x.irreducible_toPoly i hi).not_isUnit (hsimp _ hA hB hD)

/-! ## Section 9: Counting Pairwise Non-Proportional Forms in a Growing Subspace -/

/-- `X` is a set of pairwise non-associated nonconstant forms of the gate `g` whose linear parts
lie in `U`. -/
def GoodSet [CommSemiring F] (g : MulGate F n) (U : Submodule F (Fin n → F))
    (X : Finset (LinForm F n)) : Prop :=
  (∀ x ∈ X, x ∈ g.forms ∧ x.coeffs ≠ 0 ∧ x.coeffs ∈ U) ∧
    ∀ x ∈ X, ∀ y ∈ X, Associated x.toPoly y.toPoly → x = y

/-- The empty set is good. -/
theorem goodSet_empty [CommSemiring F] (g : MulGate F n) (U : Submodule F (Fin n → F)) :
    GoodSet g U ∅ := by
  simp [GoodSet]

/-- A singleton is good when its form is a nonconstant form of `g` with linear part in `U`. -/
theorem goodSet_singleton [CommSemiring F] (g : MulGate F n) (U : Submodule F (Fin n → F))
    {m : LinForm F n} (hm : m ∈ g.forms) (hm0 : m.coeffs ≠ 0) (hmU : m.coeffs ∈ U) :
    GoodSet g U {m} := by
  refine ⟨fun x hx => ?_, fun x hx y hy _ => ?_⟩
  · rw [Finset.mem_singleton.mp hx]
    exact ⟨hm, hm0, hmU⟩
  · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]

/-- A good set of a gate with at most `d` forms has at most `d` elements. -/
theorem goodSet_card_le [CommSemiring F] {g : MulGate F n} {U : Submodule F (Fin n → F)}
    {X : Finset (LinForm F n)} (hX : GoodSet g U X) (d : Nat) (hd : g.forms.length ≤ d) :
    X.card ≤ d := by
  classical
  have hsub : X ⊆ g.forms.toFinset := fun x hx => List.mem_toFinset.mpr (hX.1 x hx).1
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans hd)

/-- Good sets stay good in a larger subspace. -/
theorem GoodSet.mono [CommSemiring F] {g : MulGate F n} {U U' : Submodule F (Fin n → F)}
    {X : Finset (LinForm F n)} (hX : GoodSet g U X) (hUU' : U ≤ U') : GoodSet g U' X :=
  ⟨fun x hx => ⟨(hX.1 x hx).1, (hX.1 x hx).2.1, hUU' (hX.1 x hx).2.2⟩, hX.2⟩

open Classical in
/-- **The pivot gate grows by one:** adding the pivot `ℓ` (linear part outside `U`) to a good set
of its own gate gives a good set in `U ⊔ span {ℓ.coeffs}`. -/
theorem goodSet_insert_pivot [Field F] {g : MulGate F n} {U : Submodule F (Fin n → F)}
    {Z : Finset (LinForm F n)} (hZ : GoodSet g U Z) {ℓ : LinForm F n} (hℓ : ℓ ∈ g.forms)
    (hℓU : ℓ.coeffs ∉ U) :
    GoodSet g (U ⊔ Submodule.span F {ℓ.coeffs}) (insert ℓ Z) ∧ (insert ℓ Z).card = Z.card + 1 := by
  classical
  have hℓ0 : ℓ.coeffs ≠ 0 := fun h => hℓU (h ▸ U.zero_mem)
  have hnot : ∀ z ∈ Z, ¬ Associated ℓ.toPoly z.toPoly := by
    intro z hz h
    obtain ⟨u, hu, hc, -⟩ := forms_proportional h.symm
    apply hℓU
    rw [hc]
    exact U.smul_mem _ (hZ.1 z hz).2.2
  have hℓZ : ℓ ∉ Z := fun h => hnot ℓ h (Associated.refl _)
  refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, Finset.card_insert_of_notMem hℓZ⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hℓ, hℓ0, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
    · exact ⟨(hZ.1 x hx).1, (hZ.1 x hx).2.1, Submodule.mem_sup_left (hZ.1 x hx).2.2⟩
  · rcases Finset.mem_insert.mp hx with hx' | hx' <;> rcases Finset.mem_insert.mp hy with hy' | hy'
    · rw [hx', hy']
    · subst hx'
      exact absurd hxy (hnot y hy')
    · subst hy'
      exact absurd hxy.symm (hnot x hx')
    · exact hZ.2 x hx' y hy' hxy

/-- **The two non-pivot gates double:** let `T_A + T_B + T_D = 0` with no common non-unit divisor,
let the pivot `ℓ ∈ T_A` have linear part outside `U`, and let `X, Y` be good sets of `T_B, T_D` in
`U`. Then `T_B` has a good set of size `|X| + |Y|` in `U ⊔ span {ℓ.coeffs}`: the forms of `X`
together with, for each form of `Y`, a form of `T_B` matched with it modulo `ℓ`. -/
theorem goodSet_step_side [Field F] (gA gB gD : MulGate F n)
    (hsum : gA.toPoly + gB.toPoly + gD.toPoly = 0)
    (hsimp : ∀ q, q ∣ gA.toPoly → q ∣ gB.toPoly → q ∣ gD.toPoly → IsUnit q)
    {U : Submodule F (Fin n → F)} {ℓ : LinForm F n} (hℓ : ℓ ∈ gA.forms) (hℓU : ℓ.coeffs ∉ U)
    {X Y : Finset (LinForm F n)} (hX : GoodSet gB U X) (hY : GoodSet gD U Y) :
    ∃ X', GoodSet gB (U ⊔ Submodule.span F {ℓ.coeffs}) X' ∧ X'.card = X.card + Y.card := by
  classical
  have hℓ0 : ℓ.coeffs ≠ 0 := fun h => hℓU (h ▸ U.zero_mem)
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hℓ0
  have hA : ℓ.toPoly ∣ gA.toPoly := form_dvd_gate hℓ
  -- the identity seen from `T_D`'s side
  have hsum' : gA.toPoly + gD.toPoly + gB.toPoly = 0 := by rw [← hsum]; ring
  have hsimp' : ∀ q, q ∣ gA.toPoly → q ∣ gD.toPoly → q ∣ gB.toPoly → IsUnit q :=
    fun q h1 h2 h3 => hsimp q h1 h3 h2
  have hmatch : ∀ y ∈ Y, ∃ x ∈ gB.forms,
      Associated (reduceForm ℓ t y).toPoly (reduceForm ℓ t x).toPoly := by
    intro y hy
    exact exists_match ℓ t ht gA.toPoly gD gB hsum' hA hsimp' (hY.1 y hy).1
      (reduce_coeffs_ne_zero U ℓ t hℓU (hY.1 y hy).2.2 (hY.1 y hy).2.1)
  choose! σ hσmem hσassoc using hmatch
  let f : LinForm F n → LinForm F n := fun w => if w ∈ X then w else σ w
  have hfprop : ∀ w ∈ X ∪ Y, f w ∈ gB.forms ∧
      Associated (reduceForm ℓ t w).toPoly (reduceForm ℓ t (f w)).toPoly := by
    intro w hw
    by_cases hwX : w ∈ X
    · simp only [f, hwX, ↓reduceIte]
      exact ⟨(hX.1 w hwX).1, Associated.refl _⟩
    · have hwY : w ∈ Y := (Finset.mem_union.mp hw).resolve_left hwX
      simp only [f, hwX, ↓reduceIte]
      exact ⟨hσmem w hwY, hσassoc w hwY⟩
  have hwU : ∀ w ∈ X ∪ Y, w.coeffs ∈ U ∧ w.coeffs ≠ 0 := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact ⟨(hX.1 w h).2.2, (hX.1 w h).2.1⟩
    · exact ⟨(hY.1 w h).2.2, (hY.1 w h).2.1⟩
  -- two forms of `X ∪ Y` with associated reductions are equal
  have hkey : ∀ a ∈ X ∪ Y, ∀ b ∈ X ∪ Y,
      Associated (reduceForm ℓ t a).toPoly (reduceForm ℓ t b).toPoly → a = b := by
    intro a ha b hb hab
    have hab' := associated_of_reduce_associated U ℓ t hℓU (hwU a ha).1 (hwU b hb).1 hab
    rcases Finset.mem_union.mp ha with haX | haY <;> rcases Finset.mem_union.mp hb with hbX | hbY
    · exact hX.2 a haX b hbX hab'
    · exact (not_associated_across gA.toPoly gB gD hsum hsimp (hX.1 a haX).1 (hY.1 b hbY).1
        (hX.1 a haX).2.1 hab').elim
    · exact (not_associated_across gA.toPoly gB gD hsum hsimp (hX.1 b hbX).1 (hY.1 a haY).1
        (hX.1 b hbX).2.1 hab'.symm).elim
    · exact hY.2 a haY b hbY hab'
  have hinj : Set.InjOn f ↑(X ∪ Y) := by
    intro a ha b hb hfab
    apply hkey a ha b hb
    have h1 := (hfprop a ha).2
    have h2 := (hfprop b hb).2
    rw [hfab] at h1
    exact h1.trans h2.symm
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro a haX haY
    exact not_associated_across gA.toPoly gB gD hsum hsimp (hX.1 a haX).1 (hY.1 a haY).1
      (hX.1 a haX).2.1 (Associated.refl _)
  refine ⟨(X ∪ Y).image f, ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hmem, hassoc⟩ := hfprop w hw
    have hred0 : (reduceForm ℓ t (f w)).coeffs ≠ 0 := by
      obtain ⟨u, hu, hc, -⟩ := forms_proportional hassoc
      rw [hc]
      exact smul_ne_zero hu (reduce_coeffs_ne_zero U ℓ t hℓU (hwU w hw).1 (hwU w hw).2)
    refine ⟨hmem, fun h0 => hred0 ?_, lin_mem_sup_of_reduce_associated U ℓ t (hwU w hw).1 hassoc⟩
    rw [reduceForm_coeffs, h0]
    simp
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hred := reduce_associated ℓ t hxy
    rw [hkey a ha b hb (((hfprop a ha).2.trans hred).trans (hfprop b hb).2.symm)]
  · rw [Finset.card_image_of_injOn hinj, Finset.card_union_of_disjoint hdisj]

/-! ## Section 10: The Logarithmic Rank Bound for `k = 3` -/

/-- In a three-gate circuit, the three gates indexed by distinct `a, b, c` sum to the circuit. -/
theorem sum_three [CommSemiring F] (C : Depth3Circuit F n 3) (a b c : Fin 3) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (C a).toPoly + (C b).toPoly + (C c).toPoly = C.evalPoly := by
  rw [evalPoly, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> ring

/-- In a simple three-gate circuit, a common divisor of three distinct gates is a unit. -/
theorem simple_three [CommSemiring F] {C : Depth3Circuit F n 3} (hS : C.IsSimple) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ q, q ∣ (C a).toPoly → q ∣ (C b).toPoly → q ∣ (C c).toPoly → IsUnit q := by
  intro q ha hb hc
  apply hS q
  intro i
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> simp_all

/-- The counting state: good sets of sizes `a, b, c` for the three gates in the subspace `U`. -/
def CountState [CommSemiring F] (C : Depth3Circuit F n 3) (U : Submodule F (Fin n → F))
    (a b c : Nat) : Prop :=
  ∃ Z X Y : Finset (LinForm F n), GoodSet (C 0) U Z ∧ GoodSet (C 1) U X ∧ GoodSet (C 2) U Y ∧
    Z.card = a ∧ X.card = b ∧ Y.card = c

open Classical in
/-- One pivot step, with the pivot taken from gate `0`, `1`, or `2`. -/
theorem countState_step [Field F] {C : Depth3Circuit F n 3} (hS : C.IsSimple)
    (hZ : C.evalPoly = 0) {U : Submodule F (Fin n → F)} {a b c : Nat}
    (hst : CountState C U a b c) (i : Fin 3) {ℓ : LinForm F n} (hℓ : ℓ ∈ (C i).forms)
    (hℓU : ℓ.coeffs ∉ U) :
    CountState C (U ⊔ Submodule.span F {ℓ.coeffs})
      (if i = 0 then a + 1 else if i = 1 then a + c else a + b)
      (if i = 0 then b + c else if i = 1 then b + 1 else a + b)
      (if i = 0 then b + c else if i = 1 then a + c else c + 1) := by
  obtain ⟨Z, X, Y, hZs, hXs, hYs, rfl, rfl, rfl⟩ := hst
  have hsum : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (C a).toPoly + (C b).toPoly + (C c).toPoly = 0 := fun a b c h1 h2 h3 => by
    rw [sum_three C a b c h1 h2 h3, hZ]
  fin_cases i
  · obtain ⟨hZ', hcard⟩ := goodSet_insert_pivot hZs hℓ hℓU
    obtain ⟨X', hX', hX'c⟩ := goodSet_step_side (C 0) (C 1) (C 2) (hsum 0 1 2 (by decide)
      (by decide) (by decide)) (simple_three hS 0 1 2 (by decide) (by decide) (by decide)) hℓ hℓU
      hXs hYs
    obtain ⟨Y', hY', hY'c⟩ := goodSet_step_side (C 0) (C 2) (C 1) (hsum 0 2 1 (by decide)
      (by decide) (by decide)) (simple_three hS 0 2 1 (by decide) (by decide) (by decide)) hℓ hℓU
      hYs hXs
    exact ⟨insert ℓ Z, X', Y', hZ', hX', hY', by simp [hcard], by simp [hX'c],
      by simp [hY'c, add_comm]⟩
  · obtain ⟨hX', hcard⟩ := goodSet_insert_pivot hXs hℓ hℓU
    obtain ⟨Z', hZ', hZ'c⟩ := goodSet_step_side (C 1) (C 0) (C 2) (hsum 1 0 2 (by decide)
      (by decide) (by decide)) (simple_three hS 1 0 2 (by decide) (by decide) (by decide)) hℓ hℓU
      hZs hYs
    obtain ⟨Y', hY', hY'c⟩ := goodSet_step_side (C 1) (C 2) (C 0) (hsum 1 2 0 (by decide)
      (by decide) (by decide)) (simple_three hS 1 2 0 (by decide) (by decide) (by decide)) hℓ hℓU
      hYs hZs
    exact ⟨Z', insert ℓ X, Y', hZ', hX', hY', by simp [hZ'c], by simp [hcard],
      by simp [hY'c, add_comm]⟩
  · obtain ⟨hY', hcard⟩ := goodSet_insert_pivot hYs hℓ hℓU
    obtain ⟨Z', hZ', hZ'c⟩ := goodSet_step_side (C 2) (C 0) (C 1) (hsum 2 0 1 (by decide)
      (by decide) (by decide)) (simple_three hS 2 0 1 (by decide) (by decide) (by decide)) hℓ hℓU
      hZs hXs
    obtain ⟨X', hX', hX'c⟩ := goodSet_step_side (C 2) (C 1) (C 0) (hsum 2 1 0 (by decide)
      (by decide) (by decide)) (simple_three hS 2 1 0 (by decide) (by decide) (by decide)) hℓ hℓU
      hXs hZs
    exact ⟨Z', X', insert ℓ Y, hZ', hX', hY', by simp [hZ'c], by simp [hX'c, add_comm],
      by simp [hcard]⟩

/-! ## Section 11: Growth of the Potential and the Final Bound -/

/-- The potential `(a + b)(b + c)(c + a)` of a counting state. -/
def potential (a b c : Nat) : Nat :=
  (a + b) * (b + c) * (c + a)

/-- Every pivot step at least doubles the potential. -/
theorem potential_step (a b c : Nat) (i : Fin 3) :
    2 * potential a b c ≤ potential (if i = 0 then a + 1 else if i = 1 then a + c else a + b)
      (if i = 0 then b + c else if i = 1 then b + 1 else a + b)
      (if i = 0 then b + c else if i = 1 then a + c else c + 1) := by
  unfold potential
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    calc 2 * ((a + b) * (b + c) * (c + a)) = (a + b) * ((b + c) + (b + c)) * (c + a) := by ring
      _ ≤ (a + 1 + (b + c)) * ((b + c) + (b + c)) * ((b + c) + (a + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (by omega)
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    calc 2 * ((a + b) * (b + c) * (c + a)) = (a + b) * (b + c) * ((c + a) + (c + a)) := by ring
      _ ≤ (a + c + (b + 1)) * ((b + 1) + (a + c)) * ((a + c) + (a + c)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    calc 2 * ((a + b) * (b + c) * (c + a)) = ((a + b) + (a + b)) * (b + c) * (c + a) := by ring
      _ ≤ ((a + b) + (a + b)) * ((a + b) + (c + 1)) * ((c + 1) + (a + b)) :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)

/-- With all counts at most `d`, the potential is at most `8 d³`. -/
theorem potential_le (a b c d : Nat) (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) :
    potential a b c ≤ 8 * d ^ 3 := by
  unfold potential
  calc (a + b) * (b + c) * (c + a) ≤ (d + d) * (d + d) * (d + d) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    _ = 8 * d ^ 3 := by ring

/-- In a counting state with `b = 0`, a nonconstant form of gate `1` in `U` raises `b` to `1`. -/
theorem countState_set1 [CommSemiring F] {C : Depth3Circuit F n 3} {U : Submodule F (Fin n → F)}
    {a c : Nat} (hst : CountState C U a 0 c) {m : LinForm F n} (hm : m ∈ (C 1).forms)
    (hm0 : m.coeffs ≠ 0) (hmU : m.coeffs ∈ U) : CountState C U a 1 c := by
  obtain ⟨Z, X, Y, hZ, -, hY, hZc, -, hYc⟩ := hst
  exact ⟨Z, {m}, Y, hZ, goodSet_singleton _ U hm hm0 hmU, hY, hZc, rfl, hYc⟩

/-- In a counting state with `c = 0`, a nonconstant form of gate `2` in `U` raises `c` to `1`. -/
theorem countState_set2 [CommSemiring F] {C : Depth3Circuit F n 3} {U : Submodule F (Fin n → F)}
    {a b : Nat} (hst : CountState C U a b 0) {m : LinForm F n} (hm : m ∈ (C 2).forms)
    (hm0 : m.coeffs ≠ 0) (hmU : m.coeffs ∈ U) : CountState C U a b 1 := by
  obtain ⟨Z, X, Y, hZ, hX, -, hZc, hXc, -⟩ := hst
  exact ⟨Z, X, {m}, hZ, hX, goodSet_singleton _ U hm hm0 hmU, hZc, hXc, rfl⟩

/-- The growth invariant at dimension `j`: a `j`-dimensional subspace of the span of all linear
parts carrying a counting state of potential at least `2 ^ j`. -/
def GrowthInv [CommSemiring F] (C : Depth3Circuit F n 3) (j : Nat) : Prop :=
  ∃ (U : Submodule F (Fin n → F)) (a b c : Nat),
    U ≤ Submodule.span F (C.linearParts : Set (Fin n → F)) ∧ Module.finrank F U = j ∧
      CountState C U a b c ∧ 2 ^ j ≤ potential a b c

/-- Adding the span of a linear part of the circuit keeps a subspace inside the total span. -/
theorem sup_span_le [Field F] {C : Depth3Circuit F n 3} {U : Submodule F (Fin n → F)}
    (hU : U ≤ Submodule.span F (C.linearParts : Set (Fin n → F))) {v : Fin n → F}
    (hv : v ∈ C.linearParts) :
    U ⊔ Submodule.span F {v} ≤ Submodule.span F (C.linearParts : Set (Fin n → F)) :=
  sup_le hU (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hv)))

/-- One step of the growth argument: below the full rank, the invariant passes from `j` to
`j + 1`, because some linear part lies outside the current subspace and pivoting on it doubles the
potential. -/
theorem growthInv_succ [Field F] {C : Depth3Circuit F n 3} (hS : C.IsSimple) (hZ : C.evalPoly = 0)
    {j : Nat} (hj : GrowthInv C j) (hlt : j < C.rank) : GrowthInv C (j + 1) := by
  classical
  obtain ⟨U, a, b, c, hU, hdim, hst, hpot⟩ := hj
  have hex : ∃ v ∈ C.linearParts, v ∉ U := by
    by_contra hcon
    push Not at hcon
    have hle : Submodule.span F (C.linearParts : Set (Fin n → F)) ≤ U :=
      Submodule.span_le.mpr fun v hv => hcon v hv
    have := Submodule.finrank_mono hle
    unfold rank Set.finrank at hlt
    omega
  obtain ⟨v, hv, hvU⟩ := hex
  obtain ⟨i, ℓ, hℓ, rfl⟩ := (mem_linearParts C v).mp hv
  refine ⟨U ⊔ Submodule.span F {ℓ.coeffs}, _, _, _, sup_span_le hU hv, ?_,
    countState_step hS hZ hst i hℓ hvU, ?_⟩
  · rw [Submodule.finrank_sup_span_singleton hvU, hdim]
  · rw [pow_succ, mul_comm]
    exact (Nat.mul_le_mul_left 2 hpot).trans (potential_step a b c i)

/-- The growth argument reaches the full rank from any starting dimension. -/
theorem growthInv_rank [Field F] {C : Depth3Circuit F n 3} (hS : C.IsSimple) (hZ : C.evalPoly = 0)
    {j : Nat} (hj : GrowthInv C j) : GrowthInv C C.rank := by
  obtain ⟨U, a, b, c, hU, hdim, -, -⟩ := id hj
  have hjr : j ≤ C.rank := by
    have := Submodule.finrank_mono hU
    unfold rank Set.finrank
    omega
  have key : ∀ m, j + m ≤ C.rank → GrowthInv C (j + m) := by
    intro m
    induction m with
    | zero => intro _; exact hj
    | succ m ih =>
      intro hm
      have h1 : GrowthInv C (j + m) := ih (by omega)
      have h2 : j + m < C.rank := by omega
      exact growthInv_succ hS hZ h1 h2
  have := key (C.rank - j) (by omega)
  rwa [Nat.add_sub_cancel' hjr] at this

/-- **Starting the growth argument:** if every gate has a nonconstant form, the invariant holds at
some dimension, with all three counts positive. -/
theorem growthInv_start [Field F] {C : Depth3Circuit F n 3} (hS : C.IsSimple) (hZ : C.evalPoly = 0)
    (hnc : ∀ i, ∃ m ∈ (C i).forms, m.coeffs ≠ 0) : ∃ j, GrowthInv C j := by
  classical
  have h0 : CountState C ⊥ 0 0 0 :=
    ⟨∅, ∅, ∅, goodSet_empty _ _, goodSet_empty _ _, goodSet_empty _ _, rfl, rfl, rfl⟩
  obtain ⟨p0, hp0, hp00⟩ := hnc 0
  have hp0U : p0.coeffs ∉ (⊥ : Submodule F (Fin n → F)) := by simpa using hp00
  have hlp0 : p0.coeffs ∈ C.linearParts := (mem_linearParts C _).mpr ⟨0, p0, hp0, rfl⟩
  have h1 : CountState C (Submodule.span F {p0.coeffs}) 1 0 0 := by
    simpa using countState_step hS hZ h0 0 hp0 hp0U
  have hU1 : Submodule.span F {p0.coeffs} ≤ Submodule.span F (C.linearParts : Set (Fin n → F)) := by
    simpa using sup_span_le bot_le hlp0
  have hdim1 : Module.finrank F (Submodule.span F {p0.coeffs}) = 1 := finrank_span_singleton hp00
  set U1 := Submodule.span F {p0.coeffs} with hU1def
  obtain ⟨q, hq, hq0⟩ := hnc 1
  obtain ⟨s, hs, hs0⟩ := hnc 2
  have hlq : q.coeffs ∈ C.linearParts := (mem_linearParts C _).mpr ⟨1, q, hq, rfl⟩
  have hls : s.coeffs ∈ C.linearParts := (mem_linearParts C _).mpr ⟨2, s, hs, rfl⟩
  by_cases hqU : q.coeffs ∈ U1
  · have h2 := countState_set1 h1 hq hq0 hqU
    by_cases hsU : s.coeffs ∈ U1
    · exact ⟨1, U1, 1, 1, 1, hU1, hdim1, countState_set2 h2 hs hs0 hsU, by decide⟩
    · refine ⟨2, U1 ⊔ Submodule.span F {s.coeffs}, 2, 2, 1, sup_span_le hU1 hls, ?_, ?_, by decide⟩
      · rw [Submodule.finrank_sup_span_singleton hsU, hdim1]
      · simpa using countState_step hS hZ h2 2 hs hsU
  · refine ⟨2, U1 ⊔ Submodule.span F {q.coeffs}, 1, 1, 1, sup_span_le hU1 hlq, ?_, ?_, by decide⟩
    · rw [Submodule.finrank_sup_span_singleton hqU, hdim1]
    · simpa using countState_step hS hZ h1 1 hq hqU

/-- A gate all of whose forms are constant computes a constant polynomial. -/
theorem gate_eq_C_of_const [CommSemiring F] (g : MulGate F n) (h : ∀ m ∈ g.forms, m.coeffs = 0) :
    ∃ c : F, g.toPoly = MvPolynomial.C c := by
  refine ⟨g.coeff * (g.forms.map LinForm.const).prod, ?_⟩
  have hform : ∀ m ∈ g.forms, m.toPoly = MvPolynomial.C m.const := by
    intro m hm
    simp [LinForm.toPoly, h m hm]
  rw [MulGate.toPoly, map_mul, map_list_prod, List.map_map]
  congr 1
  congr 1
  exact List.map_congr_left hform

/-- A minimal circuit has no zero gate (for `k ≥ 2`). -/
theorem IsMinimal.gate_ne_zero [CommSemiring F] {C : Depth3Circuit F n 3} (hM : C.IsMinimal)
    (i : Fin 3) : (C i).toPoly ≠ 0 := by
  have h := hM.2 {i} (Finset.singleton_nonempty i) (by
    intro h
    have := congrArg Finset.card h
    simp at this)
  rwa [subSum, Finset.sum_singleton] at h

/-- If gate `i` has only constant forms, the linear parts of gate `k` lie on one line. -/
theorem gate_lin_in_line [Field F] {C : Depth3Circuit F n 3} (hS : C.IsSimple) (hM : C.IsMinimal)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : ∀ m ∈ (C i).forms, m.coeffs = 0) :
    ∃ u : Fin n → F, ∀ m ∈ (C k).forms, m.coeffs ∈ Submodule.span F {u} := by
  classical
  have hsum : (C j).toPoly + (C k).toPoly + (C i).toPoly = 0 := by
    rw [sum_three C j k i hjk hij.symm hik.symm, hM.1]
  by_cases hj : ∃ ℓ ∈ (C j).forms, ℓ.coeffs ≠ 0
  · obtain ⟨ℓ, hℓ, hℓ0⟩ := hj
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hℓ0
    refine ⟨ℓ.coeffs, fun m hm => ?_⟩
    have := match_forms ℓ t ht (C j).toPoly (C k) (C i) hsum (form_dvd_gate hℓ)
      (simple_three hS j k i hjk hij.symm hik.symm) m hm
    refine Submodule.span_le.mpr ?_ this
    rintro v (rfl | ⟨m', hm', rfl⟩)
    · exact Submodule.mem_span_singleton_self _
    · rw [hi m' hm']
      exact Submodule.zero_mem _
  · push Not at hj
    refine ⟨0, fun m hm => ?_⟩
    obtain ⟨ci, hci⟩ := gate_eq_C_of_const (C i) hi
    obtain ⟨cj, hcj⟩ := gate_eq_C_of_const (C j) hj
    have hk : (C k).toPoly = MvPolynomial.C (-(cj + ci)) := by
      rw [map_neg, map_add, ← hci, ← hcj]
      linear_combination hsum
    have hne := hM.gate_ne_zero k
    have hu : IsUnit (C k).toPoly := by
      rw [hk]
      refine (Ne.isUnit fun h0 => hne ?_).map MvPolynomial.C
      rw [hk, h0, map_zero]
    rw [MulGate.coeffs_eq_zero_of_isUnit (C k) hu m hm]
    exact Submodule.zero_mem _

/-- If some gate has only constant forms, a simple minimal `ΣΠΣ(3)` identity has rank at most `2`. -/
theorem rank_le_two_of_const_gate [Field F] {C : Depth3Circuit F n 3} (hS : C.IsSimple)
    (hM : C.IsMinimal) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ∀ m ∈ (C i).forms, m.coeffs = 0) : C.rank ≤ 2 := by
  classical
  obtain ⟨uk, huk⟩ := gate_lin_in_line hS hM i j k hij hik hjk hi
  obtain ⟨uj, huj⟩ := gate_lin_in_line hS hM i k j hik hij hjk.symm hi
  have hle : Submodule.span F (C.linearParts : Set (Fin n → F)) ≤
      Submodule.span F (({uj, uk} : Finset (Fin n → F)) : Set (Fin n → F)) := by
    refine Submodule.span_le.mpr fun v hv => ?_
    obtain ⟨i', ℓ, hℓ, rfl⟩ := (mem_linearParts C v).mp hv
    have hcases : i' = i ∨ i' = j ∨ i' = k := by
      fin_cases i' <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    rcases hcases with rfl | rfl | rfl
    · rw [hi ℓ hℓ]
      exact Submodule.zero_mem _
    · exact Submodule.span_mono (by simp) (huj ℓ hℓ)
    · exact Submodule.span_mono (by simp) (huk ℓ hℓ)
  unfold rank Set.finrank
  exact (Submodule.finrank_mono hle).trans
    ((finrank_span_finset_le_card _).trans Finset.card_le_two)

/-- **Logarithmic rank bound for `ΣΠΣ(3)` (Dvir–Shpilka type):** every simple minimal
`ΣΠΣ(3, d)` zero identity over any field satisfies `2 ^ rank(C) ≤ 8 d³`, i.e.
`rank(C) ≤ 3 log₂ d + 3`. The proof grows a subspace one pivot at a time; reduction modulo the
pivot matches the forms of the other two gates (unique factorization), which at least doubles the
potential `(a + b)(b + c)(c + a)` of the counts of pairwise non-proportional forms inside the
subspace, while the potential never exceeds `8 d³`. -/
theorem ks07_rank_three_log [Field F] (C : Depth3Circuit F n 3) (d : Nat) (hd1 : 1 ≤ d)
    (hS : C.IsSimple) (hM : C.IsMinimal) (hd : C.DegreeLE d) : 2 ^ C.rank ≤ 8 * d ^ 3 := by
  classical
  have hd3 : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ hd1
  by_cases hnc : ∀ i, ∃ m ∈ (C i).forms, m.coeffs ≠ 0
  · obtain ⟨j, hj⟩ := growthInv_start hS hM.1 hnc
    obtain ⟨U, a, b, c, -, -, ⟨Z, X, Y, hZ, hX, hY, rfl, rfl, rfl⟩, hpot⟩ :=
      growthInv_rank hS hM.1 hj
    exact hpot.trans (potential_le _ _ _ d (goodSet_card_le hZ d (hd 0))
      (goodSet_card_le hX d (hd 1)) (goodSet_card_le hY d (hd 2)))
  · push Not at hnc
    obtain ⟨i, hi⟩ := hnc
    have hr : C.rank ≤ 2 := by
      fin_cases i
      · exact rank_le_two_of_const_gate hS hM 0 1 2 (by decide) (by decide) (by decide) hi
      · exact rank_le_two_of_const_gate hS hM 1 0 2 (by decide) (by decide) (by decide) hi
      · exact rank_le_two_of_const_gate hS hM 2 0 1 (by decide) (by decide) (by decide) hi
    calc 2 ^ C.rank ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hr
      _ ≤ 8 * d ^ 3 := by omega

/-- The logarithmic bound in closed form: `rank(C) ≤ 3 ⌊log₂ d⌋ + 5` for every simple minimal
`ΣΠΣ(3, d)` zero identity with `d ≥ 1`. -/
theorem ks07_rank_three_log_closed [Field F] (C : Depth3Circuit F n 3) (d : Nat) (hd1 : 1 ≤ d)
    (hS : C.IsSimple) (hM : C.IsMinimal) (hd : C.DegreeLE d) :
    C.rank ≤ 3 * Nat.log 2 d + 5 := by
  have h := ks07_rank_three_log C d hd1 hS hM hd
  have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have hcube : d ^ 3 < (2 ^ (Nat.log 2 d + 1)) ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
  have h2 : 2 ^ C.rank < 2 ^ (3 * Nat.log 2 d + 6) := by
    calc 2 ^ C.rank ≤ 8 * d ^ 3 := h
      _ < 8 * (2 ^ (Nat.log 2 d + 1)) ^ 3 := by omega
      _ = 2 ^ (3 * Nat.log 2 d + 6) := by rw [← pow_mul]; ring
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
  omega

/-! ## Section 12: The Rank Bound for Every `k` -/

/-- The rank bound proved in this module, independent of the number of variables `n`: `0` for
`k ≤ 2`, `min (3 ⌊log₂ d⌋ + 5) (3 d)` for `k = 3`, and the form count `k · d` for `k ≥ 4`. -/
def ks07RankBound (k d : Nat) : Nat :=
  if k ≤ 2 then 0 else if k = 3 then min (3 * Nat.log 2 d + 5) (3 * d) else k * d

/-- **Rank bound for simple minimal `ΣΠΣ(k, d)` zero identities:** `rank(C) ≤ ks07RankBound k d`,
over any field (finite or infinite, any characteristic) and independently of `n`. For `k ≤ 2` the
rank is zero, for `k = 3` it is logarithmic in `d` (`ks07_rank_three_log_closed`), and for
`k ≥ 4` the bound is the elementary count `k · d`. -/
theorem ks07_simple_minimal_rank_bound [Field F] (C : Depth3Circuit F n k) (d : Nat)
    (hS : C.IsSimple) (hM : C.IsMinimal) (hd : C.DegreeLE d) : C.rank ≤ ks07RankBound k d := by
  unfold ks07RankBound
  split_ifs with hk hk3
  · have h2 := simple_zero_two_le C hS hM.1
    obtain rfl : k = 2 := by omega
    exact (ks07_rank_two C hS hM).le
  · subst hk3
    refine le_min ?_ (rank_le_mul C d hd)
    rcases Nat.eq_zero_or_pos d with rfl | hd1
    · have := rank_le_mul C 0 hd
      omega
    · exact ks07_rank_three_log_closed C d hd1 hS hM hd
  · exact rank_le_mul C d hd

/-- Without minimality only the elementary bound survives for `k ≥ 3` (see
`ks07_simple_not_minimal_rank`); for `k ≤ 2` simplicity and vanishing already force rank `0`. -/
theorem ks07_simple_zero_rank_bound [Field F] (C : Depth3Circuit F n k) (d : Nat)
    (hS : C.IsSimple) (hZ : C.evalPoly = 0) (hd : C.DegreeLE d) :
    C.rank ≤ if k ≤ 2 then 0 else k * d := by
  split_ifs with hk
  · have h2 := simple_zero_two_le C hS hZ
    obtain rfl : k = 2 := by omega
    exact (ks07_rank_two_simple_zero C hS hZ).le
  · exact rank_le_mul C d hd

/-- The bound `ks07RankBound k d` never exceeds `k · d`. -/
theorem ks07RankBound_le (k d : Nat) : ks07RankBound k d ≤ k * d := by
  unfold ks07RankBound
  split_ifs with h1 h2
  · omega
  · subst h2
    exact min_le_right _ _
  · exact le_rfl

/-- For `k = 3` the bound is logarithmic in `d`. -/
theorem ks07RankBound_three_le (d : Nat) : ks07RankBound 3 d ≤ 3 * Nat.log 2 d + 5 := by
  unfold ks07RankBound
  simp

end Depth3Circuit

end PNP.KS07Depth3

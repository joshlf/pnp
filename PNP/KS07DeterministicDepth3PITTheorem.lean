/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS07ChineseRemainderRankBoundCore
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A Deterministic White-Box Identity Test for `ΣΠΣ(k)` Circuits (Kayal–Saxena 2007)

This module builds an explicit, computable, deterministic identity test for the depth-3 circuits
of `PNP.KS07Depth3CircuitCRTCore`, organized around the rank-reduction principle behind the
Kayal–Saxena analysis (Neeraj Kayal and Nitin Saxena, *Polynomial Identity Testing for Depth 3
Circuits*, Computational Complexity 16(2):115–138, 2007): a circuit of rank `r` is a circuit in
`r` variables composed with a linear map, and only those `r` variables need to be searched.

1. **Grid test (`Section 1`):** for a set `S ⊆ F` with more than `d` elements, a degree-`d`
   circuit is zero iff it vanishes on the grid `Sⁿ` (`gridZero_iff`). This uses the
   combinatorial Nullstellensatz form of polynomial vanishing from Mathlib and needs `|F| > d`.
2. **Rank certificates (`Section 2`):** a `RankCert` packages a circuit `P` in `r` variables, an
   `r × n` matrix `B` with `C = P ∘ B`, and a right inverse `Y` of `B`. Validity is decidable.
   Every circuit has a valid certificate with `r = rank(C)` (`ks07_rankCert_exists`); its
   construction picks a basis of the span of the linear parts and is not itself computable.
3. **The algorithm (`Section 3`):** `ks07IsZero C S cert` checks the certificate; if it is valid
   it runs the grid test on `P` over `Sʳ`, and otherwise it falls back to the grid test on `C`
   over `Sⁿ`. It is sound and complete for every certificate (`ks07_pit_sound_and_complete`).
4. **Operation counts (`Section 4`):** `ks07OpsCount` counts field operations of the grid
   evaluations. With a valid certificate of size `r ≤ R` the count is at most
   `|S|^R · k · (d · (2R + 1) + 1)` (`ks07_pit_ops_bound`); combined with
   `ks07_simple_minimal_rank_bound` this yields `|S|^{ks07RankBound k d}`-type bounds, which for
   `k = 3` are `d^{O(log d)}` (`ks07_pit_three_cost`). The cost of checking the certificate (a
   polynomial number of field operations) is not included.
5. **Non-minimal counterexample (`Section 5`):** the simple, non-minimal zero identity of
   `PNP.KS07ChineseRemainderRankBoundCore` has degree and rank `n`, so a rank bound sublinear in
   `d` for simple *minimal* circuits does not extend to simple circuits in general.
6. **Exact polynomial-time test for `k = 2` (`Section 6`):** `ks2IsZero` normalizes every
   nonconstant form by its first nonzero coefficient and compares the two multisets of normalized
   forms and the two gate scalars. By unique factorization it is sound and complete over every
   field (`ks2_pit_sound_and_complete`); its model operation count is `O(n d²)`
   (`ks2OpsCount_le`).

**Scope.** The polynomial-time algorithm of Kayal and Saxena works recursively in local rings
`F[x]/(ℓᵉ)` and runs in time `poly(n, d^k)`; that recursion is not implemented here. For `k = 2`
the test `ks2IsZero` is exact and polynomial. For general `k` the rank-certificate test is exact
and deterministic, with running time `|S|^r · poly(n, k, d)` for the rank `r` of the supplied
certificate; the rank bounds make this `d^{O(log d)}` on simple minimal `ΣΠΣ(3)` identities, but
the reduction of an arbitrary circuit to simple minimal pieces is not implemented.
-/

namespace PNP.KS07Depth3

open MvPolynomial

namespace Depth3Circuit

variable {F : Type} {n k : Nat}

/-! ## Section 1: The Grid Test -/

/-- A polynomial of total degree `≤ d` vanishing on `Sⁿ` with `|S| > d` is zero. -/
theorem poly_eq_zero_of_grid [Field F] (P : MvPolynomial (Fin n) F) (S : Finset F) (d : Nat)
    (hdeg : P.totalDegree ≤ d) (hS : d < S.card)
    (h : ∀ x ∈ Fintype.piFinset fun _ : Fin n => S, eval x P = 0) : P = 0 :=
  eq_zero_of_eval_zero_at_prod_finset P (fun _ => S)
    (fun i => lt_of_le_of_lt ((degreeOf_le_totalDegree P i).trans hdeg) hS)
    (fun x hx => h x (Fintype.mem_piFinset.mpr hx))

/-- The grid test: does the circuit vanish at every point of `Sⁿ`? Computable for fields with
decidable equality. -/
def gridZero [Field F] [DecidableEq F] (C : Depth3Circuit F n k) (S : Finset F) : Bool :=
  decide (∀ x ∈ Fintype.piFinset fun _ : Fin n => S, C.evalAt x = 0)

/-- **Correctness of the grid test:** for a degree-`d` circuit and `|S| > d`, the grid test
accepts iff the circuit computes the zero polynomial. -/
theorem gridZero_iff [Field F] [DecidableEq F] (C : Depth3Circuit F n k) (S : Finset F) (d : Nat)
    (hd : C.DegreeLE d) (hS : d < S.card) : C.gridZero S = true ↔ C.evalPoly = 0 := by
  unfold gridZero
  rw [decide_eq_true_iff]
  constructor
  · intro h
    refine poly_eq_zero_of_grid C.evalPoly S d (C.totalDegree_evalPoly_le d hd) hS fun x hx => ?_
    rw [eval_evalPoly]
    exact h x hx
  · intro h x _
    rw [← eval_evalPoly, h, map_zero]

/-! ## Section 2: Rank Certificates -/

end Depth3Circuit

/-- A rank certificate for a circuit in `n` variables with `k` gates: the number `r` of reduced
variables, a reduced circuit `P` in `r` variables, an `r × n` matrix `B` mapping the original to
the reduced variables, and a claimed right inverse `Y` of `B`. -/
structure RankCert (F : Type) (n k : Nat) where
  r : Nat
  P : Depth3Circuit F r k
  B : Matrix (Fin r) (Fin n) F
  Y : Matrix (Fin n) (Fin r) F

namespace RankCert

variable {F : Type} {n k : Nat}

/-- A certificate is valid for `C` when `C = P ∘ B` syntactically and `B · Y = 1`. -/
def Valid [Field F] (C : Depth3Circuit F n k) (c : RankCert F n k) : Prop :=
  C = c.P.subst c.B ∧ c.B * c.Y = 1

/-- Validity of a certificate is decidable over a field with decidable equality. -/
instance decValid [Field F] [DecidableEq F] (C : Depth3Circuit F n k) (c : RankCert F n k) :
    Decidable (Valid C c) := by
  unfold Valid
  infer_instance

/-- For a valid certificate, `C ≡ 0` iff the reduced circuit `P ≡ 0`. -/
theorem zero_iff_of_valid [Field F] {C : Depth3Circuit F n k} {c : RankCert F n k}
    (h : Valid C c) : C.evalPoly = 0 ↔ c.P.evalPoly = 0 := by
  rw [h.1]
  exact Depth3Circuit.ks07_coord_change_zero_iff c.B c.Y h.2 c.P

/-- For a valid certificate, the reduced circuit has the same degree bound as `C`. -/
theorem degreeLE_of_valid [Field F] {C : Depth3Circuit F n k} {c : RankCert F n k}
    (h : Valid C c) (d : Nat) : C.DegreeLE d ↔ c.P.DegreeLE d := by
  rw [h.1]
  exact Depth3Circuit.degreeLE_subst_iff c.B c.P d

end RankCert

namespace Depth3Circuit

variable {F : Type} {n k : Nat}

/-- Linearly independent rows give a surjective matrix-vector map. -/
theorem mulVec_surjective_of_rows {r : Nat} [Field F] (B : Matrix (Fin r) (Fin n) F)
    (hB : LinearIndependent F B.row) : Function.Surjective B.mulVecLin := by
  have hrank : B.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hB, Fintype.card_fin]
  have htop : LinearMap.range B.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  exact LinearMap.range_eq_top.mp htop

/-- A matrix with linearly independent rows has a right inverse. -/
theorem exists_right_inverse_of_rows {r : Nat} [Field F] (B : Matrix (Fin r) (Fin n) F)
    (hB : LinearIndependent F B.row) : ∃ Y : Matrix (Fin n) (Fin r) F, B * Y = 1 := by
  classical
  have hs := mulVec_surjective_of_rows B hB
  choose y hy using fun s : Fin r => hs (Pi.single s 1)
  refine ⟨Matrix.of fun i s => y s i, ?_⟩
  ext t s
  have h := congrFun (hy s) t
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at h
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, h, Pi.single_apply]

/-- **Existence of rank certificates:** every circuit `C` has a valid certificate whose number of
reduced variables is exactly `rank(C)`. -/
theorem ks07_rankCert_exists [Field F] (C : Depth3Circuit F n k) :
    ∃ c : RankCert F n k, c.Valid C ∧ c.r = C.rank := by
  classical
  set W := Submodule.span F (C.linearParts : Set (Fin n → F)) with hW
  set r := Module.finrank F W
  let b : Module.Basis (Fin r) F W := Module.finBasis F W
  let B : Matrix (Fin r) (Fin n) F := Matrix.of fun t => (b t : Fin n → F)
  let coord : (Fin n → F) → (Fin r → F) := fun v =>
    if h : v ∈ W then fun t => b.repr ⟨v, h⟩ t else 0
  let P : Depth3Circuit F r k := fun i =>
    ⟨(C i).coeff, (C i).forms.map fun ℓ => ⟨coord ℓ.coeffs, ℓ.const⟩⟩
  have hform : ∀ i, ∀ ℓ ∈ (C i).forms, LinForm.subst B ⟨coord ℓ.coeffs, ℓ.const⟩ = ℓ := by
    intro i ℓ hℓ
    have hmem : ℓ.coeffs ∈ W :=
      Submodule.subset_span ((mem_linearParts C _).mpr ⟨i, ℓ, hℓ, rfl⟩)
    obtain ⟨cs, cn⟩ := ℓ
    simp only [LinForm.subst, LinForm.mk.injEq, and_true]
    funext j
    have hsum := congrArg (fun w : W => (w : Fin n → F) j) (b.sum_repr ⟨cs, hmem⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hsum
    simp only [coord, hmem, ↓reduceDIte, B, Matrix.of_apply]
    exact hsum
  have hvalidC : C = P.subst B := by
    funext i
    obtain ⟨g, hg⟩ : ∃ g, C i = g := ⟨_, rfl⟩
    simp only [subst, MulGate.subst, P, List.map_map]
    have hl : (C i).forms.map (LinForm.subst B ∘ fun ℓ => (⟨coord ℓ.coeffs, ℓ.const⟩ : LinForm F r))
        = (C i).forms := by
      conv_rhs => rw [← List.map_id (C i).forms]
      exact List.map_congr_left fun ℓ hℓ => hform i ℓ hℓ
    rw [hl]
  have hrows : LinearIndependent F B.row := by
    have hli := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    convert hli using 1
    funext t
    ext j
    rfl
  obtain ⟨Y, hY⟩ := exists_right_inverse_of_rows B hrows
  exact ⟨⟨r, P, B, Y⟩, ⟨hvalidC, hY⟩, rfl⟩

/-! ## Section 3: The Deterministic Identity Test -/

/-- **The Kayal–Saxena-style white-box identity test.** Given a circuit `C`, a set `S ⊆ F` of
evaluation points, and a rank certificate, check the certificate; if it is valid, test the
reduced circuit on the grid `Sʳ`, and otherwise test `C` on the grid `Sⁿ`. -/
def ks07IsZero [Field F] [DecidableEq F] (C : Depth3Circuit F n k) (S : Finset F)
    (cert : RankCert F n k) : Bool :=
  if cert.Valid C then cert.P.gridZero S else C.gridZero S

/-- **Soundness and completeness:** for every degree-`d` circuit, every `S` with `|S| > d`, and
every certificate (valid or not), `ks07IsZero` accepts iff `C` computes the zero polynomial. -/
theorem ks07_pit_sound_and_complete [Field F] [DecidableEq F] (C : Depth3Circuit F n k)
    (S : Finset F) (cert : RankCert F n k) (d : Nat) (hd : C.DegreeLE d) (hS : d < S.card) :
    ks07IsZero C S cert = true ↔ C.evalPoly = 0 := by
  unfold ks07IsZero
  split_ifs with hv
  · rw [gridZero_iff cert.P S d ((RankCert.degreeLE_of_valid hv d).mp hd) hS,
      RankCert.zero_iff_of_valid hv]
  · exact gridZero_iff C S d hd hS

/-- Over a field with more than `d` elements there is an evaluation set of size `d + 1`, so the
test applies to every degree-`d` circuit (this covers every infinite field and every finite field
with `|F| > d`). -/
theorem exists_evalSet [Field F] (d : Nat) (hF : d < Nat.card F) [Finite F] :
    ∃ S : Finset F, d < S.card := by
  have : Fintype F := Fintype.ofFinite F
  refine ⟨Finset.univ, ?_⟩
  rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]

/-! ## Section 4: Operation Counts -/

/-- Field operations to evaluate a circuit directly: each form costs `2 n + 1` operations, each
gate one more multiplication per form and one for its coefficient. -/
def evalCost (C : Depth3Circuit F n k) : Nat :=
  ∑ i, ((C i).forms.length * (2 * n + 1) + 1)

/-- Field operations performed by the grid evaluations of `ks07IsZero`. -/
def ks07OpsCount [Field F] [DecidableEq F] (C : Depth3Circuit F n k) (S : Finset F)
    (cert : RankCert F n k) : Nat :=
  if cert.Valid C then S.card ^ cert.r * cert.P.evalCost else S.card ^ n * C.evalCost

/-- The evaluation cost of a degree-`d` circuit is at most `k · (d · (2 n + 1) + 1)`. -/
theorem evalCost_le (C : Depth3Circuit F n k) (d : Nat) (hd : C.DegreeLE d) :
    C.evalCost ≤ k * (d * (2 * n + 1) + 1) := by
  unfold evalCost
  calc ∑ i, ((C i).forms.length * (2 * n + 1) + 1) ≤ ∑ _i : Fin k, (d * (2 * n + 1) + 1) :=
        Finset.sum_le_sum fun i _ => by have := hd i; gcongr
    _ = k * (d * (2 * n + 1) + 1) := by simp

/-- **Operation bound:** with a valid certificate on `r ≤ R` reduced variables, the grid phase of
`ks07IsZero` uses at most `|S|^R · k · (d · (2 R + 1) + 1)` field operations. -/
theorem ks07_pit_ops_bound [Field F] [DecidableEq F] (C : Depth3Circuit F n k) (S : Finset F)
    (cert : RankCert F n k) (d R : Nat) (hd : C.DegreeLE d) (hv : cert.Valid C)
    (hR : cert.r ≤ R) (hS : 1 ≤ S.card) :
    ks07OpsCount C S cert ≤ S.card ^ R * (k * (d * (2 * R + 1) + 1)) := by
  unfold ks07OpsCount
  simp only [hv, ↓reduceIte]
  have hPd := (RankCert.degreeLE_of_valid hv d).mp hd
  have h1 : S.card ^ cert.r ≤ S.card ^ R := Nat.pow_le_pow_right hS hR
  have h2 := evalCost_le cert.P d hPd
  have h3 : k * (d * (2 * cert.r + 1) + 1) ≤ k * (d * (2 * R + 1) + 1) := by gcongr
  exact Nat.mul_le_mul h1 (h2.trans h3)

/-- **Rank-sensitive cost:** every circuit has a certificate for which the test is correct and
its grid phase uses at most `|S|^{rank C} · k · (d · (2 rank C + 1) + 1)` operations. -/
theorem ks07_pit_rank_cost [Field F] [DecidableEq F] (C : Depth3Circuit F n k) (S : Finset F)
    (d : Nat) (hd : C.DegreeLE d) (hS : d < S.card) :
    ∃ cert : RankCert F n k, (ks07IsZero C S cert = true ↔ C.evalPoly = 0) ∧
      ks07OpsCount C S cert ≤ S.card ^ C.rank * (k * (d * (2 * C.rank + 1) + 1)) := by
  obtain ⟨cert, hv, hr⟩ := ks07_rankCert_exists C
  exact ⟨cert, ks07_pit_sound_and_complete C S cert d hd hS,
    ks07_pit_ops_bound C S cert d C.rank hd hv hr.le (by omega)⟩

/-- **Cost for simple minimal identities:** if `C` is a simple minimal zero identity of degree
`d`, its rank certificate gives a grid phase with at most
`|S|^{ks07RankBound k d} · k · (d · (2 ks07RankBound k d + 1) + 1)` operations. For `k = 2` this is
a single evaluation per gate. -/
theorem ks07_pit_simple_minimal_cost [Field F] [DecidableEq F] (C : Depth3Circuit F n k)
    (S : Finset F) (d : Nat) (hd : C.DegreeLE d) (hS : d < S.card) (hSim : C.IsSimple)
    (hM : C.IsMinimal) :
    ∃ cert : RankCert F n k, ks07IsZero C S cert = true ∧
      ks07OpsCount C S cert ≤
        S.card ^ ks07RankBound k d * (k * (d * (2 * ks07RankBound k d + 1) + 1)) := by
  obtain ⟨cert, hv, hr⟩ := ks07_rankCert_exists C
  refine ⟨cert, (ks07_pit_sound_and_complete C S cert d hd hS).mpr hM.1, ?_⟩
  exact ks07_pit_ops_bound C S cert d _ hd hv
    (hr.trans_le (ks07_simple_minimal_rank_bound C d hSim hM hd)) (by omega)

/-- **Quasi-polynomial cost for simple minimal `ΣΠΣ(3, d)` identities:** with the logarithmic
rank bound, the grid phase uses at most `|S|^R · 3 · (d · (2R + 1) + 1)` operations for
`R = 3 ⌊log₂ d⌋ + 5`, i.e. `d^{O(log d)}` operations when `|S| = d + 1`. -/
theorem ks07_pit_three_cost [Field F] [DecidableEq F] (C : Depth3Circuit F n 3) (S : Finset F)
    (d : Nat) (hd : C.DegreeLE d) (hS : d < S.card) (hSim : C.IsSimple) (hM : C.IsMinimal) :
    ∃ cert : RankCert F n 3, ks07IsZero C S cert = true ∧
      ks07OpsCount C S cert ≤
        S.card ^ (3 * Nat.log 2 d + 5) * (3 * (d * (2 * (3 * Nat.log 2 d + 5) + 1) + 1)) := by
  obtain ⟨cert, hv, hr⟩ := ks07_rankCert_exists C
  refine ⟨cert, (ks07_pit_sound_and_complete C S cert d hd hS).mpr hM.1, ?_⟩
  exact ks07_pit_ops_bound C S cert d _ hd hv
    ((hr.trans_le (ks07_simple_minimal_rank_bound C d hSim hM hd)).trans
      (ks07RankBound_three_le d)) (by omega)

/-! ## Section 5: Why Minimality Is Needed -/

/-- **Non-minimal counterexample:** for every `n` there is a simple `ΣΠΣ(4)` zero identity of
degree `n` whose rank is `n`. Its rank grows linearly in the degree, so no bound sublinear in `d`
holds for simple circuits without minimality; its minimal pieces are not simple. -/
theorem ks07_nonminimal_unbounded_rank [Field F] (n : Nat) :
    ∃ C : Depth3Circuit F n 4, C.IsSimple ∧ C.evalPoly = 0 ∧ ¬ C.IsMinimal ∧ C.rank = n :=
  ⟨simpleNotMinimal F n, ks07_simple_not_minimal_rank⟩

/-- **Non-simple counterexample:** for every `n` there is a minimal `ΣΠΣ(2)` zero identity of
rank `n`, whereas simple minimal `ΣΠΣ(2)` identities have rank `0`. -/
theorem ks07_nonsimple_unbounded_rank [Field F] (n : Nat) :
    ∃ C : Depth3Circuit F n 2, C.IsMinimal ∧ C.rank = n :=
  ⟨minimalNotSimple F n, ks07_minimal_not_simple_rank⟩

end Depth3Circuit

/-! ## Section 6: Exact Polynomial-Time Identity Testing for `ΣΠΣ(2)` -/

namespace LinForm

variable {F : Type} {n : Nat}

/-- The first index carrying a nonzero entry of `v`, if any. -/
def firstNZ [Zero F] [DecidableEq F] (v : Fin n → F) : Option (Fin n) :=
  (List.finRange n).find? fun i => v i ≠ 0

/-- The entry at the index returned by `firstNZ` is nonzero. -/
theorem firstNZ_some [Zero F] [DecidableEq F] {v : Fin n → F} {i : Fin n}
    (h : firstNZ v = some i) : v i ≠ 0 := by
  unfold firstNZ at h
  simpa using List.find?_some h

/-- If `firstNZ` finds nothing, the vector is zero. -/
theorem firstNZ_none [Zero F] [DecidableEq F] {v : Fin n → F} (h : firstNZ v = none) : v = 0 := by
  unfold firstNZ at h
  funext i
  simpa using List.find?_eq_none.mp h i (List.mem_finRange i)

/-- Scaling by a nonzero scalar does not move the first nonzero entry. -/
theorem firstNZ_smul [Field F] [DecidableEq F] (v : Fin n → F) {u : F} (hu : u ≠ 0) :
    firstNZ (u • v) = firstNZ v := by
  unfold firstNZ
  congr 1
  funext i
  simp [hu]

/-- The form `u · ℓ`. -/
def scale [Mul F] (u : F) (ℓ : LinForm F n) : LinForm F n :=
  ⟨fun i => u * ℓ.coeffs i, u * ℓ.const⟩

/-- The polynomial of `u · ℓ` is `C u * ℓ`. -/
theorem toPoly_scale [CommSemiring F] (u : F) (ℓ : LinForm F n) :
    (scale u ℓ).toPoly = MvPolynomial.C u * ℓ.toPoly := by
  simp [scale, toPoly, mul_add, Finset.mul_sum, mul_assoc]

/-- Normalization of a form: divide by its first nonzero linear coefficient (constant forms are
left unchanged). Computable over a field with decidable equality. -/
def normalize [Field F] [DecidableEq F] (ℓ : LinForm F n) : LinForm F n :=
  (firstNZ ℓ.coeffs).elim ℓ fun i => scale (ℓ.coeffs i)⁻¹ ℓ

/-- The scalar extracted by normalization: the first nonzero linear coefficient, or the constant
term of a constant form. -/
def lead [Field F] [DecidableEq F] (ℓ : LinForm F n) : F :=
  (firstNZ ℓ.coeffs).elim ℓ.const fun i => ℓ.coeffs i

/-- A nonconstant form is a nonzero multiple of its normalization. -/
theorem normalize_eq_scale [Field F] [DecidableEq F] (ℓ : LinForm F n) (hℓ : ℓ.coeffs ≠ 0) :
    ∃ i, firstNZ ℓ.coeffs = some i ∧ normalize ℓ = scale (ℓ.coeffs i)⁻¹ ℓ ∧ lead ℓ = ℓ.coeffs i := by
  cases h : firstNZ ℓ.coeffs with
  | none => exact absurd (firstNZ_none h) hℓ
  | some i => exact ⟨i, rfl, by simp [normalize, h], by simp [lead, h]⟩

/-- Normalization is invariant under nonzero scaling of a nonconstant form. -/
theorem normalize_scale [Field F] [DecidableEq F] (ℓ : LinForm F n) (hℓ : ℓ.coeffs ≠ 0) {u : F}
    (hu : u ≠ 0) : normalize (scale u ℓ) = normalize ℓ := by
  have hc : (scale u ℓ).coeffs = u • ℓ.coeffs := by
    funext i
    simp [scale]
  obtain ⟨i, hi, hN, -⟩ := normalize_eq_scale ℓ hℓ
  have hi' : firstNZ (scale u ℓ).coeffs = some i := by rw [hc, firstNZ_smul _ hu, hi]
  have hli := firstNZ_some hi
  simp only [normalize, hi, hi', Option.elim_some]
  simp only [scale, LinForm.mk.injEq]
  constructor
  · funext j
    field_simp
  · field_simp

/-- The normalization of a nonconstant form is nonconstant. -/
theorem normalize_coeffs_ne_zero [Field F] [DecidableEq F] (ℓ : LinForm F n) (hℓ : ℓ.coeffs ≠ 0) :
    (normalize ℓ).coeffs ≠ 0 := by
  obtain ⟨i, hi, hN, -⟩ := normalize_eq_scale ℓ hℓ
  rw [hN]
  intro h0
  have := congrFun h0 i
  simp only [scale, Pi.zero_apply, mul_eq_zero, inv_eq_zero] at this
  rcases this with h | h <;> exact firstNZ_some hi h

/-- Normalization is idempotent on nonconstant forms. -/
theorem normalize_normalize [Field F] [DecidableEq F] (ℓ : LinForm F n) (hℓ : ℓ.coeffs ≠ 0) :
    normalize (normalize ℓ) = normalize ℓ := by
  obtain ⟨i, hi, hN, -⟩ := normalize_eq_scale ℓ hℓ
  rw [hN, normalize_scale ℓ hℓ (inv_ne_zero (firstNZ_some hi)), hN]

/-- Every form factors as `C (lead ℓ) * N(ℓ)`, where `N(ℓ)` is the normalized form for nonconstant
`ℓ` and `1` for constant `ℓ`. -/
theorem toPoly_eq_lead_mul [Field F] [DecidableEq F] (ℓ : LinForm F n) :
    ℓ.toPoly = MvPolynomial.C (lead ℓ) * (if ℓ.coeffs = 0 then 1 else (normalize ℓ).toPoly) := by
  split_ifs with h
  · have hl : lead ℓ = ℓ.const := by
      cases hf : firstNZ ℓ.coeffs with
      | none => simp [lead, hf]
      | some i => exact absurd (by rw [h]; rfl) (firstNZ_some hf)
    simp [toPoly, h, hl]
  · obtain ⟨i, hi, hN, hl⟩ := normalize_eq_scale ℓ h
    rw [hN, hl, toPoly_scale, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (firstNZ_some hi), map_one,
      one_mul]

/-- Two nonconstant forms with associated normalizations have equal normalizations. -/
theorem normalize_eq_of_associated [Field F] [DecidableEq F] {a b : LinForm F n}
    (ha : a.coeffs ≠ 0) (hb : b.coeffs ≠ 0)
    (h : Associated (normalize a).toPoly (normalize b).toPoly) : normalize a = normalize b := by
  obtain ⟨u, hu, hc, hk⟩ := Depth3Circuit.forms_proportional h
  have hgen : ∀ x y : LinForm F n, y.coeffs = u • x.coeffs → y.const = u * x.const →
      y = scale u x := by
    intro x y h1 h2
    cases y
    simp only at h1 h2
    simp only [scale, LinForm.mk.injEq]
    exact ⟨by rw [h1]; rfl, h2⟩
  have hscale : normalize b = scale u (normalize a) := hgen _ _ hc hk
  rw [← normalize_normalize b hb, hscale, normalize_scale _ (normalize_coeffs_ne_zero a ha) hu,
    normalize_normalize a ha]

end LinForm

namespace Depth3Circuit

variable {F : Type} {n : Nat}

/-- The normalized nonconstant forms of a gate. -/
def normForms [Field F] [DecidableEq F] (g : MulGate F n) : List (LinForm F n) :=
  (g.forms.filter fun ℓ => ℓ.coeffs ≠ 0).map LinForm.normalize

/-- The scalar of a gate: its coefficient times the leads of all its forms. -/
def gateScalar [Field F] [DecidableEq F] (g : MulGate F n) : F :=
  g.coeff * (g.forms.map LinForm.lead).prod

/-- Factorization of a product of forms into a scalar and normalized nonconstant forms. -/
theorem prod_forms_factor [Field F] [DecidableEq F] (l : List (LinForm F n)) :
    (l.map LinForm.toPoly).prod = MvPolynomial.C (l.map LinForm.lead).prod *
      (((l.filter fun ℓ => ℓ.coeffs ≠ 0).map LinForm.normalize).map LinForm.toPoly).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, a.toPoly_eq_lead_mul, List.map_cons, List.prod_cons,
      map_mul]
    by_cases ha : a.coeffs = 0
    · have hf : (a :: l).filter (fun ℓ => ℓ.coeffs ≠ 0) = l.filter (fun ℓ => ℓ.coeffs ≠ 0) := by
        simp [ha]
      rw [hf, ite_eq_left_of_eq_true _ _ (eq_true ha)]
      ring
    · have hf : (a :: l).filter (fun ℓ => ℓ.coeffs ≠ 0) =
          a :: l.filter (fun ℓ => ℓ.coeffs ≠ 0) := by
        simp [ha]
      rw [hf, ite_eq_right_of_eq_false _ _ (eq_false ha), List.map_cons, List.map_cons, List.prod_cons]
      ring

/-- **Gate factorization:** `T = C (gateScalar T) * ∏ (normalized nonconstant forms of T)`. -/
theorem gate_factor [Field F] [DecidableEq F] (g : MulGate F n) :
    g.toPoly = MvPolynomial.C (gateScalar g) * ((normForms g).map LinForm.toPoly).prod := by
  rw [MulGate.toPoly, prod_forms_factor, ← mul_assoc, ← map_mul]
  rfl

/-- Every normalized form of a gate is the normalization of a nonconstant form. -/
theorem mem_normForms [Field F] [DecidableEq F] {g : MulGate F n} {x : LinForm F n}
    (hx : x ∈ normForms g) : ∃ a ∈ g.forms, a.coeffs ≠ 0 ∧ x = LinForm.normalize a := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
  exact ⟨a, ha1, by simpa using ha2, rfl⟩

/-- Every normalized form of a gate is irreducible. -/
theorem irreducible_of_mem_normForms [Field F] [DecidableEq F] {g : MulGate F n}
    {x : LinForm F n} (hx : x ∈ normForms g) : Irreducible x.toPoly := by
  obtain ⟨a, -, ha, rfl⟩ := mem_normForms hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (LinForm.normalize_coeffs_ne_zero a ha)
  exact LinForm.irreducible_toPoly _ i hi

/-- The product of the normalized forms of a gate is nonzero. -/
theorem prod_normForms_ne_zero [Field F] [DecidableEq F] (g : MulGate F n) :
    ((normForms g).map LinForm.toPoly).prod ≠ 0 := by
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨x, hx, hx0⟩ := List.mem_map.mp h0
  exact (irreducible_of_mem_normForms hx).ne_zero hx0

/-- **Exact deterministic identity test for `ΣΠΣ(2)`:** `T₁ + T₂ ≡ 0` iff both gate scalars vanish,
or the scalars cancel and the multisets of normalized nonconstant forms coincide. Computable over
any field with decidable equality. -/
def ks2IsZero [Field F] [DecidableEq F] (C : Depth3Circuit F n 2) : Bool :=
  decide ((gateScalar (C 0) = 0 ∧ gateScalar (C 1) = 0) ∨
    (gateScalar (C 0) + gateScalar (C 1) = 0 ∧
      (normForms (C 0) : Multiset (LinForm F n)) = normForms (C 1)))

/-- **Soundness and completeness of the `ΣΠΣ(2)` test** over every field: by unique factorization in
`F[x₁, …, xₙ]`, `ks2IsZero C = true ↔ C ≡ 0`. -/
theorem ks2_pit_sound_and_complete [Field F] [DecidableEq F] (C : Depth3Circuit F n 2) :
    ks2IsZero C = true ↔ C.evalPoly = 0 := by
  have hpoly : C.evalPoly =
      MvPolynomial.C (gateScalar (C 0)) * ((normForms (C 0)).map LinForm.toPoly).prod +
        MvPolynomial.C (gateScalar (C 1)) * ((normForms (C 1)).map LinForm.toPoly).prod := by
    rw [evalPoly, Fin.sum_univ_two, gate_factor, gate_factor]
  set κ0 := gateScalar (C 0)
  set κ1 := gateScalar (C 1)
  set P0 := ((normForms (C 0)).map LinForm.toPoly).prod with hP0
  set P1 := ((normForms (C 1)).map LinForm.toPoly).prod with hP1
  have hP0ne : P0 ≠ 0 := prod_normForms_ne_zero _
  have hP1ne : P1 ≠ 0 := prod_normForms_ne_zero _
  unfold ks2IsZero
  rw [decide_eq_true_iff, hpoly]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨hsum, hms⟩)
    · rw [show κ0 = 0 from h0, show κ1 = 0 from h1, map_zero, zero_mul, zero_mul, add_zero]
    · have hP : P0 = P1 := by
        rw [hP0, hP1]
        exact ((Multiset.coe_eq_coe.mp hms).map _).prod_eq
      rw [hP, ← add_mul, ← map_add, show κ0 + κ1 = 0 from hsum, map_zero, zero_mul]
  · intro h
    by_cases hκ0 : κ0 = 0
    · left
      refine ⟨hκ0, ?_⟩
      rw [hκ0, map_zero, zero_mul, zero_add] at h
      rcases mul_eq_zero.mp h with h' | h'
      · exact MvPolynomial.C_eq_zero.mp h'
      · exact absurd h' hP1ne
    · right
      have hκ1 : κ1 ≠ 0 := by
        intro hκ1
        rw [hκ1, map_zero, zero_mul, add_zero] at h
        rcases mul_eq_zero.mp h with h' | h'
        · exact hκ0 (MvPolynomial.C_eq_zero.mp h')
        · exact hP0ne h'
      have hP1eq : P1 = P0 * MvPolynomial.C (-(κ0 * κ1⁻¹)) := by
        have h1 : MvPolynomial.C κ1 * P1 = -(MvPolynomial.C κ0 * P0) := eq_neg_of_add_eq_zero_right h
        have h2 : MvPolynomial.C κ1⁻¹ * (MvPolynomial.C κ1 * P1) =
            MvPolynomial.C κ1⁻¹ * -(MvPolynomial.C κ0 * P0) := by rw [h1]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ1, map_one, one_mul] at h2
        rw [h2, map_neg, map_mul]
        ring
      have hassoc : Associated P0 P1 := by
        rw [hP1eq]
        exact associated_mul_unit_right _ _
          ((Ne.isUnit (neg_ne_zero.mpr (mul_ne_zero hκ0 (inv_ne_zero hκ1)))).map MvPolynomial.C)
      have hrel := UniqueFactorizationMonoid.factors_unique
        (f := Multiset.map LinForm.toPoly (normForms (C 0) : Multiset (LinForm F n)))
        (g := Multiset.map LinForm.toPoly (normForms (C 1) : Multiset (LinForm F n)))
        (by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
          exact irreducible_of_mem_normForms (Multiset.mem_coe.mp hy))
        (by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
          exact irreducible_of_mem_normForms (Multiset.mem_coe.mp hy))
        (by simpa [hP0, hP1] using hassoc)
      rw [Multiset.rel_map] at hrel
      have hms : (normForms (C 0) : Multiset (LinForm F n)) = normForms (C 1) := by
        refine Multiset.rel_eq.mp (hrel.mono fun a ha b hb hab => ?_)
        obtain ⟨a', -, ha', rfl⟩ := mem_normForms (Multiset.mem_coe.mp ha)
        obtain ⟨b', -, hb', rfl⟩ := mem_normForms (Multiset.mem_coe.mp hb)
        exact LinForm.normalize_eq_of_associated ha' hb' hab
      refine ⟨?_, hms⟩
      have hP : P0 = P1 := by
        rw [hP0, hP1]
        exact ((Multiset.coe_eq_coe.mp hms).map _).prod_eq
      rw [hP, ← add_mul, ← map_add] at h
      rcases mul_eq_zero.mp h with h' | h'
      · exact MvPolynomial.C_eq_zero.mp h'
      · exact absurd h' hP1ne

/-- A model count of the work done by `ks2IsZero` on a circuit with `n` variables and gates with
at most `d` forms: normalizing `2d` forms (`n + 2` operations each), two scalar products of at most
`d + 1` factors, and a multiset comparison of at most `d²` pairs of forms (`n + 1` comparisons
each). -/
def ks2OpsCount (n d : Nat) : Nat :=
  2 * d * (n + 2) + 2 * (d + 1) + d * d * (n + 1)

/-- The model count of `ks2IsZero` is polynomial: at most `4 (n + 2) (d + 1)²`. -/
theorem ks2OpsCount_le (n d : Nat) : ks2OpsCount n d ≤ 4 * (n + 2) * (d + 1) ^ 2 := by
  unfold ks2OpsCount
  nlinarith [Nat.zero_le n, Nat.zero_le d, Nat.zero_le (n * d), Nat.zero_le (n * d * d)]

end Depth3Circuit

end PNP.KS07Depth3

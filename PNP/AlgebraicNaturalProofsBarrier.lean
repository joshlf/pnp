/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicNaturalProofsCore
import PNP.NaturalProofsBarrier
import PNP.Depth3TC0AndPRFFrontier
import PNP.RazborovUnprovabilityBarrier
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Field.ZMod

/-!
# Algebraic Natural Proofs Barrier (`Forbes–Shpilka–Volk 2018`, `Grochow–Kumar–Saks–Saraf 2017`, `ECCC TR18-064`)

This file formalizes the **Algebraic Natural Proofs Barrier** and unifies it with Boolean
Natural Proofs, unconditional partition-matrix rank lower bounds, and the Four-Barriers
unification:

1. **Algebraic Natural Proofs (`AlgNaturalProof`):**
   A distinguisher polynomial `D : MvPolynomial (MonomialBound n d) F` on coefficient vectors
   of `n`-variate degree-`≤ d` polynomials that is:
   - **Non-Zero (Zariski-Large):** `D ≠ 0`;
   - **Useful against `C`:** `∀ P ∈ C, P.totalDegree ≤ d → D(coeffVec P) = 0`;
   - **Constructive in `D_class`:** `D ∈ D_class` (e.g., `VP`-size algebraic circuits).
2. **Succinct Hitting Sets & Algebraic Natural Proofs Barrier (`algebraic_natural_proofs_barrier`):**
   If `C` admits a `SuccinctHittingSet` for `D_class`, then no `D_class`-constructive
   algebraic natural proof exists against `C`, yielding both an unconditional barrier for
   `VP` (`vp_algebraic_natural_proofs_barrier`) and the **Win–Win PIT Dichotomy**
   (`alg_natural_proof_iff_no_universal_hitting_set`,
   `alg_natural_proof_or_finite_hitting_set_dichotomy`).
3. **Finite-Field Zariski-vs-Boolean Density Bridge (`algNaturalProof_dense_over_zmod`):**
   Over finite prime fields `ZMod p` (`p > deg D`), `Schwartz–Zippel` shows every nonzero
   algebraic natural proof accepts at least `(1 - deg(D)/p)` of all coefficient vectors,
   directly implying Boolean `LargeCoeffDensity` (`≥ 1/2` when `p ≥ 2 * (deg(D) + 1)`).
4. **Evasion & Five-Barriers Grand Synthesis (`five_barriers_p_vs_np_and_vp_synthesis`):**
   Explicit coefficient-sparse hard properties evade low-degree algebraic natural proofs,
   and all five barriers (Relativization, Boolean Natural Proofs, Algebrization,
   Bounded-Arithmetic Unprovability, and Algebraic Natural Proofs) unite cleanly alongside
   explicit unconditional rank lower bounds.
-/

namespace PNP.AlgebraicNaturalProofs

open PNP.AlgebraicNaturalProofsCore

/-! ## Section 1: Algebraic Natural Proofs, Succinct Hitting Sets, and the VP Barrier -/

/-- A degree-`d`-restricted polynomial class `PolyClass F n` is simply a subset of `MvPolynomial (Fin n) F`. -/
abbrev PolyClass (F : Type) [CommSemiring F] (n : Nat) : Type :=
  Set (MvPolynomial (Fin n) F)

/-- A distinguisher class over coefficient space `MonomialBound n d`. -/
abbrev DistinguisherClass (F : Type) [CommSemiring F] (n d : Nat) : Type :=
  Set (MvPolynomial (MonomialBound n d) F)

/-- Formal property of `n`-variate degree-`≤ d` polynomials. -/
abbrev AlgPolyProp (F : Type) [CommSemiring F] (n : Nat) : Type :=
  MvPolynomial (Fin n) F → Prop

/-- Explicit Algebraic Natural Proof (`AlgNaturalProof`) in the sense of
Forbes–Shpilka–Volk (2018) and Grochow–Kumar–Saks–Saraf (2017):
a coefficient-space polynomial `distinguisher : MvPolynomial (MonomialBound n d) F`
that is nonzero (Zariski-dense), vanishes on every bounded-degree polynomial in `C`
(useful against `C`), and belongs to the constructive circuit class `D_class`. -/
structure AlgNaturalProof (F : Type) [CommSemiring F] (n d : Nat)
    (C : PolyClass F n) (D_class : DistinguisherClass F n d) where
  -- Polynomial acting on coefficient vectors `MonomialBound n d → F`.
  distinguisher : MvPolynomial (MonomialBound n d) F
  -- Zariski-largeness: `distinguisher` is not the zero polynomial.
  nonZero : distinguisher ≠ 0
  -- Usefulness: `distinguisher` vanishes on every degree-`≤ d` polynomial in `C`.
  useful : ∀ P ∈ C, P.totalDegree ≤ d → MvPolynomial.eval (coeffVec n d P) distinguisher = 0
  -- Constructiveness: `distinguisher` lies in the low-complexity class `D_class`.
  constructive : distinguisher ∈ D_class

/-- Class of `2 * k`-variate polynomials computable by a `SetMultilinearCirc` of size `≤ r`. -/
def SetMultilinearSizeClass (F : Type) [CommSemiring F] (k r : Nat) : PolyClass F (2 * k) :=
  { P | ∃ C : SetMultilinearCirc F k, C.size ≤ r ∧ C.toMvPoly = P }

/-- Class of `2 * (8 * k)`-variate polynomials computable by a `Depth3SPS` circuit of top fan-in `≤ s`
and product degree bound `≤ 2 * k`. -/
def HomogDepth3SizeClass (F : Type) [CommSemiring F] (k s : Nat) : PolyClass F (2 * (8 * k)) :=
  { P | ∃ C : Depth3SPS F (2 * (8 * k)),
      C.size ≤ s ∧ C.HasProdDegreeBound (2 * k) ∧ C.toMvPoly = P }

/-- Concrete instantiation of `AlgNaturalProof` via `Core.rankMethod_is_algebraic_natural_proof`:
the `(r + 1) × (r + 1)` minor determinant `minorDetDAG` is a certified `AlgNaturalProof`
against `SetMultilinearSizeClass F k r` inside polynomial-size `AlgCircuitClass`. -/
noncomputable def setMultilinearRank_algNaturalProof (F : Type) [Field F] (k d r : Nat)
    (hr : r + 1 ≤ 2 ^ k) (hd : 2 * k ≤ d) :
    AlgNaturalProof F (2 * k) d
      (SetMultilinearSizeClass F k r)
      (AlgCircuitClass F (monomialDim (2 * k) d)
        (4 * (r + 1) ^ 4 + 5 * (r + 1) ^ 3 + (r + 1) ^ 2 + 2) (r + 1)) :=
  let h := rankMethod_is_algebraic_natural_proof F k d r hr hd
  { distinguisher := (minorDetDAG F k d r hr hd).toMvPoly
    nonZero := h.2.2.1
    useful := by
      rintro P ⟨C, hC, rfl⟩ _
      exact h.2.2.2 C hC
    constructive := h.1 }

/-- A finite **Succinct Hitting Set** (`SuccinctHittingSet`) for distinguisher class `D_class`
inside polynomial class `C`: a list of polynomials `H ⊆ C` of total degree `≤ d` such that
every nonzero distinguisher `D ∈ D_class` evaluates to a nonzero scalar on at least one `P ∈ H`. -/
structure SuccinctHittingSet (F : Type) [CommSemiring F] (n d : Nat)
    (C : PolyClass F n) (D_class : DistinguisherClass F n d) where
  -- Explicit finite list of witness polynomials (or algebraic PRG evaluations).
  points : List (MvPolynomial (Fin n) F)
  -- Succinctness / soundness: every hitting-set polynomial lies in `C`.
  inClass : ∀ P ∈ points, P ∈ C
  -- Degree bound matching the coefficient-vector space `MonomialBound n d`.
  degBound : ∀ P ∈ points, P.totalDegree ≤ d
  -- Hitting property against all nonzero distinguishers in `D_class`.
  hits : ∀ D ∈ D_class, D ≠ 0 →
    ∃ P ∈ points, MvPolynomial.eval (coeffVec n d P) D ≠ 0

/-- Indexed algebraic PRG / succinct hitting-set generator family `t → MvPolynomial (Fin n) F`. -/
structure AlgebraicPRG (F : Type) [CommSemiring F] (n d : Nat)
    (C : PolyClass F n) (D_class : DistinguisherClass F n d) (t : Nat) where
  -- Explicit polynomial generator map `seed ↦ G(seed) ∈ C`.
  gen : Fin t → MvPolynomial (Fin n) F
  -- Every generated polynomial belongs to `C`.
  inClass : ∀ s : Fin t, gen s ∈ C
  -- Every generated polynomial has total degree at most `d`.
  degBound : ∀ s : Fin t, (gen s).totalDegree ≤ d
  -- Pseudorandom hitting guarantee against every nonzero distinguisher in `D_class`.
  fools : ∀ D ∈ D_class, D ≠ 0 →
    ∃ s : Fin t, MvPolynomial.eval (coeffVec n d (gen s)) D ≠ 0

/-- Convert an `AlgebraicPRG` of seed count `t` into a finite `SuccinctHittingSet`. -/
def AlgebraicPRG.toSuccinctHittingSet {F : Type} [CommSemiring F] {n d t : Nat}
    {C : PolyClass F n} {D_class : DistinguisherClass F n d}
    (G : AlgebraicPRG F n d C D_class t) : SuccinctHittingSet F n d C D_class where
  points := List.ofFn G.gen
  inClass := by
    intro P hP
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hP
    exact G.inClass s
  degBound := by
    intro P hP
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hP
    exact G.degBound s
  hits := by
    intro D hD hnz
    obtain ⟨s, hs⟩ := G.fools D hD hnz
    exact ⟨G.gen s, List.mem_ofFn.mpr ⟨s, rfl⟩, hs⟩

/-- Universal hitting-family condition (`UniversalHittingSet`): every nonzero distinguisher
`D ∈ D_class` fails to vanish identically on bounded-degree polynomials in `C`. -/
def UniversalHittingSet (F : Type) [CommSemiring F] (n d : Nat)
    (C : PolyClass F n) (D_class : DistinguisherClass F n d) : Prop :=
  ∀ D ∈ D_class, D ≠ 0 →
    ∃ P ∈ C, P.totalDegree ≤ d ∧ MvPolynomial.eval (coeffVec n d P) D ≠ 0

/-- Every finite `SuccinctHittingSet` induces a `UniversalHittingSet`. -/
theorem SuccinctHittingSet.toUniversal {F : Type} [CommSemiring F] {n d : Nat}
    {C : PolyClass F n} {D_class : DistinguisherClass F n d}
    (H : SuccinctHittingSet F n d C D_class) :
    UniversalHittingSet F n d C D_class := by
  intro D hD hnz
  obtain ⟨P, hP_mem, hP_hit⟩ := H.hits D hD hnz
  exact ⟨P, H.inClass P hP_mem, H.degBound P hP_mem, hP_hit⟩

/-- **Theorem 1A (Algebraic Natural Proofs Barrier, Forbes–Shpilka–Volk 2018 / GKSS 2017):**
If `C` admits a `SuccinctHittingSet` for distinguisher class `D_class`, then no
`D_class`-constructive algebraic natural proof exists against `C`. -/
theorem algebraic_natural_proofs_barrier {F : Type} [CommSemiring F] {n d : Nat}
    {C : PolyClass F n} {D_class : DistinguisherClass F n d}
    (H : SuccinctHittingSet F n d C D_class) :
    IsEmpty (AlgNaturalProof F n d C D_class) := by
  refine ⟨fun pi => ?_⟩
  obtain ⟨P, hP_mem, hP_hit⟩ := H.hits pi.distinguisher pi.constructive pi.nonZero
  exact hP_hit (pi.useful P (H.inClass P hP_mem) (H.degBound P hP_mem))

/-- **PRG Formulation of the Algebraic Natural Proofs Barrier:**
any `AlgebraicPRG` against `D_class` built inside `C` rules out `D_class`-constructive
algebraic natural proofs against `C`. -/
theorem algebraic_prg_precludes_alg_natural_proof {F : Type} [CommSemiring F] {n d t : Nat}
    {C : PolyClass F n} {D_class : DistinguisherClass F n d}
    (G : AlgebraicPRG F n d C D_class t) :
    ¬ Nonempty (AlgNaturalProof F n d C D_class) := by
  intro ⟨pi⟩
  exact (algebraic_natural_proofs_barrier G.toSuccinctHittingSet).false pi

/-- **VP Barrier Corollary:** specializing `C` to algebraic circuits of size `≤ S` (`VP` at
input size `n`, degree `≤ d`) and `D_class` to algebraic circuits of size `≤ S_D` and degree `≤ d_D`. -/
theorem vp_algebraic_natural_proofs_barrier {F : Type} [CommSemiring F]
    {n d S S_D d_D : Nat}
    (H : SuccinctHittingSet F n d (AlgCircuitClass F n S d)
      (AlgCircuitClass F (monomialDim n d) S_D d_D)) :
    IsEmpty (AlgNaturalProof F n d (AlgCircuitClass F n S d)
      (AlgCircuitClass F (monomialDim n d) S_D d_D)) :=
  algebraic_natural_proofs_barrier H

/-- **Theorem 1B (Win–Win Dichotomy, General Equivalence):**
Over any commutative semiring `F`, a `D_class`-constructive algebraic natural proof exists
against `C` if and only if `C` fails to form a `UniversalHittingSet` for `D_class`. -/
theorem alg_natural_proof_iff_no_universal_hitting_set {F : Type} [CommSemiring F] {n d : Nat}
    (C : PolyClass F n) (D_class : DistinguisherClass F n d) :
    Nonempty (AlgNaturalProof F n d C D_class) ↔ ¬ UniversalHittingSet F n d C D_class := by
  constructor
  · rintro ⟨pi⟩ huh
    obtain ⟨P, hPC, hPd, hne⟩ := huh pi.distinguisher pi.constructive pi.nonZero
    exact hne (pi.useful P hPC hPd)
  · intro hnot
    unfold UniversalHittingSet at hnot
    push Not at hnot
    obtain ⟨D, hD, hnz, hvanish⟩ := hnot
    exact ⟨{
      distinguisher := D
      nonZero := hnz
      useful := hvanish
      constructive := hD
    }⟩

/-- **Finite-Distinguisher Win–Win Dichotomy (`alg_natural_proof_or_finite_hitting_set_dichotomy`,
Forbes–Shpilka–Volk 2018 / Bläser–Ikenmeyer–Lysikov–Pandey–Schreyer `TR18-064`):**
Whenever the distinguisher class `D_class` is enumerated by a finite list `Ds` (e.g., over a
finite field `ZMod p`, or any finite circuit basis), EITHER there exists an `AlgNaturalProof`
against `C`, OR `C` admits a **finite** `SuccinctHittingSet` of size at most `Ds.length`! -/
theorem alg_natural_proof_or_finite_hitting_set_dichotomy {F : Type} [CommSemiring F] {n d : Nat}
    (C : PolyClass F n) (Ds : List (MvPolynomial (MonomialBound n d) F)) :
    Nonempty (AlgNaturalProof F n d C { D | D ∈ Ds }) ∨
      ∃ H : SuccinctHittingSet F n d C { D | D ∈ Ds }, H.points.length ≤ Ds.length := by
  by_cases hnp : Nonempty (AlgNaturalProof F n d C { D | D ∈ Ds })
  · exact Or.inl hnp
  · refine Or.inr ?_
    have huh : UniversalHittingSet F n d C { D | D ∈ Ds } := by
      by_contra hno
      exact hnp ((alg_natural_proof_iff_no_universal_hitting_set C { D | D ∈ Ds }).mpr hno)
    suffices hbuild : ∀ (L : List (MvPolynomial (MonomialBound n d) F)),
        (∀ D ∈ L, D ∈ Ds) →
        ∃ pts : List (MvPolynomial (Fin n) F),
          pts.length ≤ L.length ∧
          (∀ P ∈ pts, P ∈ C) ∧
          (∀ P ∈ pts, P.totalDegree ≤ d) ∧
          (∀ D ∈ L, D ≠ 0 → ∃ P ∈ pts, MvPolynomial.eval (coeffVec n d P) D ≠ 0) by
      obtain ⟨pts, hlen, hin, hdeg, hhits⟩ := hbuild Ds (fun _ h => h)
      exact ⟨{
        points := pts
        inClass := hin
        degBound := hdeg
        hits := fun D hD hnz => hhits D hD hnz
      }, hlen⟩
    intro L hL
    induction L with
    | nil =>
        refine ⟨[], by simp, ?_, ?_, ?_⟩
        · intro P hP; simp at hP
        · intro P hP; simp at hP
        · intro D hD; simp at hD
    | cons D tl ih =>
        obtain ⟨pts, hlen, hin, hdeg, hhits⟩ := ih fun D' hD' => hL D' (List.mem_cons_of_mem D hD')
        by_cases hnz : D = 0
        · subst hnz
          refine ⟨pts, Nat.le_trans hlen (Nat.le_succ _), hin, hdeg, ?_⟩
          intro D' hD' hD'nz
          rcases List.mem_cons.mp hD' with rfl | htl
          · exact absurd rfl hD'nz
          · exact hhits D' htl hD'nz
        · obtain ⟨P, hPC, hPd, hne⟩ := huh D (hL D List.mem_cons_self) hnz
          refine ⟨P :: pts, by simp; omega, ?_, ?_, ?_⟩
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | htl
            · exact hPC
            · exact hin Q htl
          · intro Q hQ
            rcases List.mem_cons.mp hQ with rfl | htl
            · exact hPd
            · exact hdeg Q htl
          · intro D' hD' hD'nz
            rcases List.mem_cons.mp hD' with rfl | htl
            · exact ⟨P, List.mem_cons_self, hne⟩
            · obtain ⟨Q, hQ_mem, hQ_hit⟩ := hhits D' htl hD'nz
              exact ⟨Q, List.mem_cons_of_mem P hQ_mem, hQ_hit⟩

/-- Separation corollary against restricted algebraic classes: `SetMultilinearSizeClass`
cannot admit any `SuccinctHittingSet` for `minorDetDAG`-sized circuits when `r + 1 ≤ 2 ^ k`. -/
theorem setMultilinear_no_succinct_hitting_set {F : Type} [Field F] {k d r : Nat}
    (hr : r + 1 ≤ 2 ^ k) (hd : 2 * k ≤ d) :
    IsEmpty (SuccinctHittingSet F (2 * k) d
      (SetMultilinearSizeClass F k r)
      (AlgCircuitClass F (monomialDim (2 * k) d)
        (4 * (r + 1) ^ 4 + 5 * (r + 1) ^ 3 + (r + 1) ^ 2 + 2) (r + 1))) :=
  ⟨fun H => (algebraic_natural_proofs_barrier H).false
    (setMultilinearRank_algNaturalProof F k d r hr hd)⟩

/-! ## Section 2: Finite-Field Schwartz–Zippel Zariski-to-Boolean Density Bridge -/

/-- Set of coefficient vectors `c : MonomialBound n d → ZMod p` where `D` evaluates to nonzero. -/
noncomputable def algNonZeroSet (n d p : Nat) [Fact p.Prime]
    (D : MvPolynomial (MonomialBound n d) (ZMod p)) :
    Finset (MonomialBound n d → ZMod p) :=
  Finset.univ.filter fun c => MvPolynomial.eval c D ≠ 0

/-- Set of coefficient vectors `c : MonomialBound n d → ZMod p` where `D` vanishes. -/
noncomputable def algZeroSet (n d p : Nat) [Fact p.Prime]
    (D : MvPolynomial (MonomialBound n d) (ZMod p)) :
    Finset (MonomialBound n d → ZMod p) :=
  Finset.univ.filter fun c => MvPolynomial.eval c D = 0

/-- Partition identity: `#algZeroSet + #algNonZeroSet = p ^ monomialDim n d`. -/
theorem algZeroSet_add_nonZeroSet_card (n d p : Nat) [Fact p.Prime]
    (D : MvPolynomial (MonomialBound n d) (ZMod p)) :
    (algZeroSet n d p D).card + (algNonZeroSet n d p D).card = p ^ monomialDim n d := by
  classical
  have hpart : (algZeroSet n d p D).card + (algNonZeroSet n d p D).card =
      (Finset.univ : Finset (MonomialBound n d → ZMod p)).card := by
    unfold algZeroSet algNonZeroSet
    simpa [not_not] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (MonomialBound n d → ZMod p)))
        (p := fun c => MvPolynomial.eval c D = 0))
  rw [hpart, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Exact **Schwartz–Zippel Zero-Count Bound** over `ZMod p`: for any nonzero distinguisher
`D : MvPolynomial (MonomialBound n d) (ZMod p)`,
`(algZeroSet n d p D).card * p ≤ D.totalDegree * p ^ monomialDim n d`. -/
theorem algZeroSet_card_mul_prime_le (n d p : Nat) [Fact p.Prime]
    {D : MvPolynomial (MonomialBound n d) (ZMod p)} (hD : D ≠ 0) :
    (algZeroSet n d p D).card * p ≤ D.totalDegree * p ^ monomialDim n d := by
  classical
  have hsz := MvPolynomial.schwartz_zippel_totalDegree (R := ZMod p)
    hD (Finset.univ : Finset (ZMod p))
  have hp_pos : (0 : ℚ≥0) < (p : ℚ≥0) := by
    exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hpi : (Fintype.piFinset fun _ : MonomialBound n d => (Finset.univ : Finset (ZMod p))).filter
      (fun f => D.eval f = 0) = algZeroSet n d p D := by
    ext f
    simp [algZeroSet]
  rw [hpi] at hsz
  have hsz' : ((algZeroSet n d p D).card : ℚ≥0) /
      ((p ^ monomialDim n d : Nat) : ℚ≥0) ≤ (D.totalDegree : ℚ≥0) / (p : ℚ≥0) := by
    simpa only [Finset.card_univ, Fintype.card_fin, ZMod.card, Nat.cast_pow] using hsz
  have hpow_pos : (0 : ℚ≥0) < ((p ^ monomialDim n d : Nat) : ℚ≥0) := by
    exact_mod_cast Nat.pow_pos (Fact.out : Nat.Prime p).pos
  have hmul : ((algZeroSet n d p D).card : ℚ≥0) * (p : ℚ≥0) ≤
      (D.totalDegree : ℚ≥0) * ((p ^ monomialDim n d : Nat) : ℚ≥0) := by
    exact (div_le_div_iff₀ hpow_pos hp_pos).mp hsz'
  exact_mod_cast hmul

/-- **Theorem 2A (Schwartz–Zippel Quantitative Zariski-to-Counting Density):**
Every nonzero distinguisher polynomial `D` over `ZMod p` (`[Fact p.Prime]`) of degree at most `d_D`
evaluates to nonzero on at least `(1 - d_D / p)` of all `p ^ N` coefficient vectors:
`p ^ monomialDim n d * (p - d_D) ≤ p * (algNonZeroSet n d p D).card`. -/
theorem algNaturalProof_dense_over_zmod (n d p : Nat) [Fact p.Prime]
    {D : MvPolynomial (MonomialBound n d) (ZMod p)} (hD : D ≠ 0)
    {d_D : Nat} (hdeg : D.totalDegree ≤ d_D) :
    p ^ monomialDim n d * (p - d_D) ≤ p * (algNonZeroSet n d p D).card := by
  have hz := algZeroSet_card_mul_prime_le n d p hD
  have hpart := algZeroSet_add_nonZeroSet_card n d p D
  have hdeg' : D.totalDegree * p ^ monomialDim n d ≤ d_D * p ^ monomialDim n d :=
    Nat.mul_le_mul_right _ hdeg
  have hz' : (algZeroSet n d p D).card * p ≤ d_D * p ^ monomialDim n d := hz.trans hdeg'
  by_cases hpd : d_D ≤ p
  · zify [hpd]
    have hpart_z : ((algZeroSet n d p D).card : Int) + ((algNonZeroSet n d p D).card : Int) =
        ((p ^ monomialDim n d : Nat) : Int) := by exact_mod_cast hpart
    have hz_z : ((algZeroSet n d p D).card : Int) * (p : Int) ≤
        (d_D : Int) * ((p ^ monomialDim n d : Nat) : Int) := by exact_mod_cast hz'
    nlinarith
  · have hzero : p - d_D = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hpd)
    simp [hzero]

/-- **Boolean-Style Large Coefficient Density (`LargeCoeffDensity`):**
property `P` holds on at least a `1 / denom` fraction of `(MonomialBound n d → ZMod p)`
(analogous to `NaturalProofsBarrier.LargeDensity`). -/
def LargeCoeffDensity (n d p denom : Nat) [Fact p.Prime]
    (P : (MonomialBound n d → ZMod p) → Prop) : Prop :=
  haveI : DecidablePred P := Classical.decPred P
  p ^ monomialDim n d ≤ denom * (Finset.univ.filter P).card

/-- **Theorem 2B (Zariski-Density Implies Boolean-Style `1/2`-Largeness):**
Any `AlgNaturalProof` over `ZMod p` whose distinguisher has total degree `d_D` with
`2 * d_D ≤ p` automatically satisfies `LargeCoeffDensity` with denominator `2` (`≥ 50%`
density on coefficient space `(ZMod p)^N`), directly bridging algebraic Zariski-largeness
to `NaturalProofsBarrier.LargeDensity`. -/
theorem algNaturalProof_implies_half_coeff_density {n d p d_D : Nat} [Fact p.Prime]
    {C : PolyClass (ZMod p) n} {D_class : DistinguisherClass (ZMod p) n d}
    (pi : AlgNaturalProof (ZMod p) n d C D_class)
    (hdeg : pi.distinguisher.totalDegree ≤ d_D) (hp : 2 * d_D ≤ p) :
    LargeCoeffDensity n d p 2 (fun c => MvPolynomial.eval c pi.distinguisher ≠ 0) := by
  unfold LargeCoeffDensity
  have hdense := algNaturalProof_dense_over_zmod n d p pi.nonZero hdeg
  have hfilter : (@Finset.filter (MonomialBound n d → ZMod p)
      (fun c => MvPolynomial.eval c pi.distinguisher ≠ 0) (Classical.decPred _) Finset.univ).card =
      (algNonZeroSet n d p pi.distinguisher).card := by
    refine congrArg Finset.card (Finset.ext fun c => ?_)
    simp [algNonZeroSet]
  rw [hfilter]
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have h2le : p ≤ 2 * (p - d_D) := by omega
  have h1 : p * p ^ monomialDim n d ≤ p * (2 * (algNonZeroSet n d p pi.distinguisher).card) := by
    calc
      p * p ^ monomialDim n d
        ≤ (2 * (p - d_D)) * p ^ monomialDim n d := Nat.mul_le_mul_right _ h2le
      _ = 2 * (p ^ monomialDim n d * (p - d_D)) := by ring
      _ ≤ 2 * (p * (algNonZeroSet n d p pi.distinguisher).card) := Nat.mul_le_mul_left 2 hdense
      _ = p * (2 * (algNonZeroSet n d p pi.distinguisher).card) := by ring
  exact Nat.le_of_mul_le_mul_left h1 hp_pos

/-! ## Section 3: Evasion of Algebraic Natural Proofs & Five-Barriers Synthesis -/

/-- A polynomial property `P : AlgPolyProp (ZMod p) n` is **coefficient-sparse** with sparsity `B`
if at most `B` distinct coefficient vectors `c : MonomialBound n d → ZMod p` belong to `P`. -/
def CoeffSparseProp (n d p B : Nat) [Fact p.Prime] (P : AlgPolyProp (ZMod p) n) : Prop :=
  haveI : DecidablePred (fun c => P (polyOfCoeffVec n d c)) := Classical.decPred _
  (Finset.univ.filter (fun c => P (polyOfCoeffVec n d c))).card ≤ B

/-- **Theorem 3A (Coefficient-Sparse Hard Properties Evade Low-Degree Algebraic Natural Proofs):**
Let `p` be prime and `d_D < p`. Any property `PropHard` that is useful against `C` (or holds on
at least one polynomial) yet is coefficient-sparse with `B < p ^ (monomialDim n d - 1) * (p - d_D)`
cannot be decided/witnessed by any nonzero distinguisher `D` of degree `≤ d_D` (no nonzero `D`
can have `D(c) ≠ 0 → PropHard (polyOfCoeffVec c)`). In particular, the singleton hard property
`Q = diagProdPoly k (ZMod p)` is useful against `SetMultilinearSizeClass` for `r < 2 ^ k`
yet **evades** every low-degree algebraic distinguisher! -/
theorem sparse_property_evades_alg_natural_proof {n d p d_D B : Nat} [Fact p.Prime]
    (PropHard : AlgPolyProp (ZMod p) n)
    (hsparse : CoeffSparseProp n d p B PropHard)
    (hgap : B * p < p ^ monomialDim n d * (p - d_D))
    {D : MvPolynomial (MonomialBound n d) (ZMod p)} (hD : D ≠ 0) (hdeg : D.totalDegree ≤ d_D) :
    ¬ (∀ c : MonomialBound n d → ZMod p,
        MvPolynomial.eval c D ≠ 0 → PropHard (polyOfCoeffVec n d c)) := by
  classical
  intro hsub
  have hdense := algNaturalProof_dense_over_zmod n d p hD hdeg
  have hcard_le : (algNonZeroSet n d p D).card ≤
      (Finset.univ.filter (fun c => PropHard (polyOfCoeffVec n d c))).card := by
    refine Finset.card_le_card fun c hc => ?_
    simp only [algNonZeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hsub c hc
  have hsp : (Finset.univ.filter (fun c => PropHard (polyOfCoeffVec n d c))).card ≤ B := hsparse
  have hmul : p * (algNonZeroSet n d p D).card ≤ p * B :=
    Nat.mul_le_mul_left p (hcard_le.trans hsp)
  have hcomm : p * B = B * p := Nat.mul_comm p B
  omega

/-- Concrete singleton evasion: for `p ≥ 3`, `k ≥ 1`, and `d ≥ 2 * k`, the singleton hard property
`fun Q => Q = diagProdPoly k (ZMod p)` (useful against `SetMultilinearSizeClass (ZMod p) k r`
whenever `r < 2 ^ k`) cannot be captured by any nonzero algebraic distinguisher `D` of
degree `≤ p - 2` (it **evades** algebraic naturalization just as `firstHardTable` evades
Boolean `LargeDensity`). -/
theorem singleton_diagProd_useful_yet_evades_alg_natural_proof {k d p r : Nat} [Fact p.Prime]
    (_hk : 1 ≤ k) (_hd : 2 * k ≤ d) (hr : r < 2 ^ k) (hp : 3 ≤ p)
    {D : MvPolynomial (MonomialBound (2 * k) d) (ZMod p)}
    (hD : D ≠ 0) (hdeg : D.totalDegree ≤ p - 2) :
    (∀ P ∈ SetMultilinearSizeClass (ZMod p) k r, P ≠ diagProdPoly k (ZMod p)) ∧
    ¬ (∀ c : MonomialBound (2 * k) d → ZMod p,
        MvPolynomial.eval c D ≠ 0 → polyOfCoeffVec (2 * k) d c = diagProdPoly k (ZMod p)) := by
  constructor
  · rintro P ⟨C, hCr, rfl⟩ heq
    have hlb := setMultilinear_exp_lower_bound C heq
    omega
  · have hsparse : CoeffSparseProp (2 * k) d p 1 (fun Q => Q = diagProdPoly k (ZMod p)) := by
      classical
      unfold CoeffSparseProp
      have hsub : (Finset.univ.filter (fun c : MonomialBound (2 * k) d → ZMod p =>
          polyOfCoeffVec (2 * k) d c = diagProdPoly k (ZMod p))).card ≤
          ({ coeffVec (2 * k) d (diagProdPoly k (ZMod p)) } :
            Finset (MonomialBound (2 * k) d → ZMod p)).card := by
        refine Finset.card_le_card fun c hc => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hc ⊢
        exact (coeffVec_polyOfCoeffVec (2 * k) d c).symm.trans (congrArg (coeffVec (2 * k) d) hc)
      simpa using hsub
    have hdim_pos : 1 ≤ monomialDim (2 * k) d := monomialDim_pos (2 * k) d
    have hpow_ge : p ≤ p ^ monomialDim (2 * k) d := by
      calc
        p = p ^ 1 := (Nat.pow_one p).symm
        _ ≤ p ^ monomialDim (2 * k) d := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hdim_pos
    have hsub_ge : 2 ≤ p - (p - 2) := by omega
    have hgap : 1 * p < p ^ monomialDim (2 * k) d * (p - (p - 2)) := by
      have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
      calc
        1 * p = p := Nat.one_mul p
        _ < p * 2 := by omega
        _ ≤ p ^ monomialDim (2 * k) d * (p - (p - 2)) := Nat.mul_le_mul hpow_ge hsub_ge
    exact sparse_property_evades_alg_natural_proof (fun Q => Q = diagProdPoly k (ZMod p))
      hsparse hgap hD hdeg

/-- **Theorem 3B (Unified Boolean × Algebraic Five-Barriers Grand Synthesis):**
Unifies all four classical Boolean barriers (`Relativization`, `Boolean Natural Proofs`,
`Algebrization`, and `Bounded-Arithmetic Unprovability`
from `RazborovUnprovability.four_barriers_p_vs_np_grand_synthesis`
plus `Depth3TC0AndPRFFrontier.g10_chokepoint2b_depth3_tc0_barrier_and_evasion`) with:
5. **Algebraic Natural Proofs & Unconditional Rank Lower Bounds:**
   - Unconditional exponential lower bounds for `SetMultilinearCirc` (`setMultilinear_exp_lower_bound`)
     and `Depth3SPS` (`homogeneous_depth3_exp_lower_bound`);
   - Certified algebraic naturalization of the rank method (`rankMethod_is_algebraic_natural_proof`);
   - The Forbes–Shpilka–Volk / GKSS **Algebraic Natural Proofs Barrier** (`algebraic_natural_proofs_barrier`)
     and **Win–Win Dichotomy** (`alg_natural_proof_iff_no_universal_hitting_set`);
   - Quantitative `ZMod p` **Schwartz–Zippel Density Bridge** (`algNaturalProof_implies_half_coeff_density`)
     and **Coefficient-Sparse Evasion** (`singleton_diagProd_useful_yet_evades_alg_natural_proof`). -/
theorem five_barriers_p_vs_np_and_vp_synthesis :
    -- Pillar I: Relativization + Boolean Natural Proofs + Algebrization + Bounded Arithmetic
    (((∀ (L : List Bool → Bool),
          PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
            PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
        PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ {S invDenom : Nat → Nat} (F_prf : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F_prf invDenom →
        ∀ (P_b : PNP.NaturalProofsBarrier.TruthTableProperty),
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P_b ∧
              PNP.NaturalProofsBarrier.LargeDensity P_b invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P_b S)) ∧
      ((∀ (L : List Bool → Bool),
          PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
          PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
        PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      PNP.RazborovUnprovability.BoundedArithmeticBarrier) ∧
    -- Pillar II: Depth-3 TC0 Natural Proofs Barrier + Explicit Evasion
    ((∀ (A k : Nat) (invDenom : Nat → Nat)
        (_a : PNP.Depth3TC0AndPRFFrontier.TC0Depth3PRF A k invDenom)
        (P_tc0 : PNP.NaturalProofsBarrier.TruthTableProperty),
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P_tc0 ∧
            PNP.NaturalProofsBarrier.LargeDensity P_tc0 invDenom ∧
            PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0 P_tc0 A k)) ∧
      (∀ (A k : Nat),
        PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0
          (PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop
            PNP.Depth3TC0AndPRFFrontier.subexpDepth3Size) A k)) ∧
    -- Pillar III: Unconditional Exponential Algebraic Rank Lower Bounds
    (∀ (F : Type) [Field F],
      (∀ (k : Nat) (C : SetMultilinearCirc F k),
        C.toMvPoly = diagProdPoly k F → 2 ^ k ≤ C.size) ∧
      (∀ (k : Nat) (C : Depth3SPS F (2 * (8 * k))),
        C.HasProdDegreeBound (2 * k) → C.toMvPoly = blockInnerProdPoly k F → 2 ^ k ≤ C.size)) ∧
    -- Pillar IV: Algebraic Naturalization of Rank Method vs Set-Multilinear Circuits
    (∀ (F : Type) [Field F] (k d r : Nat) (_hr : r + 1 ≤ 2 ^ k) (_hd : 2 * k ≤ d),
      Nonempty (AlgNaturalProof F (2 * k) d (SetMultilinearSizeClass F k r)
        (AlgCircuitClass F (monomialDim (2 * k) d)
          (4 * (r + 1) ^ 4 + 5 * (r + 1) ^ 3 + (r + 1) ^ 2 + 2) (r + 1)))) ∧
    -- Pillar V: Algebraic Natural Proofs Barrier, Win-Win Dichotomy, ZMod Density, & Sparse Evasion
    ((∀ (F : Type) [CommSemiring F] (n d S_vp S_D d_D : Nat),
        SuccinctHittingSet F n d (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D) →
        IsEmpty (AlgNaturalProof F n d (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D))) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat) (C : PolyClass F n)
          (D_class : DistinguisherClass F n d),
        Nonempty (AlgNaturalProof F n d C D_class) ↔ ¬ UniversalHittingSet F n d C D_class) ∧
      (∀ (n d p d_D : Nat) [Fact p.Prime] (C : PolyClass (ZMod p) n)
          (D_class : DistinguisherClass (ZMod p) n d)
          (pi : AlgNaturalProof (ZMod p) n d C D_class),
        pi.distinguisher.totalDegree ≤ d_D → 2 * d_D ≤ p →
        LargeCoeffDensity n d p 2 (fun c => MvPolynomial.eval c pi.distinguisher ≠ 0))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact PNP.RazborovUnprovability.four_barriers_p_vs_np_grand_synthesis
  · have hg10 := PNP.Depth3TC0AndPRFFrontier.g10_chokepoint2b_depth3_tc0_barrier_and_evasion
    exact ⟨hg10.2.1.2, hg10.2.2.1.1⟩
  · intro F _
    exact ⟨fun _ C hC => setMultilinear_exp_lower_bound C hC,
      fun _ C hd hC => homogeneous_depth3_exp_lower_bound C hd hC⟩
  · intro F _ k d r hr hd
    exact ⟨setMultilinearRank_algNaturalProof F k d r hr hd⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro F _ n d S_vp S_D d_D H
      exact vp_algebraic_natural_proofs_barrier H
    · intro F _ n d C D_class
      exact alg_natural_proof_iff_no_universal_hitting_set C D_class
    · intro n d p d_D _ C D_class pi hdeg hp
      exact algNaturalProof_implies_half_coeff_density pi hdeg hp

end PNP.AlgebraicNaturalProofs

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicNaturalProofsCore
import PNP.AlgebraicNaturalProofsBarrier
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite-Field Algebraically Natural Equations from Hitting Sets (`CKRST '20`)

This module formalizes the finite-field side of:

- P. Chatterjee, M. Kumar, C. Ramya, R. Saptharishi, and A. Tengse, *On the Existence of
  Algebraically Natural Proofs*, *FOCS 2020*, `doi:10.1109/FOCS46700.2020.00085`
  (`arXiv:2004.14147v4`, 2025).

## Contents

1. **Witness-Nontrivial Equations vs. Formal Nonzeroness (`Section 1`):**
   - Over a finite field `F` of cardinality `q`, a formal polynomial `P ≠ 0` of degree `≥ q`
     such as `z₀^q - z₀` can vanish on every coefficient vector in `F^N`.
   - We therefore define `IsNontrivialEquation` via **witness nontriviality**
     (`∃ h, h.totalDegree ≤ d ∧ eval (coeffVec n d h) P ≠ 0`), prove that witness nontriviality
     strictly implies formal nonzeroness and yields an `AlgNaturalProof`, and prove the explicit
     `z₀^p - z₀` boundary counterexample over `ZMod p`.
2. **Inline Schwartz–Zippel Hitting-Set Existence (`Lemmas 3.8 & 3.9`, `Section 2`):**
   - Proves Claim 3.11 (non-explicit hitting-set existence via Mathlib's
     `MvPolynomial.schwartz_zippel_totalDegree` and a finite union bound over `K^n`),
   - Proves Claim 3.10 (finite fan-in-2 circuit counting over `F` for `ArithDAG` and
     Boolean-hypercube exponential sums `ExpSumClass`),
   - Combines both inline to prove Lemma 3.8 (hitting sets for finite-field `VP` circuits)
     and Lemma 3.9 (hitting sets for finite-field `VNP` exponential sums).
3. **Explicit Finite-Field Equations from Hitting Sets (`Theorems 4.1, 1.7, 1.9`, `Sections 3–4`):**
   - Compiles any hitting set `H ⊆ K^n` (`[K : F] = r`) into the explicit `F`-polynomial
     `P_N(z) = OR(z) · ∏_{a ∈ H} ∏_{i < r} (1 - (∑_m z_m · Φ_i(m(a)))^{q-1})`,
   - Proves exact `{0, 1}` evaluation semantics (`P_N(coeff g) = 1` iff `g ≠ 0 ∧ g|_H ≡ 0`),
   - Compiles `P_N` into a well-formed `ArithDAG` with explicit `O(q · N · (|H| · r + 1))`
     size and `(q - 1) · (N + |H| · r)` degree bounds,
   - Proves linear-algebraic kernel largeness (`≥ q^{N - |H|·r} - 1` witness vectors) and
     witness nontriviality whenever `|H| · r < N`, yielding Theorems 4.1, 1.7, and 1.9 plus a
     concrete `ZMod 5` verification witness.

## Attribution and Partitioning

Foundational algebraic natural-proof frameworks (Forbes–Shpilka–Volk, *ToC* 2018,
`doi:10.4086/toc.2018.v014a018`; Grochow–Kumar–Saks–Saraf, `arXiv:1701.01717`) and the
`X^q - X` finite-field obstruction appear in `PNP.AlgebraicNaturalProofsBarrier` and in
`https://github.com/cslib-community/cslib-frontier` (`Arithmetic/NaturalProof.lean`).
This module contributes the `CKRST '20` existence constructions (`Thms 4.1, 1.7, 1.9`) and
inline Schwartz–Zippel hitting-set proofs (`Lemmas 3.8–3.9`).
-/

set_option autoImplicit false

namespace PNP.CKRST20FiniteFieldHittingSetEquationCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.AlgebraicNaturalProofs

/-! ## Section 1: Witness-Nontrivial Equations and Finite-Field Boundary -/

/-- A coefficient-space polynomial `P` is an **equation** for polynomial class `C ⊆ F[x₁,…,xₙ]`
at degree bound `d` if `P` vanishes on `coeffVec n d f` for every `f ∈ C` with `f.totalDegree ≤ d`. -/
def IsEquationFor (F : Type) [CommSemiring F] (n d : Nat)
    (C : PolyClass F n) (P : MvPolynomial (MonomialBound n d) F) : Prop :=
  ∀ f ∈ C, f.totalDegree ≤ d → MvPolynomial.eval (coeffVec n d f) P = 0

/-- **Witness-Nontrivial Equation (`IsNontrivialEquation`):**
`P` is an equation for `C` at degree `≤ d` and there exists an explicit `n`-variate polynomial
`h` of total degree `≤ d` with `P(coeffVec n d h) ≠ 0`. Using witness nontriviality rather than
formal `P ≠ 0` rules out functionally-zero polynomials such as `z₀^p - z₀` over `ZMod p`. -/
def IsNontrivialEquation (F : Type) [CommSemiring F] (n d : Nat)
    (C : PolyClass F n) (P : MvPolynomial (MonomialBound n d) F) : Prop :=
  IsEquationFor F n d C P ∧
    ∃ h : MvPolynomial (Fin n) F, h.totalDegree ≤ d ∧ MvPolynomial.eval (coeffVec n d h) P ≠ 0

/-- Witness nontriviality strictly implies formal nonzeroness `P ≠ 0`. -/
theorem IsNontrivialEquation.ne_zero {F : Type} [CommSemiring F] {n d : Nat}
    {C : PolyClass F n} {P : MvPolynomial (MonomialBound n d) F}
    (h : IsNontrivialEquation F n d C P) : P ≠ 0 := by
  rcases h.2 with ⟨w, _, hne⟩
  intro h0
  rw [h0, map_zero] at hne
  exact hne rfl

/-- Any witness-nontrivial equation `P ∈ D_class` packages directly into an `AlgNaturalProof`. -/
def IsNontrivialEquation.toAlgNaturalProof {F : Type} [CommSemiring F] {n d : Nat}
    {C : PolyClass F n} {D_class : DistinguisherClass F n d}
    {P : MvPolynomial (MonomialBound n d) F}
    (hEq : IsNontrivialEquation F n d C P) (hCon : P ∈ D_class) :
    AlgNaturalProof F n d C D_class where
  distinguisher := P
  nonZero := hEq.ne_zero
  useful := hEq.1
  constructive := hCon

/-- **Finite-Field Formal-vs-Functional Boundary (`zmod_formal_nonzero_vanishes_everywhere`):**
Over `ZMod p` for any prime `p`, the degree-`p` polynomial `z₀^p - z₀` is formally nonzero yet
evaluates to `0` on every coefficient vector, so it is never a witness-nontrivial equation. -/
theorem zmod_formal_nonzero_vanishes_everywhere (n d p : Nat) [Fact p.Prime]
    (C : PolyClass (ZMod p) n) :
    let m0 : MonomialBound n d := ⟨0, monomialDim_pos n d⟩
    let P : MvPolynomial (MonomialBound n d) (ZMod p) :=
      MvPolynomial.X m0 ^ p - MvPolynomial.X m0
    P ≠ 0 ∧
      (∀ c : MonomialBound n d → ZMod p, MvPolynomial.eval c P = 0) ∧
      ¬ IsNontrivialEquation (ZMod p) n d C P := by
  intro m0 P
  have hp : Nat.Prime p := Fact.out
  have hne : P ≠ 0 := by
    intro h0
    have heq : (MvPolynomial.X m0 ^ p : MvPolynomial (MonomialBound n d) (ZMod p)) =
        MvPolynomial.X m0 := sub_eq_zero.mp h0
    have hcoeff := congrArg (fun q : MvPolynomial (MonomialBound n d) (ZMod p) =>
      q.coeff (Finsupp.single m0 p)) heq
    have hneq_s : Finsupp.single m0 1 ≠ Finsupp.single m0 p := by
      intro hs
      have := congrArg (fun f => f m0) hs
      simp only [Finsupp.single_eq_same] at this
      exact hp.ne_one this.symm
    have hxp : (MvPolynomial.X m0 ^ p : MvPolynomial (MonomialBound n d) (ZMod p)).coeff
        (Finsupp.single m0 p) = 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      simp
    have hx1 : (MvPolynomial.X m0 : MvPolynomial (MonomialBound n d) (ZMod p)).coeff
        (Finsupp.single m0 p) = 0 := by
      rw [MvPolynomial.coeff_X]
      simp [hneq_s]
    rw [hxp, hx1] at hcoeff
    exact one_ne_zero hcoeff
  have hvan : ∀ c : MonomialBound n d → ZMod p, MvPolynomial.eval c P = 0 := by
    intro c
    simp only [P, map_sub, map_pow, MvPolynomial.eval_X, ZMod.pow_card, sub_self]
  refine ⟨hne, hvan, fun hnt => ?_⟩
  rcases hnt.2 with ⟨w, _, hwnz⟩
  exact hwnz (hvan (coeffVec n d w))

/-- A finite set `H ⊆ K^n` over an extension `K` of `F` is a **hitting set** for `C ⊆ F[x₁,…,xₙ]`
if every nonzero polynomial `f ∈ C` evaluates to a nonzero element of `K` at some `a ∈ H`. -/
def FiniteFieldHittingSet (F K : Type) [CommSemiring F] [CommSemiring K] [Algebra F K]
    (n : Nat) (C : PolyClass F n) (H : Finset (Fin n → K)) : Prop :=
  ∀ f ∈ C, f ≠ 0 → ∃ a ∈ H, MvPolynomial.eval₂ (algebraMap F K) a f ≠ 0

/-- Boolean-hypercube exponential-sum evaluation of an `(n + w)`-variate polynomial `g(x, y)`
over `y ∈ {0, 1}^w`, producing an `n`-variate polynomial in `MvPolynomial (Fin n) F`. -/
noncomputable def expSumEvalPoly {F : Type} [CommSemiring F] {n w : Nat}
    (g : MvPolynomial (Fin (n + w)) F) : MvPolynomial (Fin n) F :=
  ∑ e : Fin w → Bool,
    MvPolynomial.bind₁
      (fun idx : Fin (n + w) =>
        if h : idx.val < n then MvPolynomial.X ⟨idx.val, h⟩
        else if e ⟨idx.val - n, by omega⟩ then 1 else 0)
      g

/-- Finite-field `VNP`-style `s`-definable class (`ExpSumClass F n s d`): `n`-variate polynomials
of total degree `≤ d` expressible as `∑_{e ∈ {0, 1}^w} g(x, e)` where `n + w ≤ s` and `g` is
computed by an `ArithDAG F (n + w)` of size `≤ s` and syntactic degree `≤ s`. -/
def ExpSumClass (F : Type) [CommSemiring F] (n s d : Nat) : PolyClass F n :=
  { f | f.totalDegree ≤ d ∧
      ∃ (w : Nat) (_ : n + w ≤ s) (g : MvPolynomial (Fin (n + w)) F),
        g ∈ AlgCircuitClass F (n + w) s s ∧ expSumEvalPoly g = f }

/-! ## Section 2: Inline Schwartz–Zippel Hitting Sets (`Claims 3.10–3.11`, `Lemmas 3.8–3.9`) -/

private theorem card_zero_set_mul_le_of_sz {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n d : Nat} {f : MvPolynomial (Fin n) K} (hf : f ≠ 0) (hdeg : f.totalDegree ≤ d) :
    (Finset.univ.filter fun a : Fin n → K => MvPolynomial.eval a f = 0).card * Fintype.card K ≤
      d * (Fintype.card K) ^ n := by
  have hsz := MvPolynomial.schwartz_zippel_totalDegree (R := K) hf (Finset.univ : Finset K)
  have hpi : (Fintype.piFinset fun _ : Fin n => (Finset.univ : Finset K)).filter
      (fun a => MvPolynomial.eval a f = 0) =
      Finset.univ.filter (fun a : Fin n → K => MvPolynomial.eval a f = 0) := by
    ext a
    simp
  rw [hpi] at hsz
  have hq_pos : (0 : ℚ≥0) < (Fintype.card K : ℚ≥0) := by
    exact_mod_cast Fintype.card_pos (α := K)
  have hpow_pos : (0 : ℚ≥0) < ((Fintype.card K) ^ n : ℚ≥0) := by
    exact_mod_cast Nat.pow_pos (Fintype.card_pos (α := K))
  have hsz' :
      ((Finset.univ.filter fun a : Fin n → K => MvPolynomial.eval a f = 0).card : ℚ≥0) /
        ((Fintype.card K) ^ n : ℚ≥0) ≤
      (f.totalDegree : ℚ≥0) / (Fintype.card K : ℚ≥0) := by
    simpa only [Finset.card_univ] using hsz
  have hmul :
      ((Finset.univ.filter fun a : Fin n → K => MvPolynomial.eval a f = 0).card : ℚ≥0) *
        (Fintype.card K : ℚ≥0) ≤
      (f.totalDegree : ℚ≥0) * ((Fintype.card K) ^ n : ℚ≥0) :=
    (div_le_div_iff₀ hpow_pos hq_pos).mp hsz'
  have hnat :
      (Finset.univ.filter fun a : Fin n → K => MvPolynomial.eval a f = 0).card * Fintype.card K ≤
        f.totalDegree * (Fintype.card K) ^ n := by
    exact_mod_cast hmul
  exact hnat.trans (Nat.mul_le_mul_right _ hdeg)

/-- **Claim 3.11 (Inline Schwartz–Zippel Hitting-Set Existence over a Finite Field `K`):**
Let `C` be a finite family of nonzero `n`-variate polynomials over a finite field `K` of total
degree `≤ d`. Whenever `C.card * d ^ t < (Fintype.card K) ^ t`, there exists a hitting set
`H ⊆ K^n` of cardinality `≤ t` hitting every polynomial in `C`. -/
theorem exists_hittingSet_of_card_pow_lt {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n d t : Nat} (C : Finset (MvPolynomial (Fin n) K))
    (hC_nz : ∀ f ∈ C, f ≠ 0) (hC_deg : ∀ f ∈ C, f.totalDegree ≤ d)
    (hcard : C.card * d ^ t < (Fintype.card K) ^ t) :
    ∃ H : Finset (Fin n → K), H.card ≤ t ∧ ∀ f ∈ C, ∃ a ∈ H, MvPolynomial.eval a f ≠ 0 := by
  let badTuple (f : MvPolynomial (Fin n) K) : Finset (Fin t → Fin n → K) :=
    Finset.univ.filter fun T => ∀ j : Fin t, MvPolynomial.eval (T j) f = 0
  have hbad_card : ∀ f ∈ C,
      (badTuple f).card * (Fintype.card K) ^ t ≤ d ^ t * ((Fintype.card K) ^ n) ^ t := by
    intro f hf
    let Z : Finset (Fin n → K) := Finset.univ.filter fun a => MvPolynomial.eval a f = 0
    have hbad_eq : badTuple f = Fintype.piFinset (fun _ : Fin t => Z) := by
      ext T
      simp [badTuple, Z]
    rw [hbad_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 := card_zero_set_mul_le_of_sz (hC_nz f hf) (hC_deg f hf)
    calc Z.card ^ t * (Fintype.card K) ^ t
        = (Z.card * Fintype.card K) ^ t := (Nat.mul_pow _ _ _).symm
      _ ≤ (d * (Fintype.card K) ^ n) ^ t := Nat.pow_le_pow_left h1 t
      _ = d ^ t * ((Fintype.card K) ^ n) ^ t := Nat.mul_pow _ _ _
  let badUnion : Finset (Fin t → Fin n → K) := C.biUnion badTuple
  have hunion_mul :
      badUnion.card * (Fintype.card K) ^ t ≤
        C.card * d ^ t * ((Fintype.card K) ^ n) ^ t := by
    calc badUnion.card * (Fintype.card K) ^ t
        ≤ (∑ f ∈ C, (badTuple f).card) * (Fintype.card K) ^ t :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ f ∈ C, (badTuple f).card * (Fintype.card K) ^ t := Finset.sum_mul ..
      _ ≤ ∑ _f ∈ C, d ^ t * ((Fintype.card K) ^ n) ^ t :=
          Finset.sum_le_sum fun f hf => hbad_card f hf
      _ = C.card * (d ^ t * ((Fintype.card K) ^ n) ^ t) := by simp
      _ = C.card * d ^ t * ((Fintype.card K) ^ n) ^ t := by ring
  have hpow_pos : 0 < ((Fintype.card K) ^ n) ^ t :=
    Nat.pow_pos (Nat.pow_pos (Fintype.card_pos (α := K)))
  have hlt_mul :
      badUnion.card * (Fintype.card K) ^ t <
        ((Fintype.card K) ^ n) ^ t * (Fintype.card K) ^ t := by
    calc badUnion.card * (Fintype.card K) ^ t
        ≤ C.card * d ^ t * ((Fintype.card K) ^ n) ^ t := hunion_mul
      _ < (Fintype.card K) ^ t * ((Fintype.card K) ^ n) ^ t :=
          Nat.mul_lt_mul_of_pos_right hcard hpow_pos
      _ = ((Fintype.card K) ^ n) ^ t * (Fintype.card K) ^ t := Nat.mul_comm _ _
  have hlt : badUnion.card < (Finset.univ : Finset (Fin t → Fin n → K)).card := by
    have huniv : (Finset.univ : Finset (Fin t → Fin n → K)).card =
        ((Fintype.card K) ^ n) ^ t := by
      simp
    rw [huniv]
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hne_sdiff : (Finset.univ \ badUnion).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ badUnion := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact Nat.not_lt_of_ge (Finset.card_le_card hsub) hlt
  obtain ⟨T, hT⟩ := hne_sdiff
  have hT_not : T ∉ badUnion := (Finset.mem_sdiff.mp hT).2
  refine ⟨Finset.univ.image T, ?_, ?_⟩
  · calc (Finset.univ.image T).card
        ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
      _ = t := by simp
  · intro f hf
    have hnot_bad : T ∉ badTuple f := fun hmem =>
      hT_not (Finset.mem_biUnion.mpr ⟨f, hf, hmem⟩)
    simp only [badTuple, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot_bad
    obtain ⟨j, hj⟩ := hnot_bad
    exact ⟨T j, Finset.mem_image_of_mem T (Finset.mem_univ j), hj⟩

/-- Lifting `exists_hittingSet_of_card_pow_lt` to a finite set of nonzero `F`-polynomials
evaluated in a finite extension `K` of `F`. -/
theorem exists_finiteFieldHittingSet_of_card_pow_lt
    {F K : Type} [Field F] [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    {n d t : Nat} (C : Finset (MvPolynomial (Fin n) F))
    (hC_nz : ∀ f ∈ C, f ≠ 0) (hC_deg : ∀ f ∈ C, f.totalDegree ≤ d)
    (hcard : C.card * d ^ t < (Fintype.card K) ^ t) :
    ∃ H : Finset (Fin n → K),
      H.card ≤ t ∧ FiniteFieldHittingSet F K n (C : Set (MvPolynomial (Fin n) F)) H := by
  classical
  let mapK : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) K :=
    MvPolynomial.map (algebraMap F K)
  let CK : Finset (MvPolynomial (Fin n) K) := C.image mapK
  have hmap_inj : Function.Injective mapK :=
    MvPolynomial.map_injective (algebraMap F K) (algebraMap F K).injective
  have hCK_nz : ∀ g ∈ CK, g ≠ 0 := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    intro h0
    exact hC_nz f hf (hmap_inj (by simpa using h0))
  have hCK_deg : ∀ g ∈ CK, g.totalDegree ≤ d := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    refine (Finset.sup_le fun s hs => ?_).trans (hC_deg f hf)
    have hsf : s ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hs ⊢
      intro h0
      apply hs
      simp [mapK, MvPolynomial.coeff_map, h0]
    exact MvPolynomial.le_totalDegree hsf
  have hCK_card : CK.card * d ^ t < (Fintype.card K) ^ t :=
    (Nat.mul_le_mul_right _ Finset.card_image_le).trans_lt hcard
  obtain ⟨H, hH_card, hH_hit⟩ := exists_hittingSet_of_card_pow_lt CK hCK_nz hCK_deg hCK_card
  refine ⟨H, hH_card, fun f hf _ => ?_⟩
  obtain ⟨a, haH, ha_nz⟩ := hH_hit (mapK f) (Finset.mem_image_of_mem mapK hf)
  refine ⟨a, haH, ?_⟩
  simpa [mapK, MvPolynomial.eval_map] using ha_nz

/-- Explicit bounded gate code used to count well-formed `ArithDAG F n` circuits of size `≤ s`. -/
def BoundedGateCode (F : Type) (n s : Nat) : Type :=
  Option (F ⊕ Fin n ⊕ (Fin s × Fin s) ⊕ (Fin s × Fin s))

-- Finite instance for `BoundedGateCode F n s` over a finite field `F`.
noncomputable instance instFintypeBoundedGateCode (F : Type) [Fintype F] (n s : Nat) :
    Fintype (BoundedGateCode F n s) := by
  unfold BoundedGateCode
  infer_instance

/-- Exact cardinality of `BoundedGateCode F n s`: `1 + |F| + n + 2 * s^2`. -/
theorem card_boundedGateCode (F : Type) [Fintype F] (n s : Nat) :
    Fintype.card (BoundedGateCode F n s) = 1 + Fintype.card F + n + 2 * s ^ 2 := by
  unfold BoundedGateCode
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  ring

/-- Decode a single `BoundedGateCode` entry into an optional `ArithGate F n`. -/
def decodeBoundedGate {F : Type} {n s : Nat} : BoundedGateCode F n s → Option (ArithGate F n)
  | none => none
  | some (.inl c) => some (.const c)
  | some (.inr (.inl i)) => some (.var i)
  | some (.inr (.inr (.inl (u, v)))) => some (.add u.val v.val)
  | some (.inr (.inr (.inr (u, v)))) => some (.mul u.val v.val)

/-- Decode a length-`s` gate table and output wire into an `ArithDAG F n`. -/
def decodeBoundedDAG {F : Type} {n s : Nat}
    (code : (Fin s → BoundedGateCode F n s) × Fin (s + 1)) : ArithDAG F n :=
  { gates := ((List.finRange s).map fun i => decodeBoundedGate (code.1 i)).filterMap id
    output := code.2.val }

private theorem gatesValidFrom_lt_length {F : Type} {n : Nat} :
    ∀ (idx : Nat) (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom idx gs = true →
      ∀ (k : Nat) (hk : k < gs.length),
        (gs[k]'hk).valid (idx + k) = true
  | _, [], _, _, hk => nomatch hk
  | idx, g :: gs, hval, 0, _ => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at hval
      simpa using hval.1
  | idx, g :: gs, hval, k + 1, hk => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at hval
      have ih := gatesValidFrom_lt_length (idx + 1) gs hval.2 k (Nat.lt_of_succ_lt_succ hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private def encOneGate {F : Type} {n s : Nat} (i : Fin s) :
    (g : ArithGate F n) → g.valid i.val = true → BoundedGateCode F n s
  | .const c, _ => some (.inl c)
  | .var v, _ => some (.inr (.inl v))
  | .add u v, hv =>
      let huv : u < i.val ∧ v < i.val := by
        simpa [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] using hv
      some (.inr (.inr (.inl (⟨u, lt_trans huv.1 i.isLt⟩, ⟨v, lt_trans huv.2 i.isLt⟩))))
  | .mul u v, hv =>
      let huv : u < i.val ∧ v < i.val := by
        simpa [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] using hv
      some (.inr (.inr (.inr (⟨u, lt_trans huv.1 i.isLt⟩, ⟨v, lt_trans huv.2 i.isLt⟩))))

private theorem decode_encOneGate {F : Type} {n s : Nat} (i : Fin s)
    (g : ArithGate F n) (hv : g.valid i.val = true) :
    decodeBoundedGate (encOneGate i g hv) = some g := by
  cases g <;> rfl

/-- Every well-formed `ArithDAG F n` of size `≤ s` lies in the image of `decodeBoundedDAG`. -/
theorem exists_decodeBoundedDAG {F : Type} {n s : Nat} (C : ArithDAG F n)
    (hwf : C.WellFormed) (hsz : C.size ≤ s) :
    ∃ code : (Fin s → BoundedGateCode F n s) × Fin (s + 1), decodeBoundedDAG code = C := by
  have hlen : C.gates.length ≤ s := hsz
  let encGate : Fin s → BoundedGateCode F n s := fun i =>
    if hi : i.val < C.gates.length then
      encOneGate i (C.gates[i.val]'hi)
        (by simpa using gatesValidFrom_lt_length 0 C.gates hwf.1 i.val hi)
    else none
  have hdec_at : ∀ i : Fin s,
      decodeBoundedGate (encGate i) =
        if hi : i.val < C.gates.length then some (C.gates[i.val]'hi) else none := by
    intro i
    by_cases hi : i.val < C.gates.length
    · simp only [encGate, hi, ↓reduceDIte]
      exact decode_encOneGate i _ _
    · simp only [encGate, hi, ↓reduceDIte]
      rfl
  have hout_lt : C.output < s + 1 := lt_of_lt_of_le hwf.2 (Nat.le_succ_of_le hlen)
  refine ⟨(encGate, ⟨C.output, hout_lt⟩), ?_⟩
  cases C with
  | mk gs out =>
      dsimp only [decodeBoundedDAG]
      congr 1
      let fr := List.finRange s
      have hstep : ∀ (k : Nat) (hk : k ≤ s),
          ((fr.take k).map fun i => decodeBoundedGate (encGate i)).filterMap id =
            gs.take k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
            intro hk
            have hk' : k < s := Nat.lt_of_succ_le hk
            have hget : fr[k]? = some ⟨k, hk'⟩ := by
              rw [List.getElem?_eq_getElem (by simp [fr, hk'])]
              simp [fr]
            have htake : fr.take (k + 1) = fr.take k ++ [⟨k, hk'⟩] := by
              rw [List.take_add_one, hget]
              simp
            rw [htake, List.map_append, List.filterMap_append, ih (Nat.le_of_succ_le hk)]
            simp only [List.map_singleton, hdec_at ⟨k, hk'⟩]
            split_ifs with hkg
            · simp only [List.filterMap_cons, id_eq, List.filterMap_nil]
              rw [List.take_add_one, List.getElem?_eq_getElem hkg]
              simp
            · simp only [List.filterMap_cons, id_eq, List.filterMap_nil, List.append_nil]
              have hge : gs.length ≤ k := Nat.le_of_not_lt hkg
              rw [List.take_of_length_le hge, List.take_of_length_le (Nat.le_succ_of_le hge)]
      have hfull := hstep s (Nat.le_refl s)
      simpa [fr, List.take_of_length_le (show fr.length ≤ s by simp [fr]),
        List.take_of_length_le hlen] using hfull

/-- Explicit `Finset` upper bound enumerating all polynomials in `AlgCircuitClass F n s d` over
a finite field `F` (`Claim 3.10`, Forbes 2014 Lemma 3.1.6 / `CKRST '20`). -/
noncomputable def algCircuitClassFinset (F : Type) [CommSemiring F] [Fintype F] [DecidableEq F]
    (n s d : Nat) : Finset (MvPolynomial (Fin n) F) :=
  (Finset.univ.filter fun code : (Fin s → BoundedGateCode F n s) × Fin (s + 1) =>
      ArithDAG.gatesValidFrom 0 (decodeBoundedDAG code).gates = true ∧
      (decodeBoundedDAG code).output < (decodeBoundedDAG code).gates.length ∧
      (decodeBoundedDAG code).size ≤ s ∧
      (decodeBoundedDAG code).degree ≤ d).image
    (fun code => (decodeBoundedDAG code).toMvPoly)

/-- Exact characterization of `algCircuitClassFinset`: every element lies in
`AlgCircuitClass F n s d` and conversely every `P ∈ AlgCircuitClass F n s d` is included. -/
theorem mem_algCircuitClassFinset_iff {F : Type} [CommSemiring F] [Fintype F] [DecidableEq F]
    {n s d : Nat} {P : MvPolynomial (Fin n) F} :
    P ∈ algCircuitClassFinset F n s d ↔ P ∈ AlgCircuitClass F n s d := by
  unfold algCircuitClassFinset AlgCircuitClass HasAlgCircuitSize ArithDAG.WellFormed
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨code, ⟨hv, ho, hsz, hdeg⟩, rfl⟩
    exact ⟨decodeBoundedDAG code, ⟨hv, ho⟩, hsz, hdeg, rfl⟩
  · rintro ⟨C, ⟨hv, ho⟩, hsz, hdeg, rfl⟩
    obtain ⟨code, hcode⟩ := exists_decodeBoundedDAG C ⟨hv, ho⟩ hsz
    exact ⟨code, by rw [hcode]; exact ⟨hv, ho, hsz, hdeg⟩, by rw [hcode]⟩

/-- **Claim 3.10 (`card_algCircuitClassFinset_le`):**
Over a finite field `F`, `AlgCircuitClass F n s d` has cardinality at most
`(s + 1) * (1 + |F| + n + 2 * s^2) ^ s`. -/
theorem card_algCircuitClassFinset_le (F : Type) [CommSemiring F] [Fintype F] [DecidableEq F]
    (n s d : Nat) :
    (algCircuitClassFinset F n s d).card ≤
      (s + 1) * (1 + Fintype.card F + n + 2 * s ^ 2) ^ s := by
  unfold algCircuitClassFinset
  calc (Finset.image _ _).card
      ≤ (Finset.univ : Finset ((Fin s → BoundedGateCode F n s) × Fin (s + 1))).card :=
        Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))
    _ = (1 + Fintype.card F + n + 2 * s ^ 2) ^ s * (s + 1) := by
        simp [card_boundedGateCode]
    _ = (s + 1) * (1 + Fintype.card F + n + 2 * s ^ 2) ^ s := Nat.mul_comm _ _

/-- **Lemma 3.8 (Inline Finite-Field Hitting Sets for `VP` Circuits):**
Over a finite field `F` and finite extension `K`, whenever
`(s + 1) * (1 + |F| + n + 2 * s^2)^s * d^t < |K|^t`, there exists a hitting set `H ⊆ K^n` of
size `≤ t` for `AlgCircuitClass F n s d`. -/
theorem exists_hittingSet_algCircuitClass
    {F K : Type} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    {n s d t : Nat}
    (hcard : (s + 1) * (1 + Fintype.card F + n + 2 * s ^ 2) ^ s * d ^ t < (Fintype.card K) ^ t) :
    ∃ H : Finset (Fin n → K),
      H.card ≤ t ∧ FiniteFieldHittingSet F K n (AlgCircuitClass F n s d) H := by
  let Cnz := (algCircuitClassFinset F n s d).filter (· ≠ 0)
  have hCnz_card : Cnz.card * d ^ t < (Fintype.card K) ^ t := by
    have hle : Cnz.card ≤ (algCircuitClassFinset F n s d).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    exact (Nat.mul_le_mul_right _ (hle.trans (card_algCircuitClassFinset_le F n s d))).trans_lt
      hcard
  have hCnz_nz : ∀ f ∈ Cnz, f ≠ 0 := fun _ hf => (Finset.mem_filter.mp hf).2
  have hCnz_deg : ∀ f ∈ Cnz, f.totalDegree ≤ d := by
    intro f hf
    have hmem : f ∈ AlgCircuitClass F n s d :=
      mem_algCircuitClassFinset_iff.mp (Finset.mem_filter.mp hf).1
    exact hmem.totalDegree_le
  obtain ⟨H, hH_card, hH_hit⟩ :=
    exists_finiteFieldHittingSet_of_card_pow_lt Cnz hCnz_nz hCnz_deg hCnz_card
  refine ⟨H, hH_card, fun f hf hfnz => ?_⟩
  have hf_mem : f ∈ Cnz := Finset.mem_filter.mpr ⟨mem_algCircuitClassFinset_iff.mpr hf, hfnz⟩
  exact hH_hit f hf_mem hfnz

/-- Explicit `Finset` enumerating all `s`-definable polynomials in `ExpSumClass F n s d`. -/
noncomputable def expSumClassFinset (F : Type) [CommSemiring F] [Fintype F] [DecidableEq F]
    (n s d : Nat) : Finset (MvPolynomial (Fin n) F) :=
  ((Finset.range (s + 1)).biUnion fun w =>
    if _ : n + w ≤ s then
      (algCircuitClassFinset F (n + w) s s).image (expSumEvalPoly (n := n) (w := w))
    else ∅).filter (fun f => f.totalDegree ≤ d)

/-- Exact characterization of `expSumClassFinset`: matches `ExpSumClass F n s d`. -/
theorem mem_expSumClassFinset_iff {F : Type} [CommSemiring F] [Fintype F] [DecidableEq F]
    {n s d : Nat} {f : MvPolynomial (Fin n) F} :
    f ∈ expSumClassFinset F n s d ↔ f ∈ ExpSumClass F n s d := by
  unfold expSumClassFinset ExpSumClass
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨⟨w, _, hmem⟩, hdeg⟩
    refine ⟨hdeg, ?_⟩
    split_ifs at hmem with hnw
    · rcases Finset.mem_image.mp hmem with ⟨g, hg, rfl⟩
      exact ⟨w, hnw, g, mem_algCircuitClassFinset_iff.mp hg, rfl⟩
    · simp at hmem
  · rintro ⟨hdeg, w, hnw, g, hg, rfl⟩
    refine ⟨⟨w, by omega, ?_⟩, hdeg⟩
    simp only [hnw, ↓reduceDIte, Finset.mem_image]
    exact ⟨g, mem_algCircuitClassFinset_iff.mpr hg, rfl⟩

/-- Cardinality bound for `ExpSumClass F n s d`: at most
`(s + 1)^2 * (1 + |F| + s + 2 * s^2)^s`. -/
theorem card_expSumClassFinset_le (F : Type) [CommSemiring F] [Fintype F] [DecidableEq F]
    (n s d : Nat) :
    (expSumClassFinset F n s d).card ≤
      (s + 1) ^ 2 * (1 + Fintype.card F + s + 2 * s ^ 2) ^ s := by
  unfold expSumClassFinset
  have h1 : (Finset.filter (fun f : MvPolynomial (Fin n) F => f.totalDegree ≤ d)
      ((Finset.range (s + 1)).biUnion fun w =>
        if _ : n + w ≤ s then
          (algCircuitClassFinset F (n + w) s s).image (expSumEvalPoly (n := n) (w := w))
        else ∅)).card ≤
      ∑ w ∈ Finset.range (s + 1),
        (if _ : n + w ≤ s then
          (algCircuitClassFinset F (n + w) s s).image (expSumEvalPoly (n := n) (w := w))
        else ∅).card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans Finset.card_biUnion_le
  have hterm : ∀ w ∈ Finset.range (s + 1),
      (if _ : n + w ≤ s then
        (algCircuitClassFinset F (n + w) s s).image (expSumEvalPoly (n := n) (w := w))
      else ∅).card ≤ (s + 1) * (1 + Fintype.card F + s + 2 * s ^ 2) ^ s := by
    intro w _
    split_ifs with hnw
    · refine Finset.card_image_le.trans ((card_algCircuitClassFinset_le F (n + w) s s).trans ?_)
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ s)
      omega
    · simp
  calc _
      ≤ ∑ w ∈ Finset.range (s + 1),
          (if _ : n + w ≤ s then
            (algCircuitClassFinset F (n + w) s s).image (expSumEvalPoly (n := n) (w := w))
          else ∅).card := h1
    _ ≤ ∑ _w ∈ Finset.range (s + 1), (s + 1) * (1 + Fintype.card F + s + 2 * s ^ 2) ^ s :=
        Finset.sum_le_sum hterm
    _ = (s + 1) ^ 2 * (1 + Fintype.card F + s + 2 * s ^ 2) ^ s := by
        simp [Finset.sum_const, pow_two, mul_assoc]

/-- **Lemma 3.9 (Inline Finite-Field Hitting Sets for `VNP` Exponential Sums):**
Whenever `(s + 1)^2 * (1 + |F| + s + 2 * s^2)^s * d^t < |K|^t`, there exists a hitting set
`H ⊆ K^n` of size `≤ t` for `ExpSumClass F n s d`. -/
theorem exists_hittingSet_expSumClass
    {F K : Type} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    {n s d t : Nat}
    (hcard : (s + 1) ^ 2 * (1 + Fintype.card F + s + 2 * s ^ 2) ^ s * d ^ t <
      (Fintype.card K) ^ t) :
    ∃ H : Finset (Fin n → K),
      H.card ≤ t ∧ FiniteFieldHittingSet F K n (ExpSumClass F n s d) H := by
  let Cnz := (expSumClassFinset F n s d).filter (· ≠ 0)
  have hCnz_card : Cnz.card * d ^ t < (Fintype.card K) ^ t := by
    have hle : Cnz.card ≤ (expSumClassFinset F n s d).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    exact (Nat.mul_le_mul_right _ (hle.trans (card_expSumClassFinset_le F n s d))).trans_lt
      hcard
  have hCnz_nz : ∀ f ∈ Cnz, f ≠ 0 := fun _ hf => (Finset.mem_filter.mp hf).2
  have hCnz_deg : ∀ f ∈ Cnz, f.totalDegree ≤ d := fun _ hf =>
    (mem_expSumClassFinset_iff.mp (Finset.mem_filter.mp hf).1).1
  obtain ⟨H, hH_card, hH_hit⟩ :=
    exists_finiteFieldHittingSet_of_card_pow_lt Cnz hCnz_nz hCnz_deg hCnz_card
  refine ⟨H, hH_card, fun f hf hfnz => ?_⟩
  have hf_mem : f ∈ Cnz := Finset.mem_filter.mpr ⟨mem_expSumClassFinset_iff.mpr hf, hfnz⟩
  exact hH_hit f hf_mem hfnz

/-! ## Section 3: Explicit Finite-Field Equations from Hitting Sets (`Theorem 4.1`) -/

/-- Evaluate the bounded-degree monomial `monomialExp m` at a point `a : Fin n → K`. -/
def evalMonomialAt {K : Type} [CommSemiring K] {n d : Nat}
    (a : Fin n → K) (m : MonomialBound n d) : K :=
  ∏ k : Fin n, a k ^ monomialExp m k

/-- Evaluate `polyOfCoeffVec n d c` at `a : Fin n → K` via `algebraMap F K`. -/
theorem eval₂_polyOfCoeffVec {F K : Type} [CommSemiring F] [CommSemiring K] [Algebra F K]
    {n d : Nat} (a : Fin n → K) (c : MonomialBound n d → F) :
    MvPolynomial.eval₂ (algebraMap F K) a (polyOfCoeffVec n d c) =
      ∑ m : MonomialBound n d, algebraMap F K (c m) * evalMonomialAt a m := by
  unfold polyOfCoeffVec evalMonomialAt
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- Evaluate any `g : MvPolynomial (Fin n) F` of total degree `≤ d` at `a : Fin n → K` as an
inner product of `coeffVec n d g` with `evalMonomialAt a`. -/
theorem eval₂_eq_sum_coeffVec {F K : Type} [CommSemiring F] [CommSemiring K] [Algebra F K]
    {n d : Nat} (a : Fin n → K) {g : MvPolynomial (Fin n) F} (hg : g.totalDegree ≤ d) :
    MvPolynomial.eval₂ (algebraMap F K) a g =
      ∑ m : MonomialBound n d, algebraMap F K (coeffVec n d g m) * evalMonomialAt a m := by
  conv_lhs => rw [← polyOfCoeffVec_coeffVec_of_totalDegree_le hg]
  exact eval₂_polyOfCoeffVec a (coeffVec n d g)

/-- The `i`-th `F`-coordinate of `evalMonomialAt a m` with respect to an `F`-basis `b` of `K`. -/
noncomputable def evalCoord {F K : Type} [Field F] [Field K] [Algebra F K]
    {n d r : Nat} (b : Module.Basis (Fin r) F K)
    (a : Fin n → K) (i : Fin r) (m : MonomialBound n d) : F :=
  b.coord i (evalMonomialAt a m)

/-- **Linear Evaluation Coordinate Identity (`sum_coeffVec_mul_evalCoord`):**
For any `g` of degree `≤ d`, the `F`-inner product of `coeffVec n d g` with `evalCoord b a i`
equals the `i`-th basis coordinate `b.coord i (g(a))`. -/
theorem sum_coeffVec_mul_evalCoord {F K : Type} [Field F] [Field K] [Algebra F K]
    {n d r : Nat} (b : Module.Basis (Fin r) F K)
    (a : Fin n → K) (i : Fin r) {g : MvPolynomial (Fin n) F} (hg : g.totalDegree ≤ d) :
    ∑ m : MonomialBound n d, coeffVec n d g m * evalCoord b a i m =
      b.coord i (MvPolynomial.eval₂ (algebraMap F K) a g) := by
  rw [eval₂_eq_sum_coeffVec a hg, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hsmul : algebraMap F K (coeffVec n d g m) * evalMonomialAt a m =
      coeffVec n d g m • evalMonomialAt a m := (Algebra.smul_def _ _).symm
  rw [hsmul, LinearMap.map_smul, smul_eq_mul, evalCoord]

/-- Basis zero-testing criterion: `x : K` is `0` iff all `r` basis coordinates vanish. -/
theorem basis_coord_eq_zero_iff {F K : Type} [Field F] [Field K] [Algebra F K]
    {r : Nat} (b : Module.Basis (Fin r) F K) (x : K) :
    x = 0 ↔ ∀ i : Fin r, b.coord i x = 0 := by
  constructor
  · intro hx i
    simp [hx]
  · intro hall
    rw [← b.sum_repr x]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : b.repr x i = 0 := hall i
    simp [hi]

/-- Finite-field `OR` indicator polynomial `1 - ∏_m (1 - z_m^{|F|-1})` on `MonomialBound n d`. -/
noncomputable def orPolyFF (F : Type) [Field F] [Fintype F] (n d : Nat) :
    MvPolynomial (MonomialBound n d) F :=
  1 - ∏ m : MonomialBound n d, (1 - MvPolynomial.X m ^ (Fintype.card F - 1))

private theorem pow_card_sub_one_ite {F : Type} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    x ^ (Fintype.card F - 1) = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · subst hx
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    simp [zero_pow (show Fintype.card F - 1 ≠ 0 by omega)]
  · simp [hx, FiniteField.pow_card_sub_one_eq_one x hx]

/-- Exact `{0, 1}` semantics of `orPolyFF`: evaluates to `0` at `c = 0` and `1` for every `c ≠ 0`. -/
theorem eval_orPolyFF {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : Nat}
    (c : MonomialBound n d → F) :
    MvPolynomial.eval c (orPolyFF F n d) = if c = 0 then 0 else 1 := by
  unfold orPolyFF
  simp only [map_sub, map_one, map_prod, map_pow, MvPolynomial.eval_X]
  by_cases hc : c = 0
  · subst hc
    have hprod : ∏ m : MonomialBound n d, (1 - (0 : F) ^ (Fintype.card F - 1)) = 1 := by
      refine Finset.prod_eq_one fun m _ => ?_
      rw [pow_card_sub_one_ite]
      simp
    simp [hprod]
  · have hex : ∃ m : MonomialBound n d, c m ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc (funext hall)
    obtain ⟨m₀, hm₀⟩ := hex
    have hprod : ∏ m : MonomialBound n d, (1 - c m ^ (Fintype.card F - 1)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_
      rw [pow_card_sub_one_ite]
      simp [hm₀]
    simp [hc, hprod]

/-- Linear evaluation form `∑_m evalCoord b a i m · z_m` on coefficient space `MonomialBound n d`. -/
noncomputable def linearFormFF {F K : Type} [Field F] [Field K] [Algebra F K]
    {n d r : Nat} (b : Module.Basis (Fin r) F K)
    (a : Fin n → K) (i : Fin r) : MvPolynomial (MonomialBound n d) F :=
  ∑ m : MonomialBound n d, MvPolynomial.C (evalCoord b a i m) * MvPolynomial.X m

/-- **Explicit `CKRST '20` Finite-Field Equation Polynomial (`ckrstFFEqPoly`, Theorem 4.1):**
`P_N(z) = OR(z) · ∏_{a ∈ H} ∏_{i < r} (1 - (∑_m z_m · Φ_i(m(a)))^{|F|-1})`. -/
noncomputable def ckrstFFEqPoly (F : Type) {K : Type} [Field F] [Fintype F]
    [Field K] [Algebra F K] {n d r : Nat} (b : Module.Basis (Fin r) F K)
    (H : Finset (Fin n → K)) : MvPolynomial (MonomialBound n d) F :=
  orPolyFF F n d *
    ∏ a ∈ H, ∏ i : Fin r, (1 - (linearFormFF b a i) ^ (Fintype.card F - 1))

/-- **Exact `{0, 1}` Semantics of `ckrstFFEqPoly` (`eval_ckrstFFEqPoly_eq_one_iff`):**
For every `n`-variate polynomial `g` of total degree `≤ d` over `F`, `ckrstFFEqPoly F b H`
evaluates on `coeffVec n d g` to `1` if `g ≠ 0` and `g` vanishes on `H`, and to `0` otherwise. -/
theorem eval_ckrstFFEqPoly_dichotomy {F K : Type} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] {n d r : Nat} (b : Module.Basis (Fin r) F K)
    (H : Finset (Fin n → K)) {g : MvPolynomial (Fin n) F} (hg : g.totalDegree ≤ d) :
    ((g ≠ 0 ∧ ∀ a ∈ H, MvPolynomial.eval₂ (algebraMap F K) a g = 0) →
      MvPolynomial.eval (coeffVec n d g) (ckrstFFEqPoly F b H) = 1) ∧
    (¬ (g ≠ 0 ∧ ∀ a ∈ H, MvPolynomial.eval₂ (algebraMap F K) a g = 0) →
      MvPolynomial.eval (coeffVec n d g) (ckrstFFEqPoly F b H) = 0) := by
  classical
  unfold ckrstFFEqPoly
  have hc_zero : coeffVec n d g = 0 ↔ g = 0 := by
    constructor
    · intro h0
      rw [← polyOfCoeffVec_coeffVec_of_totalDegree_le hg, h0]
      simp [polyOfCoeffVec]
    · intro h0
      subst h0
      exact coeffVec_zero n d
  have hlin : ∀ (a : Fin n → K) (i : Fin r),
      MvPolynomial.eval (coeffVec n d g) (linearFormFF b a i) =
        b.coord i (MvPolynomial.eval₂ (algebraMap F K) a g) := by
    intro a i
    unfold linearFormFF
    rw [map_sum]
    calc ∑ m : MonomialBound n d,
          MvPolynomial.eval (coeffVec n d g)
            (MvPolynomial.C (evalCoord b a i m) * MvPolynomial.X m)
        = ∑ m : MonomialBound n d, coeffVec n d g m * evalCoord b a i m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp [mul_comm]
      _ = b.coord i (MvPolynomial.eval₂ (algebraMap F K) a g) :=
            sum_coeffVec_mul_evalCoord b a i hg
  constructor
  · intro hcond
    rw [map_mul, eval_orPolyFF, map_prod]
    have hc_ne : coeffVec n d g ≠ 0 := fun h0 => hcond.1 (hc_zero.mp h0)
    have hprod : ∏ a ∈ H, MvPolynomial.eval (coeffVec n d g)
        (∏ i : Fin r, (1 - (linearFormFF b a i) ^ (Fintype.card F - 1))) = 1 := by
      refine Finset.prod_eq_one fun a ha => ?_
      rw [map_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      simp only [map_sub, map_one, map_pow, hlin a i, hcond.2 a ha, map_zero]
      rw [pow_card_sub_one_ite]
      simp
    simp only [hc_ne, ↓reduceIte, hprod, mul_one]
  · intro hnot
    rw [map_mul, eval_orPolyFF, map_prod]
    by_cases hg0 : g = 0
    · have hc0 : coeffVec n d g = 0 := hc_zero.mpr hg0
      simp [hc0]
    · have hnotall : ¬ ∀ a ∈ H, MvPolynomial.eval₂ (algebraMap F K) a g = 0 := fun hall =>
        hnot ⟨hg0, hall⟩
      push Not at hnotall
      obtain ⟨a₀, ha₀H, ha₀_nz⟩ := hnotall
      have hex_i : ∃ i : Fin r, b.coord i (MvPolynomial.eval₂ (algebraMap F K) a₀ g) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact ha₀_nz ((basis_coord_eq_zero_iff b _).mpr hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hi₀_repr : b.repr (MvPolynomial.eval₂ (algebraMap F K) a₀ g) i₀ ≠ 0 := hi₀
      have hinner : MvPolynomial.eval (coeffVec n d g)
          (∏ i : Fin r, (1 - (linearFormFF b a₀ i) ^ (Fintype.card F - 1))) = 0 := by
        rw [map_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp only [map_sub, map_one, map_pow, hlin a₀ i₀]
        rw [pow_card_sub_one_ite]
        simp [hi₀_repr]
      have hprod0 : ∏ a ∈ H, MvPolynomial.eval (coeffVec n d g)
          (∏ i : Fin r, (1 - (linearFormFF b a i) ^ (Fintype.card F - 1))) = 0 :=
        Finset.prod_eq_zero ha₀H hinner
      rw [hprod0, mul_zero]

/-- Corollary: `ckrstFFEqPoly F b H` evaluates to `1` on `coeffVec n d g` iff `g ≠ 0` and
`g` vanishes identically on `H`. -/
theorem eval_ckrstFFEqPoly_eq_one_iff {F K : Type} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] {n d r : Nat} (b : Module.Basis (Fin r) F K)
    (H : Finset (Fin n → K)) {g : MvPolynomial (Fin n) F} (hg : g.totalDegree ≤ d) :
    MvPolynomial.eval (coeffVec n d g) (ckrstFFEqPoly F b H) = 1 ↔
      (g ≠ 0 ∧ ∀ a ∈ H, MvPolynomial.eval₂ (algebraMap F K) a g = 0) := by
  have hd := eval_ckrstFFEqPoly_dichotomy b H hg
  constructor
  · intro hev
    by_contra hnot
    exact zero_ne_one ((hd.2 hnot).symm.trans hev)
  · exact hd.1

/-! ### Subsection 3A: Constructive `ArithCirc` / `ArithDAG` Compilation and Size/Degree Bounds -/

/-- Formula subtraction `1 - a` in `ArithCirc F N` (`1 + (-1) * a`). -/
def circOneSub {F : Type} [CommRing F] {N : Nat} (a : ArithCirc F N) : ArithCirc F N :=
  .add (.const 1) (.mul (.const (-1)) a)

/-- Formula power `a ^ e` in `ArithCirc F N` via repeated multiplication (`e = 0 ↦ 1`). -/
def circPow {F : Type} [CommRing F] {N : Nat} (a : ArithCirc F N) : Nat → ArithCirc F N
  | 0 => .const 1
  | 1 => a
  | e + 2 => .mul a (circPow a (e + 1))

/-- Sum of a list of `ArithCirc F N` formulas (`[] ↦ 0`). -/
def circSum {F : Type} [CommRing F] {N : Nat} : List (ArithCirc F N) → ArithCirc F N
  | [] => .const 0
  | [a] => a
  | a :: b :: rest => .add a (circSum (b :: rest))

/-- Product of a list of `ArithCirc F N` formulas (`[] ↦ 1`). -/
def circProd {F : Type} [CommRing F] {N : Nat} : List (ArithCirc F N) → ArithCirc F N
  | [] => .const 1
  | [a] => a
  | a :: b :: rest => .mul a (circProd (b :: rest))

/-- Polynomial, size, and degree specification of `circOneSub`. -/
theorem circOneSub_spec {F : Type} [CommRing F] {N : Nat} (a : ArithCirc F N) :
    (circOneSub a).toMvPoly = 1 - a.toMvPoly ∧
    (circOneSub a).size = a.size + 4 ∧
    (circOneSub a).degree = a.degree := by
  refine ⟨?_, by simp [circOneSub, ArithCirc.size]; omega,
    by simp [circOneSub, ArithCirc.degree]⟩
  simp only [circOneSub, ArithCirc.toMvPoly, ArithCirc.evalRing, map_one, map_neg, neg_one_mul]
  ring

/-- Polynomial, size, and degree specification of `circPow`. -/
theorem circPow_spec {F : Type} [CommRing F] {N : Nat} (a : ArithCirc F N) :
    ∀ e : Nat,
      (circPow a e).toMvPoly = a.toMvPoly ^ e ∧
      (circPow a e).size ≤ max 1 (e * (a.size + 1)) ∧
      (circPow a e).degree = e * a.degree
  | 0 => ⟨by simp [circPow, ArithCirc.toMvPoly, ArithCirc.evalRing],
      by simp [circPow, ArithCirc.size], by simp [circPow, ArithCirc.degree]⟩
  | 1 => ⟨by simp [circPow], by simp [circPow], by simp [circPow]⟩
  | e + 2 => by
      have ih := circPow_spec a (e + 1)
      refine ⟨?_, ?_, ?_⟩
      · simp only [circPow, ArithCirc.toMvPoly, ArithCirc.evalRing] at ih ⊢
        rw [ih.1]
        ring
      · simp only [circPow, ArithCirc.size]
        have h1 : (circPow a (e + 1)).size ≤ (e + 1) * (a.size + 1) := by
          have ha : 1 ≤ (e + 1) * (a.size + 1) := by nlinarith [a.size_pos]
          exact ih.2.1.trans (max_le ha (le_refl _))
        have h2 : 1 + a.size + (e + 1) * (a.size + 1) = (e + 2) * (a.size + 1) := by ring
        exact (by omega : 1 + a.size + (circPow a (e + 1)).size ≤ (e + 2) * (a.size + 1)).trans
          (le_max_right _ _)
      · simp only [circPow, ArithCirc.degree, ih.2.2]
        ring

/-- Polynomial, size, and degree specification of `circSum`. -/
theorem circSum_spec {F : Type} [CommRing F] {N : Nat} :
    ∀ (xs : List (ArithCirc F N)),
      (circSum xs).toMvPoly = (xs.map ArithCirc.toMvPoly).sum ∧
      (∀ B : Nat, (∀ x ∈ xs, x.size ≤ B) → (circSum xs).size ≤ xs.length * (B + 1) + 1) ∧
      (∀ D : Nat, (∀ x ∈ xs, x.degree ≤ D) → (circSum xs).degree ≤ D)
  | [] => ⟨by simp [circSum, ArithCirc.toMvPoly, ArithCirc.evalRing],
      fun _ _ => by simp [circSum, ArithCirc.size],
      fun _ _ => by simp [circSum, ArithCirc.degree]⟩
  | [a] => ⟨by simp [circSum],
      fun B hB => by
        have := hB a List.mem_cons_self
        simp only [circSum, List.length_singleton, Nat.one_mul]; omega,
      fun D hD => hD a List.mem_cons_self⟩
  | a :: b :: rest => by
      have ih := circSum_spec (b :: rest)
      refine ⟨?_, ?_, ?_⟩
      · simp only [circSum, ArithCirc.toMvPoly, ArithCirc.evalRing, List.map_cons, List.sum_cons]
        exact congrArg (a.toMvPoly + ·) ih.1
      · intro B hB
        have ha := hB a List.mem_cons_self
        have htl := ih.2.1 B (fun x hx => hB x (List.mem_cons_of_mem a hx))
        simp only [circSum, ArithCirc.size, List.length_cons] at htl ⊢
        nlinarith
      · intro D hD
        have ha := hD a List.mem_cons_self
        have htl := ih.2.2 D (fun x hx => hD x (List.mem_cons_of_mem a hx))
        simp only [circSum, ArithCirc.degree]
        exact max_le ha htl

/-- Polynomial, size, and degree specification of `circProd`. -/
theorem circProd_spec {F : Type} [CommRing F] {N : Nat} :
    ∀ (xs : List (ArithCirc F N)),
      (circProd xs).toMvPoly = (xs.map ArithCirc.toMvPoly).prod ∧
      (∀ B : Nat, (∀ x ∈ xs, x.size ≤ B) → (circProd xs).size ≤ xs.length * (B + 1) + 1) ∧
      (∀ D : Nat, (∀ x ∈ xs, x.degree ≤ D) → (circProd xs).degree ≤ xs.length * D)
  | [] => ⟨by simp [circProd, ArithCirc.toMvPoly, ArithCirc.evalRing],
      fun _ _ => by simp [circProd, ArithCirc.size],
      fun _ _ => by simp [circProd, ArithCirc.degree]⟩
  | [a] => ⟨by simp [circProd],
      fun B hB => by
        have := hB a List.mem_cons_self
        simp only [circProd, List.length_singleton, Nat.one_mul]; omega,
      fun D hD => by
        simpa [circProd] using hD a List.mem_cons_self⟩
  | a :: b :: rest => by
      have ih := circProd_spec (b :: rest)
      refine ⟨?_, ?_, ?_⟩
      · simp only [circProd, ArithCirc.toMvPoly, ArithCirc.evalRing, List.map_cons, List.prod_cons]
        exact congrArg (a.toMvPoly * ·) ih.1
      · intro B hB
        have ha := hB a List.mem_cons_self
        have htl := ih.2.1 B (fun x hx => hB x (List.mem_cons_of_mem a hx))
        simp only [circProd, ArithCirc.size, List.length_cons] at htl ⊢
        nlinarith
      · intro D hD
        have ha := hD a List.mem_cons_self
        have htl := ih.2.2 D (fun x hx => hD x (List.mem_cons_of_mem a hx))
        simp only [circProd, ArithCirc.degree, List.length_cons] at htl ⊢
        nlinarith

/-- Explicit formula `ArithCirc F N` compiling the finite-field equation
`OR(z) · ∏_{c ∈ linForms} (1 - (∑_m c_m z_m)^e)`. -/
def ffEqCircFromForms {F : Type} [CommRing F] {N : Nat} (e : Nat)
    (linForms : List (Fin N → F)) : ArithCirc F N :=
  let orTerms : List (ArithCirc F N) :=
    (List.finRange N).map fun m => circOneSub (circPow (.var m) e)
  let orCirc := circOneSub (circProd orTerms)
  let linTerms := linForms.map fun coeffs =>
    let linSum := circSum ((List.finRange N).map fun m => .mul (.const (coeffs m)) (.var m))
    circOneSub (circPow linSum e)
  .mul orCirc (circProd linTerms)

/-- **Constructibility of `ckrstFFEqPoly` (`ckrstFFEqPoly_hasAlgCircuitSize`):**
Compiles `ckrstFFEqPoly F b H` into a well-formed `ArithDAG F (monomialDim n d)` of syntactic
degree `≤ (q - 1) * (N + |H| * r)` and gate size `≤ 10 * q * N * (|H| * r + 1)`. -/
theorem ckrstFFEqPoly_hasAlgCircuitSize {F K : Type} [Field F] [Fintype F]
    [Field K] [Algebra F K] {n d r : Nat} (b : Module.Basis (Fin r) F K)
    (H : Finset (Fin n → K)) :
    HasAlgCircuitSize F (monomialDim n d) (ckrstFFEqPoly F b H)
      (10 * Fintype.card F * monomialDim n d * (H.card * r + 1))
      ((Fintype.card F - 1) * (monomialDim n d + H.card * r)) := by
  classical
  let q := Fintype.card F
  let e := q - 1
  let N := monomialDim n d
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have he1 : 1 ≤ e := by omega
  have hN1 : 1 ≤ N := monomialDim_pos n d
  let HList : List (Fin n → K) := H.toList
  let linForms : List (MonomialBound n d → F) :=
    HList.flatMap fun a => (List.finRange r).map fun i => evalCoord b a i
  have hlin_len : linForms.length = H.card * r := by
    simp [linForms, HList, List.length_flatMap, List.map_const']
  let C := ffEqCircFromForms e linForms
  have hlen_fr : (List.finRange N).length = N := List.length_finRange
  let orTerms : List (ArithCirc F N) :=
    (List.finRange N).map fun m => circOneSub (circPow (.var m) e)
  have horTerms_len : orTerms.length = N := by simp [orTerms, hlen_fr]
  have horTerms_sz : ∀ x ∈ orTerms, x.size ≤ 2 * e + 4 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
    have hp := circPow_spec (.var m : ArithCirc F N) e
    have hs := circOneSub_spec (circPow (.var m : ArithCirc F N) e)
    rw [hs.2.1]
    have h1 : (circPow (.var m : ArithCirc F N) e).size ≤ 2 * e := by
      have : max 1 (e * ((ArithCirc.var m : ArithCirc F N).size + 1)) = 2 * e := by
        simp [ArithCirc.size]
        omega
      exact hp.2.1.trans (le_of_eq this)
    omega
  have horTerms_deg : ∀ x ∈ orTerms, x.degree ≤ e := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
    have hp := circPow_spec (.var m : ArithCirc F N) e
    have hs := circOneSub_spec (circPow (.var m : ArithCirc F N) e)
    rw [hs.2.2, hp.2.2]
    simp [ArithCirc.degree]
  have horProd := circProd_spec orTerms
  have horCirc := circOneSub_spec (circProd orTerms)
  let linTerms := linForms.map fun coeffs =>
    let linSum := circSum ((List.finRange N).map fun m => .mul (.const (coeffs m)) (.var m))
    circOneSub (circPow linSum e)
  have hlinTerms_len : linTerms.length = H.card * r := by simp [linTerms, hlin_len]
  have hlinTerms_sz : ∀ x ∈ linTerms, x.size ≤ e * (4 * N + 2) + 4 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨coeffs, _, rfl⟩
    let ms := (List.finRange N).map fun m =>
      (ArithCirc.mul (.const (coeffs m)) (.var m) : ArithCirc F N)
    have hsum := circSum_spec ms
    have hsum_sz : (circSum ms).size ≤ 4 * N + 1 := by
      have h1 := hsum.2.1 3 (fun t ht => by
        rcases List.mem_map.mp ht with ⟨m, _, rfl⟩; simp [ArithCirc.size])
      have hlen_ms : ms.length = N := by simp [ms, hlen_fr]
      rw [hlen_ms] at h1
      linarith
    have hp := circPow_spec (circSum ms) e
    have hs := circOneSub_spec (circPow (circSum ms) e)
    rw [hs.2.1]
    have hp_sz : (circPow (circSum ms) e).size ≤ e * (4 * N + 2) := by
      have hge1 : 1 ≤ e * ((circSum ms).size + 1) := by nlinarith [(circSum ms).size_pos]
      calc (circPow (circSum ms) e).size
          ≤ max 1 (e * ((circSum ms).size + 1)) := hp.2.1
        _ = e * ((circSum ms).size + 1) := max_eq_right hge1
        _ ≤ e * (4 * N + 2) := Nat.mul_le_mul_left e (by omega)
    omega
  have hlinTerms_deg : ∀ x ∈ linTerms, x.degree ≤ e := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨coeffs, _, rfl⟩
    let ms := (List.finRange N).map fun m =>
      (ArithCirc.mul (.const (coeffs m)) (.var m) : ArithCirc F N)
    have hsum := circSum_spec ms
    have hsum_deg : (circSum ms).degree ≤ 1 := hsum.2.2 1 (fun t ht => by
      rcases List.mem_map.mp ht with ⟨m, _, rfl⟩; simp [ArithCirc.degree])
    have hp := circPow_spec (circSum ms) e
    have hs := circOneSub_spec (circPow (circSum ms) e)
    rw [hs.2.2, hp.2.2]
    exact (Nat.mul_le_mul_left e hsum_deg).trans (Nat.mul_one e).le
  have hlinProd := circProd_spec linTerms
  have hC_poly : C.toMvPoly = ckrstFFEqPoly F b H := by
    change (circOneSub (circProd orTerms)).toMvPoly * (circProd linTerms).toMvPoly =
      ckrstFFEqPoly F b H
    rw [horCirc.1, horProd.1, hlinProd.1]
    have hor_eq : 1 - (orTerms.map ArithCirc.toMvPoly).prod = orPolyFF F n d := by
      unfold orPolyFF
      congr 1
      have hmap : orTerms.map ArithCirc.toMvPoly =
          (List.finRange N).map fun m => (1 - MvPolynomial.X m ^ e : MvPolynomial (Fin N) F) := by
        simp only [orTerms, List.map_map]
        refine List.map_congr_left fun m _ => ?_
        change (circOneSub (circPow (.var m) e)).toMvPoly = _
        rw [(circOneSub_spec _).1, (circPow_spec _ _).1]
        simp [ArithCirc.toMvPoly, ArithCirc.evalRing]
      rw [hmap, ← Fin.prod_univ_def]
    have hlin_eq : (linTerms.map ArithCirc.toMvPoly).prod =
        ∏ a ∈ H, ∏ i : Fin r, (1 - (linearFormFF b a i) ^ e) := by
      have hmap : linTerms.map ArithCirc.toMvPoly =
          linForms.map fun coeffs =>
            (1 - (∑ m : Fin N, MvPolynomial.C (coeffs m) * MvPolynomial.X m) ^ e :
              MvPolynomial (Fin N) F) := by
        simp only [linTerms, List.map_map]
        refine List.map_congr_left fun coeffs _ => ?_
        let ms := (List.finRange N).map fun m =>
          (ArithCirc.mul (.const (coeffs m)) (.var m) : ArithCirc F N)
        change (circOneSub (circPow (circSum ms) e)).toMvPoly = _
        rw [(circOneSub_spec _).1, (circPow_spec _ _).1, (circSum_spec ms).1]
        have hms : (ms.map ArithCirc.toMvPoly).sum =
            ∑ m : Fin N, MvPolynomial.C (coeffs m) * MvPolynomial.X m := by
          simp only [ms, List.map_map]
          rw [← Fin.sum_univ_def]
          rfl
        rw [hms]
      rw [hmap]
      have h1 : ∀ a : Fin n → K,
          (((List.finRange r).map fun i => evalCoord b a i).map fun coeffs =>
            1 - (∑ m : Fin N, MvPolynomial.C (coeffs m) * MvPolynomial.X m) ^ e).prod =
          ∏ i : Fin r, (1 - (linearFormFF b a i) ^ e) := by
        intro a
        rw [List.map_map, ← Fin.prod_univ_def]
        rfl
      have hflat : ∀ (xs : List (Fin n → K)),
          ((xs.flatMap fun a => (List.finRange r).map fun i => evalCoord b a i).map fun coeffs =>
            1 - (∑ m : Fin N, MvPolynomial.C (coeffs m) * MvPolynomial.X m) ^ e).prod =
          (xs.map fun a => ∏ i : Fin r, (1 - (linearFormFF b a i) ^ e)).prod := by
        intro xs
        induction xs with
        | nil => simp
        | cons a xs ih =>
            simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
              List.prod_cons, h1 a, ih]
      rw [hflat HList]
      change (H.toList.map fun a => ∏ i : Fin r, (1 - (linearFormFF b a i) ^ e)).prod = _
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.prod_eq_multiset_prod]
    rw [hor_eq, hlin_eq]
    rfl
  have hC_sz : C.size ≤ 10 * q * N * (H.card * r + 1) := by
    have hs1 : (circOneSub (circProd orTerms)).size ≤ N * (2 * e + 5) + 5 := by
      have hp1 := horProd.2.1 (2 * e + 4) horTerms_sz
      rw [horTerms_len] at hp1
      rw [horCirc.2.1]
      linarith
    have hs2 : (circProd linTerms).size ≤ (H.card * r) * (e * (4 * N + 2) + 5) + 1 := by
      have hp2 := hlinProd.2.1 (e * (4 * N + 2) + 4) hlinTerms_sz
      rw [hlinTerms_len] at hp2
      exact hp2
    have hC_def : C.size =
        1 + (circOneSub (circProd orTerms)).size + (circProd linTerms).size := rfl
    have he_le : e ≤ q := Nat.sub_le q 1
    have hpart1 : 1 + (N * (2 * e + 5) + 5) + 1 ≤ 10 * q * N := by nlinarith
    have hpart2_step : e * (4 * N + 2) + 5 ≤ 10 * q * N := by nlinarith
    have hpart2 : (H.card * r) * (e * (4 * N + 2) + 5) ≤ 10 * q * N * (H.card * r) := by
      calc (H.card * r) * (e * (4 * N + 2) + 5)
          ≤ (H.card * r) * (10 * q * N) := Nat.mul_le_mul_left _ hpart2_step
        _ = 10 * q * N * (H.card * r) := Nat.mul_comm _ _
    calc C.size
        ≤ 1 + (N * (2 * e + 5) + 5) + ((H.card * r) * (e * (4 * N + 2) + 5) + 1) := by omega
      _ = (1 + (N * (2 * e + 5) + 5) + 1) + (H.card * r) * (e * (4 * N + 2) + 5) := by ring
      _ ≤ 10 * q * N + 10 * q * N * (H.card * r) := Nat.add_le_add hpart1 hpart2
      _ = 10 * q * N * (H.card * r + 1) := by ring
  have hC_deg : C.degree ≤ e * (N + H.card * r) := by
    have hd1 : (circOneSub (circProd orTerms)).degree ≤ N * e := by
      rw [horCirc.2.2]
      simpa [horTerms_len] using horProd.2.2 e horTerms_deg
    have hd2 : (circProd linTerms).degree ≤ (H.card * r) * e := by
      simpa [hlinTerms_len] using hlinProd.2.2 e hlinTerms_deg
    have hC_def : C.degree =
        (circOneSub (circProd orTerms)).degree + (circProd linTerms).degree := rfl
    calc C.degree
        ≤ N * e + (H.card * r) * e := by omega
      _ = e * (N + H.card * r) := by ring
  obtain ⟨D, hwf, hsz, hdeg, hpoly⟩ := C.hasAlgCircuitSize
  exact ⟨D, hwf, hsz.trans hC_sz, hdeg.trans hC_deg, hpoly.trans hC_poly⟩

/-! ### Subsection 3B: Kernel Largeness and Theorems 4.1, 1.7, and 1.9 -/

/-- `F`-linear evaluation map sending a coefficient vector `c : MonomialBound n d → F` to the
`(|H| · r)`-tuple of `F`-coordinates `Φ_i((polyOfCoeffVec c)(a))` for `a ∈ H, i < r`. -/
noncomputable def hittingEvalLinearMap {F K : Type} [Field F] [Field K] [Algebra F K]
    {n d r : Nat} (b : Module.Basis (Fin r) F K) (H : Finset (Fin n → K)) :
    (MonomialBound n d → F) →ₗ[F] ({ a // a ∈ H } × Fin r → F) where
  toFun c := fun p => ∑ m : MonomialBound n d, c m * evalCoord b p.1.val p.2 m
  map_add' c₁ c₂ := by
    funext p
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' α c := by
    funext p
    simp [Finset.mul_sum, mul_assoc]

/-- Kernel characterization: `c ∈ ker (hittingEvalLinearMap b H)` iff `polyOfCoeffVec n d c`
vanishes at every point `a ∈ H`. -/
theorem mem_ker_hittingEvalLinearMap_iff {F K : Type} [Field F] [Field K] [Algebra F K]
    {n d r : Nat} (b : Module.Basis (Fin r) F K) (H : Finset (Fin n → K))
    (c : MonomialBound n d → F) :
    c ∈ LinearMap.ker (hittingEvalLinearMap b H) ↔
      ∀ a ∈ H, MvPolynomial.eval₂ (algebraMap F K) a (polyOfCoeffVec n d c) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h0 a ha
    rw [basis_coord_eq_zero_iff b]
    intro i
    have hpt := congrFun h0 (⟨a, ha⟩, i)
    have hsum := sum_coeffVec_mul_evalCoord b a i (totalDegree_polyOfCoeffVec_le n d c)
    rw [coeffVec_polyOfCoeffVec] at hsum
    exact hsum.symm.trans hpt
  · intro hall
    funext ⟨⟨a, ha⟩, i⟩
    have hsum := sum_coeffVec_mul_evalCoord b a i (totalDegree_polyOfCoeffVec_le n d c)
    rw [coeffVec_polyOfCoeffVec] at hsum
    change ∑ m : MonomialBound n d, c m * evalCoord b a i m = 0
    rw [hsum, hall a ha, map_zero]

/-- **Linear-Algebraic Kernel Largeness (`ckrstFFEqPoly_largeness_card`):**
The number of coefficient vectors `c : MonomialBound n d → F` on which `ckrstFFEqPoly F b H`
evaluates to `1 ≠ 0` is at least `|F| ^ (monomialDim n d - |H| * r) - 1`. -/
theorem ckrstFFEqPoly_largeness_card {F K : Type} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] {n d r : Nat} (b : Module.Basis (Fin r) F K)
    (H : Finset (Fin n → K)) :
    Fintype.card F ^ (monomialDim n d - H.card * r) - 1 ≤
      (Finset.univ.filter fun c : MonomialBound n d → F =>
        MvPolynomial.eval c (ckrstFFEqPoly F b H) = 1).card := by
  classical
  let L := hittingEvalLinearMap (d := d) b H
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank F (MonomialBound n d → F) = monomialDim n d := by
    simp
  have hcod : Module.finrank F ({ a // a ∈ H } × Fin r → F) = H.card * r := by
    simp [Fintype.card_coe]
  have hrange : Module.finrank F (LinearMap.range L) ≤ H.card * r := by
    rw [← hcod]
    exact Submodule.finrank_le _
  have hker_dim : monomialDim n d - H.card * r ≤ Module.finrank F (LinearMap.ker L) := by
    omega
  have hker_card : Fintype.card F ^ (monomialDim n d - H.card * r) ≤
      Fintype.card (LinearMap.ker L) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker L)]
    exact Nat.pow_le_pow_right (Fintype.card_pos (α := F)) hker_dim
  let kerNonzero : Finset (MonomialBound n d → F) :=
    (Finset.univ.filter fun c : MonomialBound n d → F => c ∈ LinearMap.ker L ∧ c ≠ 0)
  have hker_finset_card : Fintype.card (LinearMap.ker L) ≤ kerNonzero.card + 1 := by
    have heq_univ :
        (Finset.univ.filter fun c : MonomialBound n d → F => c ∈ LinearMap.ker L).card =
          Fintype.card (LinearMap.ker L) := by
      rw [← Fintype.card_subtype]
    have hsplit :
        (Finset.univ.filter fun c : MonomialBound n d → F => c ∈ LinearMap.ker L) ⊆
          insert 0 kerNonzero := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      by_cases hc0 : c = 0
      · subst hc0; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, hc0⟩)
    calc Fintype.card (LinearMap.ker L)
        = (Finset.univ.filter fun c : MonomialBound n d → F => c ∈ LinearMap.ker L).card :=
            heq_univ.symm
      _ ≤ (insert 0 kerNonzero).card := Finset.card_le_card hsplit
      _ ≤ kerNonzero.card + 1 := Finset.card_insert_le 0 kerNonzero
  have hsub : kerNonzero ⊆
      Finset.univ.filter (fun c : MonomialBound n d → F =>
        MvPolynomial.eval c (ckrstFFEqPoly F b H) = 1) := by
    intro c hc
    simp only [kerNonzero, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have hvan := (mem_ker_hittingEvalLinearMap_iff b H c).mp hc.1
    have hgnz : polyOfCoeffVec n d c ≠ 0 := by
      intro h0
      apply hc.2
      rw [← coeffVec_polyOfCoeffVec n d c, h0, coeffVec_zero]
    have hev := (eval_ckrstFFEqPoly_eq_one_iff b H (totalDegree_polyOfCoeffVec_le n d c)).mpr
      ⟨hgnz, hvan⟩
    simpa [coeffVec_polyOfCoeffVec] using hev
  have hle : kerNonzero.card ≤
      (Finset.univ.filter fun c : MonomialBound n d → F =>
        MvPolynomial.eval c (ckrstFFEqPoly F b H) = 1).card :=
    Finset.card_le_card hsub
  omega

/-- **Theorem 4.1 (`CKRST '20`, Finite-Field Hitting Sets Yield `VP`-Natural Equations):**
Let `F` be a finite field of size `q`, `K` a finite extension of degree `r = [K : F]` with basis
`b`, and `H ⊆ K^n` a hitting set for `C ⊆ F[x₁,…,xₙ]` with `|H| * r < monomialDim n d`. Then
`P := ckrstFFEqPoly F b H` is a witness-nontrivial equation (`IsNontrivialEquation`) for `C`,
computable by an `ArithDAG` of size `≤ 10 * q * N * (|H| * r + 1)` and degree
`≤ (q - 1) * (N + |H| * r)`, inducing a certified `AlgNaturalProof` with at least
`q ^ (N - |H| * r) - 1` accepting coefficient vectors. -/
theorem ckrst20_thm4_1_finite_field_equation {F K : Type} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] {n d r : Nat} (b : Module.Basis (Fin r) F K)
    {C : PolyClass F n} {H : Finset (Fin n → K)}
    (hHit : FiniteFieldHittingSet F K n C H) (hdim : H.card * r < monomialDim n d) :
    let P := ckrstFFEqPoly F b H
    let S_bd := 10 * Fintype.card F * monomialDim n d * (H.card * r + 1)
    let D_bd := (Fintype.card F - 1) * (monomialDim n d + H.card * r)
    IsNontrivialEquation F n d C P ∧
    HasAlgCircuitSize F (monomialDim n d) P S_bd D_bd ∧
    Nonempty (AlgNaturalProof F n d C (AlgCircuitClass F (monomialDim n d) S_bd D_bd)) ∧
    Fintype.card F ^ (monomialDim n d - H.card * r) - 1 ≤
      (Finset.univ.filter fun c : MonomialBound n d → F => MvPolynomial.eval c P = 1).card := by
  intro P S_bd D_bd
  have hEq : IsEquationFor F n d C P := by
    intro f hfC hfd
    refine (eval_ckrstFFEqPoly_dichotomy b H hfd).2 fun hcond => ?_
    obtain ⟨a, haH, hanz⟩ := hHit f hfC hcond.1
    exact hanz (hcond.2 a haH)
  have hlarge : Fintype.card F ^ (monomialDim n d - H.card * r) - 1 ≤
      (Finset.univ.filter fun c : MonomialBound n d → F => MvPolynomial.eval c P = 1).card :=
    ckrstFFEqPoly_largeness_card (d := d) b H
  have hpos_diff : 1 ≤ monomialDim n d - H.card * r := by omega
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpow_ge : 2 ≤ Fintype.card F ^ (monomialDim n d - H.card * r) :=
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ Fintype.card F ^ 1 := Nat.pow_le_pow_left hq2 1
      _ ≤ Fintype.card F ^ (monomialDim n d - H.card * r) :=
          Nat.pow_le_pow_right Fintype.card_pos hpos_diff
  have hcard_pos : 0 <
      (Finset.univ.filter fun c : MonomialBound n d → F => MvPolynomial.eval c P = 1).card := by
    omega
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hcard_pos
  have hc₀_eval : MvPolynomial.eval c₀ P = 1 := (Finset.mem_filter.mp hc₀).2
  have hNontriv : IsNontrivialEquation F n d C P := by
    refine ⟨hEq, polyOfCoeffVec n d c₀, totalDegree_polyOfCoeffVec_le n d c₀, ?_⟩
    rw [coeffVec_polyOfCoeffVec, hc₀_eval]
    exact one_ne_zero
  have hCirc := ckrstFFEqPoly_hasAlgCircuitSize (d := d) b H
  exact ⟨hNontriv, hCirc, ⟨hNontriv.toAlgNaturalProof hCirc⟩, hlarge⟩

/-! ## Section 4: `VP_F` and `VNP_F` Equations (`Theorems 1.7 & 1.9`) and `ZMod 5` Witness -/

/-- **Theorem 1.7 (`CKRST '20`, Existence of `VP_F`-Natural Equations for `VP_F`):**
Over any finite field `F` of size `q` and extension `K` of degree `r = [K : F]`, whenever
`(s + 1) * (1 + q + n + 2 * s^2)^s * d^t < |K|^t` and `t * r < monomialDim n d`, there exists
a witness-nontrivial equation `P` for `AlgCircuitClass F n s d` computable by an `ArithDAG` of
size `≤ 10 * q * N * (t * r + 1)` and degree `≤ (q - 1) * (N + t * r)`. -/
theorem ckrst20_thm1_7_vp_finite_field_equations
    {F K : Type} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    {n s d t r : Nat} (b : Module.Basis (Fin r) F K)
    (hcard : (s + 1) * (1 + Fintype.card F + n + 2 * s ^ 2) ^ s * d ^ t < (Fintype.card K) ^ t)
    (hdim : t * r < monomialDim n d) :
    ∃ P : MvPolynomial (MonomialBound n d) F,
      IsNontrivialEquation F n d (AlgCircuitClass F n s d) P ∧
      HasAlgCircuitSize F (monomialDim n d) P
        (10 * Fintype.card F * monomialDim n d * (t * r + 1))
        ((Fintype.card F - 1) * (monomialDim n d + t * r)) := by
  obtain ⟨H, hHt, hHit⟩ := exists_hittingSet_algCircuitClass (F := F) (K := K) hcard
  have hHr : H.card * r < monomialDim n d :=
    lt_of_le_of_lt (Nat.mul_le_mul_right r hHt) hdim
  have h41 := ckrst20_thm4_1_finite_field_equation b hHit hHr
  refine ⟨ckrstFFEqPoly F b H, h41.1, ?_⟩
  obtain ⟨C, hwf, hsz, hdeg, hpoly⟩ := h41.2.1
  refine ⟨C, hwf, hsz.trans ?_, hdeg.trans ?_, hpoly⟩
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right r hHt) 1)
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right r hHt) _)

/-- **Theorem 1.9 (`CKRST '20`, Existence of `VP_F`-Natural Equations for `VNP_F`):**
Over any finite field `F` of size `q` and extension `K` of degree `r = [K : F]`, whenever
`(s + 1)^2 * (1 + q + s + 2 * s^2)^s * d^t < |K|^t` and `t * r < monomialDim n d`, there exists
a witness-nontrivial equation `P` for `ExpSumClass F n s d` computable by an `ArithDAG` of
size `≤ 10 * q * N * (t * r + 1)` and degree `≤ (q - 1) * (N + t * r)`. -/
theorem ckrst20_thm1_9_vnp_finite_field_equations
    {F K : Type} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    {n s d t r : Nat} (b : Module.Basis (Fin r) F K)
    (hcard : (s + 1) ^ 2 * (1 + Fintype.card F + s + 2 * s ^ 2) ^ s * d ^ t < (Fintype.card K) ^ t)
    (hdim : t * r < monomialDim n d) :
    ∃ P : MvPolynomial (MonomialBound n d) F,
      IsNontrivialEquation F n d (ExpSumClass F n s d) P ∧
      HasAlgCircuitSize F (monomialDim n d) P
        (10 * Fintype.card F * monomialDim n d * (t * r + 1))
        ((Fintype.card F - 1) * (monomialDim n d + t * r)) := by
  obtain ⟨H, hHt, hHit⟩ := exists_hittingSet_expSumClass (F := F) (K := K) hcard
  have hHr : H.card * r < monomialDim n d :=
    lt_of_le_of_lt (Nat.mul_le_mul_right r hHt) hdim
  have h41 := ckrst20_thm4_1_finite_field_equation b hHit hHr
  refine ⟨ckrstFFEqPoly F b H, h41.1, ?_⟩
  obtain ⟨C, hwf, hsz, hdeg, hpoly⟩ := h41.2.1
  refine ⟨C, hwf, hsz.trans ?_, hdeg.trans ?_, hpoly⟩
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right r hHt) 1)
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right r hHt) _)

/-- Prime-field instantiation of `GaloisField p r` existence for any prime `p` and degree `r ≥ 1`:
exhibits an explicit `ZMod p`-basis of `GaloisField p r` of dimension `r` and cardinality `p^r`. -/
theorem exists_galoisField_basis (p r : Nat) [Fact p.Prime] (hr : r ≠ 0) :
    Nonempty (Module.Basis (Fin r) (ZMod p) (GaloisField p r)) ∧
    Nat.card (GaloisField p r) = p ^ r := by
  have hfr : Module.finrank (ZMod p) (GaloisField p r) = r := GaloisField.finrank p hr
  exact ⟨⟨Module.finBasisOfFinrankEq (ZMod p) (GaloisField p r) hfr⟩, GaloisField.card p r hr⟩

/-- **Concrete `ZMod 5` Witness (`ckrst20_zmod5_witness`):**
For `F = K = ZMod 5`, `n = 1`, `d = 2`, and `H = {0, 1}`, the explicit `ckrstFFEqPoly` vanishes on
every univariate polynomial of degree `≤ 1`, evaluates to `1 ≠ 0` on `x^2 - x`, and is therefore a
certified witness-nontrivial equation against `{ f | f.totalDegree ≤ 1 }`. -/
theorem ckrst20_zmod5_witness :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let b : Module.Basis (Fin 1) (ZMod 5) (ZMod 5) := Module.Basis.singleton (Fin 1) (ZMod 5)
    let H : Finset (Fin 1 → ZMod 5) := { (fun _ => (0 : ZMod 5)), (fun _ => (1 : ZMod 5)) }
    let P := ckrstFFEqPoly (ZMod 5) (n := 1) (d := 2) b H
    let hWitness : MvPolynomial (Fin 1) (ZMod 5) := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0
    IsNontrivialEquation (ZMod 5) 1 2 { f | f.totalDegree ≤ 1 } P ∧
    MvPolynomial.eval (coeffVec 1 2 hWitness) P = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let b : Module.Basis (Fin 1) (ZMod 5) (ZMod 5) := Module.Basis.singleton (Fin 1) (ZMod 5)
  let H : Finset (Fin 1 → ZMod 5) := { (fun _ => (0 : ZMod 5)), (fun _ => (1 : ZMod 5)) }
  let P := ckrstFFEqPoly (ZMod 5) (n := 1) (d := 2) b H
  let hWitness : MvPolynomial (Fin 1) (ZMod 5) := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0
  have hdegW : hWitness.totalDegree ≤ 2 := by
    have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 5)).totalDegree ≤ 1 := by
      simp
    have hX2 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 5)).totalDegree ≤ 2 := by
      rw [pow_two]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hneg : (-MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 5)).totalDegree ≤ 1 := by
      rw [show (-MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 5)) =
        MvPolynomial.C (-1 : ZMod 5) * MvPolynomial.X 0 by simp]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, Nat.zero_add]; exact hX)
    have hsub : hWitness = MvPolynomial.X 0 ^ 2 + (-MvPolynomial.X 0) := sub_eq_add_neg _ _
    rw [hsub]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hX2 (hneg.trans (by omega)))
  have hW_nz : hWitness ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (2 : ZMod 5))) h0
    simp only [hWitness, map_sub, map_pow, MvPolynomial.eval_X, map_zero] at hev
    rw [show ((2 : ZMod 5) ^ 2 - 2) = (2 : ZMod 5) from rfl] at hev
    cases hev
  have hW_van : ∀ a ∈ H, MvPolynomial.eval₂ (algebraMap (ZMod 5) (ZMod 5)) a hWitness = 0 := by
    intro a ha
    have ha' : a = (fun _ => (0 : ZMod 5)) ∨ a = (fun _ => (1 : ZMod 5)) := by
      simpa [H] using ha
    have hev_eq : MvPolynomial.eval₂ (algebraMap (ZMod 5) (ZMod 5)) a hWitness =
        MvPolynomial.eval a hWitness := rfl
    rw [hev_eq]
    rcases ha' with rfl | rfl <;> simp [hWitness]
  have hW_eval : MvPolynomial.eval (coeffVec 1 2 hWitness) P = 1 :=
    (eval_ckrstFFEqPoly_eq_one_iff b H hdegW).mpr ⟨hW_nz, hW_van⟩
  have hHit : FiniteFieldHittingSet (ZMod 5) (ZMod 5) 1 { f | f.totalDegree ≤ 1 } H := by
    intro f hf hfnz
    by_contra hnone
    push Not at hnone
    have h0 := hnone (fun _ => (0 : ZMod 5)) (by simp [H])
    have h1 := hnone (fun _ => (1 : ZMod 5)) (by simp [H])
    have h_lin : ∀ s ∈ f.support, s 0 ≤ 1 := by
      intro s hs
      have hle : (s.sum fun _ e => e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hs
      have hsum : (s.sum fun _ e => e) = s 0 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one]
      have hfd : f.totalDegree ≤ 1 := hf
      omega
    have hf_eq : f = MvPolynomial.C (f.coeff 0) +
        MvPolynomial.C (f.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 := by
      ext s
      by_cases hs0 : s 0 = 0
      · have hs : s = 0 := Finsupp.ext fun i => by fin_cases i; exact hs0
        subst hs
        simp [MvPolynomial.coeff_X]
      · by_cases hs1 : s 0 = 1
        · have hs : s = Finsupp.single 0 1 := Finsupp.ext fun i => by fin_cases i; simp [hs1]
          subst hs
          have hne0 : (Finsupp.single (0 : Fin 1) (1 : Nat)) ≠ 0 := by
            intro h
            have h0' := congrArg (fun g : Fin 1 →₀ Nat => g 0) h
            simp at h0'
          simp [MvPolynomial.coeff_C, hne0.symm, MvPolynomial.coeff_X]
        · have hnot : s ∉ f.support := fun hmem => by
            have := h_lin s hmem; omega
          have hcf0 : f.coeff s = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hnot
          have hne0 : s ≠ 0 := fun h => hs0 (by simp [h])
          have hne1 : s ≠ Finsupp.single 0 1 := fun h => hs1 (by simp [h])
          simp [hcf0, MvPolynomial.coeff_C, hne0.symm, MvPolynomial.coeff_X, hne1.symm]
    have hc0 : f.coeff 0 = 0 := by
      rw [hf_eq] at h0
      simpa using h0
    have hc1 : f.coeff (Finsupp.single 0 1) = 0 := by
      rw [hf_eq, hc0] at h1
      simpa using h1
    apply hfnz
    rw [hf_eq, hc0, hc1]
    simp
  have hEq : IsEquationFor (ZMod 5) 1 2 { f | f.totalDegree ≤ 1 } P := by
    intro f hf hfd
    refine (eval_ckrstFFEqPoly_dichotomy b H hfd).2 fun hcond => ?_
    obtain ⟨a, haH, hanz⟩ := hHit f hf hcond.1
    exact hanz (hcond.2 a haH)
  exact ⟨⟨hEq, hWitness, hdegW, by rw [hW_eval]; exact one_ne_zero⟩, hW_eval⟩

end PNP.CKRST20FiniteFieldHittingSetEquationCore

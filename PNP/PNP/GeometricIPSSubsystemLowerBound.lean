/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC0HittingSetGeneratorCore
import PNP.StraighteningAndConstantDepthIPSCore
import PNP.IdealProofSystemCore
import PNP.IteratedMatrixMultCore
import PNP.LSTConstantDepthConversionCore
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Geometric `IPS` Subsystem Lower Bound (`Andrews '25`)

This module formalizes the **Geometric Ideal Proof System (Geometric `IPS`)** subsystem introduced
by Robert Andrews (*CCC '25*, `doi:10.4230/LIPIcs.CCC.2025.15`) and proves an **unconditional
super-polynomial lower bound** for constant-depth Geometric `IPS` refutations over `ℚ` and large
prime fields `𝔽_p`, driven purely by algebraic circuit lower bounds (via the `VNC⁰` hitting-set
generator of `PNP.VNC0HittingSetGeneratorCore` and the constant-depth `IMM` lower bound of
Limaye–Srinivasan–Tavenas, *J. ACM* '25, `doi:10.1145/3734215`) rather than by annihilating-
polynomial degree bounds.

## Mathematical Content

1. **Geometric `IPS` Proofs (`GeometricIPSProof` and `ConstDepthGeometricIPSProof`):**
   Given axioms `f₁, ..., fₘ ∈ R[x₁, ..., xₙ]`, a Geometric `IPS` refutation is a single algebraic
   circuit `C(y₁, ..., yₘ)` satisfying:
   - `C(0, ..., 0) = 1`; and
   - `C(f₁(x), ..., fₘ(x)) = 0` identically in `R[x₁, ..., xₙ]`.
   We prove unconditional soundness over every nontrivial commutative ring (`geometricIPS_sound`,
   `constDepthGeometricIPS_sound`) and linear-size simulation into constant-depth Grochow–Pitassi
   `IPS` (`constDepthGeometricIPS_to_constDepthIPS`).

2. **Shifted `VNC⁰` Unsatisfiable System (`vnc0GeoSystem H`) & Linear-Size `VP` Upper Bound:**
   For any binary circuit `H : AlgCircuit F k` with zero constant term `H.toMvPoly.coeff 0 = 0`
   (including `immPoly F n d` for every `d ≥ 1`), shifting the last coordinate of the `VNC⁰`
   gate-defect generator `circuitToVNC0Map H` by `-1` yields an explicit degree-`≤ 2` polynomial
   system `vnc0GeoSystem H` with constant-size (`≤ 11`) axiom formulas that is:
   - **Geometrically unsatisfiable** over every nontrivial commutative ring (`vnc0GeoSystem_unsat`);
   - **Refutable by a linear-size `VP` Geometric `IPS` proof** of size `3 * H.gates.length + 8`
     (`vnc0GeoSystem_vp_upper_bound`), demonstrating that neither general `VP` infeasibility nor
     annihilating-polynomial degree bounds drive the constant-depth lower bound.

3. **Unconditional Constant-Depth Geometric `IPS` Lower Bound (`Andrews '25`):**
   Shifting any `ConstDepthGeometricIPSProof F Δ (vnc0GeoSystem H)` by `y ↦ y - b` yields a nonzero
   depth-`Δ + 1` algebraic circuit vanishing identically on `circuitToVNC0Map H`. Applying
   `andrews25_unconditional_vnc0_hsg_hits_constDepth` gives an unconditional super-polynomial size
   lower bound over every field with `HasInvertibleUpTo F (max (2 * d * (D + 1) + 2) (D + 2))`
   (`andrews25_constDepth_geometric_ips_superpoly_lb`) and beats every fixed polynomial over `ℚ`
   (`andrews25_constDepth_geometric_ips_beats_any_poly`).

4. **Conditional Transfer & Honest Open-Problem Boundary:**
   `andrews25_conditional_geometric_ips_lb_of_hsg` transfers any formal `VNC⁰` HSG for an arbitrary
   shift-closed algebraic class `𝒞` into a Geometric `IPS` lower bound against `𝒞`. General `VP`
   Geometric `IPS`, general Boolean `IPS`, and `VP ≠ VNP` remain explicitly open.

## References & Prior-Art Credits

- R. Andrews, *Algebraic Pseudorandomness in `VNC⁰`*,
  CCC 2025, `doi:10.4230/LIPIcs.CCC.2025.15`.
- N. Limaye, S. Srinivasan, and S. Tavenas, *Superpolynomial Lower Bounds Against Low-Depth
  Algebraic Circuits*, J. ACM 72 (2025), `doi:10.1145/3734215`.
- N. Govindasamy, T. Hakoniemi, and I. Tzameret, *Simple Hard Instances for Low-Depth Algebraic
  Proofs*, FOCS 2022, `doi:10.1109/FOCS54457.2022.00025`.
- M. A. Forbes, A. Shpilka, I. Tzameret, and A. Wigderson, *Proof Complexity Lower Bounds from
  Algebraic Circuit Complexity*, Theory of Computing 17 (2021),
  `doi:10.4086/toc.2021.v017a010` (CCC 2016, `doi:10.4230/LIPIcs.CCC.2016.32`).

Non-overlapping neighbor formalizations:
- `https://github.com/cslib-community/cslib-frontier` (`HittingSet/ConstantDepth.lean`, formalizing
  constant-depth formula hitting sets rather than `VNC⁰` generators or Geometric `IPS`).
- `https://github.com/facebookresearch/atlas-lean` (`constant-depth-multilinear-ips-lower-bound.md`,
  informal roadmap with `0` `.lean` files).
-/

namespace PNP.GeometricIPSSubsystemLowerBound

open scoped BigOperators
open PNP.IdealProofSystem
open PNP.IteratedMatrixMultCore
open PNP.LSTSetMultilinearImbalancedCore
open PNP.LSTConstantDepthConversionCore
open PNP.StraighteningAndConstantDepthIPSCore
open PNP.VNC0HittingSetGeneratorCore

/-! ## Section 1: Geometric `IPS` Proofs, Soundness, and Constant-Depth `IPS` Simulation -/

/-- Local helper: degree bound under subtraction `(p - q).totalDegree ≤ max p.totalDegree q.totalDegree`. -/
private theorem geo_totalDegree_sub {R : Type} [CommRing R] {σ : Type}
    (p q : MvPolynomial σ R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max_left _ ?_)
  rw [show -q = MvPolynomial.C (-1 : R) * q by simp]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])

/-- Local helper: evaluating an `aeval` composition at a point `a`. -/
private theorem geo_eval_aeval {R : Type} [CommRing R] {σ τ : Type}
    (a : τ → R) (f : σ → MvPolynomial τ R) (P : MvPolynomial σ R) :
    MvPolynomial.eval a (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Local helper: composing two `MvPolynomial.aeval` maps. -/
private theorem geo_aeval_aeval {R : Type} [CommRing R] {σ τ ρ : Type}
    (g : τ → MvPolynomial ρ R) (f : σ → MvPolynomial τ R) (P : MvPolynomial σ R) :
    MvPolynomial.aeval g (MvPolynomial.aeval f P) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval g (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Local helper: `eval₂ ι a (aeval f P) = eval₂ ι (fun i => eval₂ ι a (f i)) P`. -/
private theorem geo_eval₂_aeval {R S : Type} [CommRing R] [CommRing S] {σ τ : Type}
    (ι : R →+* S) (a : τ → S) (f : σ → MvPolynomial τ R) (P : MvPolynomial σ R) :
    MvPolynomial.eval₂ ι a (MvPolynomial.aeval f P) =
      MvPolynomial.eval₂ ι (fun i => MvPolynomial.eval₂ ι a (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- **General Geometric `IPS` Refutation (`GeometricIPSProof`):**
An algebraic circuit `cert(y₁, ..., yₘ)` witnessing that the polynomial system `axioms` has no
common zero: `cert(0) = 1` and `cert(f₁(x), ..., fₘ(x)) = 0` identically. -/
structure GeometricIPSProof (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) where
  cert : AlgCircuit R axioms.length
  one_at_origin : MvPolynomial.eval (fun _ => (0 : R)) cert.toMvPoly = 1
  zero_on_axioms :
    MvPolynomial.aeval (fun j : Fin axioms.length => axioms[j.val]'j.isLt) cert.toMvPoly = 0

/-- Syntactic circuit size of a `GeometricIPSProof`. -/
def GeometricIPSProof.size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : GeometricIPSProof R axioms) : Nat :=
  π.cert.size

/-- **Constant-Depth Geometric `IPS` Refutation (`ConstDepthGeometricIPSProof`):**
A well-formed constant-depth algebraic circuit `cert(y₁, ..., yₘ)` of product depth `≤ Δ`
satisfying `cert(0) = 1` and `cert(f₁(x), ..., fₘ(x)) = 0` identically. -/
structure ConstDepthGeometricIPSProof (R : Type) [CommRing R] (Δ : Nat) {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) where
  cert : ConstDepthAlgCircuit R axioms.length
  wellFormed : cert.WellFormed
  prodDepth_le : cert.prodDepth ≤ Δ
  one_at_origin : MvPolynomial.eval (fun _ => (0 : R)) cert.eval = 1
  zero_on_axioms :
    MvPolynomial.aeval (fun j : Fin axioms.length => axioms[j.val]'j.isLt) cert.eval = 0

/-- Wire-size measure of a `ConstDepthGeometricIPSProof`. -/
def ConstDepthGeometricIPSProof.wireSize {R : Type} [CommRing R] {Δ n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : ConstDepthGeometricIPSProof R Δ axioms) : Nat :=
  π.cert.wireSize

/-- Helper: `eval₂ ι (fun _ => 0) P = ι (eval (fun _ => 0) P)` for every ring homomorphism `ι`. -/
private theorem geo_eval₂_zero {R S : Type} [CommRing R] [CommRing S] {σ : Type}
    (ι : R →+* S) (P : MvPolynomial σ R) :
    MvPolynomial.eval₂ ι (fun _ => (0 : S)) P = ι (MvPolynomial.eval (fun _ => (0 : R)) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- **Unconditional Soundness of `GeometricIPSProof` (`geometricIPS_sound`):**
If `axioms` admits a `GeometricIPSProof R axioms`, then `axioms` has no common zero in **any**
nontrivial commutative ring `S` via any ring homomorphism `ι : R →+* S`. -/
theorem geometricIPS_sound {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
    (π : GeometricIPSProof R axioms) (ι : R →+* S) (a : Fin n → S)
    (hzero : ∀ j : Fin axioms.length, MvPolynomial.eval₂ ι a (axioms[j.val]'j.isLt) = 0) :
    False := by
  have h0 := congrArg (MvPolynomial.eval₂ ι a) π.zero_on_axioms
  rw [MvPolynomial.eval₂_zero, geo_eval₂_aeval] at h0
  have hfun : (fun j : Fin axioms.length => MvPolynomial.eval₂ ι a (axioms[j.val]'j.isLt)) =
      fun _ => (0 : S) := funext hzero
  rw [hfun, geo_eval₂_zero, π.one_at_origin, map_one] at h0
  exact one_ne_zero h0

/-- **Unconditional Soundness of `ConstDepthGeometricIPSProof` (`constDepthGeometricIPS_sound`):**
If `axioms` admits a `ConstDepthGeometricIPSProof R Δ axioms`, then `axioms` has no common zero in
**any** nontrivial commutative ring `S` via any ring homomorphism `ι : R →+* S`. -/
theorem constDepthGeometricIPS_sound {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {Δ n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
    (π : ConstDepthGeometricIPSProof R Δ axioms) (ι : R →+* S) (a : Fin n → S)
    (hzero : ∀ j : Fin axioms.length, MvPolynomial.eval₂ ι a (axioms[j.val]'j.isLt) = 0) :
    False := by
  have h0 := congrArg (MvPolynomial.eval₂ ι a) π.zero_on_axioms
  rw [MvPolynomial.eval₂_zero, geo_eval₂_aeval] at h0
  have hfun : (fun j : Fin axioms.length => MvPolynomial.eval₂ ι a (axioms[j.val]'j.isLt)) =
      fun _ => (0 : S) := funext hzero
  rw [hfun, geo_eval₂_zero, π.one_at_origin, map_one] at h0
  exact one_ne_zero h0

/-- **Constant-Depth Geometric `IPS` Simulates Into Constant-Depth `IPS`
(`constDepthGeometricIPS_to_constDepthIPS`):**
Any `π : ConstDepthGeometricIPSProof R Δ axioms` compiles directly into a Grochow–Pitassi
`ConstDepthIPSProof R (Δ + 2) axioms` via `C'(x, y, z) := 1 - π.cert(y)`, with linear wire-size
blowup `≤ 10 * π.wireSize + 20`. -/
theorem constDepthGeometricIPS_to_constDepthIPS {R : Type} [CommRing R] {Δ n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)}
    (π : ConstDepthGeometricIPSProof R Δ axioms) :
    ∃ π' : ConstDepthIPSProof R (Δ + 2) axioms,
      π'.cert.wireSize ≤ 10 * π.wireSize + 20 := by
  let m := axioms.length
  -- Embed `π.cert` from `Fin m` into `Fin (n + m + n)` at the `y`-placeholder coordinates `[n .. n+m-1]`.
  let α : Fin m → R := fun _ => 1
  let φ : Fin m → Option (Fin (n + m + n)) := fun j => some ⟨n + j.val, by omega⟩
  let β : Fin m → R := fun _ => 0
  obtain ⟨Cl, hCl_wf, hCl_pd, hCl_ev, hCl_ws⟩ :=
    affineSubstConstDepthCircuit α φ β π.cert π.wellFormed
  have hCl_eval : Cl.eval = MvPolynomial.aeval
      (fun j : Fin m => (MvPolynomial.X ⟨n + j.val, by omega⟩ : MvPolynomial (Fin (n + m + n)) R))
      π.cert.eval := by
    rw [hCl_ev]
    congr 2; funext j; simp [α, φ, β]
  -- Build constant-1 circuit `C1` of product depth `0` and wireSize `1`.
  let C1 : ConstDepthAlgCircuit R (n + m + n) := { gates := [.const 1], out := 0 }
  have hC1_wf : C1.WellFormed :=
    ⟨fun i hi => by
        have : i = 0 := by simp [C1] at hi; omega
        subst this; trivial,
      Or.inr (by simp [C1])⟩
  have hC1_pd : C1.prodDepth ≤ Δ + 1 := by
    change C1.wireProdDepth 0 ≤ Δ + 1
    simp [C1, ConstDepthAlgCircuit.wireProdDepth, ConstDepthAlgCircuit.wireProdDepths,
      prodDepthPrefix, gateProdDepth, natAt]
  have hC1_ev : C1.eval = 1 := by
    simp [C1, ConstDepthAlgCircuit.eval, ConstDepthAlgCircuit.evalWire,
      ConstDepthAlgCircuit.wireVals, evalConstDepthPrefix, evalConstDepthGate, polyAt]
  have hC1_ws : C1.wireSize = 2 := by
    unfold ConstDepthAlgCircuit.wireSize; simp [C1, ConstDepthGate.fanIn]
  -- Combine `1 * C1 + (-1) * Cl = 1 - Cl`.
  let terms : List (R × ConstDepthAlgCircuit R (n + m + n)) := [(1, C1), (-1, Cl)]
  obtain ⟨C', hC'_wf, hC'_pd, hC'_ev, hC'_ws⟩ :=
    linCombConstDepthCircuits terms (Δ + 1) (fun p hp => by
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨hC1_wf, hC1_pd⟩
      · exact ⟨hCl_wf, hCl_pd.trans (Nat.add_le_add_right π.prodDepth_le 1)⟩)
  have hC'_eval : C'.eval = 1 - Cl.eval := by
    rw [hC'_ev]
    simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_smul, neg_smul, hC1_ev]
    ring
  have hzero : MvPolynomial.aeval (fun idx : Fin (n + axioms.length + n) =>
      if hx : idx.val < n then
        (MvPolynomial.X (⟨idx.val, hx⟩ : Fin n) : MvPolynomial (Fin n) R)
      else 0) C'.eval = 0 := by
    rw [hC'_eval, map_sub, map_one, hCl_eval, geo_aeval_aeval]
    have hfun : (fun j : Fin m => MvPolynomial.aeval (fun idx : Fin (n + axioms.length + n) =>
        if hx : idx.val < n then (MvPolynomial.X ⟨idx.val, hx⟩ : MvPolynomial (Fin n) R) else 0)
        (MvPolynomial.X (⟨n + j.val, by omega⟩ : Fin (n + axioms.length + n)) :
          MvPolynomial (Fin (n + axioms.length + n)) R)) =
        fun _ => (0 : MvPolynomial (Fin n) R) := by
      funext j
      simp only [MvPolynomial.aeval_X]
      have hnot : ¬ (n + j.val < n) := by omega
      simp only [hnot, ↓reduceDIte]
    rw [hfun]
    have hconst : MvPolynomial.aeval (fun _ : Fin m => (0 : MvPolynomial (Fin n) R)) π.cert.eval =
        MvPolynomial.C (MvPolynomial.eval (fun _ => (0 : R)) π.cert.eval) := by
      rw [MvPolynomial.aeval_def, ← MvPolynomial.algebraMap_eq]
      exact geo_eval₂_zero (algebraMap R (MvPolynomial (Fin n) R)) π.cert.eval
    rw [hconst, π.one_at_origin, map_one, sub_self]
  have hone : MvPolynomial.aeval (fun idx : Fin (n + axioms.length + n) =>
      if hx : idx.val < n then MvPolynomial.X ⟨idx.val, hx⟩
      else if hy : idx.val < n + axioms.length then axioms[idx.val - n]'(by omega)
      else
        let v : Fin n := ⟨idx.val - (n + axioms.length), by omega⟩
        MvPolynomial.X v ^ 2 - MvPolynomial.X v) C'.eval = 1 := by
    rw [hC'_eval, map_sub, map_one, hCl_eval, geo_aeval_aeval]
    have hfun : (fun j : Fin m => MvPolynomial.aeval (fun idx : Fin (n + axioms.length + n) =>
        if hx : idx.val < n then MvPolynomial.X ⟨idx.val, hx⟩
        else if hy : idx.val < n + axioms.length then axioms[idx.val - n]'(by omega)
        else
          let v : Fin n := ⟨idx.val - (n + axioms.length), by omega⟩
          MvPolynomial.X v ^ 2 - MvPolynomial.X v)
        (MvPolynomial.X (⟨n + j.val, by omega⟩ : Fin (n + axioms.length + n)) :
          MvPolynomial (Fin (n + axioms.length + n)) R)) =
        fun j : Fin axioms.length => axioms[j.val]'j.isLt := by
      funext j
      simp only [MvPolynomial.aeval_X]
      have h1 : ¬ (n + j.val < n) := by omega
      have h2 : n + j.val < n + axioms.length := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; omega
    rw [hfun, π.zero_on_axioms, sub_zero]
  refine ⟨⟨C', hC'_wf, hC'_pd, hzero, hone⟩, ?_⟩
  have hsum : (terms.map fun p => p.2.wireSize + 5).sum = C1.wireSize + 5 + (Cl.wireSize + 5) := by
    simp [terms]
  have hlen : terms.length = 2 := rfl
  rw [hsum, hlen, hC1_ws] at hC'_ws
  change C'.wireSize ≤ 10 * π.cert.wireSize + 20
  omega

/-! ## Section 2: Shifted `VNC⁰` Unsatisfiable System `vnc0GeoSystem` & Linear-Size `VP` Upper Bound -/

/-- Shift vector `b = (0, ..., 0, 1) : Fin (k + m + 1) → R` shifting only the final output
coordinate of `circuitToVNC0Map H` by `-1`. -/
def vnc0GeoShift {R : Type} [Zero R] [One R] (k m : Nat) : Fin (k + m + 1) → R :=
  fun i => if i.val < k + m then 0 else 1

/-- **Shifted `VNC⁰` Unsatisfiable Polynomial System (`vnc0GeoSystem H`):**
Given any straight-line circuit `H : AlgCircuit R k`, returns the list of `k + H.gates.length + 1`
polynomials `f_i(x, w) := (circuitToVNC0Map H).coords i - b_i` where `b = (0, ..., 0, 1)`. -/
noncomputable def vnc0GeoSystem {R : Type} [CommRing R] {k : Nat} (H : AlgCircuit R k) :
    List (MvPolynomial (Fin (k + H.gates.length)) R) :=
  (List.finRange (k + H.gates.length + 1)).map fun i =>
    ((circuitToVNC0Map H).coords i).eval -
      MvPolynomial.C (vnc0GeoShift (R := R) k H.gates.length i)

/-- Length of `vnc0GeoSystem H` equals `k + H.gates.length + 1`. -/
@[simp] theorem vnc0GeoSystem_length {R : Type} [CommRing R] {k : Nat} (H : AlgCircuit R k) :
    (vnc0GeoSystem H).length = k + H.gates.length + 1 := by
  simp [vnc0GeoSystem]

/-- Exact `i`-th axiom of `vnc0GeoSystem H`. -/
theorem vnc0GeoSystem_getElem {R : Type} [CommRing R] {k : Nat} (H : AlgCircuit R k)
    (i : Fin (k + H.gates.length + 1)) :
    GetElem.getElem (vnc0GeoSystem H) i.val (by rw [vnc0GeoSystem_length]; exact i.isLt) =
      ((circuitToVNC0Map H).coords i).eval -
        MvPolynomial.C (vnc0GeoShift (R := R) k H.gates.length i) := by
  simp [vnc0GeoSystem]

/-- Every axiom in `vnc0GeoSystem H` has formal total degree `≤ 2` and arises from a constant-size
(`≤ 11`, depth `≤ 5`) `VNC⁰` arithmetic formula. -/
theorem vnc0GeoSystem_degree_le_two {R : Type} [CommRing R] {k : Nat} (H : AlgCircuit R k)
    (i : Fin (k + H.gates.length + 1)) :
    (GetElem.getElem (vnc0GeoSystem H) i.val (by rw [vnc0GeoSystem_length]; exact i.isLt)).totalDegree ≤ 2 ∧
    ∃ φ : ArithFormula R (k + H.gates.length),
      φ.formulaSize ≤ 11 ∧ φ.formulaDepth ≤ 5 ∧
      φ.eval = GetElem.getElem (vnc0GeoSystem H) i.val (by rw [vnc0GeoSystem_length]; exact i.isLt) := by
  rw [vnc0GeoSystem_getElem]
  have hv := circuitToVNC0Map_isVNC0 H
  constructor
  · exact (geo_totalDegree_sub _ _).trans
      (max_le (hv.2 i) (by rw [MvPolynomial.totalDegree_C]; omega))
  · refine ⟨ArithFormula.sub ((circuitToVNC0Map H).coords i)
        (.const (vnc0GeoShift (R := R) k H.gates.length i)), ?_, ?_, ?_⟩
    · have hsz := (hv.1 i).1
      simp only [ArithFormula.sub, ArithFormula.formulaSize]; omega
    · have hdp := (hv.1 i).2
      simp only [ArithFormula.sub, ArithFormula.formulaDepth]; omega
    · simp [ArithFormula.eval]

/-- **Left-Inverse Cancellation on `gateDefectInvList` (`gateDefectInvList_compose_vnc0`):**
Evaluating `gateDefectInvWire H j` at `(x, G_δ(x, w))` cancels every gate defect and recovers the
wire indeterminate `X (k + j)` identically! -/
theorem gateDefectInvList_compose_vnc0 {R : Type} [CommRing R] {k : Nat} (H : AlgCircuit R k) :
    let sub : Fin (k + H.gates.length) → MvPolynomial (Fin (k + H.gates.length)) R :=
      fun idx => ((circuitToVNC0Map H).coords ⟨idx.val, by omega⟩).eval
    ∀ j (hj : j < H.gates.length),
      MvPolynomial.aeval sub (gateDefectInvWire H j) = MvPolynomial.X ⟨k + j, by omega⟩ := by
  intro sub j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj
      unfold gateDefectInvWire
      have hstep := gateDefectInvList_getD (R := R) (k := k) (m := H.gates.length) 0 [] H.gates j hj rfl
      simp only [Nat.zero_add, hj, ↓reduceDIte] at hstep
      rw [hstep, map_add, MvPolynomial.aeval_X]
      have hsub_x : ∀ v : Fin k, sub ⟨v.val, by omega⟩ = MvPolynomial.X ⟨v.val, by omega⟩ := fun v => by
        dsimp only [sub, circuitToVNC0Map]
        simp only [v.isLt, ↓reduceDIte, ArithFormula.eval]
      have hsub_kj : sub ⟨k + j, by omega⟩ =
          (gateDefectFormula (m := H.gates.length) j hj (H.gates[j]'hj)).eval := by
        dsimp only [sub, circuitToVNC0Map]
        have h1 : ¬ (k + j < k) := by omega
        have h2 : k + j < k + H.gates.length := by omega
        have h3 : k + j - k = j := by omega
        simp only [h1, h2, ↓reduceDIte, h3]
      have hwr_eq : ∀ u : Nat,
          MvPolynomial.aeval sub
            (((gateDefectInvList (R := R) (k := k) (m := H.gates.length) 0 [] H.gates).take j).getD u 0) =
            (wireRefFormula (R := R) (k := k) (m := H.gates.length) j u).eval := by
        intro u
        unfold wireRefFormula
        by_cases huj : u < j
        · have hu_m : u < H.gates.length := by omega
          simp only [huj, hu_m, ↓reduceDIte, ArithFormula.eval]
          have htake : ((gateDefectInvList (R := R) (k := k) (m := H.gates.length) 0 [] H.gates).take j).getD u 0 =
              gateDefectInvWire H u := by
            unfold gateDefectInvWire
            simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt huj]
          rw [htake]
          exact ih u huj hu_m
        · simp only [huj, ↓reduceDIte, ArithFormula.eval, map_zero]
          have hnone :
              ((gateDefectInvList (R := R) (k := k) (m := H.gates.length) 0 [] H.gates).take j).getD u 0 = 0 := by
            simp only [List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_none (by rw [List.length_take, gateDefectInvList_length]; simp; omega)]
            rfl
          rw [hnone, map_zero]
      rw [hsub_kj]
      unfold gateDefectFormula
      cases H.gates[j]'hj with
      | const c =>
          simp only [evalAlgGate, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            ArithFormula.eval_sub, ArithFormula.eval]
          ring
      | var v =>
          simp only [evalAlgGate, MvPolynomial.aeval_X, hsub_x, ArithFormula.eval_sub, ArithFormula.eval]
          ring
      | add u₁ u₂ =>
          simp only [evalAlgGate, map_add, hwr_eq, ArithFormula.eval_sub, ArithFormula.eval]
          ring
      | mul u₁ u₂ =>
          simp only [evalAlgGate, map_mul, hwr_eq, ArithFormula.eval_sub, ArithFormula.eval]
          ring

/-- Evaluating `gateDefectOutPoly H` at `(x, G_δ(x, w))` recovers the final output coordinate
`((circuitToVNC0Map H).coords (Fin.last (k + H.gates.length))).eval` identically! -/
theorem gateDefectOutPoly_compose_vnc0 {R : Type} [CommRing R] {k : Nat} (H : AlgCircuit R k) :
    let sub : Fin (k + H.gates.length) → MvPolynomial (Fin (k + H.gates.length)) R :=
      fun idx => ((circuitToVNC0Map H).coords ⟨idx.val, by omega⟩).eval
    MvPolynomial.aeval sub (gateDefectOutPoly H) =
      ((circuitToVNC0Map H).coords ⟨k + H.gates.length, by omega⟩).eval := by
  intro sub
  unfold gateDefectOutPoly circuitToVNC0Map
  dsimp only
  have h1 : ¬ (k + H.gates.length < k) := by omega
  have h2 : ¬ (k + H.gates.length < k + H.gates.length) := by omega
  simp only [h1, h2, ↓reduceDIte]
  by_cases hout : H.out < H.gates.length
  · simp only [hout, ↓reduceIte, ↓reduceDIte, ArithFormula.eval]
    exact gateDefectInvList_compose_vnc0 H H.out hout
  · simp only [hout, ↓reduceIte, ↓reduceDIte, ArithFormula.eval, map_zero]

/-- Single operation gate lifted into `AlgGate R (k + m + 1)` for `vpInvBlock`. -/
private def vpInvOpGate {R : Type} {k m : Nat} (j : Nat) (g : AlgGate R k) :
    AlgGate R (k + m + 1) :=
  let wireIdx (u : Nat) : Nat := if u < j then 3 * u + 3 else 0
  match g with
  | .const c => .const c
  | .var v => .var ⟨v.val, by omega⟩
  | .add u₁ u₂ => .add (wireIdx u₁) (wireIdx u₂)
  | .mul u₁ u₂ => .mul (wireIdx u₁) (wireIdx u₂)

/-- 3-gate block compiling a single gate `g_j` of `H` into the triangular inverse wire
`W_j(y_x, y_δ) = op_j(y_x, W_{<j}) + y_{δ_j}` in `AlgCircuit R (k + m + 1)`. Wire `0` is `.const 0`,
and wire `3 * j + 3` holds `W_j`. -/
private def vpInvBlock {R : Type} {k m : Nat} (j : Nat) (hj : j < m) (g : AlgGate R k) :
    List (AlgGate R (k + m + 1)) :=
  [vpInvOpGate (m := m) j g, .var ⟨k + j, by omega⟩, .add (3 * j + 1) (3 * j + 2)]

/-- Recursive builder appending `vpInvBlock` for each gate `g` of `H`. -/
private def vpInvGates {R : Type} {k m : Nat} :
    Nat → List (AlgGate R k) → List (AlgGate R (k + m + 1))
  | _, [] => []
  | j, g :: gs =>
      if hj : j < m then
        vpInvBlock (m := m) j hj g ++ vpInvGates (m := m) (j + 1) gs
      else []

private theorem vpInvGates_length {R : Type} {k m : Nat} :
    ∀ (j : Nat) (gs : List (AlgGate R k)), j + gs.length ≤ m →
      (vpInvGates (R := R) (k := k) (m := m) j gs).length = 3 * gs.length
  | _, [], _ => rfl
  | j, g :: gs, hle => by
      have hj : j < m := by simp at hle; omega
      simp only [vpInvGates, hj, ↓reduceDIte, List.length_append, vpInvBlock,
        List.length_cons, List.length_nil]
      rw [vpInvGates_length (j + 1) gs (by simp at hle; omega)]
      omega

/-- Prefix invariance of `evalAlgGates`: appending gates never changes earlier wire values. -/
private theorem evalAlgGates_prefix {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (constMap : R → S) (varMap : Fin n → S) :
    ∀ (vals : List S) (gs : List (AlgGate R n)) (i : Nat), i < vals.length →
      (evalAlgGates constMap varMap vals gs).getD i 0 = vals.getD i 0
  | vals, [], _, _ => rfl
  | vals, g :: gs, i, hi => by
      simp only [evalAlgGates]
      rw [evalAlgGates_prefix constMap varMap _ gs i (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Length of `evalAlgGates` equals `vals.length + gs.length`. -/
private theorem evalAlgGates_length {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (constMap : R → S) (varMap : Fin n → S) :
    ∀ (vals : List S) (gs : List (AlgGate R n)),
      (evalAlgGates constMap varMap vals gs).length = vals.length + gs.length
  | vals, [] => by simp [evalAlgGates]
  | vals, g :: gs => by
      simp only [evalAlgGates, List.length_cons]
      rw [evalAlgGates_length]
      simp only [List.length_append, List.length_singleton]
      omega

/-- Append composition for `evalAlgGates`. -/
private theorem evalAlgGates_append {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (constMap : R → S) (varMap : Fin n → S) :
    ∀ (vals : List S) (gs₁ gs₂ : List (AlgGate R n)),
      evalAlgGates constMap varMap vals (gs₁ ++ gs₂) =
        evalAlgGates constMap varMap (evalAlgGates constMap varMap vals gs₁) gs₂
  | _, [], _ => rfl
  | vals, g :: gs₁, gs₂ => by
      simp only [List.cons_append, evalAlgGates]
      exact evalAlgGates_append constMap varMap _ gs₁ gs₂

/-- Inductive correctness of `vpInvGates`: wire `3 * u + 3` holds the embedded triangular inverse
polynomial `MvPolynomial.rename emb (outInv.getD u 0)` for every `u < j + gs.length`. -/
private theorem vpInvGates_spec {R : Type} [CommRing R] {k m : Nat}
    (j : Nat) (gs : List (AlgGate R k)) (hj_le : j + gs.length ≤ m)
    (vals : List (MvPolynomial (Fin (k + m + 1)) R))
    (invPrefix : List (MvPolynomial (Fin (k + m)) R))
    (hvl : vals.length = 3 * j + 1) (hil : invPrefix.length = j) (hv0 : vals.getD 0 0 = 0)
    (hprev : ∀ u < j, vals.getD (3 * u + 3) 0 =
      MvPolynomial.rename (fun idx : Fin (k + m) => (⟨idx.val, by omega⟩ : Fin (k + m + 1)))
        (invPrefix.getD u 0)) :
    let emb : Fin (k + m) → Fin (k + m + 1) := fun idx => ⟨idx.val, by omega⟩
    let outV := evalAlgGates MvPolynomial.C MvPolynomial.X vals (vpInvGates (m := m) j gs)
    let outInv := gateDefectInvList (R := R) (k := k) (m := m) j invPrefix gs
    ∀ u < j + gs.length, outV.getD (3 * u + 3) 0 = MvPolynomial.rename emb (outInv.getD u 0) := by
  induction gs generalizing j vals invPrefix with
  | nil =>
      intro emb outV outInv u hu
      exact hprev u (by simpa using hu)
  | cons g gs ih =>
      intro emb
      have hj : j < m := by simp at hj_le; omega
      dsimp only
      simp only [vpInvGates, hj, ↓reduceDIte, gateDefectInvList]
      rw [evalAlgGates_append]
      let opPol : MvPolynomial (Fin (k + m)) R :=
        evalAlgGate MvPolynomial.C (fun v : Fin k => MvPolynomial.X ⟨v.val, by omega⟩) invPrefix g
      let vals1 := evalAlgGates MvPolynomial.C MvPolynomial.X vals (vpInvBlock (m := m) j hj g)
      have hv1_len : vals1.length = 3 * (j + 1) + 1 := by
        simp [vals1, evalAlgGates_length, vpInvBlock, hvl]; omega
      have hv1_0 : vals1.getD 0 0 = 0 := by
        dsimp only [vals1]
        rw [evalAlgGates_prefix _ _ _ _ 0 (by omega), hv0]
      have hwire_u : ∀ u : Nat,
          vals.getD (if u < j then 3 * u + 3 else 0) 0 =
            MvPolynomial.rename emb (invPrefix.getD u 0) := fun u => by
        by_cases huj : u < j
        · simp only [huj, ↓reduceIte]; exact hprev u huj
        · simp only [huj, ↓reduceIte, hv0]
          have hnone : invPrefix.getD u 0 = 0 := by
            simp only [List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_none (by omega)]; rfl
          rw [hnone, map_zero]
      let opGate : AlgGate R (k + m + 1) := vpInvOpGate (m := m) j g
      have hop_eq : evalAlgGate MvPolynomial.C MvPolynomial.X vals opGate =
          MvPolynomial.rename emb opPol := by
        cases g with
        | const c => simp [opGate, vpInvOpGate, evalAlgGate, opPol]
        | var v => simp [opGate, vpInvOpGate, evalAlgGate, opPol, emb]
        | add u₁ u₂ =>
            dsimp only [opGate, vpInvOpGate, opPol]
            rw [evalAlgGate, evalAlgGate, map_add, hwire_u u₁, hwire_u u₂]
        | mul u₁ u₂ =>
            dsimp only [opGate, vpInvOpGate, opPol]
            rw [evalAlgGate, evalAlgGate, map_mul, hwire_u u₁, hwire_u u₂]
      have hv1_new : vals1.getD (3 * j + 3) 0 =
          MvPolynomial.rename emb (opPol + MvPolynomial.X (⟨k + j, by omega⟩ : Fin (k + m))) := by
        let v1 := vals ++ [evalAlgGate MvPolynomial.C MvPolynomial.X vals opGate]
        let v2 := v1 ++ [MvPolynomial.X (⟨k + j, by omega⟩ : Fin (k + m + 1))]
        have hl1 : v1.length = 3 * j + 2 := by simp [v1, hvl]
        have hl2 : v2.length = 3 * j + 3 := by simp [v2, hl1]
        have hget1 : v2.getD (3 * j + 1) 0 = MvPolynomial.rename emb opPol := by
          simp only [v2, v1, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by simp [hvl]), List.getElem?_append_right (by omega),
            hvl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact hop_eq
        have hget2 : v2.getD (3 * j + 2) 0 = MvPolynomial.X (⟨k + j, by omega⟩ : Fin (k + m + 1)) := by
          simp only [v2, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (le_of_eq hl1), hl1, Nat.sub_self]
          rfl
        have hstep_v2 : vals1 = v2 ++ [v2.getD (3 * j + 1) 0 + v2.getD (3 * j + 2) 0] := rfl
        rw [hstep_v2]
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (le_of_eq hl2), hl2, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some, map_add, MvPolynomial.rename_X]
        change v2.getD (3 * j + 1) 0 + v2.getD (3 * j + 2) 0 = _
        rw [hget1, hget2]
      have hv1_prev : ∀ u < j + 1,
          vals1.getD (3 * u + 3) 0 =
            MvPolynomial.rename emb
              ((invPrefix ++ [opPol + MvPolynomial.X (⟨k + j, by omega⟩ : Fin (k + m))]).getD u 0) := by
        intro u hu
        by_cases huj : u < j
        · dsimp only [vals1]
          rw [evalAlgGates_prefix _ _ _ _ (3 * u + 3) (by omega), hprev u huj]
          congr 1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : u < invPrefix.length)]
        · have hueq : u = j := by omega
          subst hueq
          rw [hv1_new]
          congr 1
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), hil, Nat.sub_self]; rfl
      have hstep_ih := ih (j + 1) (by simp at hj_le; omega) vals1
        (invPrefix ++ [opPol + MvPolynomial.X (⟨k + j, by omega⟩ : Fin (k + m))])
        hv1_len (by simp [hil]) hv1_0 hv1_prev
      intro u hu
      exact hstep_ih u (by simp at hu ⊢; omega)

/-- **Explicit Linear-Size `VP` Geometric `IPS` Refutation of `vnc0GeoSystem H`
(`vnc0GeoSystem_vp_upper_bound`):**
Whenever `H : AlgCircuit R k` has zero constant term `H.toMvPoly.coeff 0 = 0`, the shifted `VNC⁰`
system `vnc0GeoSystem H` admits an explicit **linear-size** general (`VP`) Geometric `IPS`
refutation `π : GeometricIPSProof R (vnc0GeoSystem H)` computing
`C*(y_x, y_δ, y_z) = 1 + y_z - gateDefectOutPoly H (y_x, y_δ)` with
`π.size = 3 * H.gates.length + 8`!

This directly establishes Andrews (*CCC '25*)'s structural separation: `vnc0GeoSystem H` has a tiny
polynomial-size `VP` Geometric `IPS` refutation (and when `H` computes `IMM_{n,d}`, polynomial
degree), so the super-polynomial lower bound against constant-depth Geometric `IPS` cannot come
from general `VP` infeasibility or annihilating-polynomial degree bounds alone. -/
theorem vnc0GeoSystem_vp_upper_bound {R : Type} [CommRing R] {k : Nat}
    (H : AlgCircuit R k) (hH0 : H.toMvPoly.coeff 0 = 0) :
    ∃ π : GeometricIPSProof R (vnc0GeoSystem H),
      π.size = 3 * H.gates.length + 8 ∧
      π.cert.toMvPoly =
        1 + MvPolynomial.X ⟨k + H.gates.length, by simp⟩ -
          MvPolynomial.rename
            (fun idx : Fin (k + H.gates.length) =>
              (⟨idx.val, by rw [vnc0GeoSystem_length]; omega⟩ : Fin (vnc0GeoSystem H).length))
            (gateDefectOutPoly H) := by
  let m := H.gates.length
  let N := k + m + 1
  let B := 3 * m + 1
  let outRef : Nat := if H.out < m then 3 * H.out + 3 else 0
  let invGs : List (AlgGate R N) := vpInvGates (m := m) 0 H.gates
  let tailGs : List (AlgGate R N) :=
    [.const 1, .var ⟨k + m, by omega⟩, .add B (B + 1), .const (-1),
     .mul (B + 3) outRef, .add (B + 2) (B + 4)]
  let rawGs : List (AlgGate R N) := .const 0 :: (invGs ++ tailGs)
  let eLen : Fin N ≃ Fin (vnc0GeoSystem H).length :=
    finCongr (vnc0GeoSystem_length H).symm
  -- Reindex `rawGs` along `eLen` into `AlgCircuit R (vnc0GeoSystem H).length`.
  let mapGate : AlgGate R N → AlgGate R (vnc0GeoSystem H).length
    | .const c => .const c
    | .var v => .var (eLen v)
    | .add i j => .add i j
    | .mul i j => .mul i j
  let cert : AlgCircuit R (vnc0GeoSystem H).length :=
    { gates := rawGs.map mapGate, out := B + 5 }
  have hinv_len : invGs.length = 3 * m := vpInvGates_length 0 H.gates (by simp [m])
  have hraw_len : rawGs.length = 3 * m + 7 := by
    simp [rawGs, hinv_len, tailGs]
  have hsz : cert.size = 3 * m + 8 := by
    unfold AlgCircuit.size; simp [cert, hraw_len]
  -- Evaluate `rawGs` in `MvPolynomial (Fin N) R` first, then map via `eLen`.
  let emb : Fin (k + m) → Fin N := fun idx => ⟨idx.val, by omega⟩
  let prefVals : List (MvPolynomial (Fin N) R) :=
    evalAlgGates MvPolynomial.C MvPolynomial.X [0] invGs
  have hpref_len : prefVals.length = 3 * m + 1 := by
    simp [prefVals, evalAlgGates_length, hinv_len]; omega
  have hpref_zero : prefVals.getD 0 0 = 0 := by
    dsimp only [prefVals]
    rw [evalAlgGates_prefix MvPolynomial.C MvPolynomial.X [0] invGs 0 (by simp)]
    rfl
  have hpref_out : prefVals.getD outRef 0 = MvPolynomial.rename emb (gateDefectOutPoly H) := by
    dsimp only [outRef, gateDefectOutPoly]
    by_cases hout : H.out < m
    · have hout' : H.out < H.gates.length := hout
      simp only [hout, hout', ↓reduceIte]
      exact vpInvGates_spec 0 H.gates (by simp [m]) [0] [] rfl rfl rfl (fun _ hu => by omega)
        H.out (by dsimp only [m] at hout; omega)
    · have hout' : ¬ (H.out < H.gates.length) := hout
      simp only [hout, hout', ↓reduceIte, map_zero]
      exact hpref_zero
  -- Now evaluate `rawGs` (prefix + `tailGs`) to get `1 + X (k + m) - rename emb (gateDefectOutPoly H)`!
  have hraw_eval : (evalAlgGates MvPolynomial.C MvPolynomial.X [] rawGs).getD (B + 5) 0 =
      1 + MvPolynomial.X ⟨k + m, by omega⟩ - MvPolynomial.rename emb (gateDefectOutPoly H) := by
    have hstep1 : evalAlgGates MvPolynomial.C MvPolynomial.X [] rawGs =
        evalAlgGates MvPolynomial.C MvPolynomial.X prefVals tailGs := by
      dsimp only [rawGs, prefVals]
      simp only [evalAlgGates, List.nil_append, evalAlgGate, map_zero]
      exact evalAlgGates_append MvPolynomial.C MvPolynomial.X [0] invGs tailGs
    rw [hstep1]
    dsimp only [tailGs, evalAlgGates]
    -- Compute each of the 6 appended tail wires directly using `hpref_len : prefVals.length = B`.
    have hB : prefVals.length = B := hpref_len
    simp only [evalAlgGate, map_neg, map_one]
    have h_w0 : (prefVals ++ [1]).getD B 0 = 1 := by simp [List.getD_eq_getElem?_getD, hB]
    have h_w1_0 : ((prefVals ++ [1]) ++ [MvPolynomial.X (⟨k + m, by omega⟩ : Fin N)]).getD B 0 = 1 := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [hB])]
      simpa [List.getD_eq_getElem?_getD] using h_w0
    have h_w1_1 : ((prefVals ++ [1]) ++ [MvPolynomial.X (⟨k + m, by omega⟩ : Fin N)]).getD (B + 1) 0 =
        MvPolynomial.X (⟨k + m, by omega⟩ : Fin N) := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp [hB]), List.length_append, List.length_singleton, hB, Nat.sub_self]
      rfl
    let v2 := (prefVals ++ [1]) ++ [MvPolynomial.X (⟨k + m, by omega⟩ : Fin N)]
    have hv2_len : v2.length = B + 2 := by simp [v2, hB]
    let v3 := v2 ++ [v2.getD B 0 + v2.getD (B + 1) 0]
    have hv3_len : v3.length = B + 3 := by simp [v3, hv2_len]
    let v4 := v3 ++ [(-1 : MvPolynomial (Fin N) R)]
    have hv4_len : v4.length = B + 4 := by simp [v4, hv3_len]
    let v5 := v4 ++ [v4.getD (B + 3) 0 * v4.getD outRef 0]
    have hv5_len : v5.length = B + 5 := by simp [v5, hv4_len]
    have hv5_out : (v5 ++ [v5.getD (B + 2) 0 + v5.getD (B + 4) 0]).getD (B + 5) 0 =
        v5.getD (B + 2) 0 + v5.getD (B + 4) 0 := by
      simp [List.getD_eq_getElem?_getD, hv5_len]
    change (v5 ++ [v5.getD (B + 2) 0 + v5.getD (B + 4) 0]).getD (B + 5) 0 = _
    rw [hv5_out]
    have hv5_2 : v5.getD (B + 2) 0 = 1 + MvPolynomial.X ⟨k + m, by omega⟩ := by
      simp only [List.getD_eq_getElem?_getD]
      dsimp only [v5]
      rw [List.getElem?_append_left (by rw [hv4_len]; omega)]
      dsimp only [v4]
      rw [List.getElem?_append_left (by rw [hv3_len]; omega)]
      dsimp only [v3]
      rw [List.getElem?_append_right (by omega), hv2_len, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [h_w1_0, h_w1_1]
    have hv4_3 : v4.getD (B + 3) 0 = -1 := by
      simp [v4, List.getD_eq_getElem?_getD, hv3_len]
    have hv4_ref : v4.getD outRef 0 = MvPolynomial.rename emb (gateDefectOutPoly H) := by
      have hout_lt : outRef < prefVals.length := by
        rw [hB]; dsimp only [outRef, B]; split_ifs <;> omega
      simp only [List.getD_eq_getElem?_getD]
      dsimp only [v4]
      rw [List.getElem?_append_left (by rw [hv3_len]; omega)]
      dsimp only [v3]
      rw [List.getElem?_append_left (by rw [hv2_len]; omega)]
      dsimp only [v2]
      rw [List.getElem?_append_left (by simp [hB]; omega),
        List.getElem?_append_left hout_lt]
      exact hpref_out
    have hv5_4 : v5.getD (B + 4) 0 = -(MvPolynomial.rename emb (gateDefectOutPoly H)) := by
      dsimp only [v5]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hv4_len, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      change v4.getD (B + 3) 0 * v4.getD outRef 0 = _
      rw [hv4_3, hv4_ref]; ring
    rw [hv5_2, hv5_4]; ring
  -- Transfer evaluation from `rawGs` to `cert := { gates := rawGs.map mapGate, out := B + 5 }` via `eLen`.
  have hmap_eval : ∀ (vals : List (MvPolynomial (Fin N) R)) (gs : List (AlgGate R N)),
      evalAlgGates MvPolynomial.C MvPolynomial.X (vals.map (MvPolynomial.rename eLen)) (gs.map mapGate) =
        (evalAlgGates MvPolynomial.C MvPolynomial.X vals gs).map (MvPolynomial.rename eLen) := by
    intro vals gs
    induction gs generalizing vals with
    | nil => rfl
    | cons g gs ih =>
        simp only [List.map_cons, evalAlgGates]
        have hg_eq : evalAlgGate MvPolynomial.C MvPolynomial.X (vals.map (MvPolynomial.rename eLen)) (mapGate g) =
            MvPolynomial.rename eLen (evalAlgGate MvPolynomial.C MvPolynomial.X vals g) := by
          cases g with
          | const c => simp [mapGate, evalAlgGate]
          | var v => simp [mapGate, evalAlgGate]
          | add u₁ u₂ =>
              simp only [mapGate, evalAlgGate, map_add, List.getD_eq_getElem?_getD, List.getElem?_map]
              cases vals[u₁]? <;> cases vals[u₂]? <;> simp
          | mul u₁ u₂ =>
              simp only [mapGate, evalAlgGate, map_mul, List.getD_eq_getElem?_getD, List.getElem?_map]
              cases vals[u₁]? <;> cases vals[u₂]? <;> simp
        rw [hg_eq, ← List.map_singleton, ← List.map_append]
        exact ih _
  have hcert_poly : cert.toMvPoly =
      1 + MvPolynomial.X ⟨k + m, by simp [m]⟩ -
        MvPolynomial.rename
          (fun idx : Fin (k + m) => (⟨idx.val, by rw [vnc0GeoSystem_length]; omega⟩ : Fin (vnc0GeoSystem H).length))
          (gateDefectOutPoly H) := by
    unfold AlgCircuit.toMvPoly AlgCircuit.evalHom
    dsimp only [cert]
    have h0 := hmap_eval [] rawGs
    simp only [List.map_nil] at h0
    rw [h0]
    have hlt_out : B + 5 < (evalAlgGates MvPolynomial.C MvPolynomial.X [] rawGs).length := by
      rw [evalAlgGates_length]; simp [hraw_len, B]
    have hget_map : ((evalAlgGates MvPolynomial.C MvPolynomial.X [] rawGs).map
        (MvPolynomial.rename eLen)).getD (B + 5) 0 =
        MvPolynomial.rename eLen ((evalAlgGates MvPolynomial.C MvPolynomial.X [] rawGs).getD (B + 5) 0) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem hlt_out]; simp
    rw [hget_map, hraw_eval, map_sub, map_add, map_one, MvPolynomial.rename_X, MvPolynomial.rename_rename]
    rfl
  -- Verify `one_at_origin`: `cert(0) = 1 + 0 - H.toMvPoly(0) = 1`.
  have h_origin : MvPolynomial.eval (fun _ => (0 : R)) cert.toMvPoly = 1 := by
    rw [hcert_poly, map_sub, map_add, map_one, MvPolynomial.eval_X, add_zero, MvPolynomial.eval_rename]
    have hzero_out : MvPolynomial.eval (fun _ => (0 : R)) (gateDefectOutPoly H) = 0 := by
      have h0 := gateDefectOutPoly_at_delta_zero H
      have hev := congrArg (MvPolynomial.eval (fun _ => (0 : R))) h0
      rw [geo_eval_aeval] at hev
      have hfun : (fun idx : Fin (k + m) => MvPolynomial.eval (fun _ => (0 : R))
          (if h : idx.val < k then (MvPolynomial.X ⟨idx.val, h⟩ : MvPolynomial (Fin k) R) else 0)) =
          fun _ => (0 : R) := by
        funext idx; split_ifs <;> simp
      rw [hfun] at hev
      rw [hev, ← mvPoly_coeff_zero_eq_eval_zero, hH0]
    have hcomp : ((fun _ => (0 : R)) ∘ fun idx : Fin (k + m) =>
        (⟨idx.val, by rw [vnc0GeoSystem_length]; omega⟩ : Fin (vnc0GeoSystem H).length)) = fun _ => 0 := rfl
    rw [hcomp, hzero_out, sub_zero]
  -- Verify `zero_on_axioms`: `cert(vnc0GeoSystem H) = 1 + (G_z - 1) - G_z = 0`.
  have h_zero_ax : MvPolynomial.aeval
      (fun j : Fin (vnc0GeoSystem H).length => GetElem.getElem (vnc0GeoSystem H) j.val j.isLt)
      cert.toMvPoly = 0 := by
    rw [hcert_poly, map_sub, map_add, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
    have hlast : GetElem.getElem (vnc0GeoSystem H) (k + m) (by simp [m]) =
        ((circuitToVNC0Map H).coords ⟨k + m, by omega⟩).eval - 1 := by
      have h := vnc0GeoSystem_getElem H ⟨k + m, by omega⟩
      simpa [vnc0GeoShift, m] using h
    have hsub_eq : ((fun j : Fin (vnc0GeoSystem H).length =>
          GetElem.getElem (vnc0GeoSystem H) j.val j.isLt) ∘
        fun idx : Fin (k + m) => (⟨idx.val, by rw [vnc0GeoSystem_length]; omega⟩ : Fin (vnc0GeoSystem H).length)) =
        fun idx : Fin (k + m) => ((circuitToVNC0Map H).coords ⟨idx.val, by omega⟩).eval := by
      funext idx
      have h := vnc0GeoSystem_getElem H ⟨idx.val, by omega⟩
      have hlt : idx.val < k + m := idx.isLt
      simpa [Function.comp_def, vnc0GeoShift, hlt, m] using h
    rw [hlast, hsub_eq, gateDefectOutPoly_compose_vnc0 H]
    ring
  exact ⟨⟨cert, h_origin, h_zero_ax⟩, hsz, hcert_poly⟩

/-- **Geometric Unsatisfiability of `vnc0GeoSystem H` (`vnc0GeoSystem_unsat`):**
Whenever `H.toMvPoly.coeff 0 = 0`, the shifted `VNC⁰` system `vnc0GeoSystem H` has no common zero
over **any** nontrivial commutative ring `S` via any ring homomorphism `ι : R →+* S`. -/
theorem vnc0GeoSystem_unsat {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {k : Nat} (H : AlgCircuit R k) (hH0 : H.toMvPoly.coeff 0 = 0)
    (ι : R →+* S) (a : Fin (k + H.gates.length) → S)
    (hzero : ∀ j : Fin (vnc0GeoSystem H).length,
      MvPolynomial.eval₂ ι a (GetElem.getElem (vnc0GeoSystem H) j.val j.isLt) = 0) :
    False := by
  obtain ⟨π, _, _⟩ := vnc0GeoSystem_vp_upper_bound H hH0
  exact geometricIPS_sound π ι a hzero

/-! ## Section 3: Unconditional Constant-Depth Geometric `IPS` Lower Bound (`Andrews '25`) -/

/-- Local helper: degree bound under degree-`≤ 1` substitution `v ↦ f v`. -/
private theorem geo_totalDegree_aeval_le {R : Type} [CommRing R] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) R) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial (Fin m) R) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]; intro μ hμ
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hterm : ∀ i : Fin m, (f i ^ μ i).totalDegree ≤ μ i := fun i =>
    (MvPolynomial.totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left (μ i) (hf i)).trans (by rw [mul_one]))
  calc (∑ i : Fin m, (f i ^ μ i).totalDegree)
      ≤ ∑ i : Fin m, μ i := Finset.sum_le_sum fun i _ => hterm i
    _ = μ.degree := by
        rw [Finsupp.degree_apply]
        exact (Finset.sum_subset (Finset.subset_univ _) (fun _ _ hv => Finsupp.notMem_support_iff.mp hv)).symm
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ

/-- **Reduction from Constant-Depth Geometric `IPS` to Constant-Depth Vanishing on `VNC⁰` Maps
(`constDepthGeometricIPS_to_vnc0_annihilator`):**
Any `π : ConstDepthGeometricIPSProof F Δ (vnc0GeoSystem H)` yields a nonzero well-formed
constant-depth circuit `C_shift : ConstDepthAlgCircuit F (k + H.gates.length + 1)` with
`prodDepth ≤ Δ + 1`, `wireSize ≤ 10 * π.wireSize`, `totalDegree ≤ π.cert.eval.totalDegree`,
vanishing identically on `circuitToVNC0Map H`. -/
theorem constDepthGeometricIPS_to_vnc0_annihilator {F : Type} [Field F] {k Δ : Nat}
    (H : AlgCircuit F k)
    (π : ConstDepthGeometricIPSProof F Δ (vnc0GeoSystem H)) :
    ∃ C_shift : ConstDepthAlgCircuit F (k + H.gates.length + 1),
      C_shift.WellFormed ∧
      C_shift.prodDepth ≤ Δ + 1 ∧
      C_shift.eval ≠ 0 ∧
      C_shift.eval.totalDegree ≤ π.cert.eval.totalDegree ∧
      (circuitToVNC0Map H).compose C_shift.eval = 0 ∧
      C_shift.wireSize ≤ 10 * π.wireSize := by
  let m := H.gates.length
  let M := k + m + 1
  let eLen : Fin (vnc0GeoSystem H).length ≃ Fin M := finCongr (vnc0GeoSystem_length H)
  let b : Fin (vnc0GeoSystem H).length → F := fun j => vnc0GeoShift (R := F) k m (eLen j)
  let α : Fin (vnc0GeoSystem H).length → F := fun _ => 1
  let φ : Fin (vnc0GeoSystem H).length → Option (Fin M) := fun j => some (eLen j)
  let β : Fin (vnc0GeoSystem H).length → F := fun j => -(b j)
  obtain ⟨Cs, hCs_wf, hCs_pd, hCs_ev, hCs_ws⟩ :=
    affineSubstConstDepthCircuit α φ β π.cert π.wellFormed
  have hCs_eval : Cs.eval = MvPolynomial.aeval (fun j : Fin (vnc0GeoSystem H).length =>
      MvPolynomial.X (eLen j) - MvPolynomial.C (b j)) π.cert.eval := by
    rw [hCs_ev]
    congr 2; funext j; simp [α, φ, β, sub_eq_add_neg]
  -- Nonzero: evaluating `Cs.eval` at `b` recovers `π.cert.eval(0) = 1 ≠ 0`!
  have hCs_ne : Cs.eval ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (vnc0GeoShift (R := F) k m)) h0
    rw [map_zero, hCs_eval, geo_eval_aeval] at hev
    have hfun : (fun j : Fin (vnc0GeoSystem H).length =>
        MvPolynomial.eval (vnc0GeoShift (R := F) k m) (MvPolynomial.X (eLen j) - MvPolynomial.C (b j))) =
        fun _ => (0 : F) := by
      funext j; simp [b]
    rw [hfun, π.one_at_origin] at hev
    exact one_ne_zero hev
  -- Total degree bound: `Cs.eval.totalDegree ≤ π.cert.eval.totalDegree`.
  have hCs_deg : Cs.eval.totalDegree ≤ π.cert.eval.totalDegree := by
    rw [hCs_eval]
    refine geo_totalDegree_aeval_le _ (fun j => ?_) π.cert.eval
    refine (geo_totalDegree_sub _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
    exact (MvPolynomial.totalDegree_X (R := F) (eLen j)).le
  -- Vanishes on `circuitToVNC0Map H`: `(G(x, w) - b)_j = (vnc0GeoSystem H)_j`!
  have hCs_van : (circuitToVNC0Map H).compose Cs.eval = 0 := by
    unfold VNC0Map.compose
    rw [hCs_eval, geo_aeval_aeval]
    have hfun : (fun j : Fin (vnc0GeoSystem H).length =>
        MvPolynomial.aeval (fun i : Fin M => ((circuitToVNC0Map H).coords i).eval)
          (MvPolynomial.X (eLen j) - MvPolynomial.C (b j))) =
        fun j : Fin (vnc0GeoSystem H).length => GetElem.getElem (vnc0GeoSystem H) j.val j.isLt := by
      funext j
      simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, b]
      exact (vnc0GeoSystem_getElem H (eLen j)).symm
    rw [hfun]
    exact π.zero_on_axioms
  exact ⟨Cs, hCs_wf, hCs_pd.trans (Nat.add_le_add_right π.prodDepth_le 1), hCs_ne, hCs_deg,
    hCs_van, hCs_ws⟩

/-- **Unconditional Constant-Depth Geometric `IPS` Lower Bound (`Andrews '25` Main Theorem):**
Over **every** field `F` with `HasInvertibleUpTo F (max (2 * d * (D + 1) + 2) (D + 2))` (covering
every `[CharZero F]` such as `ℚ`, and every prime field `ZMod p` above the threshold), let
`H : AlgCircuit F (d * (n * n))` compute `immPoly F n d` (`n = 4 ^ Nat.fib (r + 2)`, `d ≥ 1`).
Then **every** `ConstDepthGeometricIPSProof F Δ (vnc0GeoSystem H)` of total degree `≤ D` satisfies
the super-polynomial wire-size lower bound:
`2 ^ (Nat.fib r * (Λ - 4)) ≤ 10 ^ 8 * (2 * d + 1) ^ 4 * (D + 2) ^ 5 * (10 * π.wireSize + 1)`. -/
theorem andrews25_constDepth_geometric_ips_superpoly_lb {F : Type} [Field F] {r d Δ Λ D : Nat}
    (hinv : HasInvertibleUpTo F (max (2 * d * (D + 1) + 2) (D + 2)))
    (hr : 2 ≤ r) (hd : 1 ≤ d) (hΛ : 4 ≤ Λ)
    (hK : 4 * Λ * lstBeta Λ (2 * ((Δ + 1) + 15)) ≤ Nat.fib r)
    (hd_ge : Λ * lstBeta Λ (2 * ((Δ + 1) + 15)) ≤ d)
    (hov : lstConvOverhead d ≤ 2 ^ Nat.fib r)
    (H : AlgCircuit F (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2))))
    (hH : H.toMvPoly = immPoly F (4 ^ Nat.fib (r + 2)) d)
    (π : ConstDepthGeometricIPSProof F Δ (vnc0GeoSystem H))
    (hdeg : π.cert.eval.totalDegree ≤ D) :
    2 ^ (Nat.fib r * (Λ - 4)) ≤
      10 ^ 8 * (2 * d + 1) ^ 4 * (D + 2) ^ 5 * (10 * π.wireSize + 1) := by
  obtain ⟨Cs, hCs_wf, hCs_pd, hCs_ne, hCs_deg, hCs_van, hCs_ws⟩ :=
    constDepthGeometricIPS_to_vnc0_annihilator H π
  by_contra hlt
  push Not at hlt
  have hlt' : 10 ^ 8 * (2 * d + 1) ^ 4 * (D + 2) ^ 5 * (Cs.wireSize + 1) <
      2 ^ (Nat.fib r * (Λ - 4)) := by
    have hmul : 10 ^ 8 * (2 * d + 1) ^ 4 * (D + 2) ^ 5 * (Cs.wireSize + 1) ≤
        10 ^ 8 * (2 * d + 1) ^ 4 * (D + 2) ^ 5 * (10 * π.wireSize + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hhit := (andrews25_unconditional_vnc0_hsg_hits_constDepth hinv hr hd hΛ hK hd_ge hov H hH).2
    Cs hCs_wf hCs_pd hCs_ne (hCs_deg.trans hdeg) hlt'
  exact hhit.1 hCs_van

/-- **Super-Polynomial Dominance & `VP` vs. Constant-Depth Geometric `IPS` Separation Over `ℚ`
(`andrews25_constDepth_geometric_ips_beats_any_poly`):**
For every fixed product depth `Δ` and every fixed polynomial bound `c * (M + 2) ^ k`, there exist
`r, d` and an explicit binary circuit `H : AlgCircuit ℚ N` (`N = d * n^2`, `n = 4 ^ Nat.fib (r + 2)`)
such that for `M := (vnc0GeoSystem H).length = N + H.gates.length + 1`:
1. Every axiom in `vnc0GeoSystem H` has formal degree `≤ 2` and `VNC⁰` formula size `≤ 11`;
2. `vnc0GeoSystem H` is geometrically unsatisfiable over every nontrivial commutative ring;
3. `vnc0GeoSystem H` admits a **linear-size `VP` Geometric `IPS` refutation** of size
   `3 * H.gates.length + 8` (proving neither general `VP` infeasibility nor annihilating-polynomial
   degree bounds drive the lower bound); AND
4. **Every** `ConstDepthGeometricIPSProof ℚ Δ (vnc0GeoSystem H)` of total degree
   `≤ c * (M + 2) ^ k` has wire size strictly exceeding `c * (M + 2) ^ k`. -/
theorem andrews25_constDepth_geometric_ips_beats_any_poly (Δ c k : Nat) :
    ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
      let n := 4 ^ Nat.fib (r + 2)
      let N := d * (n * n)
      ∃ H : AlgCircuit ℚ N,
        H.toMvPoly = immPoly ℚ n d ∧
        H.gates.length ≤ 8 * d * (n ^ 3 + n ^ 2) + 2 ∧
        -- (1) Degree ≤ 2 and constant VNC⁰ axiom complexity
        (∀ i : Fin (N + H.gates.length + 1),
          (GetElem.getElem (vnc0GeoSystem H) i.val (by rw [vnc0GeoSystem_length]; exact i.isLt)).totalDegree ≤ 2) ∧
        -- (2) Geometric unsatisfiability over every nontrivial commutative ring
        (∀ (S : Type) [CommRing S] [Nontrivial S] (ι : ℚ →+* S)
          (a : Fin (N + H.gates.length) → S),
          (∀ j : Fin (vnc0GeoSystem H).length,
            MvPolynomial.eval₂ ι a (GetElem.getElem (vnc0GeoSystem H) j.val j.isLt) = 0) → False) ∧
        -- (3) Explicit linear-size VP Geometric IPS refutation
        (∃ π_vp : GeometricIPSProof ℚ (vnc0GeoSystem H), π_vp.size = 3 * H.gates.length + 8) ∧
        -- (4) Super-polynomial constant-depth Geometric IPS lower bound
        (∀ π : ConstDepthGeometricIPSProof ℚ Δ (vnc0GeoSystem H),
          π.cert.eval.totalDegree ≤ c * ((vnc0GeoSystem H).length + 2) ^ k →
          c * ((vnc0GeoSystem H).length + 2) ^ k < π.wireSize) := by
  obtain ⟨r, d, hr, hd, H, hH, hHlen, _, hHit⟩ :=
    andrews25_vnc0_hsg_hits_any_poly_constDepth (Δ + 1) (10 * c + 10) k
  have hH0 : H.toMvPoly.coeff 0 = 0 := by
    rw [hH]
    by_contra hne
    have hdeg := immPoly_isHomogeneous ℚ (4 ^ Nat.fib (r + 2)) d hne
    simp at hdeg; omega
  refine ⟨r, d, hr, hd, H, hH, hHlen, fun i => (vnc0GeoSystem_degree_le_two H i).1,
    fun S _ _ ι a hz => vnc0GeoSystem_unsat H hH0 ι a hz, ?_, ?_⟩
  · obtain ⟨π_vp, hsz, _⟩ := vnc0GeoSystem_vp_upper_bound H hH0
    exact ⟨π_vp, hsz⟩
  · intro π hdeg
    by_contra hle
    push Not at hle
    obtain ⟨Cs, hCs_wf, hCs_pd, hCs_ne, hCs_deg, hCs_van, hCs_ws⟩ :=
      constDepthGeometricIPS_to_vnc0_annihilator H π
    have hlen_eq : (vnc0GeoSystem H).length + 2 = d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2)) +
        H.gates.length + 3 := by
      simp [vnc0GeoSystem_length]
    have hCs_ws_le : Cs.wireSize ≤ (10 * c + 10) *
        (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2)) + H.gates.length + 3) ^ k := by
      rw [← hlen_eq]
      calc Cs.wireSize ≤ 10 * π.wireSize := hCs_ws
        _ ≤ 10 * (c * ((vnc0GeoSystem H).length + 2) ^ k) := Nat.mul_le_mul_left 10 hle
        _ = (10 * c) * ((vnc0GeoSystem H).length + 2) ^ k := (mul_assoc _ _ _).symm
        _ ≤ (10 * c + 10) * ((vnc0GeoSystem H).length + 2) ^ k :=
            Nat.mul_le_mul_right _ (by omega)
    have hCs_deg_le : Cs.eval.totalDegree ≤ (10 * c + 10) *
        (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2)) + H.gates.length + 3) ^ k := by
      rw [← hlen_eq]
      exact (hCs_deg.trans hdeg).trans (Nat.mul_le_mul_right _ (by omega))
    exact (hHit Cs hCs_wf hCs_pd hCs_ne hCs_ws_le hCs_deg_le).1 hCs_van

/-! ## Section 4: Conditional General-Class Transfer & Honest Open-Problem Boundary -/

/-- **Conditional Geometric `IPS` Lower Bound from Any Shift-Closed `VNC⁰` HSG
(`andrews25_conditional_geometric_ips_lb_of_hsg`):**
For **any** algebraic complexity class `𝒞` of polynomials in `k + H.gates.length + 1` variables
that is closed under constant shifts `y ↦ y - b` (`b = (0, ..., 0, 1)`), if `circuitToVNC0Map H`
is a formal hitting-set generator for `𝒞`, then **no** Geometric `IPS` refutation of
`vnc0GeoSystem H` can belong to `𝒞`.

In particular, instantiating `𝒞` with `VP` (or Boolean `IPS` with general `VP` certificates)
reduces Geometric `IPS` lower bounds to `VNC⁰` HSGs / `VP` circuit lower bounds, keeping general
`VP` Geometric `IPS`, general Boolean `IPS`, and `VP ≠ VNP` honestly conditional and open. -/
theorem andrews25_conditional_geometric_ips_lb_of_hsg {F : Type} [Field F] {k : Nat}
    (H : AlgCircuit F k)
    (𝒞 : Set (MvPolynomial (Fin (k + H.gates.length + 1)) F))
    (hShiftClosed : ∀ P ∈ 𝒞,
      MvPolynomial.aeval (fun i : Fin (k + H.gates.length + 1) =>
        MvPolynomial.X i - MvPolynomial.C (vnc0GeoShift (R := F) k H.gates.length i)) P ∈ 𝒞)
    (hHSG : IsFormalHSG (circuitToVNC0Map H) 𝒞)
    (π : GeometricIPSProof F (vnc0GeoSystem H))
    (hInClass : MvPolynomial.rename (finCongr (vnc0GeoSystem_length H)) π.cert.toMvPoly ∈ 𝒞) :
    False := by
  let m := H.gates.length
  let eLen : Fin (vnc0GeoSystem H).length ≃ Fin (k + m + 1) := finCongr (vnc0GeoSystem_length H)
  let P0 := MvPolynomial.rename eLen π.cert.toMvPoly
  let Pshift := MvPolynomial.aeval (fun i : Fin (k + m + 1) =>
    MvPolynomial.X i - MvPolynomial.C (vnc0GeoShift (R := F) k m i)) P0
  have hPshift_mem : Pshift ∈ 𝒞 := hShiftClosed P0 hInClass
  have hPshift_ne : Pshift ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (vnc0GeoShift (R := F) k m)) h0
    rw [map_zero] at hev
    dsimp only [Pshift, P0] at hev
    rw [geo_eval_aeval, MvPolynomial.eval_rename] at hev
    have hfun : ((fun i : Fin (k + m + 1) =>
        MvPolynomial.eval (vnc0GeoShift (R := F) k m)
          (MvPolynomial.X i - MvPolynomial.C (vnc0GeoShift (R := F) k m i))) ∘ eLen) =
        fun _ => (0 : F) := by
      funext j; simp
    rw [hfun, π.one_at_origin] at hev
    exact one_ne_zero hev
  have hPshift_van : (circuitToVNC0Map H).compose Pshift = 0 := by
    unfold VNC0Map.compose
    dsimp only [Pshift, P0]
    rw [geo_aeval_aeval, MvPolynomial.aeval_rename]
    have hfun : ((fun i : Fin (k + m + 1) =>
        MvPolynomial.aeval (fun u : Fin (k + m + 1) => ((circuitToVNC0Map H).coords u).eval)
          (MvPolynomial.X i - MvPolynomial.C (vnc0GeoShift (R := F) k m i))) ∘ eLen) =
        fun j : Fin (vnc0GeoSystem H).length => GetElem.getElem (vnc0GeoSystem H) j.val j.isLt := by
      funext j
      simp only [Function.comp_def, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      exact (vnc0GeoSystem_getElem H (eLen j)).symm
    rw [hfun]
    exact π.zero_on_axioms
  exact hHSG Pshift hPshift_mem hPshift_ne hPshift_van

end PNP.GeometricIPSSubsystemLowerBound

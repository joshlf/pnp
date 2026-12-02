/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGIPBinomialIdealAndModPTseitinCore
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# BGIP Binomial-Ideal & `ZMod m` Cut-Space Coset Expansion Degree Lower Bounds

This module formalizes the Buss–Grigoriev–Impagliazzo–Pitassi (*JCSS* **62**(2):267–289, 2001,
`doi:10.1006/jcss.2000.1726`) degree lower-bound engine uniformly for **every modulus `m ≥ 2`**
(in particular every prime `p ≥ 2`, including odd primes `p ≥ 3`) and **every field `F` with
`(m : F) ≠ 0`** (including every finite field of characteristic `q ≠ p` and every field of
characteristic `0`):

1. **Primitive `m`-th roots of unity and `ZMod m` Fourier idempotents (`Section 1`):** For any
   field `F` with `(m : F) ≠ 0`, `CyclotomicField m F` supplies a primitive `m`-th root of unity
   `ω` (`exists_primitive_mth_root_in_cyclotomic`). Using character orthogonality
   (`sum_rootPow_mul_of_prim`), the `m` Fourier idempotents `modQIdemp ω e t` in
   `ZModGroupAlg K m G.numE` form an orthogonal partition of unity for arbitrary `m ≥ 2`
   (`modMIdemp_sum_eq_one`, `modMIdemp_mul`, `prod_one_sub_modMIdemp`).
2. **`ZMod m` coboundary space and small-support coset relation (`Section 2`):** For any vertex
   potential `α : Fin G.numV → ZMod m`, the oriented coboundary `(coboundary m G α) e =
   α (e.1) - α (e.2)` has Hamming weight at least `zmodWt (cutVec G (supp α))`
   (`zmodWt_cutVec_supp_le_coboundary`), and on a connected graph `coboundary m G α = 0` with
   `zmodWt α < G.numV` forces `α = 0` (`eq_zero_of_coboundary_eq_zero_of_wt_lt`). Under
   `GrigorievHyp G E d` (`2 * d < E`), the small-support coset relation `CosetRelM` is transitive
   on vectors of weight `≤ d` and has unique `ZMod m` phase (`cosetRelM_trans`, `cosetRelM_unique`).
3. **The BGIP coset reduction operator `bgipR` (`Section 3`):** On `ZModGroupAlg K m G.numE`,
   `bgipR` sends each character `Z^u` of weight `≤ d` to `ω^{σ(u)} • Z^{ρ(u)}` where `ρ(u)` is a
   minimum-weight coset representative and `σ(u)` its unique `ZMod m` phase. It fixes `1`,
   commutes with multiplication by single-edge characters `Z^{s • e}` and Fourier idempotents
   `modQIdemp ω e t` below weight `d` (`bgipR_mul_unit_eq`, `bgipR_mul_idemp_of_zero`), and
   annihilates every binomial axiom (`bgipR_binomVertex`) and every clause polynomial of
   `modMTseitinCNF m G χ` (`bgipR_modMTseitinCNF_clause`).
4. **Uniform linear `Ω(n)` `NS`, `PC`, `PCR`, and binomial degree lower bounds (`Section 4`):**
   A general `BGIPDegreeAnnihilator` proves `d < π.deg` for `AlgNS_F`, `PC_F`, `PCR_F`,
   `ModMBinomialNS`, and `ModMBinomialPC` under `GrigorievHyp G E d` and `∀ v, deg(v) ≤ d`
   (`bgip_modMTseitin_degree_lb`, `bgip_binomTseitin_degree_lb`). Instantiating on
   `explicitTseitinGraph n = simpleGraphToTseitin (explicitMGTGraph n)` (`n ≥ 4200`) yields
   degree **`> (n / 93 - 1) / 2 ≥ n / 200`** uniformly for every `m ≥ 2` and every field `F` with
   `(m : F) ≠ 0` (`bgip_explicit_modMTseitin_degree_lb_linear`).

## References

- Samuel R. Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *Linear gaps
  between degrees for the polynomial calculus modulo distinct primes*, J. Comput. Syst. Sci.
  62(2):267–289 (`doi:10.1006/jcss.2000.1726`).
- Dima Grigoriev (1998), *Tseitin's tautologies and lower bounds for Nullstellensatz proofs*,
  FOCS 1998, 648–652.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BGIPBinomialExpansionDegreeLB

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize (TseitinGraph incEdges Walk IsConnected)
open PNP.ExpanderCosetROperatorCore (ZModGroupAlg zmodWt zmodUnitVec zmodWt_zero
  zmodWt_eq_zero_iff zmodWt_neg zmodWt_add_le zmodWt_sub_le zmodWt_unitVec_le)
open PNP.ExpanderCosetROperatorCore.ZModGroupAlg (basis ofScalar algSupportWtLe
  algSupportWtLe_zero algSupportWtLe_one algSupportWtLe_basis algSupportWtLe_add
  algSupportWtLe_smul algSupportWtLe_mul algSupportWtLe_mono coeff_basis basis_zero
  basis_mul_basis as_sum_basis coeff_sum coeff_smul coeff_add coeff_mul
  smul_mul_assoc_alg mul_smul_comm_alg ofScalar_mul_eq_smul)
open PNP.AlgebraicProofCore (polyDeg litPoly clausePoly PCStep pcLinesAux pcLines PCProof
  AlgNSRefutation PCRProof pcr_to_pc)
open PNP.BIKPPNullstellensatzDesignCore (rootPow rootPow_zero rootPow_add modQIdemp
  modQIdemp_wt_le_one basis_unitVec_mul_modQIdemp)
open PNP.GrigorievTseitinFourierCosetCore (cutVec GrigorievHyp mem_incEdges_iff ind)
open PNP.GrigorievLinearNSAndPCLowerBound (gpcEvalStep gpcLinesAux pcLinesAux_eq_gpcLinesAux
  explicitTseitinGraph explicit_grigorievHyp)
open PNP.AlekhnovichRazborovTseitinWidthLB (explicit_mgt_tseitin_dagRes_exp_lb)
open PNP.BGIPBinomialIdealAndModPTseitinCore

/-! ## Section 1: Primitive `m`-th Roots of Unity & General `ZMod m` Fourier Idempotents -/

section PrimitiveRootsAndIdemp

/-- For every field `F` and modulus `m` (`[NeZero m]`) with `(m : F) ≠ 0`, the cyclotomic field
`CyclotomicField m F` carries a primitive `m`-th root of unity `ω` and satisfies `(m : K) ≠ 0`. -/
theorem exists_primitive_mth_root_in_cyclotomic {F : Type} [Field F] {m : Nat} [NeZero m]
    (hmF : (m : F) ≠ 0) :
    ∃ ω : CyclotomicField m F, IsPrimitiveRoot ω m ∧ ((m : CyclotomicField m F) ≠ 0) := by
  let K := CyclotomicField m F
  have hmK : (m : K) ≠ 0 := by
    intro h0
    have hmap : (algebraMap F K) (m : F) = 0 := by simpa using h0
    exact hmF ((RingHom.injective (algebraMap F K)) (by simpa using hmap))
  have : NeZero (m : F) := ⟨hmF⟩
  have : NeZero (m : K) := ⟨hmK⟩
  have : IsCyclotomicExtension {m} F K := CyclotomicField.isCyclotomicExtension m F
  exact ⟨IsCyclotomicExtension.zeta m F K, IsCyclotomicExtension.zeta_spec m F K, hmK⟩

/-- Character orthogonality for an arbitrary modulus `m ≥ 1` and primitive `m`-th root of unity `ω`:
`∑ s : ZMod m, rootPow ω (s * d) = if d = 0 then (m : K) else 0`. -/
theorem sum_rootPow_mul_of_prim {K : Type} [Field K] {m : Nat} [NeZero m] {ω : K}
    (hω : IsPrimitiveRoot ω m) (d : ZMod m) :
    (∑ s : ZMod m, rootPow ω (s * d)) = if d = 0 then (m : K) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [rootPow_zero, ZMod.card m]
  · simp only [hd, ↓reduceIte]
    have hshift : rootPow ω d * (∑ s : ZMod m, rootPow ω (s * d)) =
        ∑ s : ZMod m, rootPow ω (s * d) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod m)) _ _ fun s => ?_
      change rootPow ω d * rootPow ω (s * d) = rootPow ω ((1 + s) * d)
      rw [← rootPow_add hω.pow_eq_one, add_mul, one_mul]
    have hd_pos : d.val ≠ 0 := fun h0 => hd ((ZMod.val_eq_zero d).mp h0)
    have hd_lt : d.val < m := ZMod.val_lt d
    have hne1 : rootPow ω d ≠ 1 := hω.pow_ne_one_of_pos_of_lt hd_pos hd_lt
    have hmul0 : (rootPow ω d - 1) * (∑ s : ZMod m, rootPow ω (s * d)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

/-- Partition of unity for general `ZMod m` Fourier idempotents:
`∑ t : ZMod m, modQIdemp ω e t = 1` whenever `ω` is a primitive `m`-th root of unity and
`(m : K) ≠ 0`. -/
theorem modMIdemp_sum_eq_one {K : Type} [Field K] {m n : Nat} [NeZero m] {ω : K}
    (hω : IsPrimitiveRoot ω m) (hmK : (m : K) ≠ 0) (e : Fin n) :
    (∑ t : ZMod m, modQIdemp ω e t) = 1 := by
  dsimp only [modQIdemp]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ s : ZMod m,
      (∑ t : ZMod m, rootPow ω (-(s * t)) •
        (basis (zmodUnitVec e s) : ZModGroupAlg K m n)) =
      (if s = 0 then (m : K) else 0) • basis (zmodUnitVec e s) := by
    intro s
    rw [← Finset.sum_smul]
    congr 1
    have heq : (∑ t : ZMod m, rootPow ω (-(s * t))) = ∑ t : ZMod m, rootPow ω (t * (-s)) :=
      Finset.sum_congr rfl fun t _ => by congr 1; ring
    rw [heq, sum_rootPow_mul_of_prim hω (-s)]
    by_cases hs : s = 0 <;> simp [hs]
  simp_rw [hinner]
  have hsingle : (∑ s : ZMod m, (if s = 0 then (m : K) else 0) •
      (basis (zmodUnitVec e s) : ZModGroupAlg K m n)) =
      (m : K) • basis (zmodUnitVec e 0) := by
    rw [Finset.sum_eq_single (0 : ZMod m)]
    · simp
    · intro s _ hs; simp [hs]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsingle, smul_smul, inv_mul_cancel₀ hmK, one_smul]
  have hz : zmodUnitVec e (0 : ZMod m) = 0 := by funext k; dsimp [zmodUnitVec]; split_ifs <;> rfl
  rw [hz, basis_zero]

/-- Orthogonality and idempotence of general `ZMod m` Fourier idempotents:
`modQIdemp ω e t₁ * modQIdemp ω e t₂ = if t₁ = t₂ then modQIdemp ω e t₁ else 0`. -/
theorem modMIdemp_mul {K : Type} [Field K] {m n : Nat} [NeZero m] {ω : K}
    (hω : IsPrimitiveRoot ω m) (hmK : (m : K) ≠ 0) (e : Fin n) (t₁ t₂ : ZMod m) :
    modQIdemp ω e t₁ * modQIdemp ω e t₂ = if t₁ = t₂ then modQIdemp ω e t₁ else 0 := by
  conv_lhs => arg 1; dsimp only [modQIdemp]
  rw [smul_mul_assoc_alg, Finset.sum_mul]
  have hterm : ∀ s : ZMod m,
      (rootPow ω (-(s * t₁)) • basis (zmodUnitVec e s)) * modQIdemp ω e t₂ =
        rootPow ω (s * (t₂ - t₁)) • modQIdemp ω e t₂ := by
    intro s
    rw [smul_mul_assoc_alg, basis_unitVec_mul_modQIdemp hω.pow_eq_one e s t₂, smul_smul,
      ← rootPow_add hω.pow_eq_one]
    congr 2; ring
  simp_rw [hterm, ← Finset.sum_smul, sum_rootPow_mul_of_prim hω (t₂ - t₁), smul_smul]
  by_cases heq : t₁ = t₂
  · subst heq; simp [inv_mul_cancel₀ hmK]
  · have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    simp [heq, hne]

/-- Product of `1 - modQIdemp ω e a` over `a ∈ S` equals `∑_{t ∉ S} modQIdemp ω e t`. -/
theorem prod_one_sub_modMIdemp {K : Type} [Field K] {m n : Nat} [NeZero m] {ω : K}
    (hω : IsPrimitiveRoot ω m) (hmK : (m : K) ≠ 0) (e : Fin n) (S : Finset (ZMod m)) :
    (∏ a ∈ S, (1 - modQIdemp ω e a)) = ∑ t ∈ Finset.univ \ S, modQIdemp ω e t := by
  induction S using Finset.induction with
  | empty =>
      rw [Finset.prod_empty, Finset.sdiff_empty, modMIdemp_sum_eq_one hω hmK e]
  | @insert a S' ha ih =>
      rw [Finset.prod_insert ha, ih, sub_mul, one_mul, Finset.mul_sum]
      have hmul : (∑ t ∈ Finset.univ \ S', modQIdemp ω e a * modQIdemp ω e t) =
          modQIdemp ω e a := by
        rw [Finset.sum_eq_single a]
        · rw [modMIdemp_mul hω hmK]; simp only [↓reduceIte]
        · intro t _ hta; rw [modMIdemp_mul hω hmK]; simp only [Ne.symm hta, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩) hnot
      rw [hmul]
      have hsplit : Finset.univ \ S' = insert a (Finset.univ \ insert a S') := by
        ext t; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hta : t = a
        · subst hta; simp [ha]
        · simp [hta]
      rw [hsplit, Finset.sum_insert (by simp)]
      abel

end PrimitiveRootsAndIdemp

/-! ## Section 2: `ZMod m` Coboundary Space & Small-Support Coset Relation -/

section CoboundaryAndCoset

/-- Edge vectors over `ZMod m`. -/
abbrev EVecM (m : Nat) (G : TseitinGraph) := Fin G.numE → ZMod m

/-- Vertex potential vectors over `ZMod m`. -/
abbrev VVecM (m : Nat) (G : TseitinGraph) := Fin G.numV → ZMod m

/-- Oriented coboundary operator `(∂^* α)(e) = α(e.1) - α(e.2)` over `ZMod m`. -/
def coboundary (m : Nat) (G : TseitinGraph) (α : VVecM m G) : EVecM m G :=
  fun e => α (G.endpoints e).1 - α (G.endpoints e).2

/-- Charge pairing `⟨α, χ⟩ = ∑_v α(v) * χ(v)` in `ZMod m`. -/
def chargeDot {m : Nat} {G : TseitinGraph} (χ α : VVecM m G) : ZMod m :=
  ∑ v : Fin G.numV, α v * χ v

/-- Scaled vertex edge-incidence vector `s • edgeSign(v, ·)` in `EVecM m G`. -/
def vertexEdgeVec (m : Nat) (G : TseitinGraph) (v : Fin G.numV) (s : ZMod m) : EVecM m G :=
  fun e => s * edgeSign m G v e

/-- Support `Finset` of a vertex potential `α : VVecM m G`. -/
def vvecSupp {m : Nat} {G : TseitinGraph} (α : VVecM m G) : Finset (Fin G.numV) :=
  Finset.univ.filter fun v => α v ≠ 0

/-- Cardinality of `vvecSupp α` equals `zmodWt α`. -/
@[simp] theorem card_vvecSupp {m : Nat} {G : TseitinGraph} (α : VVecM m G) :
    (vvecSupp α).card = zmodWt α := rfl

/-- `coboundary m G 0 = 0`. -/
@[simp] theorem coboundary_zero (m : Nat) (G : TseitinGraph) :
    coboundary m G (0 : VVecM m G) = 0 := by
  funext e; simp [coboundary]

/-- `coboundary m G` is additive. -/
theorem coboundary_add {m : Nat} {G : TseitinGraph} (α β : VVecM m G) :
    coboundary m G (α + β) = coboundary m G α + coboundary m G β := by
  funext e; simp only [coboundary, Pi.add_apply]; ring

/-- `coboundary m G` commutes with negation. -/
theorem coboundary_neg {m : Nat} {G : TseitinGraph} (α : VVecM m G) :
    coboundary m G (-α) = -coboundary m G α := by
  funext e; simp only [coboundary, Pi.neg_apply]; ring

/-- `coboundary m G` preserves subtraction. -/
theorem coboundary_sub {m : Nat} {G : TseitinGraph} (α β : VVecM m G) :
    coboundary m G (α - β) = coboundary m G α - coboundary m G β := by
  funext e; simp only [coboundary, Pi.sub_apply]; ring

/-- `coboundary m G` maps the unit vertex potential `zmodUnitVec v s` to `vertexEdgeVec m G v s`. -/
theorem coboundary_unitVec (m : Nat) (G : TseitinGraph) (v : Fin G.numV) (s : ZMod m) :
    coboundary m G (zmodUnitVec v s) = vertexEdgeVec m G v s := by
  funext e
  have hns := G.no_self_loop e
  dsimp only [coboundary, zmodUnitVec, vertexEdgeVec, edgeSign]
  by_cases h1 : (G.endpoints e).1 = v <;> by_cases h2 : (G.endpoints e).2 = v
  · exact False.elim (hns (h1.trans h2.symm))
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- `chargeDot χ 0 = 0`. -/
@[simp] theorem chargeDot_zero {m : Nat} {G : TseitinGraph} (χ : VVecM m G) :
    chargeDot χ (0 : VVecM m G) = 0 := by
  simp [chargeDot]

/-- `chargeDot χ` is additive. -/
theorem chargeDot_add {m : Nat} {G : TseitinGraph} (χ α β : VVecM m G) :
    chargeDot χ (α + β) = chargeDot χ α + chargeDot χ β := by
  simp only [chargeDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `chargeDot χ` commutes with negation. -/
theorem chargeDot_neg {m : Nat} {G : TseitinGraph} (χ α : VVecM m G) :
    chargeDot χ (-α) = -chargeDot χ α := by
  simp only [chargeDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- `chargeDot χ (zmodUnitVec v s) = s * χ v`. -/
theorem chargeDot_unitVec {m : Nat} {G : TseitinGraph} (χ : VVecM m G)
    (v : Fin G.numV) (s : ZMod m) :
    chargeDot χ (zmodUnitVec v s) = s * χ v := by
  dsimp only [chargeDot, zmodUnitVec]
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv; simp [huv]
  · intro h; exact absurd (Finset.mem_univ v) h

/-- **Support-boundary lower bound (`zmodWt_cutVec_supp_le_coboundary`):**
for EVERY modulus `m` and EVERY vertex potential `α : Fin G.numV → ZMod m`, every edge in the
undirected cut `∂(supp α)` lies in the support of `coboundary m G α`; hence
`zmodWt (cutVec G (vvecSupp α)) ≤ zmodWt (coboundary m G α)`. -/
theorem zmodWt_cutVec_supp_le_coboundary {m : Nat} {G : TseitinGraph} (α : VVecM m G) :
    zmodWt (cutVec G (vvecSupp α)) ≤ zmodWt (coboundary m G α) := by
  dsimp only [zmodWt]
  refine Finset.card_le_card fun e he => ?_
  have hcut : cutVec G (vvecSupp α) e ≠ 0 := (Finset.mem_filter.mp he).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
  dsimp only [coboundary]
  dsimp only [cutVec, ind, vvecSupp] at hcut
  have h12 : (α (G.endpoints e).1 ≠ 0 ∧ α (G.endpoints e).2 = 0) ∨
      (α (G.endpoints e).1 = 0 ∧ α (G.endpoints e).2 ≠ 0) := by
    by_cases h1 : α (G.endpoints e).1 = 0 <;> by_cases h2 : α (G.endpoints e).2 = 0
    · simp [h1, h2] at hcut
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · have h11 : ((if α (G.endpoints e).1 ≠ 0 then (1 : ZMod 2) else 0) +
          if α (G.endpoints e).2 ≠ 0 then 1 else 0) = 0 := by
        simp [h1, h2]; decide
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcut
      exact False.elim (hcut h11)
  rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [h2, sub_zero]
  · rw [h1, zero_sub, neg_ne_zero]; exact h2

/-- On a connected graph, a vertex potential with zero coboundary is constant. -/
theorem coboundary_eq_zero_const {m : Nat} {G : TseitinGraph} (hconn : IsConnected G)
    (α : VVecM m G) (h0 : coboundary m G α = 0) (u v : Fin G.numV) :
    α u = α v := by
  have hedge : ∀ e : Fin G.numE, α (G.endpoints e).1 = α (G.endpoints e).2 := fun e =>
    sub_eq_zero.mp (congrFun h0 e)
  have hwalk : ∀ a b : Fin G.numV, Walk G a b → α a = α b := by
    intro a b hw
    induction hw with
    | nil _ => rfl
    | @step x mid y e he _ ih =>
        have hstep : α x = α mid := by
          rcases he with he | he
          · have h1 := hedge e; rw [he] at h1; exact h1
          · have h1 := hedge e; rw [he] at h1; exact h1.symm
        exact hstep.trans ih
  exact hwalk u v (hconn u v)

/-- On a connected graph, a zero-coboundary vertex potential with `zmodWt α < G.numV` is `0`. -/
theorem eq_zero_of_coboundary_eq_zero_of_wt_lt {m : Nat} {G : TseitinGraph} (hconn : IsConnected G)
    (α : VVecM m G) (h0 : coboundary m G α = 0) (hlt : zmodWt α < G.numV) :
    α = 0 := by
  have hne : vvecSupp α ≠ Finset.univ := by
    intro huniv
    have hcard : (vvecSupp α).card = G.numV := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    exact Nat.ne_of_lt hlt hcard
  have hex : ∃ v₀ : Fin G.numV, v₀ ∉ vvecSupp α := by
    by_contra hall
    have hsub : Finset.univ ⊆ vvecSupp α := fun v _ => by
      by_contra hv; exact hall ⟨v, hv⟩
    exact hne (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
  obtain ⟨v₀, hv₀⟩ := hex
  have hα₀ : α v₀ = 0 := by
    by_contra hnz
    exact hv₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hnz⟩)
  funext v
  exact (coboundary_eq_zero_const hconn α h0 v v₀).trans hα₀

variable {m : Nat} {G : TseitinGraph} {χ : VVecM m G}

variable (χ) in
/-- **`ZMod m` small-support coset relation (`CosetRelM`):** `u` and `w` are related with phase
`a : ZMod m` when `u - w = ∂^* α` for a vertex potential `α` of Hamming weight `≤ |V| / 3` and
charge pairing `⟨α, χ⟩ = a`. Modulo the vertex equations this says `Z^u = ω^a Z^w`. -/
def CosetRelM (u w : EVecM m G) (a : ZMod m) : Prop :=
  ∃ α : VVecM m G, zmodWt α ≤ G.numV / 3 ∧ coboundary m G α = u - w ∧ chargeDot χ α = a

/-- Reflexivity of `CosetRelM` with phase `0`. -/
theorem cosetRelM_refl (u : EVecM m G) : CosetRelM χ u u 0 :=
  ⟨0, by simp, by simp, chargeDot_zero χ⟩

/-- Symmetry of `CosetRelM` negates the `ZMod m` phase. -/
theorem cosetRelM_symm {u w : EVecM m G} {a : ZMod m} (h : CosetRelM χ u w a) :
    CosetRelM χ w u (-a) := by
  obtain ⟨α, hwt, hcb, hdot⟩ := h
  refine ⟨-α, by rwa [zmodWt_neg], ?_, by rw [chargeDot_neg, hdot]⟩
  rw [coboundary_neg, hcb, neg_sub]

/-- `CosetRelM` is invariant under common translation by any edge vector `x`. -/
theorem cosetRelM_shift {u w : EVecM m G} {a : ZMod m} (x : EVecM m G) (h : CosetRelM χ u w a) :
    CosetRelM χ (x + u) (x + w) a := by
  obtain ⟨α, hwt, hcb, hdot⟩ := h
  refine ⟨α, hwt, ?_, hdot⟩
  rw [hcb]; funext e; simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- **Transitivity on low-weight vectors (`cosetRelM_trans`):** under `GrigorievHyp G E d`, if
`u ~ w` with phase `a`, `w ~ z` with phase `b`, and `wt(u), wt(z) ≤ d`, then `u ~ z` with phase
`a + b`. The combined vertex potential `α + β` has support `≤ 2|V| / 3` and coboundary `u - z` of
weight `≤ 2d < E`, so edge expansion forces `wt(α + β) ≤ |V| / 3`. -/
theorem cosetRelM_trans {E d : Nat} (hyp : GrigorievHyp G E d) {u w z : EVecM m G} {a b : ZMod m}
    (huw : CosetRelM χ u w a) (hwz : CosetRelM χ w z b) (hu : zmodWt u ≤ d) (hz : zmodWt z ≤ d) :
    CosetRelM χ u z (a + b) := by
  obtain ⟨α, hα, hcbα, hdotα⟩ := huw
  obtain ⟨β, hβ, hcbβ, hdotβ⟩ := hwz
  have hcb : coboundary m G (α + β) = u - z := by
    rw [coboundary_add, hcbα, hcbβ]
    funext e; simp only [Pi.add_apply, Pi.sub_apply]; ring
  refine ⟨α + β, ?_, hcb, by rw [chargeDot_add, hdotα, hdotβ]⟩
  have hwt_add := zmodWt_add_le α β
  by_contra hgt
  have hlo : G.numV / 3 < (vvecSupp (α + β)).card := by
    rw [card_vvecSupp]; exact Nat.lt_of_not_le hgt
  have hhi : (vvecSupp (α + β)).card ≤ 2 * G.numV / 3 := by
    rw [card_vvecSupp]; omega
  have hexp := hyp.expansion (vvecSupp (α + β)) hlo hhi
  have hle_cb := zmodWt_cutVec_supp_le_coboundary (α + β)
  rw [hcb] at hle_cb
  have hsub := zmodWt_sub_le u z
  have hd := hyp.two_d_lt
  omega

/-- **Uniqueness of `ZMod m` phase (`cosetRelM_unique`):** under `GrigorievHyp G E d`, two small
witnesses relating `u` and `w` must coincide by connectivity, so the phase is unique. -/
theorem cosetRelM_unique {E d : Nat} (hyp : GrigorievHyp G E d) {u w : EVecM m G} {a b : ZMod m}
    (h1 : CosetRelM χ u w a) (h2 : CosetRelM χ u w b) : a = b := by
  obtain ⟨α, hα, hcbα, rfl⟩ := h1
  obtain ⟨β, hβ, hcbβ, rfl⟩ := h2
  have hzero : coboundary m G (α - β) = 0 := by
    rw [coboundary_sub, hcbα, hcbβ, sub_self]
  have hlt : zmodWt (α - β) < G.numV := by
    have hsub := zmodWt_sub_le α β
    have h3 := hyp.three_le
    omega
  have hdiff0 : α - β = 0 := eq_zero_of_coboundary_eq_zero_of_wt_lt hyp.conn (α - β) hzero hlt
  have hαβ : α = β := sub_eq_zero.mp hdiff0
  rw [hαβ]

/-- Every scaled vertex boundary relates `u + s • ∂*{v}` to `u` with phase `s * χ(v)`. -/
theorem cosetRelM_vertex {E d : Nat} (hyp : GrigorievHyp G E d) (u : EVecM m G)
    (v : Fin G.numV) (s : ZMod m) :
    CosetRelM χ (u + vertexEdgeVec m G v s) u (s * χ v) := by
  refine ⟨zmodUnitVec v s, ?_, ?_, chargeDot_unitVec χ v s⟩
  · have h1 := zmodWt_unitVec_le v s
    have h3 := hyp.three_le
    omega
  · rw [coboundary_unitVec]
    funext e; simp only [Pi.sub_apply, Pi.add_apply]; ring

variable (χ) in
/-- `InClsM χ d u w`: `w` has weight `≤ d` and lies in the low-weight coset of `u`. -/
def InClsM (d : Nat) (u w : EVecM m G) : Prop := zmodWt w ≤ d ∧ ∃ a, CosetRelM χ u w a

variable (χ) in
/-- Minimum-weight canonical representative `ρ(u)` of the low-weight coset of `u`. -/
noncomputable def cosetRepM (d : Nat) (u : EVecM m G) : EVecM m G :=
  Classical.epsilon fun w => InClsM χ d u w ∧ ∀ w', InClsM χ d u w' → zmodWt w ≤ zmodWt w'

variable (χ) in
/-- Canonical `ZMod m` phase `σ(u)` relating `u` to `cosetRepM χ d u`. -/
noncomputable def cosetPhaseM (d : Nat) (u : EVecM m G) : ZMod m :=
  Classical.epsilon fun a => CosetRelM χ u (cosetRepM χ d u) a

/-- A minimum-weight coset member exists whenever `zmodWt u ≤ d`. -/
theorem exists_min_inClsM {d : Nat} {u : EVecM m G} (hu : zmodWt u ≤ d) :
    ∃ w, InClsM χ d u w ∧ ∀ w', InClsM χ d u w' → zmodWt w ≤ zmodWt w' := by
  have hex : ∃ k, ∃ w, InClsM χ d u w ∧ zmodWt w = k := ⟨_, u, ⟨hu, 0, cosetRelM_refl u⟩, rfl⟩
  obtain ⟨w, hw, hwk⟩ := Nat.find_spec hex
  refine ⟨w, hw, fun w' hw' => ?_⟩
  rw [hwk]
  exact Nat.find_min' hex ⟨w', hw', rfl⟩

/-- Specification of `cosetRepM`. -/
theorem cosetRepM_spec {d : Nat} {u : EVecM m G} (hu : zmodWt u ≤ d) :
    InClsM χ d u (cosetRepM χ d u) ∧
      ∀ w', InClsM χ d u w' → zmodWt (cosetRepM χ d u) ≤ zmodWt w' :=
  Classical.epsilon_spec (exists_min_inClsM hu)

/-- `cosetRepM χ d u` has weight at most `zmodWt u`. -/
theorem cosetRepM_wt_le {d : Nat} {u : EVecM m G} (hu : zmodWt u ≤ d) :
    zmodWt (cosetRepM χ d u) ≤ zmodWt u :=
  (cosetRepM_spec hu).2 u ⟨hu, 0, cosetRelM_refl u⟩

/-- Specification of `cosetPhaseM`: `CosetRelM χ u (cosetRepM χ d u) (cosetPhaseM χ d u)`. -/
theorem cosetPhaseM_spec {d : Nat} {u : EVecM m G} (hu : zmodWt u ≤ d) :
    CosetRelM χ u (cosetRepM χ d u) (cosetPhaseM χ d u) :=
  Classical.epsilon_spec (cosetRepM_spec hu).1.2

/-- Related low-weight vectors have identical low-weight cosets. -/
theorem inClsM_iff_of_rel {E d : Nat} (hyp : GrigorievHyp G E d) {u u' : EVecM m G} {a : ZMod m}
    (hu : zmodWt u ≤ d) (hu' : zmodWt u' ≤ d) (h : CosetRelM χ u u' a) (w : EVecM m G) :
    InClsM χ d u w ↔ InClsM χ d u' w :=
  ⟨fun ⟨hw, b, hb⟩ => ⟨hw, -a + b, cosetRelM_trans hyp (cosetRelM_symm h) hb hu' hw⟩,
    fun ⟨hw, b, hb⟩ => ⟨hw, a + b, cosetRelM_trans hyp h hb hu hw⟩⟩

/-- Related low-weight vectors have the same canonical representative. -/
theorem cosetRepM_eq_of_rel {E d : Nat} (hyp : GrigorievHyp G E d) {u u' : EVecM m G} {a : ZMod m}
    (hu : zmodWt u ≤ d) (hu' : zmodWt u' ≤ d) (h : CosetRelM χ u u' a) :
    cosetRepM χ d u = cosetRepM χ d u' := by
  have hP : (fun w => InClsM χ d u w ∧ ∀ w', InClsM χ d u w' → zmodWt w ≤ zmodWt w') =
      (fun w => InClsM χ d u' w ∧ ∀ w', InClsM χ d u' w' → zmodWt w ≤ zmodWt w') := by
    funext w
    simp only [inClsM_iff_of_rel hyp hu hu' h]
  unfold cosetRepM
  rw [hP]

/-- Phases compose additively along `CosetRelM`: if `u ~ u'` with phase `a`, then
`σ(u) = a + σ(u')`. -/
theorem cosetPhaseM_of_rel {E d : Nat} (hyp : GrigorievHyp G E d) {u u' : EVecM m G} {a : ZMod m}
    (hu : zmodWt u ≤ d) (hu' : zmodWt u' ≤ d) (h : CosetRelM χ u u' a) :
    cosetPhaseM χ d u = a + cosetPhaseM χ d u' := by
  have hrep := cosetRepM_eq_of_rel hyp hu hu' h
  have h1 : CosetRelM χ u (cosetRepM χ d u') (a + cosetPhaseM χ d u') :=
    cosetRelM_trans hyp h (cosetPhaseM_spec hu') hu (le_trans (cosetRepM_wt_le hu') hu')
  have h2 := cosetPhaseM_spec (χ := χ) hu
  rw [hrep] at h2
  exact cosetRelM_unique hyp h2 h1

/-- The canonical representative of `0` is `0`. -/
theorem cosetRepM_zero (d : Nat) : cosetRepM χ d (0 : EVecM m G) = 0 := by
  have h := cosetRepM_wt_le (χ := χ) (d := d) (u := (0 : EVecM m G)) (by simp)
  simp only [zmodWt_zero, Nat.le_zero] at h
  exact zmodWt_eq_zero_iff.mp h

/-- The canonical phase of `0` is `0`. -/
theorem cosetPhaseM_zero {E d : Nat} (hyp : GrigorievHyp G E d) :
    cosetPhaseM χ d (0 : EVecM m G) = 0 := by
  have h := cosetPhaseM_spec (χ := χ) (d := d) (u := (0 : EVecM m G)) (by simp)
  rw [cosetRepM_zero] at h
  exact cosetRelM_unique hyp h (cosetRelM_refl 0)

end CoboundaryAndCoset

/-! ## Section 3: The BGIP Coset Reduction Operator `bgipR` on `ZModGroupAlg K m G.numE` -/

section BGIPOperator

variable (K : Type) [Field K] {m : Nat} [NeZero m] {G : TseitinGraph}
variable (χ : VVecM m G) (ω : K) (d : Nat)

/-- Action of the BGIP coset operator on a basis element `Z^u`: `ω^{σ(u)} • Z^{ρ(u)}` when
`zmodWt u ≤ d`, and `0` otherwise. -/
noncomputable def bgipImage (u : EVecM m G) : ZModGroupAlg K m G.numE :=
  if zmodWt u ≤ d then rootPow ω (cosetPhaseM χ d u) • basis (cosetRepM χ d u) else 0

variable (G) in
/-- **BGIP coset reduction operator (`bgipR`):** `K`-linear map on `ZModGroupAlg K m G.numE`
sending each low-weight character `Z^u` to `ω^{σ(u)} • Z^{ρ(u)}` and truncating weights `> d`. -/
noncomputable def bgipR : ZModGroupAlg K m G.numE →ₗ[K] ZModGroupAlg K m G.numE where
  toFun g := ∑ u : EVecM m G, g.coeff u • bgipImage K χ ω d u
  map_add' g h := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by rw [coeff_add, add_smul]
  map_smul' c g := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [coeff_smul, smul_smul]

variable {K χ ω d}

/-- `bgipR` on a basis vector `Z^u` is `bgipImage K χ ω d u`. -/
theorem bgipR_basis (u : EVecM m G) :
    bgipR K G χ ω d (basis u) = bgipImage K χ ω d u := by
  change (∑ w : EVecM m G, (basis u : ZModGroupAlg K m G.numE).coeff w • bgipImage K χ ω d w) = _
  rw [Finset.sum_eq_single u]
  · simp
  · intro w _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ u) h

/-- `bgipR` fixes `1 = Z^0`. -/
theorem bgipR_one {E : Nat} (hyp : GrigorievHyp G E d) :
    bgipR K G χ ω d 1 = 1 := by
  rw [← basis_zero, bgipR_basis]
  dsimp only [bgipImage]
  simp only [zmodWt_zero, Nat.zero_le, ↓reduceIte, cosetRepM_zero, cosetPhaseM_zero hyp,
    rootPow_zero, one_smul, basis_zero]

/-- `bgipR` respects `CosetRelM` with phase multiplication: if `u ~ u'` with phase `a` and both
have weight `≤ d`, then `bgipR (Z^u) = ω^a • bgipR (Z^{u'})`. -/
theorem bgipR_basis_of_rel {E : Nat} (hyp : GrigorievHyp G E d) (hω : ω ^ m = 1)
    {u u' : EVecM m G} {a : ZMod m} (hu : zmodWt u ≤ d) (hu' : zmodWt u' ≤ d)
    (h : CosetRelM χ u u' a) :
    bgipR K G χ ω d (basis u) = rootPow ω a • bgipR K G χ ω d (basis u') := by
  rw [bgipR_basis, bgipR_basis]
  dsimp only [bgipImage]
  simp only [hu, hu', ↓reduceIte]
  rw [cosetRepM_eq_of_rel hyp hu hu' h, cosetPhaseM_of_rel hyp hu hu' h,
    rootPow_add hω, smul_smul]

/-- **Single-edge multiplication closure (`bgipR_mul_unit_eq`):** for any element `g` of support
weight `≤ D` with `D + 1 ≤ d`, `bgipR (Z^{s • e} * g) = bgipR (Z^{s • e} * bgipR g)`. -/
theorem bgipR_mul_unit_eq {E D : Nat} (hyp : GrigorievHyp G E d) (hω : ω ^ m = 1)
    (e : Fin G.numE) (s : ZMod m) (hD : D + 1 ≤ d) (g : ZModGroupAlg K m G.numE)
    (hg : algSupportWtLe D g) :
    bgipR K G χ ω d (basis (zmodUnitVec e s) * g) =
      bgipR K G χ ω d (basis (zmodUnitVec e s) * bgipR K G χ ω d g) := by
  conv_lhs => rw [as_sum_basis g]
  conv_rhs => arg 2; arg 2; rw [as_sum_basis g]
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hcu : g.coeff u = 0
  · simp [hcu]
  · have huD : zmodWt u ≤ D := hg u hcu
    have hud : zmodWt u ≤ d := by omega
    let r := cosetRepM χ d u
    let a := cosetPhaseM χ d u
    have hrD : zmodWt r ≤ D := le_trans (cosetRepM_wt_le hud) huD
    have h1 : zmodWt (zmodUnitVec e s + u) ≤ d :=
      le_trans (zmodWt_add_le _ _) (by have := zmodWt_unitVec_le e s; omega)
    have h2 : zmodWt (zmodUnitVec e s + r) ≤ d :=
      le_trans (zmodWt_add_le _ _) (by have := zmodWt_unitVec_le e s; omega)
    have hrel : CosetRelM χ (zmodUnitVec e s + u) (zmodUnitVec e s + r) a :=
      cosetRelM_shift (zmodUnitVec e s) (cosetPhaseM_spec hud)
    rw [mul_smul_comm_alg, map_smul, map_smul, mul_smul_comm_alg, map_smul,
      basis_mul_basis, bgipR_basis_of_rel hyp hω h1 h2 hrel, bgipR_basis u]
    dsimp only [bgipImage]
    simp only [hud, ↓reduceIte]
    rw [mul_smul_comm_alg, basis_mul_basis, map_smul]

/-- Kernel invariance of `bgipR` under single-edge character multiplication below weight `d`. -/
theorem bgipR_mul_unit_of_zero {E D : Nat} (hyp : GrigorievHyp G E d) (hω : ω ^ m = 1)
    (e : Fin G.numE) (s : ZMod m) (hD : D + 1 ≤ d) (g : ZModGroupAlg K m G.numE)
    (hg : algSupportWtLe D g) (hR : bgipR K G χ ω d g = 0) :
    bgipR K G χ ω d (basis (zmodUnitVec e s) * g) = 0 := by
  rw [bgipR_mul_unit_eq hyp hω e s hD g hg, hR, mul_zero, map_zero]

/-- Kernel invariance of `bgipR` under multiplication by any Fourier idempotent `modQIdemp ω e t`
below weight `d`. -/
theorem bgipR_mul_idemp_of_zero {E D : Nat} (hyp : GrigorievHyp G E d) (hω : ω ^ m = 1)
    (e : Fin G.numE) (t : ZMod m) (hD : D + 1 ≤ d) (g : ZModGroupAlg K m G.numE)
    (hg : algSupportWtLe D g) (hR : bgipR K G χ ω d g = 0) :
    bgipR K G χ ω d (modQIdemp ω e t * g) = 0 := by
  dsimp only [modQIdemp]
  rw [smul_mul_assoc_alg, map_smul, Finset.sum_mul, map_sum]
  have hzero : (∑ s : ZMod m, bgipR K G χ ω d
      ((rootPow ω (-(s * t)) • basis (zmodUnitVec e s)) * g)) = 0 :=
    Finset.sum_eq_zero fun s _ => by
      rw [smul_mul_assoc_alg, map_smul, bgipR_mul_unit_of_zero hyp hω e s hD g hg hR, smul_zero]
  rw [hzero, smul_zero]

/-- `1 ≠ 0` in `ZModGroupAlg K m n`. -/
theorem zmodGroupAlg_one_ne_zero {n : Nat} : (1 : ZModGroupAlg K m n) ≠ 0 := by
  intro h
  have hc := congrArg (fun x : ZModGroupAlg K m n => x.coeff 0) h
  simp at hc

/-- Binomial evaluation homomorphism `MvPolynomial (Fin G.numE) K →+* ZModGroupAlg K m G.numE`
sending `Y_e ↦ Z^{e}`. -/
noncomputable def binomEval (K : Type) [Field K] (m : Nat) [NeZero m] (G : TseitinGraph) :
    MvPolynomial (Fin G.numE) K →+* ZModGroupAlg K m G.numE :=
  MvPolynomial.eval₂Hom (ofScalar K m G.numE) (fun e => basis (zmodUnitVec e 1))

/-- `basis (zmodUnitVec e 1) ^ k = basis (zmodUnitVec e (k : ZMod m))`. -/
theorem basis_unitVec_one_pow {n : Nat} (e : Fin n) :
    ∀ k : Nat, (basis (zmodUnitVec e (1 : ZMod m)) : ZModGroupAlg K m n) ^ k =
      basis (zmodUnitVec e (k : ZMod m))
  | 0 => by
      have hz : zmodUnitVec e (0 : ZMod m) = 0 := by funext j; dsimp [zmodUnitVec]; split_ifs <;> rfl
      simp [hz]
  | k + 1 => by
      rw [pow_succ, basis_unitVec_one_pow e k, basis_mul_basis, Nat.cast_succ]
      congr 1; funext j; dsimp [zmodUnitVec, Pi.add_apply]; split_ifs <;> simp

/-- `binomEval` kills every edge binomial `Y_e^m - 1`. -/
theorem binomEval_edge (e : Fin G.numE) :
    binomEval K m G (binomEdgePoly K m G e) = 0 := by
  simp only [binomEval, binomEdgePoly, map_sub, map_pow, MvPolynomial.eval₂Hom_X', map_one,
    basis_unitVec_one_pow, ZMod.natCast_self]
  have hz : zmodUnitVec e (0 : ZMod m) = 0 := by funext j; dsimp [zmodUnitVec]; split_ifs <;> rfl
  rw [hz, basis_zero, sub_self]

/-- `binomEval` sends `binomVertexPoly K m G χ ω v` to
`basis (vertexEdgeVec m G v 1) - rootPow ω (χ v) • 1`. -/
theorem binomEval_vertex (v : Fin G.numV) :
    binomEval K m G (binomVertexPoly K m G χ ω v) =
      basis (vertexEdgeVec m G v 1) - rootPow ω (χ v) • 1 := by
  have hprod : ∀ es : List (Fin G.numE), es.Nodup →
      ((es.map fun e => (basis (zmodUnitVec e (edgeSign m G v e)) : ZModGroupAlg K m G.numE))).prod =
        basis (fun e => if e ∈ es then edgeSign m G v e else 0) := by
    intro es; induction es with
    | nil =>
        intro _
        simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte]
        exact basis_zero.symm
    | cons e rest ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, ih hnd.2, basis_mul_basis]
        congr 1; funext e'
        dsimp only [zmodUnitVec, Pi.add_apply]
        by_cases he : e' = e
        · subst he; simp [hnd.1]
        · simp [he]
  have hvec : (fun e : Fin G.numE => if e ∈ incEdges G v then edgeSign m G v e else 0) =
      vertexEdgeVec m G v 1 := by
    funext e; dsimp only [vertexEdgeVec]; rw [one_mul]
    by_cases hm : e ∈ incEdges G v
    · simp [hm]
    · simp [hm, edgeSign_eq_zero_of_not_mem m G hm]
  simp only [binomEval, binomVertexPoly, map_sub, map_list_prod, List.map_map,
    MvPolynomial.eval₂Hom_C]
  have hmap : ((incEdges G v).map (fun e => (MvPolynomial.eval₂Hom (ofScalar K m G.numE)
        (fun e' => basis (zmodUnitVec e' 1))) (MvPolynomial.X e ^ (edgeSign m G v e).val))) =
      (incEdges G v).map (fun e => basis (zmodUnitVec e (edgeSign m G v e))) := by
    apply List.map_congr_left
    intro e _
    rw [map_pow, MvPolynomial.eval₂Hom_X', basis_unitVec_one_pow, ZMod.natCast_zmod_val]
  rw [show ((incEdges G v).map (MvPolynomial.eval₂Hom (ofScalar K m G.numE)
        (fun e => basis (zmodUnitVec e 1)) ∘
        fun e => MvPolynomial.X e ^ (edgeSign m G v e).val)) =
      (incEdges G v).map (fun e => (MvPolynomial.eval₂Hom (ofScalar K m G.numE)
        (fun e' => basis (zmodUnitVec e' 1))) (MvPolynomial.X e ^ (edgeSign m G v e).val)) from rfl,
    hmap, hprod _ (incEdges_nodup G v), hvec]
  rfl

/-- Weight of `vertexEdgeVec m G v s` is at most `(incEdges G v).length`. -/
theorem zmodWt_vertexEdgeVec_le (v : Fin G.numV) (s : ZMod m) :
    zmodWt (vertexEdgeVec m G v s) ≤ (incEdges G v).length := by
  dsimp only [zmodWt]
  have hsub : (Finset.univ.filter fun e => vertexEdgeVec m G v s e ≠ 0) ⊆ (incEdges G v).toFinset := by
    intro e he
    have hnz := (Finset.mem_filter.mp he).2
    rw [List.mem_toFinset]
    by_contra hnot
    exact hnz (by simp [vertexEdgeVec, edgeSign_eq_zero_of_not_mem m G hnot])
  exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)

/-- `bgipR` annihilates every vertex binomial `binomVertexPoly K m G χ ω v` whenever `deg(v) ≤ d`. -/
theorem bgipR_binomVertex {E : Nat} (hyp : GrigorievHyp G E d) (hω : ω ^ m = 1)
    (v : Fin G.numV) (hv : (incEdges G v).length ≤ d) :
    bgipR K G χ ω d (binomEval K m G (binomVertexPoly K m G χ ω v)) = 0 := by
  rw [binomEval_vertex, map_sub, map_smul, bgipR_one hyp]
  have hwt : zmodWt (vertexEdgeVec m G v 1) ≤ d := le_trans (zmodWt_vertexEdgeVec_le v 1) hv
  have hrel : CosetRelM χ (vertexEdgeVec m G v 1) 0 (χ v) := by
    have h := cosetRelM_vertex (χ := χ) hyp 0 v 1
    rwa [zero_add, one_mul] at h
  rw [bgipR_basis_of_rel hyp hω hwt (by simp) hrel, basis_zero, bgipR_one hyp, sub_self]

/-- Boolean-to-group-algebra generator for `modMTseitinCNF m G χ`: maps variable
`w : Fin ((m - 1) * G.numE)` to the Fourier idempotent
`modQIdemp ω (modMEdgeOf m G hm w) (modMValOf m G w)`. -/
noncomputable def bgipCNFGen {F : Type} [Field F] {K : Type} [Field K] {m : Nat} [NeZero m]
    (hm : 2 ≤ m) (G : TseitinGraph) (ω : K) (w : Fin ((m - 1) * G.numE)) :
    ZModGroupAlg K m G.numE :=
  modQIdemp ω (modMEdgeOf m G hm w) (modMValOf m G w)

/-- Evaluation homomorphism `MvPolynomial (Fin ((m - 1) * G.numE)) F →+* ZModGroupAlg K m G.numE`
via `ι : F →+* K` and the Fourier idempotent generators `bgipCNFGen`. -/
noncomputable def bgipCNFEval {F : Type} [Field F] {K : Type} [Field K] (ι : F →+* K)
    {m : Nat} [NeZero m] (hm : 2 ≤ m) (G : TseitinGraph) (ω : K) :
    MvPolynomial (Fin ((m - 1) * G.numE)) F →+* ZModGroupAlg K m G.numE :=
  MvPolynomial.eval₂Hom ((ofScalar K m G.numE).comp ι) (bgipCNFGen (F := F) hm G ω)

/-- `bgipCNFGen` at `modMEdgeVar m G e k` is `modQIdemp ω e (k + 1)`. -/
theorem bgipCNFGen_edgeVar {F : Type} [Field F] {K : Type} [Field K] {m : Nat} [NeZero m]
    (hm : 2 ≤ m) (G : TseitinGraph) (ω : K) (e : Fin G.numE) (k : Fin (m - 1)) :
    bgipCNFGen (F := F) hm G ω (modMEdgeVar m G e k) =
      modQIdemp ω e ((k.val + 1 : Nat) : ZMod m) := by
  dsimp only [bgipCNFGen]
  rw [modMEdgeOf_modMEdgeVar, modMValOf_modMEdgeVar]

/-- `bgipCNFEval` kills every Boolean axiom `X w ^ 2 - X w`. -/
theorem bgipCNFEval_boolAxiom {F : Type} [Field F] {K : Type} [Field K] (ι : F →+* K)
    {m : Nat} [NeZero m] (hm : 2 ≤ m) (G : TseitinGraph) {ω : K} (hω : IsPrimitiveRoot ω m)
    (hmK : (m : K) ≠ 0) (w : Fin ((m - 1) * G.numE)) :
    bgipCNFEval ι hm G ω (MvPolynomial.X w ^ 2 - MvPolynomial.X w) = 0 := by
  dsimp only [bgipCNFEval]
  rw [map_sub, map_pow, MvPolynomial.eval₂Hom_X', sq]
  simp only [bgipCNFGen, modMIdemp_mul hω hmK, ↓reduceIte, sub_self]

/-- `bgipCNFEval` sends `clausePoly F (forbidModMStateLits m G e t)` to `modQIdemp ω e t`. -/
theorem bgipCNFEval_forbidState {F : Type} [Field F] {K : Type} [Field K] (ι : F →+* K)
    {m : Nat} [NeZero m] (hm : 2 ≤ m) (G : TseitinGraph) {ω : K} (hω : IsPrimitiveRoot ω m)
    (hmK : (m : K) ≠ 0) (e : Fin G.numE) (t : ZMod m) :
    bgipCNFEval ι hm G ω (clausePoly F (forbidModMStateLits m G e t)) = modQIdemp ω e t := by
  dsimp only [forbidModMStateLits]
  split_ifs with ht
  · subst ht
    have hlist : ∀ ks : List (Fin (m - 1)), ks.Nodup →
        bgipCNFEval ι hm G ω (clausePoly F (ks.map fun k => ⟨modMEdgeVar m G e k, true⟩)) =
          ∏ k ∈ ks.toFinset, (1 - modQIdemp ω e ((k.val + 1 : Nat) : ZMod m)) := by
      intro ks hnd; induction ks with
      | nil => simp [clausePoly]
      | cons k rest ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, clausePoly, List.prod_cons, map_mul, litPoly, ↓reduceIte,
            map_sub, map_one, bgipCNFEval, MvPolynomial.eval₂Hom_X', bgipCNFGen_edgeVar]
          rw [List.toFinset_cons, Finset.prod_insert (by simp [hnd.1])]
          congr 1; exact ih hnd.2
    rw [hlist _ (List.nodup_finRange _)]
    have huniv : (List.finRange (m - 1)).toFinset = Finset.univ := by ext k; simp [List.mem_finRange]
    rw [huniv]
    let nzSet : Finset (ZMod m) := Finset.univ.erase 0
    have heq_prod : (∏ k : Fin (m - 1), (1 - modQIdemp ω e ((k.val + 1 : Nat) : ZMod m))) =
        ∏ a ∈ nzSet, (1 - modQIdemp ω e a) := by
      refine Finset.prod_bij (fun k _ => ((k.val + 1 : Nat) : ZMod m)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0; have hdvd := (ZMod.natCast_eq_zero_iff (k.val + 1) m).mp h0
        have := Nat.le_of_dvd (Nat.succ_pos _) hdvd; omega
      · intro k₁ _ k₂ _ heq
        have hv1 : ((k₁.val + 1 : Nat) : ZMod m).val = k₁.val + 1 := ZMod.val_natCast_of_lt (by omega)
        have hv2 : ((k₂.val + 1 : Nat) : ZMod m).val = k₂.val + 1 := ZMod.val_natCast_of_lt (by omega)
        have := congrArg ZMod.val heq; rw [hv1, hv2] at this; exact Fin.ext (by omega)
      · intro a ha
        have ha_nz : a ≠ 0 := (Finset.mem_erase.mp ha).1
        have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha_nz ((ZMod.val_eq_zero a).mp h0))
        have ha_lt : a.val < m := ZMod.val_lt a
        refine ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        have : a.val - 1 + 1 = a.val := by omega
        rw [this, ZMod.natCast_zmod_val]
    rw [heq_prod, prod_one_sub_modMIdemp hω hmK e nzSet]
    have hsdiff : (Finset.univ : Finset (ZMod m)) \ nzSet = {0} := by ext a; simp [nzSet]
    rw [hsdiff, Finset.sum_singleton]
  · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      litPoly, Bool.false_eq_true, ↓reduceIte, bgipCNFEval, MvPolynomial.eval₂Hom_X',
      bgipCNFGen_edgeVar]
    have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => ht ((ZMod.val_eq_zero t).mp h0))
    have : t.val - 1 + 1 = t.val := by omega
    rw [this, ZMod.natCast_zmod_val]

/-- **`bgipR` annihilates every clause of `modMTseitinCNF m G χ` (`bgipR_modMTseitinCNF_clause`):**
under `GrigorievHyp G E d` and `∀ v, (incEdges G v).length ≤ d`, `bgipR` maps the Fourier-idempotent
evaluation of every exclusion clause and every vertex clause of `modMTseitinCNF m G χ` to `0`. -/
theorem bgipR_modMTseitinCNF_clause {F : Type} [Field F] {K : Type} [Field K] (ι : F →+* K)
    {m : Nat} [NeZero m] (hm : 2 ≤ m) {G : TseitinGraph} {χ : VVecM m G} {E d : Nat}
    {ω : K} (hω : IsPrimitiveRoot ω m) (hmK : (m : K) ≠ 0) (hyp : GrigorievHyp G E d)
    (hΔ : ∀ v, (incEdges G v).length ≤ d) {c : Clause ((m - 1) * G.numE)}
    (hc : c ∈ modMTseitinCNF m G χ) :
    bgipR K G χ ω d (bgipCNFEval ι hm G ω (clausePoly F c)) = 0 := by
  dsimp only [modMTseitinCNF] at hc
  rcases List.mem_append.mp hc with hex | hvtx
  · obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hex
    dsimp only [modMEdgeExclClauses] at he
    obtain ⟨k₁, _, hk1⟩ := List.mem_flatMap.mp he
    obtain ⟨k₂, _, hk2⟩ := List.mem_filterMap.mp hk1
    by_cases hlt : k₁.val < k₂.val
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hk2; subst hk2
      have hne : ((k₁.val + 1 : Nat) : ZMod m) ≠ ((k₂.val + 1 : Nat) : ZMod m) := by
        intro heq
        have hv1 : ((k₁.val + 1 : Nat) : ZMod m).val = k₁.val + 1 := ZMod.val_natCast_of_lt (by omega)
        have hv2 : ((k₂.val + 1 : Nat) : ZMod m).val = k₂.val + 1 := ZMod.val_natCast_of_lt (by omega)
        have := congrArg ZMod.val heq; rw [hv1, hv2] at this; omega
      have h0 : bgipCNFEval ι hm G ω
          (clausePoly F [⟨modMEdgeVar m G e k₁, false⟩, ⟨modMEdgeVar m G e k₂, false⟩]) = 0 := by
        simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, bgipCNFEval, MvPolynomial.eval₂Hom_X',
          bgipCNFGen_edgeVar, modMIdemp_mul hω hmK, hne, ↓reduceIte]
      rw [h0, map_zero]
    · simp [hlt] at hk2
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hvtx
    dsimp only [modMVertexClauses] at hv
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hτ_mem, hτ_ne⟩ := List.mem_filter.mp hτ
    have hτ_len := (mem_allZModMTuples_iff m _ τ).mp hτ_mem
    have hτ_sum_ne : orientedTupleSum m G v (incEdges G v) τ ≠ χ v := of_decide_eq_true hτ_ne
    let g := bgipCNFEval ι hm G ω (clausePoly F (forbidModMTupleClause m G (incEdges G v) τ))
    -- Show `g` is supported exclusively on coordinates in `incEdges G v` and is an eigenvector of
    -- `basis (vertexEdgeVec m G v 1)` with eigenvalue `ω^{orientedTupleSum τ}`:
    have hg_props : ∀ (es : List (Fin G.numE)) (ts : List (ZMod m)),
        es.Nodup → ts.length = es.length →
        (∀ u : EVecM m G, (bgipCNFEval ι hm G ω (clausePoly F (forbidModMTupleClause m G es ts))).coeff u ≠ 0 →
          ∀ e, u e ≠ 0 → e ∈ es) ∧
        basis (fun e => if e ∈ es then edgeSign m G v e else 0) *
          bgipCNFEval ι hm G ω (clausePoly F (forbidModMTupleClause m G es ts)) =
          rootPow ω (orientedTupleSum m G v es ts) •
            bgipCNFEval ι hm G ω (clausePoly F (forbidModMTupleClause m G es ts)) := by
      intro es; induction es with
      | nil =>
          intro ts _ hlen; cases ts with
          | nil =>
              refine ⟨fun u hu e he => ?_, ?_⟩
              · simp only [forbidModMTupleClause, clausePoly, List.map_nil, List.prod_nil, map_one,
                  ZModGroupAlg.coeff_one] at hu
                have hu0 : u = 0 := by by_contra h; simp [h] at hu
                subst hu0; exact absurd rfl he
              · have hz : (fun _ : Fin G.numE => (0 : ZMod m)) = 0 := rfl
                simp [forbidModMTupleClause, clausePoly, orientedTupleSum, hz, basis_zero,
                  rootPow_zero]
          | cons _ _ => simp at hlen
      | cons e rest ih =>
          intro ts hnd hlen; cases ts with
          | nil => simp at hlen
          | cons t ts' =>
              rw [List.nodup_cons] at hnd
              obtain ⟨ihs, ihe⟩ := ih ts' hnd.2 (by simpa using hlen)
              have hΦ_cons : bgipCNFEval ι hm G ω
                  (clausePoly F (forbidModMTupleClause m G (e :: rest) (t :: ts'))) =
                  modQIdemp ω e t *
                    bgipCNFEval ι hm G ω (clausePoly F (forbidModMTupleClause m G rest ts')) := by
                simp only [forbidModMTupleClause, clausePoly, List.map_append, List.prod_append,
                  map_mul]
                exact congrArg (· * _) (bgipCNFEval_forbidState ι hm G hω hmK e t)
              rw [hΦ_cons]
              refine ⟨fun u hu e' he' => ?_, ?_⟩
              · rw [coeff_mul] at hu
                have hex : ∃ x : EVecM m G, (modQIdemp ω e t).coeff x *
                    (bgipCNFEval ι hm G ω (clausePoly F (forbidModMTupleClause m G rest ts'))).coeff
                      (u - x) ≠ 0 := by
                  by_contra hall
                  have h0 : ∀ x : EVecM m G, (modQIdemp ω e t).coeff x *
                      (bgipCNFEval ι hm G ω (clausePoly F (forbidModMTupleClause m G rest ts'))).coeff
                        (u - x) = 0 := fun x => by by_contra hx; exact hall ⟨x, hx⟩
                  exact hu (Finset.sum_eq_zero fun x _ => h0 x)
                obtain ⟨x, hx⟩ := hex
                have hx1 : (modQIdemp ω e t).coeff x ≠ 0 := left_ne_zero_of_mul hx
                have hx2 : (bgipCNFEval ι hm G ω
                    (clausePoly F (forbidModMTupleClause m G rest ts'))).coeff (u - x) ≠ 0 :=
                  right_ne_zero_of_mul hx
                by_cases he'e : e' = e
                · subst he'e; exact List.mem_cons_self
                · right
                  have hxe' : x e' = 0 := by
                    have hx_supp : ∀ y : EVecM m G, (modQIdemp ω e t).coeff y ≠ 0 →
                        ∀ j, j ≠ e → y j = 0 := by
                      intro y hy j hje
                      dsimp only [modQIdemp] at hy
                      rw [coeff_smul, coeff_sum] at hy
                      have hne0 : (∑ s : ZMod m, (rootPow ω (-(s * t)) •
                          (basis (zmodUnitVec e s) : ZModGroupAlg K m G.numE)).coeff y) ≠ 0 :=
                        right_ne_zero_of_mul hy
                      have hex_s : ∃ s : ZMod m, (rootPow ω (-(s * t)) •
                          (basis (zmodUnitVec e s) : ZModGroupAlg K m G.numE)).coeff y ≠ 0 := by
                        by_contra hnone
                        exact hne0 (Finset.sum_eq_zero fun s _ => by
                          by_contra hs; exact hnone ⟨s, hs⟩)
                      obtain ⟨s, hs⟩ := hex_s
                      rw [coeff_smul, coeff_basis] at hs
                      have hy_eq : y = zmodUnitVec e s := by
                        by_contra hny; simp [hny] at hs
                      rw [hy_eq]; simp [zmodUnitVec, hje]
                    exact hx_supp x hx1 e' he'e
                  have hsub_ne : (u - x) e' ≠ 0 := by
                    simp only [Pi.sub_apply, hxe', sub_zero]; exact he'
                  exact ihs (u - x) hx2 e' hsub_ne
              · have hvec : (fun x : Fin G.numE => if x ∈ e :: rest then edgeSign m G v x else 0) =
                    zmodUnitVec e (edgeSign m G v e) +
                      (fun x : Fin G.numE => if x ∈ rest then edgeSign m G v x else 0) := by
                  funext x; dsimp only [zmodUnitVec, Pi.add_apply]
                  by_cases hxe : x = e
                  · subst hxe; simp [hnd.1]
                  · simp [hxe]
                rw [hvec, ← basis_mul_basis, orientedTupleSum, rootPow_add hω.pow_eq_one]
                calc (basis (zmodUnitVec e (edgeSign m G v e)) *
                        basis (fun x => if x ∈ rest then edgeSign m G v x else 0)) *
                      (modQIdemp ω e t *
                        bgipCNFEval ι hm G ω (clausePoly F (forbidModMTupleClause m G rest ts')))
                    = (basis (zmodUnitVec e (edgeSign m G v e)) * modQIdemp ω e t) *
                      (basis (fun x => if x ∈ rest then edgeSign m G v x else 0) *
                        bgipCNFEval ι hm G ω (clausePoly F (forbidModMTupleClause m G rest ts'))) := by
                      ring
                  _ = (rootPow ω (edgeSign m G v e * t) • modQIdemp ω e t) *
                      (rootPow ω (orientedTupleSum m G v rest ts') •
                        bgipCNFEval ι hm G ω (clausePoly F (forbidModMTupleClause m G rest ts'))) := by
                      rw [basis_unitVec_mul_modQIdemp hω.pow_eq_one, ihe]
                  _ = (rootPow ω (edgeSign m G v e * t) *
                        rootPow ω (orientedTupleSum m G v rest ts')) •
                      (modQIdemp ω e t *
                        bgipCNFEval ι hm G ω (clausePoly F (forbidModMTupleClause m G rest ts'))) := by
                      rw [smul_mul_assoc_alg, mul_smul_comm_alg, smul_smul]
    obtain ⟨hg_supp, hg_eig⟩ := hg_props (incEdges G v) τ (incEdges_nodup G v) hτ_len
    have hvec_v : (fun e : Fin G.numE => if e ∈ incEdges G v then edgeSign m G v e else 0) =
        vertexEdgeVec m G v 1 := by
      funext e; dsimp only [vertexEdgeVec]; rw [one_mul]
      by_cases hm' : e ∈ incEdges G v
      · simp [hm']
      · simp [hm', edgeSign_eq_zero_of_not_mem m G hm']
    rw [hvec_v] at hg_eig
    -- Every `u` in the support of `g` is supported in `incEdges G v`, so BOTH `u` and
    -- `vertexEdgeVec m G v 1 + u` have weight `≤ (incEdges G v).length ≤ d`!
    have hshift : bgipR K G χ ω d (basis (vertexEdgeVec m G v 1) * g) =
        rootPow ω (χ v) • bgipR K G χ ω d g := by
      conv_lhs => arg 2; arg 2; rw [as_sum_basis g]
      conv_rhs => arg 2; arg 2; rw [as_sum_basis g]
      rw [Finset.mul_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hcu : g.coeff u = 0
      · simp [hcu]
      · have hu_in : ∀ e, u e ≠ 0 → e ∈ incEdges G v := hg_supp u hcu
        have hu_wt : zmodWt u ≤ d := by
          have hsub : (Finset.univ.filter fun e => u e ≠ 0) ⊆ (incEdges G v).toFinset := fun e he =>
            List.mem_toFinset.mpr (hu_in e (Finset.mem_filter.mp he).2)
          exact le_trans (le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)) (hΔ v)
        have huv_wt : zmodWt (u + vertexEdgeVec m G v 1) ≤ d := by
          have hsub : (Finset.univ.filter fun e => (u + vertexEdgeVec m G v 1) e ≠ 0) ⊆
              (incEdges G v).toFinset := by
            intro e he
            have hnz := (Finset.mem_filter.mp he).2
            rw [List.mem_toFinset]
            by_contra hnot
            have hu0 : u e = 0 := by by_contra h; exact hnot (hu_in e h)
            have hv0 : vertexEdgeVec m G v 1 e = 0 := by
              simp [vertexEdgeVec, edgeSign_eq_zero_of_not_mem m G hnot]
            exact hnz (by simp [hu0, hv0])
          exact le_trans (le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)) (hΔ v)
        have hrel : CosetRelM χ (u + vertexEdgeVec m G v 1) u (χ v) := by
          simpa only [one_mul] using cosetRelM_vertex (χ := χ) hyp u v 1
        rw [mul_smul_comm_alg, basis_mul_basis, add_comm (vertexEdgeVec m G v 1) u,
          map_smul, map_smul, bgipR_basis_of_rel hyp hω.pow_eq_one huv_wt hu_wt hrel, smul_comm]
    change bgipR K G χ ω d g = 0
    rw [hg_eig, map_smul] at hshift
    have hdiff : (rootPow ω (orientedTupleSum m G v (incEdges G v) τ) - rootPow ω (χ v)) •
        bgipR K G χ ω d g = 0 := by
      rw [sub_smul, hshift, sub_self]
    have hne_root : rootPow ω (orientedTupleSum m G v (incEdges G v) τ) ≠ rootPow ω (χ v) :=
      fun heq => hτ_sum_ne ((rootPow_inj_of_isPrimitiveRoot hω).mp heq)
    exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne_root)

end BGIPOperator

/-! ## Section 4: Generic `ZMod m` Degree-Annihilator Engine & Uniform `MOD_m` Degree Lower Bounds -/

section DegreeLowerBoundEngine

/-- A **BGIP degree-`d` annihilator** for an `F`-polynomial system into `ZModGroupAlg K m e`:
a field embedding `ι : F →+* K`, weight-`≤ 1` generators `gen : Fin n → ZModGroupAlg K m e`, and
a `K`-linear operator `R` fixing `1 ≠ 0`, stable under generator multiplication below degree `d`,
and annihilating the image of every axiom of degree `≤ d`. -/
structure BGIPDegreeAnnihilator (F K : Type) [Field F] [Field K] (m n e d : Nat) [NeZero m]
    (axioms : List (MvPolynomial (Fin n) F)) where
  -- Coefficient embedding `F →+* K`.
  ι : F →+* K
  -- Variable generator images of support weight `≤ 1`.
  gen : Fin n → ZModGroupAlg K m e
  -- `K`-linear reduction operator on `ZModGroupAlg K m e`.
  R : ZModGroupAlg K m e →ₗ[K] ZModGroupAlg K m e
  -- Every generator has support weight at most `1`.
  gen_wt : ∀ i, algSupportWtLe 1 (gen i)
  -- `R(1) ≠ 0`.
  R_one : R 1 ≠ 0
  -- Kernel invariance under generator multiplication below weight `d`.
  step : ∀ (i : Fin n) (D : Nat) (g : ZModGroupAlg K m e), D + 1 ≤ d → algSupportWtLe D g →
    R g = 0 → R (gen i * g) = 0
  -- Every axiom of degree `≤ d` lies in the kernel of `R ∘ eval`.
  ax : ∀ f ∈ axioms, polyDeg f ≤ d →
    R (MvPolynomial.eval₂Hom ((ofScalar K m e).comp ι) gen f) = 0

namespace BGIPDegreeAnnihilator

variable {F K : Type} [Field F] [Field K] {m n e d : Nat} [NeZero m]
variable {axioms : List (MvPolynomial (Fin n) F)} (A : BGIPDegreeAnnihilator F K m n e d axioms)

/-- Evaluation ring homomorphism `MvPolynomial (Fin n) F →+* ZModGroupAlg K m e`. -/
noncomputable def eval : MvPolynomial (Fin n) F →+* ZModGroupAlg K m e :=
  MvPolynomial.eval₂Hom ((ofScalar K m e).comp A.ι) A.gen

private theorem algSupportWtLe_ofScalar (c : K) :
    algSupportWtLe 0 (ofScalar K m e c) := by
  intro u hu
  dsimp only [ofScalar, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hu
  rw [coeff_smul, ZModGroupAlg.coeff_one] at hu
  by_cases hu0 : u = 0
  · subst hu0; simp
  · simp [hu0] at hu

private theorem eval_monomial_wt (μ : Fin n →₀ Nat) (c : F) :
    algSupportWtLe (μ.sum fun _ k => k) (A.eval (MvPolynomial.monomial μ c)) := by
  have hmono : MvPolynomial.monomial μ c =
      MvPolynomial.C c * ∏ i ∈ μ.support, MvPolynomial.X i ^ μ i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [hmono, map_mul, map_prod]
  have hC : algSupportWtLe 0 (A.eval (MvPolynomial.C c)) := by
    simp only [eval, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    exact algSupportWtLe_ofScalar (m := m) (e := e) (A.ι c)
  have hprod : ∀ S : Finset (Fin n),
      algSupportWtLe (∑ i ∈ S, μ i) (∏ i ∈ S, A.eval (MvPolynomial.X i ^ μ i)) := by
    intro S; induction S using Finset.induction with
    | empty => simp [algSupportWtLe_one]
    | @insert i S' hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        have hpow : ∀ k : Nat, algSupportWtLe k (A.eval (MvPolynomial.X i ^ k)) := by
          intro k; induction k with
          | zero => simp [algSupportWtLe_one]
          | succ k ihk =>
              rw [pow_succ, map_mul]
              have hX : algSupportWtLe 1 (A.eval (MvPolynomial.X i)) := by
                simpa [eval] using A.gen_wt i
              exact algSupportWtLe_mul ihk hX
        exact algSupportWtLe_mul (hpow (μ i)) ih
  have hres := algSupportWtLe_mul hC (hprod μ.support)
  simpa [Finsupp.sum] using hres

/-- Degree-to-support-weight bound: `algSupportWtLe (polyDeg p) (A.eval p)`. -/
theorem eval_wt (p : MvPolynomial (Fin n) F) : algSupportWtLe (polyDeg p) (A.eval p) := by
  have hp_eval : A.eval p = ∑ μ ∈ p.support, A.eval (MvPolynomial.monomial μ (p.coeff μ)) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
  rw [hp_eval]
  have hsum : ∀ S : Finset (Fin n →₀ Nat), (∀ μ ∈ S, μ ∈ p.support) →
      algSupportWtLe (polyDeg p) (∑ μ ∈ S, A.eval (MvPolynomial.monomial μ (p.coeff μ))) := by
    intro S; induction S using Finset.induction with
    | empty => intro _; rw [Finset.sum_empty]; exact algSupportWtLe_zero _
    | @insert μ S' hμ ih =>
        intro hmem
        rw [Finset.sum_insert hμ]
        have hμ_le : μ.sum (fun _ k => k) ≤ polyDeg p :=
          Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ k => k)
            (hmem μ (Finset.mem_insert_self μ S'))
        exact algSupportWtLe_add (algSupportWtLe_mono hμ_le (A.eval_monomial_wt μ (p.coeff μ)))
          (ih fun ν hν => hmem ν (Finset.mem_insert_of_mem hν))
  exact hsum p.support (fun _ h => h)

/-- Multiplication stability for a monomial `c • X^μ` times `g` of total degree `≤ d`. -/
theorem step_monomial (μ : Fin n →₀ Nat) (c : F) (D : Nat) (g : ZModGroupAlg K m e)
    (hD : μ.sum (fun _ k => k) + D ≤ d) (hg : algSupportWtLe D g) (hR : A.R g = 0) :
    A.R (A.eval (MvPolynomial.monomial μ c) * g) = 0 := by
  have hmono : MvPolynomial.monomial μ c =
      MvPolynomial.C c * ∏ i ∈ μ.support, MvPolynomial.X i ^ μ i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [hmono, map_mul A.eval, mul_assoc]
  have hC : A.eval (MvPolynomial.C c) = ofScalar K m e (A.ι c) := by simp [eval]
  rw [hC, ofScalar_mul_eq_smul, map_smul]
  have hprod : ∀ S : Finset (Fin n), (∑ i ∈ S, μ i) + D ≤ d →
      A.R ((∏ i ∈ S, A.eval (MvPolynomial.X i ^ μ i)) * g) = 0 := by
    intro S; induction S using Finset.induction with
    | empty => intro _; simp [hR]
    | @insert i S' hi ih =>
        intro hle
        rw [Finset.prod_insert hi, mul_assoc]
        rw [Finset.sum_insert hi] at hle
        have hS'_wt : algSupportWtLe ((∑ j ∈ S', μ j) + D)
            ((∏ j ∈ S', A.eval (MvPolynomial.X j ^ μ j)) * g) := by
          have hp : ∀ T : Finset (Fin n),
              algSupportWtLe (∑ j ∈ T, μ j) (∏ j ∈ T, A.eval (MvPolynomial.X j ^ μ j)) := by
            intro T; induction T using Finset.induction with
            | empty => simp [algSupportWtLe_one]
            | @insert j T' hj iht =>
                rw [Finset.prod_insert hj, Finset.sum_insert hj]
                have hpow : ∀ k : Nat, algSupportWtLe k (A.eval (MvPolynomial.X j ^ k)) := by
                  intro k; induction k with
                  | zero => simp [algSupportWtLe_one]
                  | succ k ihk =>
                      rw [pow_succ, map_mul]
                      exact algSupportWtLe_mul ihk (by simpa [eval] using A.gen_wt j)
                exact algSupportWtLe_mul (hpow (μ j)) iht
          exact algSupportWtLe_mul (hp S') hg
        have hS'_R : A.R ((∏ j ∈ S', A.eval (MvPolynomial.X j ^ μ j)) * g) = 0 := ih (by omega)
        have hpow_step : ∀ (k : Nat) (D' : Nat) (h : ZModGroupAlg K m e),
            k + D' ≤ d → algSupportWtLe D' h → A.R h = 0 →
            A.R (A.eval (MvPolynomial.X i ^ k) * h) = 0 := by
          intro k; induction k with
          | zero => intro _ h _ _ hRh; simp [hRh]
          | succ k ihk =>
              intro D' h hkD hh hRh
              rw [pow_succ, map_mul A.eval, mul_comm (A.eval (MvPolynomial.X i ^ k)), mul_assoc]
              have hX : A.eval (MvPolynomial.X i) = A.gen i := by simp [eval]
              rw [hX]
              have hk_wt : algSupportWtLe (k + D') (A.eval (MvPolynomial.X i ^ k) * h) := by
                have hp : ∀ r : Nat, algSupportWtLe r (A.eval (MvPolynomial.X i ^ r)) := by
                  intro r; induction r with
                  | zero => simp [algSupportWtLe_one]
                  | succ r ihr =>
                      rw [pow_succ, map_mul]
                      exact algSupportWtLe_mul ihr (by simpa [eval] using A.gen_wt i)
                exact algSupportWtLe_mul (hp k) hh
              exact A.step i (k + D') _ (by omega) hk_wt (ihk D' h (by omega) hh hRh)
        exact hpow_step (μ i) ((∑ j ∈ S', μ j) + D) _ (by omega) hS'_wt hS'_R
  rw [map_prod A.eval, hprod μ.support (by simpa [Finsupp.sum] using hD), smul_zero]

/-- Multiplication stability for any polynomial `p` times `f` with `polyDeg p + polyDeg f ≤ d`. -/
theorem mul_zero_of_deg (p f : MvPolynomial (Fin n) F) (hdeg : polyDeg p + polyDeg f ≤ d)
    (hR : A.R (A.eval f) = 0) : A.R (A.eval (p * f)) = 0 := by
  rw [map_mul, MvPolynomial.as_sum p, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hμ_le : μ.sum (fun _ k => k) ≤ polyDeg p :=
    Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ k => k) hμ
  exact A.step_monomial μ (p.coeff μ) (polyDeg f) (A.eval f) (by omega) (A.eval_wt f) hR

/-- **`AlgNS` degree lower bound from a `BGIPDegreeAnnihilator`.** -/
theorem algNS_deg_gt (hbool : ∀ i, A.eval (MvPolynomial.X i ^ 2 - MvPolynomial.X i) = 0)
    (π : AlgNSRefutation F axioms) : d < π.deg := by
  by_contra hle_not
  have hle : π.deg ≤ d := Nat.le_of_not_lt hle_not
  have h1 := congrArg (fun p => A.R (A.eval p)) π.sum_eq_one
  rw [map_add, map_sum, map_sum, map_add, map_sum, map_sum, map_one] at h1
  have hax : (∑ j : Fin axioms.length,
      A.R (A.eval ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    set p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
    by_cases h0 : p = 0 ∨ axioms[j.val] = 0
    · rcases h0 with h0 | h0 <;> simp [h0]
    · have hdeg_j : polyDeg p + polyDeg axioms[j.val] ≤ d := by
        have hsup : (if p = 0 ∨ axioms[j.val] = 0 then 0 else polyDeg p + polyDeg axioms[j.val]) ≤
            π.deg :=
          le_trans (Finset.le_sup (f := fun j' : Fin axioms.length =>
            let p' := π.axPolys[j'.val]'(by rw [π.axLen]; exact j'.isLt)
            if p' = 0 ∨ axioms[j'.val] = 0 then 0 else polyDeg p' + polyDeg axioms[j'.val])
            (Finset.mem_univ j)) (le_max_left _ _)
        simp only [h0, ↓reduceIte] at hsup
        omega
      exact A.mul_zero_of_deg p axioms[j.val] hdeg_j
        (A.ax axioms[j.val] (List.getElem_mem j.isLt) (by omega))
  have hb : (∑ i : Fin n,
      A.R (A.eval (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)))) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [map_mul, hbool i, mul_zero, map_zero]
  rw [hax, hb, add_zero] at h1
  exact A.R_one h1.symm

/-- **`ModMBinomialNS` degree lower bound from a `BGIPDegreeAnnihilator`.** -/
theorem modMBinomialNS_deg_gt (hdom : ∀ i, A.eval (MvPolynomial.X i ^ m - 1) = 0)
    (π : ModMBinomialNSRefutation m axioms) : d < π.deg := by
  by_contra hle_not
  have hle : π.deg ≤ d := Nat.le_of_not_lt hle_not
  have h1 := congrArg (fun p => A.R (A.eval p)) π.sum_eq_one
  rw [map_add, map_sum, map_sum, map_add, map_sum, map_sum, map_one] at h1
  have hax : (∑ j : Fin axioms.length,
      A.R (A.eval ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    set p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
    by_cases h0 : p = 0 ∨ axioms[j.val] = 0
    · rcases h0 with h0 | h0 <;> simp [h0]
    · have hdeg_j : polyDeg p + polyDeg axioms[j.val] ≤ d := by
        have hsup : (if p = 0 ∨ axioms[j.val] = 0 then 0 else polyDeg p + polyDeg axioms[j.val]) ≤
            π.deg :=
          le_trans (Finset.le_sup (f := fun j' : Fin axioms.length =>
            let p' := π.axPolys[j'.val]'(by rw [π.axLen]; exact j'.isLt)
            if p' = 0 ∨ axioms[j'.val] = 0 then 0 else polyDeg p' + polyDeg axioms[j'.val])
            (Finset.mem_univ j)) (le_max_left _ _)
        simp only [h0, ↓reduceIte] at hsup
        omega
      exact A.mul_zero_of_deg p axioms[j.val] hdeg_j
        (A.ax axioms[j.val] (List.getElem_mem j.isLt) (by omega))
  have hb : (∑ i : Fin n, A.R (A.eval (π.boolPolys i * (MvPolynomial.X i ^ m - 1)))) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [map_mul, hdom i, mul_zero, map_zero]
  rw [hax, hb, add_zero] at h1
  exact A.R_one h1.symm

private theorem le_foldl_max' : ∀ (xs : List Nat) (init : Nat),
    init ≤ xs.foldl max init ∧ ∀ x ∈ xs, x ≤ xs.foldl max init
  | [], init => ⟨le_rfl, fun _ h => nomatch h⟩
  | a :: as, init => by
      obtain ⟨h1, h2⟩ := le_foldl_max' as (max init a)
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx

private theorem gpc_lines_zero {bools : Fin n → MvPolynomial (Fin n) F}
    (hbool : ∀ i, A.eval (bools i) = 0) :
    ∀ (ss : List (PCStep F n)) (acc : List (MvPolynomial (Fin n) F)),
      (∀ p ∈ acc, A.R (A.eval p) = 0) →
      (∀ p ∈ gpcLinesAux bools axioms acc ss, polyDeg p ≤ d) →
      ∀ p ∈ gpcLinesAux bools axioms acc ss, A.R (A.eval p) = 0
  | [], acc, hacc, _, p, hp => hacc p hp
  | s :: ss, acc, hacc, hall, p, hp => by
      have hprefix : ∀ (ss' : List (PCStep F n)) (acc' : List (MvPolynomial (Fin n) F)),
          ∀ x ∈ acc', x ∈ gpcLinesAux bools axioms acc' ss' := by
        intro ss'; induction ss' with
        | nil => intro _ _ hx; exact hx
        | cons _ _ ih => intro _ _ hx; exact ih _ _ (List.mem_append_left _ hx)
      refine gpc_lines_zero hbool ss (acc ++ [gpcEvalStep bools axioms acc s]) ?_ hall p hp
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hacc q hq
      · rw [List.mem_singleton.mp hq]
        have hstep_deg : polyDeg (gpcEvalStep bools axioms acc s) ≤ d :=
          hall _ (hprefix ss _ _ (List.mem_append_right _ List.mem_cons_self))
        have hget_R : ∀ idx, A.R (A.eval (acc.getD idx 0)) = 0 := fun idx => by
          by_cases hidx : idx < acc.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
            exact hacc _ (List.getElem_mem hidx)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
              Option.getD_none, map_zero, map_zero]
        have hget_deg : ∀ idx, polyDeg (acc.getD idx 0) ≤ d := fun idx => by
          by_cases hidx : idx < acc.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
            exact hall _ (hprefix ss _ _ (List.mem_append_left _ (List.getElem_mem hidx)))
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
              Option.getD_none]; simp [polyDeg]
        cases s with
        | axiomStep j =>
            change A.R (A.eval (axioms.getD j 0)) = 0
            by_cases hj : j < axioms.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
              exact A.ax _ (List.getElem_mem hj) (by
                simpa [gpcEvalStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using
                  hstep_deg)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                Option.getD_none, map_zero, map_zero]
        | boolStep i =>
            change A.R (A.eval (bools i)) = 0
            rw [hbool i, map_zero]
        | lincomb a i₁ b i₂ =>
            change A.R (A.eval (a • acc.getD i₁ 0 + b • acc.getD i₂ 0)) = 0
            rw [map_add, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_mul]
            have hC1 : A.eval (MvPolynomial.C a) = ofScalar K m e (A.ι a) := by simp [eval]
            have hC2 : A.eval (MvPolynomial.C b) = ofScalar K m e (A.ι b) := by simp [eval]
            rw [hC1, hC2, ofScalar_mul_eq_smul, ofScalar_mul_eq_smul, map_add, map_smul, map_smul,
              hget_R i₁, hget_R i₂, smul_zero, smul_zero, add_zero]
        | mulVar idx v =>
            change A.R (A.eval (MvPolynomial.X v * acc.getD idx 0)) = 0
            by_cases h0 : acc.getD idx 0 = 0
            · rw [h0, mul_zero, map_zero, map_zero]
            · have hdeg_mul : polyDeg (acc.getD idx 0) + 1 ≤ d := by
                have hX : polyDeg (MvPolynomial.X v * acc.getD idx 0) =
                    polyDeg (acc.getD idx 0) + 1 := by
                  dsimp only [polyDeg]
                  rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero v) h0,
                    MvPolynomial.totalDegree_X, Nat.add_comm]
                change polyDeg (MvPolynomial.X v * acc.getD idx 0) ≤ d at hstep_deg
                omega
              rw [map_mul]
              have hXv : A.eval (MvPolynomial.X v) = A.gen v := by simp [eval]
              rw [hXv]
              exact A.step v (polyDeg (acc.getD idx 0)) (A.eval (acc.getD idx 0)) hdeg_mul
                (A.eval_wt _) (hget_R idx)

/-- **General `PC` degree lower bound from a `BGIPDegreeAnnihilator`.** -/
theorem gpc_deg_gt {bools : Fin n → MvPolynomial (Fin n) F} (hbool : ∀ i, A.eval (bools i) = 0)
    (steps : List (PCStep F n))
    (hlast : (gpcLinesAux bools axioms [] steps).getLast? = some 1) :
    d < ((gpcLinesAux bools axioms [] steps).map polyDeg).foldl max 0 := by
  by_contra hle_not
  have hle := Nat.le_of_not_lt hle_not
  have hall : ∀ p ∈ gpcLinesAux bools axioms [] steps, polyDeg p ≤ d := fun p hp =>
    le_trans ((le_foldl_max' _ 0).2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) hle
  have h1 := A.gpc_lines_zero hbool steps [] (fun _ h => nomatch h) hall 1
    (List.mem_of_getLast? hlast)
  rw [map_one] at h1
  exact A.R_one h1

/-- **`PC` degree lower bound from a `BGIPDegreeAnnihilator`** (Boolean axioms `x_i² - x_i`). -/
theorem pc_deg_gt (hbool : ∀ i, A.eval (MvPolynomial.X i ^ 2 - MvPolynomial.X i) = 0)
    (π : PCProof F axioms) : d < π.deg := by
  have h := A.gpc_deg_gt hbool π.steps (by
    rw [← pcLinesAux_eq_gpcLinesAux]; exact π.last_one)
  unfold PCProof.deg pcLines
  rwa [pcLinesAux_eq_gpcLinesAux]

/-- **`ModMBinomialPC` degree lower bound from a `BGIPDegreeAnnihilator`** (`Y_i^m - 1`). -/
theorem modMBinomialPC_deg_gt (hdom : ∀ i, A.eval (MvPolynomial.X i ^ m - 1) = 0)
    (π : ModMBinomialPCProof m axioms) : d < π.deg :=
  A.gpc_deg_gt (bools := modMBools F m n) hdom π.steps π.last_one

end BGIPDegreeAnnihilator

/-- **Binomial Tseitin annihilator** for `binomTseitinSys K m G χ ω`. -/
noncomputable def bgipBinomAnnihilator {K : Type} [Field K] {m : Nat} [NeZero m]
    {G : TseitinGraph} {χ : VVecM m G} {E d : Nat} {ω : K} (hω : ω ^ m = 1)
    (hyp : GrigorievHyp G E d) (hΔ : ∀ v, (incEdges G v).length ≤ d) :
    BGIPDegreeAnnihilator K K m G.numE G.numE d (binomTseitinSys K m G χ ω) where
  ι := RingHom.id K
  gen := fun e => basis (zmodUnitVec e 1)
  R := bgipR K G χ ω d
  gen_wt := fun e => algSupportWtLe_basis (zmodWt_unitVec_le e 1)
  R_one := by rw [bgipR_one hyp]; exact zmodGroupAlg_one_ne_zero
  step := fun e D g hD hg hR => bgipR_mul_unit_of_zero hyp hω e 1 hD g hg hR
  ax := fun f hf _ => by
    have hcomp : (ofScalar K m G.numE).comp (RingHom.id K) = ofScalar K m G.numE := rfl
    rw [hcomp]
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf
      change bgipR K G χ ω d (binomEval K m G (binomEdgePoly K m G e)) = 0
      rw [binomEval_edge, map_zero]
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
      exact bgipR_binomVertex hyp hω v (hΔ v)

/-- **CNF Tseitin annihilator** for `(modMTseitinCNF m G χ).map (clausePoly F)` over any field `F`
embedding into `K` carrying a primitive `m`-th root of unity `ω` (`(m : K) ≠ 0`). -/
noncomputable def bgipCNFAnnihilator {F K : Type} [Field F] [Field K] (ι : F →+* K)
    {m : Nat} [NeZero m] (hm : 2 ≤ m) {G : TseitinGraph} {χ : VVecM m G} {E d : Nat}
    {ω : K} (hω : IsPrimitiveRoot ω m) (hmK : (m : K) ≠ 0) (hyp : GrigorievHyp G E d)
    (hΔ : ∀ v, (incEdges G v).length ≤ d) :
    BGIPDegreeAnnihilator F K m ((m - 1) * G.numE) G.numE d
      ((modMTseitinCNF m G χ).map (clausePoly F)) where
  ι := ι
  gen := bgipCNFGen (F := F) hm G ω
  R := bgipR K G χ ω d
  gen_wt := fun w => modQIdemp_wt_le_one ω (modMEdgeOf m G hm w) (modMValOf m G w)
  R_one := by rw [bgipR_one hyp]; exact zmodGroupAlg_one_ne_zero
  step := fun w D g hD hg hR =>
    bgipR_mul_idemp_of_zero hyp hω.pow_eq_one (modMEdgeOf m G hm w) (modMValOf m G w) hD g hg hR
  ax := fun f hf _ => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    exact bgipR_modMTseitinCNF_clause ι hm hω hmK hyp hΔ hc

/-- **BGIP binomial-ideal degree lower bound (`bgip_binomTseitin_degree_lb`):**
over ANY field `K` containing a `m`-th root of unity `ω` (`ω^m = 1`), if `GrigorievHyp G E d`
holds and all vertex degrees are `≤ d`, every `ModMBinomialNSRefutation` and `ModMBinomialPCProof`
of `binomTseitinSys K m G χ ω` has degree `> d`. -/
theorem bgip_binomTseitin_degree_lb {K : Type} [Field K] {m : Nat} [NeZero m]
    {G : TseitinGraph} {χ : VVecM m G} {E d : Nat} {ω : K} (hω : ω ^ m = 1)
    (hyp : GrigorievHyp G E d) (hΔ : ∀ v, (incEdges G v).length ≤ d) :
    (∀ π : ModMBinomialNSRefutation m (binomTseitinSys K m G χ ω), d < π.deg) ∧
    (∀ π : ModMBinomialPCProof m (binomTseitinSys K m G χ ω), d < π.deg) := by
  let A := bgipBinomAnnihilator (χ := χ) hω hyp hΔ
  have hdom : ∀ e : Fin G.numE, A.eval (MvPolynomial.X e ^ m - 1) = 0 := fun e =>
    binomEval_edge e
  exact ⟨fun π => A.modMBinomialNS_deg_gt hdom π, fun π => A.modMBinomialPC_deg_gt hdom π⟩

/-- **BGIP uniform `MOD_m` Tseitin degree lower bound (`bgip_modMTseitin_degree_lb`):**
for EVERY modulus `m ≥ 2` (in particular EVERY prime `p ≥ 2`) and EVERY field `F` with
`(m : F) ≠ 0`, under `GrigorievHyp G E d` with all vertex degrees `≤ d`:
1. Every `AlgNSRefutation F ((modMTseitinCNF m G χ).map (clausePoly F))` has degree `> d`;
2. Every `PCProof F ((modMTseitinCNF m G χ).map (clausePoly F))` has degree `> d`;
3. Every `PCRProof F (modMTseitinCNF m G χ)` has degree `> d`. -/
theorem bgip_modMTseitin_degree_lb {F : Type} [Field F] {m : Nat} [NeZero m] (hm : 2 ≤ m)
    (hmF : (m : F) ≠ 0) {G : TseitinGraph} {χ : VVecM m G} {E d : Nat}
    (hyp : GrigorievHyp G E d) (hΔ : ∀ v, (incEdges G v).length ≤ d) :
    (∀ π : AlgNSRefutation F ((modMTseitinCNF m G χ).map (clausePoly F)), d < π.deg) ∧
    (∀ π : PCProof F ((modMTseitinCNF m G χ).map (clausePoly F)), d < π.deg) ∧
    (∀ π : PCRProof F (modMTseitinCNF m G χ), d < π.deg) := by
  obtain ⟨ω, hω, hmK⟩ := exists_primitive_mth_root_in_cyclotomic hmF
  let A := bgipCNFAnnihilator (algebraMap F (CyclotomicField m F)) hm (χ := χ) hω hmK hyp hΔ
  have hbool : ∀ w : Fin ((m - 1) * G.numE), A.eval (MvPolynomial.X w ^ 2 - MvPolynomial.X w) = 0 :=
    fun w => bgipCNFEval_boolAxiom (algebraMap F (CyclotomicField m F)) hm G hω hmK w
  have hpc : ∀ π : PCProof F ((modMTseitinCNF m G χ).map (clausePoly F)), d < π.deg :=
    fun π => A.pc_deg_gt hbool π
  refine ⟨fun π => A.algNS_deg_gt hbool π, hpc, fun π => ?_⟩
  obtain ⟨π', hdeg, _⟩ := pcr_to_pc (fun _ => (0 : Fin 1)) π
  exact lt_of_lt_of_le (hpc π') hdeg

/-- **Explicit expander `MOD_m` Tseitin degree lower bound
(`bgip_explicit_modMTseitin_degree_lb`):** for EVERY `m ≥ 2`, EVERY field `F` with `(m : F) ≠ 0`,
EVERY `n ≥ 4200`, and EVERY charge `χ` on `explicitTseitinGraph n`, every `AlgNS_F`, `PC_F`, and
`PCR_F` refutation of `modMTseitinCNF m (explicitTseitinGraph n) χ` has degree
`> (n / 93 - 1) / 2` (and likewise for `ModMBinomialNS` / `ModMBinomialPC` over any `K` with `ω^m = 1`). -/
theorem bgip_explicit_modMTseitin_degree_lb {F : Type} [Field F] {m : Nat} [NeZero m]
    (hm : 2 ≤ m) (hmF : (m : F) ≠ 0) (n : Nat) (hn : 4200 ≤ n)
    (χ : Fin (explicitTseitinGraph n).numV → ZMod m) :
    (∀ π : AlgNSRefutation F ((modMTseitinCNF m (explicitTseitinGraph n) χ).map (clausePoly F)),
      (n / 93 - 1) / 2 < π.deg) ∧
    (∀ π : PCProof F ((modMTseitinCNF m (explicitTseitinGraph n) χ).map (clausePoly F)),
      (n / 93 - 1) / 2 < π.deg) ∧
    (∀ π : PCRProof F (modMTseitinCNF m (explicitTseitinGraph n) χ),
      (n / 93 - 1) / 2 < π.deg) := by
  have hyp := explicit_grigorievHyp n (by omega) ((n / 93 - 1) / 2) (by omega)
  let χ₂ : Fin (explicitTseitinGraph n).numV → Bool := fun v => decide (v.val = 0)
  have hodd : PNP.DAGResolutionWidthSize.totalCharge (explicitTseitinGraph n) χ₂ = true := by
    have h1 : ∀ (L : List (Fin (explicitTseitinGraph n).numV))
        (f : Fin (explicitTseitinGraph n).numV → Bool),
        (∀ x ∈ L, x.val ≠ 0 → f x = false) →
        L.Nodup →
        PNP.DAGResolutionWidthSize.xorList f L =
          if ⟨0, by change 0 < n; omega⟩ ∈ L then f ⟨0, by change 0 < n; omega⟩ else false := by
      intro L f hf hnd; induction L with
      | nil => rfl
      | cons a rest ih =>
          rw [List.nodup_cons] at hnd
          change xor (f a) (PNP.DAGResolutionWidthSize.xorList f rest) = _
          rw [ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hnd.2]
          by_cases ha0 : a = ⟨0, by change 0 < n; omega⟩
          · subst ha0; simp [hnd.1]
          · have hfa : f a = false := hf a List.mem_cons_self (fun h => ha0 (Fin.ext h))
            simp [hfa, Ne.symm ha0]
    dsimp only [PNP.DAGResolutionWidthSize.totalCharge]
    rw [h1 _ χ₂ (fun x _ hx => by simp [χ₂, hx]) (List.nodup_finRange _)]
    simp [χ₂, List.mem_finRange]
  have hΔ : ∀ v, (incEdges (explicitTseitinGraph n) v).length ≤ (n / 93 - 1) / 2 := fun v =>
    le_trans ((explicit_mgt_tseitin_dagRes_exp_lb n (by omega) χ₂ hodd).1 v) (by omega)
  exact bgip_modMTseitin_degree_lb hm hmF hyp hΔ

/-- **Clean linear `n / 200` form on explicit expanders
(`bgip_explicit_modMTseitin_degree_lb_linear`):** uniformly across ALL moduli `m ≥ 2` (in
particular ALL primes `p ≥ 2`) and ALL fields `F` with `(m : F) ≠ 0`, for `n ≥ 4200`:
every `AlgNS_F`, `PC_F`, `PCR_F` refutation of `modMTseitinCNF m (explicitTseitinGraph n) χ`
has degree `> n / 200`, and for any `ω : K` with `ω^m = 1`, every `ModMBinomialNS` and
`ModMBinomialPC` refutation of `binomTseitinSys K m (explicitTseitinGraph n) χ ω` has degree
`> n / 200`. -/
theorem bgip_explicit_modMTseitin_degree_lb_linear {F : Type} [Field F] {m : Nat} [NeZero m]
    (hm : 2 ≤ m) (hmF : (m : F) ≠ 0) (n : Nat) (hn : 4200 ≤ n)
    (χ : Fin (explicitTseitinGraph n).numV → ZMod m) :
    (∀ π : AlgNSRefutation F ((modMTseitinCNF m (explicitTseitinGraph n) χ).map (clausePoly F)),
      n / 200 < π.deg) ∧
    (∀ π : PCProof F ((modMTseitinCNF m (explicitTseitinGraph n) χ).map (clausePoly F)),
      n / 200 < π.deg) ∧
    (∀ π : PCRProof F (modMTseitinCNF m (explicitTseitinGraph n) χ),
      n / 200 < π.deg) ∧
    (∀ (K : Type) [Field K] (ω : K), ω ^ m = 1 →
      (∀ π : ModMBinomialNSRefutation m (binomTseitinSys K m (explicitTseitinGraph n) χ ω),
        n / 200 < π.deg) ∧
      (∀ π : ModMBinomialPCProof m (binomTseitinSys K m (explicitTseitinGraph n) χ ω),
        n / 200 < π.deg)) := by
  obtain ⟨h1, h2, h3⟩ := bgip_explicit_modMTseitin_degree_lb hm hmF n hn χ
  have hle : n / 200 ≤ (n / 93 - 1) / 2 := by omega
  refine ⟨fun π => lt_of_le_of_lt hle (h1 π), fun π => lt_of_le_of_lt hle (h2 π),
    fun π => lt_of_le_of_lt hle (h3 π), fun K _ ω hω => ?_⟩
  have hyp := explicit_grigorievHyp n (by omega) ((n / 93 - 1) / 2) (by omega)
  let χ₂ : Fin (explicitTseitinGraph n).numV → Bool := fun v => decide (v.val = 0)
  have hodd : PNP.DAGResolutionWidthSize.totalCharge (explicitTseitinGraph n) χ₂ = true := by
    have h1' : ∀ (L : List (Fin (explicitTseitinGraph n).numV))
        (f : Fin (explicitTseitinGraph n).numV → Bool),
        (∀ x ∈ L, x.val ≠ 0 → f x = false) →
        L.Nodup →
        PNP.DAGResolutionWidthSize.xorList f L =
          if ⟨0, by change 0 < n; omega⟩ ∈ L then f ⟨0, by change 0 < n; omega⟩ else false := by
      intro L f hf hnd; induction L with
      | nil => rfl
      | cons a rest ih =>
          rw [List.nodup_cons] at hnd
          change xor (f a) (PNP.DAGResolutionWidthSize.xorList f rest) = _
          rw [ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hnd.2]
          by_cases ha0 : a = ⟨0, by change 0 < n; omega⟩
          · subst ha0; simp [hnd.1]
          · have hfa : f a = false := hf a List.mem_cons_self (fun h => ha0 (Fin.ext h))
            simp [hfa, Ne.symm ha0]
    dsimp only [PNP.DAGResolutionWidthSize.totalCharge]
    rw [h1' _ χ₂ (fun x _ hx => by simp [χ₂, hx]) (List.nodup_finRange _)]
    simp [χ₂, List.mem_finRange]
  have hΔ : ∀ v, (incEdges (explicitTseitinGraph n) v).length ≤ (n / 93 - 1) / 2 := fun v =>
    le_trans ((explicit_mgt_tseitin_dagRes_exp_lb n (by omega) χ₂ hodd).1 v) (by omega)
  obtain ⟨hb1, hb2⟩ := bgip_binomTseitin_degree_lb (K := K) (χ := χ) hω hyp hΔ
  exact ⟨fun π => lt_of_le_of_lt hle (hb1 π), fun π => lt_of_le_of_lt hle (hb2 π)⟩

end DegreeLowerBoundEngine

end PNP.BGIPBinomialExpansionDegreeLB

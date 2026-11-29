/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.TreeRefFormulaAndSatUB
import PNP.RazborovPCPHPLowerBound
import Mathlib.Algebra.Field.ZMod

/-!
# Arbitrary-Field Block-Degree and Monomial-Size Lower Bounds for `treeRefCNF`

This module proves the unsatisfiable-case (`F.Unsatisfiable`) linear block-degree and exponential
monomial-size lower bounds for Nullstellensatz (`NS`) and Polynomial Calculus with Resolution
(`PC` / `PCR`) refutations of `baseTreeRefCNF F s` and `treeRefCNF F s` over *every* field
`[Field K]`, completing the algebraic separation half of Susanna F. de Rezende, Mika Göös, Jakob
Nordström, Toniann Pitassi, Robert Robere, and Dmitry Sokolov (*STOC 2021* / `ECCC TR20-064` Rev 2,
*"Automating Algebraic Proof Systems is `NP`-Hard"*).

## Main Constructions and Results

1. **Multi-Layer Razborov Tensor Operator (`LayerVar`, `multiPigeonReduce`):**
   Applies `pigeonDanceReduce K (2 ^ (ℓ.val + 1)) P d` independently across `n` functional
   pigeonhole layers (`P = max s 1`). When `2 * d ≤ P`, it fixes `1`, annihilates `layerBCFIdeal`
   at all degrees, and annihilates `Q * layerEmbed K ℓ (fphpPigeonCircuit ...)` whenever `1 ≤ d`
   and `layerDeg ℓ Q < d`.
2. **Prefix-Assignment Algebraic Substitution (`trSubstHom`):**
   Given `hunsat : F.Unsatisfiable`, maps every node-core variable in `trNodeBlock ℓ h` to a sum
   of prefix indicators `nodeInd K n P ℓ h α`, reducing block-degree `≤ B` polynomials modulo
   `layerBCFIdeal` to per-layer degree `≤ B` and sending every clause of `baseTreeRefCNF F s` to an
   adjacent-layer combination of pigeon totality axioms.
3. **Arbitrary-Field Lower Bounds (`4 ≤ s`, `F.Unsatisfiable`):**
   Linear `(block-)degree` lower bounds (`baseTreeRef_unsat_ns_bdeg_lb`, `treeRef_unsat_ns_degree_lb`,
   `baseTreeRef_unsat_pcr_bdeg_lb`, `treeRef_unsat_pcr_bdeg_lb`) and `2 ^ Ω(s)` monomial-size lower
   bounds (`treeRef_unsat_pcr_exp_size_lb`, `treeRef_unsat_ns_exp_size_lb`, `treeRef_unsat_pcrF2_exp_lb`,
   `treeRef_unsat_nsF2_exp_lb`).

*Historical note:* Revision 1 of `ECCC TR20-064` initially claimed an extension to Sherali–Adams
(`SA`), which was formally retracted in Revision 2 and the published *STOC 2021* paper; all lower
bounds here strictly target Nullstellensatz (`NS`) and Polynomial Calculus (`PC` / `PCR`).
-/

namespace PNP.TreeRefAndBlockDegreeLB

open PNP.SATCertificate
open PNP.FiniteSearch (Formula)
open PNP.OptimalProofSystems
open PNP.IdealProofSystem
open PNP.ProofAutomatabilityCore
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.AlgebraicBlockLifting
open PNP.AlgebraicProofVerifiers
open PNP.PolynomialCalculusPHP (phpVarIdx phpVarIdx_inj fphpPigeonCircuit toMvPoly_fphpPigeonCircuit
  totalDegree_fphpPigeonCircuit_le fphpColCircuit toMvPoly_fphpColCircuit fphpFuncCircuit
  toMvPoly_fphpFuncCircuit)
open PNP.PigeonDance (PartialInj PartialInjPoly toPartialInjPoly varPigeon varHole
  phpVarIdx_varPigeon_varHole mulVar mulVar_idemp mulVar_col_zero mulVar_func_zero)
open PNP.RazborovPCPHPLowerBound (pigeonDanceReduce pigeonDanceReduce_one
  pigeonDanceReduce_totalDegree_le pigeonDanceReduce_mul_X pigeonDanceReduce_fphpPigeon
  toPartialInjPoly_pigeonDanceReduce pigeonDanceReducePoly_mem_compSpace
  pigeonDanceReducePoly_eq_self_of_mem_compSpace)

/-! ## Section 1: Prefix Binary Encoding and Unsatisfiable-Clause Selector -/

/-- Decodes `α : Fin (2 ^ ℓ)` into a Boolean prefix `Fin ℓ → Bool` via binary bits `Nat.testBit`. -/
def prefBit {ℓ : Nat} (α : Fin (2 ^ ℓ)) (r : Nat) : Bool :=
  Nat.testBit α.val r

/-- Full truth assignment `Fin n → Bool` decoded from `β : Fin (2 ^ n)`. -/
def assignOfFin (n : Nat) (β : Fin (2 ^ n)) : Fin n → Bool :=
  fun r => prefBit β r.val

/-- Appends bit `b` at position `ℓ` to a prefix `α : Fin (2 ^ ℓ)`, yielding `Fin (2 ^ (ℓ + 1))`. -/
def extPref (ℓ : Nat) (α : Fin (2 ^ ℓ)) (b : Bool) : Fin (2 ^ (ℓ + 1)) :=
  ⟨α.val + if b then 2 ^ ℓ else 0, by
    rw [Nat.pow_succ]; have := α.isLt; split_ifs <;> omega⟩

/-- Truncates `β : Fin (2 ^ (ℓ + 1))` to its low `ℓ` bits `β mod 2 ^ ℓ : Fin (2 ^ ℓ)`. -/
def shrPref (ℓ : Nat) (β : Fin (2 ^ (ℓ + 1))) : Fin (2 ^ ℓ) :=
  ⟨β.val % 2 ^ ℓ, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Top bit `testBit β ℓ` of `β : Fin (2 ^ (ℓ + 1))` equals `decide (2 ^ ℓ ≤ β.val)`. -/
theorem prefBit_top (ℓ : Nat) (β : Fin (2 ^ (ℓ + 1))) :
    prefBit β ℓ = decide (2 ^ ℓ ≤ β.val) := by
  dsimp only [prefBit]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : β.val < 2 ^ ℓ * 2 := Nat.pow_succ 2 ℓ ▸ β.isLt
  by_cases hge : 2 ^ ℓ ≤ β.val
  · have hdiv : β.val / 2 ^ ℓ = 1 := Nat.le_antisymm
      (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
      ((Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by omega))
    simp [hge, hdiv]
  · simp [hge, Nat.div_eq_of_lt (by omega : β.val < 2 ^ ℓ)]

/-- Extending `shrPref ℓ β` by `prefBit β ℓ` reconstructs `β` (`extPref` / `shrPref` inverse). -/
@[simp] theorem extPref_shrPref (ℓ : Nat) (β : Fin (2 ^ (ℓ + 1))) :
    extPref ℓ (shrPref ℓ β) (prefBit β ℓ) = β := by
  apply Fin.ext; dsimp only [extPref, shrPref]; rw [prefBit_top]
  have hlt : β.val < 2 ^ ℓ * 2 := Nat.pow_succ 2 ℓ ▸ β.isLt
  have hdm := (Nat.div_add_mod β.val (2 ^ ℓ)).symm
  by_cases hge : 2 ^ ℓ ≤ β.val
  · have hdiv : β.val / 2 ^ ℓ = 1 := Nat.le_antisymm
      (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
      ((Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by omega))
    simp only [hge, decide_true, ↓reduceIte]; rw [hdiv, Nat.mul_one] at hdm; omega
  · have hdiv : β.val / 2 ^ ℓ = 0 := Nat.div_eq_of_lt (by omega)
    simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [hdiv, Nat.mul_zero, zero_add] at hdm; exact hdm.symm

/-- Truncating `extPref ℓ α b` via `shrPref ℓ` recovers `α`. -/
@[simp] theorem shrPref_extPref (ℓ : Nat) (α : Fin (2 ^ ℓ)) (b : Bool) :
    shrPref ℓ (extPref ℓ α b) = α := by
  apply Fin.ext; dsimp only [shrPref, extPref]
  cases b <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt α.isLt]

/-- Top bit `prefBit (extPref ℓ α b) ℓ` equals `b`. -/
@[simp] theorem prefBit_extPref_self (ℓ : Nat) (α : Fin (2 ^ ℓ)) (b : Bool) :
    prefBit (extPref ℓ α b) ℓ = b := by
  rw [prefBit_top]; dsimp only [extPref]
  cases b <;> simp [Nat.not_le_of_lt α.isLt]

/-- Below bit `ℓ`, `prefBit (extPref ℓ α b) r` agrees with `prefBit α r`. -/
theorem prefBit_extPref_lt (ℓ : Nat) (α : Fin (2 ^ ℓ)) (b : Bool) {r : Nat} (hr : r < ℓ) :
    prefBit (extPref ℓ α b) r = prefBit α r := by
  dsimp only [prefBit, extPref]
  cases b
  · simp
  · simp only [↓reduceIte]
    let a := α.val
    change Nat.testBit (a + 2 ^ ℓ) r = Nat.testBit a r
    have hmod : (a + 2 ^ ℓ) % 2 ^ (r + 1) = a % 2 ^ (r + 1) := by
      have hdvd : 2 ^ (r + 1) ∣ 2 ^ ℓ := Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hr)
      rcases hdvd with ⟨k, hk⟩
      rw [hk, Nat.add_mul_mod_self_left]
    have h1 := Nat.testBit_mod_two_pow a (r + 1) r
    have h2 := Nat.testBit_mod_two_pow (a + 2 ^ ℓ) (r + 1) r
    simp only [Nat.lt_succ_self, decide_true, Bool.true_and] at h1 h2
    rw [← h2, hmod, h1]

/-- Injectivity of `(α, b) ↦ extPref ℓ α b`. -/
theorem extPref_inj (ℓ : Nat) {α₁ α₂ : Fin (2 ^ ℓ)} {b₁ b₂ : Bool}
    (heq : extPref ℓ α₁ b₁ = extPref ℓ α₂ b₂) : α₁ = α₂ ∧ b₁ = b₂ := by
  have ha : shrPref ℓ (extPref ℓ α₁ b₁) = shrPref ℓ (extPref ℓ α₂ b₂) := congrArg (shrPref ℓ) heq
  have hb : prefBit (extPref ℓ α₁ b₁) ℓ = prefBit (extPref ℓ α₂ b₂) ℓ :=
    congrArg (fun x => prefBit x ℓ) heq
  rw [shrPref_extPref, shrPref_extPref] at ha
  rw [prefBit_extPref_self, prefBit_extPref_self] at hb
  exact ⟨ha, hb⟩

/-- Canonical index of the first clause of `F` falsified by `assignOfFin n β` when `F` is
unsatisfiable. -/
def falseClauseIdx {n : Nat} (F : CNF n) (hunsat : F.Unsatisfiable) (β : Fin (2 ^ n)) :
    Fin F.length :=
  have hpos : 0 < F.length := by
    by_contra h0
    have hnil : F = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)
    subst hnil
    have hev := hunsat (assignOfFin n β)
    simp [CNF.eval] at hev
  ((List.finRange F.length).find?
    (fun k => !F[k.val].eval (assignOfFin n β))).getD ⟨0, hpos⟩

/-- Every literal `lt ∈ F[falseClauseIdx F hunsat β]` evaluates to `false` under `assignOfFin n β`,
so `prefBit β lt.var.val = !lt.sign`. -/
theorem falseClauseIdx_lit_bit {n : Nat} (F : CNF n) (hunsat : F.Unsatisfiable)
    (β : Fin (2 ^ n)) {lt : Lit n} (hlt : lt ∈ F[(falseClauseIdx F hunsat β).val]) :
    prefBit β lt.var.val = !lt.sign := by
  have hex : ∃ k : Fin F.length,
      falseClauseIdx F hunsat β = k ∧ F[k.val].eval (assignOfFin n β) = false := by
    dsimp only [falseClauseIdx]
    rcases hf : (List.finRange F.length).find?
        (fun k => !F[k.val].eval (assignOfFin n β)) with _ | k
    · exfalso
      have hev := hunsat (assignOfFin n β)
      simp only [CNF.eval] at hev
      have hall : ∀ c ∈ F, c.eval (assignOfFin n β) = true := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        have hnone := List.find?_eq_none.mp hf ⟨i, hi⟩ (List.mem_finRange _)
        simpa using hnone
      rw [List.all_eq_true.mpr hall] at hev
      cases hev
    · exact ⟨k, by rw [hf, Option.getD_some], by simpa using List.find?_some hf⟩
  obtain ⟨k, heq, hcl⟩ := hex
  have hlt' : lt ∈ F[k.val] := by simpa [heq] using hlt
  simp only [Clause.eval, List.any_eq_false] at hcl
  have hl := hcl lt hlt'
  dsimp only [Lit.eval, assignOfFin] at hl
  cases hs : lt.sign <;> cases hp : prefBit β lt.var.val <;> simp_all

/-! ## Section 2: Multi-Layer Tensor `pigeonDanceReduce` and `InLayerBCF` -/

section AlgebraicLowerBounds

attribute [local instance] Classical.propDecidable

/-- Multi-layer functional-PHP variable index `⟨ℓ, j⟩` with `ℓ : Fin n` and
`j : Fin (2 ^ (ℓ.val + 1) * P)`. -/
abbrev LayerVar (n P : Nat) : Type :=
  Σ ℓ : Fin n, Fin (2 ^ (ℓ.val + 1) * P)

/-- Constructor injecting layer-`ℓ` variable `j` into `LayerVar n P`. -/
def mkLayerVar {n P : Nat} (ℓ : Fin n) (j : Fin (2 ^ (ℓ.val + 1) * P)) : LayerVar n P :=
  ⟨ℓ, j⟩

private theorem mkLayerVar_injective {n P : Nat} (ℓ : Fin n) :
    Function.Injective (mkLayerVar (n := n) (P := P) ℓ) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- Canonical algebra embedding of layer-`ℓ` polynomials into `MvPolynomial (LayerVar n P) K`. -/
noncomputable def layerEmbed (K : Type) [CommRing K] {n P : Nat} (ℓ : Fin n) :
    MvPolynomial (Fin (2 ^ (ℓ.val + 1) * P)) K →ₐ[K] MvPolynomial (LayerVar n P) K :=
  MvPolynomial.rename (mkLayerVar ℓ)

/-- Projection of a multi-layer exponent vector `μ : LayerVar n P →₀ Nat` onto layer `ℓ`. -/
noncomputable def layerProj {n P : Nat} (ℓ : Fin n) (μ : LayerVar n P →₀ Nat) :
    Fin (2 ^ (ℓ.val + 1) * P) →₀ Nat :=
  μ.comapDomain (mkLayerVar ℓ) (mkLayerVar_injective ℓ).injOn

@[simp] private theorem layerProj_apply {n P : Nat} (ℓ : Fin n) (μ : LayerVar n P →₀ Nat)
    (j : Fin (2 ^ (ℓ.val + 1) * P)) :
    layerProj ℓ μ j = μ ⟨ℓ, j⟩ := by
  simp [layerProj, mkLayerVar]

@[simp] private theorem layerProj_zero {n P : Nat} (ℓ : Fin n) :
    layerProj ℓ (0 : LayerVar n P →₀ Nat) = 0 := by
  ext j; simp

@[simp] private theorem layerProj_add {n P : Nat} (ℓ : Fin n)
    (μ₁ μ₂ : LayerVar n P →₀ Nat) :
    layerProj ℓ (μ₁ + μ₂) = layerProj ℓ μ₁ + layerProj ℓ μ₂ := by
  ext j; simp

private theorem layerProj_mapDomain_eq {n P : Nat} (ℓ : Fin n)
    (α : Fin (2 ^ (ℓ.val + 1) * P) →₀ Nat) :
    layerProj ℓ (α.mapDomain (mkLayerVar ℓ)) = α := by
  ext j
  simp only [layerProj_apply, Finsupp.mapDomain, Finsupp.sum]
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp [mkLayerVar]
  · intro k _ hne
    rw [Finsupp.single_eq_of_ne]
    intro e; exact hne (mkLayerVar_injective ℓ e.symm)
  · intro hj
    rw [Finsupp.notMem_support_iff.mp hj, Finsupp.single_zero]; rfl

private theorem layerProj_mapDomain_ne {n P : Nat} {ℓ₁ ℓ₂ : Fin n} (hne : ℓ₁ ≠ ℓ₂)
    (α : Fin (2 ^ (ℓ₁.val + 1) * P) →₀ Nat) :
    layerProj ℓ₂ (α.mapDomain (mkLayerVar ℓ₁)) = 0 := by
  ext j
  simp only [layerProj_apply, Finsupp.coe_zero, Pi.zero_apply]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨j', hj'⟩
  exact hne (congrArg Sigma.fst hj')

/-- Degree of `p : MvPolynomial (LayerVar n P) K` in variables of layer `ℓ : Fin n`. -/
noncomputable def layerDeg {K : Type} [CommRing K] {n P : Nat} (ℓ : Fin n)
    (p : MvPolynomial (LayerVar n P) K) : Nat :=
  p.support.sup fun μ => (layerProj ℓ μ).sum fun _ e => e

@[simp] private theorem layerDeg_zero {K : Type} [CommRing K] {n P : Nat} (ℓ : Fin n) :
    layerDeg ℓ (0 : MvPolynomial (LayerVar n P) K) = 0 := by
  simp [layerDeg]

private theorem mem_support_C_eq_zero_gen {σ K : Type} [CommRing K] {c : K} {μ : σ →₀ Nat}
    (hμ : μ ∈ (MvPolynomial.C c : MvPolynomial σ K).support) : μ = 0 := by
  by_contra hne
  have hc := MvPolynomial.mem_support_iff.mp hμ
  rw [MvPolynomial.coeff_C] at hc
  split_ifs at hc with h0
  · exact hne h0.symm
  · exact hc rfl

@[simp] private theorem layerDeg_C {K : Type} [CommRing K] {n P : Nat} (ℓ : Fin n) (c : K) :
    layerDeg ℓ (MvPolynomial.C c : MvPolynomial (LayerVar n P) K) = 0 := by
  dsimp only [layerDeg]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro μ hμ
  rw [mem_support_C_eq_zero_gen hμ]; simp

@[simp] private theorem layerDeg_one {K : Type} [CommRing K] {n P : Nat} (ℓ : Fin n) :
    layerDeg ℓ (1 : MvPolynomial (LayerVar n P) K) = 0 :=
  MvPolynomial.C_1 (R := K) (σ := LayerVar n P) ▸ layerDeg_C ℓ 1

private theorem layerDeg_add_le {K : Type} [CommRing K] {n P : Nat} (ℓ : Fin n)
    (p q : MvPolynomial (LayerVar n P) K) :
    layerDeg ℓ (p + q) ≤ max (layerDeg ℓ p) (layerDeg ℓ q) := by
  dsimp only [layerDeg]
  refine le_trans (Finset.sup_mono MvPolynomial.support_add) ?_
  rw [Finset.sup_union]

private theorem layerDeg_sum_le {K ι : Type} [CommRing K] {n P : Nat} (ℓ : Fin n)
    (s : Finset ι) (f : ι → MvPolynomial (LayerVar n P) K) :
    layerDeg ℓ (∑ i ∈ s, f i) ≤ s.sup fun i => layerDeg ℓ (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact le_trans (layerDeg_add_le ℓ _ _) (max_le (le_max_left _ _) (le_trans ih (le_max_right _ _)))

private theorem layerDeg_smul_le {K : Type} [CommRing K] {n P : Nat} (ℓ : Fin n)
    (c : K) (p : MvPolynomial (LayerVar n P) K) :
    layerDeg ℓ (c • p) ≤ layerDeg ℓ p :=
  Finset.sup_mono MvPolynomial.support_smul

private theorem layerDeg_mul_le {K : Type} [CommRing K] {n P : Nat} (ℓ : Fin n)
    (p q : MvPolynomial (LayerVar n P) K) :
    layerDeg ℓ (p * q) ≤ layerDeg ℓ p + layerDeg ℓ q := by
  dsimp only [layerDeg]
  apply Finset.sup_le
  intro μ hμ
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ) with ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩
  rw [layerProj_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.add_le_add
    (Finset.le_sup (f := fun ν => (layerProj ℓ ν).sum fun _ e => e) hμ₁)
    (Finset.le_sup (f := fun ν => (layerProj ℓ ν).sum fun _ e => e) hμ₂)

private theorem layerDeg_X {K : Type} [CommRing K] [Nontrivial K] {n P : Nat}
    (ℓ : Fin n) (v : LayerVar n P) :
    layerDeg ℓ (MvPolynomial.X v : MvPolynomial (LayerVar n P) K) =
      if v.1 = ℓ then 1 else 0 := by
  dsimp only [layerDeg]
  have hsupp : (MvPolynomial.X v : MvPolynomial (LayerVar n P) K).support = {Finsupp.single v 1} := by
    ext μ; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
  rw [hsupp, Finset.sup_singleton]
  rcases v with ⟨ℓ₀, j₀⟩
  by_cases h : ℓ₀ = ℓ
  · subst h
    have hproj : layerProj ℓ₀ (Finsupp.single ⟨ℓ₀, j₀⟩ 1) = Finsupp.single j₀ 1 := by
      ext j; simp [Finsupp.single_apply]
    simp [hproj]
  · have hproj : layerProj ℓ (Finsupp.single ⟨ℓ₀, j₀⟩ 1) = 0 := by
      ext j; simp [h]
    simp [h, hproj]

private theorem layerDeg_layerEmbed_le {K : Type} [CommRing K] {n P : Nat}
    (ℓ₁ ℓ₂ : Fin n) (p : MvPolynomial (Fin (2 ^ (ℓ₁.val + 1) * P)) K) :
    layerDeg ℓ₂ (layerEmbed K ℓ₁ p) ≤ if ℓ₁ = ℓ₂ then p.totalDegree else 0 := by
  dsimp only [layerDeg, layerEmbed]
  rw [MvPolynomial.support_rename_of_injective (mkLayerVar_injective ℓ₁)]
  apply Finset.sup_le
  intro μ hμ
  rcases Finset.mem_image.mp hμ with ⟨α, hα, rfl⟩
  by_cases h : ℓ₁ = ℓ₂
  · subst h
    simp only [↓reduceIte, layerProj_mapDomain_eq]
    exact Finset.le_sup (f := fun ν : Fin (2 ^ (ℓ₁.val + 1) * P) →₀ Nat => ν.sum fun _ e => e) hα
  · simp [h, layerProj_mapDomain_ne h]

private theorem support_layerProj_zero_of_layerDeg_zero {K : Type} [CommRing K] {n P : Nat}
    {ℓ : Fin n} {p : MvPolynomial (LayerVar n P) K} (h0 : layerDeg ℓ p = 0) :
    ∀ μ ∈ p.support, layerProj ℓ μ = 0 := by
  intro μ hμ
  have hsum0 : ((layerProj ℓ μ).sum fun _ e => e) = 0 := by
    have hle : ((layerProj ℓ μ).sum fun _ e => e) ≤ layerDeg ℓ p :=
      Finset.le_sup (f := fun ν => (layerProj ℓ ν).sum fun _ e => e) hμ
    omega
  ext j
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hne
  have hj_mem : j ∈ (layerProj ℓ μ).support := Finsupp.mem_support_iff.mpr hne
  have hle := Finset.single_le_sum (f := fun k => layerProj ℓ μ k)
    (fun _ _ => Nat.zero_le _) hj_mem
  change layerProj ℓ μ j ≤ (layerProj ℓ μ).sum (fun _ e => e) at hle
  omega

/-- Action of `multiPigeonReduce` on a single basis monomial `monomial μ 1`. -/
noncomputable def multiPigeonReduceMono (K : Type) [Field K] (n P d : Nat)
    (μ : LayerVar n P →₀ Nat) : MvPolynomial (LayerVar n P) K :=
  ∏ ℓ : Fin n,
    layerEmbed K ℓ
      (pigeonDanceReduce K (2 ^ (ℓ.val + 1)) P d (MvPolynomial.monomial (layerProj ℓ μ) 1))

/-- Multi-layer tensor lifting of Razborov's `pigeonDanceReduce` operator across all `n` layers. -/
noncomputable def multiPigeonReduce (K : Type) [Field K] (n P d : Nat) :
    MvPolynomial (LayerVar n P) K →ₗ[K] MvPolynomial (LayerVar n P) K where
  toFun p := p.support.sum fun μ => p.coeff μ • multiPigeonReduceMono K n P d μ
  map_add' p q := by
    have hp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hq : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hpq : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    rw [Finset.sum_subset hpq (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, zero_smul]),
      Finset.sum_subset hp (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, zero_smul]),
      Finset.sum_subset hq (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, zero_smul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hadd := DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) e
    change (p + q).coeff e = p.coeff e + q.coeff e at hadd
    rw [hadd, add_smul]
  map_smul' a p := by
    have hsub : (a • p).support ⊆ p.support := fun _ h => MvPolynomial.support_smul h
    rw [RingHom.id_apply, Finset.smul_sum, Finset.sum_subset hsub
      (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, zero_smul])]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

/-- Value of `multiPigeonReduce` on a single monomial `MvPolynomial.monomial μ c`. -/
@[simp] theorem multiPigeonReduce_monomial (K : Type) [Field K] (n P d : Nat)
    (μ : LayerVar n P →₀ Nat) (c : K) :
    multiPigeonReduce K n P d (MvPolynomial.monomial μ c) =
      c • multiPigeonReduceMono K n P d μ := by
  change (MvPolynomial.monomial μ c).support.sum
      (fun ν => (MvPolynomial.monomial μ c).coeff ν • multiPigeonReduceMono K n P d ν) =
    c • multiPigeonReduceMono K n P d μ
  by_cases hc : c = 0
  · subst hc; simp
  · simp [MvPolynomial.support_monomial, hc, MvPolynomial.coeff_monomial]

/-- `multiPigeonReduce K n P d 1 = 1` whenever `2 * d ≤ P`. -/
theorem multiPigeonReduce_one (K : Type) [Field K] {n P d : Nat} (hd : 2 * d ≤ P) :
    multiPigeonReduce K n P d 1 = 1 := by
  have h1 : (1 : MvPolynomial (LayerVar n P) K) = MvPolynomial.monomial 0 1 := rfl
  rw [h1, multiPigeonReduce_monomial, one_smul]
  dsimp only [multiPigeonReduceMono]
  apply Finset.prod_eq_one
  intro ℓ _
  rw [layerProj_zero]
  change layerEmbed K ℓ (pigeonDanceReduce K (2 ^ (ℓ.val + 1)) P d 1) = 1
  rw [pigeonDanceReduce_one K hd, map_one]

/-- Single-layer idempotence `R_d (R_d p) = R_d p` when `2 * d ≤ P`. -/
theorem pigeonDanceReduce_idemp (K : Type) [Field K] {m P d : Nat} (hd : 2 * d ≤ P)
    (p : MvPolynomial (Fin (m * P)) K) :
    pigeonDanceReduce K m P d (pigeonDanceReduce K m P d p) = pigeonDanceReduce K m P d p := by
  nth_rw 1 [pigeonDanceReduce]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, toPartialInjPoly_pigeonDanceReduce,
    pigeonDanceReducePoly_eq_self_of_mem_compSpace K hd (pigeonDanceReducePoly_mem_compSpace K _)]
  rfl

/-- Every output of `multiPigeonReduce K n P d` has per-layer degree at most `d` in every layer. -/
theorem layerDeg_multiPigeonReduce_le (K : Type) [Field K] (n P d : Nat) (ℓ : Fin n)
    (p : MvPolynomial (LayerVar n P) K) :
    layerDeg ℓ (multiPigeonReduce K n P d p) ≤ d := by
  nth_rw 1 [MvPolynomial.as_sum p]
  rw [map_sum]
  refine le_trans (layerDeg_sum_le ℓ p.support _) (Finset.sup_le fun μ _ => ?_)
  rw [multiPigeonReduce_monomial]
  refine le_trans (layerDeg_smul_le ℓ _ _) ?_
  dsimp only [multiPigeonReduceMono]
  have hprod : ∀ S : Finset (Fin n),
      layerDeg ℓ (∏ idx ∈ S, layerEmbed K idx
        (pigeonDanceReduce K (2 ^ (idx.val + 1)) P d (MvPolynomial.monomial (layerProj idx μ) 1))) ≤
        if ℓ ∈ S then d else 0 := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        refine le_trans (layerDeg_mul_le ℓ _ _) ?_
        have ha_deg := layerDeg_layerEmbed_le a ℓ
          (pigeonDanceReduce K (2 ^ (a.val + 1)) P d (MvPolynomial.monomial (layerProj a μ) 1))
        have htot := pigeonDanceReduce_totalDegree_le K (2 ^ (a.val + 1)) P d
          (MvPolynomial.monomial (layerProj a μ) 1)
        by_cases haℓ : a = ℓ
        · subst haℓ
          simp only [↓reduceIte, ha, Finset.mem_insert_self] at ha_deg ih ⊢
          omega
        · have hmem_iff : (ℓ ∈ insert a t) ↔ (ℓ ∈ t) := by simp [Ne.symm haℓ]
          simp only [haℓ, ↓reduceIte, hmem_iff] at ha_deg ⊢
          omega
  simpa using hprod Finset.univ

/-- Factorization of `multiPigeonReduce` across a single layer `ℓ₀` and any polynomial `B`
containing no layer-`ℓ₀` variables (`2 * d ≤ P`). -/
theorem multiPigeonReduce_layer_mul_disjoint (K : Type) [Field K] {n P d : Nat}
    (hd : 2 * d ≤ P) (ℓ₀ : Fin n)
    (A : MvPolynomial (Fin (2 ^ (ℓ₀.val + 1) * P)) K)
    {B : MvPolynomial (LayerVar n P) K}
    (hB : ∀ ν ∈ B.support, layerProj ℓ₀ ν = 0) :
    multiPigeonReduce K n P d (layerEmbed K ℓ₀ A * B) =
      layerEmbed K ℓ₀ (pigeonDanceReduce K (2 ^ (ℓ₀.val + 1)) P d A) *
        multiPigeonReduce K n P d B := by
  have hmono : ∀ (α : Fin (2 ^ (ℓ₀.val + 1) * P) →₀ Nat) (ν : LayerVar n P →₀ Nat),
      layerProj ℓ₀ ν = 0 →
      multiPigeonReduce K n P d
        (layerEmbed K ℓ₀ (MvPolynomial.monomial α 1) * MvPolynomial.monomial ν 1) =
      layerEmbed K ℓ₀ (pigeonDanceReduce K (2 ^ (ℓ₀.val + 1)) P d (MvPolynomial.monomial α 1)) *
        multiPigeonReduce K n P d (MvPolynomial.monomial ν 1) := by
    intro α ν hν0
    dsimp only [layerEmbed]
    rw [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      multiPigeonReduce_monomial, multiPigeonReduce_monomial, one_smul, one_smul]
    dsimp only [multiPigeonReduceMono, layerEmbed]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀)]
    have hℓ₀_proj : layerProj ℓ₀ (α.mapDomain (mkLayerVar ℓ₀) + ν) = α := by
      rw [layerProj_add, layerProj_mapDomain_eq, hν0, add_zero]
    have hν_one : MvPolynomial.rename (mkLayerVar ℓ₀)
        (pigeonDanceReduce K (2 ^ (ℓ₀.val + 1)) P d (MvPolynomial.monomial (layerProj ℓ₀ ν) 1)) = 1 := by
      rw [hν0]
      change MvPolynomial.rename (mkLayerVar ℓ₀) (pigeonDanceReduce K (2 ^ (ℓ₀.val + 1)) P d 1) = 1
      rw [pigeonDanceReduce_one K hd, map_one]
    rw [hℓ₀_proj, hν_one, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    have hne : ℓ₀ ≠ ℓ := (Finset.ne_of_mem_erase hℓ).symm
    rw [layerProj_add, layerProj_mapDomain_ne hne, zero_add]
  let Asum := ∑ α ∈ A.support, MvPolynomial.monomial α (A.coeff α)
  let Bsum := ∑ ν ∈ B.support, MvPolynomial.monomial ν (B.coeff ν)
  have hAs : A = Asum := MvPolynomial.as_sum A
  have hBs : B = Bsum := MvPolynomial.as_sum B
  rw [hAs, hBs]
  dsimp only [Asum, Bsum]
  conv_lhs => rw [map_sum, Finset.sum_mul, map_sum]
  conv_rhs => rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  conv_lhs => rw [Finset.mul_sum, map_sum]
  conv_rhs => rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hscA : MvPolynomial.monomial α (A.coeff α) = A.coeff α • MvPolynomial.monomial α 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hscB : MvPolynomial.monomial ν (B.coeff ν) = B.coeff ν • MvPolynomial.monomial ν 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hscA, hscB]
  simp only [AlgHom.map_smul_of_tower, LinearMap.map_smul, smul_mul_smul_comm]
  rw [hmono α ν (hB ν hν)]

private theorem layerDeg_prod_layerEmbed_eq_zero {K : Type} [CommRing K] {n P : Nat}
    (ℓ₀ : Fin n) (U : Finset (Fin n)) (hni : ℓ₀ ∉ U)
    (Q : (ℓ : Fin n) → MvPolynomial (Fin (2 ^ (ℓ.val + 1) * P)) K) :
    layerDeg ℓ₀ (∏ ℓ ∈ U, layerEmbed K ℓ (Q ℓ)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  induction U using Finset.induction with
  | empty => simp
  | @insert a R ha ihR =>
      rw [Finset.prod_insert ha]
      have hne : a ≠ ℓ₀ := fun he => hni (he ▸ Finset.mem_insert_self _ _)
      have h1 := layerDeg_layerEmbed_le a ℓ₀ (Q a)
      simp only [hne, ↓reduceIte] at h1
      have h2 := ihR (fun hm => hni (Finset.mem_insert_of_mem hm))
      have h3 := layerDeg_mul_le ℓ₀ (layerEmbed K a (Q a)) (∏ ℓ ∈ R, layerEmbed K ℓ (Q ℓ))
      omega

/-- `multiPigeonReduce` distributes over products of layer-embedded polynomials on any subset of
layers `S : Finset (Fin n)` (`2 * d ≤ P`). -/
theorem multiPigeonReduce_prod_layers (K : Type) [Field K] {n P d : Nat} (hd : 2 * d ≤ P)
    (S : Finset (Fin n))
    (Q : (ℓ : Fin n) → MvPolynomial (Fin (2 ^ (ℓ.val + 1) * P)) K) :
    multiPigeonReduce K n P d (∏ ℓ ∈ S, layerEmbed K ℓ (Q ℓ)) =
      ∏ ℓ ∈ S, layerEmbed K ℓ (pigeonDanceReduce K (2 ^ (ℓ.val + 1)) P d (Q ℓ)) := by
  induction S using Finset.induction with
  | empty => simp [multiPigeonReduce_one K hd]
  | @insert ℓ₀ T hnot ih =>
      rw [Finset.prod_insert hnot, Finset.prod_insert hnot,
        multiPigeonReduce_layer_mul_disjoint K hd ℓ₀ (Q ℓ₀)
          (support_layerProj_zero_of_layerDeg_zero
            (layerDeg_prod_layerEmbed_eq_zero ℓ₀ T hnot Q)), ih]

private theorem monomial_eq_layer_split (K : Type) [CommRing K] {n P : Nat}
    (ℓ₀ : Fin n) (μ : LayerVar n P →₀ Nat) :
    (MvPolynomial.monomial μ 1 : MvPolynomial (LayerVar n P) K) =
      layerEmbed K ℓ₀ (MvPolynomial.monomial (layerProj ℓ₀ μ) 1) *
        ∏ ℓ ∈ Finset.univ.erase ℓ₀, layerEmbed K ℓ (MvPolynomial.monomial (layerProj ℓ μ) 1) := by
  rw [Finset.mul_prod_erase Finset.univ
    (fun ℓ : Fin n => layerEmbed K ℓ (MvPolynomial.monomial (layerProj ℓ μ) 1))
    (Finset.mem_univ ℓ₀)]
  have hprod : ∀ S : Finset (Fin n),
      (∏ ℓ ∈ S, layerEmbed K ℓ (MvPolynomial.monomial (layerProj ℓ μ) (1 : K))) =
        MvPolynomial.monomial (∑ ℓ ∈ S, (layerProj ℓ μ).mapDomain (mkLayerVar ℓ)) 1 := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
        dsimp only [layerEmbed]
        rw [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hprod Finset.univ]
  apply congrArg fun ν => MvPolynomial.monomial ν (1 : K)
  ext ⟨ℓ₁, j₁⟩
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single ℓ₁]
  · have heq := DFunLike.congr_fun (layerProj_mapDomain_eq ℓ₁ (layerProj ℓ₁ μ)) j₁
    simpa using heq.symm
  · intro b _ hne
    have hz := DFunLike.congr_fun (layerProj_mapDomain_ne hne (layerProj b μ)) j₁
    simpa using hz
  · intro h; exact absurd (Finset.mem_univ ℓ₁) h

/-- Multi-layer low-degree variable multiplication closure (`2 * d ≤ P`, `layerDeg v.1 G < d`). -/
theorem multiPigeonReduce_mul_X (K : Type) [Field K] {n P d : Nat} (hd : 2 * d ≤ P)
    (v : LayerVar n P) {G : MvPolynomial (LayerVar n P) K} (hG : layerDeg v.1 G < d) :
    multiPigeonReduce K n P d (MvPolynomial.X v * G) =
      multiPigeonReduce K n P d (MvPolynomial.X v * multiPigeonReduce K n P d G) := by
  rcases v with ⟨ℓ₀, j₀⟩
  change layerDeg ℓ₀ G < d at hG
  have hX : (MvPolynomial.X ⟨ℓ₀, j₀⟩ : MvPolynomial (LayerVar n P) K) =
      layerEmbed K ℓ₀ (MvPolynomial.X j₀) := by
    simp [layerEmbed, mkLayerVar]
  let Gsum := ∑ μ ∈ G.support, MvPolynomial.monomial μ (G.coeff μ)
  have hGsum : G = Gsum := MvPolynomial.as_sum G
  conv_lhs => rw [hGsum]
  conv_rhs => rw [hGsum]
  dsimp only [Gsum]
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hsc : MvPolynomial.monomial μ (G.coeff μ) = G.coeff μ • MvPolynomial.monomial μ 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsc, mul_smul_comm, map_smul, map_smul, mul_smul_comm, map_smul]
  congr 1
  have hμ_deg : (MvPolynomial.monomial (layerProj ℓ₀ μ) (1 : K)).totalDegree < d := by
    have hle1 : (MvPolynomial.monomial (layerProj ℓ₀ μ) (1 : K)).totalDegree ≤
        ((layerProj ℓ₀ μ).sum fun _ e => e) :=
      MvPolynomial.totalDegree_monomial_le (layerProj ℓ₀ μ) (c := (1 : K))
    have hle2 : ((layerProj ℓ₀ μ).sum fun _ e => e) ≤ layerDeg ℓ₀ G :=
      Finset.le_sup (f := fun ν => (layerProj ℓ₀ ν).sum fun _ e => e) hμ
    omega
  let restProd : MvPolynomial (LayerVar n P) K :=
    ∏ ℓ ∈ Finset.univ.erase ℓ₀, layerEmbed K ℓ (MvPolynomial.monomial (layerProj ℓ μ) 1)
  let restRed : MvPolynomial (LayerVar n P) K :=
    ∏ ℓ ∈ Finset.univ.erase ℓ₀,
      layerEmbed K ℓ (pigeonDanceReduce K (2 ^ (ℓ.val + 1)) P d
        (MvPolynomial.monomial (layerProj ℓ μ) 1))
  have hrest_deg0 : layerDeg ℓ₀ restProd = 0 :=
    layerDeg_prod_layerEmbed_eq_zero ℓ₀ _ (Finset.notMem_erase ℓ₀ _) _
  have hred_deg0 : layerDeg ℓ₀ restRed = 0 :=
    layerDeg_prod_layerEmbed_eq_zero ℓ₀ _ (Finset.notMem_erase ℓ₀ _) _
  have hrest_red_eq : multiPigeonReduce K n P d restProd = restRed :=
    multiPigeonReduce_prod_layers K hd (Finset.univ.erase ℓ₀)
      (fun ℓ => MvPolynomial.monomial (layerProj ℓ μ) 1)
  have hred_idemp : multiPigeonReduce K n P d restRed = restRed := by
    dsimp only [restRed]
    rw [multiPigeonReduce_prod_layers K hd]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    rw [pigeonDanceReduce_idemp K hd]
  have hsplit := monomial_eq_layer_split K ℓ₀ μ
  have hmono_red : multiPigeonReduce K n P d (MvPolynomial.monomial μ 1) =
      layerEmbed K ℓ₀ (pigeonDanceReduce K (2 ^ (ℓ₀.val + 1)) P d
        (MvPolynomial.monomial (layerProj ℓ₀ μ) 1)) * restRed := by
    rw [multiPigeonReduce_monomial, one_smul]
    dsimp only [multiPigeonReduceMono, restRed]
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀)).symm
  conv_lhs =>
    rw [hX, hsplit, ← mul_assoc, ← map_mul,
      multiPigeonReduce_layer_mul_disjoint K hd ℓ₀ _
        (support_layerProj_zero_of_layerDeg_zero hrest_deg0),
      hrest_red_eq, pigeonDanceReduce_mul_X K hd j₀ hμ_deg]
  conv_rhs =>
    rw [hX, hmono_red, ← mul_assoc, ← map_mul,
      multiPigeonReduce_layer_mul_disjoint K hd ℓ₀ _
        (support_layerProj_zero_of_layerDeg_zero hred_deg0),
      hred_idemp]

/-- Inductive ideal predicate generated by Boolean, hole-collision, and pigeon-functionality
polynomials across all layers `ℓ : Fin n`. -/
inductive InLayerBCF (K : Type) [CommRing K] (n P : Nat) :
    MvPolynomial (LayerVar n P) K → Prop where
  | zero : InLayerBCF K n P 0
  | add {p q} : InLayerBCF K n P p → InLayerBCF K n P q → InLayerBCF K n P (p + q)
  | neg {p} : InLayerBCF K n P p → InLayerBCF K n P (-p)
  | mul_left (g) {p} : InLayerBCF K n P p → InLayerBCF K n P (g * p)
  | mul_right {p} (g) : InLayerBCF K n P p → InLayerBCF K n P (p * g)
  | boolAx (v : LayerVar n P) :
      InLayerBCF K n P (MvPolynomial.X v ^ 2 - MvPolynomial.X v)
  | colAx (ℓ : Fin n) {i₁ i₂ : Fin (2 ^ (ℓ.val + 1))} (hne : i₁ ≠ i₂) (h : Fin P) :
      InLayerBCF K n P
        (MvPolynomial.X ⟨ℓ, phpVarIdx (2 ^ (ℓ.val + 1)) P i₁ h⟩ *
          MvPolynomial.X ⟨ℓ, phpVarIdx (2 ^ (ℓ.val + 1)) P i₂ h⟩)
  | funcAx (ℓ : Fin n) (i : Fin (2 ^ (ℓ.val + 1))) {h₁ h₂ : Fin P} (hne : h₁ ≠ h₂) :
      InLayerBCF K n P
        (MvPolynomial.X ⟨ℓ, phpVarIdx (2 ^ (ℓ.val + 1)) P i h₁⟩ *
          MvPolynomial.X ⟨ℓ, phpVarIdx (2 ^ (ℓ.val + 1)) P i h₂⟩)

private theorem InLayerBCF.sub {K : Type} [CommRing K] {n P : Nat}
    {p q : MvPolynomial (LayerVar n P) K}
    (hp : InLayerBCF K n P p) (hq : InLayerBCF K n P q) :
    InLayerBCF K n P (p - q) :=
  sub_eq_add_neg p q ▸ InLayerBCF.add hp (InLayerBCF.neg hq)

private theorem InLayerBCF.smul {K : Type} [CommRing K] {n P : Nat} (c : K)
    {p : MvPolynomial (LayerVar n P) K} (hp : InLayerBCF K n P p) :
    InLayerBCF K n P (c • p) := by
  rw [← MvPolynomial.C_mul']
  exact InLayerBCF.mul_left (MvPolynomial.C c) hp

private theorem InLayerBCF.sum {K ι : Type} [CommRing K] {n P : Nat} (s : Finset ι)
    (f : ι → MvPolynomial (LayerVar n P) K)
    (hf : ∀ i ∈ s, InLayerBCF K n P (f i)) :
    InLayerBCF K n P (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simpa using InLayerBCF.zero
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact InLayerBCF.add (hf a (Finset.mem_insert_self a t))
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- `multiPigeonReduce` annihilates every polynomial in `InLayerBCF K n P` at *all* degrees
(`2 * d ≤ P`). -/
theorem multiPigeonReduce_eq_zero_of_inLayerBCF (K : Type) [Field K] {n P d : Nat}
    (hd : 2 * d ≤ P) {p : MvPolynomial (LayerVar n P) K} (hp : InLayerBCF K n P p) :
    multiPigeonReduce K n P d p = 0 := by
  have hsingle : ∀ (ℓ₀ : Fin n) (gen : MvPolynomial (Fin (2 ^ (ℓ₀.val + 1) * P)) K),
      (∀ g : MvPolynomial (Fin (2 ^ (ℓ₀.val + 1) * P)) K,
        toPartialInjPoly (gen * g) = 0) →
      ∀ G : MvPolynomial (LayerVar n P) K,
        multiPigeonReduce K n P d (G * layerEmbed K ℓ₀ gen) = 0 := by
    intro ℓ₀ gen hgen G
    nth_rw 1 [MvPolynomial.as_sum G]
    rw [Finset.sum_mul, map_sum]
    apply Finset.sum_eq_zero
    intro μ _
    have hsc : MvPolynomial.monomial μ (G.coeff μ) = G.coeff μ • MvPolynomial.monomial μ 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsc, smul_mul_assoc, map_smul]
    suffices hz : multiPigeonReduce K n P d (layerEmbed K ℓ₀ gen * MvPolynomial.monomial μ 1) = 0 by
      rw [mul_comm, hz, smul_zero]
    rw [monomial_eq_layer_split K ℓ₀ μ, ← mul_assoc, ← map_mul,
      multiPigeonReduce_layer_mul_disjoint K hd ℓ₀ _
        (support_layerProj_zero_of_layerDeg_zero
          (layerDeg_prod_layerEmbed_eq_zero ℓ₀ _ (Finset.notMem_erase ℓ₀ _) _))]
    have hpdr0 : pigeonDanceReduce K (2 ^ (ℓ₀.val + 1)) P d
        (gen * MvPolynomial.monomial (layerProj ℓ₀ μ) 1) = 0 := by
      simp [pigeonDanceReduce, hgen (MvPolynomial.monomial (layerProj ℓ₀ μ) 1)]
    rw [hpdr0, map_zero, zero_mul]
  have hall : ∀ {x : MvPolynomial (LayerVar n P) K}, InLayerBCF K n P x →
      ∀ G : MvPolynomial (LayerVar n P) K, multiPigeonReduce K n P d (G * x) = 0 := by
    intro x hx
    induction hx with
    | zero => intro G; rw [mul_zero, map_zero]
    | add _ _ ih1 ih2 => intro G; rw [mul_add, map_add, ih1 G, ih2 G, add_zero]
    | neg _ ih => intro G; rw [mul_neg, map_neg, ih G, neg_zero]
    | mul_left g _ ih => intro G; rw [← mul_assoc]; exact ih (G * g)
    | mul_right g _ ih => intro G; rw [mul_comm _ g, ← mul_assoc]; exact ih (G * g)
    | boolAx v =>
        intro G; rcases v with ⟨ℓ₀, j₀⟩
        have hemb : (MvPolynomial.X ⟨ℓ₀, j₀⟩ ^ 2 - MvPolynomial.X ⟨ℓ₀, j₀⟩ :
            MvPolynomial (LayerVar n P) K) =
            layerEmbed K ℓ₀ (MvPolynomial.X j₀ ^ 2 - MvPolynomial.X j₀) := by
          simp [layerEmbed, mkLayerVar]
        rw [hemb]
        refine hsingle ℓ₀ _ (fun g => ?_) G
        rw [sub_mul, map_sub, sq, mul_assoc, PNP.PigeonDance.toPartialInjPoly_X_var_mul,
          PNP.PigeonDance.toPartialInjPoly_X_var_mul, mulVar_idemp, sub_self]
    | @colAx ℓ₀ i₁ i₂ hne h =>
        intro G
        have hemb : (MvPolynomial.X ⟨ℓ₀, phpVarIdx (2 ^ (ℓ₀.val + 1)) P i₁ h⟩ *
            MvPolynomial.X ⟨ℓ₀, phpVarIdx (2 ^ (ℓ₀.val + 1)) P i₂ h⟩ :
            MvPolynomial (LayerVar n P) K) =
            layerEmbed K ℓ₀ (MvPolynomial.X (phpVarIdx (2 ^ (ℓ₀.val + 1)) P i₁ h) *
              MvPolynomial.X (phpVarIdx (2 ^ (ℓ₀.val + 1)) P i₂ h)) := by
          simp [layerEmbed, mkLayerVar]
        rw [hemb]
        refine hsingle ℓ₀ _ (fun g => ?_) G
        rw [mul_assoc, PNP.PigeonDance.toPartialInjPoly_X_mul,
          PNP.PigeonDance.toPartialInjPoly_X_mul, mulVar_col_zero hne]
    | @funcAx ℓ₀ i h₁ h₂ hne =>
        intro G
        have hemb : (MvPolynomial.X ⟨ℓ₀, phpVarIdx (2 ^ (ℓ₀.val + 1)) P i h₁⟩ *
            MvPolynomial.X ⟨ℓ₀, phpVarIdx (2 ^ (ℓ₀.val + 1)) P i h₂⟩ :
            MvPolynomial (LayerVar n P) K) =
            layerEmbed K ℓ₀ (MvPolynomial.X (phpVarIdx (2 ^ (ℓ₀.val + 1)) P i h₁) *
              MvPolynomial.X (phpVarIdx (2 ^ (ℓ₀.val + 1)) P i h₂)) := by
          simp [layerEmbed, mkLayerVar]
        rw [hemb]
        refine hsingle ℓ₀ _ (fun g => ?_) G
        rw [mul_assoc, PNP.PigeonDance.toPartialInjPoly_X_mul,
          PNP.PigeonDance.toPartialInjPoly_X_mul, mulVar_func_zero i hne]
  simpa only [one_mul] using hall hp 1

private theorem pigeonDanceReduce_monomial_mul_fphpPigeon (K : Type) [Field K] {m P d : Nat}
    (hd1 : 1 ≤ d) (hd : 2 * d ≤ P) (i : Fin m) :
    ∀ (k : Nat), k < d → ∀ (α : Fin (m * P) →₀ Nat), (α.sum fun _ e => e) = k →
      pigeonDanceReduce K m P d
        (MvPolynomial.monomial α 1 * (fphpPigeonCircuit K m P i).toMvPoly) = 0
  | 0, _, α, hsum => by
      have hα0 : α = 0 := by
        ext v
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        by_contra hne
        have hv : v ∈ α.support := Finsupp.mem_support_iff.mpr hne
        have hle := Finset.single_le_sum (f := fun u => α u) (fun _ _ => Nat.zero_le _) hv
        change α v ≤ α.sum (fun _ e => e) at hle
        omega
      subst hα0
      change pigeonDanceReduce K m P d (1 * (fphpPigeonCircuit K m P i).toMvPoly) = 0
      rw [one_mul]
      exact pigeonDanceReduce_fphpPigeon K hd1 hd i
  | k + 1, hlt, α, hsum => by
      have hne : α.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h0 : α = 0 := Finsupp.support_eq_empty.mp hemp
        subst h0; simp at hsum
      obtain ⟨v, hv⟩ := hne
      have hv_pos : 1 ≤ α v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      let β : Fin (m * P) →₀ Nat := α - Finsupp.single v 1
      have hα_eq : α = Finsupp.single v 1 + β := by
        ext u
        simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases huv : v = u
        · subst huv; simp [hv_pos]
        · simp [huv]
      have hβ_sum : (β.sum fun _ e => e) = k := by
        have h1 : (α.sum fun _ e => e) = 1 + (β.sum fun _ e => e) := by
          rw [hα_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        omega
      have hmono_eq : (MvPolynomial.monomial α 1 : MvPolynomial (Fin (m * P)) K) =
          MvPolynomial.X v * MvPolynomial.monomial β 1 := by
        rw [hα_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      have hdeg_lt :
          (MvPolynomial.monomial β 1 * (fphpPigeonCircuit K m P i).toMvPoly).totalDegree < d := by
        refine lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) ?_
        have hd_b : (MvPolynomial.monomial β (1 : K)).totalDegree ≤ k := by
          have h := MvPolynomial.totalDegree_monomial_le β (c := (1 : K))
          change (MvPolynomial.monomial β (1 : K)).totalDegree ≤ β.sum (fun _ e => e) at h
          omega
        have hd_p := totalDegree_fphpPigeonCircuit_le (R := K) m P i
        omega
      rw [hmono_eq, mul_assoc, pigeonDanceReduce_mul_X K hd v hdeg_lt,
        pigeonDanceReduce_monomial_mul_fphpPigeon K hd1 hd i k (by omega) β hβ_sum,
        mul_zero, map_zero]

/-- `multiPigeonReduce` annihilates `Q * layerEmbed K ℓ₀ (fphpPigeonCircuit ...)` whenever `1 ≤ d`,
`2 * d ≤ P`, and `layerDeg ℓ₀ Q < d`. -/
theorem multiPigeonReduce_mul_fphpPigeon_zero (K : Type) [Field K] {n P d : Nat}
    (hd1 : 1 ≤ d) (hd : 2 * d ≤ P) (ℓ₀ : Fin n) (i : Fin (2 ^ (ℓ₀.val + 1)))
    {Q : MvPolynomial (LayerVar n P) K} (hQ : layerDeg ℓ₀ Q < d) :
    multiPigeonReduce K n P d
      (Q * layerEmbed K ℓ₀ (fphpPigeonCircuit K (2 ^ (ℓ₀.val + 1)) P i).toMvPoly) = 0 := by
  nth_rw 1 [MvPolynomial.as_sum Q]
  rw [Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro μ hμ
  have hsc : MvPolynomial.monomial μ (Q.coeff μ) = Q.coeff μ • MvPolynomial.monomial μ 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsc, smul_mul_assoc, map_smul]
  suffices hz : multiPigeonReduce K n P d
      (MvPolynomial.monomial μ 1 *
        layerEmbed K ℓ₀ (fphpPigeonCircuit K (2 ^ (ℓ₀.val + 1)) P i).toMvPoly) = 0 by
    rw [hz, smul_zero]
  have hk_lt : ((layerProj ℓ₀ μ).sum fun _ e => e) < d :=
    lt_of_le_of_lt (Finset.le_sup (f := fun ν => (layerProj ℓ₀ ν).sum fun _ e => e) hμ) hQ
  rw [monomial_eq_layer_split K ℓ₀ μ, mul_right_comm, ← map_mul,
    multiPigeonReduce_layer_mul_disjoint K hd ℓ₀ _
      (support_layerProj_zero_of_layerDeg_zero
        (layerDeg_prod_layerEmbed_eq_zero ℓ₀ _ (Finset.notMem_erase ℓ₀ _) _)),
    pigeonDanceReduce_monomial_mul_fphpPigeon K hd1 hd i _ hk_lt _ rfl,
    map_zero, zero_mul]

/-! ## Section 3: Prefix-Indicator Algebraic Substitution `trSubstHom` -/

/-- Multiplying by `X v` preserves `multiPigeonReduce = 0` when `layerDeg v.1 H < d` (`2 * d ≤ P`). -/
theorem multiPigeonReduce_mul_X_zero (K : Type) [Field K] {n P d : Nat} (hd : 2 * d ≤ P)
    (v : LayerVar n P) {H : MvPolynomial (LayerVar n P) K}
    (hdeg : layerDeg v.1 H < d) (h0 : multiPigeonReduce K n P d H = 0) :
    multiPigeonReduce K n P d (MvPolynomial.X v * H) = 0 := by
  rw [multiPigeonReduce_mul_X K hd v hdeg, h0, mul_zero, map_zero]

/-- Multiplying by `X u₁ * X u₂` preserves `multiPigeonReduce = 0` when `layerDeg ℓ H + 2 ≤ d`
in all layers (`2 * d ≤ P`). -/
theorem multiPigeonReduce_mul_two_X_zero (K : Type) [Field K] {n P d : Nat} (hd : 2 * d ≤ P)
    (u₁ u₂ : LayerVar n P) {H : MvPolynomial (LayerVar n P) K}
    (hdeg : ∀ ℓ : Fin n, layerDeg ℓ H + 2 ≤ d) (h0 : multiPigeonReduce K n P d H = 0) :
    multiPigeonReduce K n P d ((MvPolynomial.X u₁ * MvPolynomial.X u₂) * H) = 0 := by
  rw [mul_assoc]
  have hd2 : layerDeg u₂.1 H < d := by have := hdeg u₂.1; omega
  have hz2 : multiPigeonReduce K n P d (MvPolynomial.X u₂ * H) = 0 :=
    multiPigeonReduce_mul_X_zero K hd u₂ hd2 h0
  have hd1 : layerDeg u₁.1 (MvPolynomial.X u₂ * H) < d := by
    have hle := layerDeg_mul_le u₁.1 (MvPolynomial.X u₂) H
    have hx := layerDeg_X (K := K) u₁.1 u₂
    have hH1 := hdeg u₁.1
    split_ifs at hx <;> omega
  exact multiPigeonReduce_mul_X_zero K hd u₁ hd1 hz2

/-- Prefix-indicator polynomial `nodeInd K n P ℓ h α`: at root layer `ℓ = 0`, `1` for `h = 0` and
`0` for `h > 0`; at internal/leaf layer `ℓ = idx + 1`, the functional-PHP variable
`X ⟨idx, phpVarIdx (2 ^ (idx + 1)) P α h⟩`. -/
noncomputable def nodeInd (K : Type) [CommRing K] (n P : Nat) (ℓ : Fin (n + 1))
    (h : Fin P) (α : Fin (2 ^ ℓ.val)) : MvPolynomial (LayerVar n P) K :=
  if h0 : ℓ.val = 0 then
    if h.val = 0 then 1 else 0
  else
    let idx : Fin n := ⟨ℓ.val - 1, by omega⟩
    let α' : Fin (2 ^ (idx.val + 1)) := Fin.cast (by dsimp only [idx]; congr 1; omega) α
    MvPolynomial.X (mkLayerVar idx (phpVarIdx (2 ^ (idx.val + 1)) P α' h))

@[simp] private theorem nodeInd_zero (K : Type) [CommRing K] (n P : Nat)
    (h : Fin P) (α : Fin (2 ^ (0 : Fin (n + 1)).val)) :
    nodeInd K n P 0 h α = if h.val = 0 then 1 else 0 := by
  simp [nodeInd]

private theorem nodeInd_succ (K : Type) [CommRing K] (n P : Nat) (idx : Fin n)
    (h : Fin P) (α : Fin (2 ^ (idx.val + 1))) :
    nodeInd K n P ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ h α =
      MvPolynomial.X (mkLayerVar idx (phpVarIdx (2 ^ (idx.val + 1)) P α h)) := by
  dsimp only [nodeInd]
  simp

private theorem layerDeg_nodeInd_le {K : Type} [CommRing K] [Nontrivial K] {n P : Nat}
    (ℓ₀ : Fin n) (ℓ : Fin (n + 1)) (h : Fin P) (α : Fin (2 ^ ℓ.val)) :
    layerDeg ℓ₀ (nodeInd K n P ℓ h α) ≤ if ℓ.val = ℓ₀.val + 1 then 1 else 0 := by
  dsimp only [nodeInd]
  by_cases h0 : ℓ.val = 0
  · by_cases hh0 : h.val = 0 <;> simp [h0, hh0]
  · simp only [h0, ↓reduceDIte, layerDeg_X, mkLayerVar]
    by_cases heq : ℓ.val - 1 = ℓ₀.val
    · have h1 : (⟨ℓ.val - 1, by omega⟩ : Fin n) = ℓ₀ := Fin.ext heq
      have h2 : ℓ.val = ℓ₀.val + 1 := by omega
      have ha : (if (⟨ℓ.val - 1, by omega⟩ : Fin n) = ℓ₀ then 1 else 0) = 1 := by simp [h1]
      have hb : (if ℓ.val = ℓ₀.val + 1 then 1 else 0) = 1 := by simp [h2]
      omega
    · have h1 : (⟨ℓ.val - 1, by omega⟩ : Fin n) ≠ ℓ₀ := fun e => heq (congrArg Fin.val e)
      have h2 : ℓ.val ≠ ℓ₀.val + 1 := by omega
      simp [h1, h2]

private theorem inLayerBCF_nodeInd_sq {K : Type} [CommRing K] {n P : Nat}
    (ℓ : Fin (n + 1)) (h : Fin P) (α : Fin (2 ^ ℓ.val)) :
    InLayerBCF K n P (nodeInd K n P ℓ h α ^ 2 - nodeInd K n P ℓ h α) := by
  dsimp only [nodeInd]
  split_ifs with h0 hh0
  · simpa using InLayerBCF.zero
  · simpa using InLayerBCF.zero
  · exact InLayerBCF.boolAx _

private theorem inLayerBCF_nodeInd_col {K : Type} [CommRing K] {n P : Nat}
    (ℓ : Fin (n + 1)) (h : Fin P) {α₁ α₂ : Fin (2 ^ ℓ.val)} (hne : α₁ ≠ α₂) :
    InLayerBCF K n P (nodeInd K n P ℓ h α₁ * nodeInd K n P ℓ h α₂) := by
  by_cases h0 : ℓ.val = 0
  · exfalso
    have hpow : 2 ^ ℓ.val = 1 := by rw [h0]; rfl
    apply hne; apply Fin.ext
    have h1 := α₁.isLt; have h2 := α₂.isLt
    omega
  · dsimp only [nodeInd]
    simp only [h0, ↓reduceDIte]
    refine InLayerBCF.colAx ⟨ℓ.val - 1, by omega⟩ ?_ h
    intro heq
    exact hne (Fin.ext (by simpa using congrArg Fin.val heq))

private theorem inLayerBCF_nodeInd_func {K : Type} [CommRing K] {n P : Nat}
    (ℓ : Fin (n + 1)) {h₁ h₂ : Fin P} (hne : h₁ ≠ h₂) (α : Fin (2 ^ ℓ.val)) :
    InLayerBCF K n P (nodeInd K n P ℓ h₁ α * nodeInd K n P ℓ h₂ α) := by
  dsimp only [nodeInd]
  by_cases h0 : ℓ.val = 0
  · simp only [h0, ↓reduceDIte]
    by_cases hh1 : h₁.val = 0
    · have hh2 : h₂.val ≠ 0 := fun e => hne (Fin.ext (hh1.trans e.symm))
      simpa [hh1, hh2] using InLayerBCF.zero
    · simpa [hh1] using InLayerBCF.zero
  · simp only [h0, ↓reduceDIte]
    exact InLayerBCF.funcAx ⟨ℓ.val - 1, by omega⟩ _ hne

/-- Sum of `nodeInd K n P ℓ h α` over a subset `S : Finset (Fin (2 ^ ℓ.val))`. -/
noncomputable def nodeSetSum (K : Type) [CommRing K] (n P : Nat) (ℓ : Fin (n + 1))
    (h : Fin P) (S : Finset (Fin (2 ^ ℓ.val))) : MvPolynomial (LayerVar n P) K :=
  ∑ α ∈ S, nodeInd K n P ℓ h α

private theorem layerDeg_nodeSetSum_le {K : Type} [CommRing K] [Nontrivial K] {n P : Nat}
    (ℓ₀ : Fin n) (ℓ : Fin (n + 1)) (h : Fin P) (S : Finset (Fin (2 ^ ℓ.val))) :
    layerDeg ℓ₀ (nodeSetSum K n P ℓ h S) ≤ if ℓ.val = ℓ₀.val + 1 then 1 else 0 := by
  refine le_trans (layerDeg_sum_le ℓ₀ S _) (Finset.sup_le fun α _ => ?_)
  exact layerDeg_nodeInd_le ℓ₀ ℓ h α

private theorem inLayerBCF_nodeSetSum_mul {K : Type} [CommRing K] {n P : Nat}
    (ℓ : Fin (n + 1)) (h : Fin P) (S₁ S₂ : Finset (Fin (2 ^ ℓ.val))) :
    InLayerBCF K n P
      (nodeSetSum K n P ℓ h S₁ * nodeSetSum K n P ℓ h S₂ -
        nodeSetSum K n P ℓ h (S₁ ∩ S₂)) := by
  dsimp only [nodeSetSum]
  have hinter : (∑ α ∈ S₁ ∩ S₂, nodeInd K n P ℓ h α) =
      ∑ α₁ ∈ S₁, ∑ α₂ ∈ S₂, if α₁ = α₂ then nodeInd K n P ℓ h α₁ else 0 := by
    have hpt : ∀ α₁ ∈ S₁,
        (∑ α₂ ∈ S₂, if α₁ = α₂ then nodeInd K n P ℓ h α₁ else 0) =
          if α₁ ∈ S₂ then nodeInd K n P ℓ h α₁ else 0 := fun α₁ _ => by
      by_cases hm : α₁ ∈ S₂
      · rw [Finset.sum_eq_single α₁]
        · simp [hm]
        · intro α₂ _ hne; simp [Ne.symm hne]
        · intro ha; exact absurd hm ha
      · simp only [hm, ↓reduceIte]
        exact Finset.sum_eq_zero fun α₂ hα₂ => by
          have hne : α₁ ≠ α₂ := fun e => hm (e ▸ hα₂)
          simp [hne]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [hinter, ← Finset.sum_sub_distrib]
  refine InLayerBCF.sum S₁ _ fun α₁ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine InLayerBCF.sum S₂ _ fun α₂ _ => ?_
  by_cases heq : α₁ = α₂
  · subst heq; simp only [↓reduceIte, ← sq]; exact inLayerBCF_nodeInd_sq ℓ h α₁
  · simp only [heq, ↓reduceIte, sub_zero]; exact inLayerBCF_nodeInd_col ℓ h heq

private theorem inLayerBCF_pow_sub_self {K : Type} [CommRing K] {n P : Nat}
    {x : MvPolynomial (LayerVar n P) K} (hx : InLayerBCF K n P (x ^ 2 - x)) :
    ∀ {e : Nat}, 1 ≤ e → InLayerBCF K n P (x ^ e - x)
  | 0, h => by omega
  | 1, _ => by simpa using InLayerBCF.zero
  | k + 2, _ => by
      have ih := inLayerBCF_pow_sub_self hx (show 1 ≤ k + 1 by omega)
      have hid : x ^ (k + 2) - x = x * (x ^ (k + 1) - x) + (x ^ 2 - x) := by
        rw [pow_succ']; ring
      rw [hid]
      exact InLayerBCF.add (InLayerBCF.mul_left x ih) hx

private theorem inLayerBCF_prod_sub_prod {K ι : Type} [CommRing K] {n P : Nat}
    (S : Finset ι) (f g : ι → MvPolynomial (LayerVar n P) K)
    (hfg : ∀ i ∈ S, InLayerBCF K n P (f i - g i)) :
    InLayerBCF K n P ((∏ i ∈ S, f i) - ∏ i ∈ S, g i) := by
  induction S using Finset.induction with
  | empty => simpa using InLayerBCF.zero
  | @insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hid : f a * (∏ i ∈ T, f i) - g a * (∏ i ∈ T, g i) =
          (f a - g a) * (∏ i ∈ T, f i) + g a * ((∏ i ∈ T, f i) - ∏ i ∈ T, g i) := by ring
      rw [hid]
      exact InLayerBCF.add
        (InLayerBCF.mul_right _ (hfg a (Finset.mem_insert_self a T)))
        (InLayerBCF.mul_left _ (ih fun b hb => hfg b (Finset.mem_insert_of_mem hb)))

/-- Edge transition polynomial `∑_{α : Fin (2^ℓ)} nodeInd ℓ h α * nodeInd (ℓ+1) h' (extPref ℓ α b)`. -/
noncomputable def trEdgePoly (K : Type) [CommRing K] (n P : Nat) (ℓ : Fin n)
    (h h' : Fin P) (b : Bool) : MvPolynomial (LayerVar n P) K :=
  let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
  let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
  ∑ α : Fin (2 ^ ℓ.val), nodeInd K n P ℓc h α * nodeInd K n P ℓn h' (extPref ℓ.val α b)

/-- Incoming edge polynomial at `(ℓ + 1, h')` for index `t : Fin (2 * P)`. -/
noncomputable def trInEdgePoly (K : Type) [CommRing K] (n P : Nat) (ℓ : Fin n)
    (h' : Fin P) (t : Fin (2 * P)) : MvPolynomial (LayerVar n P) K :=
  if ht : t.val < P then
    trEdgePoly K n P ℓ ⟨t.val, ht⟩ h' false
  else
    trEdgePoly K n P ℓ ⟨t.val - P, by omega⟩ h' true

private theorem layerDeg_trEdgePoly_le {K : Type} [CommRing K] [Nontrivial K] {n P : Nat}
    (ℓ₀ ℓ : Fin n) (h h' : Fin P) (b : Bool) :
    layerDeg ℓ₀ (trEdgePoly K n P ℓ h h' b) ≤ 1 := by
  dsimp only [trEdgePoly]
  refine le_trans (layerDeg_sum_le ℓ₀ Finset.univ _) (Finset.sup_le fun α _ => ?_)
  refine le_trans (layerDeg_mul_le ℓ₀ _ _) ?_
  have h1 := layerDeg_nodeInd_le (K := K) ℓ₀ ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h α
  have h2 := layerDeg_nodeInd_le (K := K) ℓ₀ ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h'
    (extPref ℓ.val α b)
  dsimp only at h1 h2
  split_ifs at h1 h2 <;> omega

private theorem inLayerBCF_trEdgePoly_mul_out {K : Type} [CommRing K] {n P : Nat}
    (ℓ : Fin n) (h h'₁ h'₂ : Fin P) (b : Bool) :
    InLayerBCF K n P
      (trEdgePoly K n P ℓ h h'₁ b * trEdgePoly K n P ℓ h h'₂ b -
        if h'₁ = h'₂ then trEdgePoly K n P ℓ h h'₁ b else 0) := by
  let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
  let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
  dsimp only [trEdgePoly]
  have hrhs : (if h'₁ = h'₂ then
      ∑ α : Fin (2 ^ ℓ.val), nodeInd K n P ℓc h α * nodeInd K n P ℓn h'₁ (extPref ℓ.val α b)
      else 0) =
      ∑ α₁ : Fin (2 ^ ℓ.val), ∑ α₂ : Fin (2 ^ ℓ.val),
        if α₁ = α₂ ∧ h'₁ = h'₂ then
          nodeInd K n P ℓc h α₁ * nodeInd K n P ℓn h'₁ (extPref ℓ.val α₁ b)
        else 0 := by
    by_cases hh : h'₁ = h'₂
    · subst hh; simp only [↓reduceIte, and_true]
      refine Finset.sum_congr rfl fun α₁ _ => ?_
      rw [Finset.sum_eq_single α₁]
      · simp
      · intro α₂ _ hne; simp [Ne.symm hne]
      · intro ha; exact absurd (Finset.mem_univ α₁) ha
    · simp only [hh, ↓reduceIte, and_false]; simp
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [hrhs, ← Finset.sum_sub_distrib]
  refine InLayerBCF.sum Finset.univ _ fun α₁ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine InLayerBCF.sum Finset.univ _ fun α₂ _ => ?_
  by_cases ha : α₁ = α₂
  · subst ha
    by_cases hh : h'₁ = h'₂
    · subst hh
      simp only [and_self, ↓reduceIte]
      let A := nodeInd K n P ℓc h α₁
      let B := nodeInd K n P ℓn h'₁ (extPref ℓ.val α₁ b)
      have hid : (A * B) * (A * B) - A * B =
          (A ^ 2 - A) * B ^ 2 + A * (B ^ 2 - B) := by ring
      change InLayerBCF K n P ((A * B) * (A * B) - A * B)
      rw [hid]
      exact InLayerBCF.add
        (InLayerBCF.mul_right _ (inLayerBCF_nodeInd_sq ℓc h α₁))
        (InLayerBCF.mul_left _ (inLayerBCF_nodeInd_sq ℓn h'₁ _))
    · simp only [true_and, hh, ↓reduceIte, sub_zero]
      have hcomm : (nodeInd K n P ℓc h α₁ * nodeInd K n P ℓn h'₁ (extPref ℓ.val α₁ b)) *
          (nodeInd K n P ℓc h α₁ * nodeInd K n P ℓn h'₂ (extPref ℓ.val α₁ b)) =
          (nodeInd K n P ℓc h α₁ * nodeInd K n P ℓc h α₁) *
            (nodeInd K n P ℓn h'₁ (extPref ℓ.val α₁ b) *
              nodeInd K n P ℓn h'₂ (extPref ℓ.val α₁ b)) := by ring
      rw [hcomm]
      exact InLayerBCF.mul_left _ (inLayerBCF_nodeInd_func ℓn hh _)
  · simp only [ha, false_and, ↓reduceIte, sub_zero]
    have hcomm : (nodeInd K n P ℓc h α₁ * nodeInd K n P ℓn h'₁ (extPref ℓ.val α₁ b)) *
        (nodeInd K n P ℓc h α₂ * nodeInd K n P ℓn h'₂ (extPref ℓ.val α₂ b)) =
        (nodeInd K n P ℓc h α₁ * nodeInd K n P ℓc h α₂) *
          (nodeInd K n P ℓn h'₁ (extPref ℓ.val α₁ b) *
            nodeInd K n P ℓn h'₂ (extPref ℓ.val α₂ b)) := by ring
    rw [hcomm]
    exact InLayerBCF.mul_right _ (inLayerBCF_nodeInd_col ℓc h ha)

private theorem inLayerBCF_trInEdgePoly_mul {K : Type} [CommRing K] {n P : Nat}
    (ℓ : Fin n) (h' : Fin P) (t₁ t₂ : Fin (2 * P)) :
    InLayerBCF K n P
      (trInEdgePoly K n P ℓ h' t₁ * trInEdgePoly K n P ℓ h' t₂ -
        if t₁ = t₂ then trInEdgePoly K n P ℓ h' t₁ else 0) := by
  let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
  let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
  have hgen : ∀ (h₁ h₂ : Fin P) (b₁ b₂ : Bool),
      InLayerBCF K n P
        (trEdgePoly K n P ℓ h₁ h' b₁ * trEdgePoly K n P ℓ h₂ h' b₂ -
          if h₁ = h₂ ∧ b₁ = b₂ then trEdgePoly K n P ℓ h₁ h' b₁ else 0) := by
    intro h₁ h₂ b₁ b₂
    dsimp only [trEdgePoly]
    have hrhs : (if h₁ = h₂ ∧ b₁ = b₂ then
        ∑ α : Fin (2 ^ ℓ.val), nodeInd K n P ℓc h₁ α * nodeInd K n P ℓn h' (extPref ℓ.val α b₁)
        else 0) =
        ∑ α₁ : Fin (2 ^ ℓ.val), ∑ α₂ : Fin (2 ^ ℓ.val),
          if α₁ = α₂ ∧ h₁ = h₂ ∧ b₁ = b₂ then
            nodeInd K n P ℓc h₁ α₁ * nodeInd K n P ℓn h' (extPref ℓ.val α₁ b₁)
          else 0 := by
      by_cases hhb : h₁ = h₂ ∧ b₁ = b₂
      · rcases hhb with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, and_true]
        refine Finset.sum_congr rfl fun α₁ _ => ?_
        rw [Finset.sum_eq_single α₁]
        · simp
        · intro α₂ _ hne; simp [Ne.symm hne]
        · intro ha; exact absurd (Finset.mem_univ α₁) ha
      · simp [hhb]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [hrhs, ← Finset.sum_sub_distrib]
    refine InLayerBCF.sum Finset.univ _ fun α₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine InLayerBCF.sum Finset.univ _ fun α₂ _ => ?_
    by_cases hext : extPref ℓ.val α₁ b₁ = extPref ℓ.val α₂ b₂
    · obtain ⟨rfl, rfl⟩ := extPref_inj ℓ.val hext
      by_cases hh : h₁ = h₂
      · subst hh
        simp only [and_self, ↓reduceIte]
        let A := nodeInd K n P ℓc h₁ α₁
        let B := nodeInd K n P ℓn h' (extPref ℓ.val α₁ b₁)
        have hid : (A * B) * (A * B) - A * B =
            (A ^ 2 - A) * B ^ 2 + A * (B ^ 2 - B) := by ring
        change InLayerBCF K n P ((A * B) * (A * B) - A * B)
        rw [hid]
        exact InLayerBCF.add
          (InLayerBCF.mul_right _ (inLayerBCF_nodeInd_sq ℓc h₁ α₁))
          (InLayerBCF.mul_left _ (inLayerBCF_nodeInd_sq ℓn h' _))
      · simp only [true_and, hh, false_and, ↓reduceIte, sub_zero]
        have hcomm : (nodeInd K n P ℓc h₁ α₁ * nodeInd K n P ℓn h' (extPref ℓ.val α₁ b₁)) *
            (nodeInd K n P ℓc h₂ α₁ * nodeInd K n P ℓn h' (extPref ℓ.val α₁ b₁)) =
            (nodeInd K n P ℓc h₁ α₁ * nodeInd K n P ℓc h₂ α₁) *
              (nodeInd K n P ℓn h' (extPref ℓ.val α₁ b₁) *
                nodeInd K n P ℓn h' (extPref ℓ.val α₁ b₁)) := by ring
        rw [hcomm]
        exact InLayerBCF.mul_right _ (inLayerBCF_nodeInd_func ℓc hh α₁)
    · have hnot : ¬ (α₁ = α₂ ∧ h₁ = h₂ ∧ b₁ = b₂) := by
        rintro ⟨rfl, _, rfl⟩; exact hext rfl
      simp only [hnot, ↓reduceIte, sub_zero]
      have hcomm : (nodeInd K n P ℓc h₁ α₁ * nodeInd K n P ℓn h' (extPref ℓ.val α₁ b₁)) *
          (nodeInd K n P ℓc h₂ α₂ * nodeInd K n P ℓn h' (extPref ℓ.val α₂ b₂)) =
          (nodeInd K n P ℓc h₁ α₁ * nodeInd K n P ℓc h₂ α₂) *
            (nodeInd K n P ℓn h' (extPref ℓ.val α₁ b₁) *
              nodeInd K n P ℓn h' (extPref ℓ.val α₂ b₂)) := by ring
      rw [hcomm]
      exact InLayerBCF.mul_left _ (inLayerBCF_nodeInd_col ℓn h' hext)
  dsimp only [trInEdgePoly]
  by_cases heq : t₁ = t₂
  · subst heq
    by_cases ht1 : t₁.val < P
    · simpa [ht1] using hgen ⟨t₁.val, ht1⟩ ⟨t₁.val, ht1⟩ false false
    · simpa [ht1] using hgen ⟨t₁.val - P, by omega⟩ ⟨t₁.val - P, by omega⟩ true true
  · simp only [heq, ↓reduceIte]
    by_cases ht1 : t₁.val < P <;> by_cases ht2 : t₂.val < P
    · have hne_h : (⟨t₁.val, ht1⟩ : Fin P) ≠ ⟨t₂.val, ht2⟩ :=
        fun e => heq (Fin.ext (by simpa using congrArg Fin.val e))
      simpa [ht1, ht2, hne_h] using hgen ⟨t₁.val, ht1⟩ ⟨t₂.val, ht2⟩ false false
    · simpa [ht1, ht2] using hgen ⟨t₁.val, ht1⟩ ⟨t₂.val - P, by omega⟩ false true
    · simpa [ht1, ht2] using hgen ⟨t₁.val - P, by omega⟩ ⟨t₂.val, ht2⟩ true false
    · have hne_h : (⟨t₁.val - P, by omega⟩ : Fin P) ≠ ⟨t₂.val - P, by omega⟩ := by
        intro e
        have hv : t₁.val - P = t₂.val - P := by simpa using congrArg Fin.val e
        exact heq (Fin.ext (by omega))
      simpa [ht1, ht2, hne_h] using hgen ⟨t₁.val - P, by omega⟩ ⟨t₂.val - P, by omega⟩ true true

private theorem totalDegree_nodeInd_le {K : Type} [CommRing K] {n P : Nat}
    (ℓ : Fin (n + 1)) (h : Fin P) (α : Fin (2 ^ ℓ.val)) :
    (nodeInd K n P ℓ h α).totalDegree ≤ 1 := by
  dsimp only [nodeInd]
  split_ifs
  · simp
  · simp
  · rcases subsingleton_or_nontrivial K with hsub | hnt
    · rw [Subsingleton.elim (MvPolynomial.X _ : MvPolynomial (LayerVar n P) K) 0]; simp
    · rw [MvPolynomial.totalDegree_X]

private theorem totalDegree_finset_sum_le {σ K ι : Type} [CommRing K]
    (s : Finset ι) (f : ι → MvPolynomial σ K) (D : Nat)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    (∑ i ∈ s, f i).totalDegree ≤ D := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (hf a (Finset.mem_insert_self a t))
          (ih fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private theorem totalDegree_trEdgePoly_le {K : Type} [CommRing K] {n P : Nat}
    (ℓ : Fin n) (h h' : Fin P) (b : Bool) :
    (trEdgePoly K n P ℓ h h' b).totalDegree ≤ 2 := by
  dsimp only [trEdgePoly]
  refine totalDegree_finset_sum_le Finset.univ _ 2 fun α _ => ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have h1 := totalDegree_nodeInd_le (K := K) (n := n) (P := P)
    ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h α
  have h2 := totalDegree_nodeInd_le (K := K) (n := n) (P := P)
    ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h' (extPref ℓ.val α b)
  omega

private theorem inLayerBCF_disjointSum_steps {K : Type} [CommRing K] {N n P M : Nat}
    (z : Fin (M + 1) → Fin N) (item : Fin M → Fin N) (tot : Fin N)
    (φ : MvPolynomial (Fin N) K →ₐ[K] MvPolynomial (LayerVar n P) K)
    (e : Fin M → MvPolynomial (LayerVar n P) K)
    (he_mul : ∀ j₁ j₂ : Fin M,
      InLayerBCF K n P (e j₁ * e j₂ - if j₁ = j₂ then e j₁ else 0))
    (hz : ∀ j : Fin (M + 1),
      φ (MvPolynomial.X (z j)) = ∑ t : Fin M, if t.val < j.val then e t else 0)
    (hitem : ∀ j : Fin M, φ (MvPolynomial.X (item j)) = e j) :
    (∀ j : Fin (M + 1),
      InLayerBCF K n P (φ (MvPolynomial.X (z j)) ^ 2 - φ (MvPolynomial.X (z j)))) ∧
    (∀ c ∈ disjointSumClauses M z item tot,
      InLayerBCF K n P (φ (clausePoly K c)) ∨
      c = [⟨z ⟨M, Nat.lt_succ_self M⟩, false⟩, ⟨tot, true⟩] ∨
      c = [⟨tot, false⟩, ⟨z ⟨M, Nat.lt_succ_self M⟩, true⟩]) := by
  let partSum : Fin (M + 1) → MvPolynomial (LayerVar n P) K :=
    fun j => ∑ t : Fin M, if t.val < j.val then e t else 0
  have hpart_sq : ∀ j : Fin (M + 1), InLayerBCF K n P (partSum j ^ 2 - partSum j) := fun j => by
    dsimp only [partSum]
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
    have hrhs : (∑ t : Fin M, if t.val < j.val then e t else 0) =
        ∑ t₁ : Fin M, ∑ t₂ : Fin M,
          if t₁.val < j.val ∧ t₂.val < j.val then (if t₁ = t₂ then e t₁ else 0) else 0 := by
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      by_cases ht1 : t₁.val < j.val
      · rw [Finset.sum_eq_single t₁]
        · simp [ht1]
        · intro t₂ _ hne; simp [Ne.symm hne]
        · intro ha; exact absurd (Finset.mem_univ t₁) ha
      · simp [ht1]
    rw [hrhs, ← Finset.sum_sub_distrib]
    refine InLayerBCF.sum Finset.univ _ fun t₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine InLayerBCF.sum Finset.univ _ fun t₂ _ => ?_
    by_cases h12 : t₁.val < j.val ∧ t₂.val < j.val
    · simp only [h12.1, h12.2, and_self, ↓reduceIte]
      exact he_mul t₁ t₂
    · have hzero : (if t₁.val < j.val then e t₁ else 0) *
          (if t₂.val < j.val then e t₂ else 0) = 0 := by
        by_cases h1 : t₁.val < j.val
        · have h2 : ¬ t₂.val < j.val := fun h => h12 ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
      simp only [h12, ↓reduceIte, hzero, sub_zero]
      exact InLayerBCF.zero
  have hpart_orth : ∀ j : Fin M,
      InLayerBCF K n P (partSum ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * e j) := fun j => by
    dsimp only [partSum]
    rw [Finset.sum_mul]
    refine InLayerBCF.sum Finset.univ _ fun t _ => ?_
    by_cases hlt : t.val < j.val
    · have hne : t ≠ j := fun eq => by subst eq; omega
      simp only [hlt, ↓reduceIte]
      simpa [hne] using he_mul t j
    · simp only [hlt, ↓reduceIte, zero_mul]; exact InLayerBCF.zero
  have hpart_succ : ∀ j : Fin M,
      partSum ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ =
        partSum ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ + e j := fun j => by
    dsimp only [partSum]
    have hsplit : ∀ t : Fin M,
        (if t.val < j.val + 1 then e t else 0) =
          (if t.val < j.val then e t else 0) + (if t = j then e t else 0) := fun t => by
      by_cases hlt : t.val < j.val
      · have hne : t ≠ j := fun eq => by subst eq; omega
        have hlt1 : t.val < j.val + 1 := by omega
        simp [hlt, hne, hlt1]
      · by_cases heq : t = j
        · subst heq; simp
        · have hne_v : t.val ≠ j.val := fun ev => heq (Fin.ext ev)
          have hnot1 : ¬ t.val < j.val + 1 := by omega
          simp [hlt, heq, hnot1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ hne; simp [hne]
    · intro ha; exact absurd (Finset.mem_univ j) ha
  refine ⟨fun j => hz j ▸ hpart_sq j, fun c hc => ?_⟩
  dsimp only [disjointSumClauses] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · left
    rcases List.mem_append.mp h12 with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1
      simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, hz]
      simpa using InLayerBCF.zero
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h2
      let jc : Fin (M + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      let jn : Fin (M + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      let Z := partSum jc
      let E := e j
      have hZ_sq : InLayerBCF K n P (Z ^ 2 - Z) := hpart_sq jc
      have hE_sq : InLayerBCF K n P (E ^ 2 - E) := by simpa [← sq] using he_mul j j
      have hZE : InLayerBCF K n P (Z * E) := hpart_orth j
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, hz, hitem]
        exact hZE
      · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one, hz]
        change InLayerBCF K n P (Z * (1 - partSum jn))
        rw [hpart_succ j]
        have hid : Z * (1 - (Z + E)) = -(Z ^ 2 - Z) - Z * E := by ring
        rw [hid]
        exact InLayerBCF.sub (InLayerBCF.neg hZ_sq) hZE
      · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one, hz, hitem]
        change InLayerBCF K n P (E * (1 - partSum jn))
        rw [hpart_succ j]
        have hid : E * (1 - (Z + E)) = -(E ^ 2 - E) - Z * E := by ring
        rw [hid]
        exact InLayerBCF.sub (InLayerBCF.neg hE_sq) hZE
      · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one, hz, hitem]
        change InLayerBCF K n P (partSum jn * ((1 - Z) * (1 - E)))
        rw [hpart_succ j]
        have hid : (Z + E) * ((1 - Z) * (1 - E)) =
            -(Z ^ 2 - Z) - (E ^ 2 - E) + (Z * E) * (Z + E - 2) := by ring
        rw [hid]
        exact InLayerBCF.add
          (InLayerBCF.sub (InLayerBCF.neg hZ_sq) hE_sq)
          (InLayerBCF.mul_right _ hZE)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h3
    rcases h3 with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private theorem mkTreeRefVar_slot_off {n m P : Nat} (hP : 0 < P)
    (ℓ : Fin (n + 1)) (h : Fin P) (off : Nat) (hoff : off < treeRefStride n m P) :
    let V := treeRefStride n m P
    let v := mkTreeRefVar (n := n) (m := m) ℓ h off hoff
    (v.val / V) / P = ℓ.val ∧ (v.val / V) % P = h.val ∧ v.val % V = off := by
  intro V v
  obtain ⟨hd, hm⟩ := mkTreeRefVar_div_mod (n := n) (m := m) ℓ h off hoff
  dsimp only [treeRefSlotIdx] at hd
  refine ⟨?_, ?_, hm⟩
  · rw [hd, Nat.mul_comm ℓ.val P, Nat.mul_add_div hP, Nat.div_eq_of_lt h.isLt, add_zero]
  · rw [hd, Nat.mul_comm ℓ.val P, Nat.mul_add_mod, Nat.mod_eq_of_lt h.isLt]

private noncomputable def trSubstSlotOff (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (P : Nat) (ℓ : Fin (n + 1)) (h : Fin P) (off : Nat) :
    MvPolynomial (LayerVar n P) K :=
  let m := F.length
  if h0 : off = 0 then
    nodeSetSum K n P ℓ h Finset.univ
  else if hd : off < 1 + 2 * n then
    let r : Fin n := ⟨(off - 1) / 2, by omega⟩
    let b : Bool := decide ((off - 1) % 2 = 1)
    if r.val < ℓ.val then
      nodeSetSum K n P ℓ h (Finset.univ.filter fun α => prefBit α r.val == b)
    else 0
  else if hlE : off < 1 + 2 * n + P then
    if hlt : ℓ.val < n then
      trEdgePoly K n P ⟨ℓ.val, hlt⟩ h ⟨off - (1 + 2 * n), by omega⟩ false
    else 0
  else if hrE : off < 1 + 2 * n + 2 * P then
    if hlt : ℓ.val < n then
      trEdgePoly K n P ⟨ℓ.val, hlt⟩ h ⟨off - (1 + 2 * n + P), by omega⟩ true
    else 0
  else if hlC : off < 1 + 2 * n + 3 * P + 1 then
    if hlt : ℓ.val < n then
      let j := off - (1 + 2 * n + 2 * P)
      ∑ h' : Fin P, if h'.val < j then trEdgePoly K n P ⟨ℓ.val, hlt⟩ h h' false else 0
    else 0
  else if hrC : off < 1 + 2 * n + 4 * P + 2 then
    if hlt : ℓ.val < n then
      let j := off - (1 + 2 * n + 3 * P + 1)
      ∑ h' : Fin P, if h'.val < j then trEdgePoly K n P ⟨ℓ.val, hlt⟩ h h' true else 0
    else 0
  else if hiC : off < 1 + 2 * n + 6 * P + 3 then
    if hpos : 0 < ℓ.val then
      let ℓp : Fin n := ⟨ℓ.val - 1, by omega⟩
      let t := off - (1 + 2 * n + 4 * P + 2)
      ∑ u : Fin (2 * P), if u.val < t then trInEdgePoly K n P ℓp h u else 0
    else 0
  else if hcS : off < 1 + 2 * n + 6 * P + 3 + m then
    if heq : ℓ.val = n then
      let k : Fin m := ⟨off - (1 + 2 * n + 6 * P + 3), by omega⟩
      nodeSetSum K n P ℓ h
        (Finset.univ.filter fun α => falseClauseIdx F hunsat (Fin.cast (by rw [heq]) α) = k)
    else 0
  else if hcC : off < 1 + 2 * n + 6 * P + 4 + 2 * m then
    if heq : ℓ.val = n then
      let j := off - (1 + 2 * n + 6 * P + 3 + m)
      ∑ k : Fin m, if k.val < j then
        nodeSetSum K n P ℓ h
          (Finset.univ.filter fun α => falseClauseIdx F hunsat (Fin.cast (by rw [heq]) α) = k)
      else 0
    else 0
  else 0

/-- Substitution value `trSubstVar K F hunsat P hP v` assigned to each variable `v` of
`baseTreeRefCNF F s` (`P = max s 1`) when `F` is unsatisfiable. -/
noncomputable def trSubstVar (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (P : Nat) (hP : 0 < P)
    (v : Fin (treeRefBaseVars n F.length P)) : MvPolynomial (LayerVar n P) K :=
  let V := treeRefStride n F.length P
  have hs_lt : v.val / V < (n + 1) * P :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (Nat.mul_comm _ V))
  let ℓ : Fin (n + 1) := ⟨(v.val / V) / P,
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hs_lt (Nat.mul_comm _ P))⟩
  let h : Fin P := ⟨(v.val / V) % P, Nat.mod_lt _ hP⟩
  trSubstSlotOff K F hunsat P ℓ h (v.val % V)

/-- Algebra homomorphism `trSubstHom` induced by `trSubstVar` on `baseTreeRefCNF F s`. -/
noncomputable def trSubstHom (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (s : Nat) :
    MvPolynomial (Fin (treeRefBaseVars n F.length (max s 1))) K →ₐ[K]
      MvPolynomial (LayerVar n (max s 1)) K :=
  MvPolynomial.aeval
    (trSubstVar K F hunsat (max s 1) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)))

private theorem trSubstVar_mkTreeRefVar (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (P : Nat) (hP : 0 < P)
    (ℓ : Fin (n + 1)) (h : Fin P) (off : Nat) (hoff : off < treeRefStride n F.length P) :
    trSubstVar K F hunsat P hP (mkTreeRefVar ℓ h off hoff) =
      trSubstSlotOff K F hunsat P ℓ h off := by
  obtain ⟨hℓ, hh, ho⟩ := mkTreeRefVar_slot_off (n := n) (m := F.length) hP ℓ h off hoff
  dsimp only [trSubstVar]
  rw [ho]
  congr 1
  · exact Fin.ext hℓ
  · exact Fin.ext hh

private theorem trSubstVar_pAct (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (P : Nat) (hP : 0 < P) (ℓ : Fin (n + 1)) (h : Fin P) :
    trSubstVar K F hunsat P hP (trVarPAct ℓ h) = nodeSetSum K n P ℓ h Finset.univ := by
  rw [trVarPAct, trSubstVar_mkTreeRefVar]
  simp [trSubstSlotOff]

private theorem trSubstVar_D (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (P : Nat) (hP : 0 < P)
    (ℓ : Fin (n + 1)) (h : Fin P) (r : Fin n) (b : Bool) :
    trSubstVar K F hunsat P hP (trVarD ℓ h r b) =
      if r.val < ℓ.val then
        nodeSetSum K n P ℓ h (Finset.univ.filter fun α => prefBit α r.val == b)
      else 0 := by
  rw [trVarD, trSubstVar_mkTreeRefVar]
  let off := 1 + 2 * r.val + if b then 1 else 0
  change trSubstSlotOff K F hunsat P ℓ h off = _
  have hne0 : off ≠ 0 := by dsimp only [off]; omega
  have hlt_core : off < 1 + 2 * n := by dsimp only [off]; have := r.isLt; split_ifs <;> omega
  have hr_val : (off - 1) / 2 = r.val := by
    dsimp only [off]; split_ifs <;> omega
  have hb_eq : decide ((off - 1) % 2 = 1) = b := by
    dsimp only [off]; cases b <;> simp
  dsimp only [trSubstSlotOff]
  simp only [hne0, hlt_core, ↓reduceDIte, hr_val, hb_eq]

private theorem trSubstVar_lEdge (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (P : Nat) (hP : 0 < P)
    (ℓ : Fin n) (h h' : Fin P) :
    trSubstVar K F hunsat P hP
      (trVarLEdge ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h h') =
      trEdgePoly K n P ℓ h h' false := by
  rw [trVarLEdge, trSubstVar_mkTreeRefVar]
  let off := (1 + 2 * n) + h'.val
  change trSubstSlotOff K F hunsat P ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h off = _
  have h0 : off ≠ 0 := by dsimp only [off]; omega
  have h1 : ¬ off < 1 + 2 * n := by dsimp only [off]; omega
  have h2 : off < 1 + 2 * n + P := by dsimp only [off]; have := h'.isLt; omega
  dsimp only [trSubstSlotOff]
  simp only [h0, h1, h2, ℓ.isLt, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only [off]; omega

private theorem trSubstVar_rEdge (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (P : Nat) (hP : 0 < P)
    (ℓ : Fin n) (h h' : Fin P) :
    trSubstVar K F hunsat P hP
      (trVarREdge ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h h') =
      trEdgePoly K n P ℓ h h' true := by
  rw [trVarREdge, trSubstVar_mkTreeRefVar]
  let off := (1 + 2 * n + P) + h'.val
  change trSubstSlotOff K F hunsat P ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h off = _
  have h0 : off ≠ 0 := by dsimp only [off]; omega
  have h1 : ¬ off < 1 + 2 * n := by dsimp only [off]; omega
  have h2 : ¬ off < 1 + 2 * n + P := by dsimp only [off]; omega
  have h3 : off < 1 + 2 * n + 2 * P := by dsimp only [off]; have := h'.isLt; omega
  dsimp only [trSubstSlotOff]
  simp only [h0, h1, h2, h3, ℓ.isLt, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp only [off]; omega

private theorem trSubstVar_inEdge (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (P : Nat) (hP : 0 < P)
    (ℓ : Fin n) (h' : Fin P) (t : Fin (2 * P)) :
    trSubstVar K F hunsat P hP (trInEdgeVar ℓ h' t) = trInEdgePoly K n P ℓ h' t := by
  dsimp only [trInEdgeVar, trInEdgePoly]
  split_ifs with ht
  · exact trSubstVar_lEdge K F hunsat P hP ℓ ⟨t.val, ht⟩ h'
  · exact trSubstVar_rEdge K F hunsat P hP ℓ ⟨t.val - P, by omega⟩ h'

private theorem trSubstVar_lChain (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (P : Nat) (hP : 0 < P)
    (ℓ : Fin n) (h : Fin P) (j : Fin (P + 1)) :
    trSubstVar K F hunsat P hP
      (trVarLChain ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h j) =
      ∑ h' : Fin P, if h'.val < j.val then trEdgePoly K n P ℓ h h' false else 0 := by
  rw [trVarLChain, trSubstVar_mkTreeRefVar]
  let off := (1 + 2 * n + 2 * P) + j.val
  change trSubstSlotOff K F hunsat P ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h off = _
  have h0 : off ≠ 0 := by dsimp only [off]; omega
  have h1 : ¬ off < 1 + 2 * n := by dsimp only [off]; omega
  have h2 : ¬ off < 1 + 2 * n + P := by dsimp only [off]; omega
  have h3 : ¬ off < 1 + 2 * n + 2 * P := by dsimp only [off]; omega
  have h4 : off < 1 + 2 * n + 3 * P + 1 := by dsimp only [off]; have := j.isLt; omega
  have hj_sub : off - (1 + 2 * n + 2 * P) = j.val := by dsimp only [off]; omega
  dsimp only [trSubstSlotOff]
  simp only [h0, h1, h2, h3, h4, ℓ.isLt, ↓reduceDIte, hj_sub]

private theorem trSubstVar_rChain (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (P : Nat) (hP : 0 < P)
    (ℓ : Fin n) (h : Fin P) (j : Fin (P + 1)) :
    trSubstVar K F hunsat P hP
      (trVarRChain ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h j) =
      ∑ h' : Fin P, if h'.val < j.val then trEdgePoly K n P ℓ h h' true else 0 := by
  rw [trVarRChain, trSubstVar_mkTreeRefVar]
  let off := (1 + 2 * n + 3 * P + 1) + j.val
  change trSubstSlotOff K F hunsat P ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ h off = _
  have h0 : off ≠ 0 := by dsimp only [off]; omega
  have h1 : ¬ off < 1 + 2 * n := by dsimp only [off]; omega
  have h2 : ¬ off < 1 + 2 * n + P := by dsimp only [off]; omega
  have h3 : ¬ off < 1 + 2 * n + 2 * P := by dsimp only [off]; omega
  have h4 : ¬ off < 1 + 2 * n + 3 * P + 1 := by dsimp only [off]; omega
  have h5 : off < 1 + 2 * n + 4 * P + 2 := by dsimp only [off]; have := j.isLt; omega
  have hj_sub : off - (1 + 2 * n + 3 * P + 1) = j.val := by dsimp only [off]; omega
  dsimp only [trSubstSlotOff]
  simp only [h0, h1, h2, h3, h4, h5, ℓ.isLt, ↓reduceDIte, hj_sub]

private theorem trSubstVar_inChain (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (P : Nat) (hP : 0 < P)
    (ℓ : Fin n) (h' : Fin P) (t : Fin (2 * P + 1)) :
    trSubstVar K F hunsat P hP
      (trVarInChain ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h' t) =
      ∑ u : Fin (2 * P), if u.val < t.val then trInEdgePoly K n P ℓ h' u else 0 := by
  rw [trVarInChain, trSubstVar_mkTreeRefVar]
  let off := (1 + 2 * n + 4 * P + 2) + t.val
  change trSubstSlotOff K F hunsat P ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ h' off = _
  have h0 : off ≠ 0 := by dsimp only [off]; omega
  have h1 : ¬ off < 1 + 2 * n := by dsimp only [off]; omega
  have h2 : ¬ off < 1 + 2 * n + P := by dsimp only [off]; omega
  have h3 : ¬ off < 1 + 2 * n + 2 * P := by dsimp only [off]; omega
  have h4 : ¬ off < 1 + 2 * n + 3 * P + 1 := by dsimp only [off]; omega
  have h5 : ¬ off < 1 + 2 * n + 4 * P + 2 := by dsimp only [off]; omega
  have h6 : off < 1 + 2 * n + 6 * P + 3 := by dsimp only [off]; have := t.isLt; omega
  have ht_sub : off - (1 + 2 * n + 4 * P + 2) = t.val := by dsimp only [off]; omega
  have hℓp : (⟨ℓ.val + 1 - 1, by omega⟩ : Fin n) = ℓ := Fin.ext (Nat.add_sub_cancel ℓ.val 1)
  dsimp only [trSubstSlotOff]
  simp only [h0, h1, h2, h3, h4, h5, h6, Nat.succ_pos _, ↓reduceDIte, ht_sub, hℓp]

private theorem trSubstVar_cSel (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (P : Nat) (hP : 0 < P)
    (h : Fin P) (k : Fin F.length) :
    let ℓ_end : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    trSubstVar K F hunsat P hP (trVarCSel ℓ_end h k) =
      nodeSetSum K n P ℓ_end h (Finset.univ.filter fun β => falseClauseIdx F hunsat β = k) := by
  intro ℓ_end
  rw [trVarCSel, trSubstVar_mkTreeRefVar]
  let off := (1 + 2 * n + 6 * P + 3) + k.val
  change trSubstSlotOff K F hunsat P ℓ_end h off = _
  have h0 : off ≠ 0 := by dsimp only [off]; omega
  have h1 : ¬ off < 1 + 2 * n := by dsimp only [off]; omega
  have h2 : ¬ off < 1 + 2 * n + P := by dsimp only [off]; omega
  have h3 : ¬ off < 1 + 2 * n + 2 * P := by dsimp only [off]; omega
  have h4 : ¬ off < 1 + 2 * n + 3 * P + 1 := by dsimp only [off]; omega
  have h5 : ¬ off < 1 + 2 * n + 4 * P + 2 := by dsimp only [off]; omega
  have h6 : ¬ off < 1 + 2 * n + 6 * P + 3 := by dsimp only [off]; omega
  have h7 : off < 1 + 2 * n + 6 * P + 3 + F.length := by dsimp only [off]; have := k.isLt; omega
  have hℓ_eq : ℓ_end.val = n := rfl
  have hk_eq : (⟨off - (1 + 2 * n + 6 * P + 3), by omega⟩ : Fin F.length) = k := by
    apply Fin.ext; dsimp only [off]; omega
  dsimp only [trSubstSlotOff]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, hℓ_eq, ↓reduceDIte, hk_eq]
  rfl

private theorem trSubstVar_cChain (K : Type) [CommRing K] {n : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (P : Nat) (hP : 0 < P)
    (h : Fin P) (j : Fin (F.length + 1)) :
    let ℓ_end : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    trSubstVar K F hunsat P hP (trVarCChain ℓ_end h j) =
      ∑ k : Fin F.length, if k.val < j.val then
        nodeSetSum K n P ℓ_end h (Finset.univ.filter fun β => falseClauseIdx F hunsat β = k)
      else 0 := by
  intro ℓ_end
  rw [trVarCChain, trSubstVar_mkTreeRefVar]
  let off := (1 + 2 * n + 6 * P + 3 + F.length) + j.val
  change trSubstSlotOff K F hunsat P ℓ_end h off = _
  have h0 : off ≠ 0 := by dsimp only [off]; omega
  have h1 : ¬ off < 1 + 2 * n := by dsimp only [off]; omega
  have h2 : ¬ off < 1 + 2 * n + P := by dsimp only [off]; omega
  have h3 : ¬ off < 1 + 2 * n + 2 * P := by dsimp only [off]; omega
  have h4 : ¬ off < 1 + 2 * n + 3 * P + 1 := by dsimp only [off]; omega
  have h5 : ¬ off < 1 + 2 * n + 4 * P + 2 := by dsimp only [off]; omega
  have h6 : ¬ off < 1 + 2 * n + 6 * P + 3 := by dsimp only [off]; omega
  have h7 : ¬ off < 1 + 2 * n + 6 * P + 3 + F.length := by dsimp only [off]; omega
  have h8 : off < 1 + 2 * n + 6 * P + 4 + 2 * F.length := by
    dsimp only [off]; have := j.isLt; omega
  have hℓ_eq : ℓ_end.val = n := rfl
  have hj_sub : off - (1 + 2 * n + 6 * P + 3 + F.length) = j.val := by dsimp only [off]; omega
  dsimp only [trSubstSlotOff]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, hℓ_eq, ↓reduceDIte, hj_sub]
  rfl

private theorem trSubstSlotOff_props (K : Type) [CommRing K] [Nontrivial K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) (P : Nat)
    (ℓ₀_slot : Fin (n + 1)) (h_slot : Fin P) (off : Nat) :
    (trSubstSlotOff K F hunsat P ℓ₀_slot h_slot off).totalDegree ≤ 2 ∧
    (∀ ℓ₀ : Fin n, layerDeg ℓ₀ (trSubstSlotOff K F hunsat P ℓ₀_slot h_slot off) ≤ 1) ∧
    InLayerBCF K n P
      (trSubstSlotOff K F hunsat P ℓ₀_slot h_slot off ^ 2 -
        trSubstSlotOff K F hunsat P ℓ₀_slot h_slot off) := by
  let Good (p : MvPolynomial (LayerVar n P) K) : Prop :=
    p.totalDegree ≤ 2 ∧ (∀ ℓ₀ : Fin n, layerDeg ℓ₀ p ≤ 1) ∧ InLayerBCF K n P (p ^ 2 - p)
  change Good (trSubstSlotOff K F hunsat P ℓ₀_slot h_slot off)
  have hset_props : ∀ (ℓ : Fin (n + 1)) (h : Fin P) (S : Finset (Fin (2 ^ ℓ.val))),
      Good (nodeSetSum K n P ℓ h S) := fun ℓ h S =>
    ⟨le_trans (totalDegree_finset_sum_le S _ 1 fun α _ => totalDegree_nodeInd_le ℓ h α) (by decide),
     fun ℓ₀ => by have h1 := layerDeg_nodeSetSum_le (K := K) ℓ₀ ℓ h S; split_ifs at h1 <;> omega,
     by simpa [sq, Finset.inter_self] using inLayerBCF_nodeSetSum_mul (K := K) ℓ h S S⟩
  have hzero_props : Good 0 := ⟨by simp, fun _ => by simp, by simpa using InLayerBCF.zero⟩
  have hedge_props : ∀ (ℓ : Fin n) (h h' : Fin P) (b : Bool),
      Good (trEdgePoly K n P ℓ h h' b) := fun ℓ h h' b =>
    ⟨totalDegree_trEdgePoly_le ℓ h h' b, fun ℓ₀ => layerDeg_trEdgePoly_le ℓ₀ ℓ h h' b,
     by simpa [← sq] using inLayerBCF_trEdgePoly_mul_out (K := K) ℓ h h' h' b⟩
  have horth_sum_props : ∀ {M : Nat} (e : Fin M → MvPolynomial (LayerVar n P) K),
      (∀ i, (e i).totalDegree ≤ 2) → (∀ i ℓ₀, layerDeg ℓ₀ (e i) ≤ 1) →
      (∀ i₁ i₂, InLayerBCF K n P (e i₁ * e i₂ - if i₁ = i₂ then e i₁ else 0)) →
      ∀ bound : Nat, Good (∑ i : Fin M, if i.val < bound then e i else 0) := by
    intro M e htd hld hmul bound
    refine ⟨?_, fun ℓ₀ => ?_, ?_⟩
    · refine totalDegree_finset_sum_le Finset.univ _ 2 fun i _ => ?_
      split_ifs
      · exact htd i
      · simp
    · refine le_trans (layerDeg_sum_le ℓ₀ Finset.univ _) (Finset.sup_le fun i _ => ?_)
      split_ifs
      · exact hld i ℓ₀
      · simp
    · rw [sq, Finset.sum_mul]
      simp only [Finset.mul_sum]
      have hrhs : (∑ i : Fin M, if i.val < bound then e i else 0) =
          ∑ i₁ : Fin M, ∑ i₂ : Fin M,
            if i₁.val < bound ∧ i₂.val < bound then (if i₁ = i₂ then e i₁ else 0) else 0 := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        by_cases h1 : i₁.val < bound
        · rw [Finset.sum_eq_single i₁]
          · simp [h1]
          · intro i₂ _ hne; simp [Ne.symm hne]
          · intro ha; exact absurd (Finset.mem_univ i₁) ha
        · simp [h1]
      rw [hrhs, ← Finset.sum_sub_distrib]
      refine InLayerBCF.sum Finset.univ _ fun i₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine InLayerBCF.sum Finset.univ _ fun i₂ _ => ?_
      by_cases h12 : i₁.val < bound ∧ i₂.val < bound
      · simp only [h12.1, h12.2, and_self, ↓reduceIte]; exact hmul i₁ i₂
      · have hz : (if i₁.val < bound then e i₁ else 0) *
            (if i₂.val < bound then e i₂ else 0) = 0 := by
          by_cases h1 : i₁.val < bound
          · have h2 : ¬ i₂.val < bound := fun h => h12 ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        simp only [h12, ↓reduceIte, hz, sub_zero]; exact InLayerBCF.zero
  dsimp only [trSubstSlotOff]
  by_cases h0 : off = 0
  · rw [dite_eq_left_of_eq_true (eq_true h0)]; exact hset_props _ _ _
  rw [dite_eq_right_of_eq_false (eq_false h0)]
  by_cases hd : off < 1 + 2 * n
  · rw [dite_eq_left_of_eq_true (eq_true hd)]
    by_cases hr : (off - 1) / 2 < ℓ₀_slot.val
    · simp only [hr, ↓reduceIte]; exact hset_props _ _ _
    · simp only [hr, ↓reduceIte]; exact hzero_props
  rw [dite_eq_right_of_eq_false (eq_false hd)]
  by_cases hlE : off < 1 + 2 * n + P
  · rw [dite_eq_left_of_eq_true (eq_true hlE)]
    by_cases hlt : ℓ₀_slot.val < n
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]; exact hedge_props _ _ _ false
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]; exact hzero_props
  rw [dite_eq_right_of_eq_false (eq_false hlE)]
  by_cases hrE : off < 1 + 2 * n + 2 * P
  · rw [dite_eq_left_of_eq_true (eq_true hrE)]
    by_cases hlt : ℓ₀_slot.val < n
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]; exact hedge_props _ _ _ true
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]; exact hzero_props
  rw [dite_eq_right_of_eq_false (eq_false hrE)]
  by_cases hlC : off < 1 + 2 * n + 3 * P + 1
  · rw [dite_eq_left_of_eq_true (eq_true hlC)]
    by_cases hlt : ℓ₀_slot.val < n
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      exact horth_sum_props _ (fun _ => totalDegree_trEdgePoly_le _ _ _ false)
        (fun _ ℓ₀ => layerDeg_trEdgePoly_le ℓ₀ _ _ _ false)
        (fun i₁ i₂ => inLayerBCF_trEdgePoly_mul_out _ _ i₁ i₂ false) _
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]; exact hzero_props
  rw [dite_eq_right_of_eq_false (eq_false hlC)]
  by_cases hrC : off < 1 + 2 * n + 4 * P + 2
  · rw [dite_eq_left_of_eq_true (eq_true hrC)]
    by_cases hlt : ℓ₀_slot.val < n
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      exact horth_sum_props _ (fun _ => totalDegree_trEdgePoly_le _ _ _ true)
        (fun _ ℓ₀ => layerDeg_trEdgePoly_le ℓ₀ _ _ _ true)
        (fun i₁ i₂ => inLayerBCF_trEdgePoly_mul_out _ _ i₁ i₂ true) _
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]; exact hzero_props
  rw [dite_eq_right_of_eq_false (eq_false hrC)]
  by_cases hiC : off < 1 + 2 * n + 6 * P + 3
  · rw [dite_eq_left_of_eq_true (eq_true hiC)]
    by_cases hpos : 0 < ℓ₀_slot.val
    · rw [dite_eq_left_of_eq_true (eq_true hpos)]
      exact horth_sum_props _
        (fun u => by
          dsimp only [trInEdgePoly]; split_ifs <;> exact totalDegree_trEdgePoly_le _ _ _ _)
        (fun u ℓ₀ => by
          dsimp only [trInEdgePoly]; split_ifs <;> exact layerDeg_trEdgePoly_le ℓ₀ _ _ _ _)
        (fun u₁ u₂ => inLayerBCF_trInEdgePoly_mul _ _ u₁ u₂) _
    · rw [dite_eq_right_of_eq_false (eq_false hpos)]; exact hzero_props
  rw [dite_eq_right_of_eq_false (eq_false hiC)]
  by_cases hcS : off < 1 + 2 * n + 6 * P + 3 + F.length
  · rw [dite_eq_left_of_eq_true (eq_true hcS)]
    by_cases heq : ℓ₀_slot.val = n
    · rw [dite_eq_left_of_eq_true (eq_true heq)]; exact hset_props _ _ _
    · rw [dite_eq_right_of_eq_false (eq_false heq)]; exact hzero_props
  rw [dite_eq_right_of_eq_false (eq_false hcS)]
  by_cases hcC : off < 1 + 2 * n + 6 * P + 4 + 2 * F.length
  · rw [dite_eq_left_of_eq_true (eq_true hcC)]
    by_cases heq : ℓ₀_slot.val = n
    · rw [dite_eq_left_of_eq_true (eq_true heq)]
      exact horth_sum_props _
        (fun k => (hset_props _ _ _).1)
        (fun k ℓ₀ => (hset_props _ _ _).2.1 ℓ₀)
        (fun k₁ k₂ => by
          by_cases hk : k₁ = k₂
          · subst hk; simpa [← sq] using (hset_props _ _ _).2.2
          · simp only [hk, ↓reduceIte, sub_zero]
            have hdisj :
                (Finset.univ.filter fun α : Fin (2 ^ ℓ₀_slot.val) =>
                  falseClauseIdx F hunsat (Fin.cast (by rw [heq]) α) = k₁) ∩
                (Finset.univ.filter fun α : Fin (2 ^ ℓ₀_slot.val) =>
                  falseClauseIdx F hunsat (Fin.cast (by rw [heq]) α) = k₂) = ∅ := by
              ext α; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]
              rintro ⟨h1, h2⟩; exact hk (h1.symm.trans h2)
            have hm := inLayerBCF_nodeSetSum_mul (K := K) ℓ₀_slot h_slot
              (Finset.univ.filter fun α : Fin (2 ^ ℓ₀_slot.val) =>
                falseClauseIdx F hunsat (Fin.cast (by rw [heq]) α) = k₁)
              (Finset.univ.filter fun α : Fin (2 ^ ℓ₀_slot.val) =>
                falseClauseIdx F hunsat (Fin.cast (by rw [heq]) α) = k₂)
            rw [hdisj] at hm
            simpa [nodeSetSum] using hm) _
    · rw [dite_eq_right_of_eq_false (eq_false heq)]; exact hzero_props
  · rw [dite_eq_right_of_eq_false (eq_false hcC)]; exact hzero_props

private theorem trSubstVar_props (K : Type) [CommRing K] [Nontrivial K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) (P : Nat) (hP : 0 < P)
    (v : Fin (treeRefBaseVars n F.length P)) :
    (trSubstVar K F hunsat P hP v).totalDegree ≤ 2 ∧
    (∀ ℓ₀ : Fin n, layerDeg ℓ₀ (trSubstVar K F hunsat P hP v) ≤ 1) ∧
    InLayerBCF K n P
      (trSubstVar K F hunsat P hP v ^ 2 - trSubstVar K F hunsat P hP v) :=
  trSubstSlotOff_props K F hunsat P _ _ _

/-- Block-degree to per-layer-degree reduction under `trSubstHom`: every polynomial `Q` over
`baseTreeRefCNF F s` is congruent modulo `InLayerBCF` to a polynomial `q` whose degree in *every*
layer `ℓ : Fin n` is bounded by `polyBdeg blockOf Q`. -/
theorem trSubstHom_bdeg_reduce (K : Type) [CommRing K] [Nontrivial K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) (s : Nat)
    (Q : MvPolynomial (Fin (treeRefBaseVars n F.length (max s 1))) K) :
    ∃ q : MvPolynomial (LayerVar n (max s 1)) K,
      InLayerBCF K n (max s 1) (trSubstHom K F hunsat s Q - q) ∧
      ∀ ℓ₀ : Fin n, layerDeg ℓ₀ q ≤ polyBdeg (treeRefBlockOf n F.length (max s 1)) Q := by
  let P := max s 1
  have hP : 0 < P := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  let blockOf := treeRefBlockOf n F.length P
  let Ψ := trSubstHom K F hunsat s
  have hnode_var : ∀ (ℓ : Fin (n + 1)) (h : Fin P)
      (v : Fin (treeRefBaseVars n F.length P)),
      blockOf v = trNodeBlock ℓ h →
      ∃ S : Finset (Fin (2 ^ ℓ.val)), Ψ (MvPolynomial.X v) = nodeSetSum K n P ℓ h S := by
    intro ℓ h v hblk
    rcases treeRefBlockOf_fiber v with ⟨ℓ', h', hblk', hv_or⟩ | hsing
    · have heq_b : trNodeBlock (m := F.length) ℓ' h' = trNodeBlock ℓ h := hblk'.symm.trans hblk
      obtain ⟨hsl, _⟩ := mkTreeRefBlock_inj heq_b
      obtain ⟨rfl, rfl⟩ := treeRefSlotIdx_inj hsl
      rcases hv_or with rfl | ⟨r, b, rfl⟩
      · refine ⟨Finset.univ, ?_⟩
        dsimp only [Ψ, trSubstHom]
        rw [MvPolynomial.aeval_X, trSubstVar_pAct]
      · by_cases hr : r.val < ℓ'.val
        · refine ⟨Finset.univ.filter fun α => prefBit α r.val == b, ?_⟩
          dsimp only [Ψ, trSubstHom]
          rw [MvPolynomial.aeval_X, trSubstVar_D]
          simp only [hr, ↓reduceIte]; rfl
        · refine ⟨∅, ?_⟩
          dsimp only [Ψ, trSubstHom]
          rw [MvPolynomial.aeval_X, trSubstVar_D]
          simp [hr, nodeSetSum]
    · have hp_blk : blockOf (trVarPAct ℓ h) = blockOf v :=
        (treeRefBlockOf_pAct ℓ h).trans hblk.symm
      have hv_eq : trVarPAct ℓ h = v := hsing _ hp_blk
      subst hv_eq
      refine ⟨Finset.univ, ?_⟩
      dsimp only [Ψ, trSubstHom]
      rw [MvPolynomial.aeval_X, trSubstVar_pAct]
  have hnode_prod : ∀ (ℓ : Fin (n + 1)) (h : Fin P)
      (S : Finset (Fin (treeRefBaseVars n F.length P)))
      (f : Fin (treeRefBaseVars n F.length P) → Nat),
      S.Nonempty →
      (∀ u ∈ S, blockOf u = trNodeBlock ℓ h) →
      (∀ u ∈ S, 1 ≤ f u) →
      ∃ T : Finset (Fin (2 ^ ℓ.val)),
        InLayerBCF K n P ((∏ u ∈ S, Ψ (MvPolynomial.X u) ^ f u) - nodeSetSum K n P ℓ h T) := by
    intro ℓ h S f
    induction S using Finset.induction with
    | empty => intro hne; simp at hne
    | @insert a R ha ih =>
        intro _ hblk hf
        obtain ⟨Ta, hTa⟩ := hnode_var ℓ h a (hblk a (Finset.mem_insert_self a R))
        have hsq_a : InLayerBCF K n P
            (nodeSetSum K n P ℓ h Ta ^ 2 - nodeSetSum K n P ℓ h Ta) := by
          simpa [sq, Finset.inter_self] using inLayerBCF_nodeSetSum_mul (K := K) ℓ h Ta Ta
        have hpow_a : InLayerBCF K n P
            (Ψ (MvPolynomial.X a) ^ f a - nodeSetSum K n P ℓ h Ta) := by
          rw [hTa]
          exact inLayerBCF_pow_sub_self hsq_a (hf a (Finset.mem_insert_self a R))
        rw [Finset.prod_insert ha]
        by_cases hR : R.Nonempty
        · obtain ⟨TR, hTR⟩ := ih hR
            (fun u hu => hblk u (Finset.mem_insert_of_mem hu))
            (fun u hu => hf u (Finset.mem_insert_of_mem hu))
          refine ⟨Ta ∩ TR, ?_⟩
          have hid : Ψ (MvPolynomial.X a) ^ f a * (∏ u ∈ R, Ψ (MvPolynomial.X u) ^ f u) -
              nodeSetSum K n P ℓ h (Ta ∩ TR) =
              (Ψ (MvPolynomial.X a) ^ f a - nodeSetSum K n P ℓ h Ta) *
                (∏ u ∈ R, Ψ (MvPolynomial.X u) ^ f u) +
              nodeSetSum K n P ℓ h Ta *
                ((∏ u ∈ R, Ψ (MvPolynomial.X u) ^ f u) - nodeSetSum K n P ℓ h TR) +
              (nodeSetSum K n P ℓ h Ta * nodeSetSum K n P ℓ h TR -
                nodeSetSum K n P ℓ h (Ta ∩ TR)) := by ring
          rw [hid]
          exact InLayerBCF.add
            (InLayerBCF.add (InLayerBCF.mul_right _ hpow_a) (InLayerBCF.mul_left _ hTR))
            (inLayerBCF_nodeSetSum_mul ℓ h Ta TR)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hR, Finset.prod_empty, mul_one]
          exact ⟨Ta, hpow_a⟩
  have hmono_red : ∀ μ : Fin (treeRefBaseVars n F.length P) →₀ Nat,
      ∃ q : MvPolynomial (LayerVar n P) K,
        InLayerBCF K n P (Ψ (MvPolynomial.monomial μ 1) - q) ∧
        ∀ ℓ₀ : Fin n, layerDeg ℓ₀ q ≤ monoBdeg blockOf μ := by
    intro μ
    have hmon_prod : Ψ (MvPolynomial.monomial μ 1) =
        ∏ b ∈ μ.support.image blockOf,
          ∏ u ∈ μ.support.filter (fun w => blockOf w = b), Ψ (MvPolynomial.X u) ^ μ u := by
      have h1 : (MvPolynomial.monomial μ 1 :
          MvPolynomial (Fin (treeRefBaseVars n F.length P)) K) =
          ∏ u ∈ μ.support, MvPolynomial.X u ^ μ u := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod]
      rw [h1, map_prod]
      simp only [map_pow]
      exact (Finset.prod_fiberwise_of_maps_to
        (fun _ hu => Finset.mem_image_of_mem blockOf hu) _).symm
    have hblk_rep : ∀ b ∈ μ.support.image blockOf,
        ∃ g : MvPolynomial (LayerVar n P) K,
          InLayerBCF K n P
            ((∏ u ∈ μ.support.filter (fun w => blockOf w = b), Ψ (MvPolynomial.X u) ^ μ u) - g) ∧
          ∀ ℓ₀ : Fin n, layerDeg ℓ₀ g ≤ 1 := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨v₀, hv₀, rfl⟩
      let Sb := μ.support.filter (fun w => blockOf w = blockOf v₀)
      have hv₀_Sb : v₀ ∈ Sb := Finset.mem_filter.mpr ⟨hv₀, rfl⟩
      rcases treeRefBlockOf_fiber v₀ with ⟨ℓ, h, hblk₀, _⟩ | hsing
      · obtain ⟨T, hT⟩ := hnode_prod ℓ h Sb (fun u => μ u) ⟨v₀, hv₀_Sb⟩
          (fun u hu => (Finset.mem_filter.mp hu).2.trans hblk₀)
          (fun u hu => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hu).1))
        refine ⟨nodeSetSum K n P ℓ h T, hT, fun ℓ₀ => ?_⟩
        have hd := layerDeg_nodeSetSum_le (K := K) ℓ₀ ℓ h T
        split_ifs at hd <;> omega
      · have hSb_eq : Sb = {v₀} := by
          ext w; simp only [Sb, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hbw⟩; exact hsing w hbw
          · rintro rfl; exact ⟨hv₀, rfl⟩
        change ∃ g, InLayerBCF K n P ((∏ u ∈ Sb, Ψ (MvPolynomial.X u) ^ μ u) - g) ∧ _
        rw [hSb_eq, Finset.prod_singleton]
        have hv_props := trSubstVar_props K F hunsat P hP v₀
        have hΨv : Ψ (MvPolynomial.X v₀) = trSubstVar K F hunsat P hP v₀ :=
          MvPolynomial.aeval_X _ v₀
        refine ⟨Ψ (MvPolynomial.X v₀), ?_, fun ℓ₀ => hΨv ▸ hv_props.2.1 ℓ₀⟩
        rw [hΨv]
        exact inLayerBCF_pow_sub_self hv_props.2.2
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv₀))
    let gOf : Fin (treeRefBlocks n F.length P) → MvPolynomial (LayerVar n P) K :=
      fun b => if hb : b ∈ μ.support.image blockOf then (hblk_rep b hb).choose else 0
    refine ⟨∏ b ∈ μ.support.image blockOf, gOf b, ?_, fun ℓ₀ => ?_⟩
    · rw [hmon_prod]
      refine inLayerBCF_prod_sub_prod (μ.support.image blockOf) _ gOf fun b hb => ?_
      dsimp only [gOf]; simp only [hb, ↓reduceDIte]; exact (hblk_rep b hb).choose_spec.1
    · have hprod_deg : ∀ B : Finset (Fin (treeRefBlocks n F.length P)),
          (∀ b ∈ B, b ∈ μ.support.image blockOf) →
          layerDeg ℓ₀ (∏ b ∈ B, gOf b) ≤ B.card := by
        intro B
        induction B using Finset.induction with
        | empty => intro _; simp
        | @insert a R ha ih =>
            intro hsub
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
            have ha_in := hsub a (Finset.mem_insert_self a R)
            have hg_deg : layerDeg ℓ₀ (gOf a) ≤ 1 := by
              dsimp only [gOf]; simp only [ha_in, ↓reduceDIte]
              exact (hblk_rep a ha_in).choose_spec.2 ℓ₀
            have hR_deg := ih fun x hx => hsub x (Finset.mem_insert_of_mem hx)
            exact le_trans (layerDeg_mul_le ℓ₀ _ _) (by omega)
      exact hprod_deg (μ.support.image blockOf) (fun _ h => h)
  let qMono : (Fin (treeRefBaseVars n F.length P) →₀ Nat) → MvPolynomial (LayerVar n P) K :=
    fun μ => (hmono_red μ).choose
  refine ⟨∑ μ ∈ Q.support, Q.coeff μ • qMono μ, ?_, fun ℓ₀ => ?_⟩
  · nth_rw 1 [MvPolynomial.as_sum Q]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine InLayerBCF.sum Q.support _ fun μ _ => ?_
    have hsc : MvPolynomial.monomial μ (Q.coeff μ) = Q.coeff μ • MvPolynomial.monomial μ 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsc, AlgHom.map_smul_of_tower, ← smul_sub]
    exact InLayerBCF.smul _ (hmono_red μ).choose_spec.1
  · refine le_trans (layerDeg_sum_le ℓ₀ Q.support _) (Finset.sup_le fun μ hμ => ?_)
    refine le_trans (layerDeg_smul_le ℓ₀ _ _) ?_
    exact le_trans ((hmono_red μ).choose_spec.2 ℓ₀)
      (Finset.le_sup (f := monoBdeg blockOf) hμ)

private def ClauseDecomp (K : Type) [CommRing K] (n P : Nat)
    (p : MvPolynomial (LayerVar n P) K) : Prop :=
  ∃ terms : List (MvPolynomial (LayerVar n P) K × (Σ idx : Fin n, Fin (2 ^ (idx.val + 1)))),
    (∀ t ∈ terms, layerDeg t.2.1 t.1 = 0) ∧
    InLayerBCF K n P
      (p - (terms.map fun t =>
        t.1 * layerEmbed K t.2.1
          (fphpPigeonCircuit K (2 ^ (t.2.1.val + 1)) P t.2.2).toMvPoly).sum)

private theorem clauseDecomp_of_inLayerBCF {K : Type} [CommRing K] {n P : Nat}
    {p : MvPolynomial (LayerVar n P) K} (hp : InLayerBCF K n P p) :
    ClauseDecomp K n P p := by
  dsimp only [ClauseDecomp]
  exact ⟨[], (fun _ h => nomatch h), by simpa using hp⟩

private theorem inLayerBCF_nodeInd_mul_one_sub_setSum {K : Type} [CommRing K] {n P : Nat}
    (ℓ : Fin (n + 1)) (h : Fin P) (α : Fin (2 ^ ℓ.val))
    {S : Finset (Fin (2 ^ ℓ.val))} (hα : α ∈ S) :
    InLayerBCF K n P (nodeInd K n P ℓ h α * (1 - nodeSetSum K n P ℓ h S)) := by
  have h1 : nodeInd K n P ℓ h α = nodeSetSum K n P ℓ h {α} := by simp [nodeSetSum]
  have hinter : ({α} : Finset (Fin (2 ^ ℓ.val))) ∩ S = {α} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx ▸ hα⟩⟩
  have hm := inLayerBCF_nodeSetSum_mul (K := K) ℓ h {α} S
  rw [hinter, ← h1] at hm
  have hid : nodeInd K n P ℓ h α * (1 - nodeSetSum K n P ℓ h S) =
      -(nodeInd K n P ℓ h α * nodeSetSum K n P ℓ h S - nodeInd K n P ℓ h α) := by ring
  rw [hid]
  exact InLayerBCF.neg hm

private theorem trSubstHom_inLayerBCF_edgeProp (K : Type) [CommRing K] [Nontrivial K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) (s : Nat)
    {c : Clause (treeRefBaseVars n F.length (max s 1))}
    (hedge : c ∈ trEdgePropClauses n F.length (max s 1)) :
    InLayerBCF K n (max s 1) (trSubstHom K F hunsat s (clausePoly K c)) := by
  let P := max s 1
  have hP : 0 < P := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  let Ψ := trSubstHom K F hunsat s
  have hΨ_X : ∀ v, Ψ (MvPolynomial.X v) = trSubstVar K F hunsat P hP v := MvPolynomial.aeval_X _
  have hprod_imp : ∀ (ℓ₁ ℓ₂ : Fin (n + 1)) (h₁ h₂ : Fin P)
      (α₁ : Fin (2 ^ ℓ₁.val)) (S₁ : Finset (Fin (2 ^ ℓ₁.val)))
      (α₂ : Fin (2 ^ ℓ₂.val)) (S₂ : Finset (Fin (2 ^ ℓ₂.val))),
      (α₁ ∈ S₁ → α₂ ∈ S₂) →
      InLayerBCF K n P
        ((nodeInd K n P ℓ₁ h₁ α₁ * nodeInd K n P ℓ₂ h₂ α₂) *
          (nodeSetSum K n P ℓ₁ h₁ S₁ * (1 - nodeSetSum K n P ℓ₂ h₂ S₂))) := by
    intro ℓ₁ ℓ₂ h₁ h₂ α₁ S₁ α₂ S₂ himp
    have hcomm : (nodeInd K n P ℓ₁ h₁ α₁ * nodeInd K n P ℓ₂ h₂ α₂) *
        (nodeSetSum K n P ℓ₁ h₁ S₁ * (1 - nodeSetSum K n P ℓ₂ h₂ S₂)) =
        (nodeInd K n P ℓ₁ h₁ α₁ * nodeSetSum K n P ℓ₁ h₁ S₁) *
          (nodeInd K n P ℓ₂ h₂ α₂ * (1 - nodeSetSum K n P ℓ₂ h₂ S₂)) := by ring
    rw [hcomm]
    by_cases h1 : α₁ ∈ S₁
    · exact InLayerBCF.mul_left _ (inLayerBCF_nodeInd_mul_one_sub_setSum ℓ₂ h₂ α₂ (himp h1))
    · have hinter0 : ({α₁} : Finset (Fin (2 ^ ℓ₁.val))) ∩ S₁ = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hx⟩; exact h1 hx
      have hm := inLayerBCF_nodeSetSum_mul (K := K) ℓ₁ h₁ {α₁} S₁
      rw [hinter0] at hm
      exact InLayerBCF.mul_right _ (by simpa [nodeSetSum] using hm)
  dsimp only [trEdgePropClauses] at hedge
  obtain ⟨ℓ, _, h1⟩ := List.mem_flatMap.mp hedge
  obtain ⟨h, _, h2⟩ := List.mem_flatMap.mp h1
  obtain ⟨h', _, h3⟩ := List.mem_flatMap.mp h2
  let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
  let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
  have hlt_self : ℓ.val < ℓn.val := Nat.lt_succ_self ℓ.val
  have hone : ∀ bBranch : Bool, c ∈ trOneEdgePropClauses ℓ h h' bBranch →
      InLayerBCF K n P (Ψ (clausePoly K c)) := by
    intro bBranch hb
    dsimp only [trOneEdgePropClauses] at hb
    let eVar := if bBranch then trVarREdge (m := F.length) ℓc h h'
      else trVarLEdge (m := F.length) ℓc h h'
    have he_val : Ψ (MvPolynomial.X eVar) = trEdgePoly K n P ℓ h h' bBranch := by
      dsimp only [eVar]; rw [hΨ_X]
      cases bBranch
      · exact trSubstVar_lEdge K F hunsat P hP ℓ h h'
      · exact trSubstVar_rEdge K F hunsat P hP ℓ h h'
    rcases List.mem_append.mp hb with hb1 | hb2
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb1
      rcases hb1 with rfl | rfl
      · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one]
        change InLayerBCF K n P
          (Ψ (MvPolynomial.X eVar) * (1 - Ψ (MvPolynomial.X (trVarPAct ℓn h'))))
        rw [he_val, hΨ_X, trSubstVar_pAct]
        dsimp only [trEdgePoly]; rw [Finset.sum_mul]
        refine InLayerBCF.sum Finset.univ _ fun α _ => ?_
        rw [mul_assoc]
        exact InLayerBCF.mul_left _
          (inLayerBCF_nodeInd_mul_one_sub_setSum ℓn h' _ (Finset.mem_univ _))
      · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one]
        change InLayerBCF K n P
          (Ψ (MvPolynomial.X eVar) * (1 - Ψ (MvPolynomial.X (trVarD ℓn h' ℓ bBranch))))
        rw [he_val, hΨ_X, trSubstVar_D]
        simp only [hlt_self, ↓reduceIte]
        dsimp only [trEdgePoly]; rw [Finset.sum_mul]
        refine InLayerBCF.sum Finset.univ _ fun α _ => ?_
        rw [mul_assoc]
        refine InLayerBCF.mul_left _ (inLayerBCF_nodeInd_mul_one_sub_setSum ℓn h' _ ?_)
        simp [prefBit_extPref_self]
    · obtain ⟨rRaw, _, hr1⟩ := List.mem_flatMap.mp hb2
      let r : Fin n := ⟨rRaw.val, lt_trans rRaw.isLt ℓ.isLt⟩
      have hr_c : r.val < ℓc.val := rRaw.isLt
      have hr_n : r.val < ℓn.val := lt_trans rRaw.isLt (Nat.lt_succ_self _)
      obtain ⟨bb, _, hr2⟩ := List.mem_flatMap.mp hr1
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr2
      let Sc := Finset.univ.filter fun γ : Fin (2 ^ ℓc.val) => prefBit γ r.val == bb
      let Sn := Finset.univ.filter fun β : Fin (2 ^ ℓn.val) => prefBit β r.val == bb
      rcases hr2 with rfl | rfl
      · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one]
        change InLayerBCF K n P (Ψ (MvPolynomial.X eVar) *
          (Ψ (MvPolynomial.X (trVarD ℓc h r bb)) * (1 - Ψ (MvPolynomial.X (trVarD ℓn h' r bb)))))
        rw [he_val, hΨ_X, hΨ_X, trSubstVar_D, trSubstVar_D]
        simp only [hr_c, hr_n, ↓reduceIte]
        dsimp only [trEdgePoly]; rw [Finset.sum_mul]
        refine InLayerBCF.sum Finset.univ _ fun α _ =>
          hprod_imp ℓc ℓn h h' α Sc (extPref ℓ.val α bBranch) Sn fun hmem => by
            simp only [Sc, Sn, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
            rwa [prefBit_extPref_lt ℓ.val α bBranch hr_c]
      · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one]
        change InLayerBCF K n P (Ψ (MvPolynomial.X eVar) *
          (Ψ (MvPolynomial.X (trVarD ℓn h' r bb)) * (1 - Ψ (MvPolynomial.X (trVarD ℓc h r bb)))))
        rw [he_val, hΨ_X, hΨ_X, trSubstVar_D, trSubstVar_D]
        simp only [hr_n, hr_c, ↓reduceIte]
        dsimp only [trEdgePoly]; rw [Finset.sum_mul]
        refine InLayerBCF.sum Finset.univ _ fun α _ => ?_
        rw [mul_comm (nodeInd K n P ℓc h α)]
        exact hprod_imp ℓn ℓc h' h (extPref ℓ.val α bBranch) Sn α Sc fun hmem => by
          simp only [Sc, Sn, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
          rwa [prefBit_extPref_lt ℓ.val α bBranch hr_c] at hmem
  rcases List.mem_append.mp h3 with hL | hR
  · exact hone false hL
  · exact hone true hR

private theorem trSubstHom_inLayerBCF_leaf (K : Type) [CommRing K] [Nontrivial K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) (s : Nat)
    {c : Clause (treeRefBaseVars n F.length (max s 1))}
    (hleaf : c ∈ trLeafClauses F (max s 1)) :
    InLayerBCF K n (max s 1) (trSubstHom K F hunsat s (clausePoly K c)) := by
  have hP : 0 < max s 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  let Ψ := trSubstHom K F hunsat s
  change InLayerBCF K n (max s 1) (Ψ (clausePoly K c))
  have hΨ_X : ∀ v, Ψ (MvPolynomial.X v) = trSubstVar K F hunsat (max s 1) hP v :=
    MvPolynomial.aeval_X _
  dsimp only [trLeafClauses] at hleaf
  let ℓ_end : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  obtain ⟨h, _, h1⟩ := List.mem_flatMap.mp hleaf
  rcases List.mem_append.mp h1 with hcc | hcl
  · let selPoly : Fin F.length → MvPolynomial (LayerVar n (max s 1)) K := fun k =>
      nodeSetSum K n (max s 1) ℓ_end h (Finset.univ.filter fun β => falseClauseIdx F hunsat β = k)
    have hsel_orth : ∀ k₁ k₂ : Fin F.length,
        InLayerBCF K n (max s 1) (selPoly k₁ * selPoly k₂ - if k₁ = k₂ then selPoly k₁ else 0) := by
      intro k₁ k₂; dsimp only [selPoly]
      by_cases hk : k₁ = k₂
      · subst hk; simp only [↓reduceIte]
        have hm := inLayerBCF_nodeSetSum_mul (K := K) ℓ_end h
          (Finset.univ.filter fun β => falseClauseIdx F hunsat β = k₁)
          (Finset.univ.filter fun β => falseClauseIdx F hunsat β = k₁)
        simpa [Finset.inter_self] using hm
      · simp only [hk, ↓reduceIte, sub_zero]
        have hdisj :
            (Finset.univ.filter fun β => falseClauseIdx F hunsat β = k₁) ∩
            (Finset.univ.filter fun β => falseClauseIdx F hunsat β = k₂) = ∅ := by
          ext β; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          rintro ⟨e1, e2⟩; exact hk (e1.symm.trans e2)
        have hm := inLayerBCF_nodeSetSum_mul (K := K) ℓ_end h
          (Finset.univ.filter fun β => falseClauseIdx F hunsat β = k₁)
          (Finset.univ.filter fun β => falseClauseIdx F hunsat β = k₂)
        rw [hdisj] at hm; simpa [nodeSetSum] using hm
    have hsteps := inLayerBCF_disjointSum_steps
      (trVarCChain ℓ_end h) (trVarCSel ℓ_end h) (trVarPAct ℓ_end h) Ψ selPoly hsel_orth
      (fun j => by rw [hΨ_X, trSubstVar_cChain])
      (fun k => by rw [hΨ_X, trSubstVar_cSel])
    have hsum_sel : (∑ k : Fin F.length, selPoly k) =
        nodeSetSum K n (max s 1) ℓ_end h Finset.univ := by
      dsimp only [selPoly, nodeSetSum]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_eq_single (falseClauseIdx F hunsat β)]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hzM : Ψ (MvPolynomial.X (trVarCChain ℓ_end h ⟨F.length, Nat.lt_succ_self _⟩)) =
        nodeSetSum K n (max s 1) ℓ_end h Finset.univ := by
      rw [hΨ_X, trSubstVar_cChain, ← hsum_sel]
      exact Finset.sum_congr rfl fun k _ => by simp only [k.isLt, ↓reduceIte]; rfl
    have htot : Ψ (MvPolynomial.X (trVarPAct ℓ_end h)) =
        nodeSetSum K n (max s 1) ℓ_end h Finset.univ := by
      rw [hΨ_X, trSubstVar_pAct]
    have htot_sq : InLayerBCF K n (max s 1)
        (nodeSetSum K n (max s 1) ℓ_end h Finset.univ *
          (1 - nodeSetSum K n (max s 1) ℓ_end h Finset.univ)) := by
      have hm := inLayerBCF_nodeSetSum_mul (K := K) ℓ_end h Finset.univ Finset.univ
      rw [Finset.inter_self] at hm
      have hid : nodeSetSum K n (max s 1) ℓ_end h Finset.univ *
            (1 - nodeSetSum K n (max s 1) ℓ_end h Finset.univ) =
          -(nodeSetSum K n (max s 1) ℓ_end h Finset.univ *
            nodeSetSum K n (max s 1) ℓ_end h Finset.univ -
            nodeSetSum K n (max s 1) ℓ_end h Finset.univ) := by ring
      rw [hid]; exact InLayerBCF.neg hm
    rcases hsteps.2 c hcc with hmem | rfl | rfl
    · exact hmem
    · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one, hzM, htot]
      exact htot_sq
    · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one, hzM, htot]
      exact htot_sq
  · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hcl
    obtain ⟨lt, hlt_mem, rfl⟩ := List.mem_map.mp hk
    simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one,
      hΨ_X, trSubstVar_cSel, trSubstVar_D, lt.var.isLt]
    let Sk := Finset.univ.filter fun β : Fin (2 ^ n) => falseClauseIdx F hunsat β = k
    let Sd := Finset.univ.filter fun β : Fin (2 ^ n) => prefBit β lt.var.val == !lt.sign
    have hinter : Sk ∩ Sd = Sk := by
      ext β; simp only [Finset.mem_inter, Sk, Sd, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h.1, fun hk_eq => ⟨hk_eq, ?_⟩⟩
      have hlt_k : lt ∈ F[(falseClauseIdx F hunsat β).val] := by
        simpa [hk_eq] using hlt_mem
      simp [falseClauseIdx_lit_bit F hunsat β hlt_k]
    have hm := inLayerBCF_nodeSetSum_mul (K := K) ℓ_end h Sk Sd
    rw [hinter] at hm
    have hid : nodeSetSum K n (max s 1) ℓ_end h Sk *
          (1 - nodeSetSum K n (max s 1) ℓ_end h Sd) =
        -(nodeSetSum K n (max s 1) ℓ_end h Sk * nodeSetSum K n (max s 1) ℓ_end h Sd -
          nodeSetSum K n (max s 1) ℓ_end h Sk) := by ring
    rw [hid]; exact InLayerBCF.neg hm

private theorem trSubstHom_clause_decomp_inChain (K : Type) [CommRing K] [Nontrivial K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) (s : Nat)
    {c : Clause (treeRefBaseVars n F.length (max s 1))}
    (hin : c ∈ trInChainClauses n F.length (max s 1)) :
    ClauseDecomp K n (max s 1) (trSubstHom K F hunsat s (clausePoly K c)) := by
  have hP : 0 < max s 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  let Ψ := trSubstHom K F hunsat s
  change ClauseDecomp K n (max s 1) (Ψ (clausePoly K c))
  have hΨ_X : ∀ v, Ψ (MvPolynomial.X v) = trSubstVar K F hunsat (max s 1) hP v :=
    MvPolynomial.aeval_X _
  dsimp only [trInChainClauses] at hin
  obtain ⟨ℓ, _, h1⟩ := List.mem_flatMap.mp hin
  obtain ⟨h', _, hc_ds⟩ := List.mem_flatMap.mp h1
  let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
  let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
  have hsteps := inLayerBCF_disjointSum_steps (trVarInChain ℓn h') (trInEdgeVar ℓ h')
    (trVarPAct ℓn h') Ψ (fun t => trInEdgePoly K n (max s 1) ℓ h' t)
    (fun t₁ t₂ => inLayerBCF_trInEdgePoly_mul ℓ h' t₁ t₂)
    (fun j => by rw [hΨ_X, trSubstVar_inChain])
    (fun t => by rw [hΨ_X, trSubstVar_inEdge])
  have hin_sum : (∑ t : Fin (2 * max s 1), trInEdgePoly K n (max s 1) ℓ h' t) =
      ∑ β : Fin (2 ^ (ℓ.val + 1)),
        (∑ h : Fin (max s 1), nodeInd K n (max s 1) ℓc h (shrPref ℓ.val β)) *
          nodeInd K n (max s 1) ℓn h' β := by
    have hsplit2P : (∑ t : Fin (2 * max s 1), trInEdgePoly K n (max s 1) ℓ h' t) =
        (∑ h : Fin (max s 1), trEdgePoly K n (max s 1) ℓ h h' false) +
          (∑ h : Fin (max s 1), trEdgePoly K n (max s 1) ℓ h h' true) := by
      let s0 : Finset (Fin (2 * max s 1)) :=
        Finset.univ.image fun h : Fin (max s 1) => ⟨h.val, by omega⟩
      let s1 : Finset (Fin (2 * max s 1)) :=
        Finset.univ.image fun h : Fin (max s 1) => ⟨max s 1 + h.val, by omega⟩
      have hdisj : Disjoint s0 s1 := by
        rw [Finset.disjoint_left]; intro t ha hb
        rcases Finset.mem_image.mp ha with ⟨h₁, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨h₂, _, he⟩
        have hv := congrArg Fin.val he; dsimp only at hv; omega
      have hunion : s0 ∪ s1 = Finset.univ := by
        ext t; simp only [Finset.mem_union, Finset.mem_univ, iff_true, s0, s1,
          Finset.mem_image, true_and]
        by_cases ht : t.val < max s 1
        · exact Or.inl ⟨⟨t.val, ht⟩, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨t.val - max s 1, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      rw [← hunion, Finset.sum_union hdisj]
      dsimp only [s0, s1]
      rw [Finset.sum_image (fun a _ b _ he => Fin.ext (by simpa using congrArg Fin.val he)),
        Finset.sum_image (fun a _ b _ he => by
          have hv := congrArg Fin.val he; dsimp only at hv; exact Fin.ext (by omega))]
      congr 1
      · refine Finset.sum_congr rfl fun h _ => ?_
        dsimp only [trInEdgePoly]; simp [h.isLt]
      · refine Finset.sum_congr rfl fun h _ => ?_
        dsimp only [trInEdgePoly]
        have hnot : ¬ max s 1 + h.val < max s 1 := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
    rw [hsplit2P]; dsimp only [trEdgePoly]
    conv_lhs => enter [1]; rw [Finset.sum_comm]
    conv_lhs => enter [2]; rw [Finset.sum_comm]
    have hbij : ∀ f : Fin (2 ^ (ℓ.val + 1)) → MvPolynomial (LayerVar n (max s 1)) K,
        (∑ β : Fin (2 ^ (ℓ.val + 1)), f β) =
          (∑ α : Fin (2 ^ ℓ.val), f (extPref ℓ.val α false)) +
            (∑ α : Fin (2 ^ ℓ.val), f (extPref ℓ.val α true)) := by
      intro f
      let eF : Finset (Fin (2 ^ (ℓ.val + 1))) :=
        Finset.univ.image fun α : Fin (2 ^ ℓ.val) => extPref ℓ.val α false
      let eT : Finset (Fin (2 ^ (ℓ.val + 1))) :=
        Finset.univ.image fun α : Fin (2 ^ ℓ.val) => extPref ℓ.val α true
      have hd : Disjoint eF eT := by
        rw [Finset.disjoint_left]; intro β ha hb
        rcases Finset.mem_image.mp ha with ⟨α₁, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨α₂, _, he⟩
        have := (extPref_inj ℓ.val he).2; cases this
      have hu : eF ∪ eT = Finset.univ := by
        ext β; simp only [Finset.mem_union, Finset.mem_univ, iff_true, eF, eT,
          Finset.mem_image, true_and]
        cases hb : prefBit β ℓ.val
        · exact Or.inl ⟨shrPref ℓ.val β, by rw [← hb, extPref_shrPref]⟩
        · exact Or.inr ⟨shrPref ℓ.val β, by rw [← hb, extPref_shrPref]⟩
      rw [← hu, Finset.sum_union hd]
      dsimp only [eF, eT]
      rw [Finset.sum_image (fun _ _ _ _ he => (extPref_inj ℓ.val he).1),
        Finset.sum_image (fun _ _ _ _ he => (extPref_inj ℓ.val he).1)]
    rw [hbij]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ => ?_ <;>
      (simp only [shrPref_extPref, Finset.sum_mul]; rfl)
  have hz2P : Ψ (MvPolynomial.X (trVarInChain ℓn h' ⟨2 * max s 1, Nat.lt_succ_self _⟩)) =
      ∑ t : Fin (2 * max s 1), trInEdgePoly K n (max s 1) ℓ h' t := by
    rw [hΨ_X, trSubstVar_inChain]
    exact Finset.sum_congr rfl fun u _ => by simp only [u.isLt, ↓reduceIte]
  have htot : Ψ (MvPolynomial.X (trVarPAct ℓn h')) =
      nodeSetSum K n (max s 1) ℓn h' Finset.univ := by
    rw [hΨ_X, trSubstVar_pAct]
  have hz_mul_one_sub : InLayerBCF K n (max s 1)
      ((∑ t : Fin (2 * max s 1), trInEdgePoly K n (max s 1) ℓ h' t) *
        (1 - nodeSetSum K n (max s 1) ℓn h' Finset.univ)) := by
    rw [hin_sum, Finset.sum_mul]
    refine InLayerBCF.sum Finset.univ _ fun β _ => ?_
    rw [mul_assoc]
    exact InLayerBCF.mul_left _
      (inLayerBCF_nodeInd_mul_one_sub_setSum ℓn h' β (Finset.mem_univ β))
  rcases hsteps.2 c hc_ds with hmem | rfl | rfl
  · exact clauseDecomp_of_inLayerBCF hmem
  · apply clauseDecomp_of_inLayerBCF
    simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one, hz2P, htot]
    exact hz_mul_one_sub
  · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one, hz2P, htot]
    by_cases hℓ0 : ℓ.val = 0
    · apply clauseDecomp_of_inLayerBCF
      have hsum_eq_tot : (∑ t : Fin (2 * max s 1), trInEdgePoly K n (max s 1) ℓ h' t) =
          nodeSetSum K n (max s 1) ℓn h' Finset.univ := by
        rw [hin_sum]; dsimp only [nodeSetSum]
        refine Finset.sum_congr rfl fun β _ => ?_
        have h1 : (∑ h : Fin (max s 1), nodeInd K n (max s 1) ℓc h (shrPref ℓ.val β)) = 1 := by
          rw [Finset.sum_eq_single ⟨0, hP⟩]
          · dsimp only [nodeInd, ℓc]; simp [hℓ0]
          · intro h _ hne
            have hnv : h.val ≠ 0 := fun ev => hne (Fin.ext ev)
            dsimp only [nodeInd, ℓc]; simp [hℓ0, hnv]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        rw [h1, one_mul]
      rw [hsum_eq_tot]
      have hsq : InLayerBCF K n (max s 1)
          (nodeSetSum K n (max s 1) ℓn h' Finset.univ ^ 2 -
            nodeSetSum K n (max s 1) ℓn h' Finset.univ) := by
        simpa [sq, Finset.inter_self] using
          inLayerBCF_nodeSetSum_mul (K := K) ℓn h' Finset.univ Finset.univ
      have hid : nodeSetSum K n (max s 1) ℓn h' Finset.univ *
            (1 - nodeSetSum K n (max s 1) ℓn h' Finset.univ) =
          -(nodeSetSum K n (max s 1) ℓn h' Finset.univ ^ 2 -
            nodeSetSum K n (max s 1) ℓn h' Finset.univ) := by ring
      rw [hid]; exact InLayerBCF.neg hsq
    · let idx : Fin n := ⟨ℓ.val - 1, by omega⟩
      have hpow : 2 ^ ℓ.val = 2 ^ (idx.val + 1) := by dsimp only [idx]; congr 1; omega
      let terms : List (MvPolynomial (LayerVar n (max s 1)) K ×
          (Σ i : Fin n, Fin (2 ^ (i.val + 1)))) :=
        (List.finRange (2 ^ (ℓ.val + 1))).map fun β =>
          (nodeInd K n (max s 1) ℓn h' β, ⟨idx, Fin.cast hpow (shrPref ℓ.val β)⟩)
      refine ⟨terms, ?_, ?_⟩
      · intro t ht
        obtain ⟨β, _, rfl⟩ := List.mem_map.mp ht
        apply Nat.eq_zero_of_le_zero
        have hd := layerDeg_nodeInd_le (K := K) idx ℓn h' β
        have hne : ℓn.val ≠ idx.val + 1 := by dsimp only [ℓn, idx]; omega
        simpa [hne] using hd
      · have hterms_eq :
            (terms.map fun t =>
              t.1 * layerEmbed K t.2.1
                (fphpPigeonCircuit K (2 ^ (t.2.1.val + 1)) (max s 1) t.2.2).toMvPoly).sum =
            nodeSetSum K n (max s 1) ℓn h' Finset.univ -
              ∑ t : Fin (2 * max s 1), trInEdgePoly K n (max s 1) ℓ h' t := by
          dsimp only [terms]
          rw [List.map_map, ← Fin.sum_univ_def, hin_sum]
          have hpt : ∀ β : Fin (2 ^ (ℓ.val + 1)),
              nodeInd K n (max s 1) ℓn h' β *
                layerEmbed K idx
                  (fphpPigeonCircuit K (2 ^ (idx.val + 1)) (max s 1)
                    (Fin.cast hpow (shrPref ℓ.val β))).toMvPoly =
              nodeInd K n (max s 1) ℓn h' β -
                (∑ h : Fin (max s 1), nodeInd K n (max s 1) ℓc h (shrPref ℓ.val β)) *
                  nodeInd K n (max s 1) ℓn h' β := by
            intro β
            rw [toMvPoly_fphpPigeonCircuit, map_sub, map_one, map_sum, mul_sub, mul_one,
              Finset.mul_sum, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun h _ => ?_
            rw [mul_comm]; congr 1
            have hℓc_eq : ℓc = ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ := by
              apply Fin.ext; dsimp only [ℓc, idx]; omega
            dsimp only [nodeInd]
            simp only [show ℓc.val ≠ 0 from hℓ0, ↓reduceDIte, layerEmbed,
              MvPolynomial.rename_X, mkLayerVar]
            rfl
          dsimp only [Function.comp_def]
          rw [Finset.sum_congr rfl fun β _ => hpt β, Finset.sum_sub_distrib]; rfl
        rw [hterms_eq]
        have hid : nodeSetSum K n (max s 1) ℓn h' Finset.univ *
              (1 - ∑ t : Fin (2 * max s 1), trInEdgePoly K n (max s 1) ℓ h' t) -
            (nodeSetSum K n (max s 1) ℓn h' Finset.univ -
              ∑ t : Fin (2 * max s 1), trInEdgePoly K n (max s 1) ℓ h' t) =
            (∑ t : Fin (2 * max s 1), trInEdgePoly K n (max s 1) ℓ h' t) *
              (1 - nodeSetSum K n (max s 1) ℓn h' Finset.univ) := by ring
        rw [hid]; exact hz_mul_one_sub

private theorem trSubstHom_clause_decomp (K : Type) [CommRing K] [Nontrivial K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) (s : Nat)
    {c : Clause (treeRefBaseVars n F.length (max s 1))}
    (hc : c ∈ baseTreeRefCNF F s) :
    ClauseDecomp K n (max s 1) (trSubstHom K F hunsat s (clausePoly K c)) := by
  dsimp only [baseTreeRefCNF] at hc
  have hP : 0 < max s 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  let Ψ := trSubstHom K F hunsat s
  change ClauseDecomp K n (max s 1) (Ψ (clausePoly K c))
  have hΨ_X : ∀ v, Ψ (MvPolynomial.X v) = trSubstVar K F hunsat (max s 1) hP v :=
    MvPolynomial.aeval_X _
  rcases List.mem_append.mp hc with h15 | hleaf
  · rcases List.mem_append.mp h15 with h14 | hedge
    · rcases List.mem_append.mp h14 with h13 | hin
      · rcases List.mem_append.mp h13 with h12 | hout
        · rcases List.mem_append.mp h12 with hroot | hcons
          · apply clauseDecomp_of_inLayerBCF
            dsimp only [trRootClauses] at hroot
            rcases List.mem_append.mp hroot with hr0 | hrpos
            · simp only [List.mem_singleton] at hr0; subst hr0
              simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                mul_one, litPoly, ↓reduceIte, map_sub, map_one, hΨ_X, trSubstVar_pAct]
              have h1 : nodeSetSum K n (max s 1) 0 ⟨0, hP⟩ Finset.univ = 1 := by
                dsimp only [nodeSetSum]
                have huniv : (Finset.univ : Finset (Fin (2 ^ (0 : Fin (n + 1)).val))) = {0} := by
                  ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
                  apply Fin.ext; have := x.isLt; simp at this ⊢; omega
                rw [huniv, Finset.sum_singleton, nodeInd_zero]; simp
              rw [h1, sub_self]; exact InLayerBCF.zero
            · obtain ⟨h, _, hh⟩ := List.mem_filterMap.mp hrpos
              split_ifs at hh with hz
              simp only [Option.some.injEq] at hh; subst hh
              simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, hΨ_X, trSubstVar_pAct]
              have h0_sum : nodeSetSum K n (max s 1) 0 h Finset.univ = 0 := by
                dsimp only [nodeSetSum]
                exact Finset.sum_eq_zero fun α _ => by rw [nodeInd_zero]; simp only [hz, ↓reduceIte]
              rw [h0_sum]; exact InLayerBCF.zero
          · apply clauseDecomp_of_inLayerBCF
            dsimp only [trConsistClauses] at hcons
            obtain ⟨ℓ, _, h1⟩ := List.mem_flatMap.mp hcons
            obtain ⟨h, _, h2⟩ := List.mem_flatMap.mp h1
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp h2
            simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
              mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, hΨ_X, trSubstVar_D]
            by_cases hr : r.val < ℓ.val
            · simp only [hr, ↓reduceIte]
              have hdisj :
                  (Finset.univ.filter fun α : Fin (2 ^ ℓ.val) => prefBit α r.val == false) ∩
                  (Finset.univ.filter fun α : Fin (2 ^ ℓ.val) => prefBit α r.val == true) = ∅ := by
                ext α; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false]
                cases prefBit α r.val <;> simp
              have hm := inLayerBCF_nodeSetSum_mul (K := K) ℓ h
                (Finset.univ.filter fun α => prefBit α r.val == false)
                (Finset.univ.filter fun α => prefBit α r.val == true)
              rw [hdisj] at hm; simpa [nodeSetSum] using hm
            · simp only [hr, ↓reduceIte, mul_zero]; exact InLayerBCF.zero
        · dsimp only [trOutChainClauses] at hout
          obtain ⟨ℓ, _, h1⟩ := List.mem_flatMap.mp hout
          obtain ⟨h, _, h2⟩ := List.mem_flatMap.mp h1
          let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
          let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
          have hout_one : ∀ (bBranch : Bool)
              (z : Fin (max s 1 + 1) → Fin (treeRefBaseVars n F.length (max s 1)))
              (item : Fin (max s 1) → Fin (treeRefBaseVars n F.length (max s 1))),
              (∀ j, Ψ (MvPolynomial.X (z j)) =
                ∑ h' : Fin (max s 1),
                  if h'.val < j.val then trEdgePoly K n (max s 1) ℓ h h' bBranch else 0) →
              (∀ h', Ψ (MvPolynomial.X (item h')) = trEdgePoly K n (max s 1) ℓ h h' bBranch) →
              c ∈ disjointSumClauses (max s 1) z item (trVarPAct ℓc h) →
              ClauseDecomp K n (max s 1) (Ψ (clausePoly K c)) := by
            intro bBranch z item hz hitem hc_ds
            have hsteps := inLayerBCF_disjointSum_steps z item (trVarPAct ℓc h) Ψ
              (fun h' => trEdgePoly K n (max s 1) ℓ h h' bBranch)
              (fun h'₁ h'₂ => inLayerBCF_trEdgePoly_mul_out ℓ h h'₁ h'₂ bBranch) hz hitem
            have hzP : Ψ (MvPolynomial.X (z ⟨max s 1, Nat.lt_succ_self _⟩)) =
                ∑ h' : Fin (max s 1), trEdgePoly K n (max s 1) ℓ h h' bBranch := by
              rw [hz]; refine Finset.sum_congr rfl fun h' _ => by simp only [h'.isLt, ↓reduceIte]
            have htot : Ψ (MvPolynomial.X (trVarPAct ℓc h)) =
                nodeSetSum K n (max s 1) ℓc h Finset.univ := by
              rw [hΨ_X, trSubstVar_pAct]
            have hz_mul_one_sub : InLayerBCF K n (max s 1)
                ((∑ h' : Fin (max s 1), trEdgePoly K n (max s 1) ℓ h h' bBranch) *
                  (1 - nodeSetSum K n (max s 1) ℓc h Finset.univ)) := by
              rw [Finset.sum_mul]
              refine InLayerBCF.sum Finset.univ _ fun h' _ => ?_
              dsimp only [trEdgePoly]; rw [Finset.sum_mul]
              refine InLayerBCF.sum Finset.univ _ fun α _ => ?_
              have hcomm : (nodeInd K n (max s 1) ℓc h α *
                    nodeInd K n (max s 1) ℓn h' (extPref ℓ.val α bBranch)) *
                  (1 - nodeSetSum K n (max s 1) ℓc h Finset.univ) =
                  nodeInd K n (max s 1) ℓn h' (extPref ℓ.val α bBranch) *
                    (nodeInd K n (max s 1) ℓc h α *
                      (1 - nodeSetSum K n (max s 1) ℓc h Finset.univ)) := by ring
              rw [hcomm]
              exact InLayerBCF.mul_left _
                (inLayerBCF_nodeInd_mul_one_sub_setSum ℓc h α (Finset.mem_univ α))
            rcases hsteps.2 c hc_ds with hmem | rfl | rfl
            · exact clauseDecomp_of_inLayerBCF hmem
            · apply clauseDecomp_of_inLayerBCF
              simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one,
                hzP, htot]
              exact hz_mul_one_sub
            · simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                mul_one, litPoly, Bool.false_eq_true, ↓reduceIte, map_mul, map_sub, map_one,
                hzP, htot]
              let terms : List (MvPolynomial (LayerVar n (max s 1)) K ×
                  (Σ idx : Fin n, Fin (2 ^ (idx.val + 1)))) :=
                (List.finRange (2 ^ ℓ.val)).map fun α =>
                  (nodeInd K n (max s 1) ℓc h α, ⟨ℓ, extPref ℓ.val α bBranch⟩)
              refine ⟨terms, ?_, ?_⟩
              · intro t ht
                obtain ⟨α, _, rfl⟩ := List.mem_map.mp ht
                apply Nat.eq_zero_of_le_zero
                have hd := layerDeg_nodeInd_le (K := K) ℓ ℓc h α
                have hne : ℓc.val ≠ ℓ.val + 1 := by dsimp only [ℓc]; omega
                simpa [hne] using hd
              · have hterms_eq :
                    (terms.map fun t =>
                      t.1 * layerEmbed K t.2.1
                        (fphpPigeonCircuit K (2 ^ (t.2.1.val + 1)) (max s 1) t.2.2).toMvPoly).sum =
                    nodeSetSum K n (max s 1) ℓc h Finset.univ -
                      ∑ h' : Fin (max s 1), trEdgePoly K n (max s 1) ℓ h h' bBranch := by
                  dsimp only [terms]
                  rw [List.map_map, ← Fin.sum_univ_def]
                  have hpt : ∀ α : Fin (2 ^ ℓ.val),
                      nodeInd K n (max s 1) ℓc h α *
                        layerEmbed K ℓ
                          (fphpPigeonCircuit K (2 ^ (ℓ.val + 1)) (max s 1)
                            (extPref ℓ.val α bBranch)).toMvPoly =
                      nodeInd K n (max s 1) ℓc h α -
                        ∑ h' : Fin (max s 1),
                          nodeInd K n (max s 1) ℓc h α *
                            nodeInd K n (max s 1) ℓn h' (extPref ℓ.val α bBranch) := by
                    intro α
                    rw [toMvPoly_fphpPigeonCircuit, map_sub, map_one, map_sum, mul_sub, mul_one,
                      Finset.mul_sum]
                    congr 1; refine Finset.sum_congr rfl fun h' _ => ?_
                    rw [nodeInd_succ]; simp [layerEmbed, mkLayerVar]
                  dsimp only [Function.comp_def]
                  rw [Finset.sum_congr rfl fun α _ => hpt α, Finset.sum_sub_distrib, Finset.sum_comm]
                  rfl
                rw [hterms_eq]
                have hid : nodeSetSum K n (max s 1) ℓc h Finset.univ *
                      (1 - ∑ h' : Fin (max s 1), trEdgePoly K n (max s 1) ℓ h h' bBranch) -
                    (nodeSetSum K n (max s 1) ℓc h Finset.univ -
                      ∑ h' : Fin (max s 1), trEdgePoly K n (max s 1) ℓ h h' bBranch) =
                    (∑ h' : Fin (max s 1), trEdgePoly K n (max s 1) ℓ h h' bBranch) *
                      (1 - nodeSetSum K n (max s 1) ℓc h Finset.univ) := by ring
                rw [hid]; exact hz_mul_one_sub
          rcases List.mem_append.mp h2 with hL | hR
          · exact hout_one false (trVarLChain ℓc h) (trVarLEdge ℓc h)
              (fun j => by rw [hΨ_X, trSubstVar_lChain])
              (fun h' => by rw [hΨ_X, trSubstVar_lEdge]) hL
          · exact hout_one true (trVarRChain ℓc h) (trVarREdge ℓc h)
              (fun j => by rw [hΨ_X, trSubstVar_rChain])
              (fun h' => by rw [hΨ_X, trSubstVar_rEdge]) hR
      · exact trSubstHom_clause_decomp_inChain K F hunsat s hin
    · exact clauseDecomp_of_inLayerBCF (trSubstHom_inLayerBCF_edgeProp K F hunsat s hedge)
  · exact clauseDecomp_of_inLayerBCF (trSubstHom_inLayerBCF_leaf K F hunsat s hleaf)

/-- Main clause-annihilation theorem: whenever `1 ≤ d`, `2 * d ≤ max s 1`, `F.Unsatisfiable`, and
`polyBdeg blockOf Q < d`, `multiPigeonReduce` annihilates `trSubstHom (Q * clausePoly K c)` for
every clause `c ∈ baseTreeRefCNF F s`. -/
theorem trSubstHom_mul_clause_reduce_zero (K : Type) [Field K] {n d : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) (s : Nat)
    (hd1 : 1 ≤ d) (hd : 2 * d ≤ max s 1)
    {Q : MvPolynomial (Fin (treeRefBaseVars n F.length (max s 1))) K}
    (hQ : polyBdeg (treeRefBlockOf n F.length (max s 1)) Q < d)
    {c : Clause (treeRefBaseVars n F.length (max s 1))}
    (hc : c ∈ baseTreeRefCNF F s) :
    multiPigeonReduce K n (max s 1) d
      (trSubstHom K F hunsat s (Q * clausePoly K c)) = 0 := by
  let P := max s 1
  let Ψ := trSubstHom K F hunsat s
  obtain ⟨q, hq_bcf, hq_deg⟩ := trSubstHom_bdeg_reduce K F hunsat s Q
  obtain ⟨terms, ht_deg, ht_bcf⟩ := trSubstHom_clause_decomp K F hunsat s hc
  let S_terms := (terms.map fun t =>
    t.1 * layerEmbed K t.2.1 (fphpPigeonCircuit K (2 ^ (t.2.1.val + 1)) P t.2.2).toMvPoly).sum
  have hdiff_bcf : InLayerBCF K n P (Ψ (Q * clausePoly K c) - q * S_terms) := by
    rw [map_mul]
    have hid : Ψ Q * Ψ (clausePoly K c) - q * S_terms =
        (Ψ Q - q) * Ψ (clausePoly K c) + q * (Ψ (clausePoly K c) - S_terms) := by ring
    rw [hid]
    exact InLayerBCF.add (InLayerBCF.mul_right _ hq_bcf) (InLayerBCF.mul_left _ ht_bcf)
  have hdiff0 := multiPigeonReduce_eq_zero_of_inLayerBCF K hd hdiff_bcf
  rw [map_sub, sub_eq_zero] at hdiff0
  rw [hdiff0]
  have hgen : ∀ ts : List (MvPolynomial (LayerVar n P) K × (Σ idx : Fin n, Fin (2 ^ (idx.val + 1)))),
      (∀ t ∈ ts, layerDeg t.2.1 t.1 = 0) →
      multiPigeonReduce K n P d
        (q * (ts.map fun t =>
          t.1 * layerEmbed K t.2.1
            (fphpPigeonCircuit K (2 ^ (t.2.1.val + 1)) P t.2.2).toMvPoly).sum) = 0 := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons t rs ih =>
        rw [List.map_cons, List.sum_cons, mul_add, map_add, ← mul_assoc]
        have hqt_deg : layerDeg t.2.1 (q * t.1) < d := by
          have h1 := layerDeg_mul_le t.2.1 q t.1
          have h2 := hts t List.mem_cons_self
          have h3 := hq_deg t.2.1
          omega
        rw [multiPigeonReduce_mul_fphpPigeon_zero K hd1 hd t.2.1 t.2.2 hqt_deg, zero_add]
        exact ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
  exact hgen terms ht_deg

/-! ## Section 4: Arbitrary-Field Block-Degree and Exponential Monomial-Size Lower Bounds -/

private theorem algNS_subst_bdeg_lb (K : Type) [Field K] {n d : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) (s : Nat)
    (_hd1 : 1 ≤ d) (hd : 2 * d ≤ max s 1)
    (F₀ : CNF (treeRefBaseVars n F.length (max s 1)))
    (hF₀ : ∀ c ∈ F₀, ∀ {Q : MvPolynomial (Fin (treeRefBaseVars n F.length (max s 1))) K},
      polyBdeg (treeRefBlockOf n F.length (max s 1)) Q < d →
      multiPigeonReduce K n (max s 1) d (trSubstHom K F hunsat s (Q * clausePoly K c)) = 0)
    (π : AlgNSRefutation K (F₀.map (clausePoly K))) :
    d ≤ π.bdeg (treeRefBlockOf n F.length (max s 1)) := by
  by_contra hlt
  let P := max s 1
  have hdP : 2 * d ≤ P := hd
  have hP : 0 < P := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  let blockOf := treeRefBlockOf n F.length P
  let Ψ := trSubstHom K F hunsat s
  let axList := F₀.map (clausePoly K)
  have hax0 : ∀ j : Fin axList.length,
      multiPigeonReduce K n P d
        (Ψ ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axList[j.val])) = 0 := by
    intro j
    let p_j := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
    by_cases hz : p_j = 0 ∨ axList[j.val] = 0
    · rcases hz with hp0 | ha0
      · change multiPigeonReduce K n P d (Ψ (p_j * axList[j.val])) = 0
        rw [hp0, zero_mul, map_zero, map_zero]
      · rw [ha0, mul_zero, map_zero, map_zero]
    · have hle_sup : polyBdeg blockOf p_j + polyBdeg blockOf axList[j.val] ≤ π.bdeg blockOf := by
        dsimp only [AlgNSRefutation.bdeg]
        refine le_trans ?_ (le_max_left _ _)
        have hterm := Finset.le_sup (f := fun i : Fin axList.length =>
          let p := π.axPolys[i.val]'(by rw [π.axLen]; exact i.isLt)
          if p = 0 ∨ axList[i.val] = 0 then 0
          else polyBdeg blockOf p + polyBdeg blockOf axList[i.val])
          (Finset.mem_univ j)
        dsimp only at hterm
        dsimp only [p_j] at hz
        simp only [hz, ↓reduceIte] at hterm
        exact hterm
      have hp_lt : polyBdeg blockOf p_j < d := by
        dsimp only [blockOf, P] at hlt hle_sup ⊢; omega
      have hj_lt : j.val < F₀.length := by simpa [axList] using j.isLt
      change multiPigeonReduce K n P d (Ψ (p_j * axList[j.val])) = 0
      have hax_eq : axList[j.val] = clausePoly K (F₀[j.val]'hj_lt) := by simp [axList]
      rw [hax_eq]
      exact hF₀ (F₀[j.val]'hj_lt) (List.getElem_mem hj_lt) hp_lt
  have hbool0 : ∀ v : Fin (treeRefBaseVars n F.length P),
      multiPigeonReduce K n P d
        (Ψ (π.boolPolys v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v))) = 0 := by
    intro v
    apply multiPigeonReduce_eq_zero_of_inLayerBCF K hdP
    rw [map_mul, map_sub, map_pow, show Ψ (MvPolynomial.X v) = trSubstVar K F hunsat P hP v from
      MvPolynomial.aeval_X _ v]
    exact InLayerBCF.mul_left _ (trSubstVar_props K F hunsat P hP v).2.2
  have h1 := congrArg (fun x => multiPigeonReduce K n P d (Ψ x)) π.sum_eq_one
  simp only [map_add, map_sum, map_one, multiPigeonReduce_one K hdP] at h1
  rw [Finset.sum_eq_zero (fun j _ => hax0 j), Finset.sum_eq_zero (fun v _ => hbool0 v),
    add_zero] at h1
  have h01 := congrArg (MvPolynomial.eval fun _ => (0 : K)) h1
  simp only [map_zero, map_one] at h01
  exact zero_ne_one h01

/-- **Arbitrary-Field `NS` Block-Degree Lower Bound on `baseTreeRefCNF`
(`baseTreeRef_unsat_ns_bdeg_lb`):** when `F` is unsatisfiable and `2 ≤ s`, every Nullstellensatz
refutation of `baseTreeRefCNF F s` over any field `K` has block-degree at least `s / 2`. -/
theorem baseTreeRef_unsat_ns_bdeg_lb (K : Type) [Field K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) {s : Nat} (hs : 2 ≤ s)
    (π : AlgNSRefutation K ((baseTreeRefCNF F s).map (clausePoly K))) :
    s / 2 ≤ π.bdeg (treeRefBlockOf n F.length (max s 1)) :=
  algNS_subst_bdeg_lb K F hunsat s (by omega) (by omega) (baseTreeRefCNF F s)
    (fun _ hc _ hQ => trSubstHom_mul_clause_reduce_zero K F hunsat s (by omega) (by omega) hQ hc) π

private theorem finsupp_peel_one {σ : Type} [DecidableEq σ] {μ : σ →₀ Nat}
    (hpos : 1 ≤ μ.sum fun _ e => e) :
    ∃ (v : σ) (ν : σ →₀ Nat),
      μ = Finsupp.single v 1 + ν ∧ (μ.sum fun _ e => e) = 1 + (ν.sum fun _ e => e) := by
  have hne : μ.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    have h0 := Finsupp.support_eq_empty.mp he; subst h0; simp at hpos
  obtain ⟨v, hv⟩ := hne
  have hv_pos : 1 ≤ μ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  let ν := μ - Finsupp.single v 1
  have hμ_eq : μ = Finsupp.single v 1 + ν := by
    ext u; simp only [ν, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases huv : v = u
    · subst huv; simp [hv_pos]
    · simp [huv]
  refine ⟨v, ν, hμ_eq, ?_⟩
  rw [hμ_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl]

private theorem finsupp_eq_zero_of_sum_zero {σ : Type} {μ : σ →₀ Nat}
    (h0 : (μ.sum fun _ e => e) = 0) : μ = 0 := by
  ext v; simp only [Finsupp.coe_zero, Pi.zero_apply]; by_contra hne
  have hv : v ∈ μ.support := Finsupp.mem_support_iff.mpr hne
  have hle := Finset.single_le_sum (f := fun u => μ u) (fun _ _ => Nat.zero_le _) hv
  change μ v ≤ μ.sum (fun _ e => e) at hle; omega

private theorem multiPigeonReduce_deg2_mul_zero (K : Type) [Field K] {n P d : Nat}
    (hd : 2 * d ≤ P) {p q : MvPolynomial (LayerVar n P) K}
    (hp : p.totalDegree ≤ 2) (hq_deg : ∀ ℓ : Fin n, layerDeg ℓ q + 2 ≤ d)
    (hq0 : multiPigeonReduce K n P d q = 0) :
    multiPigeonReduce K n P d (p * q) = 0 := by
  nth_rw 1 [MvPolynomial.as_sum p]
  rw [Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro μ hμ
  have hsc : MvPolynomial.monomial μ (p.coeff μ) = p.coeff μ • MvPolynomial.monomial μ 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsc, smul_mul_assoc, map_smul]
  suffices hz : multiPigeonReduce K n P d (MvPolynomial.monomial μ 1 * q) = 0 by
    rw [hz, smul_zero]
  have hμ_le : (μ.sum fun _ e => e) ≤ 2 :=
    le_trans (Finset.le_sup (f := fun ν : LayerVar n P →₀ Nat => ν.sum fun _ e => e) hμ) hp
  rcases hsum_cases : μ.sum fun _ e => e with _ | ⟨_ | ⟨_ | k⟩⟩
  · rw [finsupp_eq_zero_of_sum_zero hsum_cases]
    change multiPigeonReduce K n P d (1 * q) = 0; rw [one_mul]; exact hq0
  · obtain ⟨v, ν, hμ_eq, hν_sum⟩ := finsupp_peel_one (μ := μ) (by omega)
    rw [hμ_eq, finsupp_eq_zero_of_sum_zero (by omega : (ν.sum fun _ e => e) = 0), add_zero]
    change multiPigeonReduce K n P d (MvPolynomial.X v * q) = 0
    exact multiPigeonReduce_mul_X_zero K hd v (by have := hq_deg v.1; omega) hq0
  · obtain ⟨u₁, ν₁, hμ_eq, hν₁_sum⟩ := finsupp_peel_one (μ := μ) (by omega)
    obtain ⟨u₂, ν₂, hν₁_eq, hν₂_sum⟩ := finsupp_peel_one (μ := ν₁) (by omega)
    have hmon2 : (MvPolynomial.monomial μ 1 : MvPolynomial (LayerVar n P) K) =
        MvPolynomial.X u₁ * MvPolynomial.X u₂ := by
      rw [hμ_eq, hν₁_eq, finsupp_eq_zero_of_sum_zero (by omega : (ν₂.sum fun _ e => e) = 0),
        add_zero, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon2]
    exact multiPigeonReduce_mul_two_X_zero K hd u₁ u₂ hq_deg hq0
  · omega

private theorem list_foldl_max_ge_mem {xs : List Nat} {x : Nat} (hx : x ∈ xs) (init : Nat) :
    x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => nomatch hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hm
      · have hinit : ∀ (zs : List Nat) (a : Nat), a ≤ zs.foldl max a := by
          intro zs; induction zs with
          | nil => intro a; exact le_refl a
          | cons z zs' ihz =>
              intro a; simp only [List.foldl_cons]
              exact le_trans (le_max_left a z) (ihz _)
        exact le_trans (le_max_right init x) (hinit ys _)
      · exact ih hm (max init y)

/-- **Arbitrary-Field `PC` Block-Degree Lower Bound on `baseTreeRefCNF`
(`baseTreeRef_unsat_pc_bdeg_lb`):** when `F` is unsatisfiable and `4 ≤ s`, every Polynomial
Calculus refutation of `baseTreeRefCNF F s` over any field `K` has block-degree at least
`s / 2 - 1`. -/
theorem baseTreeRef_unsat_pc_bdeg_lb (K : Type) [Field K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) {s : Nat} (hs : 4 ≤ s)
    (π : PCProof K ((baseTreeRefCNF F s).map (clausePoly K))) :
    s / 2 - 1 ≤ π.bdeg (treeRefBlockOf n F.length (max s 1)) := by
  by_contra hlt
  let P := max s 1
  have hP : 0 < P := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  let blockOf := treeRefBlockOf n F.length P
  let d := s / 2
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hd : 2 * d ≤ P := by dsimp only [d, P]; omega
  have hb_max : π.bdeg blockOf + 2 ≤ d := by dsimp only [blockOf, P, d] at hlt ⊢; omega
  let axioms := (baseTreeRefCNF F s).map (clausePoly K)
  let Ψ := trSubstHom K F hunsat s
  have hall_bdeg : ∀ p ∈ pcLines axioms π.steps, polyBdeg blockOf p ≤ π.bdeg blockOf :=
    fun p hp => list_foldl_max_ge_mem (List.mem_map_of_mem hp) 0
  have hstep_inv : ∀ (steps : List (PCStep K (treeRefBaseVars n F.length P)))
      (acc : List (MvPolynomial (Fin (treeRefBaseVars n F.length P)) K)),
      (∀ p ∈ pcLinesAux axioms acc steps, polyBdeg blockOf p + 2 ≤ d) →
      (∀ p ∈ acc, multiPigeonReduce K n P d (Ψ p) = 0) →
      ∀ p ∈ pcLinesAux axioms acc steps, multiPigeonReduce K n P d (Ψ p) = 0 := by
    intro steps
    induction steps with
    | nil => intro acc _ hacc; exact hacc
    | cons st rest ih =>
        intro acc hbd hacc
        let pNew := pcEvalStep axioms acc st
        have hp_zero : multiPigeonReduce K n P d (Ψ pNew) = 0 := by
          cases st with
          | axiomStep j =>
              dsimp only [pNew, pcEvalStep]
              by_cases hj : j < axioms.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                let B₀ := baseTreeRefCNF F s
                have hj_lt : j < B₀.length := by simpa [axioms, B₀] using hj
                have hax_eq : axioms[j] = clausePoly K (B₀[j]'hj_lt) := by
                  simp [axioms, B₀]
                rw [hax_eq, ← one_mul (clausePoly K _)]
                exact trSubstHom_mul_clause_reduce_zero K F hunsat s hd1 hd
                  (by rw [polyBdeg_one]; exact hd1) (List.getElem_mem hj_lt)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                  Option.getD_none, map_zero, map_zero]
          | boolStep v =>
              dsimp only [pNew, pcEvalStep]
              apply multiPigeonReduce_eq_zero_of_inLayerBCF K hd
              rw [map_sub, map_pow, show Ψ (MvPolynomial.X v) = trSubstVar K F hunsat P hP v from
                MvPolynomial.aeval_X _ v]
              exact (trSubstVar_props K F hunsat P hP v).2.2
          | lincomb a i₁ b i₂ =>
              dsimp only [pNew, pcEvalStep]
              have hget0 : ∀ idx, multiPigeonReduce K n P d (Ψ (acc.getD idx 0)) = 0 := fun idx => by
                by_cases hi : idx < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                  exact hacc _ (List.getElem_mem hi)
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    Option.getD_none, map_zero, map_zero]
              rw [map_add, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, map_add,
                LinearMap.map_smul, LinearMap.map_smul, hget0 i₁, hget0 i₂, smul_zero,
                smul_zero, add_zero]
          | mulVar idx v =>
              dsimp only [pNew, pcEvalStep]
              by_cases hi : idx < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                have hprev_in : acc[idx] ∈ pcLinesAux axioms (acc ++ [pNew]) rest :=
                  pcLinesAux_prefix_mem axioms (acc ++ [pNew]) rest acc[idx]
                    (List.mem_append_left _ (List.getElem_mem hi))
                have hprev_bd : polyBdeg blockOf acc[idx] + 2 ≤ d := hbd acc[idx] hprev_in
                obtain ⟨q, hq_bcf, hq_deg⟩ := trSubstHom_bdeg_reduce K F hunsat s acc[idx]
                have hq0 : multiPigeonReduce K n P d q = 0 := by
                  have hd0 := multiPigeonReduce_eq_zero_of_inLayerBCF K hd hq_bcf
                  rw [map_sub, hacc _ (List.getElem_mem hi), zero_sub, neg_eq_zero] at hd0
                  exact hd0
                have hmul_bcf : InLayerBCF K n P
                    (Ψ (MvPolynomial.X v * acc[idx]) - Ψ (MvPolynomial.X v) * q) := by
                  rw [map_mul, ← mul_sub]
                  exact InLayerBCF.mul_left _ hq_bcf
                have hmul_eq := multiPigeonReduce_eq_zero_of_inLayerBCF K hd hmul_bcf
                rw [map_sub, sub_eq_zero] at hmul_eq
                rw [hmul_eq]
                have hΨv : Ψ (MvPolynomial.X v) = trSubstVar K F hunsat P hP v :=
                  MvPolynomial.aeval_X _ v
                rw [hΨv]
                exact multiPigeonReduce_deg2_mul_zero K hd
                  (trSubstVar_props K F hunsat P hP v).1
                  (fun ℓ₀ => by
                    have hq0 := hq_deg ℓ₀
                    dsimp only [blockOf, P] at hprev_bd hq0
                    omega) hq0
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, mul_zero, map_zero, map_zero]
        refine ih (acc ++ [pNew]) hbd ?_
        intro q hq
        rcases List.mem_append.mp hq with hq_old | hq_new
        · exact hacc q hq_old
        · simp only [List.mem_singleton] at hq_new; subst hq_new; exact hp_zero
  have h1_mem : (1 : MvPolynomial (Fin (treeRefBaseVars n F.length P)) K) ∈
      pcLines axioms π.steps := List.mem_of_getLast? π.last_one
  have h1_zero := hstep_inv π.steps []
    (fun p hp => le_trans (Nat.add_le_add_right (hall_bdeg p hp) 2) hb_max)
    (fun _ h => nomatch h) 1 h1_mem
  rw [map_one, multiPigeonReduce_one K hd] at h1_zero
  have h10 := congrArg (MvPolynomial.eval fun _ => (0 : K)) h1_zero
  simp only [map_one, map_zero] at h10
  exact one_ne_zero h10

/-- **Arbitrary-Field `PCR` Block-Degree Lower Bound on `baseTreeRefCNF`
(`baseTreeRef_unsat_pcr_bdeg_lb`):** when `F` is unsatisfiable and `4 ≤ s`, every `PCR` refutation
of `baseTreeRefCNF F s` over any field `K` has block-degree at least `s / 2 - 1`. -/
theorem baseTreeRef_unsat_pcr_bdeg_lb (K : Type) [Field K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) {s : Nat} (hs : 4 ≤ s)
    (π : PCRProof K (baseTreeRefCNF F s)) :
    s / 2 - 1 ≤ π.bdeg (treeRefBlockOf n F.length (max s 1)) := by
  obtain ⟨π', _, hbdeg⟩ := pcr_to_pc (treeRefBlockOf n F.length (max s 1)) π
  exact le_trans (baseTreeRef_unsat_pc_bdeg_lb K F hunsat hs π') hbdeg

private theorem polyBdeg_le_polyDeg_gen {K : Type} [CommRing K] {N B : Nat}
    (blockOf : Fin N → Fin B) (p : MvPolynomial (Fin N) K) :
    polyBdeg blockOf p ≤ polyDeg p :=
  polyBdeg_le_polyDeg blockOf p

private theorem polyBdeg_pcrLiftRestrictHom_zero_le {K : Type} [CommRing K] {N B : Nat}
    (blockOf : Fin N → Fin B)
    (p : MvPolynomial (Fin (2 * (2 * N + B))) K) :
    polyBdeg (blockOf ∘ pcrUnvar)
      (pcrLiftRestrictHom K blockOf (fun _ => false, fun _ => false) p) ≤
      polyBdeg (liftedBlockOf blockOf ∘ pcrUnvar) p := by
  let ρ₀ : LiftRestriction B N := (fun _ => false, fun _ => false)
  let φ := pcrLiftRestrictHom K blockOf ρ₀
  have hvar : ∀ idx : Fin (2 * (2 * N + B)),
      (∃ v : Fin N, liftedBlockOf blockOf (pcrUnvar idx) = blockOf v ∧
        φ (MvPolynomial.X idx) = MvPolynomial.X (pcrVar v (pcrPol idx))) ∨
      (∃ b : Bool, φ (MvPolynomial.X idx) = MvPolynomial.C (if b then 1 else 0)) := by
    intro idx
    have u_lt := (pcrUnvar idx).isLt
    by_cases h0 : (pcrUnvar idx).val < N
    · let v : Fin N := ⟨(pcrUnvar idx).val, h0⟩
      have hu : pcrUnvar idx = liftX0 v := Fin.ext rfl
      left
      refine ⟨v, by rw [hu, liftedBlockOf_liftX0], ?_⟩
      conv_lhs => rw [← pcrVar_pcrUnvar_pcrPol idx]
      simp [φ, pcrLiftRestrictHom, pcrLiftRestrictVar, hu, liftX0, v.isLt, ρ₀]
    · by_cases h1 : (pcrUnvar idx).val < 2 * N
      · right
        refine ⟨!(pcrPol idx), ?_⟩
        conv_lhs => rw [← pcrVar_pcrUnvar_pcrPol idx]
        simp [φ, pcrLiftRestrictHom, pcrLiftRestrictVar, h0, h1, ρ₀]
      · right
        refine ⟨!(pcrPol idx), ?_⟩
        conv_lhs => rw [← pcrVar_pcrUnvar_pcrPol idx]
        simp [φ, pcrLiftRestrictHom, pcrLiftRestrictVar, h0, h1, ρ₀]
  have hmono : ∀ μ : Fin (2 * (2 * N + B)) →₀ Nat,
      polyBdeg (blockOf ∘ pcrUnvar) (φ (MvPolynomial.monomial μ 1)) ≤
        monoBdeg (liftedBlockOf blockOf ∘ pcrUnvar) μ := by
    intro μ
    have hm1 : (MvPolynomial.monomial μ 1 : MvPolynomial (Fin (2 * (2 * N + B))) K) =
        ∏ idx ∈ μ.support, MvPolynomial.X idx ^ μ idx := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod]
    rw [hm1, map_prod]
    simp only [map_pow]
    have hsub : ∀ S : Finset (Fin (2 * (2 * N + B))),
        ∀ ν ∈ (∏ idx ∈ S, (φ (MvPolynomial.X idx)) ^ μ idx).support,
          ν.support.image (blockOf ∘ pcrUnvar) ⊆
            S.image (liftedBlockOf blockOf ∘ pcrUnvar) := by
      intro S
      induction S using Finset.induction with
      | empty =>
          intro ν hν; simp only [Finset.prod_empty] at hν
          rw [mem_support_one_eq_zero hν]; simp
      | @insert idx T hidx ih =>
          intro ν hν
          rw [Finset.prod_insert hidx] at hν
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν) with ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩
          have hpow : ∀ (k : Nat) (τ : Fin (2 * N) →₀ Nat),
              τ ∈ ((φ (MvPolynomial.X idx)) ^ k).support →
              τ.support.image (blockOf ∘ pcrUnvar) ⊆
                {liftedBlockOf blockOf (pcrUnvar idx)} := by
            intro k; induction k with
            | zero =>
                intro τ hτ; simp only [pow_zero] at hτ
                rw [mem_support_one_eq_zero hτ]; simp
            | succ k ihk =>
                intro τ hτ; rw [pow_succ] at hτ
                rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hτ) with
                  ⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩
                have hbase : τ₂.support.image (blockOf ∘ pcrUnvar) ⊆
                    {liftedBlockOf blockOf (pcrUnvar idx)} := by
                  rcases hvar idx with ⟨v, hblk, hv⟩ | ⟨b, hb⟩
                  · rw [hv] at hτ₂
                    rw [mem_support_X_eq_single hτ₂]
                    intro b' hb'; rcases Finset.mem_image.mp hb' with ⟨w, hw, rfl⟩
                    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hw)]
                    simp [hblk]
                  · rw [hb] at hτ₂; rw [mem_support_C_eq_zero hτ₂]; simp
                refine le_trans (Finset.image_subset_image Finsupp.support_add) ?_
                rw [Finset.image_union]
                exact Finset.union_subset (ihk τ₁ hτ₁) hbase
          refine le_trans (Finset.image_subset_image Finsupp.support_add) ?_
          rw [Finset.image_union, Finset.image_insert]
          exact Finset.union_subset
            (Finset.Subset.trans (hpow (μ idx) ν₁ hν₁)
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
            (Finset.Subset.trans (ih ν₂ hν₂) (Finset.subset_insert _ _))
    dsimp only [polyBdeg, monoBdeg]
    exact Finset.sup_le fun ν hν => Finset.card_le_card (hsub μ.support ν hν)
  nth_rw 1 [MvPolynomial.as_sum p]
  rw [map_sum]
  refine le_trans (polyBdeg_sum_le _ p.support _) (Finset.sup_le fun μ hμ => ?_)
  have hsc : MvPolynomial.monomial μ (p.coeff μ) = p.coeff μ • MvPolynomial.monomial μ 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hsmul : φ (p.coeff μ • MvPolynomial.monomial μ 1) =
      p.coeff μ • φ (MvPolynomial.monomial μ 1) := by
    rw [← MvPolynomial.C_mul', map_mul, ← MvPolynomial.C_mul']
    congr 1
    simp [φ, pcrLiftRestrictHom]
  rw [hsc, hsmul]
  exact le_trans (polyBdeg_smul_le _ _ _)
    (le_trans (hmono μ) (Finset.le_sup (f := monoBdeg (liftedBlockOf blockOf ∘ pcrUnvar)) hμ))

private theorem pcr_blockLift_bdeg_deg_lb {K : Type} [Field K] {N B L : Nat}
    (blockOf : Fin N → Fin B) (F₀ : CNF N)
    (hlb₀ : ∀ π' : PCRProof K F₀, L ≤ π'.bdeg blockOf)
    (π : PCRProof K (blockLiftCNF blockOf F₀)) :
    L ≤ π.bdeg (liftedBlockOf blockOf) ∧ L ≤ π.deg := by
  obtain ⟨π', hlines⟩ := restrictPCRProof_exists blockOf F₀ (fun _ => false, fun _ => false) π
  have h0 := hlb₀ π'
  have hbdeg_le : π'.bdeg blockOf ≤ π.bdeg (liftedBlockOf blockOf) := by
    dsimp only [PCRProof.bdeg, PCProof.bdeg]
    have hall : ∀ q ∈ pcLines (pcrAxioms K F₀) π'.steps,
        polyBdeg (blockOf ∘ pcrUnvar) q ≤
          ((pcLines (pcrAxioms K (blockLiftCNF blockOf F₀)) π.steps).map
            (polyBdeg (liftedBlockOf blockOf ∘ pcrUnvar))).foldl max 0 := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := hlines q hq
      exact le_trans (polyBdeg_pcrLiftRestrictHom_zero_le blockOf p)
        (list_foldl_max_ge_mem (List.mem_map_of_mem hp) 0)
    have hfold : ∀ (xs : List (MvPolynomial (Fin (2 * N)) K)) (M : Nat),
        (∀ q ∈ xs, polyBdeg (blockOf ∘ pcrUnvar) q ≤ M) →
        (xs.map (polyBdeg (blockOf ∘ pcrUnvar))).foldl max 0 ≤ M := by
      intro xs M hxs
      have hgen : ∀ (ys : List Nat) (init : Nat),
          init ≤ M → (∀ y ∈ ys, y ≤ M) → ys.foldl max init ≤ M := by
        intro ys; induction ys with
        | nil => intro init hi _; exact hi
        | cons y ys' ihy =>
            intro init hi hy
            exact ihy (max init y) (max_le hi (hy y List.mem_cons_self))
              (fun z hz => hy z (List.mem_cons_of_mem _ hz))
      exact hgen _ 0 (Nat.zero_le _) fun y hy => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy; exact hxs q hq
    exact hfold _ _ hall
  have hdeg_le : π.bdeg (liftedBlockOf blockOf) ≤ π.deg := by
    dsimp only [PCRProof.bdeg, PCProof.bdeg, PCProof.deg]
    have hgen : ∀ (xs : List (MvPolynomial (Fin (2 * (2 * N + B))) K)) (a b : Nat),
        a ≤ b →
        (xs.map (polyBdeg (liftedBlockOf blockOf ∘ pcrUnvar))).foldl max a ≤
          (xs.map polyDeg).foldl max b := by
      intro xs; induction xs with
      | nil => intro a b hab; exact hab
      | cons p ps ih =>
          intro a b hab
          simp only [List.map_cons, List.foldl_cons]
          exact ih _ _ (max_le (le_trans hab (le_max_left _ _))
            (le_trans (polyBdeg_le_polyDeg_gen _ p) (le_max_right _ _)))
    exact hgen _ 0 0 (le_refl 0)
  have h1 := le_trans h0 hbdeg_le
  exact ⟨h1, le_trans h1 hdeg_le⟩

/-- **Arbitrary-Field `PCR` Block-Degree and Degree Lower Bound on `treeRefCNF`
(`treeRef_unsat_pcr_bdeg_lb`):** when `F` is unsatisfiable and `4 ≤ s`, every `PCR` refutation of
`treeRefCNF F s` over any field `K` has lifted block-degree and total degree at least `s / 2 - 1`. -/
theorem treeRef_unsat_pcr_bdeg_lb (K : Type) [Field K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) {s : Nat} (hs : 4 ≤ s)
    (π : PCRProof K (treeRefCNF F s)) :
    s / 2 - 1 ≤ π.bdeg (liftedBlockOf (treeRefBlockOf n F.length (max s 1))) ∧
    s / 2 - 1 ≤ π.deg := by
  dsimp only [treeRefCNF] at π
  exact pcr_blockLift_bdeg_deg_lb (treeRefBlockOf n F.length (max s 1)) (baseTreeRefCNF F s)
    (fun π' => baseTreeRef_unsat_pcr_bdeg_lb K F hunsat hs π') π

private noncomputable def liftX0EvalHom (K : Type) [CommRing K] (N B : Nat) :
    MvPolynomial (Fin (2 * N + B)) K →ₐ[K] MvPolynomial (Fin N) K :=
  MvPolynomial.aeval fun idx => if h : idx.val < N then MvPolynomial.X ⟨idx.val, h⟩ else 0

private theorem algNS_bdeg_le_deg {K : Type} [CommRing K] {M B' : Nat}
    (bMap : Fin M → Fin B') {axioms : List (MvPolynomial (Fin M) K)}
    (π : AlgNSRefutation K axioms) :
    π.bdeg bMap ≤ π.deg := by
  dsimp only [AlgNSRefutation.bdeg, AlgNSRefutation.deg]
  apply max_le
  · refine le_trans ?_ (le_max_left _ _)
    refine Finset.sup_mono_fun fun j _ => ?_
    split_ifs
    · exact le_refl 0
    · exact Nat.add_le_add (polyBdeg_le_polyDeg _ _) (polyBdeg_le_polyDeg _ _)
  · refine le_trans ?_ (le_max_right _ _)
    refine Finset.sup_mono_fun fun u _ => ?_
    split_ifs
    · exact le_refl 0
    · have h1 := polyBdeg_le_polyDeg bMap (π.boolPolys u)
      omega

private theorem algNS_pullback_bdeg {K : Type} [CommRing K] {N B : Nat}
    (blockOf : Fin N → Fin B) (F₀ : CNF N) (G : CNF (2 * N + B))
    (hψ_bdeg : ∀ p : MvPolynomial (Fin (2 * N + B)) K,
      polyBdeg blockOf (liftX0EvalHom K N B p) ≤ polyBdeg (liftedBlockOf blockOf) p)
    (hcl_map : ∀ j : Fin G.length,
      liftX0EvalHom K N B (clausePoly K G[j.val]) = 0 ∨
      ∃ k : Fin F₀.length,
        liftX0EvalHom K N B (clausePoly K G[j.val]) = clausePoly K F₀[k.val])
    (π : AlgNSRefutation K (G.map (clausePoly K))) :
    ∃ π₀ : AlgNSRefutation K (F₀.map (clausePoly K)),
      π₀.bdeg blockOf ≤ π.bdeg (liftedBlockOf blockOf) := by
  let axG := G.map (clausePoly K)
  let axF₀ := F₀.map (clausePoly K)
  have hlenG : π.axPolys.length = G.length := by rw [π.axLen, List.length_map]
  have htag_ex : ∀ j : Fin G.length, ∃ opt : Option (Fin F₀.length),
      (liftX0EvalHom K N B (clausePoly K G[j.val]) = 0 ∧ opt = none) ∨
      ∃ k : Fin F₀.length, opt = some k ∧
        liftX0EvalHom K N B (clausePoly K G[j.val]) = clausePoly K F₀[k.val] := fun j => by
    by_cases h0 : liftX0EvalHom K N B (clausePoly K G[j.val]) = 0
    · exact ⟨none, Or.inl ⟨h0, rfl⟩⟩
    · obtain ⟨k, hk⟩ := Or.resolve_left (hcl_map j) h0
      exact ⟨some k, Or.inr ⟨k, rfl, hk⟩⟩
  choose tagAx htagAx using htag_ex
  have hcoeff_ex : ∀ j : Fin G.length, ∃ c : MvPolynomial (Fin (2 * N + B)) K,
      (clausePoly K G[j.val] = 0 ∧ c = 0) ∨
      (clausePoly K G[j.val] ≠ 0 ∧ c = π.axPolys[j.val]'(by omega)) := fun j => by
    by_cases hz : clausePoly K G[j.val] = 0
    · exact ⟨0, Or.inl ⟨hz, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨hz, rfl⟩⟩
  choose coeffAx hcoeffAx using hcoeff_ex
  let newAxPolys : List (MvPolynomial (Fin N) K) :=
    (List.finRange F₀.length).map fun k =>
      ∑ j : Fin G.length, if tagAx j = some k then liftX0EvalHom K N B (coeffAx j) else 0
  let newBoolPolys : Fin N → MvPolynomial (Fin N) K :=
    fun v => liftX0EvalHom K N B (π.boolPolys (liftX0 v))
  have hnew_len : newAxPolys.length = axF₀.length := by simp [newAxPolys, axF₀]
  have hnew_sum : (∑ k : Fin axF₀.length,
        (newAxPolys[k.val]'(by rw [hnew_len]; exact k.isLt)) * axF₀[k.val]) +
      (∑ v : Fin N, newBoolPolys v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) = 1 := by
    have h1 := congrArg (liftX0EvalHom K N B) π.sum_eq_one
    rw [map_add, map_one] at h1
    have hax_old : liftX0EvalHom K N B (∑ j : Fin axG.length,
          (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axG[j.val]) =
        ∑ j : Fin G.length,
          liftX0EvalHom K N B (coeffAx j) * liftX0EvalHom K N B (clausePoly K G[j.val]) := by
      rw [map_sum]
      refine Finset.sum_bij (fun (j : Fin axG.length) _ => ⟨j.val, by simpa [axG] using j.isLt⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by simp [axG]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun j _ => ?_
      have hjG : j.val < G.length := by simpa [axG] using j.isLt
      have hcl_eq : axG[j.val] = clausePoly K (G[j.val]'hjG) := by simp [axG]
      rw [hcl_eq, map_mul]
      rcases hcoeffAx ⟨j.val, hjG⟩ with ⟨hz, hc0⟩ | ⟨_, hceq⟩
      · dsimp only at hz hc0 ⊢
        rw [hc0, hz, map_zero, mul_zero, mul_zero]
      · dsimp only at hceq ⊢
        rw [hceq]
    have hax_new : (∑ k : Fin axF₀.length,
          (newAxPolys[k.val]'(by rw [hnew_len]; exact k.isLt)) * axF₀[k.val]) =
        ∑ j : Fin G.length,
          liftX0EvalHom K N B (coeffAx j) * liftX0EvalHom K N B (clausePoly K G[j.val]) := by
      have hconv : (∑ k : Fin axF₀.length,
            (newAxPolys[k.val]'(by rw [hnew_len]; exact k.isLt)) * axF₀[k.val]) =
          ∑ k : Fin F₀.length,
            (∑ j : Fin G.length, if tagAx j = some k then liftX0EvalHom K N B (coeffAx j) else 0) *
              clausePoly K F₀[k.val] := by
        refine Finset.sum_bij (fun (k : Fin axF₀.length) _ => ⟨k.val, by simpa [axF₀] using k.isLt⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ => ⟨⟨k.val, by simp [axF₀]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          fun k _ => ?_
        have hkF : k.val < F₀.length := by simpa [axF₀] using k.isLt
        have h1 : newAxPolys[k.val]'(by rw [hnew_len]; exact k.isLt) =
            ∑ j : Fin G.length,
              if tagAx j = some ⟨k.val, hkF⟩ then liftX0EvalHom K N B (coeffAx j) else 0 := by
          simp [newAxPolys]
        have h2 : axF₀[k.val] = clausePoly K (F₀[k.val]'hkF) := by simp [axF₀]
        rw [h1, h2]
      rw [hconv]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases htagAx j with ⟨h0, hnone⟩ | ⟨k₀, hsome, hk₀⟩
      · rw [h0, mul_zero]; simp [hnone]
      · rw [hk₀, Finset.sum_eq_single k₀]
        · simp [hsome]
        · intro k _ hne; simp [hsome, Ne.symm hne]
        · intro ha; exact absurd (Finset.mem_univ k₀) ha
    have hbool_eq : liftX0EvalHom K N B (∑ u : Fin (2 * N + B),
          π.boolPolys u * (MvPolynomial.X u ^ 2 - MvPolynomial.X u)) =
        ∑ v : Fin N, newBoolPolys v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
      rw [map_sum, sum_lift_split]
      have h1_0 : (∑ v : Fin N, liftX0EvalHom K N B (π.boolPolys (liftX1 v) *
          (MvPolynomial.X (liftX1 v) ^ 2 - MvPolynomial.X (liftX1 v)))) = 0 :=
        Finset.sum_eq_zero fun v _ => by
          have hnot : ¬ (liftX1 (B := B) v).val < N := by dsimp only [liftX1]; omega
          simp [liftX0EvalHom, hnot]
      have h2_0 : (∑ b : Fin B, liftX0EvalHom K N B (π.boolPolys (liftSel b) *
          (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b)))) = 0 :=
        Finset.sum_eq_zero fun b _ => by
          have hnot : ¬ (liftSel (n := N) b).val < N := by dsimp only [liftSel]; omega
          simp [liftX0EvalHom, hnot]
      rw [h1_0, h2_0, add_zero, add_zero]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [newBoolPolys, liftX0EvalHom, liftX0, v.isLt]
    rw [hax_new, ← hax_old, ← hbool_eq]; exact h1
  refine ⟨⟨newAxPolys, hnew_len, newBoolPolys, hnew_sum⟩, ?_⟩
  conv_lhs => dsimp only [AlgNSRefutation.bdeg]
  apply max_le
  · refine Finset.sup_le fun k _ => ?_
    split_ifs with hzero
    · exact Nat.zero_le _
    · have hk_lt : k.val < F₀.length := by simpa only [axF₀, List.length_map] using k.isLt
      have hget_ax : newAxPolys[k.val]'(by rw [hnew_len]; exact k.isLt) =
          ∑ j : Fin G.length,
            if tagAx j = some ⟨k.val, hk_lt⟩ then liftX0EvalHom K N B (coeffAx j) else 0 := by
        simp only [newAxPolys, List.getElem_map, List.getElem_finRange]; rfl
      have hget_cl : axF₀[k.val] = clausePoly K (F₀[k.val]'hk_lt) := by
        simp only [axF₀, List.getElem_map]
      have hsum_ne : (∑ j : Fin G.length,
          if tagAx j = some ⟨k.val, hk_lt⟩ then liftX0EvalHom K N B (coeffAx j) else 0) ≠ 0 := by
        intro he
        apply hzero; left
        change newAxPolys[k.val]'(by rw [hnew_len]; exact k.isLt) = 0
        rw [hget_ax]; exact he
      have hex_j : ∃ j₀ : Fin G.length,
          tagAx j₀ = some ⟨k.val, hk_lt⟩ ∧ liftX0EvalHom K N B (coeffAx j₀) ≠ 0 := by
        by_contra hno; push Not at hno
        apply hsum_ne
        exact Finset.sum_eq_zero fun j _ => by
          split_ifs with ht
          · exact hno j ht
          · rfl
      change polyBdeg blockOf (newAxPolys[k.val]'(by rw [hnew_len]; exact k.isLt)) +
        polyBdeg blockOf axF₀[k.val] ≤ π.bdeg (liftedBlockOf blockOf)
      rw [hget_ax, hget_cl]
      have hcl_le : ∀ j : Fin G.length, tagAx j = some ⟨k.val, hk_lt⟩ →
          polyBdeg blockOf (clausePoly K (F₀[k.val]'hk_lt)) ≤
            polyBdeg (liftedBlockOf blockOf) (clausePoly K G[j.val]) := by
        intro j htj
        rcases htagAx j with ⟨_, hnone⟩ | ⟨k₀, hsome, hk₀⟩
        · rw [hnone] at htj; exact nomatch htj
        · rw [hsome, Option.some.injEq] at htj
          subst htj
          rw [← hk₀]
          exact hψ_bdeg _
      have hterm_le : ∀ j : Fin G.length, tagAx j = some ⟨k.val, hk_lt⟩ →
          liftX0EvalHom K N B (coeffAx j) ≠ 0 →
          polyBdeg blockOf (liftX0EvalHom K N B (coeffAx j)) +
            polyBdeg blockOf (clausePoly K (F₀[k.val]'hk_lt)) ≤
            π.bdeg (liftedBlockOf blockOf) := by
        intro j htj hne_c
        have hc_ne : coeffAx j ≠ 0 := fun e => hne_c (by rw [e, map_zero])
        rcases hcoeffAx j with ⟨_, hc0⟩ | ⟨hclG_ne, hp_eq⟩
        · exact absurd hc0 hc_ne
        · let jAx : Fin axG.length :=
            ⟨j.val, by dsimp only [axG]; rw [List.length_map]; exact j.isLt⟩
          have haxG_j : axG[jAx.val] = clausePoly K G[j.val] := by
            simp only [axG, jAx, List.getElem_map]
          have hnz_pair : ¬ ((π.axPolys[jAx.val]'(by rw [π.axLen]; exact jAx.isLt)) = 0 ∨
              axG[jAx.val] = 0) := by
            rintro (hp0 | ha0)
            · exact hc_ne (hp_eq.trans hp0)
            · exact hclG_ne (haxG_j ▸ ha0)
          have hle1 := Nat.add_le_add (hψ_bdeg (coeffAx j)) (hcl_le j htj)
          rw [hp_eq, ← haxG_j] at hle1
          rw [hp_eq, AlgNSRefutation.bdeg]
          refine le_trans hle1 (le_trans ?_ (le_max_left _ _))
          have hsup := Finset.le_sup (f := fun i : Fin axG.length =>
            let p := π.axPolys[i.val]'(by rw [π.axLen]; exact i.isLt)
            if p = 0 ∨ axG[i.val] = 0 then 0
            else polyBdeg (liftedBlockOf blockOf) p +
              polyBdeg (liftedBlockOf blockOf) axG[i.val]) (Finset.mem_univ jAx)
          dsimp only at hsup
          simp only [hnz_pair, ↓reduceIte] at hsup
          exact hsup
      have hs1 := polyBdeg_sum_le blockOf Finset.univ
        (fun j : Fin G.length =>
          if tagAx j = some ⟨k.val, hk_lt⟩ then liftX0EvalHom K N B (coeffAx j) else 0)
      refine le_trans (Nat.add_le_add_right hs1 _) ?_
      obtain ⟨j₁, htj₁, hne₁⟩ := hex_j
      by_cases hsup0 :
          (Finset.univ.sup fun j : Fin G.length =>
            polyBdeg blockOf
              (if tagAx j = some ⟨k.val, hk_lt⟩ then liftX0EvalHom K N B (coeffAx j) else 0)) = 0
      · rw [hsup0, zero_add]
        have := hterm_le j₁ htj₁ hne₁
        omega
      · obtain ⟨j_m, _, hj_max⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j₁, Finset.mem_univ j₁⟩
          (fun j : Fin G.length =>
            polyBdeg blockOf
              (if tagAx j = some ⟨k.val, hk_lt⟩ then liftX0EvalHom K N B (coeffAx j) else 0))
        rw [hj_max] at hsup0 ⊢
        split_ifs at hsup0 ⊢ with htm
        · by_cases hcz : liftX0EvalHom K N B (coeffAx j_m) = 0
          · rw [hcz, polyBdeg_zero] at hsup0; exact absurd rfl hsup0
          · exact hterm_le j_m htm hcz
        · rw [polyBdeg_zero] at hsup0; exact absurd rfl hsup0
  · refine Finset.sup_le fun v _ => ?_
    split_ifs with hbz
    · exact Nat.zero_le _
    · have hp_ne : π.boolPolys (liftX0 v) ≠ 0 := fun e =>
        hbz (by dsimp only [newBoolPolys]; rw [e, map_zero])
      rw [AlgNSRefutation.bdeg]
      refine le_trans (Nat.add_le_add_right (hψ_bdeg _) 1) (le_trans ?_ (le_max_right _ _))
      have hsup := Finset.le_sup (f := fun u : Fin (2 * N + B) =>
        if π.boolPolys u = 0 then 0
        else polyBdeg (liftedBlockOf blockOf) (π.boolPolys u) + 1)
        (Finset.mem_univ (liftX0 v))
      simp only [hp_ne, ↓reduceIte] at hsup
      exact hsup

private theorem liftX0EvalHom_bdeg_le {K : Type} [Field K] {N B : Nat}
    (blockOf : Fin N → Fin B) (p : MvPolynomial (Fin (2 * N + B)) K) :
    polyBdeg blockOf (liftX0EvalHom K N B p) ≤ polyBdeg (liftedBlockOf blockOf) p := by
  have hmono : ∀ μ : Fin (2 * N + B) →₀ Nat,
      polyBdeg blockOf (liftX0EvalHom K N B (MvPolynomial.monomial μ 1)) ≤
        monoBdeg (liftedBlockOf blockOf) μ := by
    intro μ
    by_cases hall_lt : ∀ idx ∈ μ.support, idx.val < N
    · have hmon_eq : liftX0EvalHom K N B (MvPolynomial.monomial μ 1) =
          MvPolynomial.monomial
            (μ.comapDomain (liftX0 (n := N) (B := B)) liftX0_injective.injOn) 1 := by
        have hm1 : (MvPolynomial.monomial μ 1 : MvPolynomial (Fin (2 * N + B)) K) =
            ∏ idx ∈ μ.support, MvPolynomial.X idx ^ μ idx := by
          rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod]
        have hm2 : (MvPolynomial.monomial
            (μ.comapDomain (liftX0 (n := N) (B := B)) liftX0_injective.injOn) 1 :
            MvPolynomial (Fin N) K) =
            ∏ v ∈ (μ.comapDomain liftX0 liftX0_injective.injOn).support,
              MvPolynomial.X v ^ (μ (liftX0 v)) := by
          rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod]
          rfl
        rw [hm1, map_prod, hm2]
        refine Finset.prod_bij (fun idx hidx => ⟨idx.val, hall_lt idx hidx⟩)
          (fun idx hidx => by
            simp only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
            exact Finsupp.mem_support_iff.mp hidx)
          (fun a _ b _ he => Fin.ext (by simpa using congrArg Fin.val he))
          (fun v hv => ⟨liftX0 v, by
            simp only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hv
            exact Finsupp.mem_support_iff.mpr hv, Fin.ext rfl⟩)
          (fun idx hidx => by
            simp only [map_pow, liftX0EvalHom, MvPolynomial.aeval_X, hall_lt idx hidx,
              ↓reduceDIte]
            rfl)
      rw [hmon_eq]
      dsimp only [polyBdeg]
      refine Finset.sup_le fun ν hν => ?_
      have hν_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)
      subst hν_eq
      dsimp only [monoBdeg]
      refine Finset.card_le_card fun b hb => ?_
      rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
      have hv' : liftX0 v ∈ μ.support := by
        simp only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hv
        exact Finsupp.mem_support_iff.mpr hv
      exact (liftedBlockOf_liftX0 blockOf v) ▸
        Finset.mem_image_of_mem (liftedBlockOf blockOf) hv'
    · push Not at hall_lt
      rcases hall_lt with ⟨idx₀, hidx₀, hge⟩
      have h0 : liftX0EvalHom K N B (MvPolynomial.monomial μ 1) = 0 := by
        have hm1 : (MvPolynomial.monomial μ 1 : MvPolynomial (Fin (2 * N + B)) K) =
            ∏ idx ∈ μ.support, MvPolynomial.X idx ^ μ idx := by
          rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod]
        rw [hm1, map_prod]
        refine Finset.prod_eq_zero hidx₀ ?_
        have hnot : ¬ idx₀.val < N := by omega
        have hpos : 0 < μ idx₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hidx₀)
        simp [liftX0EvalHom, hnot, zero_pow (Nat.ne_of_gt hpos)]
      rw [h0, polyBdeg_zero]; exact Nat.zero_le _
  nth_rw 1 [MvPolynomial.as_sum p]
  rw [map_sum]
  refine le_trans (polyBdeg_sum_le _ p.support _) (Finset.sup_le fun μ hμ => ?_)
  have hsc : MvPolynomial.monomial μ (p.coeff μ) = p.coeff μ • MvPolynomial.monomial μ 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsc, AlgHom.map_smul_of_tower]
  exact le_trans (polyBdeg_smul_le _ _ _)
    (le_trans (hmono μ) (Finset.le_sup (f := monoBdeg (liftedBlockOf blockOf)) hμ))

private theorem algNS_blockLift_bdeg_deg_lb {K : Type} [Field K] {N B L : Nat}
    (blockOf : Fin N → Fin B) (F₀ : CNF N)
    (hlb₀ : ∀ π' : AlgNSRefutation K (F₀.map (clausePoly K)), L ≤ π'.bdeg blockOf)
    (π : AlgNSRefutation K ((blockLiftCNF blockOf F₀).map (clausePoly K))) :
    L ≤ π.bdeg (liftedBlockOf blockOf) ∧ L ≤ π.deg := by
  let G := blockLiftCNF blockOf F₀
  have hcl_map : ∀ j : Fin G.length,
      liftX0EvalHom K N B (clausePoly K G[j.val]) = 0 ∨
      ∃ k : Fin F₀.length,
        liftX0EvalHom K N B (clausePoly K G[j.val]) =
          clausePoly K F₀[k.val] := by
    intro j
    rcases List.mem_flatMap.mp (List.getElem_mem j.isLt) with ⟨c, hc, hc_bl⟩
    have hgo : ∀ (bs : List (Fin B)) (selAcc : List (Lit (2 * N + B))) (σ : Fin B → Bool),
        (∀ l ∈ c, blockOf l.var ∈ bs ∨ σ (blockOf l.var) = false) →
        (∀ l ∈ selAcc, ∃ b : Fin B, ∃ sbit : Bool, l = ⟨liftSel b, !sbit⟩) →
        ∀ c' ∈ blockLiftClauseGo blockOf bs c selAcc σ,
          liftX0EvalHom K N B (clausePoly K c') = 0 ∨
          liftX0EvalHom K N B (clausePoly K c') = clausePoly K c := by
      have hkill : ∀ (b : Fin B), ∀ bs' sel' σ',
          (⟨liftSel b, false⟩ : Lit (2 * N + B)) ∈ sel' →
          ∀ cl ∈ blockLiftClauseGo blockOf bs' c sel' σ',
            liftX0EvalHom K N B (clausePoly K cl) = 0 := by
        intro b bs'
        induction bs' with
        | nil =>
            intro sel' σ' hm cl hcl
            simp only [blockLiftClauseGo, List.mem_singleton] at hcl; subst hcl
            have hm' : (⟨liftSel b, false⟩ : Lit (2 * N + B)) ∈
                sel'.reverse ++ c.map fun l =>
                  (⟨if σ' (blockOf l.var) then liftX1 l.var else liftX0 l.var, l.sign⟩ :
                    Lit (2 * N + B)) := List.mem_append_left _ (List.mem_reverse.mpr hm)
            dsimp only [clausePoly]; rw [map_list_prod]
            refine List.prod_eq_zero (List.mem_map.mpr ⟨litPoly K ⟨liftSel b, false⟩,
              List.mem_map_of_mem hm', ?_⟩)
            have hnot : ¬ (liftSel (n := N) b).val < N := by dsimp only [liftSel]; omega
            simp [litPoly, liftX0EvalHom, hnot]
        | cons _ _ ihr =>
            intro sel' σ' hm cl hcl
            rcases List.mem_append.mp hcl with ha | hb
            · exact ihr _ _ (List.mem_cons_of_mem _ hm) cl ha
            · exact ihr _ _ (List.mem_cons_of_mem _ hm) cl hb
      intro bs
      induction bs with
      | nil =>
          intro selAcc σ hcov hsel c' hc'
          simp only [blockLiftClauseGo, List.mem_singleton] at hc'; subst hc'
          have happ : clausePoly K (selAcc.reverse ++ c.map fun l =>
              (⟨if σ (blockOf l.var) then liftX1 l.var else liftX0 l.var, l.sign⟩ :
                Lit (2 * N + B))) =
              clausePoly K selAcc.reverse * clausePoly K (c.map fun l =>
                (⟨if σ (blockOf l.var) then liftX1 l.var else liftX0 l.var, l.sign⟩ :
                  Lit (2 * N + B))) := by simp [clausePoly, List.map_append, List.prod_append]
          rw [happ, map_mul]
          have hsel01 : liftX0EvalHom K N B (clausePoly K selAcc.reverse) = 0 ∨
              liftX0EvalHom K N B (clausePoly K selAcc.reverse) = 1 := by
            have hrev : ∀ l ∈ selAcc.reverse, ∃ b : Fin B, ∃ sbit : Bool, l = ⟨liftSel b, !sbit⟩ :=
              fun l hl => hsel l (List.mem_reverse.mp hl)
            clear hsel happ hcov
            generalize selAcc.reverse = rev at hrev ⊢
            induction rev with
            | nil => right; simp [clausePoly]
            | cons l ls ihs =>
                simp only [clausePoly, List.map_cons, List.prod_cons, map_mul]
                rcases hrev l List.mem_cons_self with ⟨b, sbit, rfl⟩
                have hnot : ¬ (liftSel (n := N) b).val < N := by dsimp only [liftSel]; omega
                cases sbit
                · have h1 : liftX0EvalHom K N B (litPoly K ⟨liftSel b, !false⟩) = 1 := by
                    simp [litPoly, liftX0EvalHom, hnot]
                  rw [h1, one_mul]
                  exact ihs fun x hx => hrev x (List.mem_cons_of_mem _ hx)
                · left
                  have h0 : liftX0EvalHom K N B (litPoly K ⟨liftSel b, !true⟩) = 0 := by
                    simp [litPoly, liftX0EvalHom, hnot]
                  rw [h0, zero_mul]
          rcases hsel01 with h0 | h1
          · left; rw [h0, zero_mul]
          · right; rw [h1, one_mul]
            clear h1 happ hsel hkill hc hc_bl
            induction c with
            | nil => simp [clausePoly]
            | cons l ls ihc =>
                simp only [clausePoly, List.map_cons, List.prod_cons, map_mul]
                have hσ : σ (blockOf l.var) = false :=
                  (hcov l List.mem_cons_self).resolve_left (by simp)
                have hl_eq : liftX0EvalHom K N B (litPoly K
                    ⟨if σ (blockOf l.var) then liftX1 l.var else liftX0 l.var, l.sign⟩) =
                    litPoly K l := by
                  rw [hσ]; simp only [Bool.false_eq_true, ↓reduceIte]
                  rcases l with ⟨v, sgn⟩
                  cases sgn <;> simp [litPoly, liftX0EvalHom, liftX0, v.isLt]
                rw [hl_eq]
                congr 1
                exact ihc fun x hx =>
                  Or.inr ((hcov x (List.mem_cons_of_mem _ hx)).resolve_left (by simp))
      | cons b rest ihr =>
          intro selAcc σ hcov hsel c' hc'
          dsimp only [blockLiftClauseGo] at hc'
          rcases List.mem_append.mp hc' with h0 | h1
          · refine ihr (⟨liftSel b, true⟩ :: selAcc) (fun b' => if b' = b then false else σ b')
              (fun l hl => ?_) (fun l hl => ?_) c' h0
            · by_cases hbl : blockOf l.var = b
              · right; simp [hbl]
              · rcases hcov l hl with hm | hf
                · left; exact (List.mem_cons.mp hm).resolve_left hbl
                · right; simp [hbl, hf]
            · rcases List.mem_cons.mp hl with rfl | hm
              · exact ⟨b, false, rfl⟩
              · exact hsel l hm
          · exact Or.inl (hkill b rest _ _ List.mem_cons_self c' h1)
    rcases hgo (clauseBlocks blockOf c) [] (fun _ => false)
        (fun _ _ => Or.inr rfl) (fun _ h => nomatch h) _ hc_bl with h0 | heq
    · exact Or.inl h0
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      exact Or.inr ⟨⟨k, hk⟩, heq⟩
  obtain ⟨π₀, hbdeg⟩ := algNS_pullback_bdeg blockOf F₀ G (liftX0EvalHom_bdeg_le blockOf) hcl_map π
  have h1 := le_trans (hlb₀ π₀) hbdeg
  exact ⟨h1, le_trans h1 (algNS_bdeg_le_deg (liftedBlockOf blockOf) π)⟩

/-- **Arbitrary-Field `NS` Block-Degree and Degree Lower Bound on `treeRefCNF`
(`treeRef_unsat_ns_degree_lb`):** when `F` is unsatisfiable and `2 ≤ s`, every Nullstellensatz
refutation of `treeRefCNF F s` over any field `K` has lifted block-degree and total degree at least
`s / 2`. -/
theorem treeRef_unsat_ns_degree_lb (K : Type) [Field K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) {s : Nat} (hs : 2 ≤ s)
    (π : AlgNSRefutation K ((treeRefCNF F s).map (clausePoly K))) :
    s / 2 ≤ π.bdeg (liftedBlockOf (treeRefBlockOf n F.length (max s 1))) ∧
    s / 2 ≤ π.deg := by
  dsimp only [treeRefCNF] at π
  exact algNS_blockLift_bdeg_deg_lb (treeRefBlockOf n F.length (max s 1)) (baseTreeRefCNF F s)
    (fun π' => baseTreeRef_unsat_ns_bdeg_lb K F hunsat hs π') π

/-- **Arbitrary-Field Exponential `PCR` Monomial-Size Lower Bound on `treeRefCNF`
(`treeRef_unsat_pcr_exp_size_lb`):** when `F` is unsatisfiable and `4 ≤ s`, every `PCR` refutation
of `treeRefCNF F s` over any field `K` has monomial size at least `2 ^ ((s / 2 - 1) / 3)`. -/
theorem treeRef_unsat_pcr_exp_size_lb (K : Type) [Field K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) {s : Nat} (hs : 4 ≤ s)
    (π : PCRProof K (treeRefCNF F s)) :
    2 ^ ((s / 2 - 1) / 3) ≤ π.size := by
  dsimp only [treeRefCNF] at π
  exact pcr_blockLift_exp_size_lb (treeRefBlockOf n F.length (max s 1)) (baseTreeRefCNF F s)
    (fun π' => baseTreeRef_unsat_pcr_bdeg_lb K F hunsat hs π') π

/-- **Arbitrary-Field Exponential `NS` Monomial-Size Lower Bound on `treeRefCNF`
(`treeRef_unsat_ns_exp_size_lb`):** when `F` is unsatisfiable and `2 ≤ s`, every Nullstellensatz
refutation of `treeRefCNF F s` over any field `K` has monomial size at least
`2 ^ ((s / 2 - 3) / 3)`. -/
theorem treeRef_unsat_ns_exp_size_lb (K : Type) [Field K] {n : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable) {s : Nat} (hs : 2 ≤ s)
    (π : AlgNSRefutation K ((treeRefCNF F s).map (clausePoly K))) :
    2 ^ ((s / 2 - 3) / 3) ≤ π.size := by
  dsimp only [treeRefCNF] at π
  exact algNS_blockLift_exp_size_lb (treeRefBlockOf n F.length (max s 1))
    (baseTreeRefCNF F s) (baseTreeRefCNF_blockWidth_le_three F s)
    (fun π' => baseTreeRef_unsat_ns_bdeg_lb K F hunsat hs π') π

/-- Word-level exponential lower bound for `pcrF2Verifier` on `treeRefCNF F s` when `F` is
unsatisfiable and `4 ≤ s`. -/
theorem treeRef_unsat_pcrF2_exp_lb {n : Nat} (F : CNF n) (hunsat : F.Unsatisfiable)
    {s : Nat} (hs : 4 ≤ s) {pf : BWord}
    (h : pcrF2Verifier.accepts (encodeFormula (treeRefCNF F s).toFormula) pf = true) :
    2 ^ ((s / 2 - 1) / 3) ≤ 64 *
      (pf.length + (encodeCNFW (treeRefCNF F s)).length +
        treeRefLiftedVars n F.length (max s 1) + 2) ^ 5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only [treeRefCNF, treeRefLiftedVars] at h ⊢
  exact pcrF2_blockLift_exp_lb (treeRefBlockOf n F.length (max s 1)) (baseTreeRefCNF F s)
    (fun π' => baseTreeRef_unsat_pcr_bdeg_lb (ZMod 2) F hunsat hs π') h

/-- Word-level exponential lower bound for `nsF2Verifier` on `treeRefCNF F s` when `F` is
unsatisfiable and `2 ≤ s`. -/
theorem treeRef_unsat_nsF2_exp_lb {n : Nat} (F : CNF n) (hunsat : F.Unsatisfiable)
    {s : Nat} (hs : 2 ≤ s) {pf : BWord}
    (h : nsF2Verifier.accepts (encodeFormula (treeRefCNF F s).toFormula) pf = true) :
    2 ^ ((s / 2 - 3) / 3) ≤ 64 * 2 ^ 6 *
      (pf.length + (encodeCNFW (treeRefCNF F s)).length +
        treeRefLiftedVars n F.length (max s 1) + 2) ^ 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨π, hsz⟩ :=
    @nsF2Verifier_accepts_cnf_sound (treeRefLiftedVars n F.length (max s 1)) 6
      (treeRefCNF F s) (treeRefCNF_clause_width_le_six F s) pf h
  exact le_trans (treeRef_unsat_ns_exp_size_lb (ZMod 2) F hunsat hs π) hsz

end AlgebraicLowerBounds
end PNP.TreeRefAndBlockDegreeLB


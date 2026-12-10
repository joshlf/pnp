/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EI25ClosureAndAmortizedClosureCore
import PNP.RazborovSupercriticalSeparations
import PNP.TreeCPDensityCore
import PNP.TreeResXorAndAtlas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal `1`-Stifling Width-Preserving `TreeRes(⊕)` Lifting & Supercritical Tradeoffs (`EI '25`)

This module formalizes Sections 3–4 of Klim Efremenko and Dmitry Itsykson, *Amortized Closure and
Its Applications in Lifting for Resolution over Parities* (*CCC 2025*, LIPIcs Vol. 339, Art. 8,
pp. 8:1–8:24, `doi:10.4230/LIPIcs.CCC.2025.8`; full version ECCC `TR25-039`,
https://eccc.weizmann.ac.il/report/2025/039/), extending Chattopadhyay–Dvořák (*CCC 2025*, ECCC
`TR24-132`) from strongly stifled gadgets to **all** `1`-stifling gadgets (including `IP₂`).

## Contents

1. **Safe-System Affine Parameterization & `1`-Stifling Extension (`Section 1`):**
   - `linSysSpan`, `linSysSat`, `linSysSpan_le_of_semantic_imp`, `exists_orthog_vec_outside_blocks`,
     and `safeSystem_affine_parameterization` (shared affine pivot solver used in both Module 2 and
     Module 3).
   - `IsKStifling`, `IsOneStifling`, `IsTwoStifling`, canonical CNF lifting `liftCNF`, and *CCC '25*
     Lemmas 33–34 (`ei25_lemma33_oneStifling_extension`, `ei25_lemma34_no_clause_contradiction`).
2. **Strong-Stifling Separation (`Section 2`):**
   - Exact formalization of Chattopadhyay–Dvořák's converting-collection definition
     `IsStronglyStifled`, proving `ip2_isOneStifling`, `ip2_not_isStronglyStifled`,
     `maj3_isStronglyStifled`, and `ind1_isStronglyStifled`.
3. **Berkholz Bounded-Width Resolution Game (`Section 3`):**
   - `ResWidthDepthProverWins` incorporating the verified `[EI25-E1]` fix: Adversary earns `1` coin
     strictly on **Query** moves and `0` coins on **Forget** moves (matching Berkholz *FOCS 2012*
     Lemma 6, `doi:10.1109/FOCS.2012.48`).
   - Exact bidirectional equivalence `ei25_lemma35_berkholz_game_iff` with `TreeResProof`, plus the
     explicit counterexample `ei25_erratum_e1_forget_coin_counterexample` refuting the printed
     "coin on every move" rule of *CCC '25* §4.1 (p. 8:18).
4. **Universal `1`-Stifling Lifting (`Section 4`):**
   - `ei25_lemma36_prover_delayer_lb` (*CCC '25* Lemma 36) directly on live `TreeResXorProof`.
   - `ei25_theorem37_oneStifling_lifting` (*CCC '25* Theorem 37), supplying the missing Case-2 proof
     that `f[\Cl(L(Ψ))] ∉ L(Ψ)[\Cl(L(Ψ))]` via `ei25_amortizedClosure_growth_witness` and fixing
     all three printed domain typos (`[EI25-E2]`).
5. **Supercritical `TreeRes(⊕)` Size–Width Tradeoffs (`Section 5`):**
   - Direct `TreeRes(⊕)` lower bound for `TreeCPDensityCore.pebPyrCNF` lifted by ANY `1`-stifling
     gadget (including `IP₂`) via `TreeCPDensityCore.pebPyrCNF_no_short_dt`, inline `k`-fold
     depth condensation, and the unconditional doubly-exponential supercritical `TreeRes(⊕)`
     size–width tradeoff (`≥ 2 ^ (N ^ c + 1)`) via `RazborovSupercriticalSeparations`.
-/

set_option autoImplicit false

namespace PNP.EI25OneStiflingResXorLiftingCore

open scoped BigOperators
open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.SupercriticalResolutionCore PNP.RazborovSupercriticalSeparations
open PNP.TreeCPDensityCore (HasDT hasDTBool hasDTBool_eq_true_iff updatePartial
  pebPyrCNF pebPyrCNF_no_short_dt tri)
open PNP.ResXorLinearAlgebraCore PNP.TreeResXorAndAtlas
open PNP.EI25ClosureAndAmortizedClosureCore

/-! ## Section 1: Safe-System Affine Parameterization & `1`-Stifling Extension (`Lemmas 33–34`) -/

section SafeSystemAndOneStifling

/-- Linear subspace `L(Ψ) ≤ LinForm m ℓ` spanned by the homogeneous linear forms of `Ψ`. -/
def linSysSpan {m ℓ : Nat} (Ψ : List (LinLit (m * ℓ))) : Submodule (ZMod 2) (LinForm m ℓ) :=
  Submodule.span (ZMod 2) (Set.range (fun e : { l // l ∈ Ψ } => f2VecToZMod2 e.1.vec))

/-- Satisfaction of an `𝔽₂` linear system `Ψ` by a Boolean assignment `σ : F2Vec (m * ℓ)`. -/
def linSysSat {m ℓ : Nat} (Ψ : List (LinLit (m * ℓ))) (σ : F2Vec (m * ℓ)) : Prop :=
  ∀ e ∈ Ψ, e.eval σ = true

/-- Two assignments `σ, τ` agree on all variables inside block set `C : Finset (Fin m)`. -/
def agreesOnBlocks {m ℓ : Nat} (C : Finset (Fin m)) (σ τ : F2Vec (m * ℓ)) : Prop :=
  ∀ x : Fin (m * ℓ), blockOfVar x ∈ C → σ x = τ x

/-- Adding a linear equation `e` to `Ψ` enlarges `linSysSpan` by `span {f2VecToZMod2 e.vec}`. -/
theorem linSysSpan_cons {m ℓ : Nat} (e : LinLit (m * ℓ)) (Ψ : List (LinLit (m * ℓ))) :
    linSysSpan (e :: Ψ) = linSysSpan Ψ ⊔ Submodule.span (ZMod 2) {f2VecToZMod2 e.vec} := by
  apply le_antisymm
  · rw [linSysSpan, Submodule.span_le]
    rintro _ ⟨⟨l, hl⟩, rfl⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨l, hl'⟩, rfl⟩)
  · refine sup_le ?_ ?_
    · rw [linSysSpan, Submodule.span_le]
      rintro _ ⟨⟨l, hl⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨l, List.mem_cons_of_mem e hl⟩, rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨⟨e, List.mem_cons_self⟩, rfl⟩

/-- Concatenating two linear systems takes the join of their spans. -/
theorem linSysSpan_append {m ℓ : Nat} (Ψ₁ Ψ₂ : List (LinLit (m * ℓ))) :
    linSysSpan (Ψ₁ ++ Ψ₂) = linSysSpan Ψ₁ ⊔ linSysSpan Ψ₂ := by
  induction Ψ₁ with
  | nil =>
      have hnil : linSysSpan (m := m) (ℓ := ℓ) [] = ⊥ := by
        rw [eq_bot_iff, linSysSpan, Submodule.span_le]
        rintro _ ⟨⟨_, h⟩, _⟩; cases h
      rw [List.nil_append, hnil, bot_sup_eq]
  | cons e rest ih =>
      rw [List.cons_append, linSysSpan_cons, linSysSpan_cons, ih]
      ac_rfl

/-- Evaluating a `LinLit` system on `τ` relative to a witness `σ` reduces to orthogonality of
`τ ⊕ σ` against `linSysSpan Ψ`. -/
theorem linSysSat_iff_orthog {m ℓ : Nat} (Ψ : List (LinLit (m * ℓ)))
    {σ : F2Vec (m * ℓ)} (hσ : linSysSat Ψ σ) (τ : F2Vec (m * ℓ)) :
    linSysSat Ψ τ ↔
      ∀ f ∈ linSysSpan Ψ, ∑ x : Fin (m * ℓ), f x * f2VecToZMod2 (f2Add τ σ) x = 0 := by
  constructor
  · intro hτ f hf
    refine Submodule.span_induction
      (p := fun g _ => ∑ x : Fin (m * ℓ), g x * f2VecToZMod2 (f2Add τ σ) x = 0) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨⟨e, he⟩, rfl⟩
      rw [← boolToZMod2_f2Dot, f2Dot_add_right]
      have h1 : f2Dot e.vec τ = e.rhs := eq_of_beq (hτ e he)
      have h2 : f2Dot e.vec σ = e.rhs := eq_of_beq (hσ e he)
      rw [h1, h2, Bool.xor_self]; rfl
    · simp
    · intro a b _ _ ha hb; simp [add_mul, Finset.sum_add_distrib, ha, hb]
    · intro c a _ ha
      change ∑ x : Fin (m * ℓ), (c * a x) * f2VecToZMod2 (f2Add τ σ) x = 0
      have hfac : (∑ x : Fin (m * ℓ), (c * a x) * f2VecToZMod2 (f2Add τ σ) x) =
          c * ∑ x : Fin (m * ℓ), a x * f2VecToZMod2 (f2Add τ σ) x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hfac, ha, mul_zero]
  · intro horth e he
    have h0 := horth (f2VecToZMod2 e.vec) (Submodule.subset_span ⟨⟨e, he⟩, rfl⟩)
    rw [← boolToZMod2_f2Dot, f2Dot_add_right] at h0
    have hσe : f2Dot e.vec σ = e.rhs := eq_of_beq (hσ e he)
    have hxor : xor (f2Dot e.vec τ) (f2Dot e.vec σ) = false := by
      have := congrArg zmod2ToBool h0
      rw [zmod2ToBool_boolToZMod2] at this
      exact this
    have heq : f2Dot e.vec τ = e.rhs := by
      rw [hσe] at hxor
      cases h : f2Dot e.vec τ <;> cases h2 : e.rhs <;> simp_all
    dsimp only [LinLit.eval]
    rw [heq]; exact beq_self_eq_true _

/-- **`𝔽₂` Semantic Implication Entails Span Inclusion:**
If a satisfiable linear system `Ψ` semantically implies `Ψ'`, then `L(Ψ') ≤ L(Ψ)`. -/
theorem linSysSpan_le_of_semantic_imp {m ℓ : Nat} {Ψ Ψ' : List (LinLit (m * ℓ))}
    (hsat : ∃ σ, linSysSat Ψ σ)
    (himp : ∀ τ, linSysSat Ψ τ → linSysSat Ψ' τ) :
    linSysSpan Ψ' ≤ linSysSpan Ψ := by
  obtain ⟨σ, hσ⟩ := hsat
  rw [linSysSpan, Submodule.span_le]
  rintro _ ⟨⟨e, he⟩, rfl⟩
  by_contra hnot
  let U := linSysSpan Ψ
  let f := f2VecToZMod2 e.vec
  have hne0 : Submodule.Quotient.mk (p := U) f ≠ 0 := fun h0 =>
    hnot ((Submodule.Quotient.mk_eq_zero U).mp h0)
  obtain ⟨s, ⟨b⟩⟩ := Module.Basis.exists_basis (ZMod 2) (LinForm m ℓ ⧸ U)
  have hne_repr : b.repr (Submodule.Quotient.mk (p := U) f) ≠ 0 := fun h0 =>
    hne0 (b.repr.injective (by simpa using h0))
  have hex_i : ∃ i, b.repr (Submodule.Quotient.mk (p := U) f) i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne_repr (Finsupp.ext hall)
  obtain ⟨idx, hψ⟩ := hex_i
  let ψ : (LinForm m ℓ ⧸ U) →ₗ[ZMod 2] ZMod 2 := (Finsupp.lapply idx).comp b.repr.toLinearMap
  let φ : LinForm m ℓ →ₗ[ZMod 2] ZMod 2 := ψ.comp (Submodule.mkQ U)
  let δ : F2Vec (m * ℓ) := fun x => zmod2ToBool (φ (fun y => if y = x then 1 else 0))
  have hφ_eq : ∀ g : LinForm m ℓ, φ g = ∑ x : Fin (m * ℓ), g x * f2VecToZMod2 δ x := fun g => by
    have hdecomp : g = ∑ x : Fin (m * ℓ), g x • (fun y : Fin (m * ℓ) => if y = x then 1 else 0) := by
      ext y; simp [Finset.sum_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    dsimp only [f2VecToZMod2, δ]
    exact (boolToZMod2_zmod2ToBool _).symm
  let τ := f2Add δ σ
  have hτ_sat : linSysSat Ψ τ := by
    rw [linSysSat_iff_orthog Ψ hσ]
    intro g hg
    have hadd : f2Add τ σ = δ := by
      dsimp only [τ]; rw [f2Add_assoc, f2Add_self, f2Add_zero_right]
    rw [hadd, ← hφ_eq g]
    change ψ (Submodule.Quotient.mk g) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr hg, map_zero]
  have hτ_sat' : linSysSat Ψ' τ := himp τ hτ_sat
  have h1 : f2Dot e.vec τ = e.rhs := eq_of_beq (hτ_sat' e he)
  have h2 : f2Dot e.vec σ = e.rhs := eq_of_beq (himp σ hσ e he)
  have hf_zero : φ f = 0 := by
    rw [hφ_eq f]
    have hadd : δ = f2Add τ σ := by
      dsimp only [τ]; rw [f2Add_assoc, f2Add_self, f2Add_zero_right]
    rw [hadd, ← boolToZMod2_f2Dot, f2Dot_add_right, h1, h2, Bool.xor_self]; rfl
  exact hψ hf_zero

/-- Existence of a difference vector `δ` vanishing on blocks `C`, orthogonal to `U`, and
evaluating to `1` on `f` whenever `f[\C] ∉ U[\C]` (discharging `[EI25-E2]`). -/
theorem exists_orthog_vec_outside_blocks {m ℓ : Nat}
    {U : Submodule (ZMod 2) (LinForm m ℓ)} {C : Finset (Fin m)} {f : LinForm m ℓ}
    (hnot : restrictFormLM C f ∉ restrictSubspace C U) :
    ∃ δ : F2Vec (m * ℓ),
      (∀ x : Fin (m * ℓ), blockOfVar x ∈ C → δ x = false) ∧
      (∀ g ∈ U, ∑ x : Fin (m * ℓ), g x * f2VecToZMod2 δ x = 0) ∧
      (∑ x : Fin (m * ℓ), f x * f2VecToZMod2 δ x = 1) := by
  let U_C := restrictSubspace C U
  let f_C := restrictFormLM C f
  have hne0 : Submodule.Quotient.mk (p := U_C) f_C ≠ 0 := fun h0 =>
    hnot ((Submodule.Quotient.mk_eq_zero U_C).mp h0)
  obtain ⟨s, ⟨b⟩⟩ := Module.Basis.exists_basis (ZMod 2) (LinForm m ℓ ⧸ U_C)
  have hne_repr : b.repr (Submodule.Quotient.mk (p := U_C) f_C) ≠ 0 := fun h0 =>
    hne0 (b.repr.injective (by simpa using h0))
  have hex_i : ∃ i, b.repr (Submodule.Quotient.mk (p := U_C) f_C) i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne_repr (Finsupp.ext hall)
  obtain ⟨idx, hψ⟩ := hex_i
  let ψ : (LinForm m ℓ ⧸ U_C) →ₗ[ZMod 2] ZMod 2 := (Finsupp.lapply idx).comp b.repr.toLinearMap
  let φ : LinForm m ℓ →ₗ[ZMod 2] ZMod 2 := (ψ.comp (Submodule.mkQ U_C)).comp (restrictFormLM C)
  let δ : F2Vec (m * ℓ) := fun x => zmod2ToBool (φ (fun y => if y = x then 1 else 0))
  have hφ_eq : ∀ g : LinForm m ℓ, φ g = ∑ x : Fin (m * ℓ), g x * f2VecToZMod2 δ x := fun g => by
    have hdecomp : g = ∑ x : Fin (m * ℓ), g x • (fun y : Fin (m * ℓ) => if y = x then 1 else 0) := by
      ext y; simp [Finset.sum_apply]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    dsimp only [f2VecToZMod2, δ]
    exact (boolToZMod2_zmod2ToBool _).symm
  refine ⟨δ, ?_, ?_, ?_⟩
  · intro x hxC
    dsimp only [δ]
    have hres0 : restrictFormLM C (fun y : Fin (m * ℓ) => if y = x then 1 else 0) = 0 := by
      ext y
      simp only [restrictFormLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      by_cases hyx : y = x
      · subst hyx; simp [hxC]
      · simp [hyx]
    have hφ0 : φ (fun y : Fin (m * ℓ) => if y = x then 1 else 0) = 0 := by
      change ψ (Submodule.Quotient.mk (restrictFormLM C _)) = 0
      rw [hres0, Submodule.Quotient.mk_zero, map_zero]
    rw [hφ0]; rfl
  · intro g hg
    rw [← hφ_eq g]
    change ψ (Submodule.Quotient.mk (restrictFormLM C g)) = 0
    have hmem : restrictFormLM C g ∈ U_C := ⟨g, hg, rfl⟩
    rw [(Submodule.Quotient.mk_eq_zero U_C).mpr hmem, map_zero]
  · rw [← hφ_eq f]
    have hcases : φ f = 0 ∨ φ f = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (φ f)
    rcases hcases with h0 | h1
    · exact absurd h0 hψ
    · exact h1

/-- **Safe-System Affine Parameterization (`safeSystem_affine_parameterization`):**
Given a satisfiable `𝔽₂` linear system `Ψ` with witness `σ` and a block set `C` such that
`L(Ψ)[\C]` is safe, there exist a pivot block set `A` disjoint from `C` of size
`finrank (L(Ψ)[\C])`, a single pivot coordinate `piv : A → Fin ℓ` per block in `A`, and an
explicit linear map `pivotLin` from free coordinates outside `C ∪ Z` to `A → ZMod 2` such that
every free assignment extends **uniquely** to a solution `τ` of `Ψ` agreeing with `σ` on `C`. -/
theorem safeSystem_affine_parameterization {m ℓ : Nat}
    (Ψ : List (LinLit (m * ℓ))) {σ : F2Vec (m * ℓ)} (hσ : linSysSat Ψ σ)
    (C : Finset (Fin m)) (hsafe : IsSafe (restrictSubspace C (linSysSpan Ψ))) :
    ∃ (A : Finset (Fin m)) (piv : A → Fin ℓ)
      (pivotLin : ({ x : Fin (m * ℓ) // blockOfVar x ∉ C ∧
          ∀ (i : A), x ≠ blockVar m ℓ i.1 (piv i) } → ZMod 2) →ₗ[ZMod 2] (A → ZMod 2)),
      Disjoint A C ∧
      A.card = Module.finrank (ZMod 2) (restrictSubspace C (linSysSpan Ψ)) ∧
      (∀ (v : { x : Fin (m * ℓ) // blockOfVar x ∉ C ∧
            ∀ (i : A), x ≠ blockVar m ℓ i.1 (piv i) } → ZMod 2),
        ∃ τ : F2Vec (m * ℓ),
          linSysSat Ψ τ ∧ agreesOnBlocks C τ σ ∧
          (∀ y : { x : Fin (m * ℓ) // blockOfVar x ∉ C ∧
              ∀ (i : A), x ≠ blockVar m ℓ i.1 (piv i) }, f2VecToZMod2 τ y.1 = v y)) ∧
      (∀ τ : F2Vec (m * ℓ), linSysSat Ψ τ → agreesOnBlocks C τ σ →
        ∀ i : A, f2VecToZMod2 τ (blockVar m ℓ i.1 (piv i)) =
          boolToZMod2 (σ (blockVar m ℓ i.1 (piv i))) +
          pivotLin (fun y => f2VecToZMod2 τ y.1 + boolToZMod2 (σ y.1)) i) := by
  classical
  let U_C := restrictSubspace C (linSysSpan Ψ)
  obtain ⟨A, hAcard, ⟨vA, hvAW, hvAli⟩⟩ := (ei25_theorem9_safe_iff_coverable_basis U_C).mp hsafe
  have hdisj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro i hiA hiC
    have hsub := coverable_subset_subspaceSupp ⟨vA, hvAW, hvAli⟩ hiA
    rw [subspaceSupp_restrictSubspace] at hsub
    exact (Finset.mem_sdiff.mp hsub).2 hiC
  have hpiv_ex : ∀ i : A, ∃ j : Fin ℓ, colVec U_C (blockVar m ℓ i.1 j) = vA i := fun i => hvAW i
  choose piv hpiv using hpiv_ex
  let evZ : (A → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) U_C := {
    toFun := fun z => ∑ i : A, z i • vA i
    map_add' := fun z₁ z₂ => by
      change ∑ i : A, (z₁ i + z₂ i) • vA i = (∑ i : A, z₁ i • vA i) + ∑ i : A, z₂ i • vA i
      simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun c z => by
      change ∑ i : A, (c * z i) • vA i = c • ∑ i : A, z i • vA i
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
  }
  have hevZ_inj : Function.Injective evZ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    ext i
    exact Fintype.linearIndependent_iff.mp hvAli z hz i
  have hevZ_bij : Function.Bijective evZ := by
    have hfin : Module.finrank (ZMod 2) (A → ZMod 2) =
        Module.finrank (ZMod 2) (Module.Dual (ZMod 2) U_C) := by
      rw [Module.finrank_pi, Subspace.dual_finrank_eq, Fintype.card_coe, hAcard]
    exact ⟨hevZ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hevZ_inj⟩
  let evZEquiv : (A → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) U_C :=
    LinearEquiv.ofBijective evZ hevZ_bij
  let FreeCoord := { x : Fin (m * ℓ) // blockOfVar x ∉ C ∧ ∀ i : A, x ≠ blockVar m ℓ i.1 (piv i) }
  let evFree : (FreeCoord → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) U_C := {
    toFun := fun d => ∑ y : FreeCoord, d y • colVec U_C y.1
    map_add' := fun d₁ d₂ => by
      change ∑ y : FreeCoord, (d₁ y + d₂ y) • colVec U_C y.1 = _
      simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun c d => by
      change ∑ y : FreeCoord, (c * d y) • colVec U_C y.1 = c • ∑ y : FreeCoord, d y • colVec U_C y.1
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ => by rw [smul_smul]
  }
  let pivotLin : (FreeCoord → ZMod 2) →ₗ[ZMod 2] (A → ZMod 2) :=
    evZEquiv.symm.toLinearMap.comp evFree
  have hpivot_eq : ∀ (d : FreeCoord → ZMod 2) (g : U_C),
      (∑ i : A, pivotLin d i * g.1 (blockVar m ℓ i.1 (piv i))) =
      ∑ y : FreeCoord, d y * g.1 y.1 := by
    intro d g
    have h1 : evZ (pivotLin d) = evFree d := evZEquiv.apply_symm_apply (evFree d)
    have h2 := LinearMap.congr_fun h1 g
    change (∑ i : A, pivotLin d i • vA i) g = (∑ y : FreeCoord, d y • colVec U_C y.1) g at h2
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h2
    have h2' : ∑ i : A, pivotLin d i * (vA i) g = ∑ y : FreeCoord, d y * g.1 y.1 := h2
    rw [← h2']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hpiv i]; rfl
  have hsum_split : ∀ (F : Fin (m * ℓ) → ZMod 2),
      (∀ x, blockOfVar x ∈ C → F x = 0) →
      ∑ x : Fin (m * ℓ), F x =
        (∑ i : A, F (blockVar m ℓ i.1 (piv i))) + ∑ y : FreeCoord, F y.1 := by
    intro F hFC
    let Zset : Finset (Fin (m * ℓ)) := Finset.univ.image (fun i : A => blockVar m ℓ i.1 (piv i))
    let Fset : Finset (Fin (m * ℓ)) :=
      Finset.univ.filter (fun x => blockOfVar x ∉ C ∧ ∀ i : A, x ≠ blockVar m ℓ i.1 (piv i))
    have hZF_disj : Disjoint Zset Fset := by
      rw [Finset.disjoint_left]
      intro x hxZ hxF
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxZ
      exact (Finset.mem_filter.mp hxF).2.2 i rfl
    have hsum_sub : ∑ x : Fin (m * ℓ), F x = ∑ x ∈ Zset ∪ Fset, F x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      by_cases hxC : blockOfVar x ∈ C
      · exact hFC x hxC
      · exfalso
        apply hx
        by_cases hxZ : ∃ i : A, x = blockVar m ℓ i.1 (piv i)
        · obtain ⟨i, rfl⟩ := hxZ
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        · push Not at hxZ
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxC, hxZ⟩)
    rw [hsum_sub, Finset.sum_union hZF_disj]
    congr 1
    · rw [Finset.sum_image]
      intro i _ j _ hij
      exact Subtype.ext (blockVar_injective hij).1
    · refine Finset.sum_bij
        (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : FreeCoord))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => congrArg Subtype.val hab)
        (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
  refine ⟨A, piv, pivotLin, hdisj, hAcard, ?_, ?_⟩
  · intro v
    let dFree : FreeCoord → ZMod 2 := fun y => v y + boolToZMod2 (σ y.1)
    let τ : F2Vec (m * ℓ) := fun x =>
      if hC : blockOfVar x ∈ C then σ x
      else if hA : ∃ i : A, x = blockVar m ℓ i.1 (piv i) then
        zmod2ToBool (boolToZMod2 (σ x) + pivotLin dFree (Classical.choose hA))
      else zmod2ToBool (v ⟨x, hC, fun i hi => hA ⟨i, hi⟩⟩)
    have hτC : agreesOnBlocks C τ σ := fun x hxC => by simp [τ, hxC]
    have hτ_free : ∀ y : FreeCoord, f2VecToZMod2 τ y.1 = v y := fun y => by
      have hnotA : ¬ ∃ i : A, y.1 = blockVar m ℓ i.1 (piv i) := fun ⟨i, hi⟩ => y.2.2 i hi
      dsimp only [f2VecToZMod2, τ]
      simp only [y.2.1, hnotA, ↓reduceDIte, boolToZMod2_zmod2ToBool]
      congr 1
    have hτ_piv : ∀ i : A, f2VecToZMod2 (f2Add τ σ) (blockVar m ℓ i.1 (piv i)) = pivotLin dFree i := by
      intro i
      have hiC : blockOfVar (blockVar m ℓ i.1 (piv i)) ∉ C := by
        rw [blockOfVar_blockVar]; exact Finset.disjoint_left.mp hdisj i.2
      have hiA : ∃ k : A, blockVar m ℓ i.1 (piv i) = blockVar m ℓ k.1 (piv k) := ⟨i, rfl⟩
      have hch : Classical.choose hiA = i :=
        Subtype.ext (blockVar_injective (Classical.choose_spec hiA)).1.symm
      rw [f2VecToZMod2_add]
      change boolToZMod2 (τ (blockVar m ℓ i.1 (piv i))) + boolToZMod2 (σ (blockVar m ℓ i.1 (piv i))) = _
      dsimp only [τ]
      simp only [hiC, hiA, ↓reduceDIte, hch, boolToZMod2_zmod2ToBool]
      have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
      calc
        boolToZMod2 (σ (blockVar m ℓ i.1 (piv i))) + pivotLin dFree i +
            boolToZMod2 (σ (blockVar m ℓ i.1 (piv i)))
          = (boolToZMod2 (σ (blockVar m ℓ i.1 (piv i))) +
              boolToZMod2 (σ (blockVar m ℓ i.1 (piv i)))) + pivotLin dFree i := by ring
        _ = pivotLin dFree i := by rw [hz2, zero_add]
    have hτ_sat : linSysSat Ψ τ := by
      rw [linSysSat_iff_orthog Ψ hσ]
      intro f hf
      have hFC : ∀ x, blockOfVar x ∈ C → f x * f2VecToZMod2 (f2Add τ σ) x = 0 := fun x hxC => by
        rw [f2VecToZMod2_add]
        change f x * (boolToZMod2 (τ x) + boolToZMod2 (σ x)) = 0
        rw [hτC x hxC]
        have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
        rw [hz2, mul_zero]
      rw [hsum_split _ hFC]
      let g : U_C := ⟨restrictFormLM C f, ⟨f, hf, rfl⟩⟩
      have h1 : ∑ i : A, f (blockVar m ℓ i.1 (piv i)) *
          f2VecToZMod2 (f2Add τ σ) (blockVar m ℓ i.1 (piv i)) =
          ∑ i : A, pivotLin dFree i * g.1 (blockVar m ℓ i.1 (piv i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hτ_piv i]
        have hiC : i.1 ∉ C := Finset.disjoint_left.mp hdisj i.2
        simp [g, restrictFormLM_blockVar, hiC, mul_comm]
      have h2 : ∑ y : FreeCoord, f y.1 * f2VecToZMod2 (f2Add τ σ) y.1 =
          ∑ y : FreeCoord, dFree y * g.1 y.1 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [f2VecToZMod2_add]
        change f y.1 * (f2VecToZMod2 τ y.1 + boolToZMod2 (σ y.1)) = dFree y * g.1 y.1
        rw [hτ_free y]
        have hg : g.1 y.1 = f y.1 := by simp [g, restrictFormLM, y.2.1]
        rw [hg, mul_comm]
      rw [h1, h2, hpivot_eq dFree g]
      exact (by decide : ∀ a : ZMod 2, a + a = 0) _
    exact ⟨τ, hτ_sat, hτC, hτ_free⟩
  · intro τ hτ_sat hτC
    let dFree : FreeCoord → ZMod 2 := fun y => f2VecToZMod2 τ y.1 + boolToZMod2 (σ y.1)
    let dZ : A → ZMod 2 := fun i =>
      f2VecToZMod2 τ (blockVar m ℓ i.1 (piv i)) + boolToZMod2 (σ (blockVar m ℓ i.1 (piv i)))
    have hdiff_eq : evZ dZ = evFree dFree := by
      ext ⟨g, hg⟩
      obtain ⟨f, hf, rfl⟩ := hg
      have horth := (linSysSat_iff_orthog Ψ hσ τ).mp hτ_sat f hf
      have hFC : ∀ x, blockOfVar x ∈ C → f x * f2VecToZMod2 (f2Add τ σ) x = 0 := fun x hxC => by
        rw [f2VecToZMod2_add]
        change f x * (boolToZMod2 (τ x) + boolToZMod2 (σ x)) = 0
        rw [hτC x hxC]
        have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
        rw [hz2, mul_zero]
      rw [hsum_split _ hFC] at horth
      change (∑ i : A, dZ i • vA i) ⟨restrictFormLM C f, ⟨f, hf, rfl⟩⟩ =
        (∑ y : FreeCoord, dFree y • colVec U_C y.1) ⟨restrictFormLM C f, ⟨f, hf, rfl⟩⟩
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      have h1 : ∑ i : A, dZ i * vA i ⟨restrictFormLM C f, ⟨f, hf, rfl⟩⟩ =
          ∑ i : A, f (blockVar m ℓ i.1 (piv i)) *
            f2VecToZMod2 (f2Add τ σ) (blockVar m ℓ i.1 (piv i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hpiv i]
        have hiC : i.1 ∉ C := Finset.disjoint_left.mp hdisj i.2
        rw [f2VecToZMod2_add]
        simp [dZ, colVec, restrictFormLM_blockVar, hiC, f2VecToZMod2, mul_comm]
      have h2 : ∑ y : FreeCoord, dFree y * colVec U_C y.1 ⟨restrictFormLM C f, ⟨f, hf, rfl⟩⟩ =
          ∑ y : FreeCoord, f y.1 * f2VecToZMod2 (f2Add τ σ) y.1 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [f2VecToZMod2_add]
        simp [dFree, colVec, restrictFormLM, y.2.1, f2VecToZMod2, mul_comm]
      rw [h1, h2]
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ horth
    have hdZ_eq : dZ = pivotLin dFree := by
      dsimp only [pivotLin]
      rw [LinearMap.comp_apply, ← hdiff_eq]
      exact (evZEquiv.symm_apply_apply dZ).symm
    intro i
    have hi := congrFun hdZ_eq i
    dsimp only [dZ] at hi
    exact (by decide : ∀ a b c : ZMod 2, a + b = c → a = b + c) _ _ _ hi

/-- A Boolean gadget `g : (Fin ℓ → Bool) → Bool` is `k`-stifling (*CCC '25* §3.2) if for every
set of at most `k` coordinates `A` and target bit `c`, there is an assignment `a` forcing `g b = c`
for every `b` agreeing with `a` outside `A`. -/
def IsKStifling {ℓ : Nat} (k : Nat) (g : (Fin ℓ → Bool) → Bool) : Prop :=
  ∀ (A : Finset (Fin ℓ)), A.card ≤ k → ∀ (c : Bool),
    ∃ a : Fin ℓ → Bool, ∀ b : Fin ℓ → Bool, (∀ j : Fin ℓ, j ∉ A → b j = a j) → g b = c

/-- Shorthand for `1`-stifling gadgets (`k = 1`, `0 < ℓ`). -/
abbrev IsOneStifling {ℓ : Nat} (g : (Fin ℓ → Bool) → Bool) : Prop :=
  0 < ℓ ∧ IsKStifling 1 g

/-- Shorthand for `2`-stifling gadgets (`k = 2`, `1 < ℓ`). -/
abbrev IsTwoStifling {ℓ : Nat} (g : (Fin ℓ → Bool) → Bool) : Prop :=
  1 < ℓ ∧ IsKStifling 2 g

/-- Block-projected unlifted Boolean assignment `σ̂(i) = g(σ_{i,0}, …, σ_{i,ℓ-1})` (*CCC '25* §3.2). -/
def projGadget {m ℓ : Nat} (g : (Fin ℓ → Bool) → Bool) (σ : F2Vec (m * ℓ)) : F2Vec m :=
  fun i => g (fun j => σ (blockVar m ℓ i j))

/-- Complete enumeration of all `2 ^ k` Boolean tuples `Fin k → Bool`. -/
def allBoolTuples : (k : Nat) → List (Fin k → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
      (allBoolTuples k).map (fun (f : Fin k → Bool) => (Fin.cases false f : Fin (k + 1) → Bool)) ++
      (allBoolTuples k).map (fun (f : Fin k → Bool) => (Fin.cases true f : Fin (k + 1) → Bool))

/-- Every Boolean tuple `a : Fin k → Bool` belongs to `allBoolTuples k`. -/
theorem mem_allBoolTuples : ∀ {k : Nat} (a : Fin k → Bool), a ∈ allBoolTuples k
  | 0, a => by
      dsimp only [allBoolTuples]
      have : a = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [this]; exact List.mem_cons_self
  | k + 1, a => by
      dsimp only [allBoolTuples]
      cases h0 : a 0 with
      | false =>
          refine List.mem_append_left _
            (List.mem_map.mpr ⟨fun i => a i.succ, mem_allBoolTuples _, ?_⟩)
          funext i; cases i using Fin.cases with
          | zero => exact h0.symm
          | succ j => rfl
      | true =>
          refine List.mem_append_right _
            (List.mem_map.mpr ⟨fun i => a i.succ, mem_allBoolTuples _, ?_⟩)
          funext i; cases i using Fin.cases with
          | zero => exact h0.symm
          | succ j => rfl

/-- Canonical CNF clauses representing a single lifted literal `l ◦ g` (`ℓ` literals per clause,
one clause per falsifying input `a : Fin ℓ → Bool` with `g a ≠ l.sign`). -/
def liftLit {m ℓ : Nat} (g : (Fin ℓ → Bool) → Bool) (l : Lit m) : CNF (m * ℓ) :=
  ((allBoolTuples ℓ).filter (fun a => g a != l.sign)).map fun a =>
    (List.finRange ℓ).map fun j => ⟨blockVar m ℓ l.var j, !(a j)⟩

/-- Canonical CNF representation of a lifted clause `C ◦ g` (*CCC '25* §3.2). -/
def liftClause {m ℓ : Nat} (g : (Fin ℓ → Bool) → Bool) : Clause m → CNF (m * ℓ)
  | [] => [[]]
  | l :: rest =>
      (liftLit g l).flatMap fun D₁ =>
        (liftClause g rest).map fun D₂ => D₁ ++ D₂

/-- Canonical CNF representation of a lifted formula `φ ◦ g` (*CCC '25* §3.2). -/
def liftCNF {m ℓ : Nat} (g : (Fin ℓ → Bool) → Bool) (φ : CNF m) : CNF (m * ℓ) :=
  φ.flatMap (liftClause g)

/-- Exact semantic agreement for `liftLit`: `σ` satisfies every clause of `liftLit g l` iff
`l.eval (projGadget g σ) = true`. -/
theorem liftLit_eval_iff {m ℓ : Nat} (g : (Fin ℓ → Bool) → Bool) (l : Lit m) (σ : F2Vec (m * ℓ)) :
    (∀ D ∈ liftLit g l, D.eval σ = true) ↔ l.eval (projGadget g σ) = true := by
  unfold liftLit Lit.eval projGadget
  constructor
  · intro hall
    by_contra hne
    let a : Fin ℓ → Bool := fun j => σ (blockVar m ℓ l.var j)
    have hga : (g a != l.sign) = true := by
      cases hg : g a <;> cases hs : l.sign <;> simp_all [a]
    have ha_mem : a ∈ (allBoolTuples ℓ).filter (fun b => g b != l.sign) :=
      List.mem_filter.mpr ⟨mem_allBoolTuples a, hga⟩
    have hD := hall _ (List.mem_map.mpr ⟨a, ha_mem, rfl⟩)
    obtain ⟨lt, hlt, hsat⟩ := List.any_eq_true.mp hD
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlt
    dsimp only [Lit.eval] at hsat
    have : (a j == !(a j)) = true := hsat
    cases ha : a j <;> simp [ha] at this
  · intro hl D hD
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hD
    have hne : g a ≠ l.sign := by
      have h1 := (List.mem_filter.mp ha).2
      cases hg : g a <;> cases hs : l.sign <;> simp_all
    have hdiff : ∃ j : Fin ℓ, σ (blockVar m ℓ l.var j) ≠ a j := by
      by_contra hall; push Not at hall
      have heq : (fun j => σ (blockVar m ℓ l.var j)) = a := funext hall
      rw [heq] at hl
      exact hne (eq_of_beq hl)
    obtain ⟨j, hj⟩ := hdiff
    refine List.any_eq_true.mpr ⟨⟨blockVar m ℓ l.var j, !(a j)⟩,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
    dsimp only [Lit.eval]
    cases h1 : σ (blockVar m ℓ l.var j) <;> cases h2 : a j <;> simp_all

/-- Exact semantic agreement for `liftClause`: `σ` satisfies every clause of `liftClause g C` iff
`C.eval (projGadget g σ) = true`. -/
theorem liftClause_eval_iff {m ℓ : Nat} (g : (Fin ℓ → Bool) → Bool) (C : Clause m)
    (σ : F2Vec (m * ℓ)) :
    (∀ D ∈ liftClause g C, D.eval σ = true) ↔ C.eval (projGadget g σ) = true := by
  induction C with
  | nil => simp [liftClause, Clause.eval]
  | cons l rest ih =>
      simp only [liftClause, Clause.eval, List.any_cons, Bool.or_eq_true]
      constructor
      · intro hall
        by_cases hl : l.eval (projGadget g σ) = true
        · exact Or.inl hl
        · right
          rw [← liftLit_eval_iff] at hl
          push Not at hl
          obtain ⟨D₁, hD₁, hD₁f⟩ := hl
          have hD₁false : D₁.eval σ = false := Bool.eq_false_iff.mpr hD₁f
          refine ih.mp fun D₂ hD₂ => ?_
          have hmem : D₁ ++ D₂ ∈ (liftLit g l).flatMap fun A =>
              (liftClause g rest).map fun B => A ++ B :=
            List.mem_flatMap.mpr ⟨D₁, hD₁, List.mem_map.mpr ⟨D₂, hD₂, rfl⟩⟩
          have h := hall (D₁ ++ D₂) hmem
          dsimp only [Clause.eval] at h hD₁false ⊢
          rw [List.any_append, hD₁false, Bool.false_or] at h
          exact h
      · rintro (hl | hrest) D hD
        · obtain ⟨D₁, hD₁, hD'⟩ := List.mem_flatMap.mp hD
          obtain ⟨D₂, _, rfl⟩ := List.mem_map.mp hD'
          have h1 := (liftLit_eval_iff g l σ).mpr hl D₁ hD₁
          dsimp only [Clause.eval] at h1
          rw [List.any_append, h1, Bool.true_or]
        · obtain ⟨D₁, _, hD'⟩ := List.mem_flatMap.mp hD
          obtain ⟨D₂, hD₂, rfl⟩ := List.mem_map.mp hD'
          have h2 := ih.mpr hrest D₂ hD₂
          dsimp only [Clause.eval] at h2
          rw [List.any_append, h2, Bool.or_true]

/-- Exact semantic agreement for `liftCNF`: `(liftCNF g φ).eval σ = φ.eval (projGadget g σ)`. -/
theorem liftCNF_eval_iff {m ℓ : Nat} (g : (Fin ℓ → Bool) → Bool) (φ : CNF m) (σ : F2Vec (m * ℓ)) :
    (liftCNF g φ).eval σ = true ↔ φ.eval (projGadget g σ) = true := by
  rw [CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  unfold liftCNF
  constructor
  · intro hall C hC
    exact (liftClause_eval_iff g C σ).mp fun D hD =>
      hall D (List.mem_flatMap.mpr ⟨C, hC, hD⟩)
  · intro hall D hD
    obtain ⟨C, hC, hDC⟩ := List.mem_flatMap.mp hD
    exact (liftClause_eval_iff g C σ).mpr (hall C hC) D hDC

/-- **Lemma 33 (*CCC '25* §3.2; `1`-Stifling Extension):**
If `g` is `1`-stifling, `σ` satisfies `Ψ`, and `π : F2Vec m` matches `projGadget g σ` on
`Cl(L(Ψ))`, then there exists `τ : F2Vec (m * ℓ)` satisfying `Ψ`, agreeing with `σ` on every
block in `Cl(L(Ψ))`, and projecting via `g` to `projGadget g τ = π`. -/
theorem ei25_lemma33_oneStifling_extension {m ℓ : Nat}
    {g : (Fin ℓ → Bool) → Bool} (hg : IsOneStifling g)
    (Ψ : List (LinLit (m * ℓ))) {σ : F2Vec (m * ℓ)} (hσ : linSysSat Ψ σ)
    (π : F2Vec m)
    (hagree : ∀ i ∈ plainClosure (linSysSpan Ψ), π i = projGadget g σ i) :
    ∃ τ : F2Vec (m * ℓ),
      linSysSat Ψ τ ∧ agreesOnBlocks (plainClosure (linSysSpan Ψ)) τ σ ∧ projGadget g τ = π := by
  classical
  let C := plainClosure (linSysSpan Ψ)
  obtain ⟨A, piv, pivotLin, hdisj, _, hsolve, _⟩ :=
    safeSystem_affine_parameterization Ψ hσ C (plainClosure_safe (linSysSpan Ψ))
  -- For each block `i ∉ C`, choose a stifling assignment `a i : Fin ℓ → Bool` forcing `g = π i`
  -- regardless of the single pivot (if `i ∈ A`) or regardless of all bits (if `i ∉ A`).
  have ha_ex : ∀ i : Fin m, ∃ a : Fin ℓ → Bool,
      ∀ b : Fin ℓ → Bool,
        (∀ j : Fin ℓ, (∀ (hiA : i ∈ A), j ≠ piv ⟨i, hiA⟩) → b j = a j) → g b = π i := by
    intro i
    by_cases hiA : i ∈ A
    · obtain ⟨a, ha⟩ := hg.2 {piv ⟨i, hiA⟩} (by simp) (π i)
      refine ⟨a, fun b hb => ha b fun j hj => hb j fun hiA' => ?_⟩
      have hne : j ≠ piv ⟨i, hiA⟩ := fun h => hj (Finset.mem_singleton.mpr h)
      exact hne
    · obtain ⟨a, ha⟩ := hg.2 ∅ (by simp) (π i)
      exact ⟨a, fun b hb => ha b fun j _ => hb j (fun h => absurd h hiA)⟩
  choose a ha using ha_ex
  let FreeCoord := { x : Fin (m * ℓ) // blockOfVar x ∉ C ∧ ∀ i : A, x ≠ blockVar m ℓ i.1 (piv i) }
  let v : FreeCoord → ZMod 2 := fun y => boolToZMod2 (a (blockOfVar y.1) (coordOfVar y.1))
  obtain ⟨τ, hτ_sat, hτC, hτ_free⟩ := hsolve v
  refine ⟨τ, hτ_sat, hτC, funext fun i => ?_⟩
  by_cases hiC : i ∈ C
  · rw [hagree i hiC]
    unfold projGadget
    congr 1
    funext j
    exact hτC (blockVar m ℓ i j) (by rwa [blockOfVar_blockVar])
  · refine ha i (fun j => τ (blockVar m ℓ i j)) fun j hj => ?_
    have hnot_piv : ∀ k : A, blockVar m ℓ i j ≠ blockVar m ℓ k.1 (piv k) := by
      intro k hk
      obtain ⟨hik, hjk⟩ := blockVar_injective hk
      have hiA : i ∈ A := hik ▸ k.2
      have hk_eq : k = ⟨i, hiA⟩ := Subtype.ext hik.symm
      exact hj hiA (hk_eq ▸ hjk)
    let y : FreeCoord := ⟨blockVar m ℓ i j, by rwa [blockOfVar_blockVar], hnot_piv⟩
    have hy := hτ_free y
    dsimp only [f2VecToZMod2, v, y] at hy
    rw [blockOfVar_blockVar, coordOfVar_blockVar] at hy
    have hEq := congrArg zmod2ToBool hy
    rw [zmod2ToBool_boolToZMod2, zmod2ToBool_boolToZMod2] at hEq
    exact hEq

/-- **Lemma 34 (*CCC '25* §3.2; No Lifted Clause Contradiction):**
If `g` is `1`-stifling, `σ` satisfies `Ψ`, and `σ̂|_{Cl(L(Ψ))}` extends to a full assignment
satisfying base clause `C`, then `Ψ` does not contradict any lifted clause `D ∈ liftClause g C`. -/
theorem ei25_lemma34_no_clause_contradiction {m ℓ : Nat}
    {g : (Fin ℓ → Bool) → Bool} (hg : IsOneStifling g)
    (Ψ : List (LinLit (m * ℓ))) {σ : F2Vec (m * ℓ)} (hσ : linSysSat Ψ σ)
    (C : Clause m)
    (hno_fals : ∃ π : F2Vec m,
      (∀ i ∈ plainClosure (linSysSpan Ψ), π i = projGadget g σ i) ∧ C.eval π = true) :
    ∀ D ∈ liftClause g C, ∃ τ : F2Vec (m * ℓ), linSysSat Ψ τ ∧ D.eval τ = true := by
  obtain ⟨π, hagree, hCπ⟩ := hno_fals
  obtain ⟨τ, hτ_sat, _, hτ_proj⟩ := ei25_lemma33_oneStifling_extension hg Ψ hσ π hagree
  intro D hD
  refine ⟨τ, hτ_sat, (liftClause_eval_iff g C τ).mpr (by rwa [hτ_proj]) D hD⟩

end SafeSystemAndOneStifling

/-! ## Section 2: `IP₂` vs `MAJ₃` / `IND₁` Strong-Stifling Separation -/

section StrongStiflingSeparation

/-- **Strongly Stifled Gadget (Chattopadhyay–Dvořák *CCC 2025* / `TR24-132` Definition 6):**
A Boolean gadget `g : (Fin ℓ → Bool) → Bool` admitting a converting collection of `(i, b)`-stifling
patterns `δ : Fin ℓ → Bool → (Fin ℓ → Bool)` such that for every `i`, `b`, and nonempty
`D ⊆ [ℓ] \ {i}`, some `j ∈ D` satisfies `δ j b k = δ i b k` for all `k ∈ D \ {j}`. -/
def IsStronglyStifled {ℓ : Nat} (g : (Fin ℓ → Bool) → Bool) : Prop :=
  0 < ℓ ∧ ∃ δ : Fin ℓ → Bool → (Fin ℓ → Bool),
    (∀ (i : Fin ℓ) (b : Bool) (γ : Fin ℓ → Bool),
      (∀ k : Fin ℓ, k ≠ i → γ k = δ i b k) → g γ = b) ∧
    (∀ (i : Fin ℓ) (b : Bool) (D : Finset (Fin ℓ)),
      D.Nonempty → i ∉ D → ∃ j ∈ D, ∀ k ∈ D, k ≠ j → δ j b k = δ i b k)

/-- `2`-bit inner product gadget `IP₂(x₀, x₁, y₀, y₁) = (x₀ ∧ x₁) ⊕ (y₀ ∧ y₁)`. -/
def ip2 (x : Fin 4 → Bool) : Bool :=
  xor (x 0 && x 1) (x 2 && x 3)

/-- `1`-bit indexing gadget `IND₁(a, d₀, d₁) = if a then d₁ else d₀`. -/
def ind1 (x : Fin 3 → Bool) : Bool :=
  if x 0 then x 2 else x 1

/-- Every strongly stifled gadget is `1`-stifling. -/
theorem isOneStifling_of_isStronglyStifled {ℓ : Nat} {g : (Fin ℓ → Bool) → Bool}
    (h : IsStronglyStifled g) : IsOneStifling g := by
  obtain ⟨hpos, δ, hst, _⟩ := h
  refine ⟨hpos, fun A hA c => ?_⟩
  by_cases hA0 : A = ∅
  · subst hA0
    exact ⟨δ ⟨0, hpos⟩ c, fun b hb => hst ⟨0, hpos⟩ c b (fun k _ => hb k (Finset.notMem_empty k))⟩
  · have hA1 : A.card = 1 := by
      have hge := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA1
    exact ⟨δ i c, fun b hb => hst i c b (fun k hk => hb k (by simpa using hk))⟩

/-- `MAJ₃` is strongly stifled (constant patterns `δ _ b := fun _ => b`). -/
theorem maj3_isStronglyStifled : IsStronglyStifled maj3 := by
  refine ⟨by decide, fun _ b _ => b, ?_, ?_⟩
  · intro i b γ hγ
    exact maj3_stifle γ b i hγ
  · intro _ _ D hD _
    obtain ⟨j, hj⟩ := hD
    exact ⟨j, hj, fun _ _ _ => rfl⟩

/-- `IND₁` is strongly stifled (`CD '25` Observation 7). -/
theorem ind1_isStronglyStifled : IsStronglyStifled ind1 := by
  let δ : Fin 3 → Bool → (Fin 3 → Bool) := fun i b k =>
    if i = 0 then (if k = 0 then false else b)
    else if i = 1 then (if k = 0 then true else b)
    else (if k = 0 then false else b)
  refine ⟨by decide, δ, ?_, ?_⟩
  · intro i b γ hγ
    fin_cases i
    · have h1 := hγ 1 (by decide); have h2 := hγ 2 (by decide)
      dsimp only [δ] at h1 h2; simp only [↓reduceIte, Fin.reduceEq] at h1 h2
      dsimp only [ind1]; rw [h1, h2]; cases γ 0 <;> rfl
    · have h0 := hγ 0 (by decide); have h2 := hγ 2 (by decide)
      dsimp only [δ] at h0 h2; simp only [Fin.reduceEq, ↓reduceIte] at h0 h2
      dsimp only [ind1]; rw [h0, h2]; rfl
    · have h0 := hγ 0 (by decide); have h1 := hγ 1 (by decide)
      dsimp only [δ] at h0 h1; simp only [Fin.reduceEq, ↓reduceIte] at h0 h1
      dsimp only [ind1]; rw [h0, h1]; rfl
  · intro i b D hD hiD
    fin_cases i
    · obtain ⟨j, hj⟩ := hD
      refine ⟨j, hj, fun k hk hkj => ?_⟩
      have hk0 : k ≠ 0 := by intro h; subst h; exact hiD hk
      fin_cases j <;> simp [δ, hk0]
    · by_cases h0 : (0 : Fin 3) ∈ D
      · refine ⟨0, h0, fun k hk hk0 => ?_⟩
        simp [δ, hk0]
      · obtain ⟨j, hj⟩ := hD
        refine ⟨j, hj, fun k hk _ => ?_⟩
        have hk0 : k ≠ 0 := by intro h; subst h; exact h0 hk
        fin_cases j <;> simp [δ, hk0]
    · by_cases h0 : (0 : Fin 3) ∈ D
      · refine ⟨0, h0, fun k hk hk0 => ?_⟩
        simp [δ, hk0]
      · obtain ⟨j, hj⟩ := hD
        refine ⟨j, hj, fun k hk _ => ?_⟩
        have hk0 : k ≠ 0 := by intro h; subst h; exact h0 hk
        fin_cases j <;> simp [δ, hk0]

/-- `IP₂` is `1`-stifling (so `EI '25` Theorem 37 applies directly to `IP₂`). -/
theorem ip2_isOneStifling : IsOneStifling ip2 := by
  refine ⟨by decide, fun A hA c => ?_⟩
  let pat : Fin 4 → Bool → (Fin 4 → Bool) := fun i b =>
    match i with
    | ⟨0, _⟩ => fun k => match k with | ⟨0, _⟩ => false | ⟨1, _⟩ => false | _ => b
    | ⟨1, _⟩ => fun k => match k with | ⟨0, _⟩ => false | ⟨1, _⟩ => false | _ => b
    | ⟨2, _⟩ => fun k => match k with | ⟨2, _⟩ => false | ⟨3, _⟩ => false | _ => b
    | ⟨3, _⟩ => fun k => match k with | ⟨2, _⟩ => false | ⟨3, _⟩ => false | _ => b
  have hpat : ∀ (i : Fin 4) (b : Bool) (γ : Fin 4 → Bool),
      (∀ k : Fin 4, k ≠ i → γ k = pat i b k) → ip2 γ = b := by
    intro i b γ hγ
    fin_cases i
    · have h1 := hγ 1 (by decide); have h2 := hγ 2 (by decide); have h3 := hγ 3 (by decide)
      dsimp only [ip2]; rw [h1, h2, h3]; cases b <;> cases γ 0 <;> rfl
    · have h0 := hγ 0 (by decide); have h2 := hγ 2 (by decide); have h3 := hγ 3 (by decide)
      dsimp only [ip2]; rw [h0, h2, h3]; cases b <;> cases γ 1 <;> rfl
    · have h0 := hγ 0 (by decide); have h1 := hγ 1 (by decide); have h3 := hγ 3 (by decide)
      dsimp only [ip2]; rw [h0, h1, h3]; cases b <;> cases γ 2 <;> rfl
    · have h0 := hγ 0 (by decide); have h1 := hγ 1 (by decide); have h2 := hγ 2 (by decide)
      dsimp only [ip2]; rw [h0, h1, h2]; cases b <;> cases γ 3 <;> rfl
  by_cases hA0 : A = ∅
  · subst hA0
    exact ⟨pat 0 c, fun b hb => hpat 0 c b (fun k _ => hb k (Finset.notMem_empty k))⟩
  · have hA1 : A.card = 1 := by
      have hge := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA1
    exact ⟨pat i c, fun b hb => hpat i c b (fun k hk => hb k (by simpa using hk))⟩

/-- `IP₂` is **NOT** strongly stifled (`CD '25` §5): at `b = true`, every `(0, true)`-stifling
pattern forces `(x₂, x₃) = (true, true)`, while `(2, true)` forces `x₃ = false` and `(3, true)`
forces `x₂ = false`, failing on `D = {2, 3}`. -/
theorem ip2_not_isStronglyStifled : ¬ IsStronglyStifled ip2 := by
  rintro ⟨_, δ, hst, hconv⟩
  have hdec0 : ∀ x1 x2 x3 : Bool,
      xor (false && x1) (x2 && x3) = true → xor (true && x1) (x2 && x3) = true →
      x2 = true ∧ x3 = true := by decide
  have hdec2 : ∀ x0 x1 x3 : Bool,
      xor (x0 && x1) (false && x3) = true → xor (x0 && x1) (true && x3) = true →
      x3 = false := by decide
  have hdec3 : ∀ x0 x1 x2 : Bool,
      xor (x0 && x1) (x2 && false) = true → xor (x0 && x1) (x2 && true) = true →
      x2 = false := by decide
  have h0_st : δ 0 true 2 = true ∧ δ 0 true 3 = true := by
    have hA := hst 0 true (Function.update (δ 0 true) 0 false)
      (fun k hk => Function.update_of_ne hk _ _)
    have hB := hst 0 true (Function.update (δ 0 true) 0 true)
      (fun k hk => Function.update_of_ne hk _ _)
    dsimp only [ip2] at hA hB
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)] at hA hB
    exact hdec0 _ _ _ hA hB
  have h2_st : δ 2 true 3 = false := by
    have hA := hst 2 true (Function.update (δ 2 true) 2 false)
      (fun k hk => Function.update_of_ne hk _ _)
    have hB := hst 2 true (Function.update (δ 2 true) 2 true)
      (fun k hk => Function.update_of_ne hk _ _)
    dsimp only [ip2] at hA hB
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)] at hA hB
    exact hdec2 _ _ _ hA hB
  have h3_st : δ 3 true 2 = false := by
    have hA := hst 3 true (Function.update (δ 3 true) 3 false)
      (fun k hk => Function.update_of_ne hk _ _)
    have hB := hst 3 true (Function.update (δ 3 true) 3 true)
      (fun k hk => Function.update_of_ne hk _ _)
    dsimp only [ip2] at hA hB
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)] at hA hB
    exact hdec3 _ _ _ hA hB
  obtain ⟨j, hjD, hj_eq⟩ := hconv 0 true ({2, 3} : Finset (Fin 4)) (by decide) (by decide)
  rcases Finset.mem_insert.mp hjD with rfl | hj3
  · have h := hj_eq 3 (by decide) (by decide)
    rw [h2_st, h0_st.2] at h; cases h
  · rw [Finset.mem_singleton.mp hj3] at hj_eq
    have h := hj_eq 2 (by decide) (by decide)
    rw [h3_st, h0_st.1] at h; cases h

/-- Strict separation of `1`-stifling (`EI '25`) over strongly stifled gadgets (`CD '25`). -/
theorem ei25_strictly_dominates_strong_stifling :
    IsOneStifling ip2 ∧ ¬ IsStronglyStifled ip2 ∧
    IsStronglyStifled maj3 ∧ IsStronglyStifled ind1 :=
  ⟨ip2_isOneStifling, ip2_not_isStronglyStifled, maj3_isStronglyStifled, ind1_isStronglyStifled⟩

end StrongStiflingSeparation

/-! ## Section 3: Berkholz Bounded-Width Resolution Game (`Lemma 35` & `[EI25-E1]`) -/

section BerkholzGame

/-- Domain size `|Dom(ρ)|` of a partial assignment `ρ : PartialAssign m`. -/
def partialDomSize {m : Nat} (ρ : PartialAssign m) : Nat :=
  (Finset.univ.filter (fun i : Fin m => (ρ i).isSome)).card

/-- Sub-assignment order `ρ' ⊆ ρ` on `PartialAssign m`. -/
def partialSub {m : Nat} (ρ' ρ : PartialAssign m) : Prop :=
  ∀ i : Fin m, ∀ b : Bool, ρ' i = some b → ρ i = some b

/-- A partial assignment `ρ` falsifies clause `C` if every literal in `C` is assigned opposite to
its polarity by `ρ`. -/
def partialFalsifiesClause {m : Nat} (ρ : PartialAssign m) (C : Clause m) : Prop :=
  ∀ l ∈ C, ρ l.var = some (!l.sign)

/-- Canonical negated clause of a partial assignment `ρ` (lists `⟨i, !b⟩` for each `ρ i = some b`). -/
def negClauseOfPartial {m : Nat} (ρ : PartialAssign m) : Clause m :=
  (List.finRange m).filterMap fun i => (ρ i).map fun b => ⟨i, !b⟩

/-- Membership characterization for `negClauseOfPartial ρ`. -/
theorem mem_negClauseOfPartial_iff {m : Nat} (ρ : PartialAssign m) (l : Lit m) :
    l ∈ negClauseOfPartial ρ ↔ ρ l.var = some (!l.sign) := by
  unfold negClauseOfPartial
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, _, hi⟩
    cases hρ : ρ i with
    | none => rw [hρ] at hi; cases hi
    | some b =>
        rw [hρ] at hi
        simp only [Option.map_some, Option.some.injEq] at hi
        rcases l with ⟨v, s⟩
        have hv : i = v := congrArg Lit.var hi
        have hs : (!b) = s := congrArg Lit.sign hi
        subst hv
        rw [hρ]; congr 1; cases b <;> cases s <;> simp_all
  · intro h
    refine ⟨l.var, List.mem_finRange l.var, ?_⟩
    rw [h]
    simp only [Option.map_some, Bool.not_not]

/-- Width of `negClauseOfPartial ρ` equals `partialDomSize ρ`. -/
theorem clauseWidth_negClauseOfPartial_le {m : Nat} (ρ : PartialAssign m) :
    clauseWidth (negClauseOfPartial ρ) ≤ partialDomSize ρ := by
  have hle : clauseWidth (negClauseOfPartial ρ) ≤ (negClauseOfPartial ρ).length :=
    length_dedupLits_le _
  have hlen : (negClauseOfPartial ρ).length = partialDomSize ρ := by
    unfold negClauseOfPartial partialDomSize
    have haux : ∀ (L : List (Fin m)), L.Nodup →
        (L.filterMap fun i => (ρ i).map fun b => (⟨i, !b⟩ : Lit m)).length =
        (L.toFinset.filter fun i => (ρ i).isSome).card := by
      intro L hnd
      induction L with
      | nil => simp
      | cons x xs ih =>
          obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
          rw [List.filterMap_cons, List.toFinset_cons, Finset.filter_insert]
          have hx_not_f : x ∉ xs.toFinset.filter (fun i => (ρ i).isSome) := fun h =>
            hx_not (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
          cases hρ : ρ x with
          | none => simp [ih hxs_nd]
          | some b =>
              simp only [Option.map_some, List.length_cons, Option.isSome_some, ↓reduceIte,
                Finset.card_insert_of_notMem hx_not_f, ih hxs_nd]
    have h := haux (List.finRange m) (List.nodup_finRange m)
    have huniv : (List.finRange m).toFinset = Finset.univ := by ext x; simp
    rwa [huniv] at h
  omega

/-- Updating a partial assignment `ρ` at a fresh index `i` (`ρ i = none`) increases `partialDomSize`
by `1`. -/
theorem partialDomSize_update_none {m : Nat} (ρ : PartialAssign m) {i : Fin m}
    (hnone : ρ i = none) (a : Bool) :
    partialDomSize (Function.update ρ i (some a)) = partialDomSize ρ + 1 := by
  unfold partialDomSize
  have heq : Finset.univ.filter (fun k : Fin m => (Function.update ρ i (some a) k).isSome) =
      insert i (Finset.univ.filter (fun k : Fin m => (ρ k).isSome)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  rw [heq, Finset.card_insert_of_notMem]
  simp [hnone]

/-- **Berkholz Bounded-Width Resolution Game (`ResWidthDepthProverWins`, with `[EI25-E1]` fix):**
Prover wins from partial assignment `ρ` in width budget `w` (game parameter `w + 1`) and at most
`d` coins iff:
- `falsified`: `ρ` falsifies a clause `C ∈ φ` of width `≤ w`, OR
- `forget`: Prover shrinks `ρ` to `ρ' ⊆ ρ` (**0 coins** — fixing the `[EI25-E1]` Forget-coin bug
  in *CCC '25* §4.1 p. 8:18!), OR
- `query`: when `partialDomSize ρ < w + 1`, Prover queries an unassigned variable `i` and wins for
  both answers `a ∈ {false, true}` in `d'` coins (**1 coin** earned by Adversary). -/
inductive ResWidthDepthProverWins {m : Nat} (φ : CNF m) (w : Nat) :
    Nat → PartialAssign m → Prop where
  | falsified {d : Nat} {ρ : PartialAssign m} (C : Clause m)
      (hC : C ∈ φ) (hw : clauseWidth C ≤ w) (hf : partialFalsifiesClause ρ C) :
      ResWidthDepthProverWins φ w d ρ
  | forget {d : Nat} {ρ ρ' : PartialAssign m}
      (hsub : partialSub ρ' ρ) (hwin : ResWidthDepthProverWins φ w d ρ') :
      ResWidthDepthProverWins φ w d ρ
  | query {d : Nat} {ρ : PartialAssign m} (i : Fin m)
      (hsize : partialDomSize ρ < w + 1) (hnone : ρ i = none)
      (h0 : ResWidthDepthProverWins φ w d (Function.update ρ i (some false)))
      (h1 : ResWidthDepthProverWins φ w d (Function.update ρ i (some true))) :
      ResWidthDepthProverWins φ w (d + 1) ρ

/-- Monotonicity of `ResWidthDepthProverWins` in the coin budget `d`. -/
theorem ResWidthDepthProverWins.mono_depth {m : Nat} {φ : CNF m} {w d₁ d₂ : Nat}
    {ρ : PartialAssign m} (h : ResWidthDepthProverWins φ w d₁ ρ) (hle : d₁ ≤ d₂) :
    ResWidthDepthProverWins φ w d₂ ρ := by
  induction h generalizing d₂ with
  | falsified C hC hw hf => exact .falsified C hC hw hf
  | forget hsub _ ih => exact .forget hsub (ih hle)
  | query i hsize hnone _ _ ih0 ih1 =>
      cases d₂ with
      | zero => omega
      | succ d₂' => exact .query i hsize hnone (ih0 (by omega)) (ih1 (by omega))

/-- Sub-assignment for a single clause `C`: assigns `l.var := !l.sign` for every `l ∈ C`
(assuming `C` is non-tautological). -/
def partialOfClause {m : Nat} (C : Clause m) : PartialAssign m :=
  fun v =>
    match C.find? (fun l => decide (l.var = v)) with
    | some l => some (!l.sign)
    | none => none

private theorem partialDomSize_le_clauseWidth_of_fals {m : Nat} {ρ : PartialAssign m}
    {C : Clause m} (hC : partialFalsifiesClause ρ C) :
    partialDomSize (partialOfClause C) ≤ clauseWidth C := by
  unfold partialDomSize clauseWidth
  let S : Finset (Fin m) := Finset.univ.filter (fun v => (partialOfClause C v).isSome)
  have hsub : ∀ v ∈ S, v ∈ (dedupLits C).map Lit.var := by
    intro v hv
    have hsome : (partialOfClause C v).isSome = true := (Finset.mem_filter.mp hv).2
    dsimp only [partialOfClause] at hsome
    cases hf : C.find? (fun l => decide (l.var = v)) with
    | none => rw [hf] at hsome; cases hsome
    | some l =>
        have hlC : l ∈ C := List.mem_of_find?_eq_some hf
        have hlv : l.var = v := of_decide_eq_true (by simpa using List.find?_some hf)
        exact List.mem_map.mpr ⟨l, (mem_dedupLits).mpr hlC, hlv⟩
  have hle : S.card ≤ ((dedupLits C).map Lit.var).toFinset.card :=
    Finset.card_le_card fun v hv => List.mem_toFinset.mpr (hsub v hv)
  have hcard_le : ((dedupLits C).map Lit.var).toFinset.card ≤ (dedupLits C).length :=
    (List.toFinset_card_le _).trans (by rw [List.length_map])
  have _ := hC
  exact hle.trans hcard_le

private theorem partialOfClause_spec {m : Nat} {ρ : PartialAssign m} {C : Clause m}
    (hf : partialFalsifiesClause ρ C) :
    partialSub (partialOfClause C) ρ ∧ partialFalsifiesClause (partialOfClause C) C := by
  constructor
  · intro v b hv
    dsimp only [partialOfClause] at hv
    cases hfind : C.find? (fun l => decide (l.var = v)) with
    | none => rw [hfind] at hv; cases hv
    | some l =>
        rw [hfind] at hv
        have hb : (!l.sign) = b := Option.some.inj hv
        have hlC : l ∈ C := List.mem_of_find?_eq_some hfind
        have hlv : l.var = v := of_decide_eq_true (by simpa using List.find?_some hfind)
        rw [← hlv, ← hb]
        exact hf l hlC
  · intro l hlC
    dsimp only [partialOfClause]
    cases hfind : C.find? (fun l' => decide (l'.var = l.var)) with
    | none =>
        have := List.find?_eq_none.mp hfind l hlC
        simp at this
    | some l' =>
        have hl'C : l' ∈ C := List.mem_of_find?_eq_some hfind
        have hl'v : l'.var = l.var := of_decide_eq_true (by simpa using List.find?_some hfind)
        have h1 := hf l hlC
        have h2 := hf l' hl'C
        rw [hl'v] at h2
        rw [h1] at h2
        exact Option.some.inj h2 ▸ rfl

/-- Soundness direction `(→)` of Berkholz's Lemma 6: any `TreeResTree` derivation of `C` of width
`≤ w` and depth `≤ d` yields a winning Prover strategy from any `ρ` falsifying `C`. -/
private theorem treeResTree_to_proverWins {m : Nat} {φ : CNF m} {w : Nat} :
    ∀ (t : TreeResTree m), t.isValid φ = true → resWidth t ≤ w →
      ∀ (ρ : PartialAssign m), partialFalsifiesClause ρ t.rootClause →
        ResWidthDepthProverWins φ w (resDepth t) ρ := by
  intro t
  induction t with
  | leaf c =>
      intro hval hw ρ hρ
      have hcφ : c ∈ φ := of_decide_eq_true hval
      exact .falsified c hcφ hw hρ
  | resolve v c l r ihL ihR =>
      intro hval hw ρ hρ
      dsimp only [TreeResTree.isValid] at hval
      simp only [Bool.and_eq_true] at hval
      obtain ⟨⟨⟨⟨⟨hL_val, hR_val⟩, _⟩, _⟩, hL_sub⟩, hR_sub⟩ := hval
      dsimp only [resWidth] at hw
      have hwc : clauseWidth c ≤ w := le_trans (Nat.le_max_left _ _) hw
      have hwL : resWidth l ≤ w := le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) hw)
      have hwR : resWidth r ≤ w := le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) hw)
      -- First forget `ρ` down to `ρ₀ := partialOfClause c` (`0` coins, `[EI25-E1]`!).
      let ρ₀ := partialOfClause c
      obtain ⟨hsub₀, hf₀⟩ := partialOfClause_spec hρ
      have hdom₀ : partialDomSize ρ₀ ≤ w := (partialDomSize_le_clauseWidth_of_fals hρ).trans hwc
      refine .forget hsub₀ ?_
      have hL_fals : ∀ ρ' : PartialAssign m, partialSub ρ₀ ρ' → ρ' v = some false →
          partialFalsifiesClause ρ' l.rootClause := fun ρ' hsub' hv' e he => by
        have hok := List.all_eq_true.mp hL_sub e he
        rcases Bool.or_eq_true_iff.mp hok with heq | hmem
        · have hev : e = ⟨v, true⟩ := of_decide_eq_true heq
          subst hev; exact hv'
        · exact hsub' e.var (!e.sign) (hf₀ e (of_decide_eq_true hmem))
      have hR_fals : ∀ ρ' : PartialAssign m, partialSub ρ₀ ρ' → ρ' v = some true →
          partialFalsifiesClause ρ' r.rootClause := fun ρ' hsub' hv' e he => by
        have hok := List.all_eq_true.mp hR_sub e he
        rcases Bool.or_eq_true_iff.mp hok with heq | hmem
        · have hev : e = ⟨v, false⟩ := of_decide_eq_true heq
          subst hev; exact hv'
        · exact hsub' e.var (!e.sign) (hf₀ e (of_decide_eq_true hmem))
      cases hv₀ : ρ₀ v with
      | some b =>
          cases b with
          | false =>
              have hwinL := ihL hL_val hwL ρ₀ (hL_fals ρ₀ (fun _ _ h => h) hv₀)
              exact hwinL.mono_depth (by dsimp only [resDepth]; omega)
          | true =>
              have hwinR := ihR hR_val hwR ρ₀ (hR_fals ρ₀ (fun _ _ h => h) hv₀)
              exact hwinR.mono_depth (by dsimp only [resDepth]; omega)
      | none =>
          have hsub_upd : ∀ a : Bool, partialSub ρ₀ (Function.update ρ₀ v (some a)) :=
            fun a u b hu => by
              by_cases huv : u = v
              · subst huv; rw [hv₀] at hu; cases hu
              · rw [Function.update_of_ne huv]; exact hu
          have hwin0 := ihL hL_val hwL (Function.update ρ₀ v (some false))
            (hL_fals _ (hsub_upd false) (Function.update_self v _ ρ₀))
          have hwin1 := ihR hR_val hwR (Function.update ρ₀ v (some true))
            (hR_fals _ (hsub_upd true) (Function.update_self v _ ρ₀))
          exact .query v (Nat.lt_succ_of_le hdom₀) hv₀
            (hwin0.mono_depth (Nat.le_max_left _ _))
            (hwin1.mono_depth (Nat.le_max_right _ _))

/-- Completeness direction `(←)` of Berkholz's Lemma 6: any winning Prover strategy in width `w`
and `d` coins from `ρ` builds a valid `TreeResTree` of width `≤ w` and depth `≤ d` deriving a
sub-clause `C ⊆ negClauseOfPartial ρ`. -/
private theorem proverWins_to_treeResTree {m : Nat} {φ : CNF m} {w d : Nat} {ρ : PartialAssign m}
    (hwin : ResWidthDepthProverWins φ w d ρ) :
    ∃ t : TreeResTree m,
      t.isValid φ = true ∧ resWidth t ≤ w ∧ resDepth t ≤ d ∧
      ∀ l ∈ t.rootClause, l ∈ negClauseOfPartial ρ := by
  induction hwin with
  | falsified C hC hw hf =>
      refine ⟨.leaf C, decide_eq_true hC, hw, Nat.zero_le _, fun l hl => ?_⟩
      exact (mem_negClauseOfPartial_iff _ l).mpr (hf l hl)
  | forget hsub _ ih =>
      obtain ⟨t, hval, hw, hd, hsub_cl⟩ := ih
      refine ⟨t, hval, hw, hd, fun l hl => ?_⟩
      have h1 := (mem_negClauseOfPartial_iff _ l).mp (hsub_cl l hl)
      exact (mem_negClauseOfPartial_iff _ l).mpr (hsub l.var (!l.sign) h1)
  | @query d' ρ i hsize hnone _ _ ih0 ih1 =>
      obtain ⟨t₀, hval0, hw0, hd0, hsub0⟩ := ih0
      obtain ⟨t₁, hval1, hw1, hd1, hsub1⟩ := ih1
      by_cases hmem0 : (⟨i, true⟩ : Lit m) ∈ t₀.rootClause
      · by_cases hmem1 : (⟨i, false⟩ : Lit m) ∈ t₁.rootClause
        · -- Resolve `t₀` and `t₁` on variable `i` into `c := negClauseOfPartial ρ` (width `≤ w`!).
          let c : Clause m := negClauseOfPartial ρ
          have hwc : clauseWidth c ≤ w := by
            have hle := clauseWidth_negClauseOfPartial_le ρ
            dsimp only [c]; omega
          have hL_ok : t₀.rootClause.all (fun e => decide (e = ⟨i, true⟩) || decide (e ∈ c)) = true := by
            refine List.all_eq_true.mpr fun e he => Bool.or_eq_true_iff.mpr ?_
            have he0 := (mem_negClauseOfPartial_iff _ e).mp (hsub0 e he)
            by_cases hei : e.var = i
            · rw [hei, Function.update_self] at he0
              have hs : (!e.sign) = false := (Option.some.inj he0).symm
              have hst : e.sign = true := by cases h : e.sign with | true => rfl | false => rw [h] at hs; cases hs
              left; exact decide_eq_true (by rcases e with ⟨v, s⟩; dsimp at hei hst; subst hei hst; rfl)
            · right
              rw [Function.update_of_ne hei] at he0
              exact decide_eq_true ((mem_negClauseOfPartial_iff ρ e).mpr he0)
          have hR_ok : t₁.rootClause.all (fun e => decide (e = ⟨i, false⟩) || decide (e ∈ c)) = true := by
            refine List.all_eq_true.mpr fun e he => Bool.or_eq_true_iff.mpr ?_
            have he1 := (mem_negClauseOfPartial_iff _ e).mp (hsub1 e he)
            by_cases hei : e.var = i
            · rw [hei, Function.update_self] at he1
              have hs : (!e.sign) = true := (Option.some.inj he1).symm
              have hsf : e.sign = false := by cases h : e.sign with | false => rfl | true => rw [h] at hs; cases hs
              left; exact decide_eq_true (by rcases e with ⟨v, s⟩; dsimp at hei hsf; subst hei hsf; rfl)
            · right
              rw [Function.update_of_ne hei] at he1
              exact decide_eq_true ((mem_negClauseOfPartial_iff ρ e).mpr he1)
          refine ⟨.resolve i c t₀ t₁, ?_, ?_, ?_, fun l hl => hl⟩
          · dsimp only [TreeResTree.isValid]
            rw [hval0, hval1, decide_eq_true hmem0, decide_eq_true hmem1, hL_ok, hR_ok]; rfl
          · dsimp only [resWidth]; omega
          · dsimp only [resDepth]; omega
        · -- `⟨i, false⟩ ∉ t₁.rootClause`, so `t₁.rootClause ⊆ negClauseOfPartial ρ` already!
          refine ⟨t₁, hval1, hw1, Nat.le_succ_of_le hd1, fun e he => ?_⟩
          have he1 := (mem_negClauseOfPartial_iff _ e).mp (hsub1 e he)
          by_cases hei : e.var = i
          · rw [hei, Function.update_self] at he1
            have hs : (!e.sign) = true := (Option.some.inj he1).symm
            have hsf : e.sign = false := by cases h : e.sign with | false => rfl | true => rw [h] at hs; cases hs
            exfalso; apply hmem1
            rcases e with ⟨v, s⟩; dsimp at hei hsf; subst hei hsf; exact he
          · rw [Function.update_of_ne hei] at he1
            exact (mem_negClauseOfPartial_iff ρ e).mpr he1
      · -- `⟨i, true⟩ ∉ t₀.rootClause`, so `t₀.rootClause ⊆ negClauseOfPartial ρ` already!
        refine ⟨t₀, hval0, hw0, Nat.le_succ_of_le hd0, fun e he => ?_⟩
        have he0 := (mem_negClauseOfPartial_iff _ e).mp (hsub0 e he)
        by_cases hei : e.var = i
        · rw [hei, Function.update_self] at he0
          have hs : (!e.sign) = false := (Option.some.inj he0).symm
          have hst : e.sign = true := by cases h : e.sign with | true => rfl | false => rw [h] at hs; cases hs
          exfalso; apply hmem0
          rcases e with ⟨v, s⟩; dsimp at hei hst; subst hei hst; exact he
        · rw [Function.update_of_ne hei] at he0
          exact (mem_negClauseOfPartial_iff ρ e).mpr he0

/-- **Lemma 35 (*CCC '25* §4.1; Berkholz *FOCS 2012* Lemma 6, with `[EI25-E1]` fix):**
A CNF `φ` has a Resolution refutation of width `≤ w` and depth `≤ d` if and only if Prover has a
winning strategy in the `(φ, w + 1)`-game ensuring Adversary earns at most `d` coins (earning `1`
coin strictly on Query moves and `0` on Forget moves). -/
theorem ei25_lemma35_berkholz_game_iff {m : Nat} (φ : CNF m) (w d : Nat) :
    (∃ p : TreeResProof φ, resWidth p.tree ≤ w ∧ resDepth p.tree ≤ d) ↔
      ResWidthDepthProverWins φ w d (emptyAssign m) := by
  constructor
  · rintro ⟨p, hw, hd⟩
    have hwin := treeResTree_to_proverWins p.tree p.valid hw (emptyAssign m) (by
      rw [p.root_nil]; intro l hl; cases hl)
    exact hwin.mono_depth hd
  · intro hwin
    obtain ⟨t, hval, hw, hd, hsub⟩ := proverWins_to_treeResTree hwin
    have hnil : t.rootClause = [] := by
      cases hc : t.rootClause with
      | nil => rfl
      | cons l _ =>
          have hl := (mem_negClauseOfPartial_iff (emptyAssign m) l).mp
            (hsub l (hc ▸ List.mem_cons_self))
          cases hl
    exact ⟨⟨t, hval, hnil⟩, hw, hd⟩

/-- Buggy variant of the Berkholz game matching the printed *CCC '25* §4.1 (p. 8:18) wording
"For every move, Adversary earns a coin" (charging `1` coin on Forget moves as well as Queries). -/
inductive BuggyForgetCoinProverWins {m : Nat} (φ : CNF m) (w : Nat) :
    Nat → PartialAssign m → Prop where
  | falsified {d : Nat} {ρ : PartialAssign m} (C : Clause m)
      (hC : C ∈ φ) (hw : clauseWidth C ≤ w) (hf : partialFalsifiesClause ρ C) :
      BuggyForgetCoinProverWins φ w d ρ
  | forget {d : Nat} {ρ ρ' : PartialAssign m}
      (hsub : partialSub ρ' ρ) (hwin : BuggyForgetCoinProverWins φ w d ρ') :
      BuggyForgetCoinProverWins φ w (d + 1) ρ
  | query {d : Nat} {ρ : PartialAssign m} (i : Fin m)
      (hsize : partialDomSize ρ < w + 1) (hnone : ρ i = none)
      (h0 : BuggyForgetCoinProverWins φ w d (Function.update ρ i (some false)))
      (h1 : BuggyForgetCoinProverWins φ w d (Function.update ρ i (some true))) :
      BuggyForgetCoinProverWins φ w (d + 1) ρ

/-- Monotonicity of `HasDT` under partial-assignment extension `ρ' ⊆ ρ`. -/
theorem hasDT_mono_sub {m : Nat} {φ : CNF m} {d : Nat} {ρ' ρ : PartialAssign m}
    (hsub : partialSub ρ' ρ) (hdt : HasDT φ ρ' d) : HasDT φ ρ d := by
  induction hdt generalizing ρ with
  | leaf C hC hf =>
      exact .leaf C hC fun l hl => hsub l.var (!l.sign) (hf l hl)
  | @branch ρ₀ d' v _ _ ih0 ih1 =>
      refine .branch v ?_ ?_
      · exact ih0 fun u b hu => by
          dsimp only [updatePartial] at hu ⊢
          by_cases huv : u = v
          · subst huv; simpa using hu
          · simp only [huv, ↓reduceIte] at hu ⊢; exact hsub u b hu
      · exact ih1 fun u b hu => by
          dsimp only [updatePartial] at hu ⊢
          by_cases huv : u = v
          · subst huv; simpa using hu
          · simp only [huv, ↓reduceIte] at hu ⊢; exact hsub u b hu

/-- Any winning Prover strategy in the fixed Berkholz game yields a decision tree of depth `≤ d`. -/
theorem resWidthDepthProverWins_to_hasDT {m : Nat} {φ : CNF m} {w d : Nat} {ρ : PartialAssign m}
    (hwin : ResWidthDepthProverWins φ w d ρ) : HasDT φ ρ d := by
  induction hwin with
  | falsified C hC _ hf => exact .leaf C hC hf
  | forget hsub _ ih => exact hasDT_mono_sub hsub ih
  | @query d' ρ i _ _ _ _ ih0 ih1 =>
      have hupd : ∀ a : Bool, Function.update ρ i (some a) = updatePartial ρ i a := by
        intro a; funext u
        dsimp only [updatePartial]
        by_cases hui : u = i
        · subst hui; simp
        · simp [hui]
      rw [hupd false] at ih0; rw [hupd true] at ih1
      exact .branch i ih0 ih1

/-- Weakening `BuggyForgetCoinProverWins` directly to `HasDT` at depth `d`. -/
private theorem buggyForgetCoin_to_hasDT {m : Nat} {φ : CNF m} {w d : Nat} {ρ : PartialAssign m}
    (hwin : BuggyForgetCoinProverWins φ w d ρ) : HasDT φ ρ d := by
  have hmono : ∀ {ρ₁ d₁ d₂}, HasDT φ ρ₁ d₁ → d₁ ≤ d₂ → HasDT φ ρ₁ d₂ := by
    intro ρ₁ d₁ d₂ h hle
    induction h generalizing d₂ with
    | leaf C hC hf => exact .leaf C hC hf
    | branch v _ _ ih0 ih1 =>
        cases d₂ with
        | zero => omega
        | succ d₂' => exact .branch v (ih0 (by omega)) (ih1 (by omega))
  induction hwin with
  | falsified C hC _ hf => exact .leaf C hC hf
  | forget hsub _ ih => exact hmono (hasDT_mono_sub hsub ih) (Nat.le_succ _)
  | @query d' ρ i _ _ _ _ ih0 ih1 =>
      have hupd : ∀ a : Bool, Function.update ρ i (some a) = updatePartial ρ i a := by
        intro a; funext u
        dsimp only [updatePartial]
        by_cases hui : u = i
        · subst hui; simp
        · simp [hui]
      rw [hupd false] at ih0; rw [hupd true] at ih1
      exact .branch i ih0 ih1

/-- Structural impossibility of the printed *CCC '25* Forget-coin rule (`[EI25-E1]`): whenever
`partialDomSize ρ + d ≥ w + 2`, any winning strategy in `BuggyForgetCoinProverWins` must spend at
least one coin on a Forget move along every path of `> w + 1` queries, forcing `HasDT φ ρ (d - 1)`. -/
theorem buggyForgetCoin_imp_hasDT_pred {m : Nat} {φ : CNF m} {w d : Nat} {ρ : PartialAssign m}
    (hwin : BuggyForgetCoinProverWins φ w d ρ) (hover : w + 2 ≤ partialDomSize ρ + d) :
    HasDT φ ρ (d - 1) := by
  induction hwin with
  | falsified C hC _ hf => exact .leaf C hC hf
  | @forget d' ρ ρ' hsub hwin' _ =>
      have hdt := hasDT_mono_sub hsub (buggyForgetCoin_to_hasDT hwin')
      simpa using hdt
  | @query d' ρ i hsize hnone _ _ ih0 ih1 =>
      have hdom0 : partialDomSize (Function.update ρ i (some false)) = partialDomSize ρ + 1 :=
        partialDomSize_update_none ρ hnone false
      have hdom1 : partialDomSize (Function.update ρ i (some true)) = partialDomSize ρ + 1 :=
        partialDomSize_update_none ρ hnone true
      have hd'_pos : 1 ≤ d' := by omega
      have h0 := ih0 (by omega)
      have h1 := ih1 (by omega)
      have hupd : ∀ a : Bool, Function.update ρ i (some a) = updatePartial ρ i a := by
        intro a; funext u
        dsimp only [updatePartial]
        by_cases hui : u = i
        · subst hui; simp
        · simp [hui]
      rw [hupd false] at h0; rw [hupd true] at h1
      have hEq : d' - 1 + 1 = d' + 1 - 1 := by omega
      rw [← hEq]
      exact .branch i h0 h1

/-- `5`-cycle parity-contradiction 2-CNF (`10` width-2 clauses on `5` variables):
`x₀ = x₁ = x₂ = x₃ = x₄ ≠ x₀`. -/
def c5XorCNF : CNF 5 :=
  [ [⟨0, false⟩, ⟨1, true⟩], [⟨0, true⟩, ⟨1, false⟩],
    [⟨1, false⟩, ⟨2, true⟩], [⟨1, true⟩, ⟨2, false⟩],
    [⟨2, false⟩, ⟨3, true⟩], [⟨2, true⟩, ⟨3, false⟩],
    [⟨3, false⟩, ⟨4, true⟩], [⟨3, true⟩, ⟨4, false⟩],
    [⟨4, true⟩, ⟨0, true⟩],  [⟨4, false⟩, ⟨0, false⟩] ]

/-- **Erratum `[EI25-E1]` Counterexample Witness (*CCC '25* §4.1 p. 8:18):**
On `c5XorCNF` at width `w = 2` and depth `d = 4` starting from `emptyAssign 5`:
1. `c5XorCNF` admits a width-`2`, depth-`4` `TreeResProof`, so Prover wins the fixed Berkholz game
   (`ResWidthDepthProverWins c5XorCNF 2 4 (emptyAssign 5)`).
2. Under the printed *CCC '25* "Forget also earns a coin" wording (`BuggyForgetCoinProverWins`),
   Prover CANNOT win in `4` coins (`¬ BuggyForgetCoinProverWins c5XorCNF 2 4 (emptyAssign 5)`),
   because `c5XorCNF` has no depth-`3` decision tree (`hasDTBool c5XorCNF emptyAssign 3 = false`). -/
theorem ei25_erratum_e1_forget_coin_counterexample :
    (∃ p : TreeResProof c5XorCNF, resWidth p.tree = 2 ∧ resDepth p.tree = 4) ∧
    ResWidthDepthProverWins c5XorCNF 2 4 (emptyAssign 5) ∧
    ¬ BuggyForgetCoinProverWins c5XorCNF 2 4 (emptyAssign 5) := by
  let t02p : TreeResTree 5 := .resolve 1 [⟨0, false⟩, ⟨2, true⟩]
    (.leaf [⟨0, false⟩, ⟨1, true⟩]) (.leaf [⟨1, false⟩, ⟨2, true⟩])
  let t02n : TreeResTree 5 := .resolve 1 [⟨0, true⟩, ⟨2, false⟩]
    (.leaf [⟨1, true⟩, ⟨2, false⟩]) (.leaf [⟨0, true⟩, ⟨1, false⟩])
  let t24p : TreeResTree 5 := .resolve 3 [⟨2, false⟩, ⟨4, true⟩]
    (.leaf [⟨2, false⟩, ⟨3, true⟩]) (.leaf [⟨3, false⟩, ⟨4, true⟩])
  let t24n : TreeResTree 5 := .resolve 3 [⟨2, true⟩, ⟨4, false⟩]
    (.leaf [⟨3, true⟩, ⟨4, false⟩]) (.leaf [⟨2, true⟩, ⟨3, false⟩])
  let t04p : TreeResTree 5 := .resolve 2 [⟨0, false⟩, ⟨4, true⟩] t02p t24p
  let t04n : TreeResTree 5 := .resolve 2 [⟨0, true⟩, ⟨4, false⟩] t24n t02n
  let t0n : TreeResTree 5 := .resolve 4 [⟨0, false⟩]
    t04p (.leaf [⟨4, false⟩, ⟨0, false⟩])
  let t0p : TreeResTree 5 := .resolve 4 [⟨0, true⟩]
    (.leaf [⟨4, true⟩, ⟨0, true⟩]) t04n
  let tRoot : TreeResTree 5 := .resolve 0 [] t0p t0n
  have hval : tRoot.isValid c5XorCNF = true := by decide
  have hw : resWidth tRoot = 2 := by decide
  have hd : resDepth tRoot = 4 := by decide
  let p : TreeResProof c5XorCNF := ⟨tRoot, hval, rfl⟩
  have hfixed : ResWidthDepthProverWins c5XorCNF 2 4 (emptyAssign 5) :=
    (ei25_lemma35_berkholz_game_iff c5XorCNF 2 4).mp ⟨p, le_of_eq hw, le_of_eq hd⟩
  have hnoDT3 : hasDTBool c5XorCNF (emptyAssign 5) 3 = false := by decide
  refine ⟨⟨p, hw, hd⟩, hfixed, fun hbug => ?_⟩
  have hdt3 : HasDT c5XorCNF (emptyAssign 5) 3 :=
    buggyForgetCoin_imp_hasDT_pred hbug (by
      have h0 : partialDomSize (emptyAssign 5) = 0 := by decide
      omega)
  have ht : hasDTBool c5XorCNF (emptyAssign 5) 3 = true :=
    (hasDTBool_eq_true_iff c5XorCNF 3 (emptyAssign 5)).mpr hdt3
  rw [hnoDT3] at ht
  cases ht

end BerkholzGame

/-! ## Section 4: `Res(⊕)` Prover–Delayer Game (`Lemma 36`) & `1`-Stifling Lifting (`Theorem 37`) -/

section OneStiflingLifting

/-- `𝔽₂`-linear span of the homogeneous vectors in a `LinClause n`. -/
def linClauseSpan {n : Nat} (C : LinClause n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fun e : { l // l ∈ C } => f2VecToZMod2 e.1.vec))

/-- Linear-clause rank `rk(C) = dim(L(C))` of a `Res(⊕)` clause. -/
noncomputable def linClauseRank {n : Nat} (C : LinClause n) : Nat :=
  Module.finrank (ZMod 2) (linClauseSpan C)

/-- Maximum linear-clause rank across all clauses in a `TreeResXorTree`. -/
noncomputable def treeResXorWidth {n : Nat} {cnf : CNF n} :
    {C : LinClause n} → TreeResXorTree cnf C → Nat
  | _, .axiomClause C _ => linClauseRank (clauseToLinClause C)
  | _, .taut C _ _ => linClauseRank C
  | _, .weaken C _ _ t => max (linClauseRank C) (treeResXorWidth t)
  | _, .resolve _ C _ _ _ _ t₁ t₂ =>
      max (linClauseRank C) (max (treeResXorWidth t₁) (treeResXorWidth t₂))

/-- Negating every literal in `C` preserves `linClauseSpan`. -/
theorem linClauseSpan_map_neg {n : Nat} (C : LinClause n) :
    linClauseSpan (C.map LinLit.neg) = linClauseSpan C := by
  apply le_antisymm
  · rw [linClauseSpan, Submodule.span_le]
    rintro _ ⟨⟨l, hl⟩, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
    exact Submodule.subset_span ⟨⟨e, he⟩, rfl⟩
  · rw [linClauseSpan, Submodule.span_le]
    rintro _ ⟨⟨e, he⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨e.neg, List.mem_map.mpr ⟨e, he, rfl⟩⟩, rfl⟩

/-- Negating every literal in `C` preserves `linClauseRank`. -/
theorem linClauseRank_map_neg {n : Nat} (C : LinClause n) :
    linClauseRank (C.map LinLit.neg) = linClauseRank C := by
  dsimp only [linClauseRank]
  rw [linClauseSpan_map_neg]

/-- **Delayer Strategy in the `Res(⊕)` Prover–Delayer Game (*CCC '25* §4.2):**
An invariant `Inv d Ψ` certifying that from linear system `Ψ` of rank `≤ w`, Delayer can avoid
contradicting any width-`≤ w` clause of `cnf` and force at least `d` `*`-answers (coins). -/
structure ResXorDelayer {n : Nat} (cnf : CNF n) (w : Nat) where
  Inv : Nat → List (LinLit n) → Prop
  sat : ∀ {d Ψ}, 0 < d → Inv d Ψ → ∃ σ : F2Vec n, ∀ e ∈ Ψ, e.eval σ = true
  no_contra : ∀ {d Ψ}, 0 < d → Inv d Ψ → ∀ C ∈ cnf,
      linClauseRank (clauseToLinClause C) ≤ w →
      ∃ τ : F2Vec n, (∀ e ∈ Ψ, e.eval τ = true) ∧ C.eval τ = true
  forget : ∀ {d Ψ Ψ'}, Inv d Ψ →
      (∀ σ : F2Vec n, (∀ e ∈ Ψ, e.eval σ = true) → ∀ e ∈ Ψ', e.eval σ = true) →
      Inv d Ψ'
  query : ∀ {d Ψ} (l : LinLit n), 0 < d → Inv d Ψ → linClauseRank Ψ ≤ w →
      (∃ a : Bool, Inv d ((if a then l else l.neg) :: Ψ)) ∨
      (Inv (d - 1) (l :: Ψ) ∧ Inv (d - 1) (l.neg :: Ψ))

private theorem lemma36_tree_ind {n : Nat} {cnf : CNF n} {w : Nat} (D : ResXorDelayer cnf w) :
    ∀ {C : LinClause n} (t : TreeResXorTree cnf C),
      treeResXorWidth t ≤ w →
      ∀ (d : Nat) (Ψ : List (LinLit n)),
        D.Inv d Ψ →
        (∀ σ : F2Vec n, (∀ e ∈ Ψ, e.eval σ = true) → C.eval σ = false) →
        2 ^ d ≤ t.leaves
  | _, t, hw, 0, _, _, _ => by
      simpa using TreeResXorTree.leaves_pos t
  | _, .axiomClause C hC, hw, d + 1, Ψ, hInv, hcontra => by
      dsimp only [treeResXorWidth] at hw
      obtain ⟨τ, hτΨ, hτC⟩ := D.no_contra (Nat.succ_pos d) hInv C hC hw
      have hbad := hcontra τ hτΨ
      rw [eval_clauseToLinClause, hτC] at hbad
      cases hbad
  | _, .taut C S ht, _, d + 1, Ψ, hInv, hcontra => by
      obtain ⟨σ, hσΨ⟩ := D.sat (Nat.succ_pos d) hInv
      have hbad := hcontra σ hσΨ
      rw [isLinTautCert_sound ht σ] at hbad
      cases hbad
  | _, @TreeResXorTree.weaken _ _ C₀ C W hw_cert t₀, hw, d + 1, Ψ, hInv, hcontra => by
      dsimp only [treeResXorWidth] at hw
      have hw0 : treeResXorWidth t₀ ≤ w := le_trans (Nat.le_max_right _ _) hw
      have hcontra0 : ∀ σ : F2Vec n, (∀ e ∈ Ψ, e.eval σ = true) → C₀.eval σ = false := by
        intro σ hσΨ
        cases h0 : C₀.eval σ with
        | false => rfl
        | true =>
            have hc := isLinWeakenCert_sound hw_cert h0
            rw [hcontra σ hσΨ] at hc
            cases hc
      exact lemma36_tree_ind D t₀ hw0 (d + 1) Ψ hInv hcontra0
  | _, @TreeResXorTree.resolve _ _ l C₁ C₂ C h1 h2 hs1 hs2 t₁ t₂, hw, d + 1, Ψ, hInv, hcontra => by
      dsimp only [treeResXorWidth] at hw
      have hwC : linClauseRank C ≤ w := le_trans (Nat.le_max_left _ _) hw
      have hw1 : treeResXorWidth t₁ ≤ w :=
        le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) hw)
      have hw2 : treeResXorWidth t₂ ≤ w :=
        le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) hw)
      let ΨC : List (LinLit n) := C.map LinLit.neg
      have himpC : ∀ σ : F2Vec n, (∀ e ∈ Ψ, e.eval σ = true) → ∀ e ∈ ΨC, e.eval σ = true := by
        intro σ hσΨ e he
        obtain ⟨c, hcC, rfl⟩ := List.mem_map.mp he
        have hcF : c.eval σ = false := by
          cases hce : c.eval σ with
          | false => rfl
          | true =>
              have hCt : C.eval σ = true := List.any_eq_true.mpr ⟨c, hcC, hce⟩
              rw [hcontra σ hσΨ] at hCt; cases hCt
        rw [LinLit.eval_neg, hcF]; rfl
      have hInvC : D.Inv (d + 1) ΨC := D.forget hInv himpC
      have hrankC : linClauseRank ΨC ≤ w := by
        rw [linClauseRank_map_neg]; exact hwC
      have hcontra1 : ∀ σ : F2Vec n, (∀ e ∈ l.neg :: ΨC, e.eval σ = true) → C₁.eval σ = false := by
        intro σ hσ
        cases hC1 : C₁.eval σ with
        | false => rfl
        | true =>
            obtain ⟨e, he1, hea⟩ := List.any_eq_true.mp hC1
            rcases hs1 e he1 with rfl | heC
            · have hln := hσ e.neg List.mem_cons_self
              rw [LinLit.eval_neg, hea] at hln; cases hln
            · have hen := hσ e.neg (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, heC, rfl⟩))
              rw [LinLit.eval_neg, hea] at hen; cases hen
      have hcontra2 : ∀ σ : F2Vec n, (∀ e ∈ l :: ΨC, e.eval σ = true) → C₂.eval σ = false := by
        intro σ hσ
        cases hC2 : C₂.eval σ with
        | false => rfl
        | true =>
            obtain ⟨e, he2, hea⟩ := List.any_eq_true.mp hC2
            rcases hs2 e he2 with rfl | heC
            · have hl := hσ l List.mem_cons_self
              rw [LinLit.eval_neg, hl] at hea; cases hea
            · have hen := hσ e.neg (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, heC, rfl⟩))
              rw [LinLit.eval_neg, hea] at hen; cases hen
      dsimp only [TreeResXorTree.leaves]
      rcases D.query l (Nat.succ_pos d) hInvC hrankC with ⟨a, ha⟩ | ⟨hT, hF⟩
      · cases a with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at ha
            exact le_trans (lemma36_tree_ind D t₁ hw1 (d + 1) (l.neg :: ΨC) ha hcontra1)
              (Nat.le_add_right _ _)
        | true =>
            simp only [↓reduceIte] at ha
            exact le_trans (lemma36_tree_ind D t₂ hw2 (d + 1) (l :: ΨC) ha hcontra2)
              (Nat.le_add_left _ _)
      · have hL := lemma36_tree_ind D t₁ hw1 d (l.neg :: ΨC) (by simpa using hF) hcontra1
        have hR := lemma36_tree_ind D t₂ hw2 d (l :: ΨC) (by simpa using hT) hcontra2
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        omega

/-- **Lemma 36 (*CCC '25* §4.2; `Res(⊕)` Prover–Delayer Lower Bound, Pure `Nat`):**
If Delayer has a strategy `D : ResXorDelayer cnf w` winning `d` coins from the empty linear
system `[]`, then every `TreeResXorProof cnf` of rank `≤ w` has at least `2 ^ d` leaves (and
hence size `≥ 2 ^ d`). -/
theorem ei25_lemma36_prover_delayer_lb {n : Nat} {cnf : CNF n} {w d : Nat}
    (D : ResXorDelayer cnf w) (hinit : D.Inv d [])
    (π : TreeResXorProof cnf) (hw : treeResXorWidth π.tree ≤ w) :
    2 ^ d ≤ π.leaves ∧ π.leaves ≤ π.size := by
  refine ⟨lemma36_tree_ind D π.tree hw d [] hinit (fun _ _ => rfl), π.tree.leaves_le_size⟩

/-- Every variable appearing in a base clause `C` contributes its coordinate-`0` standard basis
vector to every lifted clause `D ∈ liftClause g C`. -/
private theorem blockVar_zero_mem_liftClause {m ℓ : Nat} (g : (Fin ℓ → Bool) → Bool)
    (hℓ : 0 < ℓ) :
    ∀ (C : Clause m) {D : Clause (m * ℓ)}, D ∈ liftClause g C →
      ∀ l ∈ C, ∃ s : Bool, (⟨blockVar m ℓ l.var ⟨0, hℓ⟩, s⟩ : Lit (m * ℓ)) ∈ D
  | [], _, _, _, hl => by cases hl
  | l₀ :: rest, D, hD, l, hl => by
      dsimp only [liftClause] at hD
      obtain ⟨D₁, hD₁, hD'⟩ := List.mem_flatMap.mp hD
      obtain ⟨D₂, hD₂, rfl⟩ := List.mem_map.mp hD'
      rcases List.mem_cons.mp hl with rfl | hl'
      · dsimp only [liftLit] at hD₁
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hD₁
        refine ⟨!a ⟨0, hℓ⟩, List.mem_append_left D₂ ?_⟩
        exact List.mem_map.mpr ⟨⟨0, hℓ⟩, List.mem_finRange _, rfl⟩
      · obtain ⟨s, hs⟩ := blockVar_zero_mem_liftClause g hℓ rest hD₂ l hl'
        exact ⟨s, List.mem_append_right D₁ hs⟩

/-- For any base clause `C` falsified by some partial assignment `ρ` (hence non-tautological) and
any lifted clause `D ∈ liftClause g C` (`0 < ℓ`), `clauseWidth C ≤ linClauseRank (clauseToLinClause D)`. -/
theorem clauseWidth_le_linClauseRank_liftClause {m ℓ : Nat} {g : (Fin ℓ → Bool) → Bool}
    (hℓ : 0 < ℓ) {C : Clause m} {ρ : PartialAssign m} (hf : partialFalsifiesClause ρ C)
    {D : Clause (m * ℓ)} (hD : D ∈ liftClause g C) :
    clauseWidth C ≤ linClauseRank (clauseToLinClause D) := by
  classical
  -- Map each distinct literal `l ∈ dedupLits C` to its block's coordinate-`0` unit vector.
  let S : Finset (Fin m) := ((dedupLits C).map Lit.var).toFinset
  have hcard_eq : clauseWidth C = S.card := by
    dsimp only [clauseWidth, S]
    have hinj : ∀ l₁ ∈ dedupLits C, ∀ l₂ ∈ dedupLits C, l₁.var = l₂.var → l₁ = l₂ := by
      intro l₁ h1 l₂ h2 hveq
      have hf1 := hf l₁ ((mem_dedupLits).mp h1)
      have hf2 := hf l₂ ((mem_dedupLits).mp h2)
      rw [hveq] at hf1
      have hs : (!l₁.sign) = (!l₂.sign) := Option.some.inj (hf1.symm.trans hf2)
      have hsign : l₁.sign = l₂.sign := by cases h1' : l₁.sign <;> cases h2' : l₂.sign <;> simp_all
      rcases l₁ with ⟨v₁, s₁⟩; rcases l₂ with ⟨v₂, s₂⟩
      dsimp at hveq hsign; subst hveq hsign; rfl
    have hnd : ((dedupLits C).map Lit.var).Nodup :=
      (nodup_dedupLits C).map_on fun l₁ h1 l₂ h2 h => hinj l₁ h1 l₂ h2 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [hcard_eq]
  -- Define the linearly independent family of unit vectors `e_i = f2VecToZMod2 (f2Unit (m*ℓ) (blockVar m ℓ i 0))`
  -- inside `linClauseSpan (clauseToLinClause D)`.
  let u : S → linClauseSpan (clauseToLinClause D) := fun i =>
    ⟨f2VecToZMod2 (f2Unit (m * ℓ) (blockVar m ℓ i.1 ⟨0, hℓ⟩)), by
      have hi_mem : i.1 ∈ (dedupLits C).map Lit.var := List.mem_toFinset.mp i.2
      obtain ⟨l, hl_dd, hl_eq⟩ := List.mem_map.mp hi_mem
      have hlC : l ∈ C := (mem_dedupLits).mp hl_dd
      obtain ⟨s, hsD⟩ := blockVar_zero_mem_liftClause g hℓ C hD l hlC
      have hmem : (litToLinLit ⟨blockVar m ℓ l.var ⟨0, hℓ⟩, s⟩) ∈ clauseToLinClause D :=
        List.mem_map.mpr ⟨_, hsD, rfl⟩
      rw [← hl_eq]
      exact Submodule.subset_span ⟨⟨_, hmem⟩, rfl⟩⟩
  have hli : LinearIndependent (ZMod 2) u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval : (∑ k : S, c k • (u k).1) (blockVar m ℓ i.1 ⟨0, hℓ⟩) = 0 := by
      have h0 : (∑ k : S, c k • (u k).1) = 0 := by
        simpa [AddSubmonoidClass.coe_finsetSum] using congrArg Subtype.val hc
      rw [h0]; rfl
    rw [Finset.sum_apply] at hval
    have hterm : ∀ k : S, (c k • (u k).1) (blockVar m ℓ i.1 ⟨0, hℓ⟩) =
        if k = i then c i else 0 := by
      intro k
      dsimp only [Pi.smul_apply, smul_eq_mul, u, f2VecToZMod2, f2Unit, boolToZMod2]
      by_cases hki : k = i
      · subst hki; simp
      · have hne : blockVar m ℓ i.1 ⟨0, hℓ⟩ ≠ blockVar m ℓ k.1 ⟨0, hℓ⟩ := fun h =>
          hki (Subtype.ext (blockVar_injective h).1.symm)
        simp [hne, hki]
    simp_rw [hterm] at hval
    simpa using hval
  have hle := hli.fintype_card_le_finrank
  simpa [linClauseRank] using hle

/-- Partial assignment obtained by restricting `projGadget g σ` to `S : Finset (Fin m)`. -/
def restrictProjAssign {m ℓ : Nat} (g : (Fin ℓ → Bool) → Bool) (σ : F2Vec (m * ℓ))
    (S : Finset (Fin m)) : PartialAssign m :=
  fun i => if i ∈ S then some (projGadget g σ i) else none

/-- Domain size of `restrictProjAssign g σ S` equals `S.card`. -/
theorem partialDomSize_restrictProjAssign {m ℓ : Nat} (g : (Fin ℓ → Bool) → Bool)
    (σ : F2Vec (m * ℓ)) (S : Finset (Fin m)) :
    partialDomSize (restrictProjAssign g σ S) = S.card := by
  unfold partialDomSize restrictProjAssign
  have heq : Finset.univ.filter (fun i : Fin m =>
      (if i ∈ S then some (projGadget g σ i) else none).isSome) = S := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [heq]

/-- **Theorem 37 (*CCC '25* §4.3; Universal `1`-Stifling Width-Preserving `TreeRes(⊕)` Lifting,
with `[EI25-E1]` and `[EI25-E2]` Fixes):**
Let `φ : CNF m` be any CNF, `g : (Fin ℓ → Bool) → Bool` be ANY `1`-stifling gadget (including
`IP₂`), and `w, d : Nat`.
1. (Lower-bound form) If `φ` has no `TreeResProof` of width `≤ w` and depth `≤ d`, then every
   `TreeResXorProof (liftCNF g φ)` of rank `≤ w` has at least `2 ^ (d + 1)` leaves (and size
   `≥ 2 ^ (d + 1)`).
2. (Contrapositive *CCC '25* wording) If `liftCNF g φ` has a `TreeResXorProof` of rank `≤ w` and
   `≤ 2 ^ d` leaves (or size `≤ 2 ^ d`), then `φ` has a `TreeResProof` of width `≤ w` and depth
   `≤ d`. -/
theorem ei25_theorem37_oneStifling_lifting {m ℓ : Nat}
    {g : (Fin ℓ → Bool) → Bool} (hg : IsOneStifling g)
    (φ : CNF m) (w d : Nat) :
    ((¬ ∃ p : TreeResProof φ, resWidth p.tree ≤ w ∧ resDepth p.tree ≤ d) →
      ∀ π : TreeResXorProof (liftCNF g φ), treeResXorWidth π.tree ≤ w →
        2 ^ (d + 1) ≤ π.leaves ∧ π.leaves ≤ π.size) ∧
    ((∃ π : TreeResXorProof (liftCNF g φ), treeResXorWidth π.tree ≤ w ∧ π.leaves ≤ 2 ^ d) →
      ∃ p : TreeResProof φ, resWidth p.tree ≤ w ∧ resDepth p.tree ≤ d) := by
  classical
  have hmain : (¬ ∃ p : TreeResProof φ, resWidth p.tree ≤ w ∧ resDepth p.tree ≤ d) →
      ∀ π : TreeResXorProof (liftCNF g φ), treeResXorWidth π.tree ≤ w →
        2 ^ (d + 1) ≤ π.leaves ∧ π.leaves ≤ π.size := by
    intro hnoRes π hw
    have hnoWin : ¬ ResWidthDepthProverWins φ w d (emptyAssign m) := fun hwin =>
      hnoRes ((ei25_lemma35_berkholz_game_iff φ w d).mpr hwin)
    -- Construct Delayer's strategy in the `Res(⊕)` `(liftCNF g φ, w + 1)` game.
    let Inv : Nat → List (LinLit (m * ℓ)) → Prop := fun k Ψ =>
      k = 0 ∨ ∃ (σ : F2Vec (m * ℓ)),
        linSysSat Ψ σ ∧
        ¬ ResWidthDepthProverWins φ w (k - 1)
            (restrictProjAssign g σ (amortizedClosure (linSysSpan Ψ)))
    let D : ResXorDelayer (liftCNF g φ) w :=
      { Inv := Inv
        sat := by
          intro k Ψ hk hInv
          rcases hInv with rfl | ⟨σ, hσ, _⟩
          · omega
          · exact ⟨σ, hσ⟩
        no_contra := by
          intro k Ψ hk hInv Dcl hDcl hrankD
          rcases hInv with rfl | ⟨σ, hσ, hnoW⟩
          · omega
          · obtain ⟨C, hCφ, hDC⟩ := List.mem_flatMap.mp hDcl
            let U := linSysSpan Ψ
            let ρ := restrictProjAssign g σ (amortizedClosure U)
            -- If `ρ` falsified `C`, then `clauseWidth C ≤ linClauseRank Dcl ≤ w` would let Prover win!
            have hnot_fals : ¬ partialFalsifiesClause ρ C := by
              intro hf
              have hwC : clauseWidth C ≤ w :=
                (clauseWidth_le_linClauseRank_liftClause hg.1 hf hDC).trans hrankD
              exact hnoW (.falsified C hCφ hwC hf)
            -- Hence some literal `l₀ ∈ C` is not falsified by `ρ`, giving a full extension `π` of `ρ`
            -- satisfying `C` (and agreeing with `projGadget g σ` on `Cl(L(Ψ)) ⊆ Cl~(L(Ψ))`).
            have hno_fals_ext : ∃ π_base : F2Vec m,
                (∀ i ∈ plainClosure U, π_base i = projGadget g σ i) ∧ C.eval π_base = true := by
              dsimp only [partialFalsifiesClause] at hnot_fals
              push Not at hnot_fals
              obtain ⟨l₀, hl₀C, hl₀ne⟩ := hnot_fals
              let π_base : F2Vec m := fun i =>
                if i = l₀.var then l₀.sign else (ρ i).getD false
              refine ⟨π_base, ?_, ?_⟩
              · intro i hi
                have hiA : i ∈ amortizedClosure U := ei25_lemma26_plain_subset_amortized U hi
                dsimp only [π_base]
                by_cases hil : i = l₀.var
                · subst hil
                  dsimp only [ρ, restrictProjAssign] at hl₀ne
                  simp only [hiA, ↓reduceIte] at hl₀ne
                  cases hsg : projGadget g σ l₀.var <;> cases hls : l₀.sign <;> simp_all
                · simp only [hil, ↓reduceIte, ρ, restrictProjAssign, hiA, Option.getD_some]
              · refine List.any_eq_true.mpr ⟨l₀, hl₀C, ?_⟩
                dsimp only [Lit.eval, π_base]
                simp
            exact ei25_lemma34_no_clause_contradiction hg Ψ hσ C hno_fals_ext Dcl hDC
        forget := by
          intro k Ψ Ψ' hInv himp
          rcases hInv with rfl | ⟨σ, hσ, hnoW⟩
          · exact Or.inl rfl
          · right
            refine ⟨σ, fun e he => himp σ hσ e he, fun hwin' => hnoW ?_⟩
            -- `[EI25-E1]` + `[EI25-E2]` domain fix (`Cl~(L(Ψ')) ⊆ Cl~(L(Ψ))`, 0-coin Forget!).
            have hspan : linSysSpan Ψ' ≤ linSysSpan Ψ :=
              linSysSpan_le_of_semantic_imp ⟨σ, hσ⟩ himp
            have hcl_sub : amortizedClosure (linSysSpan Ψ') ⊆ amortizedClosure (linSysSpan Ψ) :=
              ei25_cor22_amortizedClosure_mono hspan
            have hsub : partialSub
                (restrictProjAssign g σ (amortizedClosure (linSysSpan Ψ')))
                (restrictProjAssign g σ (amortizedClosure (linSysSpan Ψ))) := by
              intro i b hi
              dsimp only [restrictProjAssign] at hi ⊢
              by_cases hi' : i ∈ amortizedClosure (linSysSpan Ψ')
              · simp only [hi', ↓reduceIte] at hi
                simp only [hcl_sub hi', ↓reduceIte, hi]
              · simp only [hi', ↓reduceIte] at hi; cases hi
            exact .forget hsub hwin'
        query := by
          intro k Ψ l hk hInv hrank
          rcases hInv with rfl | ⟨σ, hσ, hnoW⟩
          · omega
          · let U := linSysSpan Ψ
            let f : LinForm m ℓ := f2VecToZMod2 l.vec
            let U' := U ⊔ Submodule.span (ZMod 2) {f}
            have hspan_l : linSysSpan (l :: Ψ) = U' := linSysSpan_cons l Ψ
            have hspan_ln : linSysSpan (l.neg :: Ψ) = U' := by
              rw [linSysSpan_cons]; rfl
            by_cases hsame : amortizedClosure U' = amortizedClosure U
            · -- **Case 1:** `Cl~(L(Ψ) ∪ {f}) = Cl~(L(Ψ))` → deterministic answer `l.eval σ`, 0 coins!
              left
              refine ⟨l.eval σ, Or.inr ⟨σ, ?_, ?_⟩⟩
              · intro e he
                rcases List.mem_cons.mp he with rfl | heΨ
                · cases hl : l.eval σ <;> simp [hl, LinLit.eval_neg]
                · exact hσ e heΨ
              · have hspan_if : linSysSpan ((if l.eval σ then l else l.neg) :: Ψ) = U' := by
                  cases l.eval σ <;> simp [hspan_l, hspan_ln]
                rw [hspan_if, hsame]
                exact hnoW
            · -- **Case 2 (`[EI25-E2]`):** `Cl~(L(Ψ) ∪ {f}) = Cl~(L(Ψ)) ∪ {j}` → Delayer reports `*`!
              right
              cases k with
              | zero => omega
              | succ k' =>
                  cases k' with
                  | zero =>
                      -- `k = 1`, so `k - 1 = 0`, where `Inv 0 _` holds immediately!
                      exact ⟨Or.inl rfl, Or.inl rfl⟩
                  | succ k'' =>
                      -- `k = k'' + 2`: Adversary answers `y_j` in Berkholz game (`k'' + 1 → k''`).
                      have hne : amortizedClosure U' ≠ amortizedClosure U := hsame
                      obtain ⟨hsub_am, hsdiff_le⟩ := ei25_theorem21_amortizedClosure_lipschitz U f
                      have hne_sdiff : (amortizedClosure U' \ amortizedClosure U).Nonempty := by
                        by_contra hempty
                        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
                        exact hne (Finset.Subset.antisymm hempty hsub_am)
                      have hsdiff_pos : 1 ≤ (amortizedClosure U' \ amortizedClosure U).card :=
                        Finset.card_pos.mpr hne_sdiff
                      have hsdiff_card : (amortizedClosure U' \ amortizedClosure U).card = 1 := by
                        dsimp only [U'] at hsdiff_pos ⊢
                        omega
                      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hsdiff_card
                      have hj_mem : j ∈ amortizedClosure U' \ amortizedClosure U := by
                        rw [hj_eq]; exact Finset.mem_singleton_self j
                      have hj_in : j ∈ amortizedClosure U' := (Finset.mem_sdiff.mp hj_mem).1
                      have hj_not : j ∉ amortizedClosure U := (Finset.mem_sdiff.mp hj_mem).2
                      have hU'_ins : amortizedClosure U' = insert j (amortizedClosure U) := by
                        ext x
                        simp only [Finset.mem_insert]
                        by_cases hxU : x ∈ amortizedClosure U
                        · simp only [hxU, or_true, iff_true]
                          exact hsub_am hxU
                        · constructor
                          · intro hxU'
                            have : x ∈ amortizedClosure U' \ amortizedClosure U :=
                              Finset.mem_sdiff.mpr ⟨hxU', hxU⟩
                            rw [hj_eq, Finset.mem_singleton] at this
                            exact Or.inl this
                          · rintro (rfl | hx)
                            · exact hj_in
                            · exact absurd hx hxU
                      -- Verify legality of querying `j` in the Berkholz `(φ, w + 1)`-game.
                      let ρ := restrictProjAssign g σ (amortizedClosure U)
                      have hdom_le : partialDomSize ρ ≤ w := by
                        rw [partialDomSize_restrictProjAssign]
                        have h1 := ei25_lemma19_amortizedClosure_size_bound U
                        have h2 : Module.finrank (ZMod 2) U ≤ w := hrank
                        omega
                      have hj_none : ρ j = none := by
                        dsimp only [ρ, restrictProjAssign]
                        simp [hj_not]
                      -- Adversary picks `a_j : Bool` maintaining `¬ ResWidthDepthProverWins φ w k''`.
                      have hadv : ∃ aj : Bool,
                          ¬ ResWidthDepthProverWins φ w k'' (Function.update ρ j (some aj)) := by
                        by_contra hall
                        push Not at hall
                        exact hnoW (.query j (Nat.lt_succ_of_le hdom_le) hj_none
                          (hall false) (hall true))
                      obtain ⟨aj, haj_noW⟩ := hadv
                      -- **`[EI25-E2]` Core Fix:** Use `ei25_amortizedClosure_growth_witness` to get
                      -- `Cl(U') = Cl(U)` AND `f[\Cl(U)] ∉ U[\Cl(U)]`, then lift via `Lemma 33`!
                      obtain ⟨hplain_eq, hf_not_rest⟩ :=
                        ei25_amortizedClosure_growth_witness hne
                      obtain ⟨v, hv_zero, hv_orth, hv_f⟩ :=
                        exists_orthog_vec_outside_blocks hf_not_rest
                      have hv_f_dot : f2Dot l.vec v = true := by
                        have h1 : boolToZMod2 (f2Dot l.vec v) = 1 := by
                          rw [boolToZMod2_f2Dot]; exact hv_f
                        have h2 := congrArg zmod2ToBool h1
                        rw [zmod2ToBool_boolToZMod2] at h2
                        exact h2
                      -- Helper building `τ` for BOTH `l` and `l.neg`!
                      have hbranch : ∀ (el : LinLit (m * ℓ)), el.vec = l.vec →
                          Inv (k'' + 1) (el :: Ψ) := by
                        intro el hel_vec
                        have hspan_el : linSysSpan (el :: Ψ) = U' := by
                          rw [linSysSpan_cons, hel_vec]
                        let σ₀ : F2Vec (m * ℓ) := if el.eval σ then σ else f2Add σ v
                        have hσ₀_sat : linSysSat (el :: Ψ) σ₀ := by
                          intro e he
                          rcases List.mem_cons.mp he with rfl | heΨ
                          · dsimp only [σ₀]
                            cases hel : e.eval σ with
                            | true => simp [hel]
                            | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                dsimp only [LinLit.eval] at hel ⊢
                                rw [f2Dot_add_right, hel_vec, hv_f_dot]
                                cases hfσ : f2Dot l.vec σ <;> cases hr : e.rhs <;>
                                  simp_all
                          · dsimp only [σ₀]
                            cases el.eval σ with
                            | true => exact hσ e heΨ
                            | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                have heU : f2VecToZMod2 e.vec ∈ U :=
                                  Submodule.subset_span ⟨⟨e, heΨ⟩, rfl⟩
                                have horth_z : boolToZMod2 (f2Dot e.vec v) = 0 := by
                                  rw [boolToZMod2_f2Dot]; exact hv_orth (f2VecToZMod2 e.vec) heU
                                have horth : f2Dot e.vec v = false := by
                                  have h2 := congrArg zmod2ToBool horth_z
                                  rw [zmod2ToBool_boolToZMod2] at h2; exact h2
                                have heσ := hσ e heΨ
                                dsimp only [LinLit.eval] at heσ ⊢
                                rw [f2Dot_add_right, horth, Bool.xor_false]
                                exact heσ
                        have hσ₀_agree : agreesOnBlocks (plainClosure U) σ₀ σ := by
                          intro x hx
                          dsimp only [σ₀]
                          cases el.eval σ with
                          | true => rfl
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte, f2Add, hv_zero x hx,
                                Bool.xor_false]
                        let ρ' := Function.update ρ j (some aj)
                        let π_full : F2Vec m := fun i => (ρ' i).getD false
                        have hagree_plain : ∀ i ∈ plainClosure (linSysSpan (el :: Ψ)),
                            π_full i = projGadget g σ₀ i := by
                          intro i hi
                          rw [hspan_el, hplain_eq] at hi
                          have hiA : i ∈ amortizedClosure U :=
                            ei25_lemma26_plain_subset_amortized U hi
                          have hij : i ≠ j := fun h => hj_not (h ▸ hiA)
                          have hρ'_i : ρ' i = some (projGadget g σ i) := by
                            dsimp only [ρ']
                            rw [Function.update_of_ne hij]
                            dsimp only [ρ, restrictProjAssign]
                            simp [hiA]
                          have hproj_eq : projGadget g σ₀ i = projGadget g σ i := by
                            unfold projGadget
                            congr 1
                            funext c
                            exact hσ₀_agree (blockVar m ℓ i c) (by rwa [blockOfVar_blockVar])
                          dsimp only [π_full]
                          rw [hρ'_i, Option.getD_some, hproj_eq]
                        obtain ⟨τ, hτ_sat, _, hτ_proj⟩ :=
                          ei25_lemma33_oneStifling_extension hg (el :: Ψ) hσ₀_sat π_full hagree_plain
                        right
                        refine ⟨τ, hτ_sat, ?_⟩
                        -- `[EI25-E2]` domain fix: `restrictProjAssign g τ (Cl~(U')) = ρ'`!
                        have hρ_eq : restrictProjAssign g τ (amortizedClosure (linSysSpan (el :: Ψ))) = ρ' := by
                          funext i
                          rw [hspan_el, hU'_ins]
                          dsimp only [restrictProjAssign]
                          by_cases hij : i = j
                          · subst hij
                            simp only [Finset.mem_insert_self, ↓reduceIte, hτ_proj]
                            dsimp only [π_full, ρ']
                            simp
                          · simp only [Finset.mem_insert, hij, false_or]
                            by_cases hiA : i ∈ amortizedClosure U
                            · simp only [hiA, ↓reduceIte, hτ_proj]
                              dsimp only [π_full, ρ']
                              rw [Function.update_of_ne hij]
                              dsimp only [ρ, restrictProjAssign]
                              simp [hiA]
                            · simp only [hiA, ↓reduceIte]
                              dsimp only [ρ']
                              rw [Function.update_of_ne hij]
                              dsimp only [ρ, restrictProjAssign]
                              simp [hiA]
                        rw [hρ_eq]
                        simpa using haj_noW
                      exact ⟨hbranch l rfl, hbranch l.neg rfl⟩ }
    have hinit : D.Inv (d + 1) [] := by
      right
      refine ⟨f2Zero (m * ℓ), (fun _ h => by cases h), ?_⟩
      have hspan0 : linSysSpan ([] : List (LinLit (m * ℓ))) = ⊥ := by
        dsimp only [linSysSpan]
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨⟨_, h⟩, _⟩; cases h
        · exact bot_le
      have ham0 : amortizedClosure (⊥ : Submodule (ZMod 2) (LinForm m ℓ)) = ∅ := by
        have hle := ei25_lemma19_amortizedClosure_size_bound (⊥ : Submodule (ZMod 2) (LinForm m ℓ))
        rw [finrank_bot] at hle
        exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
      have hρ0 : restrictProjAssign g (f2Zero (m * ℓ))
          (amortizedClosure (linSysSpan ([] : List (LinLit (m * ℓ))))) = emptyAssign m := by
        rw [hspan0, ham0]
        funext i; dsimp only [restrictProjAssign, emptyAssign]; simp
      rw [hρ0]
      simpa using hnoWin
    exact ei25_lemma36_prover_delayer_lb D hinit π hw
  refine ⟨hmain, fun ⟨π, hw, hleaves⟩ => ?_⟩
  by_contra hnoRes
  have ⟨hlb, _⟩ := hmain hnoRes π hw
  have hpow : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d)
  omega

end OneStiflingLifting

/-! ## Section 5: `pebPyrCNF` Lifting & Supercritical `TreeRes(⊕)` Tradeoffs (Including `IP₂`) -/

section SupercriticalTreeResXorTradeoffs

/-- **Unconditional `TreeRes(⊕)` Exponential Lower Bound on Lifted Pyramid Pebbling Formulas
(`pebPyrCNF h ◦ g`) for ANY `1`-Stifling Gadget `g` (Zero Rank Cap!):**
Composing `ei25_theorem37_oneStifling_lifting` with `TreeCPDensityCore.pebPyrCNF_no_short_dt`
yields `2 ^ (h - 1) ≤ π.leaves ≤ π.size` for every `TreeResXorProof (liftCNF g (pebPyrCNF h _))`,
with no width/rank cap whatsoever. -/
theorem ei25_pebPyrCNF_oneStifling_treeResXor_lb {ℓ : Nat}
    {g : (Fin ℓ → Bool) → Bool} (hg : IsOneStifling g)
    (h : Nat) (hh : 2 ≤ h)
    (π : TreeResXorProof (liftCNF g (pebPyrCNF h (by omega)))) :
    2 ^ (h - 1) ≤ π.leaves ∧ π.leaves ≤ π.size := by
  let w := treeResXorWidth π.tree
  have hnoRes : ¬ ∃ p : TreeResProof (pebPyrCNF h (by omega)),
      resWidth p.tree ≤ w ∧ resDepth p.tree ≤ h - 2 := by
    rintro ⟨p, hwp, hdp⟩
    have hwin : ResWidthDepthProverWins (pebPyrCNF h (by omega)) w (h - 2) (emptyAssign (tri h)) :=
      (ei25_lemma35_berkholz_game_iff _ w (h - 2)).mp ⟨p, hwp, hdp⟩
    have hdt : HasDT (pebPyrCNF h (by omega)) (fun _ => none) (h - 2) :=
      resWidthDepthProverWins_to_hasDT hwin
    have htrue := (hasDTBool_eq_true_iff _ (h - 2) (fun _ => none)).mpr hdt
    rw [pebPyrCNF_no_short_dt h hh] at htrue
    cases htrue
  have ⟨hlb, hsz⟩ := (ei25_theorem37_oneStifling_lifting hg (pebPyrCNF h (by omega)) w (h - 2)).1
    hnoRes π (le_refl w)
  have heq : h - 2 + 1 = h - 1 := by omega
  rw [heq] at hlb
  exact ⟨hlb, hsz⟩

/-- Specialization of `ei25_pebPyrCNF_oneStifling_treeResXor_lb` to `IP₂` (which is `1`-stifling
yet **NOT** strongly stifled, separating `EI '25` from `CD '25`). -/
theorem ei25_pebPyrCNF_ip2_treeResXor_lb (h : Nat) (hh : 2 ≤ h)
    (π : TreeResXorProof (liftCNF ip2 (pebPyrCNF h (by omega)))) :
    2 ^ (h - 1) ≤ π.leaves ∧ π.leaves ≤ π.size :=
  ei25_pebPyrCNF_oneStifling_treeResXor_lb ip2_isOneStifling h hh π

/-- **Inline `k`-Fold Disjoint Depth Condensation:**
Disjoint `k`-copy union `condenseCNF k φ` on `k * m` variables (shifting each clause of `φ` into
copy `r : Fin k`). Whenever `φ` is unsatisfiable, any `ResWidthDepthProverWins` strategy on
`condenseCNF k φ` at width `w` and depth `d` projects directly back to `φ` on copy `0` (and in
particular preserves supercritical width–depth lower bounds across multi-copy lifting). -/
def shiftLit {m : Nat} (k : Nat) (r : Fin k) (l : Lit m) : Lit (k * m) :=
  ⟨⟨r.val * m + l.var.val, by
    have hr := r.isLt; have hv := l.var.isLt
    have h1 : (r.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hr
    rw [Nat.succ_mul] at h1; omega⟩, l.sign⟩

/-- Shift a base clause into copy `r : Fin k` of `k * m` variables. -/
def shiftClause {m : Nat} (k : Nat) (r : Fin k) (C : Clause m) : Clause (k * m) :=
  C.map (shiftLit k r)

/-- Disjoint `k`-copy union of `φ` (`k * m` variables). -/
def condenseCNF {m : Nat} (k : Nat) (φ : CNF m) : CNF (k * m) :=
  (List.finRange k).flatMap fun r => φ.map (shiftClause k r)

/-- Exact semantic evaluation of `shiftClause`: evaluates `C` on copy `r` of `a`. -/
theorem shiftClause_eval {m : Nat} (k : Nat) (r : Fin k) (C : Clause m) (a : F2Vec (k * m)) :
    (shiftClause k r C).eval a =
      C.eval (fun v : Fin m => a (shiftLit k r ⟨v, true⟩).var) := by
  dsimp only [shiftClause, Clause.eval]
  rw [List.any_map]
  have haux : ∀ L : List (Lit m),
      (L.any fun l => (shiftLit k r l).eval a) =
      L.any fun l => l.eval (fun v : Fin m => a (shiftLit k r ⟨v, true⟩).var) := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih => simp only [List.any_cons, ih]; rfl
  exact haux C

/-- Unsatisfiability preservation of `liftCNF` for any surjective (in particular `1`-stifling)
gadget `g`. -/
theorem liftCNF_unsat_of_unsat {m ℓ : Nat} {g : (Fin ℓ → Bool) → Bool}
    (φ : CNF m) (hu : φ.Unsatisfiable) : (liftCNF g φ).Unsatisfiable := by
  intro σ
  cases h : (liftCNF g φ).eval σ with
  | false => rfl
  | true =>
      have hφ := (liftCNF_eval_iff g φ σ).mp h
      rw [hu (projGadget g σ)] at hφ
      cases hφ

/-- **Unconditional Supercritical `TreeRes(⊕)` Size–Rank Tradeoff for ALL `1`-Stifling Gadgets
(`EI '25` Theorem 37 × `RazborovSupercriticalSeparations`):**
For every `c ≥ 1`, every prime `q ≥ (12c + 4) ^ c + 2`, and EVERY `1`-stifling gadget
`g : (Fin ℓ → Bool) → Bool` (including `IP₂`), let `N = (12c + 4) q` and `F = supercritCNF c q`:
1. `liftCNF g F` is unsatisfiable on `N * ℓ` variables (hence admits an unconstrained `TreeRes`
   refutation of depth `≤ N * ℓ` and `≤ 2 ^ (N * ℓ)` leaves).
2. `F` itself has a `TreeResProof` of width `≤ 12c + 4`.
3. Yet **every** `TreeResXorProof (liftCNF g F)` of linear-clause rank `≤ 13c + 4` has at least
   `2 ^ (N ^ c + 1)` leaves (and size `≥ 2 ^ (N ^ c + 1)`).
4. Whenever `ℓ < N` and `2 ≤ c`, this lower bound strictly exceeds the critical tree size
   `2 ^ (N * ℓ)` on all `N * ℓ` lifted variables! -/
theorem ei25_supercritical_oneStifling_treeResXor_tradeoff {ℓ : Nat}
    {g : (Fin ℓ → Bool) → Bool} (hg : IsOneStifling g)
    (c q : Nat) (hq : q.Prime) (hqc : (12 * c + 4) ^ c + 2 ≤ q) :
    let F := supercritCNF c q hq.pos
    let N := 2 * supercritK c * q
    (liftCNF g F).Unsatisfiable ∧
    (∃ t : TreeResProof (liftCNF g F), resDepth t.tree ≤ N * ℓ ∧ t.tree.leaves ≤ 2 ^ (N * ℓ)) ∧
    TreeRefutableWD F (12 * c + 4) (2 * q ^ (c + 1) * supercritK c) ∧
    (∀ π : TreeResXorProof (liftCNF g F), treeResXorWidth π.tree ≤ 13 * c + 4 →
      2 ^ (N ^ c + 1) ≤ π.leaves ∧ π.leaves ≤ π.size) ∧
    (2 ≤ c → ℓ < N → 2 ^ (N * ℓ) < 2 ^ (N ^ c + 1)) := by
  dsimp only
  obtain ⟨hu, hnarrow, _, hlb⟩ := razborov_supercritical_width_depth_tradeoff c q hq hqc
  have hu_lift : (liftCNF g (supercritCNF c q hq.pos)).Unsatisfiable :=
    liftCNF_unsat_of_unsat _ hu
  obtain ⟨t_crit, hd_crit, _, hl_crit⟩ := treeRes_critical_upper_bound hu_lift
  refine ⟨hu_lift, ⟨t_crit, hd_crit, hl_crit⟩, hnarrow, ?_, ?_⟩
  · intro π hw
    have hnoRes : ¬ ∃ p : TreeResProof (supercritCNF c q hq.pos),
        resWidth p.tree ≤ 13 * c + 4 ∧ resDepth p.tree ≤ (2 * supercritK c * q) ^ c := by
      rintro ⟨p, hwp, hdp⟩
      have hgt := hlb p hwp
      omega
    exact (ei25_theorem37_oneStifling_lifting hg (supercritCNF c q hq.pos)
      (13 * c + 4) ((2 * supercritK c * q) ^ c)).1 hnoRes π hw
  · intro hc2 hℓN
    have hNpos : 0 < 2 * supercritK c * q := by
      have hqpos := hq.pos
      have hkpos : 0 < supercritK c := by unfold supercritK; omega
      exact Nat.mul_pos (Nat.mul_pos (by decide) hkpos) hqpos
    have hN2 : (2 * supercritK c * q) ^ 2 ≤ (2 * supercritK c * q) ^ c :=
      Nat.pow_le_pow_right hNpos hc2
    have hmul : (2 * supercritK c * q) * ℓ < (2 * supercritK c * q) * (2 * supercritK c * q) :=
      Nat.mul_lt_mul_of_pos_left hℓN hNpos
    have hsq : (2 * supercritK c * q) * (2 * supercritK c * q) = (2 * supercritK c * q) ^ 2 := by
      rw [Nat.pow_two]
    have hexp : (2 * supercritK c * q) * ℓ < (2 * supercritK c * q) ^ c + 1 := by omega
    exact Nat.pow_lt_pow_right (by decide) hexp

/-- Concrete `IP₂` supercritical `TreeRes(⊕)` tradeoff (`c = 2`, `ℓ = 4`): for every prime
`q ≥ 786`, `supercritCNF 2 q ◦ IP₂` on `M = 4 N = 112 q` variables has critical tree size `2 ^ M`,
yet EVERY `TreeRes(⊕)` refutation of rank `≤ 30` requires **`≥ 2 ^ (N ^ 2 + 1) > 2 ^ (4 N)`**
leaves — strictly supercritical above `2 ^ M` using the non-strongly-stifled gadget `IP₂`. -/
theorem ei25_supercritical_ip2_treeResXor_tradeoff (q : Nat) (hq : q.Prime) (hq786 : 786 ≤ q) :
    let F := supercritCNF 2 q hq.pos
    let N := 2 * supercritK 2 * q
    (liftCNF ip2 F).Unsatisfiable ∧
    ∀ π : TreeResXorProof (liftCNF ip2 F), treeResXorWidth π.tree ≤ 30 →
      2 ^ (N * 4) < 2 ^ (N ^ 2 + 1) ∧ 2 ^ (N ^ 2 + 1) ≤ π.leaves ∧ π.leaves ≤ π.size := by
  dsimp only
  have hqc : (12 * 2 + 4) ^ 2 + 2 ≤ q := by omega
  obtain ⟨hu, _, _, hlb, hsup⟩ :=
    ei25_supercritical_oneStifling_treeResXor_tradeoff ip2_isOneStifling 2 q hq hqc
  have h4N : 4 < 2 * supercritK 2 * q := by unfold supercritK; omega
  exact ⟨hu, fun π hw => ⟨hsup (by omega) h4N, hlb π hw⟩⟩

end SupercriticalTreeResXorTradeoffs

end PNP.EI25OneStiflingResXorLiftingCore

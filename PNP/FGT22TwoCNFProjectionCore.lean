/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FGT22UniversalityZykovCore
import PNP.IPZSparsificationCore
import PNP.HHLAffineSubspaceFourierCore
import Mathlib.Logic.Relation

/-!
# 2-CNF Projections, Implication Digraphs, and `AF = VC = PR = U₂` (`FGT22` Section 3.1)

This module formalizes Section 3.1 of Peter Frankl, Svyatoslav Gryaznov, and Navid Talebanfard,
*A Variant of the VC-Dimension with Applications to Depth-3 Circuits*, *13th Innovations in
Theoretical Computer Science Conference (ITCS 2022)*, LIPIcs Vol. 215, Art. 72, pp. 72:1–72:19
(`https://doi.org/10.4230/LIPIcs.ITCS.2022.72`; preprint `https://arxiv.org/abs/2111.09671`),
bridging directly to `PNP.IPZSparsificationCore`, `PNP.HHLAffineSubspaceFourierCore`, and
`PNP.FGT22UniversalityZykovCore`:

1. **Satisfying Assignments and Set-System Bridge:**
   - Defines `satSet`, `satFinset`, `ShatteredAssign`, `vcDimAssign`, and `uDimAssign` over
     `PNP.IPZSparsificationCore` formulas, proving exact cardinality and dimension correspondence.
2. **Projections (`Projection`, `prDim`) and Affine Subspaces (`afDim`):**
   - Represents a `d`-dimensional projection canonically as `coord : Fin n → Bool ⊕ (Fin d × Bool)`
     with surjective parameter coverage `surj`, matching the partition `(A₀, B₀, A₁, B₁, …, A_d, B_d)`.
   - Embeds every projection into `HHLAffineSubspaceFourierCore.LinearSubspace n` with exact
     dimension preservation (`prDim_le_afDim`).
3. **Affine-Space VC-Dimension (`Lemma 18`):**
   - Proves via minimal coordinate-injective subsets that every `d`-dimensional affine subspace
     `a + V ⊆ {0, 1}ⁿ` shatters a `d`-element coordinate set (`fgt22_lemma18_affine_shatters` and
     `fgt22_lemma18_affine_vc_dim`), hence `afDim S ≤ vcDimAssign S` for every `S`.
4. **4-Case Implication Digraph Construction (`Lemma 16`, `Lemma 17`, `Theorem 19`, `Lemma 20`):**
   - Constructs the implication digraph `ImplEdge φ u v := {u.neg, v} ∈ φ` and its reflexive
     transitive closure `Impl φ`, proving contraposition and semantic soundness.
   - Directly builds a `|I|`-dimensional projection inside `satSet φ` from any `2`-universal set
     `I` via the 4-case literal coloring (strictly implying `I`, strictly implied by `I`, same SCC
     as a unique literal of `I`, or unconnected to `I` using a fixed witness `α ∈ satSet φ`) —
     eliminating any external citation to Paturi–Saks–Zane (2000).
   - Proves **`Theorem 19`** (`AF = VC = PR = U₂` for every 2-CNF, including `VC ∈ {0, 1}` via
     repaired `IsDUniversal`), **`Lemma 20`** (`|sat(φ)| ≤ k(T_{n, d}) ≤ (n / d + 1)^d`), and the
     concrete `2`-CNF counterexample `φ₀` witnessing the `[FGT22-E1]` verbatim Definition 3 bug
     at `VC = 1`.

## References

- Peter Frankl, Svyatoslav Gryaznov, and Navid Talebanfard (2022), *A Variant of the VC-Dimension
  with Applications to Depth-3 Circuits*, *ITCS 2022*, LIPIcs Vol. 215, Art. 72, pp. 72:1–72:19
  (`https://doi.org/10.4230/LIPIcs.ITCS.2022.72`; `https://arxiv.org/abs/2111.09671`).
- Ramamohan Paturi, Michael E. Saks, and Francis Zane (2000), *Exponential lower bounds for depth
  three Boolean circuits*, *Comput. Complex.* 9(1):1–15 (`https://doi.org/10.1007/PL00001598`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FGT22TwoCNFProjectionCore

open scoped BigOperators
open Finset
open PNP.IPZSparsificationCore (Lit Clause CNF Assignment clauseHolds cnfHolds Satisfiable IsKCNF)
open PNP.FGT22UniversalityZykovCore
  (SetFamily assignmentToFinset mem_assignmentToFinset Shattered shattered_iff_exists_inter
    shattered_empty_iff vcDim uDim uDimRaw IsDUniversal HasPropU vcDim_le_uDim
    card_le_one_of_uDim_eq_zero turanCliqueCount fgt22_theorem7_family_bound fgt22E1Family)
open PNP.XORCommFourierSparsityCore
  (vecXor vecZMod zmodToVec vecZModEquiv vecZMod_xor vecZMod_injective vecXor_comm vecXor_self
    vecXor_cancel_right)
open PNP.HHLAffineSubspaceFourierCore (LinearSubspace subspaceDim card_linearSubspace)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: CNF Satisfying Assignments and Set-System Bridge -/

/-- Decidability of `clauseHolds`. -/
instance instDecidableClauseHolds {n : ℕ} (σ : Assignment n) (C : Clause n) :
    Decidable (clauseHolds σ C) := by
  unfold clauseHolds; infer_instance

/-- Decidability of `cnfHolds`. -/
instance instDecidableCnfHolds {n : ℕ} (σ : Assignment n) (φ : CNF n) :
    Decidable (cnfHolds σ φ) := by
  unfold cnfHolds; infer_instance

/-- Decidability of `IsKCNF`. -/
instance instDecidableIsKCNF {n : ℕ} (k : ℕ) (φ : CNF n) :
    Decidable (IsKCNF k φ) := by
  unfold IsKCNF; infer_instance

/-- Finite set of all satisfying assignments `sat(φ) ⊆ {0, 1}ⁿ` of a CNF formula `φ`. -/
def satSet {n : ℕ} (φ : CNF n) : Finset (Assignment n) :=
  Finset.univ.filter fun σ => cnfHolds σ φ

/-- Membership characterization for `satSet`. -/
@[simp] theorem mem_satSet {n : ℕ} {φ : CNF n} {σ : Assignment n} :
    σ ∈ satSet φ ↔ cnfHolds σ φ := by
  simp [satSet]

/-- Convert a set of Boolean assignments `S ⊆ {0, 1}ⁿ` into a set system over `Fin n`. -/
def assignToFamily {n : ℕ} (S : Finset (Assignment n)) : SetFamily n :=
  S.map (assignmentToFinset n).toEmbedding

/-- `assignToFamily` preserves cardinality. -/
@[simp] theorem card_assignToFamily {n : ℕ} (S : Finset (Assignment n)) :
    (assignToFamily S).card = S.card :=
  Finset.card_map _

/-- `assignToFamily` preserves nonemptiness. -/
@[simp] theorem assignToFamily_nonempty {n : ℕ} {S : Finset (Assignment n)} :
    (assignToFamily S).Nonempty ↔ S.Nonempty :=
  Finset.map_nonempty

/-- Set system corresponding to the satisfying assignments of `φ`. -/
def satFinset {n : ℕ} (φ : CNF n) : SetFamily n :=
  assignToFamily (satSet φ)

/-- Cardinality of `satFinset φ` equals `(satSet φ).card`. -/
@[simp] theorem card_satFinset {n : ℕ} (φ : CNF n) : (satFinset φ).card = (satSet φ).card :=
  card_assignToFamily (satSet φ)

/-- Assignment-level shattering: `I` is shattered by `S` iff every Boolean pattern on `I` is
realized by some `σ ∈ S`. -/
def ShatteredAssign {n : ℕ} (S : Finset (Assignment n)) (I : Finset (Fin n)) : Prop :=
  ∀ f : Fin n → Bool, ∃ σ ∈ S, ∀ i ∈ I, σ i = f i

/-- `ShatteredAssign S I` is equivalent to `Shattered (assignToFamily S) I`. -/
theorem shatteredAssign_iff_shattered {n : ℕ} {S : Finset (Assignment n)} {I : Finset (Fin n)} :
    ShatteredAssign S I ↔ Shattered (assignToFamily S) I := by
  rw [shattered_iff_exists_inter]
  constructor
  · intro h T hTI
    obtain ⟨σ, hσS, hσeq⟩ := h (fun i => decide (i ∈ T))
    refine ⟨assignmentToFinset n σ, mem_map.2 ⟨σ, hσS, rfl⟩, ?_⟩
    ext i
    simp only [mem_inter, mem_assignmentToFinset]
    constructor
    · rintro ⟨hσi, hiI⟩
      have h1 := hσeq i hiI
      rw [hσi] at h1
      exact of_decide_eq_true h1.symm
    · intro hiT
      have hiI : i ∈ I := hTI hiT
      exact ⟨by rw [hσeq i hiI, decide_eq_true_eq]; exact hiT, hiI⟩
  · intro h f
    let T : Finset (Fin n) := I.filter fun i => f i = true
    obtain ⟨A, hA, hAI⟩ := h T (filter_subset _ I)
    rcases mem_map.1 hA with ⟨σ, hσS, rfl⟩
    refine ⟨σ, hσS, fun i hiI => ?_⟩
    have hmem : i ∈ assignmentToFinset n σ ∩ I ↔ i ∈ T := by
      dsimp only [Equiv.toEmbedding_apply] at hAI
      rw [hAI]
    simp only [mem_inter, mem_assignmentToFinset, T, mem_filter, hiI, and_true, true_and] at hmem
    cases hσ : σ i <;> cases hf : f i <;> simp [hσ, hf] at hmem ⊢

/-- VC-dimension of a set of Boolean assignments `S ⊆ {0, 1}ⁿ`. -/
def vcDimAssign {n : ℕ} (S : Finset (Assignment n)) : ℕ :=
  vcDim (assignToFamily S)

/-- Repaired `d`-universality dimension of a set of Boolean assignments `S ⊆ {0, 1}ⁿ`. -/
def uDimAssign {n : ℕ} (S : Finset (Assignment n)) (d : ℕ) : ℕ :=
  uDim (assignToFamily S) d

/-- Unconditional inequality `vcDimAssign S ≤ uDimAssign S d`. -/
theorem vcDimAssign_le_uDimAssign {n : ℕ} (S : Finset (Assignment n)) (d : ℕ) :
    vcDimAssign S ≤ uDimAssign S d :=
  vcDim_le_uDim (assignToFamily S) d

/-! ## Section 2: Projections (`PR`) and Affine Subspaces (`AF`) -/

/-- A `d`-dimensional projection in `{0, 1}ⁿ` represented canonically by assigning each coordinate
`i : Fin n` either a fixed Boolean constant (`Sum.inl b`) or a free parameter `j : Fin d` with
polarity `pol : Bool` (`Sum.inr (j, pol)`, meaning `x_i = xor (t j) pol`), with every parameter
`j : Fin d` appearing in at least one coordinate. -/
structure Projection (n d : ℕ) where
  -- Coordinate specification: constant `b` or affine literal `(j, pol)` on free variable `j`.
  coord : Fin n → Bool ⊕ (Fin d × Bool)
  -- Every free parameter `j : Fin d` controls at least one coordinate (`A_j ∪ B_j ≠ ∅`).
  surj : ∀ j : Fin d, ∃ i : Fin n, ∃ pol : Bool, coord i = Sum.inr (j, pol)

namespace Projection

/-- Evaluate a `d`-dimensional projection on parameter vector `t : Assignment d`. -/
def eval {n d : ℕ} (P : Projection n d) (t : Assignment d) : Assignment n :=
  fun i => match P.coord i with
    | Sum.inl b => b
    | Sum.inr (j, pol) => xor (t j) pol

/-- Evaluation of a projection is injective. -/
theorem eval_injective {n d : ℕ} (P : Projection n d) : Function.Injective P.eval := by
  intro t₁ t₂ hEq
  funext j
  obtain ⟨i, pol, hi⟩ := P.surj j
  have h := congrFun hEq i
  simp only [eval, hi] at h
  cases h1 : t₁ j <;> cases h2 : t₂ j <;> cases pol <;> simp [h1, h2] at h <;> rfl

/-- `P` is contained in `S ⊆ {0, 1}ⁿ` iff `P.eval t ∈ S` for every `t : Assignment d`. -/
def subsetOf {n d : ℕ} (P : Projection n d) (S : Finset (Assignment n)) : Prop :=
  ∀ t : Assignment d, P.eval t ∈ S

/-- Any `d`-dimensional projection satisfies `d ≤ n`. -/
theorem dim_le {n d : ℕ} (P : Projection n d) : d ≤ n := by
  let pick : Fin d → Fin n := fun j => (P.surj j).choose
  have hpick : ∀ j : Fin d, ∃ pol : Bool, P.coord (pick j) = Sum.inr (j, pol) := fun j =>
    (P.surj j).choose_spec
  have hinj : Function.Injective pick := by
    intro j₁ j₂ hEq
    obtain ⟨pol₁, h1⟩ := hpick j₁
    obtain ⟨pol₂, h2⟩ := hpick j₂
    rw [hEq] at h1
    have hpair := Sum.inr.inj (h1.symm.trans h2)
    exact (Prod.mk.inj hpair).1
  calc d = Fintype.card (Fin d) := (Fintype.card_fin d).symm
    _ ≤ Fintype.card (Fin n) := Fintype.card_le_of_injective pick hinj
    _ = n := Fintype.card_fin n

/-- Linear map `𝔽₂^d →ₗ[𝔽₂] 𝔽₂^n` underlying the direction subspace of a projection `P`. -/
def toLinearMap {n d : ℕ} (P : Projection n d) : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun t i := match P.coord i with
    | Sum.inl _ => 0
    | Sum.inr (j, _) => t j
  map_add' t₁ t₂ := by
    funext i
    cases h : P.coord i <;> simp [h]
  map_smul' c t := by
    funext i
    cases h : P.coord i <;> simp [h]

/-- `P.toLinearMap` is injective (from `P.surj`). -/
theorem toLinearMap_injective {n d : ℕ} (P : Projection n d) : Function.Injective P.toLinearMap := by
  intro t₁ t₂ hEq
  funext j
  obtain ⟨i, pol, hi⟩ := P.surj j
  have h := congrFun hEq i
  simpa [toLinearMap, hi] using h

/-- Direction linear subspace `V ⊆ 𝔽₂^n` of a projection `P`. -/
def toLinearSubspace {n d : ℕ} (P : Projection n d) : LinearSubspace n :=
  LinearMap.range P.toLinearMap

/-- Base shift vector `a = P.eval 0` of a projection `P`. -/
def toAffineShift {n d : ℕ} (P : Projection n d) : Assignment n :=
  P.eval (fun _ => false)

/-- The direction subspace of a `d`-dimensional projection has exact `𝔽₂`-dimension `d`. -/
theorem subspaceDim_toLinearSubspace {n d : ℕ} (P : Projection n d) :
    subspaceDim P.toLinearSubspace = d := by
  let e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] P.toLinearSubspace :=
    LinearEquiv.ofInjective P.toLinearMap P.toLinearMap_injective
  dsimp only [subspaceDim]
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Exact characterization of the affine coset `P.toAffineShift + P.toLinearSubspace`:
an assignment `x` lies in it iff `x = P.eval t` for some `t : Assignment d`. -/
theorem mem_toLinearSubspace_iff {n d : ℕ} (P : Projection n d) (x : Assignment n) :
    vecZMod (vecXor x P.toAffineShift) ∈ P.toLinearSubspace ↔ ∃ t : Assignment d, P.eval t = x := by
  have hkey : ∀ t : Assignment d,
      vecZMod (vecXor (P.eval t) P.toAffineShift) = P.toLinearMap (vecZMod t) := by
    intro t
    funext i
    change (if xor (match P.coord i with | Sum.inl b => b | Sum.inr (j, pol) => xor (t j) pol)
        (match P.coord i with | Sum.inl b => b | Sum.inr (_, pol) => xor false pol) = true
      then (1 : ZMod 2) else 0) =
      (match P.coord i with | Sum.inl _ => 0 | Sum.inr (j, _) => vecZMod t j)
    cases P.coord i with
    | inl b => cases b <;> rfl
    | inr jp =>
      rcases jp with ⟨j, pol⟩
      dsimp only [vecZMod]
      have hbool : ∀ a b : Bool,
          (if xor (xor a b) (xor false b) = true then (1 : ZMod 2) else 0) =
            if a = true then 1 else 0 := by decide
      exact hbool (t j) pol
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨zmodToVec v, ?_⟩
    have hv' : P.toLinearMap (vecZMod (zmodToVec v)) = vecZMod (vecXor x P.toAffineShift) := by
      have hz : vecZMod (zmodToVec v) = v := (vecZModEquiv d).right_inv v
      rw [hz]; exact hv
    have hx : vecXor (P.eval (zmodToVec v)) P.toAffineShift = vecXor x P.toAffineShift :=
      vecZMod_injective n ((hkey (zmodToVec v)).trans hv')
    have hcancel : vecXor (vecXor (P.eval (zmodToVec v)) P.toAffineShift) P.toAffineShift =
        vecXor (vecXor x P.toAffineShift) P.toAffineShift :=
      congrArg (fun u => vecXor u P.toAffineShift) hx
    simpa [vecXor_cancel_right] using hcancel
  · rintro ⟨t, rfl⟩
    exact ⟨vecZMod t, (hkey t).symm⟩

end Projection

/-- `HasProjOfDim S d`: `S` contains a `d`-dimensional projection. -/
def HasProjOfDim {n : ℕ} (S : Finset (Assignment n)) (d : ℕ) : Prop :=
  ∃ P : Projection n d, P.subsetOf S

/-- `HasAffineOfDim S d`: `S` contains a `d`-dimensional affine subspace `a + V`. -/
def HasAffineOfDim {n : ℕ} (S : Finset (Assignment n)) (d : ℕ) : Prop :=
  ∃ (V : LinearSubspace n) (a : Assignment n),
    subspaceDim V = d ∧ ∀ x : Assignment n, vecZMod (vecXor x a) ∈ V → x ∈ S

/-- Projection dimension `PR(S)`: largest `d` such that `S` contains a `d`-dimensional projection
(and `0` if `S = ∅`). -/
noncomputable def prDim {n : ℕ} (S : Finset (Assignment n)) : ℕ :=
  letI := Classical.decPred (HasProjOfDim S)
  ((Finset.range (n + 1)).filter (HasProjOfDim S)).sup id

/-- Affine dimension `AF(S)`: largest `d` such that `S` contains a `d`-dimensional affine subspace
(and `0` if `S = ∅`). -/
noncomputable def afDim {n : ℕ} (S : Finset (Assignment n)) : ℕ :=
  letI := Classical.decPred (HasAffineOfDim S)
  ((Finset.range (n + 1)).filter (HasAffineOfDim S)).sup id

/-- Every `d`-dimensional projection in `S` witnesses `d ≤ prDim S`. -/
theorem Projection.dim_le_prDim {n d : ℕ} {S : Finset (Assignment n)} (P : Projection n d)
    (hP : P.subsetOf S) : d ≤ prDim S := by
  classical
  have hmem : d ∈ (Finset.range (n + 1)).filter (HasProjOfDim S) :=
    mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le P.dim_le), P, hP⟩
  exact Finset.le_sup (f := id) hmem

/-- Every `d`-dimensional affine subspace in `S` witnesses `d ≤ afDim S`. -/
theorem dim_le_afDim {n d : ℕ} {S : Finset (Assignment n)} (V : LinearSubspace n)
    (a : Assignment n) (hdim : subspaceDim V = d)
    (hsub : ∀ x : Assignment n, vecZMod (vecXor x a) ∈ V → x ∈ S) : d ≤ afDim S := by
  classical
  have hdn : d ≤ n := by
    rw [← hdim]
    calc subspaceDim V ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le V
      _ = n := Module.finrank_fin_fun (ZMod 2)
  have hmem : d ∈ (Finset.range (n + 1)).filter (HasAffineOfDim S) :=
    mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hdn), V, a, hdim, hsub⟩
  exact Finset.le_sup (f := id) hmem

/-- Every nonempty `S` contains an affine subspace of dimension `afDim S`. -/
theorem exists_affine_eq_afDim {n : ℕ} {S : Finset (Assignment n)} (hS : S.Nonempty) :
    HasAffineOfDim S (afDim S) := by
  classical
  obtain ⟨a, ha⟩ := hS
  have h0 : HasAffineOfDim S 0 := by
    refine ⟨⊥, a, ?_, fun x hx => ?_⟩
    · dsimp only [subspaceDim]; exact finrank_bot (ZMod 2) (Fin n → ZMod 2)
    · rw [Submodule.mem_bot] at hx
      have hzero : vecXor x a = vecXor a a := by
        apply vecZMod_injective
        rw [hx, vecXor_self]
        rfl
      have hxa : x = a := by
        have := congrArg (fun u => vecXor u a) hzero
        simpa [vecXor_cancel_right, vecXor_self] using this
      exact hxa ▸ ha
  have hne : ((Finset.range (n + 1)).filter (HasAffineOfDim S)).Nonempty :=
    ⟨0, mem_filter.2 ⟨mem_range.2 (Nat.succ_pos n), h0⟩⟩
  obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup _ hne id
  have hd_eq : d = afDim S := hmax.symm
  exact hd_eq ▸ (mem_filter.1 hd).2

/-- Every nonempty `S` contains a projection of dimension `prDim S`. -/
theorem exists_proj_eq_prDim {n : ℕ} {S : Finset (Assignment n)} (hS : S.Nonempty) :
    HasProjOfDim S (prDim S) := by
  classical
  obtain ⟨a, ha⟩ := hS
  have h0 : HasProjOfDim S 0 :=
    ⟨⟨fun i => Sum.inl (a i), fun j => Fin.elim0 j⟩, fun _ => by exact ha⟩
  have hne : ((Finset.range (n + 1)).filter (HasProjOfDim S)).Nonempty :=
    ⟨0, mem_filter.2 ⟨mem_range.2 (Nat.succ_pos n), h0⟩⟩
  obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup _ hne id
  have hd_eq : d = prDim S := hmax.symm
  exact hd_eq ▸ (mem_filter.1 hd).2

/-- Since every projection is an affine subspace of the same dimension, `PR(S) ≤ AF(S)`. -/
theorem prDim_le_afDim {n : ℕ} (S : Finset (Assignment n)) : prDim S ≤ afDim S := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨P, hP⟩ := exists_proj_eq_prDim hS
    refine dim_le_afDim P.toLinearSubspace P.toAffineShift P.subspaceDim_toLinearSubspace ?_
    intro x hx
    obtain ⟨t, rfl⟩ := (P.mem_toLinearSubspace_iff x).1 hx
    exact hP t
  · have hno : ∀ d : ℕ, ¬ HasProjOfDim S d := by
      rintro d ⟨P, hP⟩
      exact hS ⟨P.eval (fun _ => false), hP (fun _ => false)⟩
    have hempty : (Finset.range (n + 1)).filter (HasProjOfDim S) = ∅ :=
      filter_eq_empty_iff.2 fun d _ => hno d
    have hpr0 : prDim S = 0 := by
      dsimp only [prDim]
      convert Finset.sup_empty (f := id)
    rw [hpr0]
    exact Nat.zero_le _

/-! ## Section 3: Affine Subspace VC-Dimension (`Lemma 18`) -/

/-- Helper: every element of `ZMod 2` is `0` or `1`. -/
private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Core of **Lemma 18**: every `d`-dimensional linear subspace `V ⊆ 𝔽₂^n` admits a `d`-element
coordinate subset `L ⊆ Fin n` on which coordinate restriction `V → (L → 𝔽₂)` is bijective. -/
theorem fgt22_lemma18_linear_subspace_shatter_set {n : ℕ} (V : LinearSubspace n) :
    ∃ L : Finset (Fin n), L.card = subspaceDim V ∧
      ∀ f : Fin n → ZMod 2, ∃ v : Fin n → ZMod 2, v ∈ V ∧ ∀ i ∈ L, v i = f i := by
  classical
  -- Take a minimum-cardinality subset `L ⊆ Finset.univ` on which `v ∈ V` is determined uniquely.
  let InjOnSub : Finset (Fin n) → Prop := fun L => ∀ v ∈ V, (∀ i ∈ L, v i = 0) → v = 0
  let cand : Finset (Finset (Fin n)) := Finset.univ.filter InjOnSub
  have huniv_mem : (Finset.univ : Finset (Fin n)) ∈ cand :=
    mem_filter.2 ⟨mem_univ _, fun v _ hv => funext fun i => hv i (mem_univ i)⟩
  obtain ⟨L, hLmem, hLmin⟩ := cand.exists_min_image Finset.card ⟨Finset.univ, huniv_mem⟩
  have hLinj : InjOnSub L := (mem_filter.1 hLmem).2
  -- By minimality of `L`, each `j ∈ L` has a vector `w j ∈ V` equal to `1` at `j` and `0` on `L \ {j}`.
  have hex_basis : ∀ j ∈ L, ∃ w : Fin n → ZMod 2, w ∈ V ∧ w j = 1 ∧ ∀ i ∈ L, i ≠ j → w i = 0 := by
    intro j hjL
    have hnot : ¬ InjOnSub (L.erase j) := by
      intro hinj
      have hcard_lt : (L.erase j).card < L.card := card_erase_lt_of_mem hjL
      have hmem : L.erase j ∈ cand := mem_filter.2 ⟨mem_univ _, hinj⟩
      exact not_lt.2 (hLmin (L.erase j) hmem) hcard_lt
    dsimp only [InjOnSub] at hnot
    push Not at hnot
    obtain ⟨w, hwV, hwErase, hwNe⟩ := hnot
    have hwj_ne : w j ≠ 0 := by
      intro hwj0
      apply hwNe
      apply hLinj w hwV
      intro i hiL
      by_cases hij : i = j
      · exact hij ▸ hwj0
      · exact hwErase i (mem_erase.2 ⟨hij, hiL⟩)
    have hwj1 : w j = 1 := (zmod2_eq_zero_or_one (w j)).resolve_left hwj_ne
    exact ⟨w, hwV, hwj1, fun i hiL hij => hwErase i (mem_erase.2 ⟨hij, hiL⟩)⟩
  -- Surjectivity of coordinate restriction onto `L`: sum `f j • w j` over `j ∈ L`.
  have hsurj : ∀ f : Fin n → ZMod 2, ∃ v : Fin n → ZMod 2, v ∈ V ∧ ∀ i ∈ L, v i = f i := by
    intro f
    let w : Fin n → (Fin n → ZMod 2) := fun j =>
      if hj : j ∈ L then (hex_basis j hj).choose else 0
    have hwV : ∀ j ∈ L, w j ∈ V := fun j hj => by
      simp only [w, hj, ↓reduceDIte]; exact (hex_basis j hj).choose_spec.1
    have hw_diag : ∀ j ∈ L, w j j = 1 := fun j hj => by
      simp only [w, hj, ↓reduceDIte]; exact (hex_basis j hj).choose_spec.2.1
    have hw_off : ∀ j ∈ L, ∀ i ∈ L, i ≠ j → w j i = 0 := fun j hj => by
      simp only [w, hj, ↓reduceDIte]; exact (hex_basis j hj).choose_spec.2.2
    refine ⟨∑ j ∈ L, f j • w j, V.sum_mem fun j hj => V.smul_mem (f j) (hwV j hj), ?_⟩
    intro i hiL
    rw [Finset.sum_apply]
    have hterm : ∀ j ∈ L, (f j • w j) i = if j = i then f i else 0 := by
      intro j hjL
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp only [hw_diag j hjL, mul_one, ↓reduceIte]
      · simp only [hw_off j hjL i hiL (Ne.symm hji), mul_zero, hji, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' L i]
    simp only [hiL, ↓reduceIte]
  -- Cardinality bijection `V ≃ (L → ZMod 2)` yields `L.card = subspaceDim V`.
  let res : V → (L → ZMod 2) := fun v i => v.1 i.1
  have hres_inj : Function.Injective res := by
    intro v₁ v₂ hEq
    apply Subtype.ext
    have hdiff : v₁.1 - v₂.1 ∈ V := V.sub_mem v₁.2 v₂.2
    have hzero : v₁.1 - v₂.1 = 0 := hLinj (v₁.1 - v₂.1) hdiff fun i hiL => by
      have h := congrFun hEq ⟨i, hiL⟩
      dsimp only [res] at h
      simp [h]
    exact sub_eq_zero.1 hzero
  have hres_surj : Function.Surjective res := by
    intro g
    obtain ⟨v, hvV, hvEq⟩ := hsurj fun i => if hi : i ∈ L then g ⟨i, hi⟩ else 0
    refine ⟨⟨v, hvV⟩, funext fun ⟨i, hiL⟩ => ?_⟩
    dsimp only [res]
    simpa [hiL] using hvEq i hiL
  have hcard : Fintype.card V = Fintype.card (L → ZMod 2) :=
    Fintype.card_of_bijective ⟨hres_inj, hres_surj⟩
  rw [card_linearSubspace V, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, ZMod.card 2] at hcard
  have hdim_eq : L.card = subspaceDim V :=
    (Nat.pow_right_injective (by omega : 2 ≤ 2) hcard).symm
  exact ⟨L, hdim_eq, hsurj⟩

/-- Affine coset `a + V` as a finite subset of `Assignment n`. -/
noncomputable def affineCoset {n : ℕ} (V : LinearSubspace n) (a : Assignment n) :
    Finset (Assignment n) :=
  letI := Classical.decPred (fun x : Assignment n => vecZMod (vecXor x a) ∈ V)
  Finset.univ.filter fun x => vecZMod (vecXor x a) ∈ V

/-- Membership characterization for `affineCoset V a`. -/
@[simp] theorem mem_affineCoset {n : ℕ} (V : LinearSubspace n) (a x : Assignment n) :
    x ∈ affineCoset V a ↔ vecZMod (vecXor x a) ∈ V := by
  classical
  simp [affineCoset]

/-- **Lemma 18:** For any affine subspace `S = a + V` (`V : LinearSubspace n`), `VC(S) = dim V`.
More generally, every set `S ⊆ {0, 1}ⁿ` satisfies `afDim S ≤ vcDimAssign S`. -/
theorem fgt22_lemma18_affine_vc_dim {n : ℕ} (V : LinearSubspace n) (a : Assignment n) :
    vcDimAssign (affineCoset V a) = subspaceDim V := by
  classical
  obtain ⟨L, hLcard, hLsurj⟩ := fgt22_lemma18_linear_subspace_shatter_set V
  have hLsh : ShatteredAssign (affineCoset V a) L := by
    intro f
    obtain ⟨v, hvV, hvEq⟩ := hLsurj (vecZMod (vecXor f a))
    let x : Assignment n := vecXor a (zmodToVec v)
    have hxor : vecXor x a = zmodToVec v := by
      dsimp only [x]
      rw [vecXor_comm a (zmodToVec v), vecXor_cancel_right]
    have hz : vecZMod (zmodToVec v) = v := (vecZModEquiv n).right_inv v
    have hxMem : x ∈ affineCoset V a := by
      rw [mem_affineCoset, hxor, hz]
      exact hvV
    refine ⟨x, hxMem, fun i hiL => ?_⟩
    have hxi : vecZMod (vecXor x a) i = vecZMod (vecXor f a) i := by
      rw [hxor, hz]
      exact hvEq i hiL
    have hbool : vecXor x a i = vecXor f a i := by
      dsimp only [vecZMod] at hxi
      cases hx1 : vecXor x a i <;> cases hf1 : vecXor f a i <;> simp [hx1, hf1] at hxi <;> rfl
    dsimp only [vecXor] at hbool
    cases hxi' : x i <;> cases hfi' : f i <;> cases hai' : a i <;>
      simp [hxi', hfi', hai'] at hbool <;> rfl
  have hge : subspaceDim V ≤ vcDimAssign (affineCoset V a) := by
    rw [← hLcard]
    exact (shatteredAssign_iff_shattered.1 hLsh).card_le_vcDim
  have hle : vcDimAssign (affineCoset V a) ≤ subspaceDim V := by
    have haff_card : (affineCoset V a).card = 2 ^ subspaceDim V := by
      rw [← card_linearSubspace V]
      have hbij : (affineCoset V a).card = Fintype.card V := by
        rw [← Finset.card_univ]
        apply Finset.card_bij (fun x hx => ⟨vecZMod (vecXor x a), (mem_affineCoset V a x).1 hx⟩)
        · intro _ _; exact mem_univ _
        · intro x₁ _ x₂ _ hEq
          have h1 : vecZMod (vecXor x₁ a) = vecZMod (vecXor x₂ a) := congrArg Subtype.val hEq
          have h2 : vecXor x₁ a = vecXor x₂ a := vecZMod_injective n h1
          have h3 := congrArg (fun u => vecXor u a) h2
          simpa [vecXor_cancel_right] using h3
        · intro v _
          let x := vecXor a (zmodToVec v.1)
          have hxor : vecXor x a = zmodToVec v.1 := by
            dsimp only [x]; rw [vecXor_comm a _, vecXor_cancel_right]
          have hz : vecZMod (zmodToVec v.1) = v.1 := (vecZModEquiv n).right_inv v.1
          refine ⟨x, (mem_affineCoset V a x).2 (by rw [hxor, hz]; exact v.2),
            Subtype.ext (by dsimp only; rw [hxor, hz])⟩
      exact hbij
    have hne : (assignToFamily (affineCoset V a)).Nonempty := by
      refine assignToFamily_nonempty.2 ⟨a, (mem_affineCoset V a a).2 ?_⟩
      rw [vecXor_self]
      exact V.zero_mem
    obtain ⟨I, hI, hIcard⟩ := FGT22UniversalityZykovCore.exists_shattered_eq_vcDim hne
    have hpow : 2 ^ I.card ≤ 2 ^ subspaceDim V := by
      calc 2 ^ I.card ≤ (assignToFamily (affineCoset V a)).card := hI.two_pow_card_le
        _ = (affineCoset V a).card := card_assignToFamily (affineCoset V a)
        _ = 2 ^ subspaceDim V := haff_card
    have hIle : I.card ≤ subspaceDim V := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hpow
    change vcDim (assignToFamily (affineCoset V a)) ≤ subspaceDim V
    rw [← hIcard]
    exact hIle
  exact le_antisymm hle hge

/-- General corollary of Lemma 18: `AF(S) ≤ VC(S)` for every `S ⊆ {0, 1}ⁿ`. -/
theorem afDim_le_vcDimAssign {n : ℕ} (S : Finset (Assignment n)) :
    afDim S ≤ vcDimAssign S := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨V, a, hdim, hsub⟩ := exists_affine_eq_afDim hS
    have haffSub : assignToFamily (affineCoset V a) ⊆ assignToFamily S := by
      intro A hA
      rcases mem_map.1 hA with ⟨x, hx, rfl⟩
      exact mem_map.2 ⟨x, hsub x ((mem_affineCoset V a x).1 hx), rfl⟩
    have haffNe : (assignToFamily (affineCoset V a)).Nonempty := by
      refine assignToFamily_nonempty.2 ⟨a, (mem_affineCoset V a a).2 ?_⟩
      rw [vecXor_self]; exact V.zero_mem
    obtain ⟨I, hI, hIcard⟩ := FGT22UniversalityZykovCore.exists_shattered_eq_vcDim haffNe
    have hvc : vcDimAssign (affineCoset V a) = subspaceDim V := fgt22_lemma18_affine_vc_dim V a
    calc afDim S = subspaceDim V := hdim.symm
      _ = vcDimAssign (affineCoset V a) := hvc.symm
      _ = I.card := hIcard.symm
      _ ≤ vcDimAssign S := (hI.mono haffSub).card_le_vcDim
  · have hno : ∀ d : ℕ, ¬ HasAffineOfDim S d := by
      rintro d ⟨V, a, _, hsub⟩
      have ha : a ∈ S := hsub a (by rw [vecXor_self]; exact V.zero_mem)
      exact hS ⟨a, ha⟩
    have hempty : (Finset.range (n + 1)).filter (HasAffineOfDim S) = ∅ :=
      filter_eq_empty_iff.2 fun d _ => hno d
    have haf0 : afDim S = 0 := by
      dsimp only [afDim]
      convert Finset.sup_empty (f := id)
    rw [haf0]
    exact Nat.zero_le _

/-! ## Section 4: 4-Case Implication Digraph Construction (`Lemma 16`, `Lemma 17`, `Theorem 19`) -/

/-- Negation of a literal: flips the polarity `val` while preserving the variable `var`. -/
def litNeg {n : ℕ} (l : Lit n) : Lit n :=
  ⟨l.var, !l.val⟩

/-- Literal negation is an involution. -/
@[simp] theorem litNeg_litNeg {n : ℕ} (l : Lit n) : litNeg (litNeg l) = l := by
  cases l with
  | mk v b => simp [litNeg]

/-- A literal `l` holds under assignment `σ` iff `σ l.var = l.val`. -/
def litHolds {n : ℕ} (σ : Assignment n) (l : Lit n) : Prop :=
  σ l.var = l.val

/-- `litHolds σ (litNeg l)` is equivalent to `¬ litHolds σ l`. -/
theorem litHolds_litNeg {n : ℕ} (σ : Assignment n) (l : Lit n) :
    litHolds σ (litNeg l) ↔ ¬ litHolds σ l := by
  dsimp only [litHolds, litNeg]
  cases hσ : σ l.var <;> cases hl : l.val <;> simp

/-- Directed implication edge `u → v` in the implication digraph `D(φ)` of a 2-CNF `φ`:
present iff `{¬u, v} ∈ φ` (covering both binary clauses `{¬u, v}` and unit clauses `{v} = {v, v}`
via `¬v → v`). -/
def ImplEdge {n : ℕ} (φ : CNF n) (u v : Lit n) : Prop :=
  ({litNeg u, v} : Clause n) ∈ φ

/-- Contraposition symmetry of implication edges: `u → v` iff `¬v → ¬u`. -/
theorem implEdge_contrapose {n : ℕ} {φ : CNF n} {u v : Lit n} :
    ImplEdge φ u v ↔ ImplEdge φ (litNeg v) (litNeg u) := by
  dsimp only [ImplEdge]
  rw [litNeg_litNeg, Finset.pair_comm]

/-- Semantic soundness of an implication edge on every satisfying assignment of `φ`. -/
theorem implEdge_sound {n : ℕ} {φ : CNF n} {u v : Lit n} {σ : Assignment n}
    (he : ImplEdge φ u v) (hσ : cnfHolds σ φ) (hu : litHolds σ u) : litHolds σ v := by
  obtain ⟨l, hl, hσl⟩ := hσ {litNeg u, v} he
  rcases mem_insert.1 hl with rfl | hl'
  · exact absurd hσl ((litHolds_litNeg σ u).1.mt (not_not.2 hu))
  · rw [mem_singleton.1 hl'] at hσl
    exact hσl

/-- Reachability `u ⇒* v` in the implication digraph `D(φ)`. -/
def Impl {n : ℕ} (φ : CNF n) (u v : Lit n) : Prop :=
  Relation.ReflTransGen (ImplEdge φ) u v

/-- Reflexivity of `Impl`. -/
theorem impl_refl {n : ℕ} (φ : CNF n) (u : Lit n) : Impl φ u u :=
  Relation.ReflTransGen.refl

/-- Transitivity of `Impl`. -/
theorem impl_trans {n : ℕ} {φ : CNF n} {u v w : Lit n}
    (h1 : Impl φ u v) (h2 : Impl φ v w) : Impl φ u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Contraposition of reachability: `u ⇒* v` iff `¬v ⇒* ¬u`. -/
theorem impl_contrapose {n : ℕ} {φ : CNF n} {u v : Lit n} (h : Impl φ u v) :
    Impl φ (litNeg v) (litNeg u) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.head (implEdge_contrapose.1 hbc) ih

/-- Semantic soundness of reachability on every satisfying assignment of `φ`. -/
theorem impl_sound {n : ℕ} {φ : CNF n} {u v : Lit n} {σ : Assignment n}
    (h : Impl φ u v) (hσ : cnfHolds σ φ) (hu : litHolds σ u) : litHolds σ v := by
  induction h with
  | refl => exact hu
  | @tail b c _ hbc ih => exact implEdge_sound hbc hσ ih

/-- Satisfying a satisfiable 2-CNF `φ` is equivalent to respecting every implication edge of `D(φ)`. -/
theorem cnfHolds_of_implEdge_closed {n : ℕ} {φ : CNF n} (h2 : IsKCNF 2 φ) (hsat : Satisfiable φ)
    {σ : Assignment n} (hclosed : ∀ u v : Lit n, ImplEdge φ u v → litHolds σ u → litHolds σ v) :
    cnfHolds σ φ := by
  obtain ⟨α, hα⟩ := hsat
  intro C hC
  have hCcard : C.card ≤ 2 := h2 C hC
  have hCne : C.Nonempty := by
    obtain ⟨l, hl, _⟩ := hα C hC
    exact ⟨l, hl⟩
  have hCpos : 1 ≤ C.card := Finset.card_pos.2 hCne
  have h12 : C.card = 1 ∨ C.card = 2 := by omega
  rcases h12 with h1 | h2'
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 h1
    have hedge : ImplEdge φ (litNeg w) w := by
      dsimp only [ImplEdge]
      simpa using hC
    by_cases hw : litHolds σ w
    · exact ⟨w, mem_singleton_self w, hw⟩
    · have hnw : litHolds σ (litNeg w) := (litHolds_litNeg σ w).2 hw
      exact ⟨w, mem_singleton_self w, hclosed (litNeg w) w hedge hnw⟩
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.1 h2'
    have hedge : ImplEdge φ (litNeg a) b := by
      dsimp only [ImplEdge]
      simpa using hC
    by_cases ha : litHolds σ a
    · exact ⟨a, mem_insert_self a {b}, ha⟩
    · have hna : litHolds σ (litNeg a) := (litHolds_litNeg σ a).2 ha
      exact ⟨b, mem_insert_of_mem (mem_singleton_self b), hclosed (litNeg a) b hedge hna⟩

/-- **Core 4-Case Implication Digraph Projection Theorem (eliminates `[PSZ00]` black-box):**
For any `2`-CNF `φ`, any `2`-universal subset `I` of `satFinset φ` yields an explicit
`|I|`-dimensional projection `P` contained in `satSet φ`. -/
theorem fgt22_lemma17_implication_digraph_projection {n : ℕ} {φ : CNF n} (h2 : IsKCNF 2 φ)
    {I : Finset (Fin n)} (hI : IsDUniversal (satFinset φ) 2 I) :
    ∃ P : Projection n I.card, P.subsetOf (satSet φ) := by
  classical
  -- Extract a witness `α ∈ satSet φ`.
  have hsatNe : (satSet φ).Nonempty := assignToFamily_nonempty.1 hI.1
  obtain ⟨α, hαmem⟩ := hsatNe
  have hα : cnfHolds α φ := mem_satSet.1 hαmem
  -- No non-trivial implication can connect two literals whose variables lie in `I`.
  have hno_cross : ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ b₁ b₂ : Bool,
      Impl φ ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ → x₁ = x₂ ∧ b₁ = b₂ := by
    intro x₁ hx₁ x₂ hx₂ b₁ b₂ himpl
    by_cases hEq : x₁ = x₂
    · subst hEq
      refine ⟨rfl, ?_⟩
      by_contra hne
      have hb2 : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
      have hsh : ShatteredAssign (satSet φ) {x₁} :=
        shatteredAssign_iff_shattered.2 (hI.2 {x₁} (singleton_subset_iff.2 hx₁) (by simp))
      obtain ⟨σ, hσmem, hσeq⟩ := hsh (fun _ => b₁)
      have h1 : litHolds σ ⟨x₁, b₁⟩ := hσeq x₁ (mem_singleton_self x₁)
      have h2' : litHolds σ ⟨x₁, !b₁⟩ := impl_sound (hb2 ▸ himpl) (mem_satSet.1 hσmem) h1
      dsimp only [litHolds] at h1 h2'
      rw [h1] at h2'
      cases b₁ <;> simp at h2'
    · exfalso
      have hpair_sub : ({x₁, x₂} : Finset (Fin n)) ⊆ I := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz'
        · exact hx₁
        · exact (mem_singleton.1 hz') ▸ hx₂
      have hpair_card : ({x₁, x₂} : Finset (Fin n)).card ≤ 2 := by
        rw [card_pair hEq]
      have hsh : ShatteredAssign (satSet φ) {x₁, x₂} :=
        shatteredAssign_iff_shattered.2 (hI.2 {x₁, x₂} hpair_sub hpair_card)
      obtain ⟨σ, hσmem, hσeq⟩ := hsh (fun z => if z = x₁ then b₁ else !b₂)
      have h1 : litHolds σ ⟨x₁, b₁⟩ := by
        simpa [litHolds] using hσeq x₁ (mem_insert_self x₁ {x₂})
      have h2' : litHolds σ ⟨x₂, b₂⟩ := impl_sound himpl (mem_satSet.1 hσmem) h1
      have h3 : σ x₂ = !b₂ := by
        have hx21 : x₂ ≠ x₁ := Ne.symm hEq
        simpa [hx21] using hσeq x₂ (mem_insert_of_mem (mem_singleton_self x₂))
      dsimp only [litHolds] at h2'
      rw [h3] at h2'
      cases b₂ <;> simp at h2'
  -- Define `toI l` ("`l` implies some literal on `I`") and `fromI l` ("some literal on `I` implies `l`").
  let toI : Lit n → Prop := fun l => ∃ x ∈ I, ∃ b : Bool, Impl φ l ⟨x, b⟩
  let fromI : Lit n → Prop := fun l => ∃ x ∈ I, ∃ b : Bool, Impl φ ⟨x, b⟩ l
  have hto_neg : ∀ l : Lit n, toI (litNeg l) ↔ fromI l := by
    intro l
    constructor
    · rintro ⟨x, hx, b, himp⟩
      refine ⟨x, hx, !b, ?_⟩
      simpa [litNeg] using impl_contrapose himp
    · rintro ⟨x, hx, b, himp⟩
      refine ⟨x, hx, !b, ?_⟩
      simpa [litNeg] using impl_contrapose himp
  have hfrom_neg : ∀ l : Lit n, fromI (litNeg l) ↔ toI l := by
    intro l
    simpa [litNeg_litNeg] using (hto_neg (litNeg l)).symm
  -- In Case 3 (`toI l ∧ fromI l`), the literal on `I` in `l`'s SCC is unique.
  have hscc_uniq : ∀ (l : Lit n) (x₁ : Fin n) (_hx₁ : x₁ ∈ I) (b₁ : Bool)
      (x₂ : Fin n) (_hx₂ : x₂ ∈ I) (b₂ : Bool),
      Impl φ ⟨x₁, b₁⟩ l → Impl φ l ⟨x₂, b₂⟩ → x₁ = x₂ ∧ b₁ = b₂ :=
    fun _ x₁ hx₁ b₁ x₂ hx₂ b₂ h1 h2' => hno_cross x₁ hx₁ x₂ hx₂ b₁ b₂ (impl_trans h1 h2')
  -- Enumerate `I` via `e : Fin I.card ≃ {x // x ∈ I}`.
  let e : Fin I.card ≃ {x // x ∈ I} := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  -- Define the coordinate map of the projection `P : Projection n I.card` using the 4 cases on `⟨v, true⟩`.
  let coordFn : Fin n → Bool ⊕ (Fin I.card × Bool) := fun v =>
    let l : Lit n := ⟨v, true⟩
    if hto : toI l then
      if _hfr : fromI l then
        let x : Fin n := hto.choose
        let hx : x ∈ I := hto.choose_spec.1
        let b : Bool := hto.choose_spec.2.choose
        Sum.inr (e.symm ⟨x, hx⟩, !b)
      else
        Sum.inl false
    else if _hfr : fromI l then
      Sum.inl true
    else
      Sum.inl (α v)
  -- For `v ∈ I`, `⟨v, true⟩` is in its own SCC, so `coordFn v = Sum.inr (e.symm ⟨v, hv⟩, false)`.
  have hcoord_on_I : ∀ (v : Fin n) (hv : v ∈ I),
      coordFn v = Sum.inr (e.symm ⟨v, hv⟩, false) := by
    intro v hv
    have hto : toI ⟨v, true⟩ := ⟨v, hv, true, impl_refl φ ⟨v, true⟩⟩
    have hfr : fromI ⟨v, true⟩ := ⟨v, hv, true, impl_refl φ ⟨v, true⟩⟩
    simp only [coordFn, hto, hfr, ↓reduceDIte]
    have hx_eq : hto.choose = v ∧ hto.choose_spec.2.choose = true := by
      have himp : Impl φ ⟨v, true⟩ ⟨hto.choose, hto.choose_spec.2.choose⟩ :=
        hto.choose_spec.2.choose_spec
      have h := hno_cross v hv hto.choose hto.choose_spec.1 true
        hto.choose_spec.2.choose himp
      exact ⟨h.1.symm, h.2.symm⟩
    have hsub : (⟨hto.choose, hto.choose_spec.1⟩ : {x // x ∈ I}) = ⟨v, hv⟩ :=
      Subtype.ext hx_eq.1
    rw [hsub, hx_eq.2]
    rfl
  let P : Projection n I.card :=
    { coord := coordFn
      surj := fun j => ⟨(e j).1, false, by rw [hcoord_on_I (e j).1 (e j).2, Equiv.symm_apply_apply]⟩ }
  refine ⟨P, fun t => ?_⟩
  rw [mem_satSet]
  let σ : Assignment n := P.eval t
  -- Characterize `litHolds σ l` uniformly across all 4 cases for EVERY literal `l : Lit n`!
  have hlit_case1 : ∀ l : Lit n, toI l → ¬ fromI l → ¬ litHolds σ l := by
    intro l hto hfr
    cases l with
    | mk v val =>
      cases val
      · -- `l = ⟨v, false⟩ = litNeg ⟨v, true⟩`; so `fromI ⟨v, true⟩` and `¬ toI ⟨v, true⟩`.
        have hfr' : fromI ⟨v, true⟩ := (hto_neg ⟨v, true⟩).1 hto
        have hto' : ¬ toI ⟨v, true⟩ := fun h => hfr ((hfrom_neg ⟨v, true⟩).2 h)
        have hval : σ v = true := by
          simp only [σ, P, Projection.eval, coordFn, hto', hfr', ↓reduceDIte]
        simp [litHolds, hval]
      · -- `l = ⟨v, true⟩`.
        have hval : σ v = false := by
          simp only [σ, P, Projection.eval, coordFn, hto, hfr, ↓reduceDIte]
        simp [litHolds, hval]
  have hlit_case2 : ∀ l : Lit n, fromI l → ¬ toI l → litHolds σ l := by
    intro l hfr hto
    have h1 := hlit_case1 (litNeg l) ((hto_neg l).2 hfr) (fun h => hto ((hfrom_neg l).1 h))
    exact not_not.1 ((litHolds_litNeg σ l).2.mt h1)
  have hlit_case3 : ∀ (l : Lit n) (x : Fin n) (hx : x ∈ I) (b : Bool),
      Impl φ l ⟨x, b⟩ → Impl φ ⟨x, b⟩ l → (litHolds σ l ↔ t (e.symm ⟨x, hx⟩) = b) := by
    intro l x hx b h1 h2'
    cases l with
    | mk v val =>
      cases val
      · -- `l = ⟨v, false⟩`, so `⟨v, true⟩ = litNeg l` is in SCC with `⟨x, !b⟩`.
        have h1' : Impl φ ⟨v, true⟩ ⟨x, !b⟩ := by simpa [litNeg] using impl_contrapose h2'
        have h2'' : Impl φ ⟨x, !b⟩ ⟨v, true⟩ := by simpa [litNeg] using impl_contrapose h1
        have hto' : toI ⟨v, true⟩ := ⟨x, hx, !b, h1'⟩
        have hfr' : fromI ⟨v, true⟩ := ⟨x, hx, !b, h2''⟩
        have huniq := hscc_uniq ⟨v, true⟩ x hx (!b) hto'.choose hto'.choose_spec.1
          hto'.choose_spec.2.choose h2'' hto'.choose_spec.2.choose_spec
        have hval : σ v = xor (t (e.symm ⟨x, hx⟩)) b := by
          simp only [σ, P, Projection.eval, coordFn, hto', hfr', ↓reduceDIte]
          have hsub : (⟨hto'.choose, hto'.choose_spec.1⟩ : {z // z ∈ I}) = ⟨x, hx⟩ :=
            Subtype.ext huniq.1.symm
          rw [hsub, ← huniq.2, Bool.not_not]
        dsimp only [litHolds]
        rw [hval]
        cases t (e.symm ⟨x, hx⟩) <;> cases b <;> simp
      · -- `l = ⟨v, true⟩`.
        have hto' : toI ⟨v, true⟩ := ⟨x, hx, b, h1⟩
        have hfr' : fromI ⟨v, true⟩ := ⟨x, hx, b, h2'⟩
        have huniq := hscc_uniq ⟨v, true⟩ x hx b hto'.choose hto'.choose_spec.1
          hto'.choose_spec.2.choose h2' hto'.choose_spec.2.choose_spec
        have hval : σ v = xor (t (e.symm ⟨x, hx⟩)) (!b) := by
          simp only [σ, P, Projection.eval, coordFn, hto', hfr', ↓reduceDIte]
          have hsub : (⟨hto'.choose, hto'.choose_spec.1⟩ : {z // z ∈ I}) = ⟨x, hx⟩ :=
            Subtype.ext huniq.1.symm
          rw [hsub, ← huniq.2]
        dsimp only [litHolds]
        rw [hval]
        cases t (e.symm ⟨x, hx⟩) <;> cases b <;> simp
  have hlit_case4 : ∀ l : Lit n, ¬ toI l → ¬ fromI l → (litHolds σ l ↔ litHolds α l) := by
    intro l hto hfr
    cases l with
    | mk v val =>
      have hto' : ¬ toI ⟨v, true⟩ := by
        cases val
        · exact fun h => hfr ((hfrom_neg ⟨v, true⟩).2 h)
        · exact hto
      have hfr' : ¬ fromI ⟨v, true⟩ := by
        cases val
        · exact fun h => hto ((hto_neg ⟨v, true⟩).2 h)
        · exact hfr
      have hval : σ v = α v := by
        simp only [σ, P, Projection.eval, coordFn, hto', hfr', ↓reduceDIte]
      simp [litHolds, hval]
  -- Verify `σ` respects every implication edge `u → v` across the 4 cases of `u`.
  refine cnfHolds_of_implEdge_closed h2 ⟨α, hα⟩ ?_
  intro u v huv hu
  have huv_impl : Impl φ u v := Relation.ReflTransGen.single huv
  by_cases hto_u : toI u
  · by_cases hfr_u : fromI u
    · -- Case 3 for `u`: `u` lies in the SCC of a unique literal `⟨x, b⟩` on `I`.
      rcases hto_u with ⟨x₁, hx₁, b₁, hu_to⟩
      rcases hfr_u with ⟨x₂, hx₂, b₂, hu_fr⟩
      obtain ⟨rfl, rfl⟩ := hscc_uniq u x₂ hx₂ b₂ x₁ hx₁ b₁ hu_fr hu_to
      have hfr_v : fromI v := ⟨x₂, hx₂, b₂, impl_trans hu_fr huv_impl⟩
      by_cases hto_v : toI v
      · rcases hto_v with ⟨x₃, hx₃, b₃, hv_to⟩
        obtain ⟨rfl, rfl⟩ := hscc_uniq v x₂ hx₂ b₂ x₃ hx₃ b₃ (impl_trans hu_fr huv_impl) hv_to
        have ht_eq : t (e.symm ⟨x₂, hx₂⟩) = b₂ := (hlit_case3 u x₂ hx₂ b₂ hu_to hu_fr).1 hu
        exact (hlit_case3 v x₂ hx₂ b₂ hv_to (impl_trans hu_fr huv_impl)).2 ht_eq
      · exact hlit_case2 v hfr_v hto_v
    · -- Case 1 for `u`: impossible since `litHolds σ u` holds!
      exact absurd hu (hlit_case1 u hto_u hfr_u)
  · by_cases hfr_u : fromI u
    · -- Case 2 for `u`: `fromI v` and `¬toI v` (else `toI u`), so `v` is in Case 2!
      have hfr_v : fromI v := by
        rcases hfr_u with ⟨x, hx, b, hxu⟩
        exact ⟨x, hx, b, impl_trans hxu huv_impl⟩
      have hto_v : ¬ toI v := by
        rintro ⟨x, hx, b, hvx⟩
        exact hto_u ⟨x, hx, b, impl_trans huv_impl hvx⟩
      exact hlit_case2 v hfr_v hto_v
    · -- Case 4 for `u`: `litHolds α u`, hence `litHolds α v`, and `¬toI v`, so `v` is Case 2 or 4!
      have hαu : litHolds α u := (hlit_case4 u hto_u hfr_u).1 hu
      have hαv : litHolds α v := implEdge_sound huv hα hαu
      have hto_v : ¬ toI v := by
        rintro ⟨x, hx, b, hvx⟩
        exact hto_u ⟨x, hx, b, impl_trans huv_impl hvx⟩
      by_cases hfr_v : fromI v
      · exact hlit_case2 v hfr_v hto_v
      · exact (hlit_case4 v hto_v hfr_v).2 hαv

/-- **`Lemma 17` (`U₂ ≤ PR`):** For any 2-CNF `φ`, `uDimAssign (satSet φ) 2 ≤ prDim (satSet φ)`. -/
theorem uDimAssign_le_prDim_of_twoCNF {n : ℕ} {φ : CNF n} (h2 : IsKCNF 2 φ) :
    uDimAssign (satSet φ) 2 ≤ prDim (satSet φ) := by
  by_cases hsat : (satSet φ).Nonempty
  · have hFne : (satFinset φ).Nonempty := assignToFamily_nonempty.2 hsat
    obtain ⟨I, hI, hIcard⟩ := FGT22UniversalityZykovCore.exists_maxCardSatisfying
      (P := IsDUniversal (satFinset φ) 2)
      ⟨∅, hFne, fun J hJ _ => by rw [subset_empty.1 hJ]; exact shattered_empty_iff.2 hFne⟩
    obtain ⟨P, hP⟩ := fgt22_lemma17_implication_digraph_projection h2 hI
    have hle : I.card ≤ prDim (satSet φ) := P.dim_le_prDim hP
    change FGT22UniversalityZykovCore.maxCardSatisfying (IsDUniversal (satFinset φ) 2) ≤
      prDim (satSet φ)
    rw [← hIcard]
    exact hle
  · have hFempty : satFinset φ = ∅ := not_nonempty_iff_eq_empty.1 (fun h =>
      hsat (assignToFamily_nonempty.1 h))
    have hno : ∀ I : Finset (Fin n), ¬ IsDUniversal (satFinset φ) 2 I := fun I hI =>
      Finset.not_nonempty_empty (hFempty ▸ hI.1)
    have hu0 : uDimAssign (satSet φ) 2 = 0 :=
      FGT22UniversalityZykovCore.maxCardSatisfying_eq_zero hno
    rw [hu0]
    exact Nat.zero_le _

/-- **Theorem 19 (Four-Way Dimension Equality for 2-CNFs — also subsuming Lemmas 16 & 17):**
For every `2`-CNF formula `φ` on `n` variables (including `VC ∈ {0, 1}` via repaired `IsDUniversal`),
`AF(sat(φ)) = VC(sat(φ)) = PR(sat(φ)) = U₂(sat(φ))`. -/
theorem fgt22_theorem19_twocnf_dim_eq {n : ℕ} {φ : CNF n} (h2 : IsKCNF 2 φ) :
    afDim (satSet φ) = vcDimAssign (satSet φ) ∧
    vcDimAssign (satSet φ) = prDim (satSet φ) ∧
    prDim (satSet φ) = uDimAssign (satSet φ) 2 := by
  have h1 : prDim (satSet φ) ≤ afDim (satSet φ) := prDim_le_afDim (satSet φ)
  have h2' : afDim (satSet φ) ≤ vcDimAssign (satSet φ) := afDim_le_vcDimAssign (satSet φ)
  have h3 : vcDimAssign (satSet φ) ≤ uDimAssign (satSet φ) 2 :=
    vcDimAssign_le_uDimAssign (satSet φ) 2
  have h4 : uDimAssign (satSet φ) 2 ≤ prDim (satSet φ) := uDimAssign_le_prDim_of_twoCNF h2
  exact ⟨by omega, by omega, by omega⟩

/-- **`Lemma 16` (`PSZ00`, proved directly via Lemma 17):** `PR(sat(φ)) = VC(sat(φ))` for every
2-CNF `φ`. -/
theorem fgt22_lemma16_twocnf_pr_eq_vc {n : ℕ} {φ : CNF n} (h2 : IsKCNF 2 φ) :
    prDim (satSet φ) = vcDimAssign (satSet φ) :=
  (fgt22_theorem19_twocnf_dim_eq h2).2.1.symm

/-- **`Lemma 17` (Repaired):** `VC(sat(φ)) = U₂(sat(φ))` for every 2-CNF `φ` (including
`VC ∈ {0, 1}`). -/
theorem fgt22_lemma17_twocnf_vc_eq_u2 {n : ℕ} {φ : CNF n} (h2 : IsKCNF 2 φ) :
    vcDimAssign (satSet φ) = uDimAssign (satSet φ) 2 :=
  (fgt22_theorem19_twocnf_dim_eq h2).2.1.trans (fgt22_theorem19_twocnf_dim_eq h2).2.2

/-- **Lemma 20 (Tight 2-CNF Satisfying-Assignment Bound via `PR`):**
For every `2`-CNF `φ` in `n` variables and any upper bound `d ≥ 1` with `prDim (satSet φ) ≤ d`:
`|sat(φ)| ≤ k(T_{n, d})`, `d ^ d * |sat(φ)| ≤ (n + d) ^ d`, and
`(|sat(φ)| : ℝ) ≤ (n / d + 1) ^ d`. -/
theorem fgt22_lemma20_twocnf_size_bound {n d : ℕ} (hd : 1 ≤ d) {φ : CNF n} (h2 : IsKCNF 2 φ)
    (hpr : prDim (satSet φ) ≤ d) :
    (satSet φ).card ≤ turanCliqueCount n d ∧
    d ^ d * (satSet φ).card ≤ (n + d) ^ d ∧
    ((satSet φ).card : ℝ) ≤ ((n : ℝ) / (d : ℝ) + 1) ^ d := by
  have hu : uDim (satFinset φ) 2 ≤ d := by
    have heq := (fgt22_theorem19_twocnf_dim_eq h2).2.2
    change uDimAssign (satSet φ) 2 ≤ d
    omega
  simpa [card_satFinset] using fgt22_theorem7_family_bound hd hu

/-- Degenerate `PR = 0` companion to Lemma 20: any `2`-CNF with `prDim (satSet φ) = 0` has at
most `1` satisfying assignment. -/
theorem fgt22_lemma20_twocnf_pr_zero {n : ℕ} {φ : CNF n} (h2 : IsKCNF 2 φ)
    (hpr : prDim (satSet φ) = 0) : (satSet φ).card ≤ 1 := by
  have hu : uDim (satFinset φ) 2 = 0 := by
    have heq := (fgt22_theorem19_twocnf_dim_eq h2).2.2
    change uDimAssign (satSet φ) 2 = 0
    omega
  simpa [card_satFinset] using card_le_one_of_uDim_eq_zero (by omega : 1 ≤ 2) hu

/-- Explicit `2`-CNF formula `φ₀ = (x₀ ∨ x₁) ∧ (¬x₁ ∨ x₂) ∧ (¬x₂ ∨ ¬x₃)` on `Fin 4` witnessing the
`[FGT22-E1]` verbatim Definition 3 failure at `VC = 1`. -/
def fgt22E1TwoCNF : CNF 4 :=
  { {⟨0, true⟩, ⟨1, true⟩},
    {⟨1, false⟩, ⟨2, true⟩},
    {⟨2, false⟩, ⟨3, false⟩} }

/-- `fgt22E1TwoCNF` is a `2`-CNF whose satisfying set system equals `fgt22E1Family`. -/
theorem fgt22E1TwoCNF_spec :
    IsKCNF 2 fgt22E1TwoCNF ∧
    satFinset fgt22E1TwoCNF = fgt22E1Family := by
  refine ⟨?_, ?_⟩
  · intro C hC
    simp only [fgt22E1TwoCNF, mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;> exact card_le_two
  · ext S
    rw [satFinset, assignToFamily, mem_map]
    have hiff : (∃ σ ∈ satSet fgt22E1TwoCNF, (assignmentToFinset 4).toEmbedding σ = S) ↔
        cnfHolds ((assignmentToFinset 4).symm S) fgt22E1TwoCNF := by
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        have h1 : (assignmentToFinset 4).symm ((assignmentToFinset 4) σ) = σ :=
          (assignmentToFinset 4).left_inv σ
        dsimp only [Equiv.toEmbedding_apply]
        rw [h1]
        exact mem_satSet.1 hσ
      · intro h
        exact ⟨(assignmentToFinset 4).symm S, mem_satSet.2 h, (assignmentToFinset 4).right_inv S⟩
    rw [hiff]
    have hcnf : ∀ σ : Assignment 4, cnfHolds σ fgt22E1TwoCNF ↔
        (σ 0 = true ∨ σ 1 = true) ∧ (σ 1 = false ∨ σ 2 = true) ∧ (σ 2 = false ∨ σ 3 = false) := by
      intro σ
      simp only [cnfHolds, clauseHolds, fgt22E1TwoCNF, mem_insert, mem_singleton,
        forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, exists_eq]
    rw [hcnf]
    have hmemS : ∀ i : Fin 4, (assignmentToFinset 4).symm S i = decide (i ∈ S) := fun _ => rfl
    simp only [hmemS, decide_eq_true_eq, decide_eq_false_iff_not, fgt22E1Family, mem_insert,
      mem_singleton]
    have hext : ∀ T : Finset (Fin 4), S = T ↔
        (((0 : Fin 4) ∈ S ↔ (0 : Fin 4) ∈ T) ∧ ((1 : Fin 4) ∈ S ↔ (1 : Fin 4) ∈ T) ∧
         ((2 : Fin 4) ∈ S ↔ (2 : Fin 4) ∈ T) ∧ ((3 : Fin 4) ∈ S ↔ (3 : Fin 4) ∈ T)) := by
      intro T
      constructor
      · rintro rfl; simp
      · rintro ⟨h0, h1, h2, h3⟩
        ext i; fin_cases i <;> assumption
    simp only [hext, mem_insert, mem_singleton]
    have hfin : ∀ a b : Fin 4, a = b ↔ a.val = b.val := fun _ _ => Fin.ext_iff
    simp only [hfin]
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
      simp [h0, h1, h2, h3]

/-- Full 2-CNF `[FGT22-E1]` witness: `φ₀` is a `2`-CNF with `|sat(φ₀)| = 5 = k(T_{4, 1})`,
`AF = VC = PR = U₂ = 1`, whereas verbatim Definition 3 gives `U₂^{raw}(sat(φ₀)) = 0 ≠ 1`. -/
theorem fgt22_e1_twocnf_vc1_counterexample :
    IsKCNF 2 fgt22E1TwoCNF ∧
    (satSet fgt22E1TwoCNF).card = 5 ∧
    (satSet fgt22E1TwoCNF).card = turanCliqueCount 4 1 ∧
    afDim (satSet fgt22E1TwoCNF) = 1 ∧
    vcDimAssign (satSet fgt22E1TwoCNF) = 1 ∧
    prDim (satSet fgt22E1TwoCNF) = 1 ∧
    uDimAssign (satSet fgt22E1TwoCNF) 2 = 1 ∧
    uDimRaw (satFinset fgt22E1TwoCNF) 2 = 0 := by
  have hspec := fgt22E1TwoCNF_spec
  have he1 := FGT22UniversalityZykovCore.fgt22_e1_raw_def3_vc1_counterexample
  have h19 := fgt22_theorem19_twocnf_dim_eq hspec.1
  have hcard : (satSet fgt22E1TwoCNF).card = 5 := by
    rw [← card_satFinset, hspec.2]
    exact he1.1
  have hvc : vcDimAssign (satSet fgt22E1TwoCNF) = 1 := by
    change vcDim (satFinset fgt22E1TwoCNF) = 1
    rw [hspec.2]
    exact he1.2.1
  have hraw : uDimRaw (satFinset fgt22E1TwoCNF) 2 = 0 := by
    rw [hspec.2]
    exact he1.2.2.1
  have hturan : turanCliqueCount 4 1 = 5 := by decide
  refine ⟨hspec.1, hcard, hcard.trans hturan.symm, by omega, hvc, by omega, by omega, hraw⟩

end PNP.FGT22TwoCNFProjectionCore

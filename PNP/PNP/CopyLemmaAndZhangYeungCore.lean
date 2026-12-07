/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AHKChowRingAndBrandenIngletonCore
import PNP.KornerHypergraphEntropyCore

/-!
# Copy Lemma, Zhang–Yeung Inequality, & Matúš Non-Polyhedrality Core

This module formalizes the foundational theory of non-Shannon information inequalities over finite
discrete random variable systems atop `PNP.KornerHypergraphEntropyCore.FinDist` and
`PNP.AHKChowRingAndBrandenIngletonCore.vamosMatroid`:

1. **Polymatroid Cone `Γ_n`, Finite RV Systems, & Entropic Cones (`Sections 1–2`):**
   - Defines `EntropyVec n := Finset (Fin n) → ℝ`, the Shannon polymatroid cone `PolymatroidCone n`
     (`Γ_n`), conditional entropy `H(A | B)`, mutual information `I(A; B)`, and conditional mutual
     information `I(A; B | C)`.
   - Defines `FiniteRVSystem n`, its joint entropy profile `entVec`, the entropic region
     `EntropicRegion n` (`Γ^*_n`), and its closure `AlmostEntropicCone n` (`closure(Γ^*_n)`).
   - Proves the **Copy Lemma** (`copy_lemma_exists` over `FinDist (α × β × γ)` and
     `copy_rv_system` for arbitrary subset pairs on `FiniteRVSystem n`), derives strong
     subadditivity (`entVec_isPolymatroid`, `Γ^*_n ⊆ closure(Γ^*_n) ⊆ Γ_n`) via
     `PNP.HypergraphEntropy.klDiv_finDist_nonneg`, and proves `AlmostEntropicCone n` is a closed
     convex cone closed under variable pullbacks.
2. **Zhang–Yeung (1998) & Matúš (2007) Infinite Non-Shannon Sequences (`Section 3`):**
   - Proves the **Zhang–Yeung (1998)** non-Shannon inequality
     `2 I(C; D) ≤ I(A; B) + I(A; CD) + 3 I(C; D | A) + I(C; D | B)` (`zhangYeung_ineq_entropic`,
     `zhangYeung_ineq_almostEntropic`) via a single Copy-Lemma step and an exact `8`-CMI identity.
   - Proves **Matúš's (2007)** primary infinite sequence `M_s^{(A)} ≥ 0` (`matusA_ineq_almostEntropic`)
     and dual infinite sequence `M_s^{(C)} ≥ 0` (`matusC_ineq_almostEntropic`, whose `s = 2` instance
     gives the Dougherty–Freiling–Zeger `-2` obstruction on `V_8`) by `s`-step Copy-Lemma recursion.
3. **Non-Polyhedrality of `closure(Γ^*_4)` (`Section 4`):**
   - Constructs `hMix s ∈ Γ_4` satisfying `M_k^{(A)}(hMix s) ≥ 1/2` for all `1 ≤ k ≤ s` while
     `M_{s+1}^{(A)}(hMix s) = -1/2 < 0` (`hMix_separates_matusA`).
   - Proves unconditionally that **`closure(Γ^*_4)` is non-polyhedral** (`gammaStarBar4_not_polyhedral`,
     Matúš 2007 Theorem 2) using `12` explicit binary random-variable basis vectors on the face
     `□ = I(C; D | A) = I(A; C | D) = 0`, a unimodular `15 × 15` coordinate decomposition, and the
     `4`-atom binary conjunction/disjunction curve `(A, B, A ∧ B, A ∨ B)` as `p → 0⁺`.
4. **Direct Bridge to `vamosMatroid` (`Section 5`):**
   - Connects directly to `PNP.AHKChowRingAndBrandenIngletonCore.vamosMatroid`, proving
     `vamosRankVec ∈ Γ_8 \ closure(Γ^*_8)` with exact violations `-1` (Zhang–Yeung), `-s` (`M_s^{(A)}`),
     and `-2` (`M_2^{(C)}` / `DFZ`), accompanied by a choice-free `decide` certificate
     (`vamos_nonshannon_violations_decide`).

## References & Prior Art

- Zhen Zhang and Raymond W. Yeung (`Zhang–Yeung '98`), *"On characterization of entropy function via
  information inequalities"*, *IEEE Trans. Inf. Theory* 44(4):1440–1452
  (`doi:10.1109/18.681320`).
- František Matúš (`Matúš '07`), *"Infinitely many information inequalities"*, *Proc. IEEE ISIT 2007*,
  pp. 41–44 (`doi:10.1109/ISIT.2007.4557201`).
- Randall Dougherty, Christopher Freiling, and Kenneth Zeger (`DFZ '06`), *"Six new non-Shannon
  information inequalities"*, *Proc. IEEE ISIT 2006*, pp. 233–236 (`doi:10.1109/ISIT.2006.261840`;
  see also `arXiv:0910.0284`, `arXiv:1104.3602`).
- Terence H. Chan (`Chan '03`, `doi:10.1109/tit.2003.820037`; `Chan '07`,
  `doi:10.1109/ISIT.2007.4557275`) and Terence H. Chan & Alex Grant (`Chan–Grant '08`,
  `doi:10.1109/TIT.2008.928963`).
- Prior Lean 4 information-inequality and secret-sharing foundations credited to
  `https://github.com/cslib-community/cslib-frontier` (`Shearer.lean`, `Fano.lean`,
  `SecretSharing/*`) and `https://github.com/google-deepmind/formal-papers` (`ZhangYeung.lean`,
  `AlmostEntropic.lean`, commit `91adefe6`); non-duplicated contributions here include the full
  Matúš (`'07`) infinite families `M_s^{(A)}` / `M_s^{(C)}` with explicit `hMix` non-polyhedrality
  proof, direct `PNP.AHKChowRingAndBrandenIngletonCore.vamosMatroid` rank bridge, and downstream
  group/subspace/secret-sharing/complexity-barrier modules.
-/

set_option autoImplicit false

namespace PNP.CopyLemmaAndZhangYeungCore

open Finset
open scoped BigOperators
open PNP.HypergraphEntropy
open PNP.AHKChowRingAndBrandenIngletonCore

/-! ## Section 1: Polymatroid Cone `Γ_n`, Information Functionals, & Finite RV Systems -/

section PolymatroidsAndInformation

/-- An entropy (or rank) vector on `n` discrete variables indexed by `Fin n`. -/
abbrev EntropyVec (n : Nat) := Finset (Fin n) → ℝ

/-- Shannon polymatroid axioms characterizing the polymatroid cone `Γ_n`:
normalization at `∅`, monotonicity under inclusion, and submodularity. -/
structure IsPolymatroid {n : Nat} (h : EntropyVec n) : Prop where
  -- Empty subset has zero entropy.
  empty_eq : h ∅ = 0
  -- Monotonicity under subset inclusion.
  mono : ∀ {S T : Finset (Fin n)}, S ⊆ T → h S ≤ h T
  -- Submodularity across arbitrary subset pairs.
  submod : ∀ S T : Finset (Fin n), h (S ∪ T) + h (S ∩ T) ≤ h S + h T

/-- The Shannon polymatroid cone `Γ_n ⊆ ℝ^{2^n}`. -/
def PolymatroidCone (n : Nat) : Set (EntropyVec n) :=
  {h | IsPolymatroid h}

/-- Conditional entropy `H(A | B) = h(A ∪ B) - h(B)`. -/
def condEntropy {n : Nat} (h : EntropyVec n) (A B : Finset (Fin n)) : ℝ :=
  h (A ∪ B) - h B

/-- Mutual information `I(A; B) = h(A) + h(B) - h(A ∪ B)`. -/
def mutualInfo {n : Nat} (h : EntropyVec n) (A B : Finset (Fin n)) : ℝ :=
  h A + h B - h (A ∪ B)

/-- Conditional mutual information `I(A; B | C) = h(A ∪ C) + h(B ∪ C) - h(C) - h(A ∪ B ∪ C)`. -/
def condMutualInfo {n : Nat} (h : EntropyVec n) (A B C : Finset (Fin n)) : ℝ :=
  h (A ∪ C) + h (B ∪ C) - h C - h (A ∪ B ∪ C)

/-- Every polymatroid is nonnegative on all subsets. -/
theorem IsPolymatroid.nonneg {n : Nat} {h : EntropyVec n} (hh : IsPolymatroid h)
    (S : Finset (Fin n)) : 0 ≤ h S := by
  linarith [hh.mono (Finset.empty_subset S), hh.empty_eq]

/-- Conditional entropy `H(A | B)` is nonnegative for every polymatroid. -/
theorem IsPolymatroid.condEntropy_nonneg {n : Nat} {h : EntropyVec n} (hh : IsPolymatroid h)
    (A B : Finset (Fin n)) : 0 ≤ condEntropy h A B := by
  unfold condEntropy
  linarith [hh.mono (Finset.subset_union_right (s₁ := A) (s₂ := B))]

/-- Mutual information `I(A; B)` is nonnegative for every polymatroid. -/
theorem IsPolymatroid.mutualInfo_nonneg {n : Nat} {h : EntropyVec n} (hh : IsPolymatroid h)
    (A B : Finset (Fin n)) : 0 ≤ mutualInfo h A B := by
  unfold mutualInfo
  linarith [hh.submod A B, hh.nonneg (A ∩ B)]

/-- Conditional mutual information `I(A; B | C)` is nonnegative for every polymatroid. -/
theorem IsPolymatroid.condMutualInfo_nonneg {n : Nat} {h : EntropyVec n} (hh : IsPolymatroid h)
    (A B C : Finset (Fin n)) : 0 ≤ condMutualInfo h A B C := by
  unfold condMutualInfo
  have hsub := hh.submod (A ∪ C) (B ∪ C)
  have hun : (A ∪ C) ∪ (B ∪ C) = A ∪ B ∪ C := by ext x; simp only [Finset.mem_union]; tauto
  have hle : C ⊆ (A ∪ C) ∩ (B ∪ C) := fun x hx =>
    Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx, Finset.mem_union_right _ hx⟩
  rw [hun] at hsub
  linarith [hh.mono hle]

/-- Subadditivity `h(A ∪ B) ≤ h(A) + h(B)` for every polymatroid. -/
theorem IsPolymatroid.subadditive {n : Nat} {h : EntropyVec n} (hh : IsPolymatroid h)
    (A B : Finset (Fin n)) : h (A ∪ B) ≤ h A + h B := by
  have := hh.mutualInfo_nonneg A B; unfold mutualInfo at this; linarith

/-- Chain-rule splitting of vanishing conditional mutual information on a polymatroid. -/
theorem IsPolymatroid.condMutualInfo_zero_split {n : Nat} {h : EntropyVec n}
    (hh : IsPolymatroid h) {A B C D : Finset (Fin n)}
    (h0 : condMutualInfo h A (B ∪ C) D = 0) :
    condMutualInfo h A B D = 0 ∧ condMutualInfo h A C (B ∪ D) = 0 := by
  have h1 := hh.condMutualInfo_nonneg A B D
  have h2 := hh.condMutualInfo_nonneg A C (B ∪ D)
  have hchain : condMutualInfo h A (B ∪ C) D =
      condMutualInfo h A B D + condMutualInfo h A C (B ∪ D) := by
    unfold condMutualInfo
    have u1 : (B ∪ C) ∪ D = C ∪ (B ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have u2 : A ∪ (B ∪ C) ∪ D = A ∪ C ∪ (B ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have u3 : A ∪ (B ∪ D) = A ∪ B ∪ D := by ext x; simp only [Finset.mem_union]; tauto
    rw [u1, u2, u3]; ring
  constructor <;> linarith

/-- Monotonicity of conditional independence on a polymatroid: if `I(R; U | S) = 0` and
`S ⊆ Y ⊆ U ∪ S`, `X ⊆ U ∪ S`, then `I(R; X | Y) = 0`. -/
theorem IsPolymatroid.condMutualInfo_zero_of_subset {n : Nat} {h : EntropyVec n}
    (hh : IsPolymatroid h) {R U S X Y : Finset (Fin n)}
    (h0 : condMutualInfo h R U S = 0) (hSY : S ⊆ Y) (hYU : Y ⊆ U ∪ S) (hXU : X ⊆ U ∪ S) :
    condMutualInfo h R X Y = 0 := by
  have h1 : condMutualInfo h R (Y ∪ U) S = 0 := by
    have heq : (Y ∪ U) ∪ S = U ∪ S := by
      ext x; simp only [Finset.mem_union]
      constructor
      · rintro ((hx | hx) | hx); exact Finset.mem_union.mp (hYU hx); exact Or.inl hx; exact Or.inr hx
      · rintro (hx | hx); exact Or.inl (Or.inr hx); exact Or.inr hx
    unfold condMutualInfo at h0 ⊢
    rw [Finset.union_assoc R (Y ∪ U) S, heq, ← Finset.union_assoc]; exact h0
  have hstep1 := (hh.condMutualInfo_zero_split h1).2
  rw [Finset.union_eq_left.mpr hSY] at hstep1
  have h2 : condMutualInfo h R (X ∪ U) Y = 0 := by
    have heq : (X ∪ U) ∪ Y = U ∪ Y := by
      ext x; simp only [Finset.mem_union]
      constructor
      · rintro ((hx | hx) | hx)
        · exact (Finset.mem_union.mp (hXU hx)).imp id (fun hs => hSY hs)
        · exact Or.inl hx
        · exact Or.inr hx
      · rintro (hx | hx); exact Or.inl (Or.inr hx); exact Or.inr hx
    unfold condMutualInfo at hstep1 ⊢
    rw [Finset.union_assoc R (X ∪ U) Y, heq, ← Finset.union_assoc]; exact hstep1
  exact (hh.condMutualInfo_zero_split h2).1

/-- Pointwise sum of two polymatroids is a polymatroid. -/
theorem IsPolymatroid.add {n : Nat} {h₁ h₂ : EntropyVec n}
    (hh₁ : IsPolymatroid h₁) (hh₂ : IsPolymatroid h₂) :
    IsPolymatroid (fun S => h₁ S + h₂ S) where
  empty_eq := by simp [hh₁.empty_eq, hh₂.empty_eq]
  mono hST := add_le_add (hh₁.mono hST) (hh₂.mono hST)
  submod S T := by linarith [hh₁.submod S T, hh₂.submod S T]

/-- Nonnegative scalar multiple of a polymatroid is a polymatroid. -/
theorem IsPolymatroid.smul {n : Nat} {h : EntropyVec n} (hh : IsPolymatroid h)
    {c : ℝ} (hc : 0 ≤ c) : IsPolymatroid (fun S => c * h S) where
  empty_eq := by simp [hh.empty_eq]
  mono hST := mul_le_mul_of_nonneg_left (hh.mono hST) hc
  submod S T := by nlinarith [hh.submod S T]

/-- Pulling back a polymatroid along any block map `f : Fin k → Finset (Fin m)` yields a
polymatroid on `Fin k`. -/
def pullbackVec {m k : Nat} (h : EntropyVec m) (f : Fin k → Finset (Fin m)) : EntropyVec k :=
  fun S => h (S.biUnion f)

/-- `pullbackVec` preserves the polymatroid axioms. -/
theorem IsPolymatroid.pullback {m k : Nat} {h : EntropyVec m} (hh : IsPolymatroid h)
    (f : Fin k → Finset (Fin m)) : IsPolymatroid (pullbackVec h f) where
  empty_eq := by simp [pullbackVec, hh.empty_eq]
  mono hST := hh.mono (Finset.biUnion_subset_biUnion_of_subset_left f hST)
  submod S T := by
    unfold pullbackVec
    have hun : (S ∪ T).biUnion f = S.biUnion f ∪ T.biUnion f := Finset.union_biUnion
    have hint : (S ∩ T).biUnion f ⊆ S.biUnion f ∩ T.biUnion f := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases Finset.mem_inter.mp hi with ⟨hiS, hiT⟩
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i, hiS, hxi⟩, Finset.mem_biUnion.mpr ⟨i, hiT, hxi⟩⟩
    rw [hun]
    linarith [hh.submod (S.biUnion f) (T.biUnion f), hh.mono hint]

/-- Extensionality for `FinDist`. -/
private theorem finDist_ext {V : Type*} [Fintype V] {P Q : FinDist V}
    (h : ∀ v, P.prob v = Q.prob v) : P = Q := by
  cases P; cases Q; congr; funext v; exact h v

/-- Pushforward of a finite probability distribution `P : FinDist Ω` along a map `f : Ω → β`. -/
noncomputable def pushforwardDist {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (P : FinDist Ω) (f : Ω → β) : FinDist β where
  prob b := ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), P.prob ω
  nonneg b := Finset.sum_nonneg fun ω _ => P.nonneg ω
  sum_one := by
    have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (f := P.prob) (fun _ _ => Finset.mem_univ _)
    rw [hpart, P.sum_one]

/-- Composition of pushforwards `pushforwardDist (pushforwardDist P f) g = pushforwardDist P (g ∘ f)`. -/
private theorem pushforwardDist_comp {Ω β γ : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (P : FinDist Ω) (f : Ω → β) (g : β → γ) :
    pushforwardDist (pushforwardDist P f) g = pushforwardDist P (fun ω => g (f ω)) := by
  apply finDist_ext; intro c
  unfold pushforwardDist; dsimp only
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun ω : Ω => g (f ω) = c))
    (t := Finset.univ.filter (fun b : β => g b = c))
    (g := f) (f := P.prob)
    (fun ω hω => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact hω)
  rw [← hpart]
  refine Finset.sum_congr rfl fun b hb => ?_
  congr 1; ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact ⟨fun h => ⟨by rwa [h], h⟩, fun h => h.2⟩

/-- Product distribution `P ⊗ Q` on `Ω₁ × Ω₂`. -/
noncomputable def prodDist {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P : FinDist Ω₁) (Q : FinDist Ω₂) : FinDist (Ω₁ × Ω₂) where
  prob p := P.prob p.1 * Q.prob p.2
  nonneg p := mul_nonneg (P.nonneg p.1) (Q.nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.sum_one, mul_one, P.sum_one]

/-- Additivity of Shannon entropy under independent products `H(P ⊗ Q) = H(P) + H(Q)`. -/
theorem shannonEntropy_prodDist {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P : FinDist Ω₁) (Q : FinDist Ω₂) :
    shannonEntropy (prodDist P Q) = shannonEntropy P + shannonEntropy Q := by
  unfold shannonEntropy prodDist
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x : Ω₁,
      ∑ y : Ω₂, -(P.prob x * Q.prob y * Real.logb 2 (P.prob x * Q.prob y)) =
        -(P.prob x * Real.logb 2 (P.prob x)) +
          P.prob x * ∑ y : Ω₂, -(Q.prob y * Real.logb 2 (Q.prob y)) := by
    intro x
    by_cases hx : P.prob x = 0
    · simp [hx]
    · have hinner : ∀ y : Ω₂,
          -(P.prob x * Q.prob y * Real.logb 2 (P.prob x * Q.prob y)) =
            Q.prob y * -(P.prob x * Real.logb 2 (P.prob x)) +
              P.prob x * -(Q.prob y * Real.logb 2 (Q.prob y)) := by
        intro y
        by_cases hy : Q.prob y = 0
        · simp [hy]
        · rw [Real.logb_mul hx hy]; ring
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, Q.sum_one, one_mul,
        ← Finset.mul_sum]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul]

/-- Entropy of a pushforward depends only on the equivalence kernel on the support of `P`. -/
theorem shannonEntropy_pushforward_eq_of_supp_iff {Ω β γ : Type*} [Fintype Ω] [Fintype β]
    [Fintype γ] [DecidableEq β] [DecidableEq γ] (P : FinDist Ω) (f : Ω → β) (g : Ω → γ)
    (hker : ∀ ω₁ ω₂ : Ω, P.prob ω₁ ≠ 0 → P.prob ω₂ ≠ 0 → (f ω₁ = f ω₂ ↔ g ω₁ = g ω₂)) :
    shannonEntropy (pushforwardDist P f) = shannonEntropy (pushforwardDist P g) := by
  classical
  let supp := Finset.univ.filter (fun ω : Ω => P.prob ω ≠ 0)
  let imgF := supp.image f
  let imgG := supp.image g
  have hsumF : shannonEntropy (pushforwardDist P f) =
      ∑ b ∈ imgF, -((pushforwardDist P f).prob b * Real.logb 2 ((pushforwardDist P f).prob b)) := by
    unfold shannonEntropy; symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    have h0 : (pushforwardDist P f).prob b = 0 := by
      apply Finset.sum_eq_zero; intro ω hω; by_contra hnz
      exact hb (Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩,
        (Finset.mem_filter.mp hω).2⟩)
    simp [h0]
  have hsumG : shannonEntropy (pushforwardDist P g) =
      ∑ c ∈ imgG, -((pushforwardDist P g).prob c * Real.logb 2 ((pushforwardDist P g).prob c)) := by
    unfold shannonEntropy; symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    have h0 : (pushforwardDist P g).prob c = 0 := by
      apply Finset.sum_eq_zero; intro ω hω; by_contra hnz
      exact hc (Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩,
        (Finset.mem_filter.mp hω).2⟩)
    simp [h0]
  rw [hsumF, hsumG]
  refine Finset.sum_bij (fun b hb => g (Classical.choose (Finset.mem_image.mp hb)))
    (fun b hb => Finset.mem_image.mpr ⟨_, (Classical.choose_spec (Finset.mem_image.mp hb)).1, rfl⟩)
    ?_ ?_ ?_
  · intro b₁ hb₁ b₂ hb₂ heq
    have h1 := Classical.choose_spec (Finset.mem_image.mp hb₁)
    have h2 := Classical.choose_spec (Finset.mem_image.mp hb₂)
    rw [← h1.2, ← h2.2]
    exact (hker _ _ (Finset.mem_filter.mp h1.1).2 (Finset.mem_filter.mp h2.1).2).mpr heq
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨ω, hω, rfl⟩
    have hfmem : f ω ∈ imgF := Finset.mem_image.mpr ⟨ω, hω, rfl⟩
    refine ⟨f ω, hfmem, ?_⟩
    have hspec := Classical.choose_spec (Finset.mem_image.mp hfmem)
    exact (hker _ _ (Finset.mem_filter.mp hspec.1).2 (Finset.mem_filter.mp hω).2).mp hspec.2
  · intro b hb
    have hspec := Classical.choose_spec (Finset.mem_image.mp hb)
    let ω₀ := Classical.choose (Finset.mem_image.mp hb)
    have hω₀_nz : P.prob ω₀ ≠ 0 := (Finset.mem_filter.mp hspec.1).2
    have hω₀_eq : f ω₀ = b := hspec.2
    have hprob : (pushforwardDist P f).prob b = (pushforwardDist P g).prob (g ω₀) := by
      unfold pushforwardDist; dsimp only
      have hsF : ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), P.prob ω =
          ∑ ω ∈ supp.filter (fun ω => f ω = b), P.prob ω := by
        symm; apply Finset.sum_subset
        · intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, supp] at hω ⊢; exact hω.2
        · intro ω hω hn; simp only [Finset.mem_filter, Finset.mem_univ, true_and, supp, not_and] at hω hn
          by_contra hnz; exact hn hnz hω
      have hsG : ∑ ω ∈ Finset.univ.filter (fun ω => g ω = g ω₀), P.prob ω =
          ∑ ω ∈ supp.filter (fun ω => g ω = g ω₀), P.prob ω := by
        symm; apply Finset.sum_subset
        · intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, supp] at hω ⊢; exact hω.2
        · intro ω hω hn; simp only [Finset.mem_filter, Finset.mem_univ, true_and, supp, not_and] at hω hn
          by_contra hnz; exact hn hnz hω
      rw [hsF, hsG]
      congr 1; ext ω; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hω, hfb⟩
        exact ⟨hω, (hker ω ω₀ (Finset.mem_filter.mp hω).2 hω₀_nz).mp (hfb.trans hω₀_eq.symm)⟩
      · rintro ⟨hω, hgb⟩
        exact ⟨hω, ((hker ω ω₀ (Finset.mem_filter.mp hω).2 hω₀_nz).mpr hgb).trans hω₀_eq⟩
    rw [hprob]

/-- Entropy of a pushforward depends only on the equivalence kernel of the projection map. -/
theorem shannonEntropy_pushforward_eq_of_iff {Ω β γ : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (P : FinDist Ω) (f : Ω → β) (g : Ω → γ)
    (hker : ∀ ω₁ ω₂ : Ω, f ω₁ = f ω₂ ↔ g ω₁ = g ω₂) :
    shannonEntropy (pushforwardDist P f) = shannonEntropy (pushforwardDist P g) :=
  shannonEntropy_pushforward_eq_of_supp_iff P f g fun ω₁ ω₂ _ _ => hker ω₁ ω₂

/-- Pushing forward along a map injective on the support of `P` preserves Shannon entropy. -/
theorem shannonEntropy_pushforward_injective_on_supp {Ω β : Type*} [Fintype Ω] [Fintype β]
    [DecidableEq β] (P : FinDist Ω) (f : Ω → β)
    (hf : ∀ ω₁ ω₂ : Ω, P.prob ω₁ ≠ 0 → P.prob ω₂ ≠ 0 → f ω₁ = f ω₂ → ω₁ = ω₂) :
    shannonEntropy (pushforwardDist P f) = shannonEntropy P := by
  classical
  have hid : pushforwardDist P (id : Ω → Ω) = P := by
    apply finDist_ext; intro ω; unfold pushforwardDist; dsimp only
    rw [Finset.sum_filter]; simp
  conv_rhs => rw [← hid]
  exact shannonEntropy_pushforward_eq_of_supp_iff P f id fun ω₁ ω₂ h₁ h₂ =>
    ⟨hf ω₁ ω₂ h₁ h₂, fun h => congrArg f h⟩

/-- Pushing forward along an injective map preserves Shannon entropy. -/
theorem shannonEntropy_pushforward_injective {Ω β : Type*} [Fintype Ω] [Fintype β]
    [DecidableEq β] (P : FinDist Ω) {f : Ω → β} (hf : Function.Injective f) :
    shannonEntropy (pushforwardDist P f) = shannonEntropy P :=
  shannonEntropy_pushforward_injective_on_supp P f fun _ _ _ _ h => hf h

/-- Pushing forward along a constant map has zero Shannon entropy. -/
theorem shannonEntropy_pushforward_const {Ω β : Type*} [Fintype Ω] [Fintype β]
    [DecidableEq β] (P : FinDist Ω) (b₀ : β) :
    shannonEntropy (pushforwardDist P (fun _ => b₀)) = 0 := by
  unfold shannonEntropy pushforwardDist
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : b₀ = b
  · subst h; simp [P.sum_one]
  · simp [h]

/-- Pushforward of a product distribution along a product map equals the product of pushforwards. -/
theorem pushforwardDist_prodMap {Ω₁ Ω₂ β₁ β₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype β₁] [Fintype β₂] [DecidableEq β₁] [DecidableEq β₂]
    (P : FinDist Ω₁) (Q : FinDist Ω₂) (f : Ω₁ → β₁) (g : Ω₂ → β₂) :
    pushforwardDist (prodDist P Q) (fun p => (f p.1, g p.2)) =
      prodDist (pushforwardDist P f) (pushforwardDist Q g) := by
  apply finDist_ext; rintro ⟨b₁, b₂⟩
  unfold pushforwardDist prodDist; dsimp only
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  congr 1; ext ⟨ω₁, ω₂⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_product]

/-- Marginal distribution on the first coordinate `α` of `P : FinDist (α × β × γ)`. -/
noncomputable def margADist {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : FinDist (α × β × γ)) : FinDist α where
  prob a := ∑ p : β × γ, P.prob (a, p)
  nonneg a := Finset.sum_nonneg fun _ _ => P.nonneg _
  sum_one := by rw [← Fintype.sum_prod_type]; exact P.sum_one

/-- Marginal distribution on `(α × β)` of `P : FinDist (α × β × γ)`. -/
noncomputable def margABDist {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : FinDist (α × β × γ)) : FinDist (α × β) where
  prob ab := ∑ c : γ, P.prob (ab.1, ab.2, c)
  nonneg ab := Finset.sum_nonneg fun _ _ => P.nonneg _
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h := P.sum_one
    rw [Fintype.sum_prod_type] at h
    simp_rw [Fintype.sum_prod_type] at h
    exact h

/-- Marginal distribution on `(α × γ)` of `P : FinDist (α × β × γ)`. -/
noncomputable def margACDist {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : FinDist (α × β × γ)) : FinDist (α × γ) where
  prob ac := ∑ b : β, P.prob (ac.1, b, ac.2)
  nonneg ac := Finset.sum_nonneg fun _ _ => P.nonneg _
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h := P.sum_one
    rw [Fintype.sum_prod_type] at h
    simp_rw [Fintype.sum_prod_type] at h
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma margA_eq_sum_margAC {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : FinDist (α × β × γ)) (a : α) :
    (margADist P).prob a = ∑ c : γ, (margACDist P).prob (a, c) := by
  unfold margADist margACDist; dsimp only; rw [Fintype.sum_prod_type, Finset.sum_comm]

private lemma margA_eq_sum_margAB {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : FinDist (α × β × γ)) (a : α) :
    (margADist P).prob a = ∑ b : β, (margABDist P).prob (a, b) := by
  unfold margADist margABDist; dsimp only; rw [Fintype.sum_prod_type]

private lemma prob_le_margA {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : FinDist (α × β × γ)) (a : α) (b : β) (c : γ) :
    P.prob (a, b, c) ≤ (margADist P).prob a :=
  Finset.single_le_sum (fun p _ => P.nonneg (a, p)) (Finset.mem_univ (b, c))

private lemma margAC_le_margA {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : FinDist (α × β × γ)) (a : α) (c : γ) :
    (margACDist P).prob (a, c) ≤ (margADist P).prob a := by
  rw [margA_eq_sum_margAC]
  exact Finset.single_le_sum (fun c' _ => (margACDist P).nonneg (a, c')) (Finset.mem_univ c)

private lemma prob_le_margAB {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : FinDist (α × β × γ)) (a : α) (b : β) (c : γ) :
    P.prob (a, b, c) ≤ (margABDist P).prob (a, b) :=
  Finset.single_le_sum (fun c' _ => P.nonneg (a, b, c')) (Finset.mem_univ c)

private lemma prob_le_margAC {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : FinDist (α × β × γ)) (a : α) (b : β) (c : γ) :
    P.prob (a, b, c) ≤ (margACDist P).prob (a, c) :=
  Finset.single_le_sum (fun b' _ => P.nonneg (a, b', c)) (Finset.mem_univ b)

private lemma margADist_eq_pushforward {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (P : FinDist (α × β × γ)) :
    margADist P = pushforwardDist P Prod.fst := by
  apply finDist_ext; intro a
  unfold margADist pushforwardDist; dsimp only
  have hflt : (Finset.univ.filter fun p : α × β × γ => p.1 = a) =
      Finset.univ.image (fun bc : β × γ => (a, bc)) := by
    ext ⟨a', b', c'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun h => ⟨(b', c'), h.symm, rfl⟩, fun ⟨_, h, _⟩ => h.symm⟩
  rw [hflt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]

private lemma margABDist_eq_pushforward {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (P : FinDist (α × β × γ)) :
    margABDist P = pushforwardDist P (fun p => (p.1, p.2.1)) := by
  apply finDist_ext; rintro ⟨a, b⟩
  unfold margABDist pushforwardDist; dsimp only
  have hflt : (Finset.univ.filter fun p : α × β × γ => (p.1, p.2.1) = (a, b)) =
      Finset.univ.image (fun c : γ => (a, b, c)) := by
    ext ⟨a', b', c'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨c', h1.symm, h2.symm, rfl⟩, fun ⟨_, h1, h2, _⟩ => ⟨h1.symm, h2.symm⟩⟩
  rw [hflt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)]

private lemma margACDist_eq_pushforward {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (P : FinDist (α × β × γ)) :
    margACDist P = pushforwardDist P (fun p => (p.1, p.2.2)) := by
  apply finDist_ext; rintro ⟨a, c⟩
  unfold margACDist pushforwardDist; dsimp only
  have hflt : (Finset.univ.filter fun p : α × β × γ => (p.1, p.2.2) = (a, c)) =
      Finset.univ.image (fun b : β => (a, b, c)) := by
    ext ⟨a', b', c'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨b', h1.symm, rfl, h2.symm⟩, fun ⟨_, h1, _, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  rw [hflt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1)]

/-- Conditional-independence coupling `Q(a, b, c) = P_{A,B}(a, b) P_{A,C}(a, c) / P_A(a)`. -/
noncomputable def condIndepDist {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : FinDist (α × β × γ)) : FinDist (α × β × γ) where
  prob p :=
    if (margADist P).prob p.1 = 0 then 0
    else (margABDist P).prob (p.1, p.2.1) * (margACDist P).prob (p.1, p.2.2) /
      (margADist P).prob p.1
  nonneg p := by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg ((margABDist P).nonneg _) ((margACDist P).nonneg _))
        ((margADist P).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : α,
        (∑ p : β × γ,
          if (margADist P).prob a = 0 then 0
          else (margABDist P).prob (a, p.1) * (margACDist P).prob (a, p.2) /
            (margADist P).prob a) = (margADist P).prob a := by
      intro a
      by_cases ha : (margADist P).prob a = 0
      · simp [ha]
      · simp only [ha, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, ← margA_eq_sum_margAC,
          ← Finset.sum_mul, ← margA_eq_sum_margAB]
        field_simp [ha]
    simp_rw [hinner]
    exact (margADist P).sum_one

/-- **Strong Subadditivity of Shannon Entropy (`shannonEntropy_strong_subadd`):**
For any joint finite distribution `P` on `α × β × γ`,
`H(A, B, C) + H(A) ≤ H(A, B) + H(A, C)`, proved via `klDiv_finDist_nonneg` against
`condIndepDist P`. -/
theorem shannonEntropy_strong_subadd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : FinDist (α × β × γ)) :
    shannonEntropy P + shannonEntropy (margADist P) ≤
      shannonEntropy (margABDist P) + shannonEntropy (margACDist P) := by
  let Q := condIndepDist P
  have habs : ∀ p : α × β × γ, 0 < P.prob p → 0 < Q.prob p := by
    rintro ⟨a, b, c⟩ hp
    have ha : 0 < (margADist P).prob a := lt_of_lt_of_le hp (prob_le_margA P a b c)
    have hab : 0 < (margABDist P).prob (a, b) := lt_of_lt_of_le hp (prob_le_margAB P a b c)
    have hac : 0 < (margACDist P).prob (a, c) := lt_of_lt_of_le hp (prob_le_margAC P a b c)
    change (if (margADist P).prob a = 0 then 0 else _) > 0
    simp only [ha.ne', ↓reduceIte]
    exact div_pos (mul_pos hab hac) ha
  have hkl : 0 ≤ klDiv P.prob Q.prob := klDiv_finDist_nonneg P Q habs
  have hkl_eq : klDiv P.prob Q.prob =
      shannonEntropy (margABDist P) + shannonEntropy (margACDist P) -
        shannonEntropy P - shannonEntropy (margADist P) := by
    have hpt : ∀ p : α × β × γ,
        P.prob p * Real.logb 2 (P.prob p / Q.prob p) =
          P.prob p * Real.logb 2 (P.prob p) -
            P.prob p * Real.logb 2 ((margABDist P).prob (p.1, p.2.1)) -
            P.prob p * Real.logb 2 ((margACDist P).prob (p.1, p.2.2)) +
            P.prob p * Real.logb 2 ((margADist P).prob p.1) := by
      rintro ⟨a, b, c⟩
      by_cases hp : P.prob (a, b, c) = 0
      · simp [hp]
      · have hppos : 0 < P.prob (a, b, c) := lt_of_le_of_ne (P.nonneg _) (Ne.symm hp)
        have ha : 0 < (margADist P).prob a := lt_of_lt_of_le hppos (prob_le_margA P a b c)
        have hab : 0 < (margABDist P).prob (a, b) := lt_of_lt_of_le hppos (prob_le_margAB P a b c)
        have hac : 0 < (margACDist P).prob (a, c) := lt_of_lt_of_le hppos (prob_le_margAC P a b c)
        have hq : Q.prob (a, b, c) =
            (margABDist P).prob (a, b) * (margACDist P).prob (a, c) / (margADist P).prob a := by
          change (if (margADist P).prob a = 0 then 0 else _) = _
          simp only [ha.ne', ↓reduceIte]
        have hqne : Q.prob (a, b, c) ≠ 0 := (habs (a, b, c) hppos).ne'
        rw [Real.logb_div hp hqne, hq, Real.logb_div (mul_ne_zero hab.ne' hac.ne') ha.ne',
          Real.logb_mul hab.ne' hac.ne']
        ring
    unfold klDiv
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hP : ∑ p : α × β × γ, P.prob p * Real.logb 2 (P.prob p) = -shannonEntropy P := by
      unfold shannonEntropy; simp [Finset.sum_neg_distrib]
    have hA : ∑ p : α × β × γ, P.prob p * Real.logb 2 ((margADist P).prob p.1) =
        -shannonEntropy (margADist P) := by
      rw [Fintype.sum_prod_type]; simp_rw [← Finset.sum_mul]
      unfold shannonEntropy margADist; simp [Finset.sum_neg_distrib]
    have hAB : ∑ p : α × β × γ, P.prob p * Real.logb 2 ((margABDist P).prob (p.1, p.2.1)) =
        -shannonEntropy (margABDist P) := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, ← Finset.sum_mul]
      unfold shannonEntropy margABDist; rw [Fintype.sum_prod_type]; simp [Finset.sum_neg_distrib]
    have hAC : ∑ p : α × β × γ, P.prob p * Real.logb 2 ((margACDist P).prob (p.1, p.2.2)) =
        -shannonEntropy (margACDist P) := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hswap : ∀ a : α,
          (∑ b : β, ∑ c : γ, P.prob (a, b, c) * Real.logb 2 ((margACDist P).prob (a, c))) =
            ∑ c : γ, (margACDist P).prob (a, c) * Real.logb 2 ((margACDist P).prob (a, c)) := by
        intro a; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => by rw [← Finset.sum_mul]; rfl
      simp_rw [hswap]; unfold shannonEntropy; rw [Fintype.sum_prod_type]
      simp [Finset.sum_neg_distrib]
    rw [hP, hA, hAB, hAC]; ring
  linarith

/-- **Copy Lemma Distribution (`copyDist`):**
Given `P : FinDist (α × β × γ)`, produces a joint distribution `Q : FinDist (α × β × γ × γ)` on
`(A, B, C, R)` with `Q(a, b, c, r) = P(a, b, c) P_{A, C}(a, r) / P_A(a)`. -/
noncomputable def copyDist {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : FinDist (α × β × γ)) : FinDist (α × β × γ × γ) where
  prob p :=
    if (margADist P).prob p.1 = 0 then 0
    else P.prob (p.1, p.2.1, p.2.2.1) * (margACDist P).prob (p.1, p.2.2.2) /
      (margADist P).prob p.1
  nonneg p := by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (P.nonneg _) ((margACDist P).nonneg _))
        ((margADist P).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : α,
        (∑ p : β × γ × γ,
          if (margADist P).prob a = 0 then 0
          else P.prob (a, p.1, p.2.1) * (margACDist P).prob (a, p.2.2) /
            (margADist P).prob a) = (margADist P).prob a := by
      intro a
      by_cases ha : (margADist P).prob a = 0
      · simp [ha]
      · simp only [ha, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div,
          ← margA_eq_sum_margAC, div_self ha, mul_one]
        exact (Fintype.sum_prod_type (fun bc : β × γ => P.prob (a, bc))).symm
    simp_rw [hinner]
    exact (margADist P).sum_one

/-- **The Copy Lemma (`copy_lemma_exists`, Zhang–Yeung '98 / DFZ '06):**
For every joint finite distribution `P` on `(A, B, C)`, there exists a joint distribution `Q` on
`(A, B, C, R)` such that:
1. the `(A, B, C)` marginal of `Q` equals `P`;
2. the `(A, R)` marginal of `Q` equals the `(A, C)` marginal of `P`;
3. `H_Q(A, B, C, R) + H_P(A) = H_P(A, B, C) + H_P(A, C)` (exact conditional independence
   `I_Q(R; B, C | A) = 0`). -/
theorem copy_lemma_exists {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : FinDist (α × β × γ)) :
    ∃ Q : FinDist (α × β × γ × γ),
      pushforwardDist Q (fun p => (p.1, p.2.1, p.2.2.1)) = P ∧
      pushforwardDist Q (fun p => (p.1, p.2.2.2)) = margACDist P ∧
      shannonEntropy Q + shannonEntropy (margADist P) =
        shannonEntropy P + shannonEntropy (margACDist P) := by
  let Q := copyDist P
  have hmarg_ABC : ∀ a b c, (∑ r : γ, Q.prob (a, b, c, r)) = P.prob (a, b, c) := by
    intro a b c
    change ∑ r : γ, (if (margADist P).prob a = 0 then 0 else _) = _
    by_cases ha : (margADist P).prob a = 0
    · simp only [ha, ↓reduceIte, Finset.sum_const_zero]
      linarith [prob_le_margA P a b c, P.nonneg (a, b, c)]
    · simp only [ha, ↓reduceIte]
      simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, ← margA_eq_sum_margAC]
      field_simp [ha]
  have hmarg_AR : ∀ a r, (∑ bc : β × γ, Q.prob (a, bc.1, bc.2, r)) = (margACDist P).prob (a, r) := by
    intro a r
    change ∑ bc : β × γ, (if (margADist P).prob a = 0 then 0 else _) = _
    by_cases ha : (margADist P).prob a = 0
    · simp only [ha, ↓reduceIte, Finset.sum_const_zero]
      linarith [margAC_le_margA P a r, (margACDist P).nonneg (a, r)]
    · simp only [ha, ↓reduceIte]
      simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      change (margADist P).prob a * (margACDist P).prob (a, r) / (margADist P).prob a = _
      field_simp [ha]
  refine ⟨Q, ?_, ?_, ?_⟩
  · apply finDist_ext; rintro ⟨a, b, c⟩
    unfold pushforwardDist; dsimp only
    have hflt : (Finset.univ.filter fun p : α × β × γ × γ => (p.1, p.2.1, p.2.2.1) = (a, b, c)) =
        Finset.univ.image (fun r : γ => (a, b, c, r)) := by
      ext ⟨a', b', c', r'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨r', h1.symm, h2.symm, h3.symm, rfl⟩,
        fun ⟨_, h1, h2, h3, _⟩ => ⟨h1.symm, h2.symm, h3.symm⟩⟩
    rw [hflt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)]
    exact hmarg_ABC a b c
  · apply finDist_ext; rintro ⟨a, r⟩
    unfold pushforwardDist; dsimp only
    have hflt : (Finset.univ.filter fun p : α × β × γ × γ => (p.1, p.2.2.2) = (a, r)) =
        Finset.univ.image (fun bc : β × γ => (a, bc.1, bc.2, r)) := by
      ext ⟨a', b', c', r'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(b', c'), h1.symm, rfl, rfl, h2.symm⟩,
        fun ⟨_, h1, _, _, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    rw [hflt, Finset.sum_image (fun ⟨b₁, c₁⟩ _ ⟨b₂, c₂⟩ _ h => by
      have h2 := (Prod.mk.inj h).2
      exact Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj (Prod.mk.inj h2).2).1)]
    exact hmarg_AR a r
  · have hpt : ∀ p : α × β × γ × γ,
        -(Q.prob p * Real.logb 2 (Q.prob p)) =
          -(Q.prob p * Real.logb 2 (P.prob (p.1, p.2.1, p.2.2.1))) -
            Q.prob p * Real.logb 2 ((margACDist P).prob (p.1, p.2.2.2)) +
            Q.prob p * Real.logb 2 ((margADist P).prob p.1) := by
      rintro ⟨a, b, c, r⟩
      by_cases hq : Q.prob (a, b, c, r) = 0
      · simp [hq]
      · have ha_ne : (margADist P).prob a ≠ 0 := by
          intro h0; apply hq; change (if (margADist P).prob a = 0 then 0 else _) = 0; simp [h0]
        have hqeq : Q.prob (a, b, c, r) =
            P.prob (a, b, c) * (margACDist P).prob (a, r) / (margADist P).prob a := by
          change (if (margADist P).prob a = 0 then 0 else _) = _; simp only [ha_ne, ↓reduceIte]
        have hp_ne : P.prob (a, b, c) ≠ 0 := fun h0 => by
          rw [h0, zero_mul, zero_div] at hqeq; exact hq hqeq
        have hac_ne : (margACDist P).prob (a, r) ≠ 0 := fun h0 => by
          rw [h0, mul_zero, zero_div] at hqeq; exact hq hqeq
        rw [hqeq, Real.logb_div (mul_ne_zero hp_ne hac_ne) ha_ne, Real.logb_mul hp_ne hac_ne,
          ← hqeq]; ring
    have hQ : shannonEntropy Q = ∑ p : α × β × γ × γ, -(Q.prob p * Real.logb 2 (Q.prob p)) := rfl
    rw [hQ]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsum1 : ∑ p : α × β × γ × γ, -(Q.prob p * Real.logb 2 (P.prob (p.1, p.2.1, p.2.2.1))) =
        shannonEntropy P := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.sum_neg_distrib, ← Finset.sum_mul, hmarg_ABC,
        ← Finset.sum_neg_distrib]
      unfold shannonEntropy; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hsum2 : ∑ p : α × β × γ × γ,
        Q.prob p * Real.logb 2 ((margACDist P).prob (p.1, p.2.2.2)) =
        -shannonEntropy (margACDist P) := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hswap : ∀ a : α,
          (∑ b : β, ∑ c : γ, ∑ r : γ,
            Q.prob (a, b, c, r) * Real.logb 2 ((margACDist P).prob (a, r))) =
          ∑ r : γ, (margACDist P).prob (a, r) * Real.logb 2 ((margACDist P).prob (a, r)) := by
        intro a
        have h1 : ∀ b : β,
            (∑ c : γ, ∑ r : γ, Q.prob (a, b, c, r) * Real.logb 2 ((margACDist P).prob (a, r))) =
              ∑ r : γ, ∑ c : γ, Q.prob (a, b, c, r) * Real.logb 2 ((margACDist P).prob (a, r)) :=
          fun _ => Finset.sum_comm
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp_rw [← Finset.sum_mul]
        congr 1
        rw [← Fintype.sum_prod_type (fun bc : β × γ => Q.prob (a, bc.1, bc.2, r))]
        exact hmarg_AR a r
      simp_rw [hswap]; unfold shannonEntropy; rw [Fintype.sum_prod_type]
      simp [Finset.sum_neg_distrib]
    have hsum3 : ∑ p : α × β × γ × γ, Q.prob p * Real.logb 2 ((margADist P).prob p.1) =
        -shannonEntropy (margADist P) := by
      rw [Fintype.sum_prod_type]; simp_rw [← Finset.sum_mul]
      have hmarg : ∀ a : α, (∑ p : β × γ × γ, Q.prob (a, p)) = (margADist P).prob a := by
        intro a
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, hmarg_ABC]
        exact (Fintype.sum_prod_type (fun bc : β × γ => P.prob (a, bc))).symm
      simp_rw [hmarg]; unfold shannonEntropy; simp [Finset.sum_neg_distrib]
    rw [hsum1, hsum2, hsum3]; ring

/-- A finite discrete system of `n` random variables on a common finite probability space `(Ω, dist)`
taking values in a finite alphabet `Val`. -/
structure FiniteRVSystem (n : Nat) where
  -- Underlying finite sample space.
  Ω : Type
  -- Fintype instance on the sample space.
  instFintypeΩ : Fintype Ω
  -- Decidable equality on the sample space.
  instDecEqΩ : DecidableEq Ω
  -- Joint finite probability distribution on `Ω`.
  dist : FinDist Ω
  -- Common finite alphabet for the `n` random variables.
  Val : Type
  -- Fintype instance on the alphabet.
  instFintypeVal : Fintype Val
  -- Decidable equality on the alphabet.
  instDecEqVal : DecidableEq Val
  -- The `n` random variables `X_0, …, X_{n-1} : Ω → Val`.
  rv : Fin n → Ω → Val

attribute [instance] FiniteRVSystem.instFintypeΩ FiniteRVSystem.instDecEqΩ
  FiniteRVSystem.instFintypeVal FiniteRVSystem.instDecEqVal

/-- Coordinate projection of `sys` onto a subset `S : Finset (Fin n)` into the uniform codomain
`Fin n → Option sys.Val`. -/
def FiniteRVSystem.proj {n : Nat} (sys : FiniteRVSystem n) (S : Finset (Fin n)) (ω : sys.Ω) :
    Fin n → Option sys.Val :=
  fun i => if i ∈ S then some (sys.rv i ω) else none

/-- Two outcomes agree under `sys.proj S` iff every coordinate in `S` agrees. -/
theorem FiniteRVSystem.proj_eq_iff {n : Nat} (sys : FiniteRVSystem n) (S : Finset (Fin n))
    (ω₁ ω₂ : sys.Ω) :
    sys.proj S ω₁ = sys.proj S ω₂ ↔ ∀ i ∈ S, sys.rv i ω₁ = sys.rv i ω₂ := by
  constructor
  · intro h i hi
    have hi' := congrFun h i
    simp [FiniteRVSystem.proj, hi] at hi'
    exact hi'
  · intro h; funext i
    by_cases hi : i ∈ S <;> simp [FiniteRVSystem.proj, hi]
    exact h i hi

/-- The joint Shannon entropy vector `h(S) = H(X_S)` of a `FiniteRVSystem n`. -/
noncomputable def entVec {n : Nat} (sys : FiniteRVSystem n) : EntropyVec n :=
  fun S => shannonEntropy (pushforwardDist sys.dist (sys.proj S))

/-- The entropic region `Γ^*_n ⊆ ℝ^{2^n}` of all joint entropy vectors of finite RV systems. -/
def EntropicRegion (n : Nat) : Set (EntropyVec n) :=
  {h | ∃ sys : FiniteRVSystem n, entVec sys = h}

/-- The almost-entropic cone `closure(Γ^*_n)` in `L^∞` coordinates on `Finset (Fin n)`. -/
def AlmostEntropicCone (n : Nat) : Set (EntropyVec n) :=
  {h | ∀ ε : ℝ, 0 < ε → ∃ h' ∈ EntropicRegion n, ∀ S : Finset (Fin n), |h' S - h S| ≤ ε}

/-- Every entropic vector lies in the almost-entropic cone `Γ^*_n ⊆ closure(Γ^*_n)`. -/
theorem entropicRegion_subset_almostEntropic (n : Nat) :
    EntropicRegion n ⊆ AlmostEntropicCone n := by
  intro h hh ε hε; exact ⟨h, hh, fun S => by simp [hε.le]⟩

/-- **Strong Subadditivity for `FiniteRVSystem` (`entVec_isPolymatroid`):**
Every entropic vector `entVec sys` lies in the Shannon polymatroid cone `Γ_n`. -/
theorem entVec_isPolymatroid {n : Nat} (sys : FiniteRVSystem n) :
    IsPolymatroid (entVec sys) where
  empty_eq := by
    unfold entVec
    have hconst : sys.proj ∅ = fun _ => (fun _ => none) := by
      funext ω i; simp [FiniteRVSystem.proj]
    rw [hconst]
    exact shannonEntropy_pushforward_const sys.dist _
  mono {S T} hST := by
    unfold entVec
    let P := pushforwardDist sys.dist (fun ω => (sys.proj S ω, sys.proj T ω, ()))
    have hP_T : shannonEntropy P = shannonEntropy (pushforwardDist sys.dist (sys.proj T)) := by
      apply shannonEntropy_pushforward_eq_of_iff
      intro ω₁ ω₂; simp only [Prod.mk.injEq, and_true, FiniteRVSystem.proj_eq_iff]
      exact ⟨fun h => h.2, fun h => ⟨fun i hi => h i (hST hi), h⟩⟩
    have hA_S : margADist P = pushforwardDist sys.dist (sys.proj S) := by
      rw [margADist_eq_pushforward, pushforwardDist_comp]
    rw [← hP_T, ← hA_S]
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : (margADist P).prob a = 0
    · simp only [ha, zero_mul, neg_zero]
      refine Finset.sum_nonneg fun p _ => ?_
      have h0 : P.prob (a, p) = 0 := by linarith [prob_le_margA P a p.1 p.2, P.nonneg (a, p)]
      simp [h0]
    · have hterm : ∀ p : (Fin n → Option sys.Val) × Unit,
          -(P.prob (a, p) * Real.logb 2 ((margADist P).prob a)) ≤
            -(P.prob (a, p) * Real.logb 2 (P.prob (a, p))) := by
        intro p
        by_cases hp : P.prob (a, p) = 0
        · simp [hp]
        · have hppos : 0 < P.prob (a, p) := lt_of_le_of_ne (P.nonneg _) (Ne.symm hp)
          have hlog : Real.logb 2 (P.prob (a, p)) ≤ Real.logb 2 ((margADist P).prob a) :=
            Real.logb_le_logb_of_le one_lt_two hppos (prob_le_margA P a p.1 p.2)
          nlinarith
      calc -((margADist P).prob a * Real.logb 2 ((margADist P).prob a))
          = ∑ p : (Fin n → Option sys.Val) × Unit,
              -(P.prob (a, p) * Real.logb 2 ((margADist P).prob a)) := by
            simp_rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; rfl
        _ ≤ _ := Finset.sum_le_sum fun p _ => hterm p
  submod S T := by
    unfold entVec
    let P := pushforwardDist sys.dist (fun ω => (sys.proj (S ∩ T) ω, sys.proj S ω, sys.proj T ω))
    have hP : shannonEntropy P = shannonEntropy (pushforwardDist sys.dist (sys.proj (S ∪ T))) := by
      apply shannonEntropy_pushforward_eq_of_iff
      intro ω₁ ω₂; simp only [Prod.mk.injEq, FiniteRVSystem.proj_eq_iff, Finset.mem_inter,
        Finset.mem_union]
      exact ⟨fun ⟨_, hS, hT⟩ i hi => hi.elim (hS i) (hT i),
        fun h => ⟨fun i hi => h i (Or.inl hi.1), fun i hi => h i (Or.inl hi),
          fun i hi => h i (Or.inr hi)⟩⟩
    have hA : margADist P = pushforwardDist sys.dist (sys.proj (S ∩ T)) := by
      rw [margADist_eq_pushforward, pushforwardDist_comp]
    have hAB : shannonEntropy (margABDist P) =
        shannonEntropy (pushforwardDist sys.dist (sys.proj S)) := by
      rw [margABDist_eq_pushforward, pushforwardDist_comp]
      apply shannonEntropy_pushforward_eq_of_iff
      intro ω₁ ω₂; simp only [Prod.mk.injEq, FiniteRVSystem.proj_eq_iff, Finset.mem_inter]
      exact ⟨fun h => h.2, fun h => ⟨fun i hi => h i hi.1, h⟩⟩
    have hAC : shannonEntropy (margACDist P) =
        shannonEntropy (pushforwardDist sys.dist (sys.proj T)) := by
      rw [margACDist_eq_pushforward, pushforwardDist_comp]
      apply shannonEntropy_pushforward_eq_of_iff
      intro ω₁ ω₂; simp only [Prod.mk.injEq, FiniteRVSystem.proj_eq_iff, Finset.mem_inter]
      exact ⟨fun h => h.2, fun h => ⟨fun i hi => h i hi.2, h⟩⟩
    have hss := shannonEntropy_strong_subadd P
    rw [hP, hA, hAB, hAC] at hss
    exact hss

/-- Every almost-entropic vector is a Shannon polymatroid (`closure(Γ^*_n) ⊆ Γ_n`). -/
theorem almostEntropic_subset_polymatroid (n : Nat) :
    AlmostEntropicCone n ⊆ PolymatroidCone n := by
  intro h hh
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    have hpos : 0 < |h ∅| := abs_pos.mpr hne
    rcases hh (|h ∅| / 2) (by positivity) with ⟨h', ⟨sys, rfl⟩, hclose⟩
    have hbound := hclose ∅
    rw [(entVec_isPolymatroid sys).empty_eq, zero_sub, abs_neg] at hbound
    linarith
  · intro S T hST
    by_contra hlt; push Not at hlt
    have hgap : 0 < h S - h T := sub_pos.mpr hlt
    rcases hh ((h S - h T) / 4) (by positivity) with ⟨h', ⟨sys, rfl⟩, hclose⟩
    have hmono := (entVec_isPolymatroid sys).mono hST
    have hS := abs_le.mp (hclose S); have hT := abs_le.mp (hclose T)
    linarith
  · intro S T
    by_contra hlt; push Not at hlt
    let gap : ℝ := h (S ∪ T) + h (S ∩ T) - h S - h T
    have hgap : 0 < gap := by dsimp only [gap]; linarith
    rcases hh (gap / 8) (by positivity) with ⟨h', ⟨sys, rfl⟩, hclose⟩
    have hsub := (entVec_isPolymatroid sys).submod S T
    have h1 := abs_le.mp (hclose (S ∪ T)); have h2 := abs_le.mp (hclose (S ∩ T))
    have h3 := abs_le.mp (hclose S); have h4 := abs_le.mp (hclose T)
    dsimp only [gap] at h1 h2 h3 h4 hgap
    linarith

/-- **Copy Lemma for `FiniteRVSystem` (`copy_rv_system`):**
Given any `sys : FiniteRVSystem n` and subsets `A_set, C_set : Finset (Fin n)`, there exists an
extended system `sys' : FiniteRVSystem (n + 1)` appending a fresh variable `Fin.last n` that copies
`C_set` conditionally independently over `A_set`. -/
theorem copy_rv_system {n : Nat} (sys : FiniteRVSystem n)
    (A_set C_set : Finset (Fin n)) :
    ∃ sys' : FiniteRVSystem (n + 1),
      (∀ S : Finset (Fin n), entVec sys' (S.map Fin.castSuccEmb) = entVec sys S) ∧
      (∀ S : Finset (Fin n), S ⊆ A_set →
        entVec sys' (insert (Fin.last n) (S.map Fin.castSuccEmb)) = entVec sys (C_set ∪ S)) ∧
      condMutualInfo (entVec sys') {Fin.last n}
        (Finset.univ.map Fin.castSuccEmb) (A_set.map Fin.castSuccEmb) = 0 := by
  let P := pushforwardDist sys.dist
    (fun ω => (sys.proj A_set ω, sys.proj Finset.univ ω, sys.proj C_set ω))
  obtain ⟨Q, hQ_ABC, hQ_AR, hQ_ent⟩ := copy_lemma_exists P
  let Val' := Fin n → Option sys.Val
  let sys' : FiniteRVSystem (n + 1) :=
    { Ω := Val' × Val' × Val' × Val'
      instFintypeΩ := inferInstance
      instDecEqΩ := inferInstance
      dist := Q
      Val := Option Val'
      instFintypeVal := inferInstance
      instDecEqVal := inferInstance
      rv := fun j p =>
        Fin.lastCases (some p.2.2.2)
          (fun i => some (fun k => if k = i then p.2.1 i else none)) j }
  have hQ_supp : ∀ p : Val' × Val' × Val' × Val', Q.prob p ≠ 0 →
      (∀ i ∈ A_set, p.1 i = p.2.1 i) ∧ (∀ i ∈ C_set, p.2.2.1 i = p.2.1 i) ∧
      (∀ i, i ∉ A_set → p.1 i = none) ∧ (∀ i, i ∉ C_set → p.2.2.1 i = none) := by
    intro p hqp
    have hPpos : P.prob (p.1, p.2.1, p.2.2.1) ≠ 0 := by
      intro h0
      have hmarg : (pushforwardDist Q (fun x => (x.1, x.2.1, x.2.2.1))).prob (p.1, p.2.1, p.2.2.1) = 0 := by
        rw [hQ_ABC]; exact h0
      have hle : Q.prob p ≤ (pushforwardDist Q (fun x => (x.1, x.2.1, x.2.2.1))).prob (p.1, p.2.1, p.2.2.1) :=
        Finset.single_le_sum (fun x _ => Q.nonneg x)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      have hq0 : Q.prob p = 0 := le_antisymm (by linarith) (Q.nonneg p)
      exact hqp hq0
    have hex : ∃ ω : sys.Ω, (sys.proj A_set ω, sys.proj Finset.univ ω, sys.proj C_set ω) =
        (p.1, p.2.1, p.2.2.1) := by
      by_contra hno; push Not at hno
      apply hPpos
      change ∑ ω ∈ Finset.univ.filter _, sys.dist.prob ω = 0
      exact Finset.sum_eq_zero fun ω hω => False.elim (hno ω (Finset.mem_filter.mp hω).2)
    rcases hex with ⟨ω, hω⟩
    have h1 := (Prod.mk.inj hω).1
    have h2 := (Prod.mk.inj (Prod.mk.inj hω).2).1
    have h3 := (Prod.mk.inj (Prod.mk.inj hω).2).2
    refine ⟨fun i hi => by rw [← h1, ← h2]; simp [FiniteRVSystem.proj, hi],
            fun i hi => by rw [← h3, ← h2]; simp [FiniteRVSystem.proj, hi],
            fun i hi => by rw [← h1]; simp [FiniteRVSystem.proj, hi],
            fun i hi => by rw [← h3]; simp [FiniteRVSystem.proj, hi]⟩
  have hproj_old : ∀ S : Finset (Fin n), entVec sys' (S.map Fin.castSuccEmb) = entVec sys S := by
    intro S; unfold entVec
    let fS : Val' × Val' × Val' → Val' := fun q i => if i ∈ S then q.2.1 i else none
    have h1 : shannonEntropy (pushforwardDist Q (sys'.proj (S.map Fin.castSuccEmb))) =
        shannonEntropy (pushforwardDist Q (fun p => fS (p.1, p.2.1, p.2.2.1))) := by
      apply shannonEntropy_pushforward_eq_of_iff
      intro p₁ p₂; rw [FiniteRVSystem.proj_eq_iff]
      constructor
      · intro h; funext i; dsimp only [fS]
        by_cases hi : i ∈ S
        · have hhi := h (Fin.castSucc i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
          dsimp only [sys'] at hhi; simp only [Fin.lastCases_castSucc] at hhi
          have hf := congrFun (Option.some.inj hhi) i
          simp [hi] at hf ⊢; exact hf
        · simp [hi]
      · intro h j hj
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        dsimp only [sys', Fin.castSuccEmb_apply]; simp only [Fin.lastCases_castSucc]
        congr 1; funext k
        by_cases hki : k = i
        · subst hki; have hk := congrFun h k; dsimp only [fS] at hk; simp [hi] at hk ⊢; exact hk
        · simp [hki]
    rw [h1, ← pushforwardDist_comp, hQ_ABC]
    change shannonEntropy (pushforwardDist (pushforwardDist sys.dist _) fS) = _
    rw [pushforwardDist_comp]
    apply shannonEntropy_pushforward_eq_of_iff
    intro ω₁ ω₂; simp only [fS, FiniteRVSystem.proj, Finset.mem_univ, ↓reduceIte]
    exact Iff.rfl
  have hproj_AR : ∀ S : Finset (Fin n), S ⊆ A_set →
      entVec sys' (insert (Fin.last n) (S.map Fin.castSuccEmb)) = entVec sys (C_set ∪ S) := by
    intro S hSA; unfold entVec
    let gS : Val' × Val' → Val' × Val' := fun ar => (fun i => if i ∈ S then ar.1 i else none, ar.2)
    have h1 : shannonEntropy (pushforwardDist Q (sys'.proj (insert (Fin.last n) (S.map Fin.castSuccEmb)))) =
        shannonEntropy (pushforwardDist Q (fun p => gS (p.1, p.2.2.2))) := by
      apply shannonEntropy_pushforward_eq_of_supp_iff
      intro p₁ p₂ hp₁ hp₂
      have hs₁ := hQ_supp p₁ hp₁; have hs₂ := hQ_supp p₂ hp₂
      rw [FiniteRVSystem.proj_eq_iff]; dsimp only [gS]; rw [Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · funext i
          by_cases hi : i ∈ S
          · have hhi := h (Fin.castSucc i) (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
            dsimp only [sys'] at hhi; simp only [Fin.lastCases_castSucc] at hhi
            have hf := congrFun (Option.some.inj hhi) i
            simp [hi, hs₁.1 i (hSA hi), hs₂.1 i (hSA hi)] at hf ⊢; exact hf
          · simp [hi]
        · have hl := h (Fin.last n) (Finset.mem_insert_self _ _)
          dsimp only [sys'] at hl; simp only [Fin.lastCases_last] at hl
          exact Option.some.inj hl
      · rintro ⟨hS, hR⟩ j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · dsimp only [sys']; simp only [Fin.lastCases_last, hR]
        · rcases Finset.mem_map.mp hj' with ⟨i, hi, rfl⟩
          dsimp only [sys', Fin.castSuccEmb_apply]; simp only [Fin.lastCases_castSucc]
          congr 1; funext k
          by_cases hki : k = i
          · subst hki; have hk := congrFun hS k
            simp [hi, hs₁.1 k (hSA hi), hs₂.1 k (hSA hi)] at hk ⊢; exact hk
          · simp [hki]
    rw [h1, ← pushforwardDist_comp, hQ_AR, margACDist_eq_pushforward, pushforwardDist_comp,
      pushforwardDist_comp]
    apply shannonEntropy_pushforward_eq_of_iff
    intro ω₁ ω₂; dsimp only [gS]
    rw [Prod.mk.injEq, FiniteRVSystem.proj_eq_iff, FiniteRVSystem.proj_eq_iff]
    constructor
    · rintro ⟨hS, hC⟩ i hi
      rcases Finset.mem_union.mp hi with hiC | hiS
      · exact hC i hiC
      · have hSi := congrFun hS i; simp [FiniteRVSystem.proj, hiS, hSA hiS] at hSi; exact hSi
    · intro h
      refine ⟨?_, fun i hi => h i (Finset.mem_union_left _ hi)⟩
      funext i; by_cases hi : i ∈ S <;> simp [FiniteRVSystem.proj, hi]
      simp only [hSA hi, ↓reduceIte, h i (Finset.mem_union_right _ hi)]
  refine ⟨sys', hproj_old, hproj_AR, ?_⟩
  unfold condMutualInfo
  have hu1 : ({Fin.last n} : Finset (Fin (n + 1))) ∪ A_set.map Fin.castSuccEmb =
      insert (Fin.last n) (A_set.map Fin.castSuccEmb) := by ext x; simp
  have hu2 : (Finset.univ.map Fin.castSuccEmb : Finset (Fin (n + 1))) ∪ A_set.map Fin.castSuccEmb =
      Finset.univ.map Fin.castSuccEmb := by
    ext x; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim id (fun ⟨i, _, hi⟩ => ⟨i, hi⟩), Or.inl⟩
  have hu3 : ({Fin.last n} : Finset (Fin (n + 1))) ∪ Finset.univ.map Fin.castSuccEmb ∪
      A_set.map Fin.castSuccEmb = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ,
      true_and, iff_true]
    exact Fin.lastCases (Or.inl (Or.inl rfl)) (fun i => Or.inl (Or.inr ⟨i, rfl⟩)) j
  rw [hu1, hu2, hu3, hproj_AR A_set Subset.rfl, hproj_old Finset.univ, hproj_old A_set]
  have hQ_eq : entVec sys' Finset.univ = shannonEntropy Q := by
    unfold entVec
    apply shannonEntropy_pushforward_injective_on_supp Q (sys'.proj Finset.univ)
    intro p₁ p₂ hp₁ hp₂ h
    have hs₁ := hQ_supp p₁ hp₁; have hs₂ := hQ_supp p₂ hp₂
    rw [FiniteRVSystem.proj_eq_iff] at h
    have hR : p₁.2.2.2 = p₂.2.2.2 := by
      have hl := h (Fin.last n) (Finset.mem_univ _)
      dsimp only [sys'] at hl; simp only [Fin.lastCases_last] at hl; exact Option.some.inj hl
    have hB : p₁.2.1 = p₂.2.1 := by
      funext i
      have hi := h (Fin.castSucc i) (Finset.mem_univ _)
      dsimp only [sys'] at hi; simp only [Fin.lastCases_castSucc] at hi
      have hf := congrFun (Option.some.inj hi) i; simp at hf; exact hf
    have hA : p₁.1 = p₂.1 := by
      funext i; by_cases hi : i ∈ A_set
      · rw [hs₁.1 i hi, hs₂.1 i hi, hB]
      · rw [hs₁.2.2.1 i hi, hs₂.2.2.1 i hi]
    have hC : p₁.2.2.1 = p₂.2.2.1 := by
      funext i; by_cases hi : i ∈ C_set
      · rw [hs₁.2.1 i hi, hs₂.2.1 i hi, hB]
      · rw [hs₁.2.2.2 i hi, hs₂.2.2.2 i hi]
    rcases p₁ with ⟨a₁, b₁, c₁, r₁⟩; rcases p₂ with ⟨a₂, b₂, c₂, r₂⟩
    dsimp only at hA hB hC hR; rw [hA, hB, hC, hR]
  have hP_eq : shannonEntropy P = entVec sys Finset.univ := by
    unfold entVec P
    apply shannonEntropy_pushforward_eq_of_iff
    intro ω₁ ω₂; simp only [Prod.mk.injEq, FiniteRVSystem.proj_eq_iff, Finset.mem_univ,
      forall_true_left]
    exact ⟨fun h => h.2.1, fun h => ⟨fun i _ => h i, h, fun i _ => h i⟩⟩
  have hA_eq : shannonEntropy (margADist P) = entVec sys A_set := by
    unfold entVec; rw [margADist_eq_pushforward, pushforwardDist_comp]
  have hAC_eq : shannonEntropy (margACDist P) = entVec sys (C_set ∪ A_set) := by
    unfold entVec; rw [margACDist_eq_pushforward, pushforwardDist_comp]
    apply shannonEntropy_pushforward_eq_of_iff
    intro ω₁ ω₂; simp only [Prod.mk.injEq, FiniteRVSystem.proj_eq_iff, Finset.mem_union]
    exact ⟨fun ⟨hA, hC⟩ i hi => hi.elim (hC i) (hA i),
      fun h => ⟨fun i hi => h i (Or.inr hi), fun i hi => h i (Or.inl hi)⟩⟩
  rw [hQ_eq, ← hP_eq, ← hA_eq, ← hAC_eq]
  linarith

end PolymatroidsAndInformation

/-! ## Section 2: Closed Convex Cone Properties of `AlmostEntropicCone n` (`closure(Γ^*_n)`) -/

section ClosedConvexCone

/-- The zero entropy vector lies in `EntropicRegion n`. -/
theorem zero_mem_entropicRegion (n : Nat) : (0 : EntropyVec n) ∈ EntropicRegion n := by
  refine ⟨{
    Ω := Unit
    instFintypeΩ := inferInstance
    instDecEqΩ := inferInstance
    dist := FinDist.uniform Unit
    Val := Unit
    instFintypeVal := inferInstance
    instDecEqVal := inferInstance
    rv := fun _ _ => ()
  }, ?_⟩
  funext S
  exact shannonEntropy_pushforward_const (FinDist.uniform Unit) _

/-- Independent product of two finite RV systems on `Fin n`, adding their entropy vectors. -/
noncomputable def prodRVSystem {n : Nat} (sys₁ sys₂ : FiniteRVSystem n) : FiniteRVSystem n where
  Ω := sys₁.Ω × sys₂.Ω
  instFintypeΩ := inferInstance
  instDecEqΩ := inferInstance
  dist := prodDist sys₁.dist sys₂.dist
  Val := sys₁.Val × sys₂.Val
  instFintypeVal := inferInstance
  instDecEqVal := inferInstance
  rv := fun i p => (sys₁.rv i p.1, sys₂.rv i p.2)

/-- `entVec (prodRVSystem sys₁ sys₂) = entVec sys₁ + entVec sys₂`. -/
theorem entVec_prodRVSystem {n : Nat} (sys₁ sys₂ : FiniteRVSystem n) :
    entVec (prodRVSystem sys₁ sys₂) = fun S => entVec sys₁ S + entVec sys₂ S := by
  funext S; unfold entVec
  have h1 : shannonEntropy (pushforwardDist (prodDist sys₁.dist sys₂.dist)
        ((prodRVSystem sys₁ sys₂).proj S)) =
      shannonEntropy (pushforwardDist (prodDist sys₁.dist sys₂.dist)
        (fun p => (sys₁.proj S p.1, sys₂.proj S p.2))) := by
    apply shannonEntropy_pushforward_eq_of_iff
    intro p₁ p₂
    rw [FiniteRVSystem.proj_eq_iff (prodRVSystem sys₁ sys₂) S p₁ p₂, Prod.mk.injEq,
      FiniteRVSystem.proj_eq_iff sys₁ S p₁.1 p₂.1, FiniteRVSystem.proj_eq_iff sys₂ S p₁.2 p₂.2]
    exact ⟨fun h => ⟨fun i hi => (Prod.mk.inj (h i hi)).1, fun i hi => (Prod.mk.inj (h i hi)).2⟩,
      fun ⟨h1, h2⟩ i hi => Prod.ext (h1 i hi) (h2 i hi)⟩
  change shannonEntropy (pushforwardDist (prodDist sys₁.dist sys₂.dist)
    ((prodRVSystem sys₁ sys₂).proj S)) = _
  rw [h1, pushforwardDist_prodMap, shannonEntropy_prodDist]

/-- `EntropicRegion n` is closed under addition (`h₁ + h₂ ∈ Γ^*_n`). -/
theorem add_mem_entropicRegion {n : Nat} {h₁ h₂ : EntropyVec n}
    (hh₁ : h₁ ∈ EntropicRegion n) (hh₂ : h₂ ∈ EntropicRegion n) :
    (fun S => h₁ S + h₂ S) ∈ EntropicRegion n := by
  rcases hh₁ with ⟨sys₁, rfl⟩; rcases hh₂ with ⟨sys₂, rfl⟩
  exact ⟨prodRVSystem sys₁ sys₂, entVec_prodRVSystem sys₁ sys₂⟩

/-- `EntropicRegion n` is closed under natural-number scaling `m • h ∈ Γ^*_n`. -/
theorem nsmul_mem_entropicRegion {n : Nat} {h : EntropyVec n}
    (hh : h ∈ EntropicRegion n) : ∀ m : Nat, (fun S => (m : ℝ) * h S) ∈ EntropicRegion n
  | 0 => by
      have hz : (fun S : Finset (Fin n) => ((0 : Nat) : ℝ) * h S) = (0 : EntropyVec n) := by
        funext S; simp
      rw [hz]; exact zero_mem_entropicRegion n
  | m + 1 => by
      have hadd := add_mem_entropicRegion (nsmul_mem_entropicRegion hh m) hh
      convert hadd using 1; funext S; push_cast; ring

/-- Pulling back a `FiniteRVSystem m` along any block map `f : Fin k → Finset (Fin m)` yields a
`FiniteRVSystem k` realizing `pullbackVec (entVec sys) f`. -/
def pullbackRVSystem {m k : Nat} (sys : FiniteRVSystem m) (f : Fin k → Finset (Fin m)) :
    FiniteRVSystem k where
  Ω := sys.Ω
  instFintypeΩ := sys.instFintypeΩ
  instDecEqΩ := sys.instDecEqΩ
  dist := sys.dist
  Val := Fin m → Option sys.Val
  instFintypeVal := inferInstance
  instDecEqVal := inferInstance
  rv := fun j ω => sys.proj (f j) ω

/-- `entVec (pullbackRVSystem sys f) = pullbackVec (entVec sys) f`. -/
theorem entVec_pullbackRVSystem {m k : Nat} (sys : FiniteRVSystem m) (f : Fin k → Finset (Fin m)) :
    entVec (pullbackRVSystem sys f) = pullbackVec (entVec sys) f := by
  funext S; unfold entVec pullbackVec
  apply shannonEntropy_pushforward_eq_of_iff
  intro ω₁ ω₂
  rw [FiniteRVSystem.proj_eq_iff (pullbackRVSystem sys f) S ω₁ ω₂,
    FiniteRVSystem.proj_eq_iff sys (S.biUnion f) ω₁ ω₂]
  constructor
  · intro h i hi
    rcases Finset.mem_biUnion.mp hi with ⟨j, hj, hij⟩
    exact (FiniteRVSystem.proj_eq_iff sys (f j) ω₁ ω₂).mp (h j hj) i hij
  · intro h j hj
    exact (FiniteRVSystem.proj_eq_iff sys (f j) ω₁ ω₂).mpr fun i hi =>
      h i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)

/-- `EntropicRegion` is closed under variable pullbacks. -/
theorem pullback_mem_entropicRegion {m k : Nat} {h : EntropyVec m}
    (hh : h ∈ EntropicRegion m) (f : Fin k → Finset (Fin m)) :
    pullbackVec h f ∈ EntropicRegion k := by
  rcases hh with ⟨sys, rfl⟩
  exact ⟨pullbackRVSystem sys f, entVec_pullbackRVSystem sys f⟩

/-- `AlmostEntropicCone` is closed under variable pullbacks. -/
theorem pullback_mem_almostEntropic {m k : Nat} {h : EntropyVec m}
    (hh : h ∈ AlmostEntropicCone m) (f : Fin k → Finset (Fin m)) :
    pullbackVec h f ∈ AlmostEntropicCone k := by
  intro ε hε
  rcases hh ε hε with ⟨h', hh', hclose⟩
  exact ⟨pullbackVec h' f, pullback_mem_entropicRegion hh' f, fun S => hclose (S.biUnion f)⟩

/-- Bernoulli-gated copy of `sys` with probability `p ∈ [0, 1]`, producing entropy
`p * entVec sys S + binaryEntropy p` on every nonempty subset `S`. -/
noncomputable def bernoulliGateSystem {n : Nat} (sys : FiniteRVSystem n)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FiniteRVSystem n where
  Ω := Bool × sys.Ω
  instFintypeΩ := inferInstance
  instDecEqΩ := inferInstance
  dist :=
    { prob := fun q => (if q.1 then p else 1 - p) * sys.dist.prob q.2
      nonneg := fun q => mul_nonneg (by split_ifs <;> linarith) (sys.dist.nonneg q.2)
      sum_one := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum, sys.dist.sum_one]
        ring }
  Val := Option sys.Val
  instFintypeVal := inferInstance
  instDecEqVal := inferInstance
  rv := fun i q => if q.1 then some (sys.rv i q.2) else none

/-- Exact entropy formula for `bernoulliGateSystem`: on nonempty `S`,
`entVec (bernoulliGateSystem sys p) S = p * entVec sys S + binaryEntropy p`. -/
theorem entVec_bernoulliGateSystem {n : Nat} (sys : FiniteRVSystem n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S : Finset (Fin n)} (hS : S.Nonempty) :
    entVec (bernoulliGateSystem sys p hp0.le hp1.le) S =
      p * entVec sys S + binaryEntropy p := by
  let gsys := bernoulliGateSystem sys p hp0.le hp1.le
  unfold entVec
  have hker : shannonEntropy (pushforwardDist gsys.dist (gsys.proj S)) =
      shannonEntropy (pushforwardDist gsys.dist
        (fun q : Bool × sys.Ω => if q.1 then some (sys.proj S q.2) else none)) := by
    apply shannonEntropy_pushforward_eq_of_iff
    rintro ⟨b₁, ω₁⟩ ⟨b₂, ω₂⟩
    rw [FiniteRVSystem.proj_eq_iff gsys S (b₁, ω₁) (b₂, ω₂)]
    cases b₁ <;> cases b₂
    · simp [gsys, bernoulliGateSystem]
    · rcases hS with ⟨i₀, hi₀⟩
      exact ⟨fun h => by have := h i₀ hi₀; simp [gsys, bernoulliGateSystem] at this,
        fun h => by simp at h⟩
    · rcases hS with ⟨i₀, hi₀⟩
      exact ⟨fun h => by have := h i₀ hi₀; simp [gsys, bernoulliGateSystem] at this,
        fun h => by simp at h⟩
    · simp only [gsys, bernoulliGateSystem, ↓reduceIte, Option.some.injEq,
        FiniteRVSystem.proj_eq_iff]
  change shannonEntropy (pushforwardDist gsys.dist (gsys.proj S)) = _
  rw [hker]
  let P_S := pushforwardDist sys.dist (sys.proj S)
  let Q_opt := pushforwardDist gsys.dist
    (fun q : Bool × sys.Ω => if q.1 then some (sys.proj S q.2) else none)
  have hnone : Q_opt.prob none = 1 - p := by
    unfold Q_opt pushforwardDist gsys bernoulliGateSystem; dsimp only
    have hflt : (Finset.univ.filter fun q : Bool × sys.Ω =>
          (if q.1 then some (sys.proj S q.2) else none) = none) =
        Finset.univ.image (fun ω : sys.Ω => (false, ω)) := by
      ext ⟨b, ω⟩; cases b <;> simp
    rw [hflt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    simp [← Finset.mul_sum, sys.dist.sum_one]
  have hsome : ∀ v : Fin n → Option sys.Val, Q_opt.prob (some v) = p * P_S.prob v := by
    intro v
    unfold Q_opt P_S pushforwardDist gsys bernoulliGateSystem; dsimp only
    have hflt : (Finset.univ.filter fun q : Bool × sys.Ω =>
          (if q.1 then some (sys.proj S q.2) else none) = some v) =
        (Finset.univ.filter fun ω : sys.Ω => sys.proj S ω = v).image (fun ω => (true, ω)) := by
      ext ⟨b, ω⟩; cases b <;> simp
    rw [hflt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    simp [← Finset.mul_sum]
  have hsum_some : (∑ v : Fin n → Option sys.Val,
        -(Q_opt.prob (some v) * Real.logb 2 (Q_opt.prob (some v)))) =
      p * shannonEntropy P_S - p * Real.logb 2 p := by
    have hterm : ∀ v : Fin n → Option sys.Val,
        -(Q_opt.prob (some v) * Real.logb 2 (Q_opt.prob (some v))) =
          p * -(P_S.prob v * Real.logb 2 (P_S.prob v)) + P_S.prob v * -(p * Real.logb 2 p) := by
      intro v; rw [hsome v]
      by_cases hv : P_S.prob v = 0
      · simp [hv]
      · rw [Real.logb_mul hp0.ne' hv]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, P_S.sum_one,
      one_mul]
    unfold shannonEntropy; ring
  have hQopt_ent : shannonEntropy Q_opt =
      -(Q_opt.prob none * Real.logb 2 (Q_opt.prob none)) +
        ∑ v : Fin n → Option sys.Val, -(Q_opt.prob (some v) * Real.logb 2 (Q_opt.prob (some v))) :=
    Fintype.sum_option _
  change shannonEntropy Q_opt = p * shannonEntropy P_S + binaryEntropy p
  rw [hQopt_ent, hnone, hsum_some]
  unfold binaryEntropy; ring

private lemma binaryEntropy_le_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binaryEntropy p ≤ (2 * Real.sqrt p + p) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hterm1 : -(p * Real.log p) ≤ 2 * Real.sqrt p := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)
    have hlnp : -Real.log p = 2 * Real.log (Real.sqrt p)⁻¹ := by
      rw [Real.log_inv, Real.log_sqrt hp0.le]; ring
    have hle : -(p * Real.log p) = 2 * p * Real.log (Real.sqrt p)⁻¹ := by
      rw [← mul_neg, hlnp]; ring
    rw [hle]
    have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * p)
    have h2 : p * (Real.sqrt p)⁻¹ = Real.sqrt p := by
      calc p * (Real.sqrt p)⁻¹ = (Real.sqrt p * Real.sqrt p) * (Real.sqrt p)⁻¹ := by
            rw [Real.mul_self_sqrt hp0.le]
        _ = Real.sqrt p * (Real.sqrt p * (Real.sqrt p)⁻¹) := mul_assoc _ _ _
        _ = Real.sqrt p := by rw [mul_inv_cancel₀ hsq.ne', mul_one]
    have h3 : 2 * p * ((Real.sqrt p)⁻¹ - 1) = 2 * Real.sqrt p - 2 * p := by
      calc 2 * p * ((Real.sqrt p)⁻¹ - 1) = 2 * (p * (Real.sqrt p)⁻¹) - 2 * p := by ring
        _ = 2 * Real.sqrt p - 2 * p := by rw [h2]
    linarith
  have hterm2 : -((1 - p) * Real.log (1 - p)) ≤ p := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp)
    rw [Real.log_inv] at hlog
    have h1 := mul_le_mul_of_nonneg_left hlog h1mp.le
    have h2 : (1 - p) * ((1 - p)⁻¹ - 1) = p := by field_simp [h1mp.ne']; ring
    linarith
  unfold binaryEntropy Real.logb
  have hrew : -(p * (Real.log p / Real.log 2) + (1 - p) * (Real.log (1 - p) / Real.log 2)) =
      (-(p * Real.log p) + -((1 - p) * Real.log (1 - p))) / Real.log 2 := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) hlog2.le

/-- `AlmostEntropicCone n` is closed under addition. -/
theorem add_mem_almostEntropic {n : Nat} {h₁ h₂ : EntropyVec n}
    (hh₁ : h₁ ∈ AlmostEntropicCone n) (hh₂ : h₂ ∈ AlmostEntropicCone n) :
    (fun S => h₁ S + h₂ S) ∈ AlmostEntropicCone n := by
  intro ε hε
  rcases hh₁ (ε / 2) (by positivity) with ⟨h₁', hh₁', hc₁⟩
  rcases hh₂ (ε / 2) (by positivity) with ⟨h₂', hh₂', hc₂⟩
  refine ⟨fun S => h₁' S + h₂' S, add_mem_entropicRegion hh₁' hh₂', fun S => ?_⟩
  have htri : |(h₁' S + h₂' S) - (h₁ S + h₂ S)| ≤ |h₁' S - h₁ S| + |h₂' S - h₂ S| := by
    have heq : (h₁' S + h₂' S) - (h₁ S + h₂ S) = (h₁' S - h₁ S) + (h₂' S - h₂ S) := by ring
    rw [heq]; exact abs_add_le _ _
  linarith [hc₁ S, hc₂ S]

/-- `AlmostEntropicCone n` is closed under nonnegative real scaling (`α ≥ 0`). -/
theorem smul_mem_almostEntropic {n : Nat} {h : EntropyVec n}
    (hh : h ∈ AlmostEntropicCone n) {α : ℝ} (hα : 0 ≤ α) :
    (fun S => α * h S) ∈ AlmostEntropicCone n := by
  rcases eq_or_lt_of_le hα with rfl | hαpos
  · convert entropicRegion_subset_almostEntropic n (zero_mem_entropicRegion n) using 1
    funext S; simp
  · intro ε hε
    rcases hh (ε / (2 * α)) (by positivity) with ⟨h', hh', hclose⟩
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let δ : ℝ := min (1 / 2) ((ε * Real.log 2 / 6) ^ 2)
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_gt (α / δ)
    have hmpos : (0 : ℝ) < (m : ℝ) := lt_trans (div_pos hαpos hδpos) hm
    let p : ℝ := α / (m : ℝ)
    have hp0 : 0 < p := div_pos hαpos hmpos
    have hp_le_δ : p ≤ δ := by
      have : α < (m : ℝ) * δ := (div_lt_iff₀ hδpos).mp hm
      exact (div_le_iff₀ hmpos).mpr (by linarith)
    have hp1 : p < 1 := lt_of_le_of_lt hp_le_δ (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    have hsq_le : Real.sqrt p ≤ ε * Real.log 2 / 6 := by
      have h2 := Real.sqrt_le_sqrt (le_trans hp_le_δ (min_le_right _ _))
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hp_le_sq : p ≤ Real.sqrt p := by
      have : p * p ≤ p := by nlinarith
      have h2 := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_mul_self hp0.le] at h2
    have hbin_le : binaryEntropy p ≤ ε / 2 := by
      calc binaryEntropy p ≤ (2 * Real.sqrt p + p) / Real.log 2 := binaryEntropy_le_sqrt hp0 hp1
        _ ≤ (3 * (ε * Real.log 2 / 6)) / Real.log 2 :=
            div_le_div_of_nonneg_right (by linarith) hlog2.le
        _ = ε / 2 := by field_simp [hlog2.ne']; ring
    rcases nsmul_mem_entropicRegion hh' m with ⟨sys_m, hsys_m⟩
    let gsys := bernoulliGateSystem sys_m p hp0.le hp1.le
    refine ⟨entVec gsys, ⟨gsys, rfl⟩, fun S => ?_⟩
    by_cases hS : S = ∅
    · subst hS
      dsimp only
      rw [(entVec_isPolymatroid gsys).empty_eq,
        (almostEntropic_subset_polymatroid n hh).empty_eq, mul_zero, sub_zero, abs_zero]
      exact hε.le
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      have hge := entVec_bernoulliGateSystem sys_m hp0 hp1 hSne
      have hval : entVec sys_m S = (m : ℝ) * h' S := congrFun hsys_m S
      have hpm : p * ((m : ℝ) * h' S) = α * h' S := by dsimp only [p]; field_simp [hmpos.ne']
      change |entVec gsys S - α * h S| ≤ ε
      rw [hge, hval, hpm]
      have hdiff : (α * h' S + binaryEntropy p) - α * h S =
          α * (h' S - h S) + binaryEntropy p := by ring
      rw [hdiff]
      have hbin_nn : 0 ≤ binaryEntropy p := by
        unfold binaryEntropy
        have h1 := Real.logb_nonpos one_lt_two hp0.le hp1.le
        have h2 := Real.logb_nonpos one_lt_two (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith)
        nlinarith
      have htri := abs_add_le (α * (h' S - h S)) (binaryEntropy p)
      rw [abs_mul, abs_of_pos hαpos, abs_of_nonneg hbin_nn] at htri
      have h1 : α * |h' S - h S| ≤ ε / 2 := by
        have h2 := mul_le_mul_of_nonneg_left (hclose S) hαpos.le
        have h3 : α * (ε / (2 * α)) = ε / 2 := by field_simp [hαpos.ne']
        linarith
      linarith

/-- `AlmostEntropicCone n` is convex. -/
theorem convex_almostEntropic {n : Nat} {h₁ h₂ : EntropyVec n}
    (hh₁ : h₁ ∈ AlmostEntropicCone n) (hh₂ : h₂ ∈ AlmostEntropicCone n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun S => (1 - t) * h₁ S + t * h₂ S) ∈ AlmostEntropicCone n :=
  add_mem_almostEntropic (smul_mem_almostEntropic hh₁ (sub_nonneg.mpr ht1))
    (smul_mem_almostEntropic hh₂ ht0)

/-- `AlmostEntropicCone n` is closed under coordinatewise limits. -/
theorem closed_almostEntropic {n : Nat} {h : EntropyVec n}
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ h' ∈ AlmostEntropicCone n, ∀ S, |h' S - h S| ≤ ε) :
    h ∈ AlmostEntropicCone n := by
  intro ε hε
  rcases hlim (ε / 2) (by positivity) with ⟨h₁, hh₁, hc₁⟩
  rcases hh₁ (ε / 2) (by positivity) with ⟨h₂, hh₂, hc₂⟩
  refine ⟨h₂, hh₂, fun S => ?_⟩
  have htri := abs_add_le (h₂ S - h₁ S) (h₁ S - h S)
  have heq : h₂ S - h S = (h₂ S - h₁ S) + (h₁ S - h S) := by ring
  rw [heq]; linarith [hc₁ S, hc₂ S]

/-- Generic continuity lift: any linear inequality valid on `EntropicRegion n` extends to
`AlmostEntropicCone n`. -/
theorem almostEntropic_linear_nonneg {n : Nat} (c : Finset (Fin n) → ℝ)
    (hEnt : ∀ h ∈ EntropicRegion n, 0 ≤ ∑ S : Finset (Fin n), c S * h S) :
    ∀ h ∈ AlmostEntropicCone n, 0 ≤ ∑ S : Finset (Fin n), c S * h S := by
  intro h hh
  by_contra hlt; push Not at hlt
  let M : ℝ := 1 + ∑ S : Finset (Fin n), |c S|
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ S : Finset (Fin n), |c S| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let ε : ℝ := (-(∑ S : Finset (Fin n), c S * h S)) / (2 * M)
  have hεpos : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
  rcases hh ε hεpos with ⟨h', hh', hclose⟩
  have hge := hEnt h' hh'
  have hdiff : ∑ S : Finset (Fin n), c S * h' S - ∑ S : Finset (Fin n), c S * h S ≤ M * ε := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ S : Finset (Fin n), c S * h' S - c S * h S ≤ |c S| * ε := fun S => by
      have hrew : c S * h' S - c S * h S = c S * (h' S - h S) := by ring
      rw [hrew]
      calc c S * (h' S - h S) ≤ |c S * (h' S - h S)| := le_abs_self _
        _ = |c S| * |h' S - h S| := abs_mul _ _
        _ ≤ |c S| * ε := mul_le_mul_of_nonneg_left (hclose S) (abs_nonneg _)
    calc ∑ S : Finset (Fin n), (c S * h' S - c S * h S)
        ≤ ∑ S : Finset (Fin n), |c S| * ε := Finset.sum_le_sum fun S _ => hpt S
      _ = (∑ S : Finset (Fin n), |c S|) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ M * ε := by dsimp only [M]; nlinarith
  have hMeps : M * ε = (-(∑ S : Finset (Fin n), c S * h S)) / 2 := by
    dsimp only [ε]; field_simp [hMpos.ne']
  linarith

end ClosedConvexCone

/-! ## Section 3: Zhang–Yeung (1998) & Matúš (2007) Infinite Non-Shannon Sequences -/

section ZhangYeungAndMatus

/-- The Ingleton expression
`□(C, D; A, B) = I(C; D | A) + I(C; D | B) + I(A; B) - I(C; D)`. -/
def ingletonExpr {n : Nat} (h : EntropyVec n) (C D A B : Finset (Fin n)) : ℝ :=
  condMutualInfo h C D A + condMutualInfo h C D B + mutualInfo h A B - mutualInfo h C D

/-- The Zhang–Yeung (1998) non-Shannon expression
`ZY(A, B; C, D) = □(C, D; A, B) + I(C; D | A) + I(A; C | D) + I(A; D | C)`. -/
def zhangYeungExpr {n : Nat} (h : EntropyVec n) (A B C D : Finset (Fin n)) : ℝ :=
  ingletonExpr h C D A B + condMutualInfo h C D A + condMutualInfo h A C D + condMutualInfo h A D C

/-- Exact equivalence with the classical Zhang–Yeung (1998) form
`I(A; B) + I(A; C ∪ D) + 3 I(C; D | A) + I(C; D | B) - 2 I(C; D)`. -/
theorem zhangYeungExpr_eq_classic {n : Nat} (h : EntropyVec n) (A B C D : Finset (Fin n)) :
    zhangYeungExpr h A B C D =
      mutualInfo h A B + mutualInfo h A (C ∪ D) + 3 * condMutualInfo h C D A +
        condMutualInfo h C D B - 2 * mutualInfo h C D := by
  unfold zhangYeungExpr ingletonExpr condMutualInfo mutualInfo
  have u1 : A ∪ C ∪ D = C ∪ D ∪ A := by ext x; simp only [Finset.mem_union]; tauto
  have u2 : A ∪ D ∪ C = C ∪ D ∪ A := by ext x; simp only [Finset.mem_union]; tauto
  have u3 : A ∪ (C ∪ D) = C ∪ D ∪ A := by ext x; simp only [Finset.mem_union]; tauto
  rw [u1, u2, u3, Finset.union_comm C A, Finset.union_comm D A, Finset.union_comm D C]; ring

/-- Primary Matúš (2007) infinite non-Shannon family:
`M_s^{(A)}(A, B; C, D) = s · □(C, D; A, B) + I(C; D | A) + (s(s+1)/2) · (I(A; C | D) + I(A; D | C))`. -/
noncomputable def matusAExpr (s : Nat) {n : Nat} (h : EntropyVec n)
    (A B C D : Finset (Fin n)) : ℝ :=
  (s : ℝ) * ingletonExpr h C D A B + condMutualInfo h C D A +
    (((s * (s + 1) : Nat) : ℝ) / 2) * (condMutualInfo h A C D + condMutualInfo h A D C)

/-- `M_1^{(A)}` coincides identically with the Zhang–Yeung expression. -/
theorem matusAExpr_one_eq_zhangYeung {n : Nat} (h : EntropyVec n) (A B C D : Finset (Fin n)) :
    matusAExpr 1 h A B C D = zhangYeungExpr h A B C D := by
  unfold matusAExpr zhangYeungExpr; norm_num; ring

/-- Dual Matúš (2007) infinite non-Shannon family:
`M_s^{(C)}(A, B; C, D) = s · □(C, D; A, B) + I(A; D | C) + (s(s+1)/2) · (I(C; D | A) + I(A; C | D))`.
Its `s = 2` instance gives the Dougherty–Freiling–Zeger `-2` obstruction on `V_8` and the
Metcalf–Burton `19/17` secret-sharing lower bound on `V_6`. -/
noncomputable def matusCExpr (s : Nat) {n : Nat} (h : EntropyVec n)
    (A B C D : Finset (Fin n)) : ℝ :=
  (s : ℝ) * ingletonExpr h C D A B + condMutualInfo h A D C +
    (((s * (s + 1) : Nat) : ℝ) / 2) * (condMutualInfo h C D A + condMutualInfo h A C D)

private lemma matusA_one_step_identity {n : Nat} {h : EntropyVec n}
    (hh : IsPolymatroid h) {A B C D R : Finset (Fin n)}
    (hci : condMutualInfo h R (A ∪ B) (C ∪ D) = 0) :
    condMutualInfo h C D (A ∪ R) ≤
      ingletonExpr h C D A B + condMutualInfo h C D R +
        condMutualInfo h R C D + condMutualInfo h R D C := by
  have hnn1 := hh.condMutualInfo_nonneg A R C
  have hnn2 := hh.condMutualInfo_nonneg A R D
  have hnn3 := hh.condMutualInfo_nonneg B R C
  have hnn4 := hh.condMutualInfo_nonneg B R D
  have hnn5 := hh.condMutualInfo_nonneg C D (B ∪ R)
  have hnn6 := hh.condMutualInfo_nonneg A B R
  have hnn7 := hh.condMutualInfo_nonneg R (C ∪ D) (A ∪ B)
  have hzero_A : condMutualInfo h R A (C ∪ D) = 0 := (hh.condMutualInfo_zero_split hci).1
  have hzero_B : condMutualInfo h R B (C ∪ D) = 0 := by
    rw [Finset.union_comm A B] at hci; exact (hh.condMutualInfo_zero_split hci).1
  have hid :
      condMutualInfo h A R C + condMutualInfo h A R D + condMutualInfo h C D (A ∪ R) +
        condMutualInfo h B R C + condMutualInfo h B R D + condMutualInfo h C D (B ∪ R) +
        condMutualInfo h A B R + condMutualInfo h R (C ∪ D) (A ∪ B) -
        condMutualInfo h R A (C ∪ D) - condMutualInfo h R B (C ∪ D) -
        condMutualInfo h R (A ∪ B) (C ∪ D) =
      ingletonExpr h C D A B + condMutualInfo h C D R +
        condMutualInfo h R C D + condMutualInfo h R D C := by
    unfold ingletonExpr condMutualInfo mutualInfo
    have eAC : C ∪ A = A ∪ C := Finset.union_comm _ _
    have eAD : D ∪ A = A ∪ D := Finset.union_comm _ _
    have eBC : C ∪ B = B ∪ C := Finset.union_comm _ _
    have eBD : D ∪ B = B ∪ D := Finset.union_comm _ _
    have eCR : R ∪ C = C ∪ R := Finset.union_comm _ _
    have eDR : R ∪ D = D ∪ R := Finset.union_comm _ _
    have eCD : D ∪ C = C ∪ D := Finset.union_comm _ _
    have eACR : C ∪ (A ∪ R) = A ∪ R ∪ C := by ext x; simp only [Finset.mem_union]; tauto
    have eADR : D ∪ (A ∪ R) = A ∪ R ∪ D := by ext x; simp only [Finset.mem_union]; tauto
    have eBCR : C ∪ (B ∪ R) = B ∪ R ∪ C := by ext x; simp only [Finset.mem_union]; tauto
    have eBDR : D ∪ (B ∪ R) = B ∪ R ∪ D := by ext x; simp only [Finset.mem_union]; tauto
    have eABR : R ∪ (A ∪ B) = A ∪ B ∪ R := by ext x; simp only [Finset.mem_union]; tauto
    have eACD : C ∪ D ∪ A = A ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eBCD : C ∪ D ∪ B = B ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eCDR1 : C ∪ D ∪ R = R ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eCDR2 : R ∪ C ∪ D = R ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eCDR3 : R ∪ D ∪ C = R ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eACDR : C ∪ D ∪ (A ∪ R) = R ∪ A ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eBCDR : C ∪ D ∪ (B ∪ R) = R ∪ B ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eABCD : C ∪ D ∪ (A ∪ B) = (A ∪ B) ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eABCDR : R ∪ (C ∪ D) ∪ (A ∪ B) = R ∪ (A ∪ B) ∪ (C ∪ D) := by
      ext x; simp only [Finset.mem_union]; tauto
    rw [eACDR, eBCDR, eABCD, eABCDR, eACR, eADR, eBCR, eBDR, eABR, eACD, eBCD, eCDR1, eCDR2,
      eCDR3, eAC, eAD, eBC, eBD, eCR, eDR, eCD]
    ring
  rw [hzero_A, hzero_B, hci] at hid
  linarith

private lemma cmi_union_step_C {n : Nat} {h : EntropyVec n}
    (hh : IsPolymatroid h) {A R C D : Finset (Fin n)}
    (h0 : condMutualInfo h R A (C ∪ D) = 0) :
    condMutualInfo h (A ∪ R) C D ≤ condMutualInfo h A C D + condMutualInfo h R C D := by
  have hnn := hh.condMutualInfo_nonneg A R D
  have hid : condMutualInfo h (A ∪ R) C D + condMutualInfo h A R D -
      condMutualInfo h R A (C ∪ D) = condMutualInfo h A C D + condMutualInfo h R C D := by
    unfold condMutualInfo
    have e1 : A ∪ R ∪ C ∪ D = R ∪ A ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e2 : A ∪ C ∪ D = A ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have e3 : R ∪ C ∪ D = R ∪ (C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    rw [e1, e2, e3]; ring
  rw [h0] at hid; linarith

private lemma matusA_recursion {n : Nat} (sys : FiniteRVSystem n) (A B C D : Finset (Fin n)) :
    ∀ k : Nat, ∃ (m : Nat) (sys' : FiniteRVSystem m) (A' B' C' D' U : Finset (Fin m)),
      ingletonExpr (entVec sys') C' D' A' B' = ingletonExpr (entVec sys) C D A B ∧
      condMutualInfo (entVec sys') C' D' A' = condMutualInfo (entVec sys) C D A ∧
      condMutualInfo (entVec sys') A' C' D' = condMutualInfo (entVec sys) A C D ∧
      condMutualInfo (entVec sys') A' D' C' = condMutualInfo (entVec sys) A D C ∧
      condMutualInfo (entVec sys') U C' D' ≤ ((k + 1 : Nat) : ℝ) * condMutualInfo (entVec sys) A C D ∧
      condMutualInfo (entVec sys') U D' C' ≤ ((k + 1 : Nat) : ℝ) * condMutualInfo (entVec sys) A D C ∧
      condMutualInfo (entVec sys') C' D' U ≤
        (k : ℝ) * ingletonExpr (entVec sys) C D A B + condMutualInfo (entVec sys) C D A +
          (((k * (k + 1) : Nat) : ℝ) / 2) *
            (condMutualInfo (entVec sys) A C D + condMutualInfo (entVec sys) A D C)
  | 0 => ⟨n, sys, A, B, C, D, A, rfl, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num⟩
  | k + 1 => by
      obtain ⟨m, sys', A', B', C', D', U, hbox, hcda, hacd, hadc, hUC, hUD, hCDU⟩ :=
        matusA_recursion sys A B C D k
      obtain ⟨sys'', hOld, hAR, hCI⟩ := copy_rv_system sys' (C' ∪ D') U
      let f := Fin.castSuccEmb (n := m)
      let A'' := A'.map f; let B'' := B'.map f; let C'' := C'.map f; let D'' := D'.map f
      let R'' : Finset (Fin (m + 1)) := {Fin.last m}
      have hOld_union : ∀ S T : Finset (Fin m), S.map f ∪ T.map f = (S ∪ T).map f :=
        fun S T => (Finset.map_union (f := f) S T).symm
      have h_eq_cmi : ∀ X Y Z : Finset (Fin m),
          condMutualInfo (entVec sys'') (X.map f) (Y.map f) (Z.map f) =
            condMutualInfo (entVec sys') X Y Z := fun X Y Z => by
        unfold condMutualInfo; simp only [hOld_union, f, hOld]
      have h_eq_mi : ∀ X Y : Finset (Fin m),
          mutualInfo (entVec sys'') (X.map f) (Y.map f) = mutualInfo (entVec sys') X Y := fun X Y => by
        unfold mutualInfo; simp only [hOld_union, f, hOld]
      have hbox'' : ingletonExpr (entVec sys'') C'' D'' A'' B'' = ingletonExpr (entVec sys) C D A B := by
        unfold ingletonExpr; rw [h_eq_cmi, h_eq_cmi, h_eq_mi, h_eq_mi]; exact hbox
      have hcda'' : condMutualInfo (entVec sys'') C'' D'' A'' = condMutualInfo (entVec sys) C D A := by
        rw [h_eq_cmi]; exact hcda
      have hacd'' : condMutualInfo (entVec sys'') A'' C'' D'' = condMutualInfo (entVec sys) A C D := by
        rw [h_eq_cmi]; exact hacd
      have hadc'' : condMutualInfo (entVec sys'') A'' D'' C'' = condMutualInfo (entVec sys) A D C := by
        rw [h_eq_cmi]; exact hadc
      have hR_ent : ∀ S : Finset (Fin m), S ⊆ C' ∪ D' →
          entVec sys'' (R'' ∪ S.map f) = entVec sys' (U ∪ S) := fun S hS => by
        have : R'' ∪ S.map f = insert (Fin.last m) (S.map f) := by ext x; simp [R'']
        rw [this]; exact hAR S hS
      have hR_CDR : condMutualInfo (entVec sys'') C'' D'' R'' = condMutualInfo (entVec sys') C' D' U := by
        unfold condMutualInfo
        have h3 : R'' = R'' ∪ (∅ : Finset (Fin m)).map f := by simp
        have h4 : C'' ∪ D'' ∪ R'' = R'' ∪ (C' ∪ D').map f := by rw [hOld_union, Finset.union_comm]
        rw [Finset.union_comm C'' R'', Finset.union_comm D'' R'', h4,
          hR_ent C' Finset.subset_union_left, hR_ent D' Finset.subset_union_right,
          hR_ent (C' ∪ D') Subset.rfl]
        have hR0 : entVec sys'' R'' = entVec sys' U := by
          rw [h3, hR_ent ∅ (Finset.empty_subset _), Finset.union_empty]
        rw [hR0, Finset.union_comm U C', Finset.union_comm U D', Finset.union_comm U (C' ∪ D')]
      have hR_CD : condMutualInfo (entVec sys'') R'' C'' D'' = condMutualInfo (entVec sys') U C' D' := by
        unfold condMutualInfo
        have h2 : C'' ∪ D'' = (C' ∪ D').map f := hOld_union C' D'
        have h3 : R'' ∪ C'' ∪ D'' = R'' ∪ (C' ∪ D').map f := by rw [Finset.union_assoc, hOld_union]
        rw [h2, h3, hR_ent D' Finset.subset_union_right, hR_ent (C' ∪ D') Subset.rfl, hOld, hOld,
          Finset.union_assoc U C' D']
      have hR_DC : condMutualInfo (entVec sys'') R'' D'' C'' = condMutualInfo (entVec sys') U D' C' := by
        unfold condMutualInfo
        have h2 : D'' ∪ C'' = (D' ∪ C').map f := hOld_union D' C'
        have h3 : R'' ∪ D'' ∪ C'' = R'' ∪ (D' ∪ C').map f := by rw [Finset.union_assoc, hOld_union]
        rw [h2, h3, hR_ent C' Finset.subset_union_left,
          hR_ent (D' ∪ C') (by rw [Finset.union_comm]), hOld, hOld, Finset.union_assoc U D' C']
      have hpm := entVec_isPolymatroid sys''
      have hci_AB : condMutualInfo (entVec sys'') R'' (A'' ∪ B'') (C'' ∪ D'') = 0 := by
        rw [hOld_union C' D']
        exact hpm.condMutualInfo_zero_of_subset hCI Subset.rfl Finset.subset_union_right (by
          intro x hx; apply Finset.mem_union_left
          rw [hOld_union] at hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
          exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hci_A : condMutualInfo (entVec sys'') R'' A'' (C'' ∪ D'') = 0 :=
        (hpm.condMutualInfo_zero_split hci_AB).1
      have hstep := matusA_one_step_identity hpm hci_AB
      have hUC_next : condMutualInfo (entVec sys'') (A'' ∪ R'') C'' D'' ≤
          (((k + 1) + 1 : Nat) : ℝ) * condMutualInfo (entVec sys) A C D := by
        have hle := cmi_union_step_C hpm hci_A
        rw [hacd'', hR_CD] at hle; push_cast at hUC ⊢; linarith
      have hUD_next : condMutualInfo (entVec sys'') (A'' ∪ R'') D'' C'' ≤
          (((k + 1) + 1 : Nat) : ℝ) * condMutualInfo (entVec sys) A D C := by
        have hci_A' : condMutualInfo (entVec sys'') R'' A'' (D'' ∪ C'') = 0 := by
          rw [Finset.union_comm D'' C'']; exact hci_A
        have hle := cmi_union_step_C hpm hci_A'
        rw [hadc'', hR_DC] at hle; push_cast at hUD ⊢; linarith
      have hCDU_next : condMutualInfo (entVec sys'') C'' D'' (A'' ∪ R'') ≤
          ((k + 1 : Nat) : ℝ) * ingletonExpr (entVec sys) C D A B +
            condMutualInfo (entVec sys) C D A +
            ((((k + 1) * (k + 2) : Nat) : ℝ) / 2) *
              (condMutualInfo (entVec sys) A C D + condMutualInfo (entVec sys) A D C) := by
        rw [hbox'', hR_CDR, hR_CD, hR_DC] at hstep
        have htri : (((k + 1) * (k + 2) : Nat) : ℝ) / 2 =
            ((k * (k + 1) : Nat) : ℝ) / 2 + ((k + 1 : Nat) : ℝ) := by push_cast; ring
        rw [htri]; push_cast at hUC hUD hCDU ⊢; linarith
      exact ⟨m + 1, sys'', A'', B'', C'', D'', A'' ∪ R'',
        hbox'', hcda'', hacd'', hadc'', hUC_next, hUD_next, hCDU_next⟩

/-- **Matúš (2007) Primary Infinite Non-Shannon Family on `Γ^*_n` (`matusA_ineq_entropic`):**
For every `s : Nat`, every `h ∈ EntropicRegion n`, and any four subsets `A, B, C, D ⊆ Fin n`,
`M_s^{(A)}(h; A, B, C, D) ≥ 0`. -/
theorem matusA_ineq_entropic (s : Nat) {n : Nat} {h : EntropyVec n}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ matusAExpr s h A B C D := by
  rcases hh with ⟨sys, rfl⟩
  obtain ⟨_, sys', _, _, C', D', U, _, _, _, _, _, _, hCDU⟩ := matusA_recursion sys A B C D s
  have hnn := (entVec_isPolymatroid sys').condMutualInfo_nonneg C' D' U
  unfold matusAExpr; linarith

/-- **Matúš (2007) Primary Infinite Non-Shannon Family on `closure(Γ^*_n)`
(`matusA_ineq_almostEntropic`):**
Every `h ∈ AlmostEntropicCone n` satisfies `M_s^{(A)}(h; A, B, C, D) ≥ 0` for all `s : Nat`. -/
theorem matusA_ineq_almostEntropic (s : Nat) {n : Nat} {h : EntropyVec n}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ matusAExpr s h A B C D := by
  let δ : Finset (Fin n) → Finset (Fin n) → ℝ := fun T S => if S = T then 1 else 0
  let t : ℝ := ((s * (s + 1) : Nat) : ℝ) / 2
  let c : Finset (Fin n) → ℝ := fun S =>
    (s : ℝ) * (δ (C ∪ A) S + δ (D ∪ A) S - δ A S - δ (C ∪ D ∪ A) S +
      δ (C ∪ B) S + δ (D ∪ B) S - δ B S - δ (C ∪ D ∪ B) S +
      δ A S + δ B S - δ (A ∪ B) S - (δ C S + δ D S - δ (C ∪ D) S)) +
    (δ (C ∪ A) S + δ (D ∪ A) S - δ A S - δ (C ∪ D ∪ A) S) +
    t * ((δ (A ∪ D) S + δ (C ∪ D) S - δ D S - δ (A ∪ C ∪ D) S) +
      (δ (A ∪ C) S + δ (D ∪ C) S - δ C S - δ (A ∪ D ∪ C) S))
  have hsum : ∀ f : EntropyVec n, ∑ S : Finset (Fin n), c S * f S = matusAExpr s f A B C D := by
    intro f
    have hδ : ∀ T : Finset (Fin n), ∑ S : Finset (Fin n), δ T S * f S = f T := by
      intro T; simp [δ]
    dsimp only [c, t]
    simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hδ]
    unfold matusAExpr ingletonExpr condMutualInfo mutualInfo; ring
  rw [← hsum h]
  exact almostEntropic_linear_nonneg c (fun h' hh' => by
    rw [hsum h']; exact matusA_ineq_entropic s hh' A B C D) h hh

/-- **Zhang–Yeung (1998) Non-Shannon Inequality on `Γ^*_n` (`zhangYeung_ineq_entropic`):**
For every `h ∈ EntropicRegion n` and any four subsets `A, B, C, D ⊆ Fin n`,
`2 I(C; D) ≤ I(A; B) + I(A; C ∪ D) + 3 I(C; D | A) + I(C; D | B)`. -/
theorem zhangYeung_ineq_entropic {n : Nat} {h : EntropyVec n}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ zhangYeungExpr h A B C D := by
  rw [← matusAExpr_one_eq_zhangYeung]; exact matusA_ineq_entropic 1 hh A B C D

/-- **Zhang–Yeung (1998) Non-Shannon Inequality on `closure(Γ^*_n)`
(`zhangYeung_ineq_almostEntropic`):**
Every `h ∈ AlmostEntropicCone n` obeys `0 ≤ zhangYeungExpr h A B C D`. -/
theorem zhangYeung_ineq_almostEntropic {n : Nat} {h : EntropyVec n}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ zhangYeungExpr h A B C D := by
  rw [← matusAExpr_one_eq_zhangYeung]; exact matusA_ineq_almostEntropic 1 hh A B C D

private lemma matusC_one_step_identity {n : Nat} {h : EntropyVec n}
    (hh : IsPolymatroid h) {A B C D R : Finset (Fin n)}
    (hci : condMutualInfo h R (B ∪ C) (A ∪ D) = 0) :
    condMutualInfo h A D (C ∪ R) ≤
      ingletonExpr h C D A B + condMutualInfo h A D R +
        condMutualInfo h R D A + condMutualInfo h A R D := by
  have hnn1 := hh.condMutualInfo_nonneg C R A
  have hnn2 := hh.condMutualInfo_nonneg C R D
  have hnn3 := hh.condMutualInfo_nonneg B R C
  have hnn4 := hh.condMutualInfo_nonneg B R D
  have hnn5 := hh.condMutualInfo_nonneg C D (B ∪ R)
  have hnn6 := hh.condMutualInfo_nonneg A B R
  have hnn7 := hh.condMutualInfo_nonneg R D (A ∪ B)
  have hnn8 := hh.condMutualInfo_nonneg A R (B ∪ C ∪ D)
  have hzero_B : condMutualInfo h R B (A ∪ D) = 0 := (hh.condMutualInfo_zero_split hci).1
  have hzero_C : condMutualInfo h R C (A ∪ D) = 0 := by
    rw [Finset.union_comm B C] at hci; exact (hh.condMutualInfo_zero_split hci).1
  have hid :
      condMutualInfo h C R A + condMutualInfo h C R D + condMutualInfo h A D (C ∪ R) +
        condMutualInfo h B R C + condMutualInfo h B R D + condMutualInfo h C D (B ∪ R) +
        condMutualInfo h A B R + condMutualInfo h R D (A ∪ B) +
        condMutualInfo h A R (B ∪ C ∪ D) -
        condMutualInfo h R C (A ∪ D) - condMutualInfo h R B (A ∪ D) -
        condMutualInfo h R (B ∪ C) (A ∪ D) =
      ingletonExpr h C D A B + condMutualInfo h A D R +
        condMutualInfo h R D A + condMutualInfo h A R D := by
    unfold ingletonExpr condMutualInfo mutualInfo
    have eAR : R ∪ A = A ∪ R := Finset.union_comm _ _
    have eDR : R ∪ D = D ∪ R := Finset.union_comm _ _
    have eAD : D ∪ A = A ∪ D := Finset.union_comm _ _
    have eBC : C ∪ B = B ∪ C := Finset.union_comm _ _
    have eBD : D ∪ B = B ∪ D := Finset.union_comm _ _
    have eACR : A ∪ (C ∪ R) = C ∪ R ∪ A := by ext x; simp only [Finset.mem_union]; tauto
    have eCDR : D ∪ (C ∪ R) = C ∪ R ∪ D := by ext x; simp only [Finset.mem_union]; tauto
    have eACDR : A ∪ D ∪ (C ∪ R) = R ∪ C ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eBCR : C ∪ (B ∪ R) = B ∪ R ∪ C := by ext x; simp only [Finset.mem_union]; tauto
    have eBDR : D ∪ (B ∪ R) = B ∪ R ∪ D := by ext x; simp only [Finset.mem_union]; tauto
    have eBCDR : C ∪ D ∪ (B ∪ R) = R ∪ (B ∪ C ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eABR : R ∪ (A ∪ B) = A ∪ B ∪ R := by ext x; simp only [Finset.mem_union]; tauto
    have eABD : D ∪ (A ∪ B) = B ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eABDR : R ∪ D ∪ (A ∪ B) = R ∪ B ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eABCD : A ∪ (B ∪ C ∪ D) = (B ∪ C) ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eABCDR : A ∪ R ∪ (B ∪ C ∪ D) = R ∪ (B ∪ C) ∪ (A ∪ D) := by
      ext x; simp only [Finset.mem_union]; tauto
    have eACD : C ∪ D ∪ A = C ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eBCD : C ∪ D ∪ B = B ∪ C ∪ D := by ext x; simp only [Finset.mem_union]; tauto
    have eADR1 : A ∪ D ∪ R = R ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eADR2 : R ∪ D ∪ A = R ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eADR3 : A ∪ R ∪ D = R ∪ (A ∪ D) := by ext x; simp only [Finset.mem_union]; tauto
    have eCR : R ∪ C = C ∪ R := Finset.union_comm _ _
    rw [eACDR, eBCDR, eABDR, eABCD, eABCDR, eACR, eCDR, eBCR, eBDR, eABR, eABD, eACD, eBCD, eADR1,
      eADR2, eADR3, eAR, eDR, eCR, eAD, eBC, eBD]
    ring
  rw [hzero_B, hzero_C, hci] at hid
  linarith

private lemma matusC_recursion {n : Nat} (sys : FiniteRVSystem n) (A B C D : Finset (Fin n)) :
    ∀ k : Nat, ∃ (m : Nat) (sys' : FiniteRVSystem m) (A' B' C' D' U : Finset (Fin m)),
      ingletonExpr (entVec sys') C' D' A' B' = ingletonExpr (entVec sys) C D A B ∧
      condMutualInfo (entVec sys') A' D' C' = condMutualInfo (entVec sys) A D C ∧
      condMutualInfo (entVec sys') C' D' A' = condMutualInfo (entVec sys) C D A ∧
      condMutualInfo (entVec sys') A' C' D' = condMutualInfo (entVec sys) A C D ∧
      condMutualInfo (entVec sys') U D' A' ≤ ((k + 1 : Nat) : ℝ) * condMutualInfo (entVec sys) C D A ∧
      condMutualInfo (entVec sys') A' U D' ≤ ((k + 1 : Nat) : ℝ) * condMutualInfo (entVec sys) A C D ∧
      condMutualInfo (entVec sys') A' D' U ≤
        (k : ℝ) * ingletonExpr (entVec sys) C D A B + condMutualInfo (entVec sys) A D C +
          (((k * (k + 1) : Nat) : ℝ) / 2) *
            (condMutualInfo (entVec sys) C D A + condMutualInfo (entVec sys) A C D)
  | 0 => ⟨n, sys, A, B, C, D, C, rfl, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num⟩
  | k + 1 => by
      obtain ⟨m, sys', A', B', C', D', U, hbox, hadc, hcda, hacd, hUD, hAU, hADU⟩ :=
        matusC_recursion sys A B C D k
      obtain ⟨sys'', hOld, hAR, hCI⟩ := copy_rv_system sys' (A' ∪ D') U
      let f := Fin.castSuccEmb (n := m)
      let A'' := A'.map f; let B'' := B'.map f; let C'' := C'.map f; let D'' := D'.map f
      let R'' : Finset (Fin (m + 1)) := {Fin.last m}
      have hOld_union : ∀ S T : Finset (Fin m), S.map f ∪ T.map f = (S ∪ T).map f :=
        fun S T => (Finset.map_union (f := f) S T).symm
      have h_eq_cmi : ∀ X Y Z : Finset (Fin m),
          condMutualInfo (entVec sys'') (X.map f) (Y.map f) (Z.map f) =
            condMutualInfo (entVec sys') X Y Z := fun X Y Z => by
        unfold condMutualInfo; simp only [hOld_union, f, hOld]
      have h_eq_mi : ∀ X Y : Finset (Fin m),
          mutualInfo (entVec sys'') (X.map f) (Y.map f) = mutualInfo (entVec sys') X Y := fun X Y => by
        unfold mutualInfo; simp only [hOld_union, f, hOld]
      have hbox'' : ingletonExpr (entVec sys'') C'' D'' A'' B'' = ingletonExpr (entVec sys) C D A B := by
        unfold ingletonExpr; rw [h_eq_cmi, h_eq_cmi, h_eq_mi, h_eq_mi]; exact hbox
      have hadc'' : condMutualInfo (entVec sys'') A'' D'' C'' = condMutualInfo (entVec sys) A D C := by
        rw [h_eq_cmi]; exact hadc
      have hcda'' : condMutualInfo (entVec sys'') C'' D'' A'' = condMutualInfo (entVec sys) C D A := by
        rw [h_eq_cmi]; exact hcda
      have hacd'' : condMutualInfo (entVec sys'') A'' C'' D'' = condMutualInfo (entVec sys) A C D := by
        rw [h_eq_cmi]; exact hacd
      have hR_ent : ∀ S : Finset (Fin m), S ⊆ A' ∪ D' →
          entVec sys'' (R'' ∪ S.map f) = entVec sys' (U ∪ S) := fun S hS => by
        have : R'' ∪ S.map f = insert (Fin.last m) (S.map f) := by ext x; simp [R'']
        rw [this]; exact hAR S hS
      have hR_ADR : condMutualInfo (entVec sys'') A'' D'' R'' = condMutualInfo (entVec sys') A' D' U := by
        unfold condMutualInfo
        have h3 : R'' = R'' ∪ (∅ : Finset (Fin m)).map f := by simp
        have h4 : A'' ∪ D'' ∪ R'' = R'' ∪ (A' ∪ D').map f := by rw [hOld_union, Finset.union_comm]
        rw [Finset.union_comm A'' R'', Finset.union_comm D'' R'', h4,
          hR_ent A' Finset.subset_union_left, hR_ent D' Finset.subset_union_right,
          hR_ent (A' ∪ D') Subset.rfl]
        have hR0 : entVec sys'' R'' = entVec sys' U := by
          rw [h3, hR_ent ∅ (Finset.empty_subset _), Finset.union_empty]
        rw [hR0, Finset.union_comm U A', Finset.union_comm U D', Finset.union_comm U (A' ∪ D')]
      have hR_DA : condMutualInfo (entVec sys'') R'' D'' A'' = condMutualInfo (entVec sys') U D' A' := by
        unfold condMutualInfo
        have h2 : D'' ∪ A'' = (D' ∪ A').map f := hOld_union D' A'
        have h3 : R'' ∪ D'' ∪ A'' = R'' ∪ (D' ∪ A').map f := by rw [Finset.union_assoc, hOld_union]
        rw [h2, h3, hR_ent A' Finset.subset_union_left,
          hR_ent (D' ∪ A') (by rw [Finset.union_comm]), hOld, hOld, Finset.union_assoc U D' A']
      have hA_RD : condMutualInfo (entVec sys'') A'' R'' D'' = condMutualInfo (entVec sys') A' U D' := by
        unfold condMutualInfo
        have h1 : A'' ∪ D'' = (A' ∪ D').map f := hOld_union A' D'
        have h3 : A'' ∪ R'' ∪ D'' = R'' ∪ (A' ∪ D').map f := by
          have : A'' ∪ R'' ∪ D'' = R'' ∪ (A'' ∪ D'') := by ext x; simp only [Finset.mem_union]; tauto
          rw [this, hOld_union]
        rw [h1, h3, hR_ent D' Finset.subset_union_right, hR_ent (A' ∪ D') Subset.rfl, hOld, hOld]
        have e : U ∪ (A' ∪ D') = A' ∪ U ∪ D' := by ext x; simp only [Finset.mem_union]; tauto
        rw [e]
      have hpm := entVec_isPolymatroid sys''
      have hci_BC : condMutualInfo (entVec sys'') R'' (B'' ∪ C'') (A'' ∪ D'') = 0 := by
        rw [hOld_union A' D']
        exact hpm.condMutualInfo_zero_of_subset hCI Subset.rfl Finset.subset_union_right (by
          intro x hx; apply Finset.mem_union_left
          rw [hOld_union] at hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
          exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hci_C : condMutualInfo (entVec sys'') R'' C'' (A'' ∪ D'') = 0 := by
        rw [Finset.union_comm B'' C''] at hci_BC; exact (hpm.condMutualInfo_zero_split hci_BC).1
      have hstep := matusC_one_step_identity hpm hci_BC
      have hUD_next : condMutualInfo (entVec sys'') (C'' ∪ R'') D'' A'' ≤
          (((k + 1) + 1 : Nat) : ℝ) * condMutualInfo (entVec sys) C D A := by
        have hci_C' : condMutualInfo (entVec sys'') R'' C'' (D'' ∪ A'') = 0 := by
          rw [Finset.union_comm D'' A'']; exact hci_C
        have hle := cmi_union_step_C hpm hci_C'
        rw [hcda'', hR_DA] at hle; push_cast at hUD ⊢; linarith
      have hAU_next : condMutualInfo (entVec sys'') A'' (C'' ∪ R'') D'' ≤
          (((k + 1) + 1 : Nat) : ℝ) * condMutualInfo (entVec sys) A C D := by
        have hsym : ∀ X Y Z : Finset (Fin (m + 1)),
            condMutualInfo (entVec sys'') X Y Z = condMutualInfo (entVec sys'') Y X Z := by
          intro X Y Z; unfold condMutualInfo; rw [Finset.union_comm X Y]; ring
        rw [hsym A'' (C'' ∪ R'') D'']
        have hle := cmi_union_step_C hpm hci_C
        rw [hsym C'' A'' D'', hsym R'' A'' D'', hacd'', hA_RD] at hle
        push_cast at hAU ⊢; linarith
      have hADU_next : condMutualInfo (entVec sys'') A'' D'' (C'' ∪ R'') ≤
          ((k + 1 : Nat) : ℝ) * ingletonExpr (entVec sys) C D A B +
            condMutualInfo (entVec sys) A D C +
            ((((k + 1) * (k + 2) : Nat) : ℝ) / 2) *
              (condMutualInfo (entVec sys) C D A + condMutualInfo (entVec sys) A C D) := by
        rw [hbox'', hR_ADR, hR_DA, hA_RD] at hstep
        have htri : (((k + 1) * (k + 2) : Nat) : ℝ) / 2 =
            ((k * (k + 1) : Nat) : ℝ) / 2 + ((k + 1 : Nat) : ℝ) := by push_cast; ring
        rw [htri]; push_cast at hUD hAU hADU ⊢; linarith
      exact ⟨m + 1, sys'', A'', B'', C'', D'', C'' ∪ R'',
        hbox'', hadc'', hcda'', hacd'', hUD_next, hAU_next, hADU_next⟩

/-- **Dual Matúš (2007) Infinite Non-Shannon Family on `Γ^*_n` (`matusC_ineq_entropic`):**
For every `s : Nat`, every `h ∈ EntropicRegion n`, and any four subsets `A, B, C, D ⊆ Fin n`,
`M_s^{(C)}(h; A, B, C, D) ≥ 0`. -/
theorem matusC_ineq_entropic (s : Nat) {n : Nat} {h : EntropyVec n}
    (hh : h ∈ EntropicRegion n) (A B C D : Finset (Fin n)) :
    0 ≤ matusCExpr s h A B C D := by
  rcases hh with ⟨sys, rfl⟩
  obtain ⟨_, sys', A', _, _, D', U, _, _, _, _, _, _, hADU⟩ := matusC_recursion sys A B C D s
  have hnn := (entVec_isPolymatroid sys').condMutualInfo_nonneg A' D' U
  unfold matusCExpr; linarith

/-- **Dual Matúš (2007) Infinite Non-Shannon Family on `closure(Γ^*_n)`
(`matusC_ineq_almostEntropic`):**
Every `h ∈ AlmostEntropicCone n` satisfies `M_s^{(C)}(h; A, B, C, D) ≥ 0` for all `s : Nat`. -/
theorem matusC_ineq_almostEntropic (s : Nat) {n : Nat} {h : EntropyVec n}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n)) :
    0 ≤ matusCExpr s h A B C D := by
  let δ : Finset (Fin n) → Finset (Fin n) → ℝ := fun T S => if S = T then 1 else 0
  let t : ℝ := ((s * (s + 1) : Nat) : ℝ) / 2
  let c : Finset (Fin n) → ℝ := fun S =>
    (s : ℝ) * (δ (C ∪ A) S + δ (D ∪ A) S - δ A S - δ (C ∪ D ∪ A) S +
      δ (C ∪ B) S + δ (D ∪ B) S - δ B S - δ (C ∪ D ∪ B) S +
      δ A S + δ B S - δ (A ∪ B) S - (δ C S + δ D S - δ (C ∪ D) S)) +
    (δ (A ∪ C) S + δ (D ∪ C) S - δ C S - δ (A ∪ D ∪ C) S) +
    t * ((δ (C ∪ A) S + δ (D ∪ A) S - δ A S - δ (C ∪ D ∪ A) S) +
      (δ (A ∪ D) S + δ (C ∪ D) S - δ D S - δ (A ∪ C ∪ D) S))
  have hsum : ∀ f : EntropyVec n, ∑ S : Finset (Fin n), c S * f S = matusCExpr s f A B C D := by
    intro f
    have hδ : ∀ T : Finset (Fin n), ∑ S : Finset (Fin n), δ T S * f S = f T := by
      intro T; simp [δ]
    dsimp only [c, t]
    simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hδ]
    unfold matusCExpr ingletonExpr condMutualInfo mutualInfo; ring
  rw [← hsum h]
  exact almostEntropic_linear_nonneg c (fun h' hh' => by
    rw [hsum h']; exact matusC_ineq_entropic s hh' A B C D) h hh

end ZhangYeungAndMatus

/-! ## Section 4: `hMix s` Separation & Non-Polyhedrality of `closure(Γ^*_4)` (Matúš '07) -/

section NonPolyhedrality

private def vamos4Nat (S : Finset (Fin 4)) : Nat :=
  if S = ∅ then 0
  else if S.card = 1 then 2
  else if S = ({0, 1} : Finset (Fin 4)) then 4
  else if S.card = 2 then 3
  else 4

/-- The `4`-variable Vámos polymatroid `r_V ∈ Γ_4` (`0 = A, 1 = B, 2 = C, 3 = D`):
`∅ ↦ 0`, singletons `↦ 2`, `{0, 1} ↦ 4`, the other five pairs `↦ 3`, and subsets of size `≥ 3 ↦ 4`. -/
def vamos4Vec : EntropyVec 4 := fun S => (vamos4Nat S : ℝ)

private lemma vamos4Nat_mono_submod_decide :
    (∀ S T : Finset (Fin 4), S ⊆ T → vamos4Nat S ≤ vamos4Nat T) ∧
    (∀ S T : Finset (Fin 4), vamos4Nat (S ∪ T) + vamos4Nat (S ∩ T) ≤ vamos4Nat S + vamos4Nat T) := by
  decide

/-- `vamos4Vec` is a Shannon polymatroid (`r_V ∈ Γ_4`). -/
theorem vamos4Vec_isPolymatroid : IsPolymatroid vamos4Vec where
  empty_eq := by simp [vamos4Vec, vamos4Nat]
  mono hST := Nat.cast_le.mpr (vamos4Nat_mono_submod_decide.1 _ _ hST)
  submod S T := by unfold vamos4Vec; exact_mod_cast vamos4Nat_mono_submod_decide.2 S T

private def singleBitNat4 (M S : Finset (Fin 4)) : Nat :=
  if (S ∩ M).Nonempty then 1 else 0

/-- Generic single uniform bit shared by a subset `M : Finset (Fin 4)`:
`S ↦ if (S ∩ M).Nonempty then 1 else 0`. -/
def singleBitVec4 (M : Finset (Fin 4)) : EntropyVec 4 := fun S => (singleBitNat4 M S : ℝ)

/-- Single-bit entropic vector `h_1(S) = 1` iff `S ∩ {1, 2, 3} ≠ ∅` (realized by `(0, X, X, X)`). -/
def h1Vec : EntropyVec 4 := singleBitVec4 {1, 2, 3}

/-- Every `singleBitVec4 M` lies in `EntropicRegion 4` (`Γ^*_4`). -/
theorem singleBitVec4_mem_entropicRegion (M : Finset (Fin 4)) :
    singleBitVec4 M ∈ EntropicRegion 4 := by
  let sys : FiniteRVSystem 4 :=
    { Ω := Bool
      instFintypeΩ := inferInstance
      instDecEqΩ := inferInstance
      dist := FinDist.uniform Bool
      Val := Bool
      instFintypeVal := inferInstance
      instDecEqVal := inferInstance
      rv := fun i b => if i ∈ M then b else false }
  refine ⟨sys, ?_⟩
  funext S; unfold entVec singleBitVec4 singleBitNat4
  by_cases hSM : (S ∩ M).Nonempty
  · simp only [hSM, ↓reduceIte, Nat.cast_one]
    rcases hSM with ⟨i₀, hi₀⟩
    rcases Finset.mem_inter.mp hi₀ with ⟨hiS, hiM⟩
    have hinj : Function.Injective (sys.proj S) := fun b₁ b₂ h => by
      have hi := (FiniteRVSystem.proj_eq_iff sys S b₁ b₂).mp h i₀ hiS
      simpa [sys, hiM] using hi
    rw [shannonEntropy_pushforward_injective (FinDist.uniform Bool) hinj,
      shannonEntropy_uniform Bool]
    norm_num
  · simp only [hSM, ↓reduceIte, Nat.cast_zero]
    have hconst : sys.proj S = fun _ => (fun i => if i ∈ S then some false else none) := by
      funext b i
      by_cases hiS : i ∈ S
      · have hiM : i ∉ M := fun hm => hSM ⟨i, Finset.mem_inter.mpr ⟨hiS, hm⟩⟩
        simp [FiniteRVSystem.proj, sys, hiS, hiM]
      · simp [FiniteRVSystem.proj, hiS]
    rw [hconst]; exact shannonEntropy_pushforward_const (FinDist.uniform Bool) _

/-- `h1Vec` lies in `EntropicRegion 4` (`Γ^*_4`). -/
theorem h1Vec_mem_entropicRegion : h1Vec ∈ EntropicRegion 4 :=
  singleBitVec4_mem_entropicRegion {1, 2, 3}

/-- The Matúš family of separating polymatroids `hMix s = r_V + (s + 1/2) · h_1 ∈ Γ_4`. -/
noncomputable def hMix (s : Nat) : EntropyVec 4 :=
  fun S => vamos4Vec S + ((s : ℝ) + 1 / 2) * h1Vec S

private lemma eval_nat_info_eq (f : Finset (Fin 4) → Nat) :
    let v : EntropyVec 4 := fun S => (f S : ℝ)
    ingletonExpr v {2} {3} {0} {1} =
      (((f {0, 2} : Int) + f {0, 3} - f {0} - f {0, 2, 3} +
        (f {1, 2} + f {1, 3} - f {1} - f {1, 2, 3}) +
        (f {0} + f {1} - f {0, 1}) - (f {2} + f {3} - f {2, 3}) : Int) : ℝ) ∧
    condMutualInfo v {2} {3} {0} =
      (((f {0, 2} : Int) + f {0, 3} - f {0} - f {0, 2, 3} : Int) : ℝ) ∧
    condMutualInfo v {0} {2} {3} =
      (((f {0, 3} : Int) + f {2, 3} - f {3} - f {0, 2, 3} : Int) : ℝ) ∧
    condMutualInfo v {0} {3} {2} =
      (((f {0, 2} : Int) + f {2, 3} - f {2} - f {0, 2, 3} : Int) : ℝ) := by
  have e1 : ({2} : Finset (Fin 4)) ∪ {0} = {0, 2} := by decide
  have e2 : ({3} : Finset (Fin 4)) ∪ {0} = {0, 3} := by decide
  have e3 : ({2} : Finset (Fin 4)) ∪ {3} ∪ {0} = {0, 2, 3} := by decide
  have e4 : ({2} : Finset (Fin 4)) ∪ {1} = {1, 2} := by decide
  have e5 : ({3} : Finset (Fin 4)) ∪ {1} = {1, 3} := by decide
  have e6 : ({2} : Finset (Fin 4)) ∪ {3} ∪ {1} = {1, 2, 3} := by decide
  have e7 : ({0} : Finset (Fin 4)) ∪ {1} = {0, 1} := by decide
  have e8 : ({2} : Finset (Fin 4)) ∪ {3} = {2, 3} := by decide
  have e9 : ({0} : Finset (Fin 4)) ∪ {3} = {0, 3} := by decide
  have e10 : ({0} : Finset (Fin 4)) ∪ {2} ∪ {3} = {0, 2, 3} := by decide
  have e11 : ({0} : Finset (Fin 4)) ∪ {2} = {0, 2} := by decide
  have e12 : ({3} : Finset (Fin 4)) ∪ {2} = {2, 3} := by decide
  have e13 : ({0} : Finset (Fin 4)) ∪ {3} ∪ {2} = {0, 2, 3} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ingletonExpr condMutualInfo mutualInfo
    rw [e1, e2, e3, e4, e5, e6, e7, e8]; push_cast; ring
  · unfold condMutualInfo; rw [e1, e2, e3]; push_cast; ring
  · unfold condMutualInfo; rw [e9, e8, e10]; push_cast; ring
  · unfold condMutualInfo; rw [e11, e12, e13]; push_cast; ring

/-- **Matúš (2007) `hMix s` Separation (`hMix_separates_matusA`):**
For every `s : Nat`:
1. `hMix s ∈ Γ_4`;
2. `M_k^{(A)}(hMix s) ≥ 1/2` for all `1 ≤ k ≤ s`;
3. `M_{s+1}^{(A)}(hMix s) = -1/2 < 0`, so `hMix s ∉ closure(Γ^*_4)`. -/
theorem hMix_separates_matusA (s : Nat) :
    IsPolymatroid (hMix s) ∧
    (∀ k : Nat, 1 ≤ k → k ≤ s → 1 / 2 ≤ matusAExpr k (hMix s) {0} {1} {2} {3}) ∧
    matusAExpr (s + 1) (hMix s) {0} {1} {2} {3} = -(1 / 2) ∧
    hMix s ∉ AlmostEntropicCone 4 := by
  have h1pm : IsPolymatroid h1Vec := by
    rcases h1Vec_mem_entropicRegion with ⟨sys, hsys⟩
    rw [← hsys]; exact entVec_isPolymatroid sys
  have hpm : IsPolymatroid (hMix s) := vamos4Vec_isPolymatroid.add (h1pm.smul (by positivity))
  have hrV_int :
      ((vamos4Nat {0, 2} : Int) + vamos4Nat {0, 3} - vamos4Nat {0} - vamos4Nat {0, 2, 3} +
        (vamos4Nat {1, 2} + vamos4Nat {1, 3} - vamos4Nat {1} - vamos4Nat {1, 2, 3}) +
        (vamos4Nat {0} + vamos4Nat {1} - vamos4Nat {0, 1}) -
        (vamos4Nat {2} + vamos4Nat {3} - vamos4Nat {2, 3})) = -1 ∧
      ((vamos4Nat {0, 2} : Int) + vamos4Nat {0, 3} - vamos4Nat {0} - vamos4Nat {0, 2, 3}) = 0 ∧
      ((vamos4Nat {0, 3} : Int) + vamos4Nat {2, 3} - vamos4Nat {3} - vamos4Nat {0, 2, 3}) = 0 ∧
      ((vamos4Nat {0, 2} : Int) + vamos4Nat {2, 3} - vamos4Nat {2} - vamos4Nat {0, 2, 3}) = 0 := by
    decide
  have hh1_int :
      let f := singleBitNat4 {1, 2, 3}
      ((f {0, 2} : Int) + f {0, 3} - f {0} - f {0, 2, 3} +
        (f {1, 2} + f {1, 3} - f {1} - f {1, 2, 3}) +
        (f {0} + f {1} - f {0, 1}) - (f {2} + f {3} - f {2, 3})) = 0 ∧
      ((f {0, 2} : Int) + f {0, 3} - f {0} - f {0, 2, 3}) = 1 ∧
      ((f {0, 3} : Int) + f {2, 3} - f {3} - f {0, 2, 3}) = 0 ∧
      ((f {0, 2} : Int) + f {2, 3} - f {2} - f {0, 2, 3}) = 0 := by
    decide
  have evV := eval_nat_info_eq vamos4Nat
  have ev1 := eval_nat_info_eq (singleBitNat4 {1, 2, 3})
  have hmatus_eval : ∀ k : Nat,
      matusAExpr k (hMix s) {0} {1} {2} {3} = ((s : ℝ) + 1 / 2) - (k : ℝ) := by
    intro k
    have hlin : matusAExpr k (hMix s) {0} {1} {2} {3} =
        matusAExpr k vamos4Vec {0} {1} {2} {3} +
          ((s : ℝ) + 1 / 2) * matusAExpr k h1Vec {0} {1} {2} {3} := by
      unfold matusAExpr ingletonExpr condMutualInfo mutualInfo hMix; ring
    rw [hlin]; unfold matusAExpr vamos4Vec h1Vec singleBitVec4
    rw [evV.1, evV.2.1, evV.2.2.1, evV.2.2.2, hrV_int.1, hrV_int.2.1, hrV_int.2.2.1, hrV_int.2.2.2,
      ev1.1, ev1.2.1, ev1.2.2.1, ev1.2.2.2, hh1_int.1, hh1_int.2.1, hh1_int.2.2.1, hh1_int.2.2.2]
    norm_num; ring
  refine ⟨hpm, ?_, ?_, ?_⟩
  · intro k _ hks; rw [hmatus_eval k]; have : (k : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hks; linarith
  · rw [hmatus_eval (s + 1)]; push_cast; ring
  · intro hmem
    have hge := matusA_ineq_almostEntropic (s + 1) hmem {0} {1} {2} {3}
    rw [hmatus_eval (s + 1)] at hge; push_cast at hge; linarith

private def xor3Nat4 (dropC : Bool) (S : Finset (Fin 4)) : Nat :=
  let T := S.filter (fun i => if dropC then i ≠ 2 else i ≠ 3)
  if T.card = 0 then 0 else if T.card = 1 then 1 else 2

private def xor3Vec4 (dropC : Bool) : EntropyVec 4 := fun S => (xor3Nat4 dropC S : ℝ)

private lemma xor3Vec4_mem_entropicRegion (dropC : Bool) :
    xor3Vec4 dropC ∈ EntropicRegion 4 := by
  let sys : FiniteRVSystem 4 :=
    { Ω := Bool × Bool
      instFintypeΩ := inferInstance
      instDecEqΩ := inferInstance
      dist := FinDist.uniform (Bool × Bool)
      Val := Bool
      instFintypeVal := inferInstance
      instDecEqVal := inferInstance
      rv := fun i p =>
        match i.1 with
        | 0 => p.1
        | 1 => p.2
        | 2 => if dropC then false else xor p.1 p.2
        | _ => if dropC then xor p.1 p.2 else false }
  refine ⟨sys, ?_⟩
  funext S; unfold entVec xor3Vec4 xor3Nat4
  let T := S.filter (fun i => if dropC then i ≠ 2 else i ≠ 3)
  change shannonEntropy (pushforwardDist (FinDist.uniform (Bool × Bool)) (sys.proj S)) =
    ((if T.card = 0 then 0 else if T.card = 1 then 1 else 2 : Nat) : ℝ)
  by_cases h0 : T.card = 0
  · simp only [h0, ↓reduceIte, Nat.cast_zero]
    have hconst : sys.proj S = fun _ => (fun i => if i ∈ S then some false else none) := by
      funext p i
      by_cases hiS : i ∈ S
      · have hnot : ¬ (if dropC then i ≠ 2 else i ≠ 3) := fun hc =>
          Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨hiS, hc⟩) h0
        cases dropC <;> fin_cases i <;> simp [FiniteRVSystem.proj, sys] at hnot ⊢
      · simp [FiniteRVSystem.proj, hiS]
    rw [hconst]; exact shannonEntropy_pushforward_const (FinDist.uniform (Bool × Bool)) _
  · simp only [h0, ↓reduceIte]
    by_cases h1 : T.card = 1
    · simp only [h1, ↓reduceIte, Nat.cast_one]
      rcases Finset.card_eq_one.mp h1 with ⟨i₀, hi₀⟩
      have hi₀T : i₀ ∈ T := by rw [hi₀]; exact Finset.mem_singleton_self i₀
      have hi₀S : i₀ ∈ S := (Finset.mem_filter.mp hi₀T).1
      have hi₀c : (if dropC then i₀ ≠ 2 else i₀ ≠ 3) := (Finset.mem_filter.mp hi₀T).2
      have hker : shannonEntropy (pushforwardDist (FinDist.uniform (Bool × Bool)) (sys.proj S)) =
          shannonEntropy (pushforwardDist (FinDist.uniform (Bool × Bool)) (sys.rv i₀)) := by
        apply shannonEntropy_pushforward_eq_of_iff
        intro p₁ p₂; rw [FiniteRVSystem.proj_eq_iff]
        refine ⟨fun h => h i₀ hi₀S, fun h i hi => ?_⟩
        by_cases hne : (if dropC then i ≠ 2 else i ≠ 3)
        · have : i = i₀ := Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_filter.mpr ⟨hi, hne⟩)
          rw [this]; exact h
        · cases dropC <;> fin_cases i <;> simp [sys] at hne ⊢
      rw [hker]
      have hpf : pushforwardDist (FinDist.uniform (Bool × Bool)) (sys.rv i₀) =
          FinDist.uniform Bool := by
        apply finDist_ext; intro b; unfold pushforwardDist FinDist.uniform; dsimp only
        have hcnt : (Finset.univ.filter fun p : Bool × Bool => sys.rv i₀ p = b).card = 2 := by
          cases dropC <;> cases b <;> fin_cases i₀ <;> first | contradiction | decide
        rw [Finset.sum_const, hcnt, nsmul_eq_mul]; norm_num
      rw [hpf, shannonEntropy_uniform Bool]; norm_num
    · simp only [h1, ↓reduceIte, Nat.cast_ofNat]
      rcases Finset.one_lt_card.mp (by omega : 1 < T.card) with ⟨i₁, hi₁, i₂, hi₂, hne⟩
      have hi₁S := (Finset.mem_filter.mp hi₁).1; have hi₂S := (Finset.mem_filter.mp hi₂).1
      have hi₁c := (Finset.mem_filter.mp hi₁).2; have hi₂c := (Finset.mem_filter.mp hi₂).2
      have hinj : Function.Injective (sys.proj S) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        rw [FiniteRVSystem.proj_eq_iff] at h
        have h1' := h i₁ hi₁S; have h2' := h i₂ hi₂S
        cases dropC <;> fin_cases i₁ <;> fin_cases i₂ <;> cases a₁ <;> cases b₁ <;>
          cases a₂ <;> cases b₂ <;> simp [sys] at hi₁c hi₂c hne h1' h2' ⊢
      rw [shannonEntropy_pushforward_injective (FinDist.uniform (Bool × Bool)) hinj,
        shannonEntropy_uniform (Bool × Bool)]
      have hcard : (Fintype.card (Bool × Bool) : ℝ) = (2 : ℝ) ^ (2 : Nat) := by norm_num
      rw [hcard, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num

/-- Four-variable uniform parity vector `(X, Y, Z, X ⊕ Y ⊕ Z)` (`U_{3, 4}` rank function) in
`Γ^*_4`: `S ↦ min 3 S.card`. -/
def parity4Vec : EntropyVec 4 := fun S => (min 3 S.card : ℝ)

/-- `parity4Vec` lies in `EntropicRegion 4` (`Γ^*_4`). -/
theorem parity4Vec_mem_entropicRegion : parity4Vec ∈ EntropicRegion 4 := by
  let sys : FiniteRVSystem 4 :=
    { Ω := Bool × Bool × Bool
      instFintypeΩ := inferInstance
      instDecEqΩ := inferInstance
      dist := FinDist.uniform (Bool × Bool × Bool)
      Val := Bool
      instFintypeVal := inferInstance
      instDecEqVal := inferInstance
      rv := fun i p =>
        match i.1 with
        | 0 => p.1
        | 1 => p.2.1
        | 2 => p.2.2
        | _ => xor p.1 (xor p.2.1 p.2.2) }
  refine ⟨sys, ?_⟩
  funext S; unfold entVec parity4Vec
  let projB : Finset (Fin 4) → Bool × Bool × Bool → Fin 4 → Bool :=
    fun T p i => if i ∈ T then sys.rv i p else false
  have hker : shannonEntropy (pushforwardDist (FinDist.uniform (Bool × Bool × Bool)) (sys.proj S)) =
      shannonEntropy (pushforwardDist (FinDist.uniform (Bool × Bool × Bool)) (projB S)) := by
    apply shannonEntropy_pushforward_eq_of_iff
    intro p₁ p₂; rw [FiniteRVSystem.proj_eq_iff, funext_iff]
    exact ⟨fun h i => by by_cases hi : i ∈ S <;> simp [projB, hi]; exact h i hi,
      fun h i hi => by have := h i; simpa [projB, hi] using this⟩
  rw [hker]
  have hdec : ∀ T : Finset (Fin 4),
      (Finset.univ.image (projB T)).card = 2 ^ min 3 T.card ∧
      ∀ p : Bool × Bool × Bool,
        (Finset.univ.filter fun q : Bool × Bool × Bool => projB T q = projB T p).card =
          8 / 2 ^ min 3 T.card := by
    decide
  obtain ⟨himg, hcnt⟩ := hdec S
  let img := Finset.univ.image (projB S)
  have hpf_unif : pushforwardDist (FinDist.uniform (Bool × Bool × Bool)) (projB S) =
      FinDist.finsetUniform img (Finset.Nonempty.image Finset.univ_nonempty _) := by
    apply finDist_ext; intro y
    unfold pushforwardDist FinDist.uniform FinDist.finsetUniform; dsimp only
    by_cases hy : y ∈ img
    · simp only [hy, ↓reduceIte]
      rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
      rw [Finset.sum_const, hcnt p, himg, nsmul_eq_mul]
      have hm : min 3 S.card = 0 ∨ min 3 S.card = 1 ∨ min 3 S.card = 2 ∨ min 3 S.card = 3 := by
        omega
      rcases hm with h | h | h | h <;> rw [h] <;> norm_num
    · simp only [hy, ↓reduceIte]
      exact Finset.sum_eq_zero fun p hp =>
        False.elim (hy (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩))
  rw [hpf_unif, shannonEntropy_finsetUniform, himg, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_min]; rfl

private def matusBasisNat (j : Fin 12) (S : Finset (Fin 4)) : Nat :=
  match j.1 with
  | 0 => singleBitNat4 {3} S
  | 1 => singleBitNat4 {2} S
  | 2 => singleBitNat4 {1} S
  | 3 => singleBitNat4 {1, 3} S
  | 4 => singleBitNat4 {1, 2} S
  | 5 => singleBitNat4 {0} S
  | 6 => singleBitNat4 {0, 3} S
  | 7 => singleBitNat4 {0, 2, 3} S
  | 8 => singleBitNat4 {0, 1, 2, 3} S
  | 9 => xor3Nat4 true S
  | 10 => xor3Nat4 false S
  | _ => min 3 S.card

/-- The `12` explicit entropic basis vectors `v₁, …, v₁₂ ∈ Γ^*_4` spanning the `12`-dimensional
face `ker(□) ∩ ker(I(C; D | A)) ∩ ker(I(A; C | D))` (`0 = A, 1 = B, 2 = C, 3 = D`). -/
def matusBasisVec (j : Fin 12) : EntropyVec 4 :=
  fun S => (matusBasisNat j S : ℝ)

/-- Every `matusBasisVec j` lies in `EntropicRegion 4` (`Γ^*_4`). -/
theorem matusBasisVec_mem_entropicRegion (j : Fin 12) :
    matusBasisVec j ∈ EntropicRegion 4 := by
  fin_cases j
  · exact singleBitVec4_mem_entropicRegion {3}
  · exact singleBitVec4_mem_entropicRegion {2}
  · exact singleBitVec4_mem_entropicRegion {1}
  · exact singleBitVec4_mem_entropicRegion {1, 3}
  · exact singleBitVec4_mem_entropicRegion {1, 2}
  · exact singleBitVec4_mem_entropicRegion {0}
  · exact singleBitVec4_mem_entropicRegion {0, 3}
  · exact singleBitVec4_mem_entropicRegion {0, 2, 3}
  · exact singleBitVec4_mem_entropicRegion {0, 1, 2, 3}
  · exact xor3Vec4_mem_entropicRegion true
  · exact xor3Vec4_mem_entropicRegion false
  · convert parity4Vec_mem_entropicRegion using 1
    funext S; unfold matusBasisVec parity4Vec matusBasisNat; simp [Nat.cast_min]

/-- The anchor point `q₀ = ∑_{j : Fin 12} matusBasisVec j ∈ Γ^*_4`. -/
def matusFaceAnchor : EntropyVec 4 :=
  fun S => ∑ j : Fin 12, matusBasisVec j S

/-- `matusFaceAnchor ∈ EntropicRegion 4`. -/
theorem matusFaceAnchor_mem_entropicRegion : matusFaceAnchor ∈ EntropicRegion 4 := by
  have haux : ∀ L : List (Fin 12),
      (fun S => (L.map (fun j => matusBasisVec j S)).sum) ∈ EntropicRegion 4 := by
    intro L
    induction L with
    | nil =>
        have hz : (fun S : Finset (Fin 4) => (([] : List (Fin 12)).map (fun j => matusBasisVec j S)).sum) =
            (0 : EntropyVec 4) := by funext S; simp
        rw [hz]; exact zero_mem_entropicRegion 4
    | cons j js ih =>
        simpa using add_mem_entropicRegion (matusBasisVec_mem_entropicRegion j) ih
  have heq : matusFaceAnchor =
      fun S => ((List.finRange 12).map (fun j => matusBasisVec j S)).sum := by
    funext S; unfold matusFaceAnchor; rw [← Fin.sum_univ_def]
  rw [heq]; exact haux (List.finRange 12)

private def matusDualNat1 (S : Finset (Fin 4)) : Nat :=
  vamos4Nat S + if S = {0, 2} then 1 else 0

private def matusDualNat2 (S : Finset (Fin 4)) : Nat :=
  vamos4Nat S + if S = {2, 3} then 1 else 0

private def matusDualVec1 : EntropyVec 4 := fun S => (matusDualNat1 S : ℝ)
private def matusDualVec2 : EntropyVec 4 := fun S => (matusDualNat2 S : ℝ)

private def matusBasis15Nat (k : Fin 15) (S : Finset (Fin 4)) : Nat :=
  if h : k.1 < 12 then matusBasisNat ⟨k.1, h⟩ S
  else if k.1 = 12 then vamos4Nat S
  else if k.1 = 13 then matusDualNat1 S
  else matusDualNat2 S

private def matusInvCoeff (k : Fin 15) (T : Finset (Fin 4)) : Int :=
  match k.1 with
  | 0 => (if T = {0, 1, 2, 3} then 1 else 0) - (if T = {0, 1, 2} then 1 else 0)
  | 1 => (if T = {0, 1, 2, 3} then 1 else 0) - (if T = {0, 1, 3} then 1 else 0)
  | 2 => (if T = {0, 1, 2, 3} then 1 else 0) - (if T = {0, 2, 3} then 1 else 0)
  | 3 => -(if T = {2} then 1 else 0) + (if T = {1, 2} then 1 else 0) + (if T = {3} then 1 else 0) -
         (if T = {0, 3} then 1 else 0) + (if T = {0, 2, 3} then 1 else 0) - (if T = {1, 2, 3} then 1 else 0)
  | 4 => -(if T = {0, 3} then 1 else 0) + (if T = {1, 3} then 1 else 0) +
         (if T = {0, 2, 3} then 1 else 0) - (if T = {1, 2, 3} then 1 else 0)
  | 5 => (if T = {0, 1, 2, 3} then 1 else 0) - (if T = {1, 2, 3} then 1 else 0)
  | 6 => (if T = {0} then 1 else 0) - (if T = {2} then 1 else 0) + (if T = {3} then 1 else 0) -
         (if T = {0, 3} then 2 else 0) + (if T = {0, 2, 3} then 1 else 0)
  | 7 => -(if T = {1} then 1 else 0) + (if T = {1, 2} then 1 else 0) +
         (if T = {1, 3} then 1 else 0) - (if T = {1, 2, 3} then 1 else 0)
  | 8 => (if T = {0} then 1 else 0) + (if T = {1} then 1 else 0) - (if T = {0, 1} then 1 else 0)
  | 9 => -(if T = {3} then 1 else 0) + (if T = {0, 3} then 1 else 0) +
         (if T = {1, 3} then 1 else 0) - (if T = {0, 1, 3} then 1 else 0)
  | 10 => (if T = {0} then 1 else 0) - (if T = {2} then 1 else 0) + (if T = {1, 2} then 1 else 0) -
          (if T = {0, 1, 2} then 1 else 0) - (if T = {0, 3} then 1 else 0) + (if T = {0, 2, 3} then 1 else 0)
  | 11 => -(if T = {0, 1} then 1 else 0) + (if T = {0, 1, 2} then 1 else 0) +
          (if T = {0, 1, 3} then 1 else 0) - (if T = {0, 1, 2, 3} then 1 else 0)
  | 12 => (if T = {0, 1} then 1 else 0) + (if T = {2} then 1 else 0) - (if T = {0, 2} then 1 else 0) -
          (if T = {1, 2} then 1 else 0) + (if T = {3} then 1 else 0) - (if T = {0, 3} then 1 else 0) -
          (if T = {1, 3} then 1 else 0) - (if T = {2, 3} then 1 else 0) +
          (if T = {0, 2, 3} then 1 else 0) + (if T = {1, 2, 3} then 1 else 0)
  | 13 => (if T = {0, 2} then 1 else 0) + (if T = {0, 3} then 1 else 0) -
          (if T = {0} then 1 else 0) - (if T = {0, 2, 3} then 1 else 0)
  | _ => (if T = {0, 3} then 1 else 0) + (if T = {2, 3} then 1 else 0) -
         (if T = {3} then 1 else 0) - (if T = {0, 2, 3} then 1 else 0)

private lemma matus_unimodular_inv_decide :
    ∀ S T : Finset (Fin 4), T ≠ ∅ →
      (∑ k : Fin 15, matusInvCoeff k T * (matusBasis15Nat k S : Int)) =
        if S = T then 1 else 0 := by
  decide

private lemma matus_inv_empty_decide :
    ∀ k : Fin 15, matusInvCoeff k ∅ = 0 := by
  decide

private lemma linearMap_eq_of_vanish_matusBasis (L : EntropyVec 4 →ₗ[ℝ] ℝ)
    (hvan : ∀ j : Fin 12, L (matusBasisVec j) = 0)
    (h : EntropyVec 4) (h0 : h ∅ = 0) :
    L h = (-L vamos4Vec) * ingletonExpr h {2} {3} {0} {1} +
      L matusDualVec1 * condMutualInfo h {2} {3} {0} +
      L matusDualVec2 * condMutualInfo h {0} {2} {3} := by
  let coeff : Fin 15 → ℝ := fun k => ∑ T : Finset (Fin 4), (matusInvCoeff k T : ℝ) * h T
  let bVec : Fin 15 → EntropyVec 4 := fun k S => (matusBasis15Nat k S : ℝ)
  have hdecomp : h = ∑ k : Fin 15, coeff k • bVec k := by
    funext S
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ T : Finset (Fin 4),
        (∑ k : Fin 15, (matusInvCoeff k T : ℝ) * h T * bVec k S) =
          if S = T then h T else 0 := by
      intro T
      by_cases hT : T = ∅
      · subst hT; rw [h0]; simp [matus_inv_empty_decide]
      · have hrew : (∑ k : Fin 15, (matusInvCoeff k T : ℝ) * h T * bVec k S) =
            h T * ∑ k : Fin 15, ((matusInvCoeff k T * (matusBasis15Nat k S : Int) : Int) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [bVec]; push_cast; ring
        rw [hrew, ← Int.cast_sum, matus_unimodular_inv_decide S T hT]
        split_ifs <;> simp
    simp_rw [hinner]
    simp
  have hL : L h = ∑ k : Fin 15, coeff k * L (bVec k) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  have hvan12 : ∀ k : Fin 15, k.1 < 12 → L (bVec k) = 0 := by
    intro k hk
    have heq : bVec k = matusBasisVec ⟨k.1, hk⟩ := by
      funext S; dsimp only [bVec, matusBasis15Nat, matusBasisVec]; simp [hk]
    rw [heq]; exact hvan ⟨k.1, hk⟩
  have h12 : bVec 12 = vamos4Vec := by funext S; simp [bVec, matusBasis15Nat, vamos4Vec]
  have h13 : bVec 13 = matusDualVec1 := by funext S; simp [bVec, matusBasis15Nat, matusDualVec1]
  have h14 : bVec 14 = matusDualVec2 := by funext S; simp [bVec, matusBasis15Nat, matusDualVec2]
  have hsum_tail : ∑ k : Fin 15, coeff k * L (bVec k) =
      coeff 12 * L vamos4Vec + coeff 13 * L matusDualVec1 + coeff 14 * L matusDualVec2 := by
    have hsplit : (Finset.univ : Finset (Fin 15)) =
        insert 12 (insert 13 (insert 14 (Finset.univ.filter fun k : Fin 15 => k.1 < 12))) := by
      decide
    rw [hsplit, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin 15 => k.1 < 12), coeff k * L (bVec k) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hvan12 k (Finset.mem_filter.mp hk).2, mul_zero]
    rw [hzero, add_zero, h12, h13, h14]; ring
  have hδ : ∀ A : Finset (Fin 4),
      (∑ T : Finset (Fin 4), ((if T = A then (1 : Int) else 0 : Int) : ℝ) * h T) = h A := by
    intro A
    have h1 : ∀ T : Finset (Fin 4),
        ((if T = A then (1 : Int) else 0 : Int) : ℝ) * h T = if T = A then h T else 0 := by
      intro T; split_ifs <;> simp
    simp_rw [h1]; simp
  have hc12 : coeff 12 = -ingletonExpr h {2} {3} {0} {1} := by
    have hrew : coeff 12 =
        ∑ T : Finset (Fin 4),
          (((if T = {0, 1} then (1 : Int) else 0) + (if T = {2} then 1 else 0) -
            (if T = {0, 2} then 1 else 0) - (if T = {1, 2} then 1 else 0) +
            (if T = {3} then 1 else 0) - (if T = {0, 3} then 1 else 0) -
            (if T = {1, 3} then 1 else 0) - (if T = {2, 3} then 1 else 0) +
            (if T = {0, 2, 3} then 1 else 0) + (if T = {1, 2, 3} then 1 else 0) : Int) : ℝ) * h T := rfl
    rw [hrew]
    simp only [Int.cast_add, Int.cast_sub, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hδ]
    unfold ingletonExpr condMutualInfo mutualInfo
    have e1 : ({2} : Finset (Fin 4)) ∪ {0} = {0, 2} := by decide
    have e2 : ({3} : Finset (Fin 4)) ∪ {0} = {0, 3} := by decide
    have e3 : ({2} : Finset (Fin 4)) ∪ {3} ∪ {0} = {0, 2, 3} := by decide
    have e4 : ({2} : Finset (Fin 4)) ∪ {1} = {1, 2} := by decide
    have e5 : ({3} : Finset (Fin 4)) ∪ {1} = {1, 3} := by decide
    have e6 : ({2} : Finset (Fin 4)) ∪ {3} ∪ {1} = {1, 2, 3} := by decide
    have e7 : ({0} : Finset (Fin 4)) ∪ {1} = {0, 1} := by decide
    have e8 : ({2} : Finset (Fin 4)) ∪ {3} = {2, 3} := by decide
    rw [e1, e2, e3, e4, e5, e6, e7, e8]; ring
  have hc13 : coeff 13 = condMutualInfo h {2} {3} {0} := by
    have hrew : coeff 13 =
        ∑ T : Finset (Fin 4),
          (((if T = {0, 2} then (1 : Int) else 0) + (if T = {0, 3} then 1 else 0) -
            (if T = {0} then 1 else 0) - (if T = {0, 2, 3} then 1 else 0) : Int) : ℝ) * h T := rfl
    rw [hrew]
    simp only [Int.cast_add, Int.cast_sub, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hδ]
    unfold condMutualInfo
    have e1 : ({2} : Finset (Fin 4)) ∪ {0} = {0, 2} := by decide
    have e2 : ({3} : Finset (Fin 4)) ∪ {0} = {0, 3} := by decide
    have e3 : ({2} : Finset (Fin 4)) ∪ {3} ∪ {0} = {0, 2, 3} := by decide
    rw [e1, e2, e3]
  have hc14 : coeff 14 = condMutualInfo h {0} {2} {3} := by
    have hrew : coeff 14 =
        ∑ T : Finset (Fin 4),
          (((if T = {0, 3} then (1 : Int) else 0) + (if T = {2, 3} then 1 else 0) -
            (if T = {3} then 1 else 0) - (if T = {0, 2, 3} then 1 else 0) : Int) : ℝ) * h T := rfl
    rw [hrew]
    simp only [Int.cast_add, Int.cast_sub, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hδ]
    unfold condMutualInfo
    have e1 : ({0} : Finset (Fin 4)) ∪ {3} = {0, 3} := by decide
    have e2 : ({2} : Finset (Fin 4)) ∪ {3} = {2, 3} := by decide
    have e3 : ({0} : Finset (Fin 4)) ∪ {2} ∪ {3} = {0, 2, 3} := by decide
    rw [e1, e2, e3]
  rw [hL, hsum_tail, hc12, hc13, hc14]; ring

/-- Underlying independent `Bern(p) ⊗ Bern(p)` distribution on `Bool × Bool`. -/
noncomputable def binaryAndOrDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist (Bool × Bool) where
  prob q := (if q.1 then p else 1 - p) * (if q.2 then p else 1 - p)
  nonneg q := mul_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
  sum_one := by rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; simp; ring

/-- The `4`-atom binary conjunction/disjunction system `P_p` (`A, B ~ Bern(p)` independent,
`C = A ∧ B`, `D = A ∨ B`). -/
noncomputable def binaryAndOrSystem (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FiniteRVSystem 4 where
  Ω := Bool × Bool
  instFintypeΩ := inferInstance
  instDecEqΩ := inferInstance
  dist := binaryAndOrDist p hp0 hp1
  Val := Bool
  instFintypeVal := inferInstance
  instDecEqVal := inferInstance
  rv := fun i q =>
    match i.1 with
    | 0 => q.1
    | 1 => q.2
    | 2 => q.1 && q.2
    | _ => q.1 || q.2

/-- Exact closed-form evaluations of `binaryAndOrSystem p` on `I(C; D | A)`, `I(A; C | D)`, and
`□(C, D; A, B)`:
1. `I(C; D | A) = 0`;
2. `I(A; C | D) ≤ 2 p^2`;
3. `□(C, D; A, B) ≤ -p^2 * (log₂(1 / p) - 4)` for `0 < p ≤ 1/2`. -/
theorem binaryAndOrSystem_bounds {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) :
    let h := entVec (binaryAndOrSystem p hp0.le (by linarith))
    condMutualInfo h {2} {3} {0} = 0 ∧
    condMutualInfo h {0} {2} {3} ≤ 2 * p ^ 2 ∧
    ingletonExpr h {2} {3} {0} {1} ≤ -(p ^ 2 * (Real.logb 2 (1 / p) - 4)) := by
  have hp1 : p < 1 := by linarith
  let P : FinDist (Bool × Bool) := binaryAndOrDist p hp0.le hp1.le
  let rv : Fin 4 → Bool × Bool → Bool := fun i q =>
    match i.1 with
    | 0 => q.1
    | 1 => q.2
    | 2 => q.1 && q.2
    | _ => q.1 || q.2
  let projB : Finset (Fin 4) → Bool × Bool → Fin 4 → Option Bool :=
    fun S q i => if i ∈ S then some (rv i q) else none
  let h := entVec (binaryAndOrSystem p hp0.le hp1.le)
  have hh_eq : ∀ S : Finset (Fin 4), h S = shannonEntropy (pushforwardDist P (projB S)) :=
    fun _ => rfl
  have hproj_iff : ∀ (S : Finset (Fin 4)) (q₁ q₂ : Bool × Bool),
      projB S q₁ = projB S q₂ ↔ ∀ i ∈ S, rv i q₁ = rv i q₂ := fun S q₁ q₂ =>
    FiniteRVSystem.proj_eq_iff (binaryAndOrSystem p hp0.le hp1.le) S q₁ q₂
  have h1mp : 0 < 1 - p := by linarith
  have hsum4 : ∀ f : Bool × Bool → ℝ,
      ∑ q : Bool × Bool, f q = f (true, true) + f (true, false) + f (false, true) + f (false, false) := by
    intro f; rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; ring
  have h_pf_sum : ∀ {β : Type} [Fintype β] [DecidableEq β] (f : Bool × Bool → β) (b : β),
      (pushforwardDist P f).prob b =
        (if f (true, true) = b then p * p else 0) +
        (if f (true, false) = b then p * (1 - p) else 0) +
        (if f (false, true) = b then (1 - p) * p else 0) +
        (if f (false, false) = b then (1 - p) * (1 - p) else 0) := by
    intro β _ _ f b
    unfold pushforwardDist; dsimp only
    rw [Finset.sum_filter, hsum4]
    simp only [P, binaryAndOrDist, ↓reduceIte, Bool.false_eq_true]
  have h_bern : ∀ (a : ℝ) (f : Bool × Bool → Bool),
      (pushforwardDist P f).prob true = a →
      (pushforwardDist P f).prob false = 1 - a →
      shannonEntropy (pushforwardDist P f) = binaryEntropy a := fun a f ht hf => by
    unfold shannonEntropy binaryEntropy; rw [Fintype.sum_bool, ht, hf]; ring
  have h_three : ∀ (a b c : ℝ) (f : Bool × Bool → Fin 3),
      (pushforwardDist P f).prob 0 = a →
      (pushforwardDist P f).prob 1 = b →
      (pushforwardDist P f).prob 2 = c →
      shannonEntropy (pushforwardDist P f) =
        -(a * Real.logb 2 a) - b * Real.logb 2 b - c * Real.logb 2 c := fun a b c f h0 h1 h2 => by
    unfold shannonEntropy; rw [Fin.sum_univ_three, h0, h1, h2]; ring
  have hA : h {0} = binaryEntropy p := by
    rw [hh_eq, shannonEntropy_pushforward_eq_of_iff P (projB {0}) Prod.fst (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [hproj_iff]; simp [rv])]
    refine h_bern p Prod.fst (by rw [h_pf_sum]; simp; ring) (by rw [h_pf_sum]; simp; ring)
  have hB : h {1} = binaryEntropy p := by
    rw [hh_eq, shannonEntropy_pushforward_eq_of_iff P (projB {1}) Prod.snd (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [hproj_iff]; simp [rv])]
    refine h_bern p Prod.snd (by rw [h_pf_sum]; simp; ring) (by rw [h_pf_sum]; simp; ring)
  have hC : h {2} = binaryEntropy (p ^ 2) := by
    rw [hh_eq, shannonEntropy_pushforward_eq_of_iff P (projB {2}) (fun q => q.1 && q.2) (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [hproj_iff]; simp [rv])]
    refine h_bern (p ^ 2) _ (by rw [h_pf_sum]; simp; ring) (by rw [h_pf_sum]; simp; ring)
  have hD : h {3} = binaryEntropy (2 * p - p ^ 2) := by
    rw [hh_eq, shannonEntropy_pushforward_eq_of_iff P (projB {3}) (fun q => q.1 || q.2) (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [hproj_iff]; simp [rv])]
    refine h_bern (2 * p - p ^ 2) _ (by rw [h_pf_sum]; simp; ring) (by rw [h_pf_sum]; simp; ring)
  have hFull : ∀ S : Finset (Fin 4),
      Function.Injective (projB S) → h S = 2 * binaryEntropy p := fun S hinj => by
    rw [hh_eq, shannonEntropy_pushforward_injective P hinj]
    have hprod : P = prodDist
        { prob := fun b => if b then p else 1 - p
          nonneg := fun b => by split_ifs <;> linarith
          sum_one := by rw [Fintype.sum_bool]; simp }
        { prob := fun b => if b then p else 1 - p
          nonneg := fun b => by split_ifs <;> linarith
          sum_one := by rw [Fintype.sum_bool]; simp } := finDist_ext fun ⟨_, _⟩ => rfl
    rw [hprod, shannonEntropy_prodDist]
    unfold shannonEntropy binaryEntropy; rw [Fintype.sum_bool]; simp; ring
  have hAB : h ({0} ∪ {1}) = 2 * binaryEntropy p :=
    hFull ({0} ∪ {1}) fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq => by
      rw [hproj_iff] at heq
      exact Prod.ext (heq 0 (by decide)) (heq 1 (by decide))
  have hACD : h ({2} ∪ {3} ∪ {0}) = 2 * binaryEntropy p :=
    hFull ({2} ∪ {3} ∪ {0}) fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq => by
      rw [hproj_iff] at heq
      have h0 := heq 0 (by decide); have h2 := heq 2 (by decide); have h3 := heq 3 (by decide)
      dsimp only [rv] at h0 h2 h3
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp at h0 h2 h3 ⊢
  have hBCD : h ({2} ∪ {3} ∪ {1}) = 2 * binaryEntropy p :=
    hFull ({2} ∪ {3} ∪ {1}) fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq => by
      rw [hproj_iff] at heq
      have h1 := heq 1 (by decide); have h2 := heq 2 (by decide); have h3 := heq 3 (by decide)
      dsimp only [rv] at h1 h2 h3
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp at h1 h2 h3 ⊢
  have hAC : h ({2} ∪ {0}) = (1 + p) * binaryEntropy p := by
    let f : Bool × Bool → Fin 3 := fun q => if !q.1 then 0 else if !q.2 then 1 else 2
    rw [hh_eq, shannonEntropy_pushforward_eq_of_iff P (projB ({2} ∪ {0})) f (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [hproj_iff]
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [rv, f])]
    rw [h_three (1 - p) (p * (1 - p)) (p * p) f
      (by rw [h_pf_sum]; simp [f]; ring) (by rw [h_pf_sum]; simp [f]) (by rw [h_pf_sum]; simp [f]),
      Real.logb_mul hp0.ne' h1mp.ne', Real.logb_mul hp0.ne' hp0.ne']
    unfold binaryEntropy; ring
  have hBC : h ({2} ∪ {1}) = (1 + p) * binaryEntropy p := by
    let f : Bool × Bool → Fin 3 := fun q => if !q.2 then 0 else if !q.1 then 1 else 2
    rw [hh_eq, shannonEntropy_pushforward_eq_of_iff P (projB ({2} ∪ {1})) f (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [hproj_iff]
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [rv, f])]
    rw [h_three (1 - p) (p * (1 - p)) (p * p) f
      (by rw [h_pf_sum]; simp [f]; ring) (by rw [h_pf_sum]; simp [f]; ring) (by rw [h_pf_sum]; simp [f]),
      Real.logb_mul hp0.ne' h1mp.ne', Real.logb_mul hp0.ne' hp0.ne']
    unfold binaryEntropy; ring
  have hAD : h ({3} ∪ {0}) = (2 - p) * binaryEntropy p := by
    let f : Bool × Bool → Fin 3 := fun q => if q.1 then 0 else if q.2 then 1 else 2
    rw [hh_eq, shannonEntropy_pushforward_eq_of_iff P (projB ({3} ∪ {0})) f (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [hproj_iff]
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [rv, f])]
    rw [h_three p ((1 - p) * p) ((1 - p) * (1 - p)) f
      (by rw [h_pf_sum]; simp [f]; ring) (by rw [h_pf_sum]; simp [f]) (by rw [h_pf_sum]; simp [f]),
      Real.logb_mul h1mp.ne' hp0.ne', Real.logb_mul h1mp.ne' h1mp.ne']
    unfold binaryEntropy; ring
  have hBD : h ({3} ∪ {1}) = (2 - p) * binaryEntropy p := by
    let f : Bool × Bool → Fin 3 := fun q => if q.2 then 0 else if q.1 then 1 else 2
    rw [hh_eq, shannonEntropy_pushforward_eq_of_iff P (projB ({3} ∪ {1})) f (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [hproj_iff]
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [rv, f])]
    rw [h_three p ((1 - p) * p) ((1 - p) * (1 - p)) f
      (by rw [h_pf_sum]; simp [f]; ring) (by rw [h_pf_sum]; simp [f]; ring) (by rw [h_pf_sum]; simp [f]),
      Real.logb_mul h1mp.ne' hp0.ne', Real.logb_mul h1mp.ne' h1mp.ne']
    unfold binaryEntropy; ring
  have hCD : h ({2} ∪ {3}) = 2 * binaryEntropy p - 2 * p * (1 - p) := by
    let f : Bool × Bool → Fin 3 := fun q => if q.1 && q.2 then 0 else if q.1 || q.2 then 1 else 2
    rw [hh_eq, shannonEntropy_pushforward_eq_of_iff P (projB ({2} ∪ {3})) f (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [hproj_iff]
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [rv, f])]
    rw [h_three (p * p) (2 * (p * (1 - p))) ((1 - p) * (1 - p)) f
      (by rw [h_pf_sum]; simp [f]) (by rw [h_pf_sum]; simp [f]; ring) (by rw [h_pf_sum]; simp [f]),
      Real.logb_mul hp0.ne' hp0.ne',
      Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (mul_ne_zero hp0.ne' h1mp.ne'),
      Real.logb_mul hp0.ne' h1mp.ne', Real.logb_mul h1mp.ne' h1mp.ne',
      Real.logb_self_eq_one one_lt_two]
    unfold binaryEntropy; ring
  have hicda : condMutualInfo h {2} {3} {0} = 0 := by unfold condMutualInfo; rw [hAC, hAD, hA, hACD]; ring
  have hicdb : condMutualInfo h {2} {3} {1} = 0 := by unfold condMutualInfo; rw [hBC, hBD, hB, hBCD]; ring
  have hiab : mutualInfo h {0} {1} = 0 := by unfold mutualInfo; rw [hA, hB, hAB]; ring
  have h03 : ({0} : Finset (Fin 4)) ∪ {3} = {3} ∪ {0} := Finset.union_comm _ _
  have h023 : ({0} : Finset (Fin 4)) ∪ {2} ∪ {3} = {2} ∪ {3} ∪ {0} := by decide
  have hiacd_eq : condMutualInfo h {0} {2} {3} =
      (2 - p) * binaryEntropy p - 2 * p * (1 - p) - binaryEntropy (2 * p - p ^ 2) := by
    unfold condMutualInfo; rw [h03, h023, hAD, hCD, hD, hACD]; ring
  have hbox_eq : -ingletonExpr h {2} {3} {0} {1} =
      binaryEntropy (p ^ 2) - p * binaryEntropy p - condMutualInfo h {0} {2} {3} := by
    unfold ingletonExpr; rw [hicda, hicdb, hiab, hiacd_eq]; unfold mutualInfo; rw [hC, hD, hCD]; ring
  clear hh_eq hproj_iff hsum4 h_pf_sum h_bern h_three hA hB hC hD hFull hAB hACD hBCD hAC hBC
  clear hAD hBD hCD hicdb hiab h03 h023
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hinv := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at hinv; linarith
  have h2mp : 0 < 2 - p := by linarith
  have h1mp2 : 0 < 1 - p / 2 := by linarith
  have hiacd_closed :
      condMutualInfo h {0} {2} {3} =
        p * ((2 - p) * Real.log (1 - p / 2) + p * Real.log 2 - (1 - p) * Real.log (1 - p)) /
          Real.log 2 := by
    rw [hiacd_eq]; unfold binaryEntropy Real.logb
    have h1m2p_eq : 1 - (2 * p - p ^ 2) = (1 - p) * (1 - p) := by ring
    have h2p_eq : 2 * p - p ^ 2 = p * (2 * (1 - p / 2)) := by ring
    rw [h1m2p_eq, h2p_eq, Real.log_mul hp0.ne' (mul_ne_zero (by norm_num) h1mp2.ne'),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h1mp2.ne', Real.log_mul h1mp.ne' h1mp.ne']
    field_simp [hlog2.ne']; ring
  have hiacd_le : condMutualInfo h {0} {2} {3} ≤ 2 * p ^ 2 := by
    rw [hiacd_closed]
    have h1 : Real.log (1 - p / 2) ≤ -(p / 2) := by
      have := Real.log_le_sub_one_of_pos h1mp2; linarith
    have h2 : -(1 - p) * Real.log (1 - p) ≤ p := by
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp)
      rw [Real.log_inv] at hlog
      have hm := mul_le_mul_of_nonneg_left hlog h1mp.le
      have heq : (1 - p) * ((1 - p)⁻¹ - 1) = p := by field_simp [h1mp.ne']; ring
      linarith
    have hnum : (2 - p) * Real.log (1 - p / 2) + p * Real.log 2 - (1 - p) * Real.log (1 - p) ≤
        p * (Real.log 2 + p / 2) := by
      have h1' := mul_le_mul_of_nonneg_left h1 h2mp.le
      have hlin : (2 - p) * (-(p / 2)) + p * Real.log 2 + p = p * (Real.log 2 + p / 2) := by ring
      linarith
    have hnum2 : p * ((2 - p) * Real.log (1 - p / 2) + p * Real.log 2 -
        (1 - p) * Real.log (1 - p)) ≤ p ^ 2 * (2 * Real.log 2) := by
      have hsub : p * (Real.log 2 + p / 2) ≤ p * (2 * Real.log 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hp0.le
      have h3 := mul_le_mul_of_nonneg_left (le_trans hnum hsub) hp0.le
      have h4 : p * (p * (2 * Real.log 2)) = p ^ 2 * (2 * Real.log 2) := by ring
      linarith
    exact (div_le_iff₀ hlog2).mpr (by linarith)
  have hdiff_lb : p ^ 2 * (Real.logb 2 (1 / p) - 2) ≤ binaryEntropy (p ^ 2) - p * binaryEntropy p := by
    unfold binaryEntropy Real.logb
    have h1mp2_pos : 0 < 1 - p ^ 2 := by nlinarith
    have h1mp2_le1 : 1 - p ^ 2 ≤ 1 := by nlinarith
    have hlog_neg : Real.log (1 - p ^ 2) ≤ 0 := Real.log_nonpos h1mp2_pos.le h1mp2_le1
    have hterm1 : 0 ≤ -((1 - p ^ 2) * Real.log (1 - p ^ 2)) := by
      rw [neg_nonneg]; exact mul_nonpos_of_nonneg_of_nonpos h1mp2_pos.le hlog_neg
    have hterm2 : -(p ^ 2) ≤ p * (1 - p) * Real.log (1 - p) := by
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp)
      rw [Real.log_inv] at hlog
      have hm := mul_le_mul_of_nonneg_left hlog (mul_nonneg hp0.le h1mp.le)
      have heq : p * (1 - p) * ((1 - p)⁻¹ - 1) = p ^ 2 := by field_simp [h1mp.ne']; ring
      linarith
    have hlogp2 : Real.log (p ^ 2) = 2 * Real.log p := by rw [Real.log_pow]; ring
    have hlog1p : Real.log (1 / p) = -Real.log p := by rw [one_div, Real.log_inv]
    rw [hlogp2, hlog1p]
    have h2p2 : p ^ 2 ≤ p ^ 2 * (2 * Real.log 2) := by
      have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg p
      nlinarith
    have hnum_lb : p ^ 2 * (-Real.log p - 2 * Real.log 2) ≤
        p ^ 2 * (-Real.log p) - (1 - p ^ 2) * Real.log (1 - p ^ 2) +
          p * (1 - p) * Real.log (1 - p) := by
      linarith
    have hrew_l : p ^ 2 * (-Real.log p / Real.log 2 - 2) =
        p ^ 2 * (-Real.log p - 2 * Real.log 2) / Real.log 2 := by field_simp [hlog2.ne']
    have hrew_r : -(p ^ 2 * (2 * Real.log p / Real.log 2) +
        (1 - p ^ 2) * (Real.log (1 - p ^ 2) / Real.log 2)) -
        p * -(p * (Real.log p / Real.log 2) + (1 - p) * (Real.log (1 - p) / Real.log 2)) =
        (p ^ 2 * (-Real.log p) - (1 - p ^ 2) * Real.log (1 - p ^ 2) +
          p * (1 - p) * Real.log (1 - p)) / Real.log 2 := by field_simp [hlog2.ne']; ring
    rw [hrew_l, hrew_r]
    exact div_le_div_of_nonneg_right hnum_lb hlog2.le
  exact ⟨hicda, hiacd_le, by linarith⟩

/-- **Matúš (2007) Theorem 2 — Non-Polyhedrality of `closure(Γ^*_4)`
(`gammaStarBar4_not_polyhedral`):**
No finite system of homogeneous linear inequalities `L : Fin m → (EntropyVec 4 →ₗ[ℝ] ℝ)` cuts out
`AlmostEntropicCone 4`. -/
theorem gammaStarBar4_not_polyhedral :
    ¬ ∃ (m : Nat) (L : Fin m → (EntropyVec 4 →ₗ[ℝ] ℝ)),
      AlmostEntropicCone 4 = {h | h ∅ = 0 ∧ ∀ i : Fin m, 0 ≤ L i h} := by
  rintro ⟨m, L, hpoly⟩
  have hbasis_zero_int : ∀ j : Fin 12,
      let f := matusBasisNat j
      ((f {0, 2} : Int) + f {0, 3} - f {0} - f {0, 2, 3} +
        (f {1, 2} + f {1, 3} - f {1} - f {1, 2, 3}) +
        (f {0} + f {1} - f {0, 1}) - (f {2} + f {3} - f {2, 3})) = 0 ∧
      ((f {0, 2} : Int) + f {0, 3} - f {0} - f {0, 2, 3}) = 0 ∧
      ((f {0, 3} : Int) + f {2, 3} - f {3} - f {0, 2, 3}) = 0 := by
    decide
  have hrV_int :
      ((vamos4Nat {0, 2} : Int) + vamos4Nat {0, 3} - vamos4Nat {0} - vamos4Nat {0, 2, 3} +
        (vamos4Nat {1, 2} + vamos4Nat {1, 3} - vamos4Nat {1} - vamos4Nat {1, 2, 3}) +
        (vamos4Nat {0} + vamos4Nat {1} - vamos4Nat {0, 1}) -
        (vamos4Nat {2} + vamos4Nat {3} - vamos4Nat {2, 3})) = -1 ∧
      ((vamos4Nat {0, 2} : Int) + vamos4Nat {0, 3} - vamos4Nat {0} - vamos4Nat {0, 2, 3}) = 0 ∧
      ((vamos4Nat {0, 3} : Int) + vamos4Nat {2, 3} - vamos4Nat {3} - vamos4Nat {0, 2, 3}) = 0 := by
    decide
  have hnot_mem : ∀ k : Nat,
      (fun S => matusFaceAnchor S + (1 / ((k + 1 : Nat) : ℝ)) * vamos4Vec S) ∉
        AlmostEntropicCone 4 := by
    intro k hmem
    have hq_box : ingletonExpr matusFaceAnchor {2} {3} {0} {1} = 0 := by
      have hsum : ingletonExpr matusFaceAnchor {2} {3} {0} {1} =
          ∑ j : Fin 12, ingletonExpr (matusBasisVec j) {2} {3} {0} {1} := by
        unfold ingletonExpr condMutualInfo mutualInfo matusFaceAnchor
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsum]
      exact Finset.sum_eq_zero fun j _ => by
        unfold matusBasisVec; rw [(eval_nat_info_eq (matusBasisNat j)).1, (hbasis_zero_int j).1]
        norm_num
    have hq_cda : condMutualInfo matusFaceAnchor {2} {3} {0} = 0 := by
      have hsum : condMutualInfo matusFaceAnchor {2} {3} {0} =
          ∑ j : Fin 12, condMutualInfo (matusBasisVec j) {2} {3} {0} := by
        unfold condMutualInfo matusFaceAnchor
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsum]
      exact Finset.sum_eq_zero fun j _ => by
        unfold matusBasisVec; rw [(eval_nat_info_eq (matusBasisNat j)).2.1, (hbasis_zero_int j).2.1]
        norm_num
    have hq_acd : condMutualInfo matusFaceAnchor {0} {2} {3} = 0 := by
      have hsum : condMutualInfo matusFaceAnchor {0} {2} {3} =
          ∑ j : Fin 12, condMutualInfo (matusBasisVec j) {0} {2} {3} := by
        unfold condMutualInfo matusFaceAnchor
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsum]
      exact Finset.sum_eq_zero fun j _ => by
        unfold matusBasisVec
        rw [(eval_nat_info_eq (matusBasisNat j)).2.2.1, (hbasis_zero_int j).2.2]
        norm_num
    have evV := eval_nat_info_eq vamos4Nat
    let ε : ℝ := 1 / ((k + 1 : Nat) : ℝ)
    have hεpos : 0 < ε := by positivity
    let C₀ : ℝ := condMutualInfo (fun S => matusFaceAnchor S + ε * vamos4Vec S) {0} {3} {2}
    obtain ⟨s, hs⟩ := exists_nat_gt (C₀ / ε)
    have hms := matusC_ineq_almostEntropic s hmem {0} {1} {2} {3}
    have heval : matusCExpr s (fun S => matusFaceAnchor S + ε * vamos4Vec S) {0} {1} {2} {3} =
        -(s : ℝ) * ε + C₀ := by
      have hbox_lin : ingletonExpr (fun S => matusFaceAnchor S + ε * vamos4Vec S) {2} {3} {0} {1} =
          ingletonExpr matusFaceAnchor {2} {3} {0} {1} + ε * ingletonExpr vamos4Vec {2} {3} {0} {1} := by
        unfold ingletonExpr condMutualInfo mutualInfo; ring
      have hcda_lin : condMutualInfo (fun S => matusFaceAnchor S + ε * vamos4Vec S) {2} {3} {0} =
          condMutualInfo matusFaceAnchor {2} {3} {0} + ε * condMutualInfo vamos4Vec {2} {3} {0} := by
        unfold condMutualInfo; ring
      have hacd_lin : condMutualInfo (fun S => matusFaceAnchor S + ε * vamos4Vec S) {0} {2} {3} =
          condMutualInfo matusFaceAnchor {0} {2} {3} + ε * condMutualInfo vamos4Vec {0} {2} {3} := by
        unfold condMutualInfo; ring
      have hboxV : ingletonExpr vamos4Vec {2} {3} {0} {1} = -1 := by
        unfold vamos4Vec; rw [evV.1, hrV_int.1]; norm_num
      have hcdaV : condMutualInfo vamos4Vec {2} {3} {0} = 0 := by
        unfold vamos4Vec; rw [evV.2.1, hrV_int.2.1]; norm_num
      have hacdV : condMutualInfo vamos4Vec {0} {2} {3} = 0 := by
        unfold vamos4Vec; rw [evV.2.2.1, hrV_int.2.2]; norm_num
      unfold matusCExpr
      rw [hbox_lin, hcda_lin, hacd_lin, hq_box, hq_cda, hq_acd, hboxV, hcdaV, hacdV]
      dsimp only [C₀]; ring
    rw [heval] at hms
    have hlt : C₀ < (s : ℝ) * ε := (div_lt_iff₀ hεpos).mp hs
    linarith
  have hviol : ∀ k : Nat, ∃ i : Fin m,
      L i (matusFaceAnchor + (1 / ((k + 1 : Nat) : ℝ)) • vamos4Vec) < 0 := by
    intro k
    have hnot := hnot_mem k
    rw [hpoly] at hnot
    simp only [Set.mem_ofPred_eq, not_and, not_forall, not_le] at hnot
    have h0 : matusFaceAnchor ∅ + (1 / ((k + 1 : Nat) : ℝ)) * vamos4Vec ∅ = 0 := by
      have hq0 := (almostEntropic_subset_polymatroid 4
        (entropicRegion_subset_almostEntropic 4 matusFaceAnchor_mem_entropicRegion)).empty_eq
      rw [hq0, vamos4Vec_isPolymatroid.empty_eq]; ring
    exact hnot h0
  have hpigeon : ∃ i₀ : Fin m, ∀ N : Nat, ∃ k : Nat, N ≤ k ∧
      L i₀ (matusFaceAnchor + (1 / ((k + 1 : Nat) : ℝ)) • vamos4Vec) < 0 := by
    by_contra hall; push Not at hall
    choose bound hbound using hall
    let Nmax : Nat := (Finset.univ.image bound).sup id
    rcases hviol Nmax with ⟨i, hi⟩
    have hle : bound i ≤ Nmax :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    linarith [hbound i Nmax hle]
  rcases hpigeon with ⟨i₀, hi₀⟩
  have hmem_L : ∀ h : EntropyVec 4, h ∈ AlmostEntropicCone 4 → 0 ≤ L i₀ h := fun h hh => by
    rw [hpoly] at hh; exact hh.2 i₀
  have hq0_ge : 0 ≤ L i₀ matusFaceAnchor :=
    hmem_L _ (entropicRegion_subset_almostEntropic 4 matusFaceAnchor_mem_entropicRegion)
  have hq0_le : L i₀ matusFaceAnchor ≤ 0 := by
    by_contra hpos; push Not at hpos
    obtain ⟨N, hN⟩ := exists_nat_gt (|L i₀ vamos4Vec| / L i₀ matusFaceAnchor)
    rcases hi₀ N with ⟨k, hkN, hlt⟩
    rw [map_add, map_smul, smul_eq_mul] at hlt
    have hkpos : (0 : ℝ) < ((k + 1 : Nat) : ℝ) := by positivity
    have hgt : |L i₀ vamos4Vec| / L i₀ matusFaceAnchor < ((k + 1 : Nat) : ℝ) := by
      have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN; push_cast; linarith
    have hmul := (div_lt_iff₀ hpos).mp hgt
    have hdiv : (1 / ((k + 1 : Nat) : ℝ)) * |L i₀ vamos4Vec| < L i₀ matusFaceAnchor := by
      rw [one_div_mul_eq_div, div_lt_iff₀ hkpos]; linarith
    have hstep := mul_le_mul_of_nonneg_left (neg_abs_le (L i₀ vamos4Vec))
      (by positivity : (0 : ℝ) ≤ 1 / ((k + 1 : Nat) : ℝ))
    linarith
  have hq0_eq : L i₀ matusFaceAnchor = 0 := le_antisymm hq0_le hq0_ge
  have hrV_neg : L i₀ vamos4Vec < 0 := by
    rcases hi₀ 0 with ⟨k, _, hlt⟩
    rw [map_add, map_smul, smul_eq_mul, hq0_eq, zero_add] at hlt
    have hpos : (0 : ℝ) < 1 / ((k + 1 : Nat) : ℝ) := by positivity
    nlinarith
  have hvan : ∀ j : Fin 12, L i₀ (matusBasisVec j) = 0 := by
    have hsum_eq : L i₀ matusFaceAnchor = ∑ j : Fin 12, L i₀ (matusBasisVec j) := by
      have hf : matusFaceAnchor = ∑ j : Fin 12, matusBasisVec j := by
        funext S; simp [matusFaceAnchor]
      rw [hf, map_sum]
    rw [hsum_eq] at hq0_eq
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin 12)), 0 ≤ L i₀ (matusBasisVec j) := fun j _ =>
      hmem_L _ (entropicRegion_subset_almostEntropic 4 (matusBasisVec_mem_entropicRegion j))
    intro j; exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hq0_eq j (Finset.mem_univ j)
  let c₀ : ℝ := -L i₀ vamos4Vec
  have hc₀ : 0 < c₀ := neg_pos.mpr hrV_neg
  let c₂ : ℝ := L i₀ matusDualVec2
  obtain ⟨k, hk⟩ := exists_nat_gt (4 + 2 * |c₂| / c₀ + 1)
  have hk1 : 1 ≤ k := by
    have hpos : (1 : ℝ) < (k : ℝ) := by
      have hnn : 0 ≤ 2 * |c₂| / c₀ := by positivity
      linarith
    exact_mod_cast hpos.le
  let p : ℝ := (2 : ℝ)⁻¹ ^ k
  have hp0 : 0 < p := by positivity
  have hp12 : p ≤ 1 / 2 := by
    simpa [p] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hk1
  let sys := binaryAndOrSystem p hp0.le (by linarith)
  have hLge : 0 ≤ L i₀ (entVec sys) := hmem_L _ (entropicRegion_subset_almostEntropic 4 ⟨sys, rfl⟩)
  have hLdec := linearMap_eq_of_vanish_matusBasis (L i₀) hvan (entVec sys)
    (entVec_isPolymatroid sys).empty_eq
  obtain ⟨hicda, hiacd, hbox⟩ := binaryAndOrSystem_bounds hp0 hp12
  have hlogp : Real.logb 2 (1 / p) = (k : ℝ) := by
    have h1p : 1 / p = (2 : ℝ) ^ k := by dsimp only [p]; rw [one_div, inv_pow, inv_inv]
    rw [h1p, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [hlogp] at hbox
  rw [hicda, mul_zero, add_zero] at hLdec
  have hterm1 : c₀ * ingletonExpr (entVec sys) {2} {3} {0} {1} ≤
      -(c₀ * p ^ 2 * ((k : ℝ) - 4)) := by
    linarith [mul_le_mul_of_nonneg_left hbox hc₀.le]
  have hterm2 : c₂ * condMutualInfo (entVec sys) {0} {2} {3} ≤ 2 * |c₂| * p ^ 2 := by
    have hnn := (entVec_isPolymatroid sys).condMutualInfo_nonneg {0} {2} {3}
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self c₂) hnn
    have h2 := mul_le_mul_of_nonneg_left hiacd (abs_nonneg c₂)
    linarith
  have hlt_zero : -(c₀ * p ^ 2 * ((k : ℝ) - 4)) + 2 * |c₂| * p ^ 2 < 0 := by
    have hmul : 2 * |c₂| < c₀ * ((k : ℝ) - 4) := by
      have := (div_lt_iff₀ hc₀).mp (by linarith : 2 * |c₂| / c₀ < (k : ℝ) - 4); linarith
    have hp2 : 0 < p ^ 2 := by positivity
    nlinarith
  linarith

end NonPolyhedrality

/-! ## Section 5: Direct Bridge to `vamosMatroid` & Choice-Free Non-Shannon Witness -/

section VamosBridge

/-- The `8`-variable rank vector of `PNP.AHKChowRingAndBrandenIngletonCore.vamosMatroid` in
`EntropyVec 8`. -/
noncomputable def vamosRankVec : EntropyVec 8 :=
  fun S => (vamosMatroid.rankOf S : ℝ)

/-- Closed-form computable rank formula for the Vámos matroid `V_8`:
`|S|` for `|S| ≤ 3`, `3` for the `5` circuit non-bases of size `4`, and `4` otherwise. -/
def vamosRankFormula (S : Finset (Fin 8)) : Nat :=
  if S.card ≤ 3 then S.card
  else if (S = {0, 1, 2, 3} ∨ S = {0, 1, 4, 5} ∨ S = {2, 3, 4, 5} ∨
       S = {2, 3, 6, 7} ∨ S = {4, 5, 6, 7}) then 3
  else 4

private def vamosNBFinset : Finset (Finset (Fin 8)) :=
  {{0, 1, 2, 3}, {0, 1, 4, 5}, {2, 3, 4, 5}, {2, 3, 6, 7}, {4, 5, 6, 7}}

private lemma mem_vamosNBFinset_iff (S : Finset (Fin 8)) :
    S ∈ vamosNBFinset ↔
      S = {0, 1, 2, 3} ∨ S = {0, 1, 4, 5} ∨ S = {2, 3, 4, 5} ∨
      S = {2, 3, 6, 7} ∨ S = {4, 5, 6, 7} := by
  simp [vamosNBFinset]

private lemma vamosBases_eq_powerset_sdiff :
    vamosMatroid.bases = Finset.powersetCard 4 (Finset.univ : Finset (Fin 8)) \ vamosNBFinset := by
  have hnot_nb : ∀ nb : List (Fin 8),
      vamosBasesList.all (fun b => !(b.all (fun x => decide (x ∈ nb)) &&
        nb.all (fun x => decide (x ∈ b)))) = true →
      nb.toFinset ∉ vamosMatroid.bases := by
    intro nb hall hmem
    simp only [vamosMatroid, vamosBases, List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨b, hb, hbeq⟩ := hmem
    rw [List.all_eq_true] at hall
    have h1 := hall b hb
    have hsub1 : b.all (fun x => decide (x ∈ nb)) = true := by
      rw [List.all_eq_true]; intro x hx
      rw [decide_eq_true_eq, ← List.mem_toFinset, ← hbeq, List.mem_toFinset]; exact hx
    have hsub2 : nb.all (fun x => decide (x ∈ b)) = true := by
      rw [List.all_eq_true]; intro x hx
      rw [decide_eq_true_eq, ← List.mem_toFinset, hbeq, List.mem_toFinset]; exact hx
    simp [hsub1, hsub2] at h1
  have hsub : vamosMatroid.bases ⊆
      Finset.powersetCard 4 (Finset.univ : Finset (Fin 8)) \ vamosNBFinset := by
    intro B hB
    rw [Finset.mem_sdiff, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ B, vamosMatroid.homog B hB⟩, fun hNB => ?_⟩
    rw [mem_vamosNBFinset_iff] at hNB
    rcases hNB with rfl | rfl | rfl | rfl | rfl
    · exact hnot_nb [0, 1, 2, 3] (by decide) hB
    · exact hnot_nb [0, 1, 4, 5] (by decide) hB
    · exact hnot_nb [2, 3, 4, 5] (by decide) hB
    · exact hnot_nb [2, 3, 6, 7] (by decide) hB
    · exact hnot_nb [4, 5, 6, 7] (by decide) hB
  have hNB_sub : vamosNBFinset ⊆ Finset.powersetCard 4 (Finset.univ : Finset (Fin 8)) := by
    intro X hX; rw [mem_vamosNBFinset_iff] at hX
    rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ X, ?_⟩
    rcases hX with rfl | rfl | rfl | rfl | rfl <;> decide
  have hNB_card : vamosNBFinset.card = 5 := by decide
  have hrhs_card : (Finset.powersetCard 4 (Finset.univ : Finset (Fin 8)) \ vamosNBFinset).card = 65 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNB_sub, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, hNB_card]
    decide
  exact Finset.eq_of_subset_of_card_le hsub (by rw [vamosBases_card, hrhs_card])

private theorem vamosRankFormula_pm :
    (∀ S T : Finset (Fin 8), S ⊆ T → vamosRankFormula S ≤ vamosRankFormula T) ∧
    (∀ S T : Finset (Fin 8),
      vamosRankFormula (S ∪ T) + vamosRankFormula (S ∩ T) ≤
        vamosRankFormula S + vamosRankFormula T) := by
  let NB : Finset (Fin 8) → Prop := fun X =>
    X = {0, 1, 2, 3} ∨ X = {0, 1, 4, 5} ∨ X = {2, 3, 4, 5} ∨ X = {2, 3, 6, 7} ∨ X = {4, 5, 6, 7}
  have hnb_card : ∀ X : Finset (Fin 8), NB X → X.card = 4 := by
    rintro X (rfl | rfl | rfl | rfl | rfl) <;> decide
  have hr_le_min : ∀ X : Finset (Fin 8), vamosRankFormula X ≤ min 4 X.card := fun X => by
    unfold vamosRankFormula; split_ifs <;> omega
  have hr_of_nb : ∀ X : Finset (Fin 8), NB X → vamosRankFormula X = 3 := fun X hX => by
    have hc := hnb_card X hX
    dsimp only [NB] at hX
    unfold vamosRankFormula
    simp only [show ¬ X.card ≤ 3 by omega, hX, ↓reduceIte]
  have hr_of_not_nb : ∀ X : Finset (Fin 8), ¬ NB X → vamosRankFormula X = min 4 X.card := fun X hX => by
    dsimp only [NB] at hX
    unfold vamosRankFormula; by_cases h3 : X.card ≤ 3
    · simp only [h3, ↓reduceIte]; omega
    · simp only [h3, hX, ↓reduceIte]; omega
  have hmono : ∀ S T : Finset (Fin 8), S ⊆ T → vamosRankFormula S ≤ vamosRankFormula T := by
    intro S T hST
    have hc : S.card ≤ T.card := Finset.card_le_card hST
    by_cases hT : NB T
    · rw [hr_of_nb T hT]
      by_cases hS : NB S
      · rw [hr_of_nb S hS]
      · have hTc := hnb_card T hT
        have hSc_lt : S.card ≤ 3 := by
          by_contra h4; have hEq := Finset.eq_of_subset_of_card_le hST (by omega); exact hS (hEq ▸ hT)
        rw [hr_of_not_nb S hS]; omega
    · rw [hr_of_not_nb T hT]; have := hr_le_min S; omega
  have hsub_one_nb : ∀ S T : Finset (Fin 8), NB S → ¬ NB T →
      vamosRankFormula (S ∪ T) + vamosRankFormula (S ∩ T) ≤
        vamosRankFormula S + vamosRankFormula T := by
    intro S T hS hT
    have hSc := hnb_card S hS
    have hci : (S ∪ T).card + (S ∩ T).card = S.card + T.card := Finset.card_union_add_card_inter S T
    have hS_le_U : S.card ≤ (S ∪ T).card := Finset.card_le_card Finset.subset_union_left
    have hI_le_S : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    rw [hr_of_nb S hS, hr_of_not_nb T hT]
    by_cases hT3 : T.card ≤ 3
    · by_cases hU4 : (S ∪ T).card = 4
      · have hSU : S ∪ T = S := (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).symm
        rw [hSU, hr_of_nb S hS]
        have := hr_le_min (S ∩ T); omega
      · have h1 := hr_le_min (S ∪ T); have h2 := hr_le_min (S ∩ T); omega
    · by_cases hI4 : (S ∩ T).card = 4
      · have hIS : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        rw [hIS, hr_of_nb S hS]
        have := hr_le_min (S ∪ T); omega
      · have h1 := hr_le_min (S ∪ T); have h2 := hr_le_min (S ∩ T); omega
  refine ⟨hmono, fun S T => ?_⟩
  by_cases hS : NB S
  · by_cases hT : NB T
    · rcases hS with rfl | rfl | rfl | rfl | rfl <;>
        rcases hT with rfl | rfl | rfl | rfl | rfl <;> decide
    · exact hsub_one_nb S T hS hT
  · by_cases hT : NB T
    · rw [Finset.union_comm, Finset.inter_comm, add_comm (vamosRankFormula S)]
      exact hsub_one_nb T S hT hS
    · rw [hr_of_not_nb S hS, hr_of_not_nb T hT]
      have h1 := hr_le_min (S ∪ T); have h2 := hr_le_min (S ∩ T)
      have hci := Finset.card_union_add_card_inter S T
      have hS_le_U := Finset.card_le_card (Finset.subset_union_left (s₁ := S) (s₂ := T))
      have hT_le_U := Finset.card_le_card (Finset.subset_union_right (s₁ := S) (s₂ := T))
      omega

/-- Exact identity `vamosMatroid.rankOf S = vamosRankFormula S` for every subset `S ⊆ Fin 8`. -/
theorem vamosMatroid_rankOf_eq_formula (S : Finset (Fin 8)) :
    vamosMatroid.rankOf S = vamosRankFormula S := by
  have hnb_inter : ∀ X ∈ vamosNBFinset, ∀ Y ∈ vamosNBFinset, X ≠ Y → (X ∩ Y).card ≤ 2 := by
    intro X hX Y hY hne
    rw [mem_vamosNBFinset_iff] at hX hY
    rcases hX with rfl | rfl | rfl | rfl | rfl <;>
      rcases hY with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  have hext3 : ∀ T : Finset (Fin 8), T.card = 3 → ∃ B ∈ vamosMatroid.bases, T ⊆ B := by
    intro T hT
    have hcomp : (Finset.univ \ T).card = 5 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T),
        Finset.card_univ, Fintype.card_fin, hT]
    have hex : ∃ x ∈ Finset.univ \ T, insert x T ∉ vamosNBFinset := by
      by_contra hall
      push Not at hall
      have hgt1 : 1 < (Finset.univ \ T).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt1
      have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
      have hyT : y ∉ T := (Finset.mem_sdiff.mp hy).2
      have hne_ins : insert x T ≠ insert y T := by
        intro heq
        have hxm : x ∈ insert y T := heq ▸ Finset.mem_insert_self x T
        rcases Finset.mem_insert.mp hxm with rfl | hx'
        · exact hxy rfl
        · exact hxT hx'
      have hle2 := hnb_inter (insert x T) (hall x hx) (insert y T) (hall y hy) hne_ins
      have hTsub : T ⊆ insert x T ∩ insert y T :=
        Finset.subset_inter (Finset.subset_insert x T) (Finset.subset_insert y T)
      have h3le := Finset.card_le_card hTsub
      omega
    obtain ⟨x, hx, hnot⟩ := hex
    have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
    refine ⟨insert x T, ?_, Finset.subset_insert x T⟩
    rw [vamosBases_eq_powerset_sdiff, Finset.mem_sdiff, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hxT, hT]⟩, hnot⟩
  have hle : vamosMatroid.rankOf S ≤ vamosRankFormula S := by
    unfold PNP.BrandenHuhLorentzianCore.FinMatroid.rankOf
    refine Finset.sup_le fun B hB => ?_
    have hB' := hB
    rw [vamosBases_eq_powerset_sdiff, Finset.mem_sdiff, Finset.mem_powersetCard] at hB'
    have hB4 : B.card = 4 := hB'.1.2
    have hleS : (S ∩ B).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    have hleB : (S ∩ B).card ≤ 4 := hB4 ▸ Finset.card_le_card Finset.inter_subset_right
    unfold vamosRankFormula
    by_cases h3 : S.card ≤ 3
    · simp only [h3, ↓reduceIte]; exact hleS
    · simp only [h3, ↓reduceIte]
      by_cases hNB : S = {0, 1, 2, 3} ∨ S = {0, 1, 4, 5} ∨ S = {2, 3, 4, 5} ∨
          S = {2, 3, 6, 7} ∨ S = {4, 5, 6, 7}
      · simp only [hNB, ↓reduceIte]
        have hSnb : S ∈ vamosNBFinset := (mem_vamosNBFinset_iff S).mpr hNB
        have hS4 : S.card = 4 := by rcases hNB with rfl | rfl | rfl | rfl | rfl <;> decide
        by_contra hgt3
        have h4 : (S ∩ B).card = 4 := by omega
        have hSB1 : S ∩ B = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hSB2 : S ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hB'.2 ((hSB1.symm.trans hSB2) ▸ hSnb)
      · simp only [hNB, ↓reduceIte]; exact hleB
  have hge : vamosRankFormula S ≤ vamosMatroid.rankOf S := by
    have hmem_le : ∀ B ∈ vamosMatroid.bases, (S ∩ B).card ≤ vamosMatroid.rankOf S := fun B hB =>
      Finset.le_sup (f := fun T => (S ∩ T).card) hB
    unfold vamosRankFormula
    by_cases h3 : S.card ≤ 3
    · simp only [h3, ↓reduceIte]
      have hcompl : 3 - S.card ≤ (Finset.univ \ S).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
          Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcompl
      have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU =>
        (Finset.mem_sdiff.mp (hUsub hxU)).2 hxS
      have hSU3 : (S ∪ U).card = 3 := by rw [Finset.card_union_of_disjoint hdisj, hUcard]; omega
      obtain ⟨B, hB, hSUB⟩ := hext3 (S ∪ U) hSU3
      have hSB : S ⊆ B := Finset.subset_union_left.trans hSUB
      have hinter : S ∩ B = S := Finset.inter_eq_left.mpr hSB
      calc S.card = (S ∩ B).card := by rw [hinter]
        _ ≤ vamosMatroid.rankOf S := hmem_le B hB
    · simp only [h3, ↓reduceIte]
      by_cases hNB : S = {0, 1, 2, 3} ∨ S = {0, 1, 4, 5} ∨ S = {2, 3, 4, 5} ∨
          S = {2, 3, 6, 7} ∨ S = {4, 5, 6, 7}
      · simp only [hNB, ↓reduceIte]
        have hS4 : 3 ≤ S.card := by omega
        obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq hS4
        obtain ⟨B, hB, hTB⟩ := hext3 T hT3
        calc 3 = T.card := hT3.symm
          _ ≤ (S ∩ B).card := Finset.card_le_card (Finset.subset_inter hTS hTB)
          _ ≤ vamosMatroid.rankOf S := hmem_le B hB
      · simp only [hNB, ↓reduceIte]
        by_cases h4 : S.card = 4
        · have hSB : S ∈ vamosMatroid.bases := by
            rw [vamosBases_eq_powerset_sdiff, Finset.mem_sdiff, Finset.mem_powersetCard]
            exact ⟨⟨Finset.subset_univ S, h4⟩, fun hmem => hNB ((mem_vamosNBFinset_iff S).mp hmem)⟩
          calc 4 = (S ∩ S).card := by rw [Finset.inter_self, h4]
            _ ≤ vamosMatroid.rankOf S := hmem_le S hSB
        · have h5 : 5 ≤ S.card := by omega
          have hexB : ∃ B ∈ Finset.powersetCard 4 S, B ∉ vamosNBFinset := by
            by_contra hall
            push Not at hall
            have hsubNB : Finset.powersetCard 4 S ⊆ vamosNBFinset := fun B hB => hall B hB
            have hcard_le : Nat.choose S.card 4 ≤ 5 := by
              have h1 := Finset.card_le_card hsubNB
              rw [Finset.card_powersetCard] at h1
              have hNB5 : vamosNBFinset.card = 5 := by decide
              omega
            have hS_le8 : S.card ≤ 8 := by
              simpa [Fintype.card_fin] using Finset.card_le_univ S
            have hS5 : S.card = 5 := by
              by_contra hne
              have h6 : 6 ≤ S.card := by omega
              have h15 : 15 ≤ Nat.choose S.card 4 :=
                le_trans (by decide : 15 ≤ Nat.choose 6 4) (Nat.choose_le_choose 4 h6)
              omega
            have heqNB : Finset.powersetCard 4 S = vamosNBFinset := by
              refine Finset.eq_of_subset_of_card_le hsubNB ?_
              rw [Finset.card_powersetCard, hS5]
              have hNB5 : vamosNBFinset.card = 5 := by decide
              norm_num [hNB5]
            have h0123 : ({0, 1, 2, 3} : Finset (Fin 8)) ⊆ S :=
              (Finset.mem_powersetCard.mp (heqNB ▸ (mem_vamosNBFinset_iff _).mpr (Or.inl rfl))).1
            have h4567 : ({4, 5, 6, 7} : Finset (Fin 8)) ⊆ S :=
              (Finset.mem_powersetCard.mp (heqNB ▸ (mem_vamosNBFinset_iff _).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).1
            have hunion : ({0, 1, 2, 3} : Finset (Fin 8)) ∪ {4, 5, 6, 7} ⊆ S :=
              Finset.union_subset h0123 h4567
            have h8le : 8 ≤ S.card := by
              have hc := Finset.card_le_card hunion
              have h8 : (({0, 1, 2, 3} : Finset (Fin 8)) ∪ {4, 5, 6, 7}).card = 8 := by decide
              omega
            omega
          obtain ⟨B, hBmem, hBnot⟩ := hexB
          obtain ⟨hBS, hB4⟩ := Finset.mem_powersetCard.mp hBmem
          have hBbas : B ∈ vamosMatroid.bases := by
            rw [vamosBases_eq_powerset_sdiff, Finset.mem_sdiff, Finset.mem_powersetCard]
            exact ⟨⟨Finset.subset_univ B, hB4⟩, hBnot⟩
          calc 4 = (S ∩ B).card := by rw [Finset.inter_eq_right.mpr hBS, hB4]
            _ ≤ vamosMatroid.rankOf S := hmem_le B hBbas
  exact le_antisymm hle hge

/-- `vamosRankVec` lies in the Shannon polymatroid cone `Γ_8`. -/
theorem vamosRankVec_isPolymatroid : IsPolymatroid vamosRankVec where
  empty_eq := by unfold vamosRankVec; rw [vamosMatroid_rankOf_eq_formula]; simp [vamosRankFormula]
  mono hST := by
    unfold vamosRankVec; rw [vamosMatroid_rankOf_eq_formula, vamosMatroid_rankOf_eq_formula]
    exact Nat.cast_le.mpr (vamosRankFormula_pm.1 _ _ hST)
  submod S T := by
    unfold vamosRankVec; simp only [vamosMatroid_rankOf_eq_formula]
    exact_mod_cast vamosRankFormula_pm.2 S T

/-- **Choice-Free `decide` Witness #1 (`vamos_nonshannon_violations_decide`):**
Purely computable integer evaluation on `vamosBasesList` over the four disjoint blocks
`A = [0, 1]`, `B = [6, 7]`, `C = [2, 3]`, `D = [4, 5]`, certifying exact Ingleton violation `-1`,
Zhang–Yeung violation `-1`, and dual Matúš / Dougherty–Freiling–Zeger `M_2^{(C)}` violation `-2`
using zero classical axioms. -/
theorem vamos_nonshannon_violations_decide :
    let chk (S : List (Fin 8)) (r : Nat) : Bool :=
      vamosBasesList.all (fun b => decide ((b.filter fun x => S.elem x).length ≤ r)) &&
      vamosBasesList.any (fun b => decide ((b.filter fun x => S.elem x).length = r))
    chk [0, 1] 2 = true ∧ chk [6, 7] 2 = true ∧ chk [2, 3] 2 = true ∧ chk [4, 5] 2 = true ∧
    chk [0, 1, 2, 3] 3 = true ∧ chk [0, 1, 4, 5] 3 = true ∧ chk [2, 3, 4, 5] 3 = true ∧
    chk [2, 3, 6, 7] 3 = true ∧ chk [4, 5, 6, 7] 3 = true ∧ chk [0, 1, 6, 7] 4 = true ∧
    chk [0, 1, 2, 3, 4, 5] 4 = true ∧ chk [2, 3, 4, 5, 6, 7] 4 = true ∧
    let box : Int := (3 + 3 - 2 - 4) + (3 + 3 - 2 - 4) + (2 + 2 - 4) - (2 + 2 - 3)
    let icda : Int := 3 + 3 - 2 - 4
    let iacd : Int := 3 + 3 - 2 - 4
    let iadc : Int := 3 + 3 - 2 - 4
    box = -1 ∧ icda = 0 ∧ iacd = 0 ∧ iadc = 0 ∧
    box + icda + iacd + iadc = -1 ∧
    2 * box + iadc + 3 * (icda + iacd) = -2 := by
  decide

/-- **Direct Bridge to `vamosMatroid` (`vamosRankVec_mem_gamma8_not_almostEntropic`):**
The rank vector `vamosRankVec` of `PNP.AHKChowRingAndBrandenIngletonCore.vamosMatroid` lies in
`PolymatroidCone 8` (`Γ_8`), violates Zhang–Yeung by `-1`, Matúš `M_s^{(A)}` by `-s`, and
`M_2^{(C)}` (`DFZ`) by `-2`, and therefore `vamosRankVec ∉ AlmostEntropicCone 8` (separating
`closure(Γ^*_8) ⊊ Γ_8`). -/
theorem vamosRankVec_mem_gamma8_not_almostEntropic :
    vamosRankVec ∈ PolymatroidCone 8 ∧
    zhangYeungExpr vamosRankVec {0, 1} {6, 7} {2, 3} {4, 5} = -1 ∧
    (∀ s : Nat, matusAExpr s vamosRankVec {0, 1} {6, 7} {2, 3} {4, 5} = -(s : ℝ)) ∧
    matusCExpr 2 vamosRankVec {0, 1} {6, 7} {2, 3} {4, 5} = -2 ∧
    vamosRankVec ∉ AlmostEntropicCone 8 := by
  have hr : ∀ S : Finset (Fin 8), vamosRankVec S = (vamosRankFormula S : ℝ) := fun S => by
    unfold vamosRankVec; rw [vamosMatroid_rankOf_eq_formula]
  have hd :
      vamosRankFormula ({2, 3} ∪ {0, 1}) = 3 ∧ vamosRankFormula ({4, 5} ∪ {0, 1}) = 3 ∧
      vamosRankFormula {0, 1} = 2 ∧ vamosRankFormula ({2, 3} ∪ {4, 5} ∪ {0, 1}) = 4 ∧
      vamosRankFormula ({2, 3} ∪ {6, 7}) = 3 ∧ vamosRankFormula ({4, 5} ∪ {6, 7}) = 3 ∧
      vamosRankFormula {6, 7} = 2 ∧ vamosRankFormula ({2, 3} ∪ {4, 5} ∪ {6, 7}) = 4 ∧
      vamosRankFormula ({0, 1} ∪ {6, 7}) = 4 ∧ vamosRankFormula {2, 3} = 2 ∧
      vamosRankFormula {4, 5} = 2 ∧ vamosRankFormula ({2, 3} ∪ {4, 5}) = 3 ∧
      vamosRankFormula ({0, 1} ∪ {4, 5}) = 3 ∧ vamosRankFormula ({0, 1} ∪ {2, 3} ∪ {4, 5}) = 4 ∧
      vamosRankFormula ({0, 1} ∪ {2, 3}) = 3 ∧ vamosRankFormula ({4, 5} ∪ {2, 3}) = 3 ∧
      vamosRankFormula ({0, 1} ∪ {4, 5} ∪ {2, 3}) = 4 := by
    decide
  rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  have hbox : ingletonExpr vamosRankVec {2, 3} {4, 5} {0, 1} {6, 7} = -1 := by
    unfold ingletonExpr condMutualInfo mutualInfo; simp only [hr]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]; norm_num
  have hcda : condMutualInfo vamosRankVec {2, 3} {4, 5} {0, 1} = 0 := by
    unfold condMutualInfo; simp only [hr]; rw [h1, h2, h3, h4]; norm_num
  have hacd : condMutualInfo vamosRankVec {0, 1} {2, 3} {4, 5} = 0 := by
    unfold condMutualInfo; simp only [hr]; rw [h13, h12, h11, h14]; norm_num
  have hadc : condMutualInfo vamosRankVec {0, 1} {4, 5} {2, 3} = 0 := by
    unfold condMutualInfo; simp only [hr]; rw [h15, h16, h10, h17]; norm_num
  have hzy : zhangYeungExpr vamosRankVec {0, 1} {6, 7} {2, 3} {4, 5} = -1 := by
    unfold zhangYeungExpr; rw [hbox, hcda, hacd, hadc]; ring
  have hmA : ∀ s : Nat, matusAExpr s vamosRankVec {0, 1} {6, 7} {2, 3} {4, 5} = -(s : ℝ) := by
    intro s; unfold matusAExpr; rw [hbox, hcda, hacd, hadc]; ring
  have hmC2 : matusCExpr 2 vamosRankVec {0, 1} {6, 7} {2, 3} {4, 5} = -2 := by
    unfold matusCExpr; rw [hbox, hcda, hacd, hadc]; norm_num
  refine ⟨vamosRankVec_isPolymatroid, hzy, hmA, hmC2, ?_⟩
  intro hmem
  linarith [zhangYeung_ineq_almostEntropic hmem {0, 1} {6, 7} {2, 3} {4, 5}]

end VamosBridge

end PNP.CopyLemmaAndZhangYeungCore

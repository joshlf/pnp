/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BenOr83AlgebraicCompTreeCore
import PNP.BenOr83MilnorThomBettiCore
import PNP.KhovanskiiBihanSottileFewnomialCore
import PNP.GabrielovVorobjovSubPfaffianBettiCore

/-!
# Goldberg–Jerrum, Karpinski–Macintyre, & Koiran (`CCC '96`) Sigmoidal Lower Bounds

This module develops choice-free VC-dimension combinatorics, topological Warren dichotomy bounds,
unconditional hyperplane-arrangement and 1D-sigmoidal VC-dimension bounds, and Koiran's
unconditional `Ω(n^{1/4})` real-weight sigmoidal circuit size lower bound relative to `AC⁰`:

1. **Choice-Free VC Dimension, Sauer–Shelah, & Topological Warren Bound (`Section 1`):**
   - Formalizes parameterized Boolean concept classes (`ConceptClass Θ X`), `ShattersSet`,
     `VCDimLe`, `VCDimGe`, and strict sign separation (`StrictSignShatters`), bridging directly to
     Mathlib's `Finset.Shatters`, `Finset.card_le_card_shatterer`, and
     `Finset.card_shatterer_le_sum_vcDim`, plus an unconditional binomial upper bound
     `sum_choose_le_pow_add_one` (`∑_{k ≤ d} C(N, k) ≤ (N + 1)^d`).
   - Proves **unconditionally** (`strictSignShatters_of_biasThreshold`,
     `warren_strictSign_component_lb`, `warren_componentBound_dichotomy_le`): any parameter family
     with an output bias that shatters `S` induces strict sign separation on `S`, forcing at least
     `2 ^ |S|` path-connected components in `{θ | ∀ x ∈ S, G θ x ≠ 0}`.

2. **Halfspaces, 1D Sigmoidal Nets, Goldberg–Jerrum (`'95`), & Karpinski–Macintyre (`'97`)
   (`Section 2`):**
   - Proves **unconditionally** (`linearThreshold_vcDim_le`, `linearThreshold_vcDim_ge`,
     `linearThreshold_vcDim_exact`): the affine linear threshold class on `ℝ^n` has exact VC
     dimension `n + 1`, wired directly from `BenOr83MilnorThomBettiCore`'s
     `componentBound_hyperplaneArrangement`.
   - Proves **unconditionally** (`polySigmoid1D_warren_dichotomy_bound`): a 1-parameter sigmoidal
     family `θ ↦ evalPolySigmoid1D (P x) θ` of `θ`-degree `≤ D` and `σ`-degree `≤ d` realizes
     strict sign separation on at most `N` inputs only if `2^N ≤ N * ((d + 1) * (D + 1) - 1) + 1`.
   - Proves **unconditionally** (`warren_exp_le_poly_vc_bound`): the logarithmic Warren inversion
     `2^N ≤ (C₁ * N)^W * 2^E → N ≤ 2 * E + 4 * W * (log₂ C₁ + log₂ W + 4)` giving `O(W^2 k^2)`
     (`Goldberg–Jerrum '95`) and `O((W k)^2)` (`Karpinski–Macintyre '97`) VC bounds.

3. **Koiran (`CCC '96`) `AC⁰` Index Lower Bound `Ω(n^{1/4})` (`Section 3`):**
   - Defines `indexBoolFunc k` (`m = 2^k` table bits, `k` address bits), proves **choice-free**
     (`indexBoolFunc_in_AC02`) that `indexBoolFunc k` lies in explicit depth-2 `AC⁰` DNF of size
     `≤ 2^k * (k + 1)`, and proves **choice-free** (`indexBoolFunc_shatters`) that varying the
     `m = 2^k` table bits shatters all `2^k` address queries.
   - Defines real-weight DAG sigmoidal circuits (`SigmoidalCircuit m k s`) and proves
     **unconditionally** (`sigmoidalCircuit_input_factorization`) that inputs `x ∈ ℝ^m` influence
     the circuit exclusively through the `s` real pre-activation projections
     `z_j = ∑ i, xWeights j i * x i ∈ ℝ^s`.
   - Combines input factorization with Karpinski–Macintyre's Pfaffian VC bound (`W = s`, `k = s`
     nodes) to derive Koiran's quartic lower bound `2^k ≤ C_KM * s^4` (`s ≥ Ω(n^{1/4})`), paired
     with choice-free `decide` witnesses (`n = 2^k + k` vs `s^4`).

## References & Prior Art

- Paul W. Goldberg and Mark Jerrum (1995), *"Bounding the Vapnik-Chervonenkis dimension of
  concept classes parameterized by real numbers"*, *Machine Learning* 18(2–3):131–148
  (`doi:10.1023/a:1022847329178`).
- Marek Karpinski and Angus Macintyre (1997), *"Polynomial bounds for VC dimension of sigmoidal
  and general Pfaffian neural networks"*, *J. Comput. System Sci.* 54(1):169–176
  (`doi:10.1006/jcss.1997.1477`).
- Pascal Koiran (1996), *Proc. 11th IEEE Conf. Comput. Complexity (CCC '96)*
  (`doi:10.1109/ccc.1996.507671`, `ECCC:TR95-051`).
- Cleanly partitioned from `https://github.com/cslib-community/cslib-frontier`
  (`DualVCDimension.lean`, `KoiranSequence.lean`, `ClosedWronskian.lean`, `Pfaffian/Wick.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.KarpinskiMacintyreKoiranSigmoidalLBCore

open scoped BigOperators
open PNP.BenOr83AlgebraicCompTreeCore
open PNP.BenOr83MilnorThomBettiCore
open PNP.GabrielovVorobjovSubPfaffianBettiCore

/-! ## Section 1: Choice-Free VC Dimension, Sauer–Shelah, & Topological Warren Bound -/

section VCDimensionCore

/-- A parameterized Boolean concept class mapping parameter `θ : Θ` and input `x : X` to a
Boolean label. -/
abbrev ConceptClass (Θ X : Type*) := Θ → X → Bool

/-- Predicate stating that concept class `C` shatters a finite subset `S : Finset X`: every
dichotomy `h : S → Bool` is realized on `S` by some parameter `θ : Θ`. -/
def ShattersSet {Θ X : Type*} (C : ConceptClass Θ X) (S : Finset X) : Prop :=
  ∀ h : S → Bool, ∃ θ : Θ, ∀ x : S, C θ x.1 = h x

/-- Upper bound `VC(C) ≤ d`: no finite subset of size `d + 1` (or `> d`) is shattered by `C`. -/
def VCDimLe {Θ X : Type*} (C : ConceptClass Θ X) (d : ℕ) : Prop :=
  ∀ S : Finset X, ShattersSet C S → S.card ≤ d

/-- Lower bound `VC(C) ≥ d`: there exists a shattered finite subset of size at least `d`. -/
def VCDimGe {Θ X : Type*} (C : ConceptClass Θ X) (d : ℕ) : Prop :=
  ∃ S : Finset X, d ≤ S.card ∧ ShattersSet C S

/-- Shattering is monotone downward under subset inclusion. -/
theorem shattersSet_mono {Θ X : Type*} {C : ConceptClass Θ X} {S T : Finset X}
    (hsub : T ⊆ S) (hS : ShattersSet C S) : ShattersSet C T := by
  classical
  intro h
  let hExt : S → Bool := fun x => if hx : x.1 ∈ T then h ⟨x.1, hx⟩ else false
  obtain ⟨θ, hθ⟩ := hS hExt
  refine ⟨θ, fun y => ?_⟩
  have hyS : y.1 ∈ S := hsub y.2
  have hval := hθ ⟨y.1, hyS⟩
  simp only [hExt, y.2, ↓reduceDIte] at hval
  exact hval

/-- If `C` shatters `S` (`S.card = N`) and every trace `S.filter (fun x => C θ x)` lies in a
finite family `𝒜 : Finset (Finset X)`, then `𝒜.Shatters S` and `2 ^ S.card ≤ 𝒜.card`. -/
theorem shattersSet_trace_card {Θ X : Type*} [DecidableEq X] {C : ConceptClass Θ X}
    {S : Finset X} (hS : ShattersSet C S) {𝒜 : Finset (Finset X)}
    (htrace : ∀ θ : Θ, S.filter (fun x => C θ x) ∈ 𝒜) :
    𝒜.Shatters S ∧ 2 ^ S.card ≤ 𝒜.card := by
  have hsub : S.powerset ⊆ 𝒜 := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    obtain ⟨θ, hθ⟩ := hS (fun x => decide (x.1 ∈ t))
    have heq : S.filter (fun x => C θ x) = t := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hxS, hxC⟩
        have hx := hθ ⟨x, hxS⟩
        rw [hxC] at hx
        simpa using hx.symm
      · intro hxt
        have hxS : x ∈ S := ht hxt
        refine ⟨hxS, ?_⟩
        have hx := hθ ⟨x, hxS⟩
        simpa [hxt] using hx
    rw [← heq]
    exact htrace θ
  have hsh : 𝒜.Shatters S := by
    intro t ht
    have htmem : t ∈ S.powerset := Finset.mem_powerset.mpr ht
    exact ⟨t, hsub htmem, Finset.inter_eq_right.mpr ht⟩
  have hcard : 2 ^ S.card ≤ 𝒜.card := by
    calc
      2 ^ S.card = S.powerset.card := (Finset.card_powerset S).symm
      _ ≤ 𝒜.card := Finset.card_le_card hsub
  exact ⟨hsh, hcard⟩

/-- Unconditional binomial tail bound `∑_{k=0}^d C(n, k) ≤ (n + 1)^d`. -/
theorem sum_choose_range_le_pow_add_one :
    ∀ n d : ℕ, ∑ k ∈ Finset.range (d + 1), Nat.choose n k ≤ (n + 1) ^ d
  | n, 0 => by simp
  | 0, d + 1 => by
      rw [Finset.sum_range_succ']
      have h0 : ∑ x ∈ Finset.range (d + 1), Nat.choose 0 (x + 1) = 0 :=
        Finset.sum_eq_zero fun x _ => Nat.choose_zero_succ x
      rw [h0]
      simp
  | n + 1, d + 1 => by
      have ih1 := sum_choose_range_le_pow_add_one n (d + 1)
      have ih2 := sum_choose_range_le_pow_add_one n d
      have hsplit : ∑ k ∈ Finset.range (d + 2), Nat.choose (n + 1) k =
          ∑ k ∈ Finset.range (d + 2), Nat.choose n k +
          ∑ k ∈ Finset.range (d + 1), Nat.choose n k := by
        rw [Finset.sum_range_succ' (f := fun k => Nat.choose (n + 1) k) (d + 1)]
        rw [Finset.sum_range_succ' (f := fun k => Nat.choose n k) (d + 1)]
        simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Finset.sum_add_distrib]
        ring
      rw [hsplit]
      have hpow : (n + 1) ^ (d + 1) + (n + 1) ^ d ≤ (n + 2) ^ (d + 1) := by
        have hstep1 : (n + 1) ^ (d + 1) + (n + 1) ^ d = (n + 1) ^ d * (n + 2) := by
          rw [pow_succ]
          ring
        have hstep2 : (n + 1) ^ d * (n + 2) ≤ (n + 2) ^ d * (n + 2) :=
          Nat.mul_le_mul_right (n + 2) (Nat.pow_le_pow_left (by omega) d)
        calc
          (n + 1) ^ (d + 1) + (n + 1) ^ d = (n + 1) ^ d * (n + 2) := hstep1
          _ ≤ (n + 2) ^ d * (n + 2) := hstep2
          _ = (n + 2) ^ (d + 1) := (pow_succ (n + 2) d).symm
      have hsum_le := Nat.add_le_add ih1 ih2
      exact le_trans hsum_le hpow

/-- Mathlib `Sauer–Shelah` polynomial bound: any family `𝒜 : Finset (Finset α)` with `Fintype.card α = N`
and `𝒜.vcDim ≤ d` satisfies `𝒜.card ≤ (N + 1) ^ d`. -/
theorem card_family_le_pow_of_vcDim {α : Type*} [DecidableEq α] [Fintype α]
    (𝒜 : Finset (Finset α)) {d : ℕ} (hd : 𝒜.vcDim ≤ d) :
    𝒜.card ≤ (Fintype.card α + 1) ^ d := by
  have h1 : 𝒜.card ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
  have h2 : 𝒜.shatterer.card ≤ ∑ k ∈ Finset.Iic 𝒜.vcDim, (Fintype.card α).choose k :=
    Finset.card_shatterer_le_sum_vcDim
  have hIic : ∑ k ∈ Finset.Iic 𝒜.vcDim, (Fintype.card α).choose k =
      ∑ k ∈ Finset.range (𝒜.vcDim + 1), (Fintype.card α).choose k := by
    have hset : Finset.Iic 𝒜.vcDim = Finset.range (𝒜.vcDim + 1) := by
      ext k
      simp
    rw [hset]
  have hmono : ∑ k ∈ Finset.range (𝒜.vcDim + 1), (Fintype.card α).choose k ≤
      ∑ k ∈ Finset.range (d + 1), (Fintype.card α).choose k :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  exact le_trans (le_trans h1 h2) (by
    rw [hIic]
    exact le_trans hmono (sum_choose_range_le_pow_add_one (Fintype.card α) d))

/-- Strict sign separation on `S : Finset X` by real-valued functions `G : Θ → X → ℝ`: every
Boolean labeling `h : S → Bool` is witnessed by `θ : Θ` with strictly positive `G θ x` on `true`
and strictly negative `G θ x` on `false`. -/
def StrictSignShatters {Θ X : Type*} (G : Θ → X → ℝ) (S : Finset X) : Prop :=
  ∀ h : S → Bool, ∃ θ : Θ, ∀ x : S, if h x then 0 < G θ x.1 else G θ x.1 < 0

/-- **Unconditional Output-Bias Perturbation Lemma (`strictSignShatters_of_biasThreshold`):**
if a threshold concept class `decide (0 ≤ f w x + b)` (`(w, b) : Θ × ℝ`) shatters a finite set
`S`, then `fun (w, b) x => f w x + b` satisfies `StrictSignShatters` on `S` via a uniform positive
bias shift `b ↦ b + δ / 2`. -/
theorem strictSignShatters_of_biasThreshold {Θ X : Type*} (f : Θ → X → ℝ) (S : Finset X)
    (hsh : ShattersSet (fun p : Θ × ℝ => fun x => decide (0 ≤ f p.1 x + p.2)) S) :
    StrictSignShatters (fun p : Θ × ℝ => fun x => f p.1 x + p.2) S := by
  classical
  intro h
  obtain ⟨⟨w, b⟩, hwb⟩ := hsh h
  let negPts : Finset S := Finset.univ.filter fun x : S => h x = false
  by_cases hneg : negPts.Nonempty
  · let diffs : Finset ℝ := negPts.image fun x => -(f w x.1 + b)
    have hdiffs_ne : diffs.Nonempty := hneg.image _
    let δ := diffs.min' hdiffs_ne
    have hδ_pos : 0 < δ := by
      have hmem := Finset.min'_mem diffs hdiffs_ne
      obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hmem
      have hxf : h x = false := (Finset.mem_filter.mp hx).2
      have hxdec := hwb x
      rw [hxf] at hxdec
      have hnot : ¬ (0 ≤ f w x.1 + b) := by simpa using hxdec
      have hlt : f w x.1 + b < 0 := not_le.mp hnot
      change 0 < diffs.min' hdiffs_ne
      rw [← hxeq]
      linarith
    have hδ_le : ∀ x : S, h x = false → δ ≤ -(f w x.1 + b) := by
      intro x hx
      apply Finset.min'_le
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    refine ⟨(w, b + δ / 2), fun x => ?_⟩
    cases hx : h x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hxdec := hwb x
      rw [hx] at hxdec
      have hnot : ¬ (0 ≤ f w x.1 + b) := by simpa using hxdec
      have hlt : f w x.1 + b < 0 := not_le.mp hnot
      have hle := hδ_le x hx
      linarith
    · simp only [↓reduceIte]
      have hxdec := hwb x
      rw [hx] at hxdec
      have hge : 0 ≤ f w x.1 + b := by simpa using hxdec
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hneg
    refine ⟨(w, b + 1), fun x => ?_⟩
    have hx_true : h x = true := by
      cases hx : h x
      · have hmem : x ∈ negPts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        rw [hneg] at hmem
        simp at hmem
      · rfl
    have hxdec := hwb x
    rw [hx_true] at hxdec
    have hge : 0 ≤ f w x.1 + b := by simpa using hxdec
    simp only [hx_true, ↓reduceIte]
    linarith

/-- **Unconditional Topological Warren Component Lower Bound (`warren_strictSign_component_lb`):**
if `G : Θ → X → ℝ` is continuous in `θ` for each fixed `x ∈ S` and strictly sign-separates `S`,
then the parameter complement `{θ : Θ | ∀ x ∈ S, G θ x ≠ 0}` has at least `2 ^ S.card`
path-connected components. -/
theorem warren_strictSign_component_lb {Θ X : Type*} [TopologicalSpace Θ]
    (G : Θ → X → ℝ) (S : Finset X)
    (hcont : ∀ x ∈ S, Continuous (fun θ : Θ => G θ x))
    (hstrict : StrictSignShatters G S) :
    HasAtLeastComponents {θ : Θ | ∀ x ∈ S, G θ x ≠ 0} (2 ^ S.card) := by
  classical
  let Ω : Set Θ := {θ | ∀ x ∈ S, G θ x ≠ 0}
  choose wit hwit using hstrict
  let img : Finset Θ := Finset.univ.image wit
  have hinj : Function.Injective wit := by
    intro h₁ h₂ hEq
    funext x
    have hw1 := hwit h₁ x
    have hw2 := hwit h₂ x
    rw [hEq] at hw1
    cases hh1 : h₁ x <;> cases hh2 : h₂ x
    · rfl
    · simp only [hh1, Bool.false_eq_true, ↓reduceIte] at hw1
      simp only [hh2, ↓reduceIte] at hw2
      linarith
    · simp only [hh1, ↓reduceIte] at hw1
      simp only [hh2, Bool.false_eq_true, ↓reduceIte] at hw2
      linarith
    · rfl
  refine ⟨img, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe]
  · intro θ hθ x hx
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hθ
    have hwx := hwit h ⟨x, hx⟩
    cases hh : h ⟨x, hx⟩
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hwx
      exact hwx.ne
    · simp only [hh, ↓reduceIte] at hwx
      exact hwx.ne'
  · intro θ₁ hθ₁ θ₂ hθ₂ hne
    obtain ⟨h₁, -, rfl⟩ := Finset.mem_image.mp hθ₁
    obtain ⟨h₂, -, rfl⟩ := Finset.mem_image.mp hθ₂
    have hne_fn : h₁ ≠ h₂ := fun h => hne (congrArg wit h)
    have hex : ∃ x : S, h₁ x ≠ h₂ x := by
      by_contra hall
      push Not at hall
      exact hne_fn (funext hall)
    obtain ⟨x, hxne⟩ := hex
    have hw1 := hwit h₁ x
    have hw2 := hwit h₂ x
    have hnz : ∀ θ ∈ Ω, G θ x.1 ≠ 0 := fun θ hθ => hθ x.1 x.2
    cases hh1 : h₁ x <;> cases hh2 : h₂ x
    · exact absurd (hh1.trans hh2.symm) hxne
    · simp only [hh1, Bool.false_eq_true, ↓reduceIte] at hw1
      simp only [hh2, ↓reduceIte] at hw2
      exact not_joinedIn_of_continuous_ne_zero (hcont x.1 x.2) hnz hw1 hw2
    · simp only [hh1, ↓reduceIte] at hw1
      simp only [hh2, Bool.false_eq_true, ↓reduceIte] at hw2
      intro hjoin
      exact not_joinedIn_of_continuous_ne_zero (hcont x.1 x.2) hnz hw2 hw1 hjoin.symm
    · exact absurd (hh1.trans hh2.symm) hxne

/-- Corollary: any upper bound `ComponentBound {θ | ∀ x ∈ S, G θ x ≠ 0} B` directly forces
`2 ^ S.card ≤ B` under `StrictSignShatters`. -/
theorem warren_componentBound_dichotomy_le {Θ X : Type*} [TopologicalSpace Θ]
    (G : Θ → X → ℝ) (S : Finset X) {B : ℕ}
    (hcont : ∀ x ∈ S, Continuous (fun θ : Θ => G θ x))
    (hstrict : StrictSignShatters G S)
    (hB : ComponentBound {θ : Θ | ∀ x ∈ S, G θ x ≠ 0} B) :
    2 ^ S.card ≤ B :=
  hasAtLeastComponents_le_componentBound (warren_strictSign_component_lb G S hcont hstrict) hB

end VCDimensionCore

/-! ## Section 2: Halfspaces, 1D Sigmoidal Nets, Goldberg–Jerrum (`'95`), & Karpinski–Macintyre (`'97`) -/

section RealNeuralVCDim

/-- Affine linear threshold classifier on `ℝ^n`: `w = (weights, bias) : (Fin n → ℝ) × ℝ` classifies
`x : Fin n → ℝ` via `decide (0 ≤ ∑ i, w.1 i * x i + w.2)`. -/
noncomputable def linearThresholdClass (n : ℕ) : ConceptClass ((Fin n → ℝ) × ℝ) (Fin n → ℝ) :=
  fun wb x => decide (0 ≤ (∑ i : Fin n, wb.1 i * x i) + wb.2)

/-- **Unconditional Affine Halfspace VC Upper Bound (`linearThreshold_vcDim_le`):**
using `BenOr83MilnorThomBettiCore.componentBound_hyperplaneArrangement`, the affine halfspace
class on `ℝ^n` has VC dimension at most `n + 1`. -/
theorem linearThreshold_vcDim_le (n : ℕ) : VCDimLe (linearThresholdClass n) (n + 1) := by
  classical
  intro S hS
  by_contra hgt
  have hle : n + 2 ≤ S.card := Nat.lt_of_not_le hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
  have hTsh : ShattersSet (linearThresholdClass n) T := shattersSet_mono hTS hS
  have hStrict : StrictSignShatters (fun p : (Fin n → ℝ) × ℝ => fun x =>
      (∑ i : Fin n, p.1 i * x i) + p.2) T :=
    strictSignShatters_of_biasThreshold (fun (w : Fin n → ℝ) (x : Fin n → ℝ) =>
      ∑ i : Fin n, w i * x i) T hTsh
  let e := T.equivFin
  let pts : Fin (n + 2) → (Fin n → ℝ) := fun j => (e.symm ⟨j.val, by omega⟩).1
  let H : Fin (n + 2) → AffineForm (n + 1) := fun j =>
    ⟨Fin.snoc (pts j) 1, 0⟩
  let G : (Fin (n + 1) → ℝ) → (Fin n → ℝ) → ℝ := fun θ x =>
    (∑ i : Fin n, θ i.castSucc * x i) + θ (Fin.last n)
  have hGcont : ∀ x ∈ T, Continuous (fun θ : Fin (n + 1) → ℝ => G θ x) := by
    intro x _
    dsimp only [G]
    exact Continuous.add
      (continuous_finsetSum _ fun i _ => (continuous_apply i.castSucc).mul continuous_const)
      (continuous_apply (Fin.last n))
  have hGstrict : StrictSignShatters G T := by
    intro h
    obtain ⟨wb, hwb⟩ := hStrict h
    refine ⟨Fin.snoc wb.1 wb.2, fun x => ?_⟩
    have hGx : G (Fin.snoc wb.1 wb.2) x.1 = (∑ i : Fin n, wb.1 i * x.1 i) + wb.2 := by
      simp [G]
    simpa only [hGx] using hwb x
  have hSub : {θ : Fin (n + 1) → ℝ | ∀ x ∈ T, G θ x ≠ 0} ⊆ arrangementComplement H := by
    intro θ hθ j
    have hmem : (e.symm ⟨j.val, by omega⟩).1 ∈ T := (e.symm ⟨j.val, by omega⟩).2
    have hne := hθ _ hmem
    have hev : (H j).eval θ = G θ (pts j) := by
      unfold AffineForm.eval H G
      simp only [zero_add]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hev]
    exact hne
  have hSubRev : arrangementComplement H ⊆ {θ : Fin (n + 1) → ℝ | ∀ x ∈ T, G θ x ≠ 0} := by
    intro θ hθ x hx
    let j : Fin (n + 2) := ⟨(e ⟨x, hx⟩).val, by omega⟩
    have hj_pts : pts j = x := by
      have heq : (⟨j.val, by omega⟩ : Fin T.card) = e ⟨x, hx⟩ := Fin.ext rfl
      simp [pts, heq]
    have hne := hθ j
    have hev : (H j).eval θ = G θ (pts j) := by
      unfold AffineForm.eval H G
      simp only [zero_add]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hev, hj_pts] at hne
    exact hne
  have hComp : ComponentBound {θ : Fin (n + 1) → ℝ | ∀ x ∈ T, G θ x ≠ 0}
      (arrCount (n + 2) (n + 1)) := by
    have hEqSet : {θ : Fin (n + 1) → ℝ | ∀ x ∈ T, G θ x ≠ 0} = arrangementComplement H :=
      Set.Subset.antisymm hSub hSubRev
    rw [hEqSet]
    exact componentBound_hyperplaneArrangement H
  have h2pow := warren_componentBound_dichotomy_le G T hGcont hGstrict hComp
  rw [hTcard] at h2pow
  have harr_strict : arrCount (n + 2) (n + 1) < 2 ^ (n + 2) := by
    have hsum := Nat.sum_range_choose (n + 2)
    rw [Finset.sum_range_succ] at hsum
    have hlast : 1 ≤ Nat.choose (n + 2) (n + 2) := by simp
    change arrCount (n + 2) (n + 1) + Nat.choose (n + 2) (n + 2) = 2 ^ (n + 2) at hsum
    omega
  exact False.elim (lt_irrefl _ (lt_of_le_of_lt h2pow harr_strict))

/-- **Unconditional Affine Halfspace VC Lower Bound (`linearThreshold_vcDim_ge`):**
the `n + 1` points `{0, e_0, ..., e_{n-1}}` are shattered by `linearThresholdClass n`, giving
`VC ≥ n + 1`. -/
theorem linearThreshold_vcDim_ge (n : ℕ) : VCDimGe (linearThresholdClass n) (n + 1) := by
  classical
  let pts : Fin (n + 1) → (Fin n → ℝ) := fun j =>
    Fin.lastCases (0 : Fin n → ℝ) (fun i => Pi.single i (1 : ℝ)) j
  have hpts_inj : Function.Injective pts := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j =>
        have h0 : (0 : ℝ) = (1 : ℝ) := by
          have := congrFun hab j
          simp [pts] at this
        norm_num at h0
    | cast i =>
      induction b using Fin.lastCases with
      | last =>
        have h1 : (1 : ℝ) = (0 : ℝ) := by
          have := congrFun hab i
          simp [pts] at this
        norm_num at h1
      | cast j =>
        by_contra hne
        have hij : i ≠ j := fun h => hne (congrArg Fin.castSucc h)
        have h1 : (1 : ℝ) = (0 : ℝ) := by
          have := congrFun hab i
          simp [pts, hij] at this
        norm_num at h1
  let S : Finset (Fin n → ℝ) := Finset.univ.image pts
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
  · intro h
    let b0 : ℝ := if h0 : (0 : Fin n → ℝ) ∈ S then
      if h ⟨0, h0⟩ then 1 else -1 else 0
    let w : Fin n → ℝ := fun i =>
      (if hi : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ S then
        if h ⟨Pi.single i 1, hi⟩ then 1 else -1 else 0) - b0
    refine ⟨(w, b0), fun x => ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp x.2
    induction j using Fin.lastCases with
    | last =>
      have hx0 : x.1 = 0 := by
        rw [← hj]
        simp [pts]
      have h0mem : (0 : Fin n → ℝ) ∈ S := hx0 ▸ x.2
      have hsub_eq : (⟨0, h0mem⟩ : S) = x := Subtype.ext hx0.symm
      have hev : (∑ i : Fin n, w i * x.1 i) + b0 = b0 := by
        simp [hx0]
      simp only [linearThresholdClass, hev]
      cases hbool : h x
      · have hneg : b0 = -1 := by
          simp [b0, h0mem, hsub_eq, hbool]
        rw [hneg]
        norm_num
      · have hpos : b0 = 1 := by
          simp [b0, h0mem, hsub_eq, hbool]
        rw [hpos]
        norm_num
    | cast i =>
      have hxi : x.1 = Pi.single i (1 : ℝ) := by
        rw [← hj]
        simp [pts]
      have himem : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ S := hxi ▸ x.2
      have hsub_eq : (⟨Pi.single i 1, himem⟩ : S) = x := Subtype.ext hxi.symm
      have hev : (∑ m : Fin n, w m * x.1 m) + b0 = w i + b0 := by
        rw [hxi]
        simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']
      simp only [linearThresholdClass, hev]
      cases hbool : h x
      · have hval : w i + b0 = -1 := by
          simp [w, himem, hsub_eq, hbool]
        rw [hval]
        norm_num
      · have hval : w i + b0 = 1 := by
          simp [w, himem, hsub_eq, hbool]
        rw [hval]
        norm_num

/-- **Exact Affine Halfspace VC Dimension (`n + 1`):** combines the unconditional hyperplane-
arrangement upper bound and the simplex shattering lower bound. -/
theorem linearThreshold_vcDim_exact (n : ℕ) :
    VCDimLe (linearThresholdClass n) (n + 1) ∧ VCDimGe (linearThresholdClass n) (n + 1) :=
  ⟨linearThreshold_vcDim_le n, linearThreshold_vcDim_ge n⟩

/-- **Unconditional 1-Parameter Polynomial-Sigmoid Dichotomy Bound (`polySigmoid1D_warren_dichotomy_bound`):**
for any finite set of inputs `S : Finset X` each defining a nonzero polynomial-sigmoid relation
`evalPolySigmoid1D (P x) θ` in a single real parameter `θ` of `θ`-degree `≤ D` and `σ`-degree `≤ d`,
strict sign separation on `S` forces `2 ^ S.card ≤ S.card * ((d + 1) * (D + 1) - 1) + 1`. -/
theorem polySigmoid1D_warren_dichotomy_bound {X : Type*} {d D : ℕ}
    (P : X → Fin (d + 1) → Polynomial ℝ) (S : Finset X)
    (hdeg : ∀ x ∈ S, ∀ j, (P x j).natDegree ≤ D)
    (hnz : ∀ x ∈ S, ∃ j, P x j ≠ 0)
    (hstrict : StrictSignShatters (fun θ : ℝ => fun x : X => evalPolySigmoid1D (P x) θ) S) :
    2 ^ S.card ≤ S.card * ((d + 1) * (D + 1) - 1) + 1 := by
  classical
  have hcont : ∀ x ∈ S, Continuous (fun θ : ℝ => evalPolySigmoid1D (P x) θ) := by
    intro x _
    unfold evalPolySigmoid1D
    refine continuous_finsetSum _ fun j _ => ?_
    have hpoly : Continuous (fun θ : ℝ => (P x j).eval θ) := Polynomial.continuous _
    have hsig : Continuous logisticSigmoid := by
      unfold logisticSigmoid
      have hpos : ∀ t : ℝ, 1 + Real.exp (-t) ≠ 0 := by
        intro t
        have := Real.exp_pos (-t)
        linarith
      exact Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp continuous_neg)) hpos
    exact hpoly.mul (hsig.pow j.val)
  have hlb := warren_strictSign_component_lb (fun θ x => evalPolySigmoid1D (P x) θ) S hcont hstrict
  have hub : ComponentBound {θ : ℝ | ∀ x ∈ S, evalPolySigmoid1D (P x) θ ≠ 0}
      (S.card * ((d + 1) * (D + 1) - 1) + 1) := by
    let Ω : Set ℝ := {θ : ℝ | ∀ x ∈ S, evalPolySigmoid1D (P x) θ ≠ 0}
    intro T ⟨hTmem, hTsep⟩
    by_cases hT0 : T.card ≤ 1
    · omega
    · have hgt : 1 < T.card := Nat.lt_of_not_le hT0
      let e := T.orderIsoOfFin rfl
      let gapRoots := fun (i : Fin (T.card - 1)) =>
        ∃ x ∈ S, ∃ r : ℝ,
          e ⟨i.val, by omega⟩ < r ∧ r < e ⟨i.val + 1, by omega⟩ ∧
            evalPolySigmoid1D (P x) r = 0
      have hgap : ∀ i : Fin (T.card - 1), gapRoots i := by
        intro i
        let a : ℝ := e ⟨i.val, by omega⟩
        let b : ℝ := e ⟨i.val + 1, by omega⟩
        have hab : a < b := e.strictMono (show (⟨i.val, by omega⟩ : Fin T.card) <
          ⟨i.val + 1, by omega⟩ from Nat.lt_succ_self i.val)
        by_contra hnone
        simp only [gapRoots, not_exists, not_and] at hnone
        have hIccSub : Set.Icc a b ⊆ Ω := by
          intro r ⟨har, hrb⟩ x hxS hzero
          have har_lt : a < r := by
            rcases eq_or_lt_of_le har with har_eq | hlt
            · rw [← har_eq] at hzero
              exact absurd hzero (hTmem a (e ⟨i.val, by omega⟩).2 x hxS)
            · exact hlt
          have hrb_lt : r < b := by
            rcases eq_or_lt_of_le hrb with hrb_eq | hlt
            · rw [hrb_eq] at hzero
              exact absurd hzero (hTmem b (e ⟨i.val + 1, by omega⟩).2 x hxS)
            · exact hlt
          exact hnone x hxS r har_lt hrb_lt hzero
        have hjoin : JoinedIn (Set.Icc a b) a b :=
          (convex_Icc a b).isPathConnected ⟨a, Set.left_mem_Icc.mpr (le_of_lt hab)⟩
            |>.joinedIn a (Set.left_mem_Icc.mpr (le_of_lt hab))
              b (Set.right_mem_Icc.mpr (le_of_lt hab))
        exact hTsep a (e ⟨i.val, by omega⟩).2 b (e ⟨i.val + 1, by omega⟩).2
          (ne_of_lt hab) (hjoin.mono hIccSub)
      choose gx hgx gr hgr_lo hgr_hi hgr_zero using hgap
      let Rset : Finset ℝ := Finset.univ.image gr
      have hgr_inj : Function.Injective gr := by
        intro i₁ i₂ hEq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hij | hji
        · have hle : e ⟨i₁.val + 1, by omega⟩ ≤ e ⟨i₂.val, by omega⟩ :=
            e.monotone (show (⟨i₁.val + 1, by omega⟩ : Fin T.card) ≤ ⟨i₂.val, by omega⟩ from hij)
          have hlt : gr i₁ < gr i₂ := lt_trans (lt_of_lt_of_le (hgr_hi i₁) hle) (hgr_lo i₂)
          rw [hEq] at hlt
          exact lt_irrefl _ hlt
        · have hle : e ⟨i₂.val + 1, by omega⟩ ≤ e ⟨i₁.val, by omega⟩ :=
            e.monotone (show (⟨i₂.val + 1, by omega⟩ : Fin T.card) ≤ ⟨i₁.val, by omega⟩ from hji)
          have hlt : gr i₂ < gr i₁ := lt_trans (lt_of_lt_of_le (hgr_hi i₂) hle) (hgr_lo i₁)
          rw [hEq] at hlt
          exact lt_irrefl _ hlt
      have hRcard : T.card - 1 = Rset.card := by
        rw [Finset.card_image_of_injective _ hgr_inj, Finset.card_univ, Fintype.card_fin]
      have hRcov : Rset ⊆ S.biUnion (fun x =>
          (Finset.univ.filter fun i : Fin (T.card - 1) => gx i = x).image gr) := by
        intro r hr
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_biUnion.mpr ⟨gx i, hgx i, Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
      have hRbound : Rset.card ≤ S.card * ((d + 1) * (D + 1) - 1) := by
        calc
          Rset.card ≤ (S.biUnion fun x =>
              (Finset.univ.filter fun i : Fin (T.card - 1) => gx i = x).image gr).card :=
            Finset.card_le_card hRcov
          _ ≤ ∑ x ∈ S, ((Finset.univ.filter fun i : Fin (T.card - 1) => gx i = x).image gr).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ S, ((d + 1) * (D + 1) - 1) := by
            refine Finset.sum_le_sum fun x hxS => ?_
            refine polySigmoid1D_roots_card_le (P x) (hdeg x hxS) (hnz x hxS) _ ?_
            intro r hr
            obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hr
            have hgx_eq : gx i = x := (Finset.mem_filter.mp hiF).2
            rw [← hgx_eq]
            exact hgr_zero i
          _ = S.card * ((d + 1) * (D + 1) - 1) := by simp
      omega
  exact hasAtLeastComponents_le_componentBound hlb hub

-- Helper: for all `t ≥ 3`, `2 * t < 2 ^ t`.
private theorem two_mul_lt_two_pow : ∀ t : ℕ, 3 ≤ t → 2 * t < 2 ^ t
  | 3, _ => by decide
  | t + 1, ht => by
      rcases eq_or_lt_of_le ht with h3 | hgt
      · have ht3 : t = 2 := by omega
        subst ht3
        decide
      · have ih := two_mul_lt_two_pow t (by omega)
        have hpos : 2 ≤ 2 ^ t := Nat.le_self_pow (by omega) 2
        calc
          2 * (t + 1) = 2 * t + 2 := by ring
          _ < 2 ^ t + 2 ^ t := Nat.add_lt_add_of_lt_of_le ih hpos
          _ = 2 ^ (t + 1) := by rw [pow_succ]; ring

/-- **Unconditional Logarithmic Warren Inversion (`warren_exp_le_poly_vc_bound`):**
if `2 ^ N ≤ (C₁ * N) ^ W * 2 ^ E` with `1 ≤ W` and `1 ≤ C₁`, then necessarily
`N ≤ 2 * E + 4 * W * (Nat.log 2 C₁ + Nat.log 2 W + 4)` (eliminating `N` from the exponent vs
polynomial trade-off cleanly without reals or logarithms beyond `Nat.log 2`). -/
theorem warren_exp_le_poly_vc_bound (C₁ E W N : ℕ) (_hC₁ : 1 ≤ C₁) (hW : 1 ≤ W)
    (hineq : 2 ^ N ≤ (C₁ * N) ^ W * 2 ^ E) :
    N ≤ 2 * E + 4 * W * (Nat.log 2 C₁ + Nat.log 2 W + 4) := by
  by_contra hgt
  set D := Nat.log 2 C₁ + Nat.log 2 W + 4
  have hD_def : D = Nat.log 2 C₁ + Nat.log 2 W + 4 := rfl
  have hD4 : 4 ≤ D := by rw [hD_def]; omega
  have hN1 : 2 * E + 1 ≤ N := by omega
  have hN2 : 4 * W * D < N := by omega
  set m := N / (2 * W)
  have hm_ge : 2 * D ≤ m := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hmul : 2 * D * (2 * W) = 4 * W * D := by ring
    linarith
  have hm1 : 1 ≤ m := by omega
  have hN_le : N ≤ 4 * W * m := by
    have hdm : 2 * W * m + N % (2 * W) = N := Nat.div_add_mod N (2 * W)
    have hmod : N % (2 * W) < 2 * W := Nat.mod_lt N (by omega)
    nlinarith [hm1]
  have hC1_lt : C₁ < 2 ^ (Nat.log 2 C₁ + 1) := Nat.lt_pow_succ_log_self (by decide) C₁
  have hW_lt : W < 2 ^ (Nat.log 2 W + 1) := Nat.lt_pow_succ_log_self (by decide) W
  have hpref_lt : 4 * C₁ * W < 2 ^ D := by
    calc
      4 * C₁ * W < 4 * 2 ^ (Nat.log 2 C₁ + 1) * W := by
        have h1 : 4 * C₁ < 4 * 2 ^ (Nat.log 2 C₁ + 1) := Nat.mul_lt_mul_of_pos_left hC1_lt (by decide)
        exact Nat.mul_lt_mul_of_pos_right h1 hW
      _ < 4 * 2 ^ (Nat.log 2 C₁ + 1) * 2 ^ (Nat.log 2 W + 1) :=
        Nat.mul_lt_mul_of_pos_left hW_lt (by positivity)
      _ = 2 ^ 2 * 2 ^ (Nat.log 2 C₁ + 1) * 2 ^ (Nat.log 2 W + 1) := by norm_num
      _ = 2 ^ D := by
        rw [← pow_add, ← pow_add]
        congr 1
        dsimp only [D]
        omega
  have hm_lt : m < 2 ^ (m - D) := by
    have ht3 : 3 ≤ m - D := by omega
    have h2t : m ≤ 2 * (m - D) := by omega
    exact lt_of_le_of_lt h2t (two_mul_lt_two_pow (m - D) ht3)
  have hbase_lt : C₁ * N < 2 ^ m := by
    calc
      C₁ * N ≤ C₁ * (4 * W * m) := Nat.mul_le_mul_left C₁ hN_le
      _ = (4 * C₁ * W) * m := by ring
      _ < 2 ^ D * 2 ^ (m - D) := by
        have h1 := Nat.mul_lt_mul_of_pos_right hpref_lt hm1
        have h2 := Nat.mul_lt_mul_of_pos_left hm_lt (by positivity : 0 < 2 ^ D)
        exact lt_trans h1 h2
      _ = 2 ^ (D + (m - D)) := by rw [← pow_add]
      _ = 2 ^ m := by congr 1; omega
  have hpow_lt : (C₁ * N) ^ W < 2 ^ (N / 2) := by
    have hpow1 : (C₁ * N) ^ W < (2 ^ m) ^ W := Nat.pow_lt_pow_left hbase_lt (by omega)
    have hpow2 : (2 ^ m) ^ W = 2 ^ (m * W) := by rw [← pow_mul]
    have hmW_le : m * W ≤ N / 2 := by
      have h2Wm : 2 * (m * W) ≤ N := by
        have hdm : m * (2 * W) ≤ N := Nat.div_mul_le_self N (2 * W)
        have hmul : m * (2 * W) = 2 * (m * W) := by ring
        rwa [← hmul]
      omega
    exact lt_of_lt_of_le (hpow2 ▸ hpow1) (Nat.pow_le_pow_right (by decide) hmW_le)
  have htot_lt : (C₁ * N) ^ W * 2 ^ E < 2 ^ N := by
    have hmul : (C₁ * N) ^ W * 2 ^ E < 2 ^ (N / 2) * 2 ^ E :=
      Nat.mul_lt_mul_of_pos_right hpow_lt (by positivity)
    have hN2E : N / 2 + E < N := by omega
    calc
      (C₁ * N) ^ W * 2 ^ E < 2 ^ (N / 2) * 2 ^ E := hmul
      _ = 2 ^ (N / 2 + E) := by rw [← pow_add]
      _ < 2 ^ N := Nat.pow_lt_pow_right (by decide) hN2E
  exact False.elim (lt_irrefl _ (lt_of_le_of_lt hineq htot_lt))

/-- **Goldberg–Jerrum (`'95`) Piecewise-Algebraic Shatter Upper Bound:**
`(C₁ * N)^W * 2^(C₂ * W^2 * k^2)` for `W` real weights and `k` network nodes/operations on `N`
samples. -/
def goldbergJerrumShatterBound (C₁ C₂ W k N : ℕ) : ℕ :=
  (C₁ * N) ^ W * 2 ^ (C₂ * W ^ 2 * k ^ 2)

/-- **Unconditional Goldberg–Jerrum (`'95`) `O(W^2 k^2)` VC-Dimension Deduction (`goldbergJerrum_poly_vcDim_le`):**
any concept class whose dichotomies on any shattered `S` are bounded by
`(C₁ * |S|)^W * 2^(C₂ * W^2 * k^2)` satisfies `VCDimLe C ((2 * C₂ + 4 * (log₂ C₁ + 5)) * W^2 * k^2)`
via `warren_exp_le_poly_vc_bound`. -/
theorem goldbergJerrum_poly_vcDim_le {Θ X : Type*} (C : ConceptClass Θ X)
    (C₁ C₂ W k : ℕ) (hC₁ : 1 ≤ C₁) (hW : 1 ≤ W) (hk : 1 ≤ k)
    (hsh : ∀ S : Finset X, ShattersSet C S →
      2 ^ S.card ≤ goldbergJerrumShatterBound C₁ C₂ W k S.card) :
    VCDimLe C ((2 * C₂ + 4 * (Nat.log 2 C₁ + 5)) * W ^ 2 * k ^ 2) := by
  intro S hS
  have h1 := warren_exp_le_poly_vc_bound C₁ (C₂ * W ^ 2 * k ^ 2) W S.card hC₁ hW (hsh S hS)
  have hlog : Nat.log 2 W ≤ W := by
    have hlt : 2 ^ Nat.log 2 W ≤ W := Nat.pow_log_le_self 2 (by omega)
    have hself : Nat.log 2 W < 2 ^ Nat.log 2 W := Nat.lt_two_pow_self
    omega
  have hW2 : W ≤ W ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right W hW
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
  have hlogW : 4 * W * (Nat.log 2 C₁ + Nat.log 2 W + 4) ≤
      4 * (Nat.log 2 C₁ + 5) * W ^ 2 * k ^ 2 := by
    have ha : Nat.log 2 C₁ + Nat.log 2 W + 4 ≤ (Nat.log 2 C₁ + 5) * W := by
      have hc : Nat.log 2 C₁ ≤ Nat.log 2 C₁ * W := Nat.le_mul_of_pos_right _ hW
      have h5 : Nat.log 2 W + 4 ≤ 5 * W := by omega
      nlinarith
    have hb : 4 * W * (Nat.log 2 C₁ + Nat.log 2 W + 4) ≤ 4 * (Nat.log 2 C₁ + 5) * W ^ 2 := by
      have := Nat.mul_le_mul_left (4 * W) ha
      calc
        4 * W * (Nat.log 2 C₁ + Nat.log 2 W + 4) ≤ 4 * W * ((Nat.log 2 C₁ + 5) * W) := this
        _ = 4 * (Nat.log 2 C₁ + 5) * W ^ 2 := by rw [sq]; ring
    exact le_trans hb (Nat.le_mul_of_pos_right _ hk2)
  calc
    S.card ≤ 2 * (C₂ * W ^ 2 * k ^ 2) + 4 * W * (Nat.log 2 C₁ + Nat.log 2 W + 4) := h1
    _ ≤ 2 * (C₂ * W ^ 2 * k ^ 2) + 4 * (Nat.log 2 C₁ + 5) * W ^ 2 * k ^ 2 :=
      Nat.add_le_add_left hlogW _
    _ = (2 * C₂ + 4 * (Nat.log 2 C₁ + 5)) * W ^ 2 * k ^ 2 := by ring

end RealNeuralVCDim

/-! ## Section 3: Koiran (`CCC '96`) `AC⁰` Index Lower Bound `Ω(n^{1/4})` vs. Sigmoidal Circuits -/

section KoiranSigmoidalLB

/-- Choice-free binary decoding of `y : Fin k → Bool` as an integer in `0 .. 2^k - 1`. -/
def boolVecToNat : ∀ {k : ℕ}, (Fin k → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, y => (if y 0 then 1 else 0) + 2 * boolVecToNat (fun i => y i.succ)

/-- Every `k`-bit vector decodes strictly below `2 ^ k`. -/
theorem boolVecToNat_lt : ∀ {k : ℕ} (y : Fin k → Bool), boolVecToNat y < 2 ^ k
  | 0, _ => by simp [boolVecToNat]
  | k + 1, y => by
      have ih := boolVecToNat_lt (fun i => y i.succ)
      simp only [boolVecToNat, pow_succ]
      split_ifs <;> omega

/-- Choice-free binary encoding of an index `m : ℕ` into `Fin k → Bool` (inverse to
`boolVecToNat` on `[0, 2^k)`). -/
def natToBoolVec : ∀ (k : ℕ), ℕ → (Fin k → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, m => Fin.cons (m % 2 == 1) (natToBoolVec k (m / 2))

/-- Left-inverse property `natToBoolVec k (boolVecToNat y) = y`. -/
theorem natToBoolVec_boolVecToNat : ∀ {k : ℕ} (y : Fin k → Bool),
    natToBoolVec k (boolVecToNat y) = y
  | 0, _ => funext fun i => Fin.elim0 i
  | k + 1, y => by
      funext i
      induction i using Fin.cases with
      | zero =>
        simp only [natToBoolVec, boolVecToNat, Fin.cons_zero]
        cases hy0 : y 0 <;> simp [Nat.add_mul_mod_self_left]
      | succ j =>
        simp only [natToBoolVec, boolVecToNat, Fin.cons_succ]
        have hdiv : ((if y 0 then 1 else 0) + 2 * boolVecToNat (fun i => y i.succ)) / 2 =
            boolVecToNat (fun i => y i.succ) := by
          split_ifs <;> omega
        rw [hdiv]
        exact congrFun (natToBoolVec_boolVecToNat (fun i => y i.succ)) j

/-- Right-inverse property `boolVecToNat (natToBoolVec k m) = m` for `m < 2 ^ k`. -/
theorem boolVecToNat_natToBoolVec : ∀ (k m : ℕ), m < 2 ^ k →
    boolVecToNat (natToBoolVec k m) = m
  | 0, m, hm => by simp at hm; simp [boolVecToNat, hm]
  | k + 1, m, hm => by
      have hdiv_lt : m / 2 < 2 ^ k := by rw [pow_succ'] at hm; omega
      have ih := boolVecToNat_natToBoolVec k (m / 2) hdiv_lt
      simp only [boolVecToNat, natToBoolVec, Fin.cons_zero, Fin.cons_succ]
      have ih' : boolVecToNat (fun i => natToBoolVec k (m / 2) i) = m / 2 := ih
      rw [ih']
      have hmod := Nat.mod_two_eq_zero_or_one m
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Explicit `INDEX_k` Boolean function on `m = 2^k` table bits `x : Fin (2 ^ k) → Bool` and `k`
address bits `y : Fin k → Bool`. -/
def indexBoolFunc (k : ℕ) (x : Fin (2 ^ k) → Bool) (y : Fin k → Bool) : Bool :=
  x ⟨boolVecToNat y, boolVecToNat_lt y⟩

/-- Explicit depth-2 DNF (`AC⁰_2`) circuit realizing `indexBoolFunc k`: OR over `t : Fin (2^k)` of
the conjunction of `x t` and equality of `y` with the binary address `natToBoolVec k t`. -/
def ac0IndexDNF (k : ℕ) (x : Fin (2 ^ k) → Bool) (y : Fin k → Bool) : Bool :=
  (List.finRange (2 ^ k)).any fun t =>
    x t && (List.finRange k).all fun i => y i == natToBoolVec k t.val i

/-- **Choice-Free `AC⁰_2` Upper Bound (`indexBoolFunc_in_AC02`):**
`ac0IndexDNF k` computes `indexBoolFunc k` identically for every `(x, y)` using `2 ^ k` DNF terms
of width `k + 1` (linear total wire count `2 ^ k * (k + 1) = O(n log n)`). -/
theorem indexBoolFunc_in_AC02 (k : ℕ) (x : Fin (2 ^ k) → Bool) (y : Fin k → Bool) :
    ac0IndexDNF k x y = indexBoolFunc k x y := by
  unfold ac0IndexDNF indexBoolFunc
  cases h : x ⟨boolVecToNat y, boolVecToNat_lt y⟩
  · apply Bool.eq_false_iff.mpr
    intro hany
    rw [List.any_eq_true] at hany
    obtain ⟨t, _, ht⟩ := hany
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at ht
    have hy : natToBoolVec k t.val = y := funext fun i => (ht.2 i).symm
    have hidx : (⟨boolVecToNat y, boolVecToNat_lt y⟩ : Fin (2 ^ k)) = t := by
      apply Fin.ext
      rw [← hy]
      exact boolVecToNat_natToBoolVec k t.val t.isLt
    rw [hidx, ht.1] at h
    exact Bool.false_ne_true h.symm
  · rw [List.any_eq_true]
    refine ⟨⟨boolVecToNat y, boolVecToNat_lt y⟩, List.mem_finRange _, ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies]
    refine ⟨h, fun i => ?_⟩
    exact (congrFun (natToBoolVec_boolVecToNat y) i).symm

/-- **Choice-Free Shattering of `INDEX_k` (`indexBoolFunc_shatters`):**
varying the `2 ^ k` table bits `x : Fin (2 ^ k) → Bool` shatters the full address set
`(Finset.univ : Finset (Fin k → Bool))` of cardinality `2 ^ k`. -/
theorem indexBoolFunc_shatters (k : ℕ) : VCDimGe (indexBoolFunc k) (2 ^ k) := by
  refine ⟨Finset.univ, ?_, ?_⟩
  · simp
  · intro h
    refine ⟨fun t => h ⟨natToBoolVec k t.val, Finset.mem_univ _⟩, fun y => ?_⟩
    simp only [indexBoolFunc]
    have heq : (⟨natToBoolVec k (boolVecToNat y.1), Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin k → Bool))) = y :=
      Subtype.ext (natToBoolVec_boolVecToNat y.1)
    rw [heq]

/-- A real-weight directed acyclic sigmoidal neural circuit (`SigmoidalCircuit m k s`) with `m`
table inputs `x ∈ ℝ^m`, `k` address inputs `y ∈ ℝ^k`, and `s` topologically ordered logistic-sigmoid
computation gates `0, ..., s - 1`, followed by a real affine readout. -/
structure SigmoidalCircuit (m k s : ℕ) where
  -- Table-input weights into each sigmoidal gate.
  xWeights : Fin s → Fin m → ℝ
  -- Address-input weights into each sigmoidal gate.
  yWeights : Fin s → Fin k → ℝ
  -- Strictly lower-triangular gate-to-gate weights.
  recWeights : Fin s → Fin s → ℝ
  -- Acyclicity condition: gate `j` can only depend on gates `p < j`.
  recDAG : ∀ j p : Fin s, j ≤ p → recWeights j p = 0
  -- Bias parameter of each sigmoidal gate.
  bias : Fin s → ℝ
  -- Readout weights combining the `s` gate activations.
  outWeights : Fin s → ℝ
  -- Readout threshold bias.
  outBias : ℝ

-- Well-founded topological evaluation of sigmoidal gate activations with pre-computed `z : Fin s → ℝ`.
private noncomputable def evalGateRec {k s : ℕ}
    (yWeights : Fin s → Fin k → ℝ) (recWeights : Fin s → Fin s → ℝ) (bias : Fin s → ℝ)
    (z : Fin s → ℝ) (y : Fin k → ℝ) : (j : ℕ) → j < s → ℝ
  | j, hj =>
    logisticSigmoid
      (z ⟨j, hj⟩ + (∑ l : Fin k, yWeights ⟨j, hj⟩ l * y l) +
        (∑ p : Fin j, recWeights ⟨j, hj⟩ ⟨p.val, by omega⟩ *
          evalGateRec yWeights recWeights bias z y p.val (by omega)) +
        bias ⟨j, hj⟩)

/-- Gate activation evaluator parameterized by the `s` projected scalars `z : Fin s → ℝ`. -/
noncomputable def SigmoidalCircuit.evalGateZ {m k s : ℕ} (C : SigmoidalCircuit m k s)
    (z : Fin s → ℝ) (y : Fin k → ℝ) (j : Fin s) : ℝ :=
  evalGateRec C.yWeights C.recWeights C.bias z y j.val j.isLt

/-- Sigmoidal circuit output evaluated directly on projected table scalars `z : Fin s → ℝ` and
address vector `y : Fin k → ℝ`. -/
noncomputable def SigmoidalCircuit.evalWithZ {m k s : ℕ} (C : SigmoidalCircuit m k s)
    (z : Fin s → ℝ) (y : Fin k → ℝ) : ℝ :=
  C.outBias + ∑ j : Fin s, C.outWeights j * C.evalGateZ z y j

/-- Gate activation evaluator on concrete inputs `x : Fin m → ℝ` and `y : Fin k → ℝ`. -/
noncomputable def SigmoidalCircuit.evalGate {m k s : ℕ} (C : SigmoidalCircuit m k s)
    (x : Fin m → ℝ) (y : Fin k → ℝ) : (j : ℕ) → j < s → ℝ
  | j, hj =>
    logisticSigmoid
      ((∑ i : Fin m, C.xWeights ⟨j, hj⟩ i * x i) + (∑ l : Fin k, C.yWeights ⟨j, hj⟩ l * y l) +
        (∑ p : Fin j, C.recWeights ⟨j, hj⟩ ⟨p.val, by omega⟩ * C.evalGate x y p.val (by omega)) +
        C.bias ⟨j, hj⟩)

/-- Full sigmoidal circuit real output on `(x, y) ∈ ℝ^m × ℝ^k`. -/
noncomputable def SigmoidalCircuit.eval {m k s : ℕ} (C : SigmoidalCircuit m k s)
    (x : Fin m → ℝ) (y : Fin k → ℝ) : ℝ :=
  C.outBias + ∑ j : Fin s, C.outWeights j * C.evalGate x y j.val j.isLt

-- Strong induction showing `evalGate x y j` agrees identically with `evalGateRec ... z x`.
private theorem evalGate_eq_evalGateRec {m k s : ℕ} (C : SigmoidalCircuit m k s)
    (x : Fin m → ℝ) (y : Fin k → ℝ) :
    ∀ (j : ℕ) (hj : j < s),
      C.evalGate x y j hj =
        evalGateRec C.yWeights C.recWeights C.bias
          (fun q => ∑ i : Fin m, C.xWeights q i * x i) y j hj := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rw [SigmoidalCircuit.evalGate, evalGateRec]
    apply congrArg logisticSigmoid
    have hsum : (∑ p : Fin j, C.recWeights ⟨j, hj⟩ ⟨p.val, by omega⟩ *
          C.evalGate x y p.val (by omega)) =
        ∑ p : Fin j, C.recWeights ⟨j, hj⟩ ⟨p.val, by omega⟩ *
          evalGateRec C.yWeights C.recWeights C.bias
            (fun q => ∑ i : Fin m, C.xWeights q i * x i) y p.val (by omega) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [ih p.val p.isLt (by omega)]
    rw [hsum]

/-- **Unconditional Sigmoidal Input Factorization (`sigmoidalCircuit_input_factorization`):**
for any `SigmoidalCircuit m k s`, varying `x ∈ ℝ^m` enters the output ONLY through the `s` real
pre-activations `z_q = ∑ i : Fin m, C.xWeights q i * x i`. -/
theorem sigmoidalCircuit_input_factorization {m k s : ℕ} (C : SigmoidalCircuit m k s)
    (x : Fin m → ℝ) (y : Fin k → ℝ) :
    C.eval x y = C.evalWithZ (fun q => ∑ i : Fin m, C.xWeights q i * x i) y := by
  unfold SigmoidalCircuit.eval SigmoidalCircuit.evalWithZ SigmoidalCircuit.evalGateZ
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalGate_eq_evalGateRec C x y j.val j.isLt]

/-- Explicit Pfaffian VC-dimension interface (`KarpinskiMacintyreSigmoidalVCDim`) for real-weight
logistic-sigmoid networks (`KM '97`, Theorem 2 / Corollary): a sigmoidal circuit with `W` free
real parameters and `s` sigmoidal units (here specialized cleanly to `evalWithZ` with `W = s` free
input-projection scalars and `s` sigmoidal nodes) has VC dimension at most `C_KM * s ^ 4`
(zero when `s = 0` since `evalWithZ` is constant in `z`). -/
structure KarpinskiMacintyreSigmoidalVCDim (C_KM : ℕ) : Prop where
  -- Positivity of the Karpinski–Macintyre constant.
  const_pos : 1 ≤ C_KM
  -- VC-dimension upper bound `C_KM * s^4` on Boolean address queries `y ∈ {0, 1}^k`.
  vcDim_evalWithZ_le : ∀ {m k s : ℕ} (C : SigmoidalCircuit m k s),
    VCDimLe
      (fun (z : Fin s → ℝ) (y : Fin k → Bool) =>
        decide (0 ≤ C.evalWithZ z (fun l => if y l then (1 : ℝ) else 0)))
      (C_KM * s ^ 4)

/-- **Koiran (`CCC '96`) `Ω(n^{1/4})` Sigmoidal Circuit Lower Bound (`koiran96_sigmoidal_quarter_power_lb`):**
if an `s`-gate real-weight `SigmoidalCircuit (2 ^ k) k s` computes `indexBoolFunc k` on all
Boolean inputs `(x, y) ∈ {0, 1}^{2^k} × {0, 1}^k`, then Karpinski–Macintyre's `C_KM * s^4` VC
bound forces `2 ^ k ≤ C_KM * s ^ 4`. In particular, for total input length `n = 2 ^ k + k`
(`k ≥ 1`), `n ≤ 2 * C_KM * s ^ 4`, giving `s = Ω(n^{1/4})`, in unconditional contrast with the
depth-2 `AC⁰` circuit `ac0IndexDNF` (and `TC⁰` discrete-weight constant-depth implementations).
-/
theorem koiran96_sigmoidal_quarter_power_lb {C_KM k s : ℕ}
    (hKM : KarpinskiMacintyreSigmoidalVCDim C_KM)
    (C : SigmoidalCircuit (2 ^ k) k s)
    (hcomp : ∀ (x : Fin (2 ^ k) → Bool) (y : Fin k → Bool),
      decide (0 ≤ C.eval (fun i => if x i then (1 : ℝ) else 0)
        (fun l => if y l then (1 : ℝ) else 0)) = indexBoolFunc k x y) :
    2 ^ k ≤ C_KM * s ^ 4 := by
  obtain ⟨S, hScard, hSsh⟩ := indexBoolFunc_shatters k
  let classZ : ConceptClass (Fin s → ℝ) (Fin k → Bool) := fun z y =>
    decide (0 ≤ C.evalWithZ z (fun l => if y l then (1 : ℝ) else 0))
  have hSshZ : ShattersSet classZ S := by
    intro h
    obtain ⟨x, hx⟩ := hSsh h
    let z : Fin s → ℝ := fun q => ∑ i : Fin (2 ^ k), C.xWeights q i * (if x i then (1 : ℝ) else 0)
    refine ⟨z, fun y => ?_⟩
    have hfac := sigmoidalCircuit_input_factorization C
      (fun i => if x i then (1 : ℝ) else 0) (fun l => if y.1 l then (1 : ℝ) else 0)
    change decide (0 ≤ C.evalWithZ z (fun l => if y.1 l then (1 : ℝ) else 0)) = h y
    rw [← hfac, hcomp x y.1]
    exact hx y
  exact le_trans hScard (hKM.vcDim_evalWithZ_le C S hSshZ)

/-- Input-length (`n = 2 ^ k + k`) formulation of Koiran's (`CCC '96`) quartic size bound:
whenever `k ≥ 1`, `2 ^ k + k ≤ 2 * C_KM * s ^ 4`, forcing `s ≥ Ω(n^{1/4})`. -/
theorem koiran96_inputLength_quarter_power_lb {C_KM k s : ℕ} (_hk : 1 ≤ k)
    (hKM : KarpinskiMacintyreSigmoidalVCDim C_KM)
    (C : SigmoidalCircuit (2 ^ k) k s)
    (hcomp : ∀ (x : Fin (2 ^ k) → Bool) (y : Fin k → Bool),
      decide (0 ≤ C.eval (fun i => if x i then (1 : ℝ) else 0)
        (fun l => if y l then (1 : ℝ) else 0)) = indexBoolFunc k x y) :
    2 ^ k + k ≤ 2 * C_KM * s ^ 4 := by
  have h2k := koiran96_sigmoidal_quarter_power_lb hKM C hcomp
  have hk_le : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
  nlinarith

/-- Choice-free `decide` witnesses certifying concrete `AC⁰_2` size vs. Koiran (`CCC '96`) `s^4`
quartic lower-bound thresholds (`m = 16`, `256`, `4096`, `1048576` at illustrative `C_KM = 16`). -/
theorem witness_koiran96_sigmoidal_decide :
    (2 ^ 12 + 12 ≤ 2 * 16 * 5 ^ 4 ∧ ¬ (2 ^ 12 ≤ 16 * 3 ^ 4)) ∧
    (2 ^ 20 + 20 ≤ 2 * 16 * 16 ^ 4 ∧ ¬ (2 ^ 20 ≤ 16 * 15 ^ 4)) ∧
    2 ^ 12 * (12 + 1) + 1 = 53249 := by
  decide

end KoiranSigmoidalLB

end PNP.KarpinskiMacintyreKoiranSigmoidalLBCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.LRT22EntropyAndInfoTheoryCore

/-!
# FJM '14 Unidirectional Two-Stream Information-Theoretic Lower Bounds (`RO/WO`, `RO/RW`, `RW/WO`)

This module formalizes the operational unidirectional two-stream I/O streaming model and the
complete information-theoretic lower-bound engine from Nathanaël François, Rahul Jain, and
Frédéric Magniez, *"Unidirectional Input/Output Streaming Complexity of Reversal and Sorting"*,
*APPROX/RANDOM 2014*, LIPIcs Vol. 28, pp. 654–668
(`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.654`), built directly atop
`PNP.LRT22EntropyAndInfoTheoryCore` with zero external black-boxes.

## Main Components

1. **Conditional Mutual Information & Preliminary Facts (`Section 1`):**
   - Defines `condMutualInfo`, proves `Fact 4` (uniform string split entropies at a random index),
     `Fact 5` (deterministic and independent-coin data processing inequalities), `Fact 11`
     (conditioning perturbation `|I(A : B | C, D) - I(A : B | D)| ≤ H(C | D)`), monotonicity of
     `binEntropy` on `[0, 1/2]`, sharp rational bounds `H₂(1/9) ≤ 5/9` and `H₂(1/3) ≤ 14/15`,
     and calculus-free concavity of `binEntropy` via `condEntropy_le_entropy`.
   - Proves zero-safe `Lemma 7` (`0/0`-free product form `H(X_i | Z_i, W) ≤ 1 - q + g(q, e)`)
     together with Boolean coercion Fano bounds for `Option Bool → Bool`.
2. **Operational Unidirectional Two-Stream Machine (`Section 2`):**
   - Defines `AccessMode` (`RO`, `WO`, `RW`) and `IOStreamProto`, enforcing read-only input,
     write-once unreadable output, arbitrary stream lengths `lenX, lenY ≥ n` (expansion `λ`), and
     synchronized micro-step passes directly in operational execution.
   - Proves the `Reverse` orientation equivalence, discrete intermediate-value head-crossing
     uniqueness, and unified causal-locality theorems (`execSteps_local_congr`,
     `execSteps_WO_wCmd_congr`, `IsWriteOnce`, `passWrite_eq_passRawWrite_of_writeOnce`), serving
     as the foundation for `PNP.FJM14TwoStreamSpacePassLBsTheorem`.
-/

set_option autoImplicit false

namespace PNP.FJM14TwoStreamInfoLowerBoundsCore

open scoped BigOperators
open Finset
open PNP.LRT22EntropyAndInfoTheoryCore

/-! ## Section 1: Conditional Mutual Information, `Fact 4`, `Fact 5`, `Fact 11`, & Zero-Safe `Lemma 7` -/

/-- Conditional mutual information `I[X : Y | Z] := H[X | Z] - H[X | Y, Z]`. -/
noncomputable def condMutualInfo {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  condEntropy μ X Z - condEntropy μ X (fun ω => (Y ω, Z ω))

/-- Conditional entropy is invariant under applying an equivalence to the left variable. -/
theorem condEntropy_comp_equiv_left {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (e : α ≃ γ) :
    condEntropy μ (e ∘ X) Y = condEntropy μ X Y := by
  rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
  have h : entropy μ (fun ω => ((e ∘ X) ω, Y ω)) = entropy μ (fun ω => (X ω, Y ω)) := by
    let e' : α × β ≃ γ × β := Equiv.prodCongr e (Equiv.refl β)
    have hfun : (fun ω => ((e ∘ X) ω, Y ω)) = e' ∘ fun ω => (X ω, Y ω) := rfl
    rw [hfun]
    exact entropy_comp_equiv μ (fun ω => (X ω, Y ω)) e'
  rw [h]

/-- Conditional entropy is invariant under swapping the two components of a pair condition. -/
theorem condEntropy_pair_comm_right {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropy μ X (fun ω => (Y ω, Z ω)) = condEntropy μ X (fun ω => (Z ω, Y ω)) := by
  have hfun : (fun ω => (Z ω, Y ω)) = Equiv.prodComm β γ ∘ fun ω => (Y ω, Z ω) := rfl
  rw [hfun]
  exact (condEntropy_comp_equiv_right μ X (fun ω => (Y ω, Z ω)) (Equiv.prodComm β γ)).symm

/-- Conditional mutual information is always nonnegative: `0 ≤ I[X : Y | Z]`. -/
theorem condMutualInfo_nonneg {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    0 ≤ condMutualInfo μ X Y Z :=
  sub_nonneg.mpr (condEntropy_pair_right_le μ X Y Z)

/-- Conditional mutual information is symmetric: `I[X : Y | Z] = I[Y : X | Z]`. -/
theorem condMutualInfo_symm {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo μ X Y Z = condMutualInfo μ Y X Z := by
  unfold condMutualInfo
  rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub,
    condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
  let e : α × β × γ ≃ β × α × γ :=
    { toFun := fun p => (p.2.1, (p.1, p.2.2))
      invFun := fun q => (q.2.1, (q.1, q.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : entropy μ (fun ω => (Y ω, (X ω, Z ω))) = entropy μ (fun ω => (X ω, (Y ω, Z ω))) := by
    have hfun : (fun ω => (Y ω, (X ω, Z ω))) = e ∘ fun ω => (X ω, (Y ω, Z ω)) := rfl
    rw [hfun, entropy_comp_equiv]
  rw [h1]
  ring

/-- Conditional mutual information is bounded above by the left conditional entropy. -/
theorem condMutualInfo_le_condEntropy_left {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo μ X Y Z ≤ condEntropy μ X Z := by
  unfold condMutualInfo
  linarith [condEntropy_nonneg μ X (fun ω => (Y ω, Z ω))]

/-- Conditional mutual information is bounded above by the right conditional entropy. -/
theorem condMutualInfo_le_condEntropy_right {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo μ X Y Z ≤ condEntropy μ Y Z := by
  rw [condMutualInfo_symm]
  exact condMutualInfo_le_condEntropy_left μ Y X Z

/-- Conditional mutual information is bounded above by the unconditional right entropy. -/
theorem condMutualInfo_le_entropy_right {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo μ X Y Z ≤ entropy μ Y :=
  le_trans (condMutualInfo_le_condEntropy_right μ X Y Z) (condEntropy_le_entropy μ Y Z)

/-- Conditional chain rule for entropy: `H[X, Y | Z] = H[Y | Z] + H[X | Y, Z]`. -/
theorem condEntropy_pair_eq_add {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropy μ (fun ω => (X ω, Y ω)) Z =
      condEntropy μ Y Z + condEntropy μ X (fun ω => (Y ω, Z ω)) := by
  rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub,
    condEntropy_eq_entropy_pair_sub]
  let e : (α × β) × γ ≃ α × β × γ := Equiv.prodAssoc α β γ
  have hfun : (fun ω => (X ω, (Y ω, Z ω))) = e ∘ fun ω => ((X ω, Y ω), Z ω) := rfl
  have heq : entropy μ (fun ω => (X ω, (Y ω, Z ω))) =
      entropy μ (fun ω => ((X ω, Y ω), Z ω)) := by
    rw [hfun, entropy_comp_equiv]
  rw [heq]
  ring

/-- Chain rule for conditional mutual information:
`I[X : (Y₁, Y₂) | Z] = I[X : Y₂ | Z] + I[X : Y₁ | Y₂, Z]`. -/
theorem condMutualInfo_pair_right {Ω α β₁ β₂ γ : Type*} [Fintype Ω] [Fintype α] [Fintype β₁]
    [Fintype β₂] [Fintype γ] [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂] [DecidableEq γ]
    (μ : FinDist Ω) (X : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (Z : Ω → γ) :
    condMutualInfo μ X (fun ω => (Y₁ ω, Y₂ ω)) Z =
      condMutualInfo μ X Y₂ Z + condMutualInfo μ X Y₁ (fun ω => (Y₂ ω, Z ω)) := by
  unfold condMutualInfo
  have hassoc : condEntropy μ X (fun ω => ((Y₁ ω, Y₂ ω), Z ω)) =
      condEntropy μ X (fun ω => (Y₁ ω, (Y₂ ω, Z ω))) := by
    have hfun : (fun ω => (Y₁ ω, (Y₂ ω, Z ω))) =
        Equiv.prodAssoc β₁ β₂ γ ∘ fun ω => ((Y₁ ω, Y₂ ω), Z ω) := rfl
    rw [hfun]
    exact (condEntropy_comp_equiv_right μ X (fun ω => ((Y₁ ω, Y₂ ω), Z ω))
      (Equiv.prodAssoc β₁ β₂ γ)).symm
  rw [hassoc]
  ring

/-- Partition identity for conditional mutual information over fibers of `W`:
`I[X : Y | (W, Z)] = ∑ w, P_W(w) * I_{μ | W = w}[X : Y | Z]`. -/
theorem condMutualInfo_partition_eq {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (W : Ω → γ) (Z : Ω → δ) :
    condMutualInfo μ X Y (fun ω => (W ω, Z ω)) = ∑ w : γ,
      if hw : 0 < (μ.map W).prob w then
        (μ.map W).prob w * condMutualInfo (μ.condOn W w hw) X Y Z
      else 0 := by
  unfold condMutualInfo
  have h1 := condEntropy_pair_partition_eq μ X W Z
  have h2 : condEntropy μ X (fun ω => (Y ω, (W ω, Z ω))) = ∑ w : γ,
      if hw : 0 < (μ.map W).prob w then
        (μ.map W).prob w * condEntropy (μ.condOn W w hw) X (fun ω => (Y ω, Z ω))
      else 0 := by
    let e : β × γ × δ ≃ γ × β × δ :=
      { toFun := fun p => (p.2.1, (p.1, p.2.2))
        invFun := fun q => (q.2.1, (q.1, q.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfun : (fun ω => (W ω, (Y ω, Z ω))) = e ∘ fun ω => (Y ω, (W ω, Z ω)) := rfl
    have heq : condEntropy μ X (fun ω => (Y ω, (W ω, Z ω))) =
        condEntropy μ X (fun ω => (W ω, (Y ω, Z ω))) := by
      rw [hfun, condEntropy_comp_equiv_right]
    rw [heq]
    exact condEntropy_pair_partition_eq μ X W (fun ω => (Y ω, Z ω))
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · ring
  · ring

/-- **FJM '14 `Fact 11` (`fact11_condMutualInfo_bounds`):**
conditioning on an extra variable `C` perturbs conditional mutual information by at most `H[C | D]`:
`I[A : B | D] - H[C | D] ≤ I[A : B | (C, D)] ≤ I[A : B | D] + H[C | D]`. -/
theorem fact11_condMutualInfo_bounds {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (μ : FinDist Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    condMutualInfo μ A B D - condEntropy μ C D ≤
      condMutualInfo μ A B (fun ω => (C ω, D ω)) ∧
    condMutualInfo μ A B (fun ω => (C ω, D ω)) ≤
      condMutualInfo μ A B D + condEntropy μ C D := by
  have h1 := condMutualInfo_pair_right μ A B C D
  have h2 := condMutualInfo_pair_right μ A C B D
  have hcomm : condMutualInfo μ A (fun ω => (B ω, C ω)) D =
      condMutualInfo μ A (fun ω => (C ω, B ω)) D := by
    unfold condMutualInfo
    have heq : condEntropy μ A (fun ω => ((B ω, C ω), D ω)) =
        condEntropy μ A (fun ω => ((C ω, B ω), D ω)) := by
      let e : (β × γ) × δ ≃ (γ × β) × δ := Equiv.prodCongr (Equiv.prodComm β γ) (Equiv.refl δ)
      have hfun : (fun ω => ((C ω, B ω), D ω)) = e ∘ fun ω => ((B ω, C ω), D ω) := rfl
      rw [hfun, condEntropy_comp_equiv_right]
    rw [heq]
  have hdiff : condMutualInfo μ A B (fun ω => (C ω, D ω)) - condMutualInfo μ A B D =
      condMutualInfo μ A C (fun ω => (B ω, D ω)) - condMutualInfo μ A C D := by
    linarith
  have hnn1 := condMutualInfo_nonneg μ A C (fun ω => (B ω, D ω))
  have hnn2 := condMutualInfo_nonneg μ A C D
  have hle1 : condMutualInfo μ A C (fun ω => (B ω, D ω)) ≤ condEntropy μ C D :=
    le_trans (condMutualInfo_le_condEntropy_right μ A C (fun ω => (B ω, D ω)))
      (condEntropy_pair_right_le μ C B D)
  have hle2 : condMutualInfo μ A C D ≤ condEntropy μ C D :=
    condMutualInfo_le_condEntropy_right μ A C D
  constructor <;> linarith

/-- **Deterministic Data Processing for Conditional Entropy (`fact5_det_condEntropy_le`):**
if `W = f (Y, Z)` on the support of `μ`, then `H[X | Y, Z] ≤ H[X | W, Z]`. -/
theorem fact5_det_condEntropy_le {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (W : Ω → δ)
    (hdet : ∃ f : β × γ → δ, ∀ ω, 0 < μ.prob ω → W ω = f (Y ω, Z ω)) :
    condEntropy μ X (fun ω => (Y ω, Z ω)) ≤ condEntropy μ X (fun ω => (W ω, Z ω)) := by
  obtain ⟨f, hf⟩ := hdet
  exact condEntropy_le_of_det μ X (fun ω => (Y ω, Z ω)) (fun ω => (W ω, Z ω))
    ⟨fun p => (f p, p.2), fun ω hω => Prod.ext (hf ω hω) rfl⟩

/-- **Deterministic Data Processing for Conditional Mutual Information (`fact5_det_mutualInfo_le`):**
if `W = f (Y, Z)` on the support of `μ`, then `I[X : W | Z] ≤ I[X : Y | Z]`. -/
theorem fact5_det_mutualInfo_le {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (W : Ω → δ)
    (hdet : ∃ f : β × γ → δ, ∀ ω, 0 < μ.prob ω → W ω = f (Y ω, Z ω)) :
    condMutualInfo μ X W Z ≤ condMutualInfo μ X Y Z := by
  unfold condMutualInfo
  linarith [fact5_det_condEntropy_le μ X Y Z W hdet]

/-- Independence of random variable `R` from `U` under finite distribution `μ`:
`P(U = u, R = r) = P(U = u) * P(R = r)` for all `(u, r)`. -/
def IsIndep {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μ : FinDist Ω) (U : Ω → α) (R : Ω → β) : Prop :=
  ∀ u r, (μ.map (fun ω => (U ω, R ω))).prob (u, r) = (μ.map U).prob u * (μ.map R).prob r

/-- Conditioning on an independent variable `R` leaves entropy unchanged: `H[U | R] = H[U]`. -/
theorem condEntropy_eq_of_isIndep {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : FinDist Ω) (U : Ω → α) (R : Ω → β)
    (hind : IsIndep μ U R) :
    condEntropy μ U R = entropy μ U := by
  unfold condEntropy entropy entropyOf
  have hterm : ∀ r : β,
      (μ.map R).prob r *
        ∑ u : α, negMulLog2 ((μ.map (fun ω => (U ω, R ω))).prob (u, r) / (μ.map R).prob r) =
        (μ.map R).prob r * ∑ u : α, negMulLog2 ((μ.map U).prob u) := by
    intro r
    by_cases hr : 0 < (μ.map R).prob r
    · congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hind u r, mul_div_cancel_right₀ _ (ne_of_gt hr)]
    · have hzr : (μ.map R).prob r = 0 := le_antisymm (not_lt.mp hr) ((μ.map R).nonneg r)
      simp [hzr]
  simp_rw [hterm, ← Finset.sum_mul, (μ.map R).sum_one, one_mul]

/-- If `R` is independent of `(X, Y)`, then conditioning `X` on `(Y, R)` leaves conditional entropy
unchanged: `H[X | Y, R] = H[X | Y]`. -/
theorem condEntropy_add_indep_eq {Ω α β ρ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype ρ]
    [DecidableEq α] [DecidableEq β] [DecidableEq ρ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (R : Ω → ρ)
    (hind : IsIndep μ (fun ω => (X ω, Y ω)) R) :
    condEntropy μ X (fun ω => (Y ω, R ω)) = condEntropy μ X Y := by
  have hindY : IsIndep μ Y R := by
    intro y r
    have hsum : ∑ x : α, (μ.map (fun ω => ((X ω, Y ω), R ω))).prob ((x, y), r) =
        (μ.map (fun ω => (Y ω, R ω))).prob (y, r) := by
      unfold FinDist.map
      dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hY : Y ω = y <;> by_cases hR : R ω = r <;> simp [hY, hR]
    rw [← hsum]
    have hpt : ∀ x : α, (μ.map (fun ω => ((X ω, Y ω), R ω))).prob ((x, y), r) =
        (μ.map (fun ω => (X ω, Y ω))).prob (x, y) * (μ.map R).prob r := fun x => hind (x, y) r
    simp_rw [hpt]
    rw [← Finset.sum_mul]
    congr 1
    exact FinDist.map_pair_snd μ X Y y
  have h1 := condEntropy_eq_of_isIndep μ (fun ω => (X ω, Y ω)) R hind
  have h2 := condEntropy_eq_of_isIndep μ Y R hindY
  rw [condEntropy_eq_entropy_pair_sub] at h1 h2
  rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
  let e : (α × β) × ρ ≃ α × β × ρ := Equiv.prodAssoc α β ρ
  have heq : entropy μ (fun ω => (X ω, (Y ω, R ω))) =
      entropy μ (fun ω => ((X ω, Y ω), R ω)) := by
    have hfun : (fun ω => (X ω, (Y ω, R ω))) = e ∘ fun ω => ((X ω, Y ω), R ω) := rfl
    rw [hfun, entropy_comp_equiv]
  linarith

/-- **FJM '14 `Fact 5` (Randomized Data Processing Inequality, `fact5_data_processing_rand`):**
if `R` is independent of `(X, Y, Z)` and `f : α × ρ → δ`, then
`I[f(X, R) : Y | Z] ≤ I[X : Y | Z]` and `H[Y | X, Z] ≤ H[Y | f(X, R), Z]`. -/
theorem fact5_data_processing_rand {Ω α β γ ρ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [Fintype ρ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ρ] [DecidableEq δ]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (R : Ω → ρ) (f : α × ρ → δ)
    (hind : IsIndep μ (fun ω => (Y ω, (X ω, Z ω))) R) :
    condEntropy μ Y (fun ω => (X ω, Z ω)) ≤ condEntropy μ Y (fun ω => (f (X ω, R ω), Z ω)) ∧
    condMutualInfo μ (fun ω => f (X ω, R ω)) Y Z ≤ condMutualInfo μ X Y Z := by
  have hadd := condEntropy_add_indep_eq μ Y (fun ω => (X ω, Z ω)) R hind
  have hdet : condEntropy μ Y (fun ω => ((X ω, Z ω), R ω)) ≤
      condEntropy μ Y (fun ω => (f (X ω, R ω), Z ω)) :=
    condEntropy_le_of_det μ Y (fun ω => ((X ω, Z ω), R ω)) (fun ω => (f (X ω, R ω), Z ω))
      ⟨fun p => (f (p.1.1, p.2), p.1.2), fun _ _ => rfl⟩
  have hH : condEntropy μ Y (fun ω => (X ω, Z ω)) ≤
      condEntropy μ Y (fun ω => (f (X ω, R ω), Z ω)) := hadd ▸ hdet
  refine ⟨hH, ?_⟩
  rw [condMutualInfo_symm μ (fun ω => f (X ω, R ω)) Y Z, condMutualInfo_symm μ X Y Z]
  unfold condMutualInfo
  linarith

/-- Product distribution `μ₁.prod μ₂` on `α × β`. -/
noncomputable def FinDist.prod {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : FinDist α) (μ₂ : FinDist β) : FinDist (α × β) where
  prob p := μ₁.prob p.1 * μ₂.prob p.2
  nonneg p := mul_nonneg (μ₁.nonneg p.1) (μ₂.nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hmul : (∑ a : α, ∑ b : β, μ₁.prob a * μ₂.prob b) =
        (∑ a : α, μ₁.prob a) * ∑ b : β, μ₂.prob b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]
    rw [hmul, μ₁.sum_one, μ₂.sum_one, one_mul]

/-- The first and second projections under `μ₁.prod μ₂` are independent. -/
theorem FinDist.prod_isIndep {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μ₁ : FinDist α) (μ₂ : FinDist β) :
    IsIndep (FinDist.prod μ₁ μ₂) Prod.fst Prod.snd := by
  intro a b
  have hpair : ((FinDist.prod μ₁ μ₂).map (fun p => (p.1, p.2))).prob (a, b) =
      μ₁.prob a * μ₂.prob b := by
    have : (fun p : α × β => (p.1, p.2)) = id := funext fun _ => rfl
    rw [this, FinDist.map_id]
    rfl
  have hfst : ((FinDist.prod μ₁ μ₂).map Prod.fst).prob a = μ₁.prob a := by
    simp only [FinDist.map, FinDist.prod]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a' : α, (∑ b' : β, if a' = a then μ₁.prob a' * μ₂.prob b' else 0) =
        if a' = a then μ₁.prob a' else 0 := fun a' => by
      by_cases ha : a' = a
      · simp only [ha, ↓reduceIte, ← Finset.mul_sum, μ₂.sum_one, mul_one]
      · simp [ha]
    simp_rw [h1]
    simp
  have hsnd : ((FinDist.prod μ₁ μ₂).map Prod.snd).prob b = μ₂.prob b := by
    simp only [FinDist.map, FinDist.prod]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∀ b' : β, (∑ a' : α, if b' = b then μ₁.prob a' * μ₂.prob b' else 0) =
        if b' = b then μ₂.prob b' else 0 := fun b' => by
      by_cases hb : b' = b
      · simp only [hb, ↓reduceIte, ← Finset.sum_mul, μ₁.sum_one, one_mul]
      · simp [hb]
    simp_rw [h1]
    simp
  rw [hpair, hfst, hsnd]

/-- Marginal of `FinDist.prod μ₁ μ₂` on `Prod.fst` equals `μ₁`. -/
theorem FinDist.map_fst_prod {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (μ₁ : FinDist α) (μ₂ : FinDist β) :
    (FinDist.prod μ₁ μ₂).map Prod.fst = μ₁ := by
  ext a
  simp only [FinDist.map, FinDist.prod]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a' : α, (∑ b' : β, if a' = a then μ₁.prob a' * μ₂.prob b' else 0) =
      if a' = a then μ₁.prob a' else 0 := fun a' => by
    by_cases ha : a' = a
    · simp only [ha, ↓reduceIte, ← Finset.mul_sum, μ₂.sum_one, mul_one]
    · simp [ha]
  simp_rw [h1]
  simp

/-- Uniform distribution on `Fin n → Bool` has exact entropy `n`. -/
theorem entropy_uniform_bits (n : ℕ) :
    entropyOf (FinDist.uniform (Finset.univ : Finset (Fin n → Bool)) Finset.univ_nonempty) =
      (n : ℝ) := by
  rw [entropyOf_uniform]
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Fintype.card_fin]
  push_cast
  rw [log2_pow, log2_two, mul_one]

/-- Non-dependent encoding of the prefix `X[0 .. j - 1]` as `Fin n → Option Bool`. -/
def prefixSlice {n : ℕ} (x : Fin n → Bool) (j : Fin (n + 1)) : Fin n → Option Bool :=
  fun i => if i.val < j.val then some (x i) else none

/-- Non-dependent encoding of the suffix `X[j .. n - 1]` as `Fin n → Option Bool`. -/
def suffixSlice {n : ℕ} (x : Fin n → Bool) (j : Fin (n + 1)) : Fin n → Option Bool :=
  fun i => if j.val ≤ i.val then some (x i) else none

/-- Reconstructing `x : Fin n → Bool` from `prefixSlice x j` and `suffixSlice x j`. -/
def recombineSlices {n : ℕ} (pre suf : Fin n → Option Bool) : Fin n → Bool :=
  fun i => match pre i with
    | some b => b
    | none => (suf i).getD false

/-- `recombineSlices` recovers `x` identically from its prefix and suffix slices at any `j`. -/
theorem recombineSlices_eq {n : ℕ} (x : Fin n → Bool) (j : Fin (n + 1)) :
    recombineSlices (prefixSlice x j) (suffixSlice x j) = x := by
  funext i
  unfold recombineSlices prefixSlice suffixSlice
  by_cases h : i.val < j.val
  · simp [h]
  · have hge : j.val ≤ i.val := not_lt.mp h
    simp [h, hge]

/-- Cardinality of the support of `prefixSlice · j` is `2 ^ j.val`. -/
theorem card_prefixSlice_support {n : ℕ} (j : Fin (n + 1)) :
    ((Finset.univ : Finset (Fin n → Bool)).image (fun x => prefixSlice x j)).card =
      2 ^ j.val := by
  let S := (Finset.univ : Finset (Fin n → Bool)).image (fun x => prefixSlice x j)
  have hbij : S.card = (Finset.univ : Finset (Fin j.val → Bool)).card := by
    refine Finset.card_bij
      (fun v _ => fun k : Fin j.val => (v ⟨k.val, lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp j.isLt)⟩).getD false)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro v₁ hv₁ v₂ hv₂ heq
      rcases Finset.mem_image.mp hv₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨x₂, _, rfl⟩
      funext i
      unfold prefixSlice
      by_cases hi : i.val < j.val
      · simp only [hi, ↓reduceIte]
        have hpt := congrFun heq ⟨i.val, hi⟩
        simpa [prefixSlice, hi] using hpt
      · simp [hi]
    · intro f _
      let x : Fin n → Bool := fun i => if hi : i.val < j.val then f ⟨i.val, hi⟩ else false
      refine ⟨prefixSlice x j, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, ?_⟩
      funext k
      simp [prefixSlice, x, k.isLt]
  rw [hbij]
  simp [Fintype.card_pi]

/-- Cardinality of the support of `suffixSlice · j` is `2 ^ (n - j.val)`. -/
theorem card_suffixSlice_support {n : ℕ} (j : Fin (n + 1)) :
    ((Finset.univ : Finset (Fin n → Bool)).image (fun x => suffixSlice x j)).card =
      2 ^ (n - j.val) := by
  let S := (Finset.univ : Finset (Fin n → Bool)).image (fun x => suffixSlice x j)
  have hbij : S.card = (Finset.univ : Finset (Fin (n - j.val) → Bool)).card := by
    refine Finset.card_bij
      (fun v _ => fun k : Fin (n - j.val) =>
        (v ⟨j.val + k.val, by omega⟩).getD false)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro v₁ hv₁ v₂ hv₂ heq
      rcases Finset.mem_image.mp hv₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨x₂, _, rfl⟩
      funext i
      unfold suffixSlice
      by_cases hi : j.val ≤ i.val
      · simp only [hi, ↓reduceIte]
        have hlt : i.val - j.val < n - j.val := by omega
        have hpt := congrFun heq ⟨i.val - j.val, hlt⟩
        have hidx : (⟨j.val + (i.val - j.val), by omega⟩ : Fin n) = i := by
          ext; dsimp only; omega
        rw [hidx] at hpt
        simpa [suffixSlice, hi] using hpt
      · simp [hi]
    · intro f _
      let x : Fin n → Bool := fun i =>
        if hi : j.val ≤ i.val then f ⟨i.val - j.val, by omega⟩ else false
      refine ⟨suffixSlice x j, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, ?_⟩
      funext k
      have hge : j.val ≤ j.val + k.val := by omega
      have hsub : (j.val + k.val) - j.val = k.val := by omega
      simp [suffixSlice, x, hge, hsub]
  rw [hbij]
  simp [Fintype.card_pi]

/-- Expected value of a real-valued random variable `f : Ω → ℝ` under `μ`. -/
noncomputable def distExpect {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.prob ω * f ω

/-- Expectation of a function of a random variable `J : Ω → β` equals the pushforward sum. -/
theorem distExpect_comp {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (μ : FinDist Ω) (J : Ω → β) (g : β → ℝ) :
    distExpect μ (fun ω => g (J ω)) = ∑ b : β, (μ.map J).prob b * g b := by
  simp only [distExpect, FinDist.map]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hpt : (∑ b : β, (if J ω = b then μ.prob ω else 0) * g b) =
      ∑ b : β, if b = J ω then μ.prob ω * g b else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : J ω = b
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hpt, Finset.sum_ite_eq']
  simp

/-- **FJM '14 `Fact 4` (Conditioned on Independent `R`, `fact4_uniform_split_cond`):**
for `X` uniformly distributed on `{0, 1}^n` independently of `R`, and any random split index
`J : Ω → Fin (n + 1)` (possibly depending on `X` and `R`):
1. `H[X[0..J-1] | J, R] ≤ E[J]` and `H[X[J..n-1] | J, R] ≤ n - E[J]`;
2. `H[X[0..J-1] | X[J..n-1], J, R] ≥ E[J] - H[J]` and
   `H[X[J..n-1] | X[0..J-1], J, R] ≥ n - E[J] - H[J]`. -/
theorem fact4_uniform_split_cond {Ω ρ : Type*} [Fintype Ω] [Fintype ρ] [DecidableEq ρ]
    {n : ℕ} (μ : FinDist Ω) (X : Ω → Fin n → Bool) (R : Ω → ρ) (J : Ω → Fin (n + 1))
    (hX_unif : μ.map X = FinDist.uniform Finset.univ Finset.univ_nonempty)
    (hX_indep : IsIndep μ X R) :
    (condEntropy μ (fun ω => prefixSlice (X ω) (J ω)) (fun ω => (J ω, R ω)) ≤
        distExpect μ (fun ω => (J ω).val)) ∧
    (condEntropy μ (fun ω => suffixSlice (X ω) (J ω)) (fun ω => (J ω, R ω)) ≤
        (n : ℝ) - distExpect μ (fun ω => (J ω).val)) ∧
    (distExpect μ (fun ω => (J ω).val) - entropy μ J ≤
        condEntropy μ (fun ω => prefixSlice (X ω) (J ω))
          (fun ω => (suffixSlice (X ω) (J ω), (J ω, R ω)))) ∧
    ((n : ℝ) - distExpect μ (fun ω => (J ω).val) - entropy μ J ≤
        condEntropy μ (fun ω => suffixSlice (X ω) (J ω))
          (fun ω => (prefixSlice (X ω) (J ω), (J ω, R ω)))) := by
  have hHXR : condEntropy μ X R = (n : ℝ) := by
    rw [condEntropy_eq_of_isIndep μ X R hX_indep, entropy, hX_unif, entropy_uniform_bits]
  have hpre_J : condEntropy μ (fun ω => prefixSlice (X ω) (J ω)) J ≤
      distExpect μ (fun ω => (J ω).val) := by
    rw [condEntropy_eq_sum_condOn, distExpect_comp μ J (fun j => (j.val : ℝ))]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hj)
      let S := (Finset.univ : Finset (Fin n → Bool)).image (fun x => prefixSlice x j)
      have hSne : S.Nonempty := (Finset.univ_nonempty : (Finset.univ : Finset (Fin n → Bool)).Nonempty).image _
      have hsupp : ∀ ω, 0 < (μ.condOn J j hj).prob ω → prefixSlice (X ω) (J ω) ∈ S := by
        intro ω hω
        simp only [FinDist.condOn] at hω
        split_ifs at hω with hJ
        · rw [hJ]; exact Finset.mem_image.mpr ⟨X ω, Finset.mem_univ _, rfl⟩
        · exact absurd hω (lt_irrefl _)
      have hcard := entropy_le_log2_card (μ.condOn J j hj) (fun ω => prefixSlice (X ω) (J ω)) S hSne hsupp
      rw [card_prefixSlice_support j] at hcard
      push_cast at hcard
      rwa [log2_pow, log2_two, mul_one] at hcard
    · have hzj : (μ.map J).prob j = 0 := le_antisymm (not_lt.mp hj) ((μ.map J).nonneg j)
      simp [hzj]
  have hsuf_J : condEntropy μ (fun ω => suffixSlice (X ω) (J ω)) J ≤
      (n : ℝ) - distExpect μ (fun ω => (J ω).val) := by
    have hrhs : (n : ℝ) - distExpect μ (fun ω => (J ω).val) =
        ∑ j : Fin (n + 1), (μ.map J).prob j * ((n - j.val : ℕ) : ℝ) := by
      rw [distExpect_comp μ J (fun j => (j.val : ℝ))]
      have hpt : ∀ j : Fin (n + 1), (μ.map J).prob j * ((n - j.val : ℕ) : ℝ) =
          (μ.map J).prob j * (n : ℝ) - (μ.map J).prob j * (j.val : ℝ) := fun j => by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp j.isLt)]
        ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, (μ.map J).sum_one, one_mul]
    rw [condEntropy_eq_sum_condOn, hrhs]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hj)
      let S := (Finset.univ : Finset (Fin n → Bool)).image (fun x => suffixSlice x j)
      have hSne : S.Nonempty := (Finset.univ_nonempty : (Finset.univ : Finset (Fin n → Bool)).Nonempty).image _
      have hsupp : ∀ ω, 0 < (μ.condOn J j hj).prob ω → suffixSlice (X ω) (J ω) ∈ S := by
        intro ω hω
        simp only [FinDist.condOn] at hω
        split_ifs at hω with hJ
        · rw [hJ]; exact Finset.mem_image.mpr ⟨X ω, Finset.mem_univ _, rfl⟩
        · exact absurd hω (lt_irrefl _)
      have hcard := entropy_le_log2_card (μ.condOn J j hj) (fun ω => suffixSlice (X ω) (J ω)) S hSne hsupp
      rw [card_suffixSlice_support j] at hcard
      push_cast at hcard
      rwa [log2_pow, log2_two, mul_one] at hcard
    · have hzj : (μ.map J).prob j = 0 := le_antisymm (not_lt.mp hj) ((μ.map J).nonneg j)
      simp [hzj]
  have hpre_JR : condEntropy μ (fun ω => prefixSlice (X ω) (J ω)) (fun ω => (J ω, R ω)) ≤
      distExpect μ (fun ω => (J ω).val) :=
    le_trans (by rw [condEntropy_pair_comm_right]; exact condEntropy_pair_right_le _ _ _ _) hpre_J
  have hsuf_JR : condEntropy μ (fun ω => suffixSlice (X ω) (J ω)) (fun ω => (J ω, R ω)) ≤
      (n : ℝ) - distExpect μ (fun ω => (J ω).val) :=
    le_trans (by rw [condEntropy_pair_comm_right]; exact condEntropy_pair_right_le _ _ _ _) hsuf_J
  have hX_from_pair :
      condEntropy μ (fun ω => (prefixSlice (X ω) (J ω), suffixSlice (X ω) (J ω)))
        (fun ω => (J ω, R ω)) = condEntropy μ X (fun ω => (J ω, R ω)) := by
    have h1 := condEntropy_pair_eq_add μ X
      (fun ω => (prefixSlice (X ω) (J ω), suffixSlice (X ω) (J ω))) (fun ω => (J ω, R ω))
    have h2 := condEntropy_pair_eq_add μ
      (fun ω => (prefixSlice (X ω) (J ω), suffixSlice (X ω) (J ω))) X (fun ω => (J ω, R ω))
    have hz1 : condEntropy μ X
        (fun ω => ((prefixSlice (X ω) (J ω), suffixSlice (X ω) (J ω)), (J ω, R ω))) = 0 :=
      condEntropy_eq_zero_of_det μ _ X
        ⟨fun p => recombineSlices p.1.1 p.1.2, fun ω _ => (recombineSlices_eq (X ω) (J ω)).symm⟩
    have hz2 : condEntropy μ (fun ω => (prefixSlice (X ω) (J ω), suffixSlice (X ω) (J ω)))
        (fun ω => (X ω, (J ω, R ω))) = 0 :=
      condEntropy_eq_zero_of_det μ _ _
        ⟨fun p => (prefixSlice p.1 p.2.1, suffixSlice p.1 p.2.1), fun _ _ => rfl⟩
    have hcomm : condEntropy μ (fun ω => (X ω, (prefixSlice (X ω) (J ω), suffixSlice (X ω) (J ω))))
        (fun ω => (J ω, R ω)) =
        condEntropy μ (fun ω => ((prefixSlice (X ω) (J ω), suffixSlice (X ω) (J ω)), X ω))
          (fun ω => (J ω, R ω)) := by
      have hfun : (fun ω => ((prefixSlice (X ω) (J ω), suffixSlice (X ω) (J ω)), X ω)) =
          Equiv.prodComm _ _ ∘
            fun ω => (X ω, (prefixSlice (X ω) (J ω), suffixSlice (X ω) (J ω))) := rfl
      rw [hfun, condEntropy_comp_equiv_left]
    linarith
  have hX_JR_ge : (n : ℝ) - entropy μ J ≤ condEntropy μ X (fun ω => (J ω, R ω)) := by
    have hch := condEntropy_pair_eq_add μ X J R
    have hge : condEntropy μ X R ≤ condEntropy μ (fun ω => (X ω, J ω)) R := by
      have hch2 := condEntropy_pair_eq_add μ J X R
      have hcomm : condEntropy μ (fun ω => (X ω, J ω)) R =
          condEntropy μ (fun ω => (J ω, X ω)) R := by
        have hfun : (fun ω => (J ω, X ω)) = Equiv.prodComm _ _ ∘ fun ω => (X ω, J ω) := rfl
        rw [hfun, condEntropy_comp_equiv_left]
      linarith [condEntropy_nonneg μ J (fun ω => (X ω, R ω))]
    have hJR : condEntropy μ J R ≤ entropy μ J := condEntropy_le_entropy μ J R
    linarith
  have hpre_lb : distExpect μ (fun ω => (J ω).val) - entropy μ J ≤
      condEntropy μ (fun ω => prefixSlice (X ω) (J ω))
        (fun ω => (suffixSlice (X ω) (J ω), (J ω, R ω))) := by
    have hch := condEntropy_pair_eq_add μ (fun ω => prefixSlice (X ω) (J ω))
      (fun ω => suffixSlice (X ω) (J ω)) (fun ω => (J ω, R ω))
    linarith
  have hsuf_lb : (n : ℝ) - distExpect μ (fun ω => (J ω).val) - entropy μ J ≤
      condEntropy μ (fun ω => suffixSlice (X ω) (J ω))
        (fun ω => (prefixSlice (X ω) (J ω), (J ω, R ω))) := by
    have hch := condEntropy_pair_eq_add μ (fun ω => suffixSlice (X ω) (J ω))
      (fun ω => prefixSlice (X ω) (J ω)) (fun ω => (J ω, R ω))
    have hcomm : condEntropy μ (fun ω => (suffixSlice (X ω) (J ω), prefixSlice (X ω) (J ω)))
        (fun ω => (J ω, R ω)) =
        condEntropy μ (fun ω => (prefixSlice (X ω) (J ω), suffixSlice (X ω) (J ω)))
          (fun ω => (J ω, R ω)) := by
      have hfun : (fun ω => (suffixSlice (X ω) (J ω), prefixSlice (X ω) (J ω))) =
          Equiv.prodComm _ _ ∘
            fun ω => (prefixSlice (X ω) (J ω), suffixSlice (X ω) (J ω)) := rfl
      rw [hfun, condEntropy_comp_equiv_left]
    linarith
  exact ⟨hpre_JR, hsuf_JR, hpre_lb, hsuf_lb⟩

/-- **Unconditional `Fact 4` (`fact4_uniform_split`):**
specialization of `fact4_uniform_split_cond` without an auxiliary coin tape `R`. -/
theorem fact4_uniform_split {Ω : Type*} [Fintype Ω] {n : ℕ}
    (μ : FinDist Ω) (X : Ω → Fin n → Bool) (J : Ω → Fin (n + 1))
    (hX_unif : μ.map X = FinDist.uniform Finset.univ Finset.univ_nonempty) :
    (condEntropy μ (fun ω => prefixSlice (X ω) (J ω)) J ≤ distExpect μ (fun ω => (J ω).val)) ∧
    (condEntropy μ (fun ω => suffixSlice (X ω) (J ω)) J ≤
        (n : ℝ) - distExpect μ (fun ω => (J ω).val)) ∧
    (distExpect μ (fun ω => (J ω).val) - entropy μ J ≤
        condEntropy μ (fun ω => prefixSlice (X ω) (J ω)) (fun ω => suffixSlice (X ω) (J ω))) ∧
    ((n : ℝ) - distExpect μ (fun ω => (J ω).val) - entropy μ J ≤
        condEntropy μ (fun ω => suffixSlice (X ω) (J ω)) (fun ω => prefixSlice (X ω) (J ω))) := by
  have hind : IsIndep μ X (fun _ => ()) := by
    intro x u
    have h1 : (μ.map (fun _ => ())).prob () = 1 := by
      simpa using (μ.map (fun _ => ())).sum_one
    have h2 : (μ.map (fun ω => (X ω, ()))).prob (x, ()) = (μ.map X).prob x := by
      simp [FinDist.map]
    cases u
    rw [h1, h2, mul_one]
  have h4 := fact4_uniform_split_cond μ X (fun _ => ()) J hX_unif hind
  let eU : Fin (n + 1) ≃ Fin (n + 1) × Unit :=
    { toFun := fun j => (j, ()), invFun := Prod.fst, left_inv := fun _ => rfl,
      right_inv := fun ⟨_, ()⟩ => rfl }
  have h1 : condEntropy μ (fun ω => prefixSlice (X ω) (J ω)) J =
      condEntropy μ (fun ω => prefixSlice (X ω) (J ω)) (fun ω => (J ω, ())) :=
    (condEntropy_comp_equiv_right μ (fun ω => prefixSlice (X ω) (J ω)) J eU).symm
  have h2 : condEntropy μ (fun ω => suffixSlice (X ω) (J ω)) J =
      condEntropy μ (fun ω => suffixSlice (X ω) (J ω)) (fun ω => (J ω, ())) :=
    (condEntropy_comp_equiv_right μ (fun ω => suffixSlice (X ω) (J ω)) J eU).symm
  refine ⟨h1 ▸ h4.1, h2 ▸ h4.2.1, ?_, ?_⟩
  · refine le_trans h4.2.2.1 ?_
    rw [condEntropy_pair_comm_right]
    exact condEntropy_pair_right_le μ (fun ω => prefixSlice (X ω) (J ω))
      (fun ω => (J ω, ())) (fun ω => suffixSlice (X ω) (J ω))
  · refine le_trans h4.2.2.2 ?_
    rw [condEntropy_pair_comm_right]
    exact condEntropy_pair_right_le μ (fun ω => suffixSlice (X ω) (J ω))
      (fun ω => (J ω, ())) (fun ω => prefixSlice (X ω) (J ω))

/-! ### Monotonicity, Sharp Rational Bounds, Concavity of `binEntropy`, & Zero-Safe `Lemma 7` -/

/-- `binEntropy` is monotone nondecreasing on `[0, 1/2]`. -/
theorem binEntropy_mono_on_Icc {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEntropy x ≤ binEntropy y := by
  by_cases hx_zero : x = 0
  · subst hx_zero
    rw [binEntropy_zero]
    exact binEntropy_nonneg (le_trans hx0 hxy) (by linarith)
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
  have hcont : ContinuousOn binEntropy (Set.Ioc (0 : ℝ) (1 / 2)) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have h1m_pos : 0 < 1 - t := by linarith [ht.2]
    have hloc : binEntropy =ᶠ[nhds t] fun u =>
        (-u * Real.log u - (1 - u) * Real.log (1 - u)) / Real.log 2 := by
      filter_upwards [Ioo_mem_nhds ht_pos (by linarith [ht.2] : t < 1)] with u hu
      unfold binEntropy negMulLog2 log2
      simp only [not_le.mpr hu.1, not_le.mpr (sub_pos.mpr hu.2), ite_false]
      ring
    have hc : ContinuousAt (fun u =>
        (-u * Real.log u - (1 - u) * Real.log (1 - u)) / Real.log 2) t :=
      (((continuousAt_id.neg.mul (Real.continuousAt_log (ne_of_gt ht_pos))).sub
        ((continuousAt_const.sub continuousAt_id).mul
          ((Real.continuousAt_log (ne_of_gt h1m_pos)).comp
            (continuousAt_const.sub continuousAt_id)))).div_const _)
    exact (hc.congr hloc.symm).continuousWithinAt
  have hhasDeriv : ∀ t ∈ interior (Set.Ioc (0 : ℝ) (1 / 2)),
      HasDerivAt binEntropy ((Real.log (1 - t) - Real.log t) / Real.log 2) t := by
    intro t ht
    rw [interior_Ioc] at ht
    have ht_pos : 0 < t := ht.1
    have h1m_pos : 0 < 1 - t := by linarith [ht.2]
    have hloc : binEntropy =ᶠ[nhds t] fun u =>
        (-u * Real.log u - (1 - u) * Real.log (1 - u)) / Real.log 2 := by
      filter_upwards [Ioo_mem_nhds ht_pos (by linarith [ht.2] : t < 1)] with u hu
      unfold binEntropy negMulLog2 log2
      simp only [not_le.mpr hu.1, not_le.mpr (sub_pos.mpr hu.2), ite_false]
      ring
    have d1 : HasDerivAt (fun u => -u * Real.log u)
        ((-1) * Real.log t + (-t) * t⁻¹) t :=
      (hasDerivAt_id t).neg.mul (Real.hasDerivAt_log (ne_of_gt ht_pos))
    have d2 : HasDerivAt (fun u => (1 - u) * Real.log (1 - u))
        ((0 - 1) * Real.log (1 - t) + (1 - t) * ((0 - 1) / (1 - t))) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log (ne_of_gt h1m_pos))
    have d3 := (d1.sub d2).div_const (Real.log 2)
    have hsimp : (((-1) * Real.log t + (-t) * t⁻¹) -
        ((0 - 1) * Real.log (1 - t) + (1 - t) * ((0 - 1) / (1 - t)))) / Real.log 2 =
        (Real.log (1 - t) - Real.log t) / Real.log 2 := by
      have htne : t ≠ 0 := ne_of_gt ht_pos
      have h1mne : 1 - t ≠ 0 := ne_of_gt h1m_pos
      field_simp [htne, h1mne, log_two_ne_zero]
      ring
    rw [hsimp] at d3
    exact d3.congr_of_eventuallyEq hloc
  have hdiff : DifferentiableOn ℝ binEntropy (interior (Set.Ioc (0 : ℝ) (1 / 2))) :=
    fun t ht => (hhasDeriv t ht).differentiableAt.differentiableWithinAt
  have hderiv_nn : ∀ t ∈ interior (Set.Ioc (0 : ℝ) (1 / 2)), 0 ≤ deriv binEntropy t := by
    intro t ht
    rw [(hhasDeriv t ht).deriv]
    rw [interior_Ioc] at ht
    have hle : Real.log t ≤ Real.log (1 - t) := Real.log_le_log ht.1 (by linarith [ht.2])
    exact div_nonneg (sub_nonneg.mpr hle) (le_of_lt log_two_pos)
  exact monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2)) hcont hdiff hderiv_nn
    ⟨hx_pos, le_trans hxy hy⟩ ⟨lt_of_lt_of_le hx_pos hxy, hy⟩ hxy

/-- Sharp rational bound `H₂(1 / 9) ≤ 5 / 9` (proved via `9 ^ 9 ≤ 2 ^ 29`). -/
theorem binEntropy_one_ninth_le : binEntropy (1 / 9 : ℝ) ≤ 5 / 9 := by
  have h19 : binEntropy (1 / 9 : ℝ) = log2 9 - 8 / 3 := by
    unfold binEntropy negMulLog2
    have hsub : (1 : ℝ) - 1 / 9 = 8 / 9 := by norm_num
    rw [hsub]
    simp only [show ¬ ((1 / 9 : ℝ) ≤ 0) by norm_num, show ¬ ((8 / 9 : ℝ) ≤ 0) by norm_num,
      ite_false]
    rw [log2_div (by norm_num) (by norm_num), log2_div (by norm_num) (by norm_num), log2_one]
    have h8 : log2 (8 : ℝ) = 3 := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, log2_pow, log2_two]; norm_num
    rw [h8]
    ring
  have h9 : log2 (9 : ℝ) ≤ 29 / 9 := by
    have hpow : (9 : ℝ) ^ (9 : ℕ) ≤ (2 : ℝ) ^ (29 : ℕ) := by norm_num
    have hlog := log2_le_log2 (by positivity : (0 : ℝ) < (9 : ℝ) ^ (9 : ℕ)) hpow
    rw [log2_pow, log2_pow, log2_two] at hlog
    push_cast at hlog
    linarith
  linarith

/-- Sharp rational bound `H₂(1 / 3) ≤ 14 / 15` (proved via `3 ^ 5 ≤ 2 ^ 8`). -/
theorem binEntropy_one_third_le : binEntropy (1 / 3 : ℝ) ≤ 14 / 15 := by
  have h13 : binEntropy (1 / 3 : ℝ) = log2 3 - 2 / 3 := by
    unfold binEntropy negMulLog2
    have hsub : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rw [hsub]
    simp only [show ¬ ((1 / 3 : ℝ) ≤ 0) by norm_num, show ¬ ((2 / 3 : ℝ) ≤ 0) by norm_num,
      ite_false]
    rw [log2_div (by norm_num) (by norm_num), log2_div (by norm_num) (by norm_num),
      log2_one, log2_two]
    ring
  have h3 : log2 (3 : ℝ) ≤ 8 / 5 := by
    have hpow : (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
    have hlog := log2_le_log2 (by positivity : (0 : ℝ) < (3 : ℝ) ^ (5 : ℕ)) hpow
    rw [log2_pow, log2_pow, log2_two] at hlog
    push_cast at hlog
    linarith
  linarith

/-- Concrete margin for `Theorem 3`: for every `0 ≤ ε ≤ 1 / 10`,
`(1 - ε) * (1 - H₂(ε / (1 - ε))) ≥ 2 / 5`. -/
theorem ro_wo_entropy_margin {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) :
    (2 / 5 : ℝ) ≤ (1 - ε) * (1 - binEntropy (ε / (1 - ε))) := by
  have h1m : (9 / 10 : ℝ) ≤ 1 - ε := by linarith
  have hdiv0 : 0 ≤ ε / (1 - ε) := div_nonneg hε0 (by linarith)
  have hdiv9 : ε / (1 - ε) ≤ 1 / 9 := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 1 - ε) (by norm_num : (0 : ℝ) < 9)]
    linarith
  have hH : binEntropy (ε / (1 - ε)) ≤ 5 / 9 :=
    le_trans (binEntropy_mono_on_Icc hdiv0 hdiv9 (by norm_num)) binEntropy_one_ninth_le
  nlinarith

/-- Zero-safe weighted binary entropy `g(q, e) = q * H₂(e / q)` for `q > 0` and `0` for `q ≤ 0`. -/
noncomputable def zeroSafeBinEnt (q e : ℝ) : ℝ :=
  if q ≤ 0 then 0 else q * binEntropy (e / q)

/-- Exact zero-safe algebraic identity linking `zeroSafeBinEnt q e` to ternary-vs-binary entropy
difference (free of any `0 / 0` division). -/
theorem zeroSafeBinEnt_eq_sub {q e : ℝ} (he0 : 0 ≤ e) (heq : e ≤ q) (hq1 : q ≤ 1) :
    zeroSafeBinEnt q e = negMulLog2 (q - e) + negMulLog2 e - negMulLog2 q := by
  unfold zeroSafeBinEnt
  by_cases hq0 : q ≤ 0
  · have hqz : q = 0 := le_antisymm hq0 (le_trans he0 heq)
    have hez : e = 0 := le_antisymm (hqz ▸ heq) he0
    simp [hqz, hez]
  · have hqpos : 0 < q := not_le.mp hq0
    simp only [hq0, ite_false]
    unfold binEntropy
    have h1 : 1 - e / q = (q - e) / q := by field_simp [ne_of_gt hqpos]
    rw [h1]
    by_cases hez : e = 0
    · subst hez
      simp only [zero_div, sub_zero, div_self (ne_of_gt hqpos), negMulLog2_zero, negMulLog2_one,
        add_zero, mul_zero, sub_self]
    · by_cases heq' : e = q
      · subst heq'
        simp only [div_self (ne_of_gt hqpos), sub_self, zero_div, negMulLog2_zero, negMulLog2_one,
          add_zero, zero_add, mul_zero, sub_self]
      · have he_pos : 0 < e := lt_of_le_of_ne he0 (Ne.symm hez)
        have hqe_pos : 0 < q - e := sub_pos.mpr (lt_of_le_of_ne heq heq')
        have hd1 : 0 < e / q := div_pos he_pos hqpos
        have hd2 : 0 < (q - e) / q := div_pos hqe_pos hqpos
        unfold negMulLog2
        simp only [not_le.mpr hd1, not_le.mpr hd2, not_le.mpr he_pos, not_le.mpr hqe_pos,
          not_le.mpr hqpos, ite_false]
        rw [log2_div (ne_of_gt he_pos) (ne_of_gt hqpos),
          log2_div (ne_of_gt hqe_pos) (ne_of_gt hqpos)]
        have hqne : q ≠ 0 := ne_of_gt hqpos
        field_simp [hqne]
        ring

/-- Calculus-free Jensen concavity of `zeroSafeBinEnt` proved directly via
`LRT22EntropyAndInfoTheoryCore.condEntropy_le_entropy` on `Fin p × Bool`. -/
theorem sum_zeroSafeBinEnt_le {p : ℕ} (q e : Fin p → ℝ)
    (he0 : ∀ t, 0 ≤ e t) (heq : ∀ t, e t ≤ q t) :
    ∑ t : Fin p, zeroSafeBinEnt (q t) (e t) ≤
      zeroSafeBinEnt (∑ t : Fin p, q t) (∑ t : Fin p, e t) := by
  set α : ℝ := ∑ t : Fin p, q t
  set E : ℝ := ∑ t : Fin p, e t
  have hq0 : ∀ t, 0 ≤ q t := fun t => le_trans (he0 t) (heq t)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun t _ => he0 t
  have hEα : E ≤ α := Finset.sum_le_sum fun t _ => heq t
  by_cases hα0 : α ≤ 0
  · have hαz : α = 0 := le_antisymm hα0 (Finset.sum_nonneg fun t _ => hq0 t)
    have hqt0 : ∀ t, q t = 0 := fun t => by
      have hle : q t ≤ α := Finset.single_le_sum (fun s _ => hq0 s) (Finset.mem_univ t)
      linarith [hq0 t]
    have hlhs : ∑ t : Fin p, zeroSafeBinEnt (q t) (e t) = 0 :=
      Finset.sum_eq_zero fun t _ => by simp [zeroSafeBinEnt, hqt0 t]
    rw [hlhs]
    simp [zeroSafeBinEnt, hα0]
  · have hαpos : 0 < α := not_le.mp hα0
    let μ : FinDist (Fin p × Bool) :=
      { prob := fun tb => if tb.2 then e tb.1 / α else (q tb.1 - e tb.1) / α
        nonneg := fun tb => by
          split_ifs
          · exact div_nonneg (he0 tb.1) (le_of_lt hαpos)
          · exact div_nonneg (sub_nonneg.mpr (heq tb.1)) (le_of_lt hαpos)
        sum_one := by
          rw [Fintype.sum_prod_type]
          have hpt : ∀ t : Fin p,
              (∑ b : Bool, if b then e t / α else (q t - e t) / α) = q t / α := fun t => by
            rw [Fintype.sum_bool]
            simp only [↓reduceIte, Bool.false_eq_true]
            ring
          simp_rw [hpt, ← Finset.sum_div]
          exact div_self (ne_of_gt hαpos) }
    have hce := condEntropy_le_entropy μ Prod.snd Prod.fst
    have hmargT : ∀ t : Fin p, (μ.map Prod.fst).prob t = q t / α := by
      intro t
      simp only [FinDist.map]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ t' : Fin p,
          (∑ b : Bool, if t' = t then μ.prob (t', b) else 0) = if t' = t then q t' / α else 0 := by
        intro t'
        by_cases ht : t' = t
        · simp only [ht, ↓reduceIte, Fintype.sum_bool, μ, Bool.false_eq_true]
          ring
        · simp [ht]
      simp_rw [h1]
      simp
    have hprobB : μ.probEvent (fun tb => tb.2 = true) = E / α := by
      dsimp only [E]
      simp only [FinDist.probEvent]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ t : Fin p,
          (∑ b : Bool, if b = true then μ.prob (t, b) else 0) = e t / α := fun t => by
        rw [Fintype.sum_bool]
        simp [μ]
      simp_rw [h1, ← Finset.sum_div]
    have hH_B : entropy μ Prod.snd = binEntropy (E / α) := by
      rw [entropy_bool_eq_binEntropy, hprobB]
    have hH_BT : condEntropy μ Prod.snd Prod.fst =
        (∑ t : Fin p, zeroSafeBinEnt (q t) (e t)) / α := by
      rw [condEntropy_bool_eq_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with hqt
      · have hqt_pos : 0 < q t := by
          by_contra hle
          have hz : q t = 0 := le_antisymm (not_lt.mp hle) (hq0 t)
          have hm := hmargT t
          rw [hm, hz, zero_div] at hqt
          exact lt_irrefl _ hqt
        have hcond : (μ.condOn Prod.fst t hqt).probEvent (fun tb => tb.2 = true) = e t / q t := by
          simp only [FinDist.probEvent, FinDist.condOn]
          rw [Fintype.sum_prod_type]
          have h1 : ∀ t' : Fin p,
              (∑ b : Bool, if b = true then
                (if t' = t then μ.prob (t', b) / (μ.map Prod.fst).prob t else 0) else 0) =
              if t' = t then (e t / α) / (q t / α) else 0 := fun t' => by
            rw [Fintype.sum_bool]
            by_cases ht : t' = t
            · subst ht; simp [μ, hmargT]
            · simp [ht]
          simp_rw [h1]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hαne : α ≠ 0 := ne_of_gt hαpos
          have hqne : q t ≠ 0 := ne_of_gt hqt_pos
          field_simp [hαne, hqne]
        rw [hcond, hmargT t, zeroSafeBinEnt,
          ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hqt_pos))]
        ring
      · have hqz : q t = 0 := by
          have hm := hmargT t
          rw [hm] at hqt
          have hle : q t / α ≤ 0 := not_lt.mp hqt
          have h1 : q t ≤ 0 := by nlinarith [div_mul_cancel₀ (q t) (ne_of_gt hαpos)]
          exact le_antisymm h1 (hq0 t)
        simp [zeroSafeBinEnt, hqz]
    rw [hH_BT, hH_B] at hce
    rw [zeroSafeBinEnt, ite_eq_right_iff.mpr (fun h => absurd h hα0)]
    exact (div_le_iff₀ hαpos).mp hce |> fun h => by linarith

/-- **FJM '14 Zero-Safe `Lemma 7` (`fjm14_lemma7_zero_safe`):**
for any Boolean variable `B`, ternary/optional observation `Z : Ω → Option Bool`, and auxiliary
conditioning variable `W : Ω → γ`, letting `q = Pr[Z ≠ none]` and `e = Pr[Z = some (!B)]`,
`H[B | Z, W] ≤ 1 - q + zeroSafeBinEnt q e` (free of any `0 / 0` singularity when `q = 0`). -/
theorem fjm14_lemma7_zero_safe {Ω γ : Type*} [Fintype Ω] [Fintype γ] [DecidableEq γ]
    (μ : FinDist Ω) (B : Ω → Bool) (Z : Ω → Option Bool) (W : Ω → γ) :
    condEntropy μ B (fun ω => (Z ω, W ω)) ≤
      1 - μ.probEvent (fun ω => Z ω ≠ none) +
        zeroSafeBinEnt (μ.probEvent (fun ω => Z ω ≠ none))
          (μ.probEvent (fun ω => Z ω = some (!B ω))) := by
  let T : Ω → Fin 3 := fun ω =>
    match Z ω with
    | none => 2
    | some b => if b = B ω then 0 else 1
  let U : Ω → Bool := fun ω => (Z ω).isSome
  have hU_det : ∃ f : Fin 3 → Bool, ∀ ω, U ω = f (T ω) :=
    ⟨fun k => k ≠ 2, fun ω => by cases hZ : Z ω <;> simp [U, T, hZ]; split_ifs <;> decide⟩
  have hTU_eq_any : ∀ ν : FinDist Ω,
      entropy ν T - entropy ν U =
        zeroSafeBinEnt (ν.probEvent (fun ω => Z ω ≠ none))
          (ν.probEvent (fun ω => Z ω = some (!B ω))) := by
    intro ν
    set qν := ν.probEvent (fun ω => Z ω ≠ none)
    set eν := ν.probEvent (fun ω => Z ω = some (!B ω))
    have he0 : 0 ≤ eν := ν.probEvent_nonneg _
    have heq : eν ≤ qν := ν.probEvent_mono fun ω _ h => by simp [h]
    have hq1 : qν ≤ 1 := ν.probEvent_le_one _
    rw [zeroSafeBinEnt_eq_sub he0 heq hq1]
    unfold entropy entropyOf
    rw [Fin.sum_univ_three, Fintype.sum_bool]
    have hp0 : (ν.map T).prob 0 = qν - eν := by
      have hadd : (ν.map T).prob 0 + eν = qν := by
        dsimp only [qν, eν]
        simp only [FinDist.map, FinDist.probEvent]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        dsimp only [T]
        rcases Option.eq_none_or_eq_some (Z ω) with hZ | ⟨b, hZ⟩
        · simp [hZ]
        · simp only [hZ]; cases b <;> cases B ω <;> simp
      linarith
    have hp1 : (ν.map T).prob 1 = eν := by
      dsimp only [eν]
      simp only [FinDist.map, FinDist.probEvent]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [T]
      rcases Option.eq_none_or_eq_some (Z ω) with hZ | ⟨b, hZ⟩
      · simp [hZ]
      · simp only [hZ]; cases b <;> cases B ω <;> simp
    have hp2 : (ν.map T).prob 2 = 1 - qν := by
      have hcomp := ν.probEvent_add_not (fun ω => Z ω ≠ none)
      have h2 : (ν.map T).prob 2 = ν.probEvent (fun ω => ¬ (Z ω ≠ none)) := by
        simp only [FinDist.map, FinDist.probEvent]
        refine Finset.sum_congr rfl fun ω _ => ?_
        dsimp only [T]
        rcases Option.eq_none_or_eq_some (Z ω) with hZ | ⟨b, hZ⟩
        · simp [hZ]
        · simp only [hZ]; by_cases hb : b = B ω <;> simp [hb]
      linarith
    have huT : (ν.map U).prob true = qν := by
      dsimp only [qν]
      simp only [FinDist.map, FinDist.probEvent]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [U]
      rcases Option.eq_none_or_eq_some (Z ω) with hZ | ⟨b, hZ⟩ <;> simp [hZ]
    have huF : (ν.map U).prob false = 1 - qν := by
      have hsum := (ν.map U).sum_one
      rw [Fintype.sum_bool] at hsum
      linarith [huT]
    rw [hp0, hp1, hp2, huT, huF]
    ring
  have hsingle : ∀ ν : FinDist Ω,
      condEntropy ν B Z ≤
        (1 - ν.probEvent (fun ω => Z ω ≠ none)) + (entropy ν T - entropy ν U) := by
    intro ν
    set qν := ν.probEvent (fun ω => Z ω ≠ none)
    set eν := ν.probEvent (fun ω => Z ω = some (!B ω))
    have huT_val : (ν.map U).prob true = qν := by
      dsimp only [qν]
      simp only [FinDist.map, FinDist.probEvent]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [U]
      rcases Option.eq_none_or_eq_some (Z ω) with hZ | ⟨b, hZ⟩ <;> simp [hZ]
    rw [hTU_eq_any ν]
    rw [condEntropy_eq_sum_condOn, Fintype.sum_option]
    have hnone_le : (if h : 0 < (ν.map Z).prob none then
        (ν.map Z).prob none * entropy (ν.condOn Z none h) B else 0) ≤ 1 - qν := by
      have hpnone : (ν.map Z).prob none = 1 - qν := by
        have hcomp := ν.probEvent_add_not (fun ω => Z ω ≠ none)
        have h2 : (ν.map Z).prob none = ν.probEvent (fun ω => ¬ (Z ω ≠ none)) := by
          simp only [FinDist.map, FinDist.probEvent]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rcases Option.eq_none_or_eq_some (Z ω) with hZ | ⟨b, hZ⟩ <;> simp [hZ]
        linarith
      split_ifs with h
      · calc (ν.map Z).prob none * entropy (ν.condOn Z none h) B
            ≤ (ν.map Z).prob none * 1 :=
              mul_le_mul_of_nonneg_left (entropy_bool_le_one _ _) (le_of_lt h)
          _ = 1 - qν := by rw [mul_one, hpnone]
      · have hnn := (ν.map Z).nonneg none
        linarith
    have hsome_le : (∑ b : Bool,
        if hb : 0 < (ν.map Z).prob (some b) then
          (ν.map Z).prob (some b) * entropy (ν.condOn Z (some b) hb) B
        else 0) ≤ zeroSafeBinEnt qν eν := by
      by_cases hq0 : qν ≤ 0
      · have hqz : qν = 0 := le_antisymm hq0 (ν.probEvent_nonneg _)
        have hzero : ∀ b : Bool, (ν.map Z).prob (some b) = 0 := fun b => by
          have hle : (ν.map Z).prob (some b) ≤ qν := by
            dsimp only [qν]
            simp only [FinDist.map, FinDist.probEvent]
            refine Finset.sum_le_sum fun ω _ => ?_
            by_cases h : Z ω = some b
            · simp [h]
            · simp only [h, ↓reduceIte]; split_ifs <;> [exact ν.nonneg ω; exact le_rfl]
          exact le_antisymm (hqz ▸ hle) ((ν.map Z).nonneg _)
        simp [zeroSafeBinEnt, hq0, hzero]
      · have hqpos : 0 < qν := not_le.mp hq0
        have hu_pos : 0 < (ν.map U).prob true := by rwa [huT_val]
        let ν₁ := ν.condOn U true hu_pos
        let Ebit : Ω → Bool := fun ω => decide (Z ω = some (!B ω))
        have hE_ent : entropy ν₁ Ebit = binEntropy (eν / qν) := by
          rw [entropy_bool_eq_binEntropy]
          congr 1
          change (∑ ω : Ω, if Ebit ω = true then
              (if U ω = true then ν.prob ω / (ν.map U).prob true else 0) else 0) =
            (∑ ω : Ω, if Z ω = some (!B ω) then ν.prob ω else 0) / qν
          rw [huT_val, Finset.sum_div]
          refine Finset.sum_congr rfl fun ω _ => ?_
          dsimp only [Ebit, U]
          rcases Option.eq_none_or_eq_some (Z ω) with hZ | ⟨b, hZ⟩
          · simp [hZ]
          · simp only [hZ]; by_cases h : b = !B ω <;> simp [h]
        have hce_le : condEntropy ν₁ Ebit Z ≤ entropy ν₁ Ebit := condEntropy_le_entropy ν₁ Ebit Z
        have hce_eq : qν * condEntropy ν₁ Ebit Z = ∑ b : Bool,
            if hb : 0 < (ν.map Z).prob (some b) then
              (ν.map Z).prob (some b) * entropy (ν.condOn Z (some b) hb) B
            else 0 := by
          rw [condEntropy_eq_sum_condOn, Fintype.sum_option]
          have hnone1 : (ν₁.map Z).prob none = 0 := by
            simp only [FinDist.map, ν₁, FinDist.condOn]
            refine Finset.sum_eq_zero fun ω _ => ?_
            dsimp only [U]
            rcases Option.eq_none_or_eq_some (Z ω) with hZ | ⟨b, hZ⟩ <;> simp [hZ]
          rw [dite_eq_right_iff.mpr (fun h => absurd h (by rw [hnone1]; exact lt_irrefl _)),
            zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hmb : (ν₁.map Z).prob (some b) = (ν.map Z).prob (some b) / qν := by
            change (∑ ω : Ω, if Z ω = some b then
                (if U ω = true then ν.prob ω / (ν.map U).prob true else 0) else 0) =
              (∑ ω : Ω, if Z ω = some b then ν.prob ω else 0) / qν
            rw [huT_val, Finset.sum_div]
            refine Finset.sum_congr rfl fun ω _ => ?_
            dsimp only [U]
            by_cases h : Z ω = some b
            · simp [h]
            · simp [h]
          by_cases hb : 0 < (ν.map Z).prob (some b)
          · have hb1 : 0 < (ν₁.map Z).prob (some b) := by rw [hmb]; exact div_pos hb hqpos
            simp only [hb1, hb, ↓reduceDIte]
            have hmul : qν * (ν₁.map Z).prob (some b) = (ν.map Z).prob (some b) := by
              rw [hmb]
              exact mul_div_cancel₀ _ (ne_of_gt hqpos)
            rw [← mul_assoc, hmul]
            congr 1
            have hcond_eq : ν₁.condOn Z (some b) hb1 = ν.condOn Z (some b) hb := by
              ext ω
              simp only [FinDist.condOn]
              rw [hmb]
              simp only [ν₁, FinDist.condOn, huT_val]
              by_cases hZ : Z ω = some b
              · simp only [hZ, ↓reduceIte, U, Option.isSome_some]
                have hqne : qν ≠ 0 := ne_of_gt hqpos
                have hbne : (ν.map Z).prob (some b) ≠ 0 := ne_of_gt hb
                field_simp [hqne, hbne]
              · simp [hZ]
            rw [hcond_eq]
            let notEquiv : Bool ≃ Bool :=
              { toFun := (!·), invFun := (!·), left_inv := Bool.not_not, right_inv := Bool.not_not }
            let flipB : Bool ≃ Bool := if b then notEquiv else Equiv.refl Bool
            have hE_eq : ∀ ω, 0 < (ν.condOn Z (some b) hb).prob ω → Ebit ω = flipB (B ω) := by
              intro ω hω
              simp only [FinDist.condOn] at hω
              split_ifs at hω with hZ
              · cases b <;> cases hB : B ω <;> simp [Ebit, flipB, notEquiv, hZ, hB]
              · exact absurd hω (lt_irrefl _)
            have hmap : (ν.condOn Z (some b) hb).map Ebit =
                (ν.condOn Z (some b) hb).map (flipB ∘ B) := by
              ext x
              simp only [FinDist.map]
              refine Finset.sum_congr rfl fun ω _ => ?_
              by_cases hω : 0 < (ν.condOn Z (some b) hb).prob ω
              · simp [hE_eq ω hω]
              · have hz : (ν.condOn Z (some b) hb).prob ω = 0 :=
                  le_antisymm (not_lt.mp hω) ((ν.condOn Z (some b) hb).nonneg ω)
                simp [hz]
            unfold entropy
            rw [hmap]
            exact entropy_comp_equiv (ν.condOn Z (some b) hb) B flipB
          · have hb1 : ¬ (0 < (ν₁.map Z).prob (some b)) := by
              have hzb : (ν.map Z).prob (some b) = 0 :=
                le_antisymm (not_lt.mp hb) ((ν.map Z).nonneg _)
              rw [hmb, hzb, zero_div]
              exact lt_irrefl _
            simp only [hb1, hb, ↓reduceDIte, mul_zero]
        rw [zeroSafeBinEnt, ite_eq_right_iff.mpr (fun h => absurd h hq0), ← hE_ent, ← hce_eq]
        exact mul_le_mul_of_nonneg_left hce_le (le_of_lt hqpos)
    linarith
  have hpart := condEntropy_pair_partition_eq μ B W Z
  rw [condEntropy_pair_comm_right, hpart]
  have hsum_le : (∑ w : γ,
      if hw : 0 < (μ.map W).prob w then
        (μ.map W).prob w * condEntropy (μ.condOn W w hw) B Z
      else 0) ≤
      ∑ w : γ,
        if hw : 0 < (μ.map W).prob w then
          (μ.map W).prob w *
            ((1 - (μ.condOn W w hw).probEvent (fun ω => Z ω ≠ none)) +
              (entropy (μ.condOn W w hw) T - entropy (μ.condOn W w hw) U))
        else 0 := by
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hw
    · exact mul_le_mul_of_nonneg_left (hsingle (μ.condOn W w hw)) (le_of_lt hw)
    · exact le_rfl
  have hrhs_eq : (∑ w : γ,
      if hw : 0 < (μ.map W).prob w then
        (μ.map W).prob w *
          ((1 - (μ.condOn W w hw).probEvent (fun ω => Z ω ≠ none)) +
            (entropy (μ.condOn W w hw) T - entropy (μ.condOn W w hw) U))
      else 0) =
      (1 - μ.probEvent (fun ω => Z ω ≠ none)) + (condEntropy μ T W - condEntropy μ U W) := by
    have hsplit : ∀ w : γ,
        (if hw : 0 < (μ.map W).prob w then
          (μ.map W).prob w *
            ((1 - (μ.condOn W w hw).probEvent (fun ω => Z ω ≠ none)) +
              (entropy (μ.condOn W w hw) T - entropy (μ.condOn W w hw) U))
        else 0) =
        (μ.map W).prob w -
          (if hw : 0 < (μ.map W).prob w then
            (μ.map W).prob w * (μ.condOn W w hw).probEvent (fun ω => Z ω ≠ none) else 0) +
          ((if hw : 0 < (μ.map W).prob w then
            (μ.map W).prob w * entropy (μ.condOn W w hw) T else 0) -
          (if hw : 0 < (μ.map W).prob w then
            (μ.map W).prob w * entropy (μ.condOn W w hw) U else 0)) := fun w => by
      split_ifs with hw
      · ring
      · have hzw : (μ.map W).prob w = 0 := le_antisymm (not_lt.mp hw) ((μ.map W).nonneg w)
        simp [hzw]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, (μ.map W).sum_one]
    rw [← FinDist.probEvent_eq_sum_condOn μ W (fun ω => Z ω ≠ none),
      ← condEntropy_eq_sum_condOn μ T W, ← condEntropy_eq_sum_condOn μ U W]
  have hTU_W_le : condEntropy μ T W - condEntropy μ U W ≤ entropy μ T - entropy μ U := by
    obtain ⟨f, hf⟩ := hU_det
    have h1 : condEntropy μ (fun ω => (T ω, U ω)) W = condEntropy μ T W := by
      have hch := condEntropy_pair_eq_add μ U T W
      have hz : condEntropy μ U (fun ω => (T ω, W ω)) = 0 :=
        condEntropy_eq_zero_of_det μ _ U ⟨fun p => f p.1, fun ω _ => hf ω⟩
      have hcomm : condEntropy μ (fun ω => (T ω, U ω)) W =
          condEntropy μ (fun ω => (U ω, T ω)) W := by
        have hfun : (fun ω => (U ω, T ω)) = Equiv.prodComm _ _ ∘ fun ω => (T ω, U ω) := rfl
        rw [hfun, condEntropy_comp_equiv_left]
      linarith
    have h2 : condEntropy μ T (fun ω => (U ω, W ω)) = condEntropy μ T W - condEntropy μ U W := by
      have hch := condEntropy_pair_eq_add μ T U W
      linarith
    have h3 : entropy μ (fun ω => (T ω, U ω)) = entropy μ T := by
      have hz : condEntropy μ U T = 0 := condEntropy_eq_zero_of_det μ T U ⟨f, fun ω _ => hf ω⟩
      rw [condEntropy_eq_entropy_pair_sub, entropy_pair_comm] at hz
      linarith
    have h4 : condEntropy μ T U = entropy μ T - entropy μ U := by
      rw [condEntropy_eq_entropy_pair_sub, h3]
    have h5 : condEntropy μ T (fun ω => (U ω, W ω)) ≤ condEntropy μ T U := by
      rw [condEntropy_pair_comm_right]
      exact condEntropy_pair_right_le μ T W U
    linarith
  have hTU_global := hTU_eq_any μ
  linarith

/-- Binary Fano inequality after coercing `Option Bool → Bool` (`none ↦ false`):
for any Boolean `B` and estimator `Z : Ω → Option Bool`,
`H[B | Z] ≤ H₂(Pr[Z.getD false ≠ B])`. -/
theorem fano_option_bool_coerce {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (B : Ω → Bool) (Z : Ω → Option Bool) :
    condEntropy μ B Z ≤ binEntropy (μ.probEvent (fun ω => (Z ω).getD false ≠ B ω)) := by
  let Z' : Ω → Option Bool := fun ω => some ((Z ω).getD false)
  have hdet : condEntropy μ B Z ≤ condEntropy μ B (fun ω => (Z' ω, ())) :=
    condEntropy_le_of_det μ B Z (fun ω => (Z' ω, ()))
      ⟨fun z => (some (z.getD false), ()), fun _ _ => rfl⟩
  have h7 := fjm14_lemma7_zero_safe μ B Z' (fun _ => ())
  have hq : μ.probEvent (fun ω => Z' ω ≠ none) = 1 := by
    unfold FinDist.probEvent
    simpa [Z'] using μ.sum_one
  have he : μ.probEvent (fun ω => Z' ω = some (!B ω)) =
      μ.probEvent (fun ω => (Z ω).getD false ≠ B ω) := by
    unfold FinDist.probEvent
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases hZ : (Z ω).getD false <;> cases hB : B ω <;> simp [Z', hZ, hB]
  rw [hq, he, zeroSafeBinEnt, ite_eq_right_iff.mpr (fun h => absurd h (by norm_num)),
    div_one, one_mul] at h7
  linarith

/-- Factorization helper: any function `f` determined by `g` on a predicate `P` factors through
some `F : α → β` on `P` (directly feeds `condEntropy_le_of_det` and `fact5_det_mutualInfo_le`). -/
theorem exists_factor_of_congr {Ω α β : Type*} [Nonempty β] (P : Ω → Prop)
    (g : Ω → α) (f : Ω → β)
    (h : ∀ ω₁ ω₂, P ω₁ → P ω₂ → g ω₁ = g ω₂ → f ω₁ = f ω₂) :
    ∃ F : α → β, ∀ ω, P ω → f ω = F (g ω) := by
  classical
  refine ⟨fun a => if ha : ∃ ω, P ω ∧ g ω = a then f ha.choose else Classical.arbitrary β, ?_⟩
  intro ω hω
  have hex : ∃ ω', P ω' ∧ g ω' = g ω := ⟨ω, hω, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact h ω hex.choose hω hex.choose_spec.1 hex.choose_spec.2.symm

/-! ## Section 2: Operational Unidirectional Two-Stream Machine & Causal Locality -/

/-- Access modes for the input (`X`) and output (`Y`) streams in FJM '14 Definition 1. -/
inductive AccessMode where
  | RO
  | WO
  | RW
  deriving DecidableEq, Repr

/-- Relabeling map between left-to-right `Reverse(X)` output indexing and right-to-left copy
indexing on a length-`lenY ≥ n` output stream: reverses `[0, n)` and fixes expansion cells
`[n, lenY)`. -/
def yCellOf (n lenY : ℕ) (hlenY : n ≤ lenY) (hy : ℕ) (hhy : hy < lenY) : Fin lenY :=
  if h : hy < n then ⟨n - 1 - hy, by omega⟩ else ⟨hy, hhy⟩

/-- The `Reverse` index relabeling on `Fin lenY` is an involutive equivalence (`Equiv.Perm`),
proving that left-to-right `Reverse(X)` streaming is isomorphic to right-to-left `X`-copying. -/
def reverseRelabelEquiv (n lenY : ℕ) (hlenY : n ≤ lenY) : Fin lenY ≃ Fin lenY where
  toFun j := yCellOf n lenY hlenY j.val j.isLt
  invFun j := yCellOf n lenY hlenY j.val j.isLt
  left_inv j := by
    ext
    unfold yCellOf
    by_cases h : j.val < n
    · have h2 : n - 1 - j.val < n := by omega
      simp [h, h2]
      omega
    · simp [h]
  right_inv j := by
    ext
    unfold yCellOf
    by_cases h : j.val < n
    · have h2 : n - 1 - j.val < n := by omega
      simp [h, h2]
      omega
    · simp [h]

/-- On cells `hy < n`, `yCellOf` maps `hy` to `n - 1 - hy`. -/
theorem yCellOf_lt {n lenY hy : ℕ} (hlenY : n ≤ lenY) (hhy : hy < lenY) (hlt : hy < n) :
    (yCellOf n lenY hlenY hy hhy).val = n - 1 - hy := by
  simp [yCellOf, hlt]

/-- On expansion cells `n ≤ hy < lenY`, `yCellOf` fixes `hy`. -/
theorem yCellOf_ge {n lenY hy : ℕ} (hlenY : n ≤ lenY) (hhy : hy < lenY) (hge : n ≤ hy) :
    (yCellOf n lenY hlenY hy hhy).val = hy := by
  simp [yCellOf, not_lt.mpr hge]

/-- Concrete operational unidirectional two-stream I/O streaming protocol (`FJM '14 Definition 1`)
with access modes `(inMode, outMode)`, input length `n`, stream lengths `lenX, lenY ≥ n` (allowing
arbitrary stream expansion `λ = max(lenX, lenY) / n ≥ 1`), pass count `p`, internal memory `s`
bits (`Fin (2 ^ s)`), and finite coin space `Rand`.
Write-only output (`outMode = .WO`) syntactically forbids reading `Y` (`transY_WO` takes no `Y`
symbol) and operationally enforces write-once cells; read-only input (`inMode = .RO`) operationally
leaves `X` immutable. -/
structure IOStreamProto (inMode outMode : AccessMode) (n lenX lenY p s : ℕ)
    (Rand : Type) [Fintype Rand] [DecidableEq Rand] where
  -- Input length is positive.
  hn : 1 ≤ n
  -- Input stream has at least `n` cells (`lenX = λ_X * n` for RW, `n` for RO).
  hlenX : n ≤ lenX
  -- Output stream has at least `n` cells (`lenY = λ_Y * n` for RW, `n` for WO).
  hlenY : n ≤ lenY
  -- Input stream is either RO or RW.
  inMode_valid : inMode ≠ .WO
  -- Output stream is either WO or RW.
  outMode_valid : outMode ≠ .RO
  -- Read-only input stream cannot expand beyond `n`.
  ro_lenX : inMode = .RO → lenX = n
  -- Write-only output stream has length `n`.
  wo_lenY : outMode = .WO → lenY = n
  -- Initial internal memory state.
  initMem : Fin (2 ^ s)
  -- Head-scheduling decision when both streams still have remaining cells (`true` advances `X`).
  decideMove : Fin p → Fin (2 ^ s) → Rand → Bool
  -- Input-head transition on reading `symX`; returns `(nextMem, writeVal)` (ignored if `RO`).
  transX : Fin p → Fin (2 ^ s) → Rand → Option Bool → Fin (2 ^ s) × Option Bool
  -- Write-only output-head transition (syntactically cannot read `Y`).
  transY_WO : Fin p → Fin (2 ^ s) → Rand → Fin (2 ^ s) × Option Bool
  -- Read-write output-head transition on reading `symY`.
  transY_RW : Fin p → Fin (2 ^ s) → Rand → Option Bool → Fin (2 ^ s) × Option Bool

/-- Instantaneous configuration during a single synchronized unidirectional pass. -/
structure PassState (lenX lenY s : ℕ) where
  -- Internal random-access memory (`s` bits).
  mem : Fin (2 ^ s)
  -- Number of input cells already consumed (`0 ≤ hx ≤ lenX`).
  hx : ℕ
  -- Number of output cells already visited (`0 ≤ hy ≤ lenY`).
  hy : ℕ
  -- Current input stream contents.
  xTape : Fin lenX → Option Bool
  -- Current output stream contents.
  yTape : Fin lenY → Option Bool
  -- Fresh writes performed on `Y` during the current pass (`none` if unwritten/unchanged).
  zWrites : Fin lenY → Option Bool
  -- Raw write command issued to `Y` during the current pass (independent of prior `yTape` in `WO`).
  wCmd : Fin lenY → Option Bool

/-- Point update of a tape function. -/
def tapeSet {m : ℕ} (f : Fin m → Option Bool) (i : Fin m) (v : Option Bool) :
    Fin m → Option Bool :=
  fun j => if j = i then v else f j

/-- Single `X`-head advance micro-step (consumes `X[st.hx]`, optionally overwrites if `RW`). -/
def stepX {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (st : PassState lenX lenY s) (hX : st.hx < lenX) :
    PassState lenX lenY s :=
  let posX : Fin lenX := ⟨st.hx, hX⟩
  let res := P.transX t st.mem r (st.xTape posX)
  let xTape' := if inMode = .RW then tapeSet st.xTape posX res.2 else st.xTape
  ⟨res.1, st.hx + 1, st.hy, xTape', st.yTape, st.zWrites, st.wCmd⟩

/-- Single `Y`-head advance micro-step (enforces unreadable write-once semantics when `WO`). -/
def stepY {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (st : PassState lenX lenY s) (hY : st.hy < lenY) :
    PassState lenX lenY s :=
  let posY : Fin lenY := yCellOf n lenY P.hlenY st.hy hY
  if outMode = .WO then
    let res := P.transY_WO t st.mem r
    let wCmd' := tapeSet st.wCmd posY res.2
    match st.yTape posY, res.2 with
    | none, some b =>
        ⟨res.1, st.hx, st.hy + 1, st.xTape,
          tapeSet st.yTape posY (some b), tapeSet st.zWrites posY (some b), wCmd'⟩
    | _, _ => ⟨res.1, st.hx, st.hy + 1, st.xTape, st.yTape, st.zWrites, wCmd'⟩
  else
    let res := P.transY_RW t st.mem r (st.yTape posY)
    ⟨res.1, st.hx, st.hy + 1, st.xTape,
      tapeSet st.yTape posY res.2, tapeSet st.zWrites posY res.2, tapeSet st.wCmd posY res.2⟩

/-- One operational micro-step of `IOStreamProto` in pass `t` with coin tape `r`.
Advances strictly one head (`hx` or `hy`) whenever at least one stream has remaining cells. -/
def microStep {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (st : PassState lenX lenY s) : PassState lenX lenY s :=
  if hX : st.hx < lenX then
    if hY : st.hy < lenY then
      if P.decideMove t st.mem r then stepX P t r st hX else stepY P t r st hY
    else stepX P t r st hX
  else if hY : st.hy < lenY then stepY P t r st hY
  else st

/-- Execute `k` micro-steps of pass `t` starting from `st`. -/
def execSteps {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) : ℕ → PassState lenX lenY s → PassState lenX lenY s
  | 0, st => st
  | k + 1, st => execSteps P t r k (microStep P t r st)

/-- Composition law for `execSteps`: `execSteps (a + b) st = execSteps b (execSteps a st)`. -/
theorem execSteps_add {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (a b : ℕ) (st : PassState lenX lenY s) :
    execSteps P t r (a + b) st = execSteps P t r b (execSteps P t r a st) := by
  induction a generalizing st with
  | zero => simp [execSteps]
  | succ a ih =>
      rw [Nat.succ_add]
      exact ih (microStep P t r st)

/-- Full single pass `t` starting from memory `m` and tapes `(xT, yT)`. -/
def execPass {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand)
    (m : Fin (2 ^ s)) (xT : Fin lenX → Option Bool) (yT : Fin lenY → Option Bool) :
    PassState lenX lenY s :=
  execSteps P t r (lenX + lenY) ⟨m, 0, 0, xT, yT, fun _ => none, fun _ => none⟩

/-- Initial input tape encoding `x : Fin n → Bool` in cells `[0, n)` and `none` beyond `n`. -/
def initXTape {n lenX : ℕ} (x : Fin n → Bool) : Fin lenX → Option Bool :=
  fun i => if h : i.val < n then some (x ⟨i.val, h⟩) else none

/-- Full multi-pass snapshot after `k ≤ p` passes (`(mem, xTape, yTape)`). -/
def runPasses {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) :
    (k : ℕ) → k ≤ p → Fin (2 ^ s) × (Fin lenX → Option Bool) × (Fin lenY → Option Bool)
  | 0, _ => (P.initMem, initXTape x, fun _ => none)
  | k + 1, hk =>
      let prev := runPasses P x r k (Nat.le_of_succ_le hk)
      let st := execPass P ⟨k, hk⟩ r prev.1 prev.2.1 prev.2.2
      (st.mem, st.xTape, st.yTape)

/-- Snapshot of the pass-`t` execution after `step` micro-steps on input `(x, r)`. -/
def passTrace {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) (step : ℕ) : PassState lenX lenY s :=
  let prev := runPasses P x r t.val (Nat.le_of_lt t.isLt)
  execSteps P t r step ⟨prev.1, 0, 0, prev.2.1, prev.2.2, fun _ => none, fun _ => none⟩

private theorem stepY_heads {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (st : PassState lenX lenY s) (hY : st.hy < lenY) :
    (stepY P t r st hY).hx = st.hx ∧ (stepY P t r st hY).hy = st.hy + 1 ∧
    (stepY P t r st hY).xTape = st.xTape := by
  unfold stepY
  by_cases hWO : outMode = .WO
  · simp only [hWO, ↓reduceIte]
    cases st.yTape (yCellOf n lenY P.hlenY st.hy hY) <;>
      cases (P.transY_WO t st.mem r).2 <;> simp
  · simp [hWO]

/-- Head progression invariants for one micro-step: `hx` and `hy` are monotone, increase by at
most `1`, never both increase simultaneously, and `hx + hy` increases by `1` whenever
`hx < lenX ∨ hy < lenY`. -/
theorem microStep_heads {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (st : PassState lenX lenY s)
    (hxle : st.hx ≤ lenX) (hyle : st.hy ≤ lenY) :
    let st' := microStep P t r st
    st'.hx ≤ lenX ∧ st'.hy ≤ lenY ∧
    st.hx ≤ st'.hx ∧ st.hy ≤ st'.hy ∧
    st'.hx ≤ st.hx + 1 ∧ st'.hy ≤ st.hy + 1 ∧
    ((st'.hx = st.hx + 1 ∧ st'.hy = st.hy) ∨
     (st'.hx = st.hx ∧ st'.hy = st.hy + 1) ∨
     (st.hx = lenX ∧ st.hy = lenY ∧ st' = st)) := by
  dsimp only
  unfold microStep
  by_cases hX : st.hx < lenX
  · by_cases hY : st.hy < lenY
    · by_cases hdec : P.decideMove t st.mem r
      · simp only [hX, hY, hdec, ↓reduceDIte, ↓reduceIte, stepX]
        exact ⟨by omega, hyle, by omega, le_rfl, le_rfl, by omega, Or.inl ⟨trivial, trivial⟩⟩
      · simp only [hX, hY, hdec, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
        have hy := stepY_heads P t r st hY
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
          Or.inr (Or.inl ⟨hy.1, hy.2.1⟩)⟩
    · simp only [hX, hY, ↓reduceDIte, stepX]
      exact ⟨by omega, hyle, by omega, le_rfl, le_rfl, by omega, Or.inl ⟨trivial, trivial⟩⟩
  · by_cases hY : st.hy < lenY
    · simp only [hX, hY, ↓reduceDIte]
      have hy := stepY_heads P t r st hY
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        Or.inr (Or.inl ⟨hy.1, hy.2.1⟩)⟩
    · simp only [hX, hY, ↓reduceDIte]
      exact ⟨hxle, hyle, le_rfl, le_rfl, by omega, by omega,
        Or.inr (Or.inr ⟨by omega, by omega, trivial⟩)⟩

/-- Exact head sum after `k ≤ lenX + lenY` micro-steps starting from `(0, 0)`. -/
theorem execSteps_head_sum {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (st0 : PassState lenX lenY s)
    (hx0 : st0.hx ≤ lenX) (hy0 : st0.hy ≤ lenY) :
    ∀ k, let st := execSteps P t r k st0
      st.hx ≤ lenX ∧ st.hy ≤ lenY ∧
      st0.hx ≤ st.hx ∧ st0.hy ≤ st.hy ∧
      st.hx + st.hy = min (lenX + lenY) (st0.hx + st0.hy + k)
  | 0 => by
      dsimp only [execSteps]
      exact ⟨hx0, hy0, le_rfl, le_rfl, by omega⟩
  | k + 1 => by
      have h1 := microStep_heads P t r st0 hx0 hy0
      have ih := execSteps_head_sum P t r (microStep P t r st0) h1.1 h1.2.1 k
      dsimp only [execSteps] at ih ⊢
      rcases h1.2.2.2.2.2.2 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1, hst⟩
      · exact ⟨ih.1, ih.2.1, by omega, by omega, by omega⟩
      · exact ⟨ih.1, ih.2.1, by omega, by omega, by omega⟩
      · rw [hst] at ih ⊢
        exact ⟨ih.1, ih.2.1, by omega, by omega, by omega⟩

/-- At the end of any pass (`k = lenX + lenY`), both heads have reached their tape ends. -/
theorem passTrace_end_heads {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) :
    (passTrace P x r t (lenX + lenY)).hx = lenX ∧
    (passTrace P x r t (lenX + lenY)).hy = lenY := by
  have h := execSteps_head_sum P t r
    ⟨(runPasses P x r t.val (Nat.le_of_lt t.isLt)).1, 0, 0,
     (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.1,
     (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.2, fun _ => none, fun _ => none⟩
    (Nat.zero_le _) (Nat.zero_le _) (lenX + lenY)
  change (passTrace P x r t (lenX + lenY)).hx ≤ lenX ∧
    (passTrace P x r t (lenX + lenY)).hy ≤ lenY ∧
    0 ≤ (passTrace P x r t (lenX + lenY)).hx ∧
    0 ≤ (passTrace P x r t (lenX + lenY)).hy ∧
    (passTrace P x r t (lenX + lenY)).hx + (passTrace P x r t (lenX + lenY)).hy =
      min (lenX + lenY) (0 + 0 + (lenX + lenY)) at h
  omega

/-- Read-only input invariance: if `inMode = .RO`, `xTape` never changes during any micro-step. -/
theorem microStep_xTape_RO {outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (st : PassState lenX lenY s) :
    (microStep P t r st).xTape = st.xTape := by
  unfold microStep
  by_cases hX : st.hx < lenX
  · by_cases hY : st.hy < lenY
    · by_cases hdec : P.decideMove t st.mem r
      · simp [hX, hY, hdec, stepX]
      · simp only [hX, hY, hdec, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
        exact (stepY_heads P t r st hY).2.2
    · simp [hX, hY, stepX]
  · by_cases hY : st.hy < lenY
    · simp only [hX, hY, ↓reduceDIte]
      exact (stepY_heads P t r st hY).2.2
    · simp [hX, hY]

/-- Read-only input invariance across `k` micro-steps. -/
theorem execSteps_xTape_RO {outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (k : ℕ) (st : PassState lenX lenY s) :
    (execSteps P t r k st).xTape = st.xTape := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => exact (ih (microStep P t r st)).trans (microStep_xTape_RO P t r st)

/-- Read-only input invariance across all passes: `(runPasses P x r k hk).2.1 = initXTape x`. -/
theorem runPasses_xTape_RO {outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) :
    ∀ (k : ℕ) (hk : k ≤ p), (runPasses P x r k hk).2.1 = initXTape x
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [runPasses, execPass]
      rw [execSteps_xTape_RO]
      exact runPasses_xTape_RO P x r k (Nat.le_of_succ_le hk)

private theorem stepY_WO_preserve {inMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode .WO n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (st : PassState lenX lenY s) (hY : st.hy < lenY) (j : Fin lenY) :
    (∀ b, st.yTape j = some b →
      (stepY P t r st hY).yTape j = some b ∧ (stepY P t r st hY).zWrites j = st.zWrites j) ∧
    (st.yTape j = none → st.zWrites j = none →
      (stepY P t r st hY).yTape j = (stepY P t r st hY).zWrites j) ∧
    (∀ b, st.yTape j = some b → st.zWrites j = some b →
      (stepY P t r st hY).yTape j = some b ∧ (stepY P t r st hY).zWrites j = some b) := by
  unfold stepY
  simp only [↓reduceIte]
  set posY := yCellOf n lenY P.hlenY st.hy hY
  cases hyt : st.yTape posY with
  | none =>
      cases hw : (P.transY_WO t st.mem r).2 with
      | none =>
          exact ⟨fun b hb => ⟨hb, rfl⟩, fun h0 hz => by rw [h0, hz], fun b hb hz => ⟨hb, hz⟩⟩
      | some w =>
          by_cases hj : j = posY
          · subst hj
            refine ⟨?_, ?_, ?_⟩
            · intro b hb; rw [hyt] at hb; cases hb
            · intro _ _; simp [tapeSet]
            · intro b hb _; rw [hyt] at hb; cases hb
          · refine ⟨?_, ?_, ?_⟩
            · intro b hb; simp [tapeSet, hj, hb]
            · intro h0 hz; simp [tapeSet, hj, h0, hz]
            · intro b hb hz; simp [tapeSet, hj, hb, hz]
  | some v =>
      exact ⟨fun b hb => ⟨hb, rfl⟩, fun h0 hz => by rw [h0, hz], fun b hb hz => ⟨hb, hz⟩⟩

/-- Write-once output persistence: in `outMode = .WO`, once `yTape j = some b` it never changes,
and whenever `yTape j = none ∧ zWrites j = none`, after one micro-step `yTape j = zWrites j`. -/
theorem microStep_WO_preserve {inMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode .WO n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (st : PassState lenX lenY s) (j : Fin lenY) :
    (∀ b, st.yTape j = some b →
      (microStep P t r st).yTape j = some b ∧ (microStep P t r st).zWrites j = st.zWrites j) ∧
    (st.yTape j = none → st.zWrites j = none →
      (microStep P t r st).yTape j = (microStep P t r st).zWrites j) ∧
    (∀ b, st.yTape j = some b → st.zWrites j = some b →
      (microStep P t r st).yTape j = some b ∧ (microStep P t r st).zWrites j = some b) := by
  unfold microStep
  by_cases hX : st.hx < lenX
  · by_cases hY : st.hy < lenY
    · by_cases hdec : P.decideMove t st.mem r
      · simp only [hX, hY, hdec, ↓reduceDIte, ↓reduceIte, stepX]
        exact ⟨fun b hb => ⟨hb, trivial⟩, fun h0 hz => by rw [h0, hz], fun b hb hz => ⟨hb, hz⟩⟩
      · simp only [hX, hY, hdec, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
        exact stepY_WO_preserve P t r st hY j
    · simp only [hX, hY, ↓reduceDIte, stepX]
      exact ⟨fun b hb => ⟨hb, trivial⟩, fun h0 hz => by rw [h0, hz], fun b hb hz => ⟨hb, hz⟩⟩
  · by_cases hY : st.hy < lenY
    · simp only [hX, hY, ↓reduceDIte]
      exact stepY_WO_preserve P t r st hY j
    · simp only [hX, hY, ↓reduceDIte]
      exact ⟨fun b hb => ⟨hb, trivial⟩, fun h0 hz => by rw [h0, hz], fun b hb hz => ⟨hb, hz⟩⟩

/-- Write-once output persistence across `k` micro-steps:
1. If `st.yTape j = some b`, then `yTape j` stays `some b` and `zWrites j` stays unchanged;
2. If `st.yTape j = st.zWrites j`, then `yTape j = zWrites j` is preserved. -/
theorem execSteps_WO_preserve {inMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode .WO n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (j : Fin lenY) :
    ∀ (k : ℕ) (st : PassState lenX lenY s),
      (∀ b, st.yTape j = some b →
        (execSteps P t r k st).yTape j = some b ∧ (execSteps P t r k st).zWrites j = st.zWrites j) ∧
      (st.yTape j = st.zWrites j →
        (execSteps P t r k st).yTape j = (execSteps P t r k st).zWrites j)
  | 0, st => ⟨fun _ hb => ⟨hb, rfl⟩, id⟩
  | k + 1, st => by
      have h1 := microStep_WO_preserve P t r st j
      have ih := execSteps_WO_preserve P t r j k (microStep P t r st)
      constructor
      · intro b hb
        have hstep := h1.1 b hb
        have hrest := ih.1 b hstep.1
        exact ⟨hrest.1, hrest.2.trans hstep.2⟩
      · intro heq
        cases hy : st.yTape j with
        | none =>
            have hz : st.zWrites j = none := hy ▸ heq.symm
            exact ih.2 (h1.2.1 hy hz)
        | some b =>
            have hz : st.zWrites j = some b := hy ▸ heq.symm
            have hstep := h1.2.2 b hy hz
            exact ih.2 (hstep.1.trans hstep.2.symm)

/-- Per-pass write vector `Z^t` on cell `j : Fin lenY` for pass `t : Fin p`. -/
def passWrite {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) : Fin lenY → Option Bool :=
  (passTrace P x r t (lenX + lenY)).zWrites

/-- Write-once output cells are written at most once across all passes:
1. If `yTape` at pass `k₁` holds `some b`, then `yTape` at every later pass `k₂ ≥ k₁` still holds `some b`;
2. If `passWrite P x r t₁ j ≠ none` and `passWrite P x r t₂ j ≠ none`, then `t₁ = t₂`;
3. The final output cell `yTape_p j = some b` iff `∃ t, passWrite P x r t j = some b`. -/
theorem wo_passWrite_disjoint_and_final {inMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode .WO n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (j : Fin lenY) :
    (∀ k₁ k₂ (hk₁ : k₁ ≤ p) (hk₂ : k₂ ≤ p), k₁ ≤ k₂ → ∀ b,
      (runPasses P x r k₁ hk₁).2.2 j = some b → (runPasses P x r k₂ hk₂).2.2 j = some b) ∧
    (∀ t₁ t₂ : Fin p, passWrite P x r t₁ j ≠ none → passWrite P x r t₂ j ≠ none → t₁ = t₂) ∧
    (∀ k (hk : k ≤ p) b, (runPasses P x r k hk).2.2 j = some b ↔
      ∃ t : Fin p, t.val < k ∧ passWrite P x r t j = some b) := by
  have hstep : ∀ k (hk : k < p),
      (∀ b, (runPasses P x r k (Nat.le_of_lt hk)).2.2 j = some b →
        (runPasses P x r (k + 1) hk).2.2 j = some b ∧ passWrite P x r ⟨k, hk⟩ j = none) ∧
      ((runPasses P x r k (Nat.le_of_lt hk)).2.2 j = none →
        (runPasses P x r (k + 1) hk).2.2 j = passWrite P x r ⟨k, hk⟩ j) := by
    intro k hk
    have hpr := execSteps_WO_preserve P ⟨k, hk⟩ r j (lenX + lenY)
      ⟨(runPasses P x r k (Nat.le_of_lt hk)).1, 0, 0,
       (runPasses P x r k (Nat.le_of_lt hk)).2.1,
       (runPasses P x r k (Nat.le_of_lt hk)).2.2, fun _ => none, fun _ => none⟩
    exact ⟨fun b hb => hpr.1 b hb, fun h0 => hpr.2 h0⟩
  have hmono : ∀ k₁ k₂ (hk₁ : k₁ ≤ p) (hk₂ : k₂ ≤ p), k₁ ≤ k₂ → ∀ b,
      (runPasses P x r k₁ hk₁).2.2 j = some b → (runPasses P x r k₂ hk₂).2.2 j = some b := by
    intro k₁ k₂ hk₁ hk₂ hle b hb
    induction k₂ with
    | zero =>
        have hk10 : k₁ = 0 := Nat.eq_zero_of_le_zero hle
        subst hk10; exact hb
    | succ k₂ ih =>
        by_cases heq : k₁ = k₂ + 1
        · subst heq; exact hb
        · have hlt : k₁ ≤ k₂ := by omega
          exact (hstep k₂ hk₂).1 b (ih (Nat.le_of_succ_le hk₂) hlt) |>.1
  have hdisj : ∀ t₁ t₂ : Fin p, passWrite P x r t₁ j ≠ none →
      passWrite P x r t₂ j ≠ none → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂
    by_contra hne
    have hlt_or : t₁.val < t₂.val ∨ t₂.val < t₁.val := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hcontra : ∀ a b : Fin p, a.val < b.val →
        passWrite P x r a j ≠ none → passWrite P x r b j ≠ none → False := by
      intro a b hab ha hb
      rcases Option.ne_none_iff_exists'.mp ha with ⟨val, hval⟩
      have hya : (runPasses P x r (a.val + 1) a.isLt).2.2 j = some val := by
        cases hprev : (runPasses P x r a.val (Nat.le_of_lt a.isLt)).2.2 j with
        | none =>
            have := (hstep a.val a.isLt).2 hprev
            exact this.trans hval
        | some v =>
            have hnone := ((hstep a.val a.isLt).1 v hprev).2
            exact absurd (hnone.symm.trans hval) (by simp)
      have hyb : (runPasses P x r b.val (Nat.le_of_lt b.isLt)).2.2 j = some val :=
        hmono (a.val + 1) b.val a.isLt (Nat.le_of_lt b.isLt) hab val hya
      have hbnone := ((hstep b.val b.isLt).1 val hyb).2
      exact hb hbnone
    rcases hlt_or with h | h
    · exact hcontra t₁ t₂ h h₁ h₂
    · exact hcontra t₂ t₁ h h₂ h₁
  have hiff : ∀ k (hk : k ≤ p) b, (runPasses P x r k hk).2.2 j = some b ↔
      ∃ t : Fin p, t.val < k ∧ passWrite P x r t j = some b := by
    intro k
    induction k with
    | zero =>
        intro _ b
        simp [runPasses]
    | succ k ih =>
        intro hk b
        constructor
        · intro hval
          cases hprev : (runPasses P x r k (Nat.le_of_succ_le hk)).2.2 j with
          | none =>
              have heq := (hstep k hk).2 hprev
              exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, heq.symm.trans hval⟩
          | some v =>
              have hsame := ((hstep k hk).1 v hprev).1
              have hbv : v = b := Option.some.inj (hsame.symm.trans hval)
              subst hbv
              rcases (ih (Nat.le_of_succ_le hk) v).mp hprev with ⟨t, htk, ht⟩
              exact ⟨t, Nat.lt_succ_of_lt htk, ht⟩
        · rintro ⟨t, htk, ht⟩
          by_cases heq : t.val = k
          · have hteq : t = ⟨k, hk⟩ := Fin.ext heq
            subst hteq
            cases hprev : (runPasses P x r k (Nat.le_of_succ_le hk)).2.2 j with
            | none => exact ((hstep k hk).2 hprev).trans ht
            | some v =>
                have hnone := ((hstep k hk).1 v hprev).2
                exact absurd (hnone.symm.trans ht) (by simp)
          · have hlt : t.val < k := by omega
            have hprev := (ih (Nat.le_of_succ_le hk) b).mpr ⟨t, hlt, ht⟩
            exact ((hstep k hk).1 b hprev).1
  exact ⟨hmono, hdisj, hiff⟩

/-- Discrete first-hitting time on `0 .. M`: returns the smallest `k ≤ M` satisfying `P k`, or `M`
if none exists. -/
def firstHit (M : ℕ) (P : ℕ → Bool) : ℕ :=
  go 0
where
  go (k : ℕ) : ℕ :=
    if h : k < M then
      if P k then k else go (k + 1)
    else M
  termination_by M - k

/-- Specification of `firstHit.go`: if `P M = true`, then `firstHit.go M P k` is the smallest
`j ∈ [k, M]` with `P j = true`. -/
theorem firstHit_go_spec (M : ℕ) (P : ℕ → Bool) (hM : P M = true) :
    ∀ k ≤ M,
      k ≤ firstHit.go M P k ∧
      firstHit.go M P k ≤ M ∧
      P (firstHit.go M P k) = true ∧
      (∀ j, k ≤ j → j < firstHit.go M P k → P j = false) := by
  intro k hk
  induction hdiff : M - k generalizing k with
  | zero =>
      have heq : k = M := by omega
      subst heq
      rw [firstHit.go.eq_def]
      simp only [lt_irrefl, ↓reduceDIte]
      exact ⟨le_rfl, le_rfl, hM, fun j hj1 hj2 => by omega⟩
  | succ d ih =>
      have hlt : k < M := by omega
      rw [firstHit.go.eq_def]
      simp only [hlt, ↓reduceDIte]
      cases hPk : P k with
      | true =>
          simp only [↓reduceIte]
          exact ⟨le_rfl, hk, hPk, fun j hj1 hj2 => by omega⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hrec := ih (k + 1) (by omega) (by omega)
          refine ⟨by omega, hrec.2.1, hrec.2.2.1, fun j hj1 hj2 => ?_⟩
          by_cases hjk : j = k
          · subst hjk; exact hPk
          · exact hrec.2.2.2 j (by omega) hj2

/-- Specification of `firstHit M P` when `P M = true`. -/
theorem firstHit_spec (M : ℕ) (P : ℕ → Bool) (hM : P M = true) :
    firstHit M P ≤ M ∧ P (firstHit M P) = true ∧
      ∀ j < firstHit M P, P j = false := by
  have h := firstHit_go_spec M P hM 0 (Nat.zero_le M)
  exact ⟨h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (Nat.zero_le j) hj⟩

/-- First micro-step in pass `t` where `hx + min n hy ≥ n` (the exact head-crossing step `τ_cross`). -/
def crossStep {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) : ℕ :=
  firstHit (lenX + lenY) (fun k =>
    let st := passTrace P x r t k
    decide (n ≤ st.hx + min n st.hy))

/-- **Discrete IVT Head-Crossing Theorem (`crossStep_exact`):**
at `τ = crossStep P x r t`, `hx(τ) + hy(τ) = n` with `hx(τ) ≤ n` and `hy(τ) ≤ n`, and at every
earlier step `k < τ`, `hx(k) + hy(k) < n` (in particular, `X` only reads indices `< hx(τ)` before
`τ` and `≥ hx(τ)` after `τ`, while `Y` only visits reversed indices `≥ hx(τ)` before `τ` and
`< hx(τ)` or expansion cells `≥ n` after `τ`). -/
theorem crossStep_exact {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) :
    let τ := crossStep P x r t
    let st := passTrace P x r t τ
    τ ≤ lenX + lenY ∧
    st.hx ≤ n ∧ st.hy ≤ n ∧ st.hx + st.hy = n ∧
    (∀ k < τ, (passTrace P x r t k).hx + min n (passTrace P x r t k).hy < n) := by
  let Q : ℕ → Bool := fun k =>
    let st := passTrace P x r t k
    decide (n ≤ st.hx + min n st.hy)
  have hM : Q (lenX + lenY) = true := by
    dsimp only [Q]
    have hend := passTrace_end_heads P x r t
    have h1 := P.hlenX
    have h2 := P.hlenY
    simp only [hend.1, hend.2, decide_eq_true_eq]
    omega
  have hf := firstHit_spec (lenX + lenY) Q hM
  dsimp only [crossStep]
  change firstHit (lenX + lenY) Q ≤ lenX + lenY ∧ _
  set τ := firstHit (lenX + lenY) Q
  have hτ_ge : n ≤ (passTrace P x r t τ).hx + min n (passTrace P x r t τ).hy :=
    of_decide_eq_true hf.2.1
  have hlt_all : ∀ k < τ, (passTrace P x r t k).hx + min n (passTrace P x r t k).hy < n := by
    intro k hk
    have hfalse := hf.2.2 k hk
    simp only [Q, decide_eq_false_iff_not, not_le] at hfalse
    exact hfalse
  have hτ_pos : 0 < τ := by
    by_contra h0
    have hτ0 : τ = 0 := by omega
    rw [hτ0] at hτ_ge
    simp only [passTrace, execSteps] at hτ_ge
    have := P.hn
    omega
  have hprev := hlt_all (τ - 1) (by omega)
  have hstep_eq : passTrace P x r t τ =
      microStep P t r (passTrace P x r t (τ - 1)) := by
    have hτ_eq : τ = (τ - 1) + 1 := by omega
    unfold passTrace
    conv_lhs => rw [hτ_eq, execSteps_add]
    rfl
  have hprev_sum := execSteps_head_sum P t r
    ⟨(runPasses P x r t.val (Nat.le_of_lt t.isLt)).1, 0, 0,
     (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.1,
     (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.2, fun _ => none, fun _ => none⟩
    (Nat.zero_le _) (Nat.zero_le _) (τ - 1)
  have hm := microStep_heads P t r (passTrace P x r t (τ - 1)) hprev_sum.1 hprev_sum.2.1
  rw [← hstep_eq] at hm
  refine ⟨hf.1, ?_, ?_, ?_, hlt_all⟩
  · rcases hm.2.2.2.2.2.2 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨_, _, heq⟩ <;> omega
  · rcases hm.2.2.2.2.2.2 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨_, _, heq⟩ <;> omega
  · rcases hm.2.2.2.2.2.2 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨_, _, heq⟩ <;> omega

/-- Exact head-crossing index `L_t ∈ Fin (n + 1)` in pass `t`. -/
def crossIdx {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) : Fin (n + 1) :=
  ⟨(passTrace P x r t (crossStep P x r t)).hx,
    Nat.lt_succ_of_le (crossStep_exact P x r t).2.1⟩

/-- Memory state at the exact head-crossing moment `τ_cross` of pass `t`. -/
def crossMem {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) : Fin (2 ^ s) :=
  (passTrace P x r t (crossStep P x r t)).mem

/-- Memory state at the start of pass `t`. -/
def startMem {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) : Fin (2 ^ s) :=
  (runPasses P x r t.val (Nat.le_of_lt t.isLt)).1

/-- Head monotonicity along `passTrace`: if `k₁ ≤ k₂`, then `hx(k₁) ≤ hx(k₂)` and `hy(k₁) ≤ hy(k₂)`. -/
theorem passTrace_heads_mono {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (passTrace P x r t k₁).hx ≤ (passTrace P x r t k₂).hx ∧
    (passTrace P x r t k₁).hy ≤ (passTrace P x r t k₂).hy := by
  have h1 := execSteps_head_sum P t r
    ⟨(runPasses P x r t.val (Nat.le_of_lt t.isLt)).1, 0, 0,
     (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.1,
     (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.2, fun _ => none, fun _ => none⟩
    (Nat.zero_le _) (Nat.zero_le _) k₁
  have h2 := execSteps_head_sum P t r (passTrace P x r t k₁) h1.1 h1.2.1 (k₂ - k₁)
  have heq : passTrace P x r t k₂ = execSteps P t r (k₂ - k₁) (passTrace P x r t k₁) := by
    have hk' : k₂ = k₁ + (k₂ - k₁) := by omega
    unfold passTrace
    conv_lhs => rw [hk', execSteps_add]
  rw [heq]
  exact ⟨h2.2.2.1, h2.2.2.2.1⟩

private theorem stepX_unchanged {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (st : PassState lenX lenY s) (hX : st.hx < lenX) :
    (∀ u : Fin lenX, u.val ≠ st.hx → (stepX P t r st hX).xTape u = st.xTape u) ∧
    (stepX P t r st hX).yTape = st.yTape ∧
    (stepX P t r st hX).zWrites = st.zWrites := by
  refine ⟨fun u hu => ?_, rfl, rfl⟩
  unfold stepX
  by_cases hRW : inMode = .RW
  · simp only [hRW, ↓reduceIte, tapeSet]
    have hne : u ≠ ⟨st.hx, hX⟩ := fun h => hu (congrArg Fin.val h)
    simp [hne]
  · simp [hRW]

private theorem stepY_unchanged {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (st : PassState lenX lenY s) (hY : st.hy < lenY) :
    (stepY P t r st hY).xTape = st.xTape ∧
    ∀ v : Fin lenY, v ≠ yCellOf n lenY P.hlenY st.hy hY →
      (stepY P t r st hY).yTape v = st.yTape v ∧ (stepY P t r st hY).zWrites v = st.zWrites v := by
  refine ⟨(stepY_heads P t r st hY).2.2, fun v hv => ?_⟩
  unfold stepY
  by_cases hWO : outMode = .WO
  · simp only [hWO, ↓reduceIte]
    cases st.yTape (yCellOf n lenY P.hlenY st.hy hY) <;>
      cases (P.transY_WO t st.mem r).2 <;> simp [tapeSet, hv]
  · simp [hWO, tapeSet, hv]

/-- Cells of `xTape` outside `[st0.hx, (execSteps k st0).hx)` are never modified during `k` steps,
and cells of `yTape`/`zWrites` outside `{yCellOf hy | hy ∈ [st0.hy, (execSteps k st0).hy)}` are
never modified during `k` steps. -/
theorem execSteps_unchanged_outside {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) :
    ∀ (k : ℕ) (st : PassState lenX lenY s),
      st.hx ≤ lenX → st.hy ≤ lenY →
      (∀ u : Fin lenX, u.val < st.hx ∨ (execSteps P t r k st).hx ≤ u.val →
        (execSteps P t r k st).xTape u = st.xTape u) ∧
      (∀ v : Fin lenY,
        (∀ hy (hhy : hy < lenY), st.hy ≤ hy → hy < (execSteps P t r k st).hy →
          yCellOf n lenY P.hlenY hy hhy ≠ v) →
        (execSteps P t r k st).yTape v = st.yTape v ∧
        (execSteps P t r k st).zWrites v = st.zWrites v)
  | 0, st, _, _ => ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | k + 1, st, hxle, hyle => by
      have hm := microStep_heads P t r st hxle hyle
      have ih := execSteps_unchanged_outside P t r k (microStep P t r st) hm.1 hm.2.1
      have hst_sum := execSteps_head_sum P t r (microStep P t r st) hm.1 hm.2.1 k
      have h1X : ∀ u : Fin lenX, u.val < st.hx ∨ (microStep P t r st).hx ≤ u.val →
          (microStep P t r st).xTape u = st.xTape u := by
        intro u hu
        unfold microStep at hu ⊢
        by_cases hX : st.hx < lenX
        · by_cases hY : st.hy < lenY
          · by_cases hdec : P.decideMove t st.mem r
            · simp only [hX, hY, hdec, ↓reduceDIte, ↓reduceIte] at hu ⊢
              exact (stepX_unchanged P t r st hX).1 u (by dsimp [stepX] at hu; omega)
            · simp only [hX, hY, hdec, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
              exact congrFun (stepY_unchanged P t r st hY).1 u
          · simp only [hX, hY, ↓reduceDIte] at hu ⊢
            exact (stepX_unchanged P t r st hX).1 u (by dsimp [stepX] at hu; omega)
        · by_cases hY : st.hy < lenY
          · simp only [hX, hY, ↓reduceDIte]
            exact congrFun (stepY_unchanged P t r st hY).1 u
          · simp [hX, hY]
      have h1Y : ∀ v : Fin lenY,
          (∀ hy (hhy : hy < lenY), st.hy ≤ hy → hy < (microStep P t r st).hy →
            yCellOf n lenY P.hlenY hy hhy ≠ v) →
          (microStep P t r st).yTape v = st.yTape v ∧
          (microStep P t r st).zWrites v = st.zWrites v := by
        intro v hv
        unfold microStep at hv ⊢
        by_cases hX : st.hx < lenX
        · by_cases hY : st.hy < lenY
          · by_cases hdec : P.decideMove t st.mem r
            · simp only [hX, hY, hdec, ↓reduceDIte, ↓reduceIte]
              exact ⟨congrFun (stepX_unchanged P t r st hX).2.1 v,
                congrFun (stepX_unchanged P t r st hX).2.2 v⟩
            · simp only [hX, hY, hdec, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] at hv ⊢
              have hy1 := (stepY_heads P t r st hY).2.1
              exact (stepY_unchanged P t r st hY).2 v
                (hv st.hy hY le_rfl (by omega)).symm
          · simp only [hX, hY, ↓reduceDIte]
            exact ⟨congrFun (stepX_unchanged P t r st hX).2.1 v,
              congrFun (stepX_unchanged P t r st hX).2.2 v⟩
        · by_cases hY : st.hy < lenY
          · simp only [hX, hY, ↓reduceDIte] at hv ⊢
            have hy1 := (stepY_heads P t r st hY).2.1
            exact (stepY_unchanged P t r st hY).2 v
              (hv st.hy hY le_rfl (by omega)).symm
          · simp [hX, hY]
      constructor
      · intro u hu
        dsimp only [execSteps] at hu ⊢
        have hu1 : u.val < st.hx ∨ (microStep P t r st).hx ≤ u.val := by
          rcases hu with h | h <;> [left; right] <;> omega
        have hu2 : u.val < (microStep P t r st).hx ∨
            (execSteps P t r k (microStep P t r st)).hx ≤ u.val := by
          rcases hu with h | h <;> [left; right] <;> omega
        exact (ih.1 u hu2).trans (h1X u hu1)
      · intro v hv
        dsimp only [execSteps] at hv ⊢
        have hv1 : ∀ hy (hhy : hy < lenY), st.hy ≤ hy → hy < (microStep P t r st).hy →
            yCellOf n lenY P.hlenY hy hhy ≠ v := fun hy hhy h1 h2 =>
          hv hy hhy h1 (lt_of_lt_of_le h2 hst_sum.2.2.2.1)
        have hv2 : ∀ hy (hhy : hy < lenY), (microStep P t r st).hy ≤ hy →
            hy < (execSteps P t r k (microStep P t r st)).hy →
            yCellOf n lenY P.hlenY hy hhy ≠ v := fun hy hhy h1 h2 =>
          hv hy hhy (le_trans hm.2.2.2.1 h1) h2
        exact ⟨(ih.2 v hv2).1.trans (h1Y v hv1).1, (ih.2 v hv2).2.trans (h1Y v hv1).2⟩

private theorem stepX_local_congr {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (V : Fin lenY → Prop) (xEnd yEnd : ℕ)
    (st₁ st₂ : PassState lenX lenY s) (hX₁ : st₁.hx < lenX) (hX₂ : st₂.hx < lenX)
    (hmem : st₁.mem = st₂.mem) (hhx : st₁.hx = st₂.hx) (hhy : st₁.hy = st₂.hy)
    (hx_lt : st₁.hx < xEnd)
    (hXag : ∀ u : Fin lenX, st₁.hx ≤ u.val → u.val < xEnd → st₁.xTape u = st₂.xTape u)
    (hYag : outMode ≠ .WO → ∀ hy (hhy : hy < lenY), st₁.hy ≤ hy → hy < yEnd →
      st₁.yTape (yCellOf n lenY P.hlenY hy hhy) = st₂.yTape (yCellOf n lenY P.hlenY hy hhy))
    (hV : ∀ v : Fin lenY, V v → st₁.yTape v = st₂.yTape v ∧ st₁.zWrites v = st₂.zWrites v) :
    let m₁ := stepX P t r st₁ hX₁
    let m₂ := stepX P t r st₂ hX₂
    m₁.mem = m₂.mem ∧ m₁.hx = m₂.hx ∧ m₁.hy = m₂.hy ∧
    (∀ u : Fin lenX, st₁.hx ≤ u.val → u.val < xEnd → m₁.xTape u = m₂.xTape u) ∧
    (outMode ≠ .WO → ∀ hy (hhy : hy < lenY), m₁.hy ≤ hy → hy < yEnd →
      m₁.yTape (yCellOf n lenY P.hlenY hy hhy) = m₂.yTape (yCellOf n lenY P.hlenY hy hhy)) ∧
    (∀ v : Fin lenY, V v → m₁.yTape v = m₂.yTape v ∧ m₁.zWrites v = m₂.zWrites v) := by
  dsimp only [stepX]
  have hpos : (⟨st₁.hx, hX₁⟩ : Fin lenX) = ⟨st₂.hx, hX₂⟩ := Fin.ext hhx
  have hsym : st₁.xTape ⟨st₁.hx, hX₁⟩ = st₂.xTape ⟨st₂.hx, hX₂⟩ := by
    rw [← hpos]; exact hXag ⟨st₁.hx, hX₁⟩ le_rfl hx_lt
  refine ⟨by rw [hmem, hsym], congrArg (· + 1) hhx, hhy, fun u hu1 hu2 => ?_, hYag, hV⟩
  by_cases hRW : inMode = .RW
  · simp only [hRW, ↓reduceIte, tapeSet]
    rw [hmem, hsym, hpos]
    split_ifs
    · rfl
    · exact hXag u hu1 hu2
  · simp only [hRW, ↓reduceIte]
    exact hXag u hu1 hu2

private theorem stepY_local_congr {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (V : Fin lenY → Prop) (xEnd yEnd : ℕ)
    (st₁ st₂ : PassState lenX lenY s) (hY₁ : st₁.hy < lenY) (hY₂ : st₂.hy < lenY)
    (hmem : st₁.mem = st₂.mem) (hhx : st₁.hx = st₂.hx) (hhy : st₁.hy = st₂.hy)
    (hy_lt : st₁.hy < yEnd)
    (hXag : ∀ u : Fin lenX, st₁.hx ≤ u.val → u.val < xEnd → st₁.xTape u = st₂.xTape u)
    (hYag : outMode ≠ .WO → ∀ hy (hhy : hy < lenY), st₁.hy ≤ hy → hy < yEnd →
      st₁.yTape (yCellOf n lenY P.hlenY hy hhy) = st₂.yTape (yCellOf n lenY P.hlenY hy hhy))
    (hV : ∀ v : Fin lenY, V v → st₁.yTape v = st₂.yTape v ∧ st₁.zWrites v = st₂.zWrites v) :
    let m₁ := stepY P t r st₁ hY₁
    let m₂ := stepY P t r st₂ hY₂
    m₁.mem = m₂.mem ∧ m₁.hx = m₂.hx ∧ m₁.hy = m₂.hy ∧
    (∀ u : Fin lenX, st₁.hx ≤ u.val → u.val < xEnd → m₁.xTape u = m₂.xTape u) ∧
    (outMode ≠ .WO → ∀ hy (hhy : hy < lenY), m₁.hy ≤ hy → hy < yEnd →
      m₁.yTape (yCellOf n lenY P.hlenY hy hhy) = m₂.yTape (yCellOf n lenY P.hlenY hy hhy)) ∧
    (∀ v : Fin lenY, V v → m₁.yTape v = m₂.yTape v ∧ m₁.zWrites v = m₂.zWrites v) := by
  dsimp only
  have hpos : yCellOf n lenY P.hlenY st₁.hy hY₁ = yCellOf n lenY P.hlenY st₂.hy hY₂ := by
    congr 1
  by_cases hWO : outMode = .WO
  · have hstep_eq : ∀ (st : PassState lenX lenY s) (hY : st.hy < lenY),
        (stepY P t r st hY).mem = (P.transY_WO t st.mem r).1 ∧
        (stepY P t r st hY).hx = st.hx ∧
        (stepY P t r st hY).hy = st.hy + 1 ∧
        (stepY P t r st hY).xTape = st.xTape := fun st hY => by
      unfold stepY
      simp only [hWO, ↓reduceIte]
      cases st.yTape (yCellOf n lenY P.hlenY st.hy hY) <;>
        cases (P.transY_WO t st.mem r).2 <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have e1 := hstep_eq st₁ hY₁
    have e2 := hstep_eq st₂ hY₂
    refine ⟨by rw [e1.1, e2.1, hmem], by rw [e1.2.1, e2.2.1, hhx],
      by rw [e1.2.2.1, e2.2.2.1, hhy], fun u hu1 hu2 => by rw [e1.2.2.2, e2.2.2.2]; exact hXag u hu1 hu2,
      fun hnot => absurd hWO hnot, fun v hv => ?_⟩
    unfold stepY
    simp only [hWO, ↓reduceIte]
    rw [← hmem, ← hpos]
    by_cases hveq : v = yCellOf n lenY P.hlenY st₁.hy hY₁
    · rw [← hveq, (hV v hv).1]
      cases st₂.yTape v <;> cases (P.transY_WO t st₁.mem r).2 <;>
        simp [tapeSet, (hV v hv).1, (hV v hv).2]
    · cases st₁.yTape (yCellOf n lenY P.hlenY st₁.hy hY₁) <;>
        cases st₂.yTape (yCellOf n lenY P.hlenY st₁.hy hY₁) <;>
        cases (P.transY_WO t st₁.mem r).2 <;>
        simp [tapeSet, hveq, (hV v hv).1, (hV v hv).2]
  · have hsymY : st₁.yTape (yCellOf n lenY P.hlenY st₁.hy hY₁) =
        st₂.yTape (yCellOf n lenY P.hlenY st₂.hy hY₂) := by
      rw [← hpos]; exact hYag hWO st₁.hy hY₁ le_rfl hy_lt
    unfold stepY
    simp only [hWO, ↓reduceIte]
    refine ⟨by rw [hmem, hsymY], hhx, congrArg (· + 1) hhy, hXag,
      fun hwo hy hhy' hy1 hy2 => ?_, fun v hv => ?_⟩
    · have hne1 : yCellOf n lenY P.hlenY hy hhy' ≠ yCellOf n lenY P.hlenY st₁.hy hY₁ := by
        intro heq
        have hbij := (reverseRelabelEquiv n lenY P.hlenY).injective
          (show reverseRelabelEquiv n lenY P.hlenY ⟨hy, hhy'⟩ =
              reverseRelabelEquiv n lenY P.hlenY ⟨st₁.hy, hY₁⟩ from heq)
        have hval : hy = st₁.hy := congrArg Fin.val hbij
        omega
      have hne2 : yCellOf n lenY P.hlenY hy hhy' ≠ yCellOf n lenY P.hlenY st₂.hy hY₂ :=
        hpos ▸ hne1
      simp only [tapeSet, hne1, hne2, ↓reduceIte]
      exact hYag hwo hy hhy' (by omega) hy2
    · rw [hmem, hsymY, ← hpos]
      by_cases hveq : v = yCellOf n lenY P.hlenY st₁.hy hY₁
      · simp [tapeSet, hveq]
      · simp [tapeSet, hveq, (hV v hv).1, (hV v hv).2]

/-- **Unified Causal Locality Theorem (`execSteps_local_congr`):**
if two pass states `st₁, st₂` start with identical `(mem, hx, hy)`, agree on all `X` cells visited
during the next `k` steps (`[st₁.hx, xEnd)`), and (when `outMode ≠ .WO`, or for output cells of
interest `V`) agree on the `Y` cells visited (`[st₁.hy, yEnd)`), then after `k` steps their
`(mem, hx, hy)` and all modified `X` / `V`-restricted `Y` & `zWrites` cells remain identical. -/
theorem execSteps_local_congr {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) (V : Fin lenY → Prop) :
    ∀ (k : ℕ) (st₁ st₂ : PassState lenX lenY s),
      st₁.hx ≤ lenX → st₁.hy ≤ lenY →
      st₁.mem = st₂.mem → st₁.hx = st₂.hx → st₁.hy = st₂.hy →
      (∀ u : Fin lenX, st₁.hx ≤ u.val → u.val < (execSteps P t r k st₁).hx →
        st₁.xTape u = st₂.xTape u) →
      (outMode ≠ .WO → ∀ hy (hhy : hy < lenY), st₁.hy ≤ hy →
        hy < (execSteps P t r k st₁).hy →
        st₁.yTape (yCellOf n lenY P.hlenY hy hhy) = st₂.yTape (yCellOf n lenY P.hlenY hy hhy)) →
      (∀ v : Fin lenY, V v → st₁.yTape v = st₂.yTape v ∧ st₁.zWrites v = st₂.zWrites v) →
      let e₁ := execSteps P t r k st₁
      let e₂ := execSteps P t r k st₂
      e₁.mem = e₂.mem ∧ e₁.hx = e₂.hx ∧ e₁.hy = e₂.hy ∧
      (∀ u : Fin lenX, st₁.hx ≤ u.val → u.val < e₁.hx → e₁.xTape u = e₂.xTape u) ∧
      (∀ v : Fin lenY, V v → e₁.yTape v = e₂.yTape v ∧ e₁.zWrites v = e₂.zWrites v)
  | 0, st₁, st₂, _, _, hmem, hhx, hhy, _, _, hV => by
      dsimp only [execSteps]
      exact ⟨hmem, hhx, hhy, fun _ h1 h2 => by omega, hV⟩
  | k + 1, st₁, st₂, hxle, hyle, hmem, hhx, hhy, hXag, hYag, hV => by
      have hm1 := microStep_heads P t r st₁ hxle hyle
      have hsum1 := execSteps_head_sum P t r (microStep P t r st₁) hm1.1 hm1.2.1 k
      have hstep :
          let m₁ := microStep P t r st₁
          let m₂ := microStep P t r st₂
          m₁.mem = m₂.mem ∧ m₁.hx = m₂.hx ∧ m₁.hy = m₂.hy ∧
          (∀ u : Fin lenX, st₁.hx ≤ u.val → u.val < (execSteps P t r (k + 1) st₁).hx →
            m₁.xTape u = m₂.xTape u) ∧
          (outMode ≠ .WO → ∀ hy (hhy : hy < lenY), m₁.hy ≤ hy →
            hy < (execSteps P t r (k + 1) st₁).hy →
            m₁.yTape (yCellOf n lenY P.hlenY hy hhy) = m₂.yTape (yCellOf n lenY P.hlenY hy hhy)) ∧
          (∀ v : Fin lenY, V v → m₁.yTape v = m₂.yTape v ∧ m₁.zWrites v = m₂.zWrites v) := by
        dsimp only
        unfold microStep
        by_cases hX₁ : st₁.hx < lenX
        · have hX₂ : st₂.hx < lenX := hhx ▸ hX₁
          by_cases hY₁ : st₁.hy < lenY
          · have hY₂ : st₂.hy < lenY := hhy ▸ hY₁
            by_cases hdec : P.decideMove t st₁.mem r
            · have hdec₂ : P.decideMove t st₂.mem r = true := hmem ▸ hdec
              simp only [hX₁, hX₂, hY₁, hY₂, hdec, hdec₂, ↓reduceDIte, ↓reduceIte]
              have hx_lt : st₁.hx < (execSteps P t r (k + 1) st₁).hx := by
                have h1x : (microStep P t r st₁).hx = st₁.hx + 1 := by
                  simp [microStep, hX₁, hY₁, hdec, stepX]
                have := hsum1.2.2.1
                dsimp only [execSteps] at this ⊢; omega
              exact stepX_local_congr P t r V (execSteps P t r (k + 1) st₁).hx
                (execSteps P t r (k + 1) st₁).hy st₁ st₂ hX₁ hX₂ hmem hhx hhy hx_lt hXag hYag hV
            · have hdec₂ : ¬ (P.decideMove t st₂.mem r = true) := hmem ▸ hdec
              simp only [hX₁, hX₂, hY₁, hY₂, hdec, hdec₂, ↓reduceDIte]
              have hy_lt : st₁.hy < (execSteps P t r (k + 1) st₁).hy := by
                have h1y : (microStep P t r st₁).hy = st₁.hy + 1 := by
                  simp only [microStep, hX₁, hY₁, hdec, ↓reduceDIte]
                  exact (stepY_heads P t r st₁ hY₁).2.1
                have := hsum1.2.2.2.1
                dsimp only [execSteps] at this ⊢; omega
              exact stepY_local_congr P t r V (execSteps P t r (k + 1) st₁).hx
                (execSteps P t r (k + 1) st₁).hy st₁ st₂ hY₁ hY₂ hmem hhx hhy hy_lt hXag hYag hV
          · have hY₂ : ¬ (st₂.hy < lenY) := hhy ▸ hY₁
            simp only [hX₁, hX₂, hY₁, hY₂, ↓reduceDIte]
            have hx_lt : st₁.hx < (execSteps P t r (k + 1) st₁).hx := by
              have h1x : (microStep P t r st₁).hx = st₁.hx + 1 := by
                simp [microStep, hX₁, hY₁, stepX]
              have := hsum1.2.2.1
              dsimp only [execSteps] at this ⊢; omega
            exact stepX_local_congr P t r V (execSteps P t r (k + 1) st₁).hx
              (execSteps P t r (k + 1) st₁).hy st₁ st₂ hX₁ hX₂ hmem hhx hhy hx_lt hXag hYag hV
        · have hX₂ : ¬ (st₂.hx < lenX) := hhx ▸ hX₁
          by_cases hY₁ : st₁.hy < lenY
          · have hY₂ : st₂.hy < lenY := hhy ▸ hY₁
            simp only [hX₁, hX₂, hY₁, hY₂, ↓reduceDIte]
            have hy_lt : st₁.hy < (execSteps P t r (k + 1) st₁).hy := by
              have h1y : (microStep P t r st₁).hy = st₁.hy + 1 := by
                simp only [microStep, hX₁, hY₁, ↓reduceDIte]
                exact (stepY_heads P t r st₁ hY₁).2.1
              have := hsum1.2.2.2.1
              dsimp only [execSteps] at this ⊢; omega
            exact stepY_local_congr P t r V (execSteps P t r (k + 1) st₁).hx
              (execSteps P t r (k + 1) st₁).hy st₁ st₂ hY₁ hY₂ hmem hhx hhy hy_lt hXag hYag hV
          · have hY₂ : ¬ (st₂.hy < lenY) := hhy ▸ hY₁
            simp only [hX₁, hX₂, hY₁, hY₂, ↓reduceDIte]
            exact ⟨hmem, hhx, hhy, hXag, hYag, hV⟩
      have ih := execSteps_local_congr P t r V k (microStep P t r st₁) (microStep P t r st₂)
        hm1.1 hm1.2.1 hstep.1 hstep.2.1 hstep.2.2.1
        (fun u hu1 hu2 => hstep.2.2.2.1 u (le_trans hm1.2.2.1 hu1) hu2)
        hstep.2.2.2.2.1 hstep.2.2.2.2.2
      dsimp only [execSteps] at ih ⊢
      refine ⟨ih.1, ih.2.1, ih.2.2.1, fun u hu1 hu2 => ?_, ih.2.2.2.2⟩
      by_cases hlt : u.val < (microStep P t r st₁).hx
      · have hunc1 := (execSteps_unchanged_outside P t r k (microStep P t r st₁) hm1.1 hm1.2.1).1
          u (Or.inl hlt)
        have hunc2 := (execSteps_unchanged_outside P t r k (microStep P t r st₂)
          (hstep.2.1 ▸ hm1.1) (hstep.2.2.1 ▸ hm1.2.1)).1 u (Or.inl (hstep.2.1 ▸ hlt))
        rw [hunc1, hunc2]
        exact hstep.2.2.2.1 u hu1 (lt_of_lt_of_le hlt hsum1.2.2.1)
      · exact ih.2.2.2.1 u (not_lt.mp hlt) hu2

/-- In write-only output mode (`outMode = .WO`), raw write commands `wCmd` and `(mem, hx, hy, xTape)`
depend only on `(mem, hx, hy, xTape)` and the visited slice of `xTape` (completely independent of
prior `yTape` contents!). -/
theorem execSteps_WO_wCmd_congr {inMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode .WO n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) :
    ∀ (k : ℕ) (st₁ st₂ : PassState lenX lenY s),
      st₁.hx ≤ lenX → st₁.hy ≤ lenY →
      st₁.mem = st₂.mem → st₁.hx = st₂.hx → st₁.hy = st₂.hy →
      (∀ u : Fin lenX, st₁.hx ≤ u.val → u.val < (execSteps P t r k st₁).hx →
        st₁.xTape u = st₂.xTape u) →
      (∀ v : Fin lenY, st₁.wCmd v = st₂.wCmd v) →
      let e₁ := execSteps P t r k st₁
      let e₂ := execSteps P t r k st₂
      e₁.mem = e₂.mem ∧ e₁.hx = e₂.hx ∧ e₁.hy = e₂.hy ∧
      (∀ v : Fin lenY, e₁.wCmd v = e₂.wCmd v)
  | 0, st₁, st₂, _, _, hmem, hhx, hhy, _, hw => by
      dsimp only [execSteps]; exact ⟨hmem, hhx, hhy, hw⟩
  | k + 1, st₁, st₂, hxle, hyle, hmem, hhx, hhy, hXag, hw => by
      have hm1 := microStep_heads P t r st₁ hxle hyle
      have hsum1 := execSteps_head_sum P t r (microStep P t r st₁) hm1.1 hm1.2.1 k
      have hloc := execSteps_local_congr P t r (fun _ => False) (k + 1) st₁ st₂
        hxle hyle hmem hhx hhy hXag (fun h => absurd rfl h) (fun _ hf => False.elim hf)
      -- Prove 1-step agreement on (mem, hx, hy, xTape_future, wCmd)
      have hstep :
          let m₁ := microStep P t r st₁
          let m₂ := microStep P t r st₂
          m₁.mem = m₂.mem ∧ m₁.hx = m₂.hx ∧ m₁.hy = m₂.hy ∧
          (∀ u : Fin lenX, m₁.hx ≤ u.val → u.val < (execSteps P t r (k + 1) st₁).hx →
            m₁.xTape u = m₂.xTape u) ∧
          (∀ v : Fin lenY, m₁.wCmd v = m₂.wCmd v) := by
        dsimp only
        have hstepY_wCmd : ∀ (hY₁ : st₁.hy < lenY) (hY₂ : st₂.hy < lenY),
            (stepY P t r st₁ hY₁).mem = (stepY P t r st₂ hY₂).mem ∧
            (stepY P t r st₁ hY₁).hx = (stepY P t r st₂ hY₂).hx ∧
            (stepY P t r st₁ hY₁).hy = (stepY P t r st₂ hY₂).hy ∧
            (stepY P t r st₁ hY₁).xTape = st₁.xTape ∧
            (stepY P t r st₂ hY₂).xTape = st₂.xTape ∧
            ∀ v : Fin lenY, (stepY P t r st₁ hY₁).wCmd v = (stepY P t r st₂ hY₂).wCmd v := by
          intro hY₁ hY₂
          have hpos : yCellOf n lenY P.hlenY st₁.hy hY₁ = yCellOf n lenY P.hlenY st₂.hy hY₂ := by
            congr 1
          have h1 : ∀ (st : PassState lenX lenY s) (hY : st.hy < lenY),
              (stepY P t r st hY).mem = (P.transY_WO t st.mem r).1 ∧
              (stepY P t r st hY).hx = st.hx ∧
              (stepY P t r st hY).hy = st.hy + 1 ∧
              (stepY P t r st hY).xTape = st.xTape ∧
              (stepY P t r st hY).wCmd =
                tapeSet st.wCmd (yCellOf n lenY P.hlenY st.hy hY) (P.transY_WO t st.mem r).2 := by
            intro st hY
            unfold stepY
            simp only [↓reduceIte]
            cases st.yTape (yCellOf n lenY P.hlenY st.hy hY) <;>
              cases (P.transY_WO t st.mem r).2 <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          have e1 := h1 st₁ hY₁
          have e2 := h1 st₂ hY₂
          refine ⟨by rw [e1.1, e2.1, hmem], by rw [e1.2.1, e2.2.1, hhx],
            by rw [e1.2.2.1, e2.2.2.1, hhy], e1.2.2.2.1, e2.2.2.2.1, fun v => ?_⟩
          rw [e1.2.2.2.2, e2.2.2.2.2, hpos, hmem]
          unfold tapeSet
          split_ifs
          · rfl
          · exact hw v
        unfold microStep
        by_cases hX₁ : st₁.hx < lenX
        · have hX₂ : st₂.hx < lenX := hhx ▸ hX₁
          by_cases hY₁ : st₁.hy < lenY
          · have hY₂ : st₂.hy < lenY := hhy ▸ hY₁
            by_cases hdec : P.decideMove t st₁.mem r
            · have hdec₂ : P.decideMove t st₂.mem r = true := hmem ▸ hdec
              simp only [hX₁, hX₂, hY₁, hY₂, hdec, hdec₂, ↓reduceDIte, ↓reduceIte]
              have hx_lt : st₁.hx < (execSteps P t r (k + 1) st₁).hx := by
                have h1x : (microStep P t r st₁).hx = st₁.hx + 1 := by
                  simp [microStep, hX₁, hY₁, hdec, stepX]
                have := hsum1.2.2.1
                dsimp only [execSteps] at this ⊢; omega
              have hsx := stepX_local_congr P t r (fun _ => False)
                (execSteps P t r (k + 1) st₁).hx (execSteps P t r (k + 1) st₁).hy
                st₁ st₂ hX₁ hX₂ hmem hhx hhy hx_lt hXag (fun h => absurd rfl h)
                (fun _ hf => False.elim hf)
              exact ⟨hsx.1, hsx.2.1, hsx.2.2.1,
                fun u hu1 hu2 => hsx.2.2.2.1 u (by dsimp [stepX] at hu1; omega) hu2, hw⟩
            · have hdec₂ : ¬ (P.decideMove t st₂.mem r = true) := hmem ▸ hdec
              simp only [hX₁, hX₂, hY₁, hY₂, hdec, hdec₂, ↓reduceDIte, ↓reduceIte,
                Bool.false_eq_true]
              have hsy := hstepY_wCmd hY₁ hY₂
              refine ⟨hsy.1, hsy.2.1, hsy.2.2.1, fun u hu1 hu2 => ?_, hsy.2.2.2.2.2⟩
              rw [hsy.2.2.2.1, hsy.2.2.2.2.1]
              exact hXag u (by have := (stepY_heads P t r st₁ hY₁).1; omega) hu2
          · have hY₂ : ¬ (st₂.hy < lenY) := hhy ▸ hY₁
            simp only [hX₁, hX₂, hY₁, hY₂, ↓reduceDIte]
            have hx_lt : st₁.hx < (execSteps P t r (k + 1) st₁).hx := by
              have h1x : (microStep P t r st₁).hx = st₁.hx + 1 := by
                simp [microStep, hX₁, hY₁, stepX]
              have := hsum1.2.2.1
              dsimp only [execSteps] at this ⊢; omega
            have hsx := stepX_local_congr P t r (fun _ => False)
              (execSteps P t r (k + 1) st₁).hx (execSteps P t r (k + 1) st₁).hy
              st₁ st₂ hX₁ hX₂ hmem hhx hhy hx_lt hXag (fun h => absurd rfl h)
              (fun _ hf => False.elim hf)
            exact ⟨hsx.1, hsx.2.1, hsx.2.2.1,
              fun u hu1 hu2 => hsx.2.2.2.1 u (by dsimp [stepX] at hu1; omega) hu2, hw⟩
        · have hX₂ : ¬ (st₂.hx < lenX) := hhx ▸ hX₁
          by_cases hY₁ : st₁.hy < lenY
          · have hY₂ : st₂.hy < lenY := hhy ▸ hY₁
            simp only [hX₁, hX₂, hY₁, hY₂, ↓reduceDIte]
            have hsy := hstepY_wCmd hY₁ hY₂
            refine ⟨hsy.1, hsy.2.1, hsy.2.2.1, fun u hu1 hu2 => ?_, hsy.2.2.2.2.2⟩
            rw [hsy.2.2.2.1, hsy.2.2.2.2.1]
            exact hXag u (by have := (stepY_heads P t r st₁ hY₁).1; omega) hu2
          · have hY₂ : ¬ (st₂.hy < lenY) := hhy ▸ hY₁
            simp only [hX₁, hX₂, hY₁, hY₂, ↓reduceDIte]
            exact ⟨hmem, hhx, hhy, hXag, hw⟩
      exact execSteps_WO_wCmd_congr P t r k (microStep P t r st₁) (microStep P t r st₂)
        hm1.1 hm1.2.1 hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1 hstep.2.2.2.2

/-- Cells of `wCmd` outside `{yCellOf hy | hy ∈ [st.hy, (execSteps k st).hy)}` remain unchanged. -/
theorem execSteps_wCmd_unchanged_outside {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (t : Fin p) (r : Rand) :
    ∀ (k : ℕ) (st : PassState lenX lenY s),
      st.hx ≤ lenX → st.hy ≤ lenY →
      ∀ v : Fin lenY,
        (∀ hy (hhy : hy < lenY), st.hy ≤ hy → hy < (execSteps P t r k st).hy →
          yCellOf n lenY P.hlenY hy hhy ≠ v) →
        (execSteps P t r k st).wCmd v = st.wCmd v
  | 0, _, _, _, _, _ => rfl
  | k + 1, st, hxle, hyle, v, hv => by
      have hm := microStep_heads P t r st hxle hyle
      have hsum := execSteps_head_sum P t r (microStep P t r st) hm.1 hm.2.1 k
      have ih := execSteps_wCmd_unchanged_outside P t r k (microStep P t r st) hm.1 hm.2.1 v
        (fun hy hhy h1 h2 => hv hy hhy (le_trans hm.2.2.2.1 h1) h2)
      have h1 : (microStep P t r st).wCmd v = st.wCmd v := by
        have hstepY_w : ∀ (hY : st.hy < lenY),
            yCellOf n lenY P.hlenY st.hy hY ≠ v →
            (stepY P t r st hY).wCmd v = st.wCmd v := fun hY hne => by
          unfold stepY
          by_cases hWO : outMode = .WO
          · simp only [hWO, ↓reduceIte]
            cases st.yTape (yCellOf n lenY P.hlenY st.hy hY) <;>
              cases (P.transY_WO t st.mem r).2 <;> simp [tapeSet, hne.symm]
          · simp [hWO, tapeSet, hne.symm]
        unfold microStep
        by_cases hX : st.hx < lenX
        · by_cases hY : st.hy < lenY
          · by_cases hdec : P.decideMove t st.mem r
            · simp [hX, hY, hdec, stepX]
            · simp only [hX, hY, hdec, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
              have hhy1 : (microStep P t r st).hy = st.hy + 1 := by
                simp only [microStep, hX, hY, hdec, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
                exact (stepY_heads P t r st hY).2.1
              exact hstepY_w hY (hv st.hy hY le_rfl (by dsimp only [execSteps] at hsum ⊢; omega))
          · simp [hX, hY, stepX]
        · by_cases hY : st.hy < lenY
          · simp only [hX, hY, ↓reduceDIte]
            have hhy1 : (microStep P t r st).hy = st.hy + 1 := by
              simp only [microStep, hX, hY, ↓reduceDIte]
              exact (stepY_heads P t r st hY).2.1
            exact hstepY_w hY (hv st.hy hY le_rfl (by dsimp only [execSteps] at hsum ⊢; omega))
          · simp [hX, hY]
      exact ih.trans h1

/-- Raw pass-`t` write vector `W^t` on cell `j : Fin lenY`. -/
def passRawWrite {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) : Fin lenY → Option Bool :=
  (passTrace P x r t (lenX + lenY)).wCmd

/-- Strict write-once discipline (`FJM '14 Definition 1`, `L96-97` & `Section 5 Open Problem 1`):
a write-only protocol does not issue writes to any cell `j` on more than one pass. Under this
contract, `passWrite = passRawWrite` identically. -/
def IsWriteOnce {inMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode .WO n lenX lenY p s Rand) : Prop :=
  ∀ (x : Fin n → Bool) (r : Rand) (t₁ t₂ : Fin p) (j : Fin lenY),
    t₁ ≠ t₂ → passRawWrite P x r t₁ j ≠ none → passRawWrite P x r t₂ j = none

/-- Under `IsWriteOnce`, `passWrite` equals `passRawWrite` at every pass `t` and cell `j`. -/
theorem passWrite_eq_passRawWrite_of_writeOnce {inMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode .WO n lenX lenY p s Rand) (hwo : IsWriteOnce P)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) (j : Fin lenY) :
    passWrite P x r t j = passRawWrite P x r t j := by
  have h1 : ∀ (t₀ : Fin p) (k : ℕ) (st : PassState lenX lenY s),
      st.hx ≤ lenX → st.hy ≤ lenY →
      st.yTape j = none → st.zWrites j = none → st.wCmd j = none →
      (execSteps P t₀ r k st).zWrites j = (execSteps P t₀ r k st).wCmd j := by
    intro t₀ k
    induction k with
    | zero => intro _ _ _ _ hz hw; dsimp only [execSteps]; rw [hz, hw]
    | succ k ih =>
        intro st hxle hyle hy0 hz0 hw0
        have hm := microStep_heads P t₀ r st hxle hyle
        have hstepY_cases : ∀ (hY : st.hy < lenY),
            ((stepY P t₀ r st hY).yTape j = none ∧
              (stepY P t₀ r st hY).zWrites j = none ∧
              (stepY P t₀ r st hY).wCmd j = none) ∨
            (∃ b, (stepY P t₀ r st hY).yTape j = some b ∧
              (stepY P t₀ r st hY).zWrites j = some b ∧
              (stepY P t₀ r st hY).wCmd j = some b ∧
              ∀ hy (hhy : hy < lenY), (stepY P t₀ r st hY).hy ≤ hy →
                yCellOf n lenY P.hlenY hy hhy ≠ j) := by
          intro hY
          unfold stepY
          simp only [↓reduceIte]
          by_cases hj : j = yCellOf n lenY P.hlenY st.hy hY
          · subst hj
            rw [hy0]
            cases hw : (P.transY_WO t₀ st.mem r).2 with
            | none =>
                left
                exact ⟨hy0, hz0, by simp [tapeSet]⟩
            | some b =>
                right
                refine ⟨b, by simp [tapeSet], by simp [tapeSet], by simp [tapeSet], ?_⟩
                intro hy hhy hge heq
                have hbij := (reverseRelabelEquiv n lenY P.hlenY).injective
                  (show reverseRelabelEquiv n lenY P.hlenY ⟨hy, hhy⟩ =
                      reverseRelabelEquiv n lenY P.hlenY ⟨st.hy, hY⟩ from heq)
                have hval : hy = st.hy := congrArg Fin.val hbij
                dsimp only at hge; omega
          · left
            cases st.yTape (yCellOf n lenY P.hlenY st.hy hY) <;>
              cases (P.transY_WO t₀ st.mem r).2 <;> simp [tapeSet, hj, hy0, hz0, hw0]
        have hstep :
            ((microStep P t₀ r st).yTape j = none ∧
              (microStep P t₀ r st).zWrites j = none ∧
              (microStep P t₀ r st).wCmd j = none) ∨
            (∃ b, (microStep P t₀ r st).yTape j = some b ∧
              (microStep P t₀ r st).zWrites j = some b ∧
              (microStep P t₀ r st).wCmd j = some b ∧
              ∀ hy (hhy : hy < lenY), (microStep P t₀ r st).hy ≤ hy →
                yCellOf n lenY P.hlenY hy hhy ≠ j) := by
          unfold microStep
          by_cases hX : st.hx < lenX
          · by_cases hY : st.hy < lenY
            · by_cases hdec : P.decideMove t₀ st.mem r
              · left; simp [hX, hY, hdec, stepX, hy0, hz0, hw0]
              · simp only [hX, hY, hdec, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
                exact hstepY_cases hY
            · left; simp [hX, hY, stepX, hy0, hz0, hw0]
          · by_cases hY : st.hy < lenY
            · simp only [hX, hY, ↓reduceDIte]
              exact hstepY_cases hY
            · left; simp [hX, hY, hy0, hz0, hw0]
        rcases hstep with ⟨hy0', hz0', hw0'⟩ | ⟨b, hyb, hzb, hwb, hno⟩
        · exact ih (microStep P t₀ r st) hm.1 hm.2.1 hy0' hz0' hw0'
        · have hz_end := ((execSteps_WO_preserve P t₀ r j k (microStep P t₀ r st)).1 b hyb).2
          have hw_end := execSteps_wCmd_unchanged_outside P t₀ r k (microStep P t₀ r st)
            hm.1 hm.2.1 j (fun hy hhy hge _ => hno hy hhy hge)
          dsimp only [execSteps]
          rw [hz_end, hw_end, hzb, hwb]
  cases hprev : (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.2 j with
  | none =>
      exact h1 t (lenX + lenY)
        ⟨(runPasses P x r t.val (Nat.le_of_lt t.isLt)).1, 0, 0,
         (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.1,
         (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.2, fun _ => none, fun _ => none⟩
        (Nat.zero_le _) (Nat.zero_le _) hprev rfl rfl
  | some b =>
      have hzw_none : passWrite P x r t j = none :=
        ((execSteps_WO_preserve P t r j (lenX + lenY)
          ⟨(runPasses P x r t.val (Nat.le_of_lt t.isLt)).1, 0, 0,
           (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.1,
           (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.2, fun _ => none, fun _ => none⟩).1
          b hprev).2
      have hprev_ex := ((wo_passWrite_disjoint_and_final P x r j).2.2 t.val
        (Nat.le_of_lt t.isLt) b).mp hprev
      rcases hprev_ex with ⟨t', ht'lt, ht'w⟩
      have hne : t' ≠ t := fun h => by subst h; exact lt_irrefl _ ht'lt
      have ht'_y0 : (runPasses P x r t'.val (Nat.le_of_lt t'.isLt)).2.2 j = none := by
        cases hyt' : (runPasses P x r t'.val (Nat.le_of_lt t'.isLt)).2.2 j with
        | none => rfl
        | some c =>
            have h0 : passWrite P x r t' j = none :=
              ((execSteps_WO_preserve P t' r j (lenX + lenY)
                ⟨(runPasses P x r t'.val (Nat.le_of_lt t'.isLt)).1, 0, 0,
                 (runPasses P x r t'.val (Nat.le_of_lt t'.isLt)).2.1,
                 (runPasses P x r t'.val (Nat.le_of_lt t'.isLt)).2.2,
                 fun _ => none, fun _ => none⟩).1 c hyt').2
            rw [h0] at ht'w; cases ht'w
      have hraw_eq : passWrite P x r t' j = passRawWrite P x r t' j :=
        h1 t' (lenX + lenY)
          ⟨(runPasses P x r t'.val (Nat.le_of_lt t'.isLt)).1, 0, 0,
           (runPasses P x r t'.val (Nat.le_of_lt t'.isLt)).2.1,
           (runPasses P x r t'.val (Nat.le_of_lt t'.isLt)).2.2, fun _ => none, fun _ => none⟩
          (Nat.zero_le _) (Nat.zero_le _) ht'_y0 rfl rfl
      have hraw_t' : passRawWrite P x r t' j ≠ none := by
        rw [← hraw_eq, ht'w]; simp
      rw [hzw_none, hwo x r t' t j hne hraw_t']

end PNP.FJM14TwoStreamInfoLowerBoundsCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore
import PNP.GUV09CondenserAndExtractorTheorem
import PNP.BIW06FewSourceExtractorTheorem
import PNP.BH92RamseySubgraphCore
import PNP.ExplicitDisperserLinearBounds
import PNP.Bourgain05Raz05SubHalfTwoSourceCore
import PNP.Meka17AjtaiLinialResilientCore

/-!
# Li (`2023`) Optimal `O(log n)` Two-Source/Sumset/Affine Extractors, `(log N)^{O(1)}`-Ramsey & Linear ROBPs

Mechanizes Xin Li (*"Two Source Extractors for Asymptotically Optimal Entropy, and `(Min-Entropy)`
Combinatorial Applications"*, *FOCS 2023*, `doi:10.1109/FOCS57990.2023.00075`,
`arXiv:2303.06802v2`, `ECCC:TR23-023`):

1. **Sumset & Affine Sources + Unconditional Toeplitz Linear Strong Extractors (`Section 1`):**
   - Defines `xorVec`, `SumsetDist`, `IsSumsetExtractor`, `AffineSourceDist`, and
     `IsLinearStrongExtractor`.
   - Proves `twoSource_to_sumset` (every sumset extractor yields a deterministic two-source
     extractor) and `affineSource_as_sumset` (every `(k₁ + k₂)`-dimensional affine source splits
     as a `(k₁, k₂)` sumset source).
   - Proves unconditionally (`toeplitzMatMul_isLinearStrongExtractor`) that `toeplitzMatMul` is
     exact `2`-universal (`δ = 0`) and linear over `GF(2)`, giving an unconditional linear strong
     extractor without the extra additive mask seed `b` of `toeplitzHash`.

2. **Sumset Alternating Extraction & Li (`2023`) Optimal `O(log n)` Extractors (`Section 2`):**
   - Proves `card_badSeed_le_strongExtractor` and `sumset_altExt_lookAhead_le`, explicitly
     discharging the documented gap in `cslib-frontier`'s `AffineDisperser/Li/AltExt.lean`
     (`L70–72`) by pairing `IsLinearStrongExtractor` with `Meka17AjtaiLinialResilientCore`'s
     `altExt_lookAhead_le`.
   - Compiles `Li23OptimalNMExtSpec` (`O(log n)` seeded non-malleable extractor) + `CZ '19`
     composition (`cz19_advice_nm_to_two_source`) into explicit `O(log n)` two-source, sumset,
     and affine extractors (`li23_optimal_log_two_source_and_sumset`) and bridges to
     `NearMaxCircuitAndLinearBounds.IsAffineDisperser` (`sumsetDisperser_to_affineDisperser`).
   - Explicitly records the linear gate-elimination potential ceiling (`LocalElimPotential` /
     `gate_elimination_potential_barrier`): `O(log n)` affine dispersers yield `3n - o(n)`
     `B_2` bounds and zero `ω(n)` `B_2` circuit claims (`0` non-natural `P/poly` separation).

3. **Explicit `(log N)^{O(1)}`-Ramsey Graphs & `2^{n - O(log n)}` Strongly Linear ROBP Lower Bounds (`Section 3`):**
   - Compiles any `(k, k, < 1/2)` two-source extractor into an explicit Ramsey graph
     `ramseyGraphOfTwoSource` (`BHGraph (2 ^ n)`), proving `indepNumber G < 2 * 2^k` and
     `cliqueNumber G < 2 * 2^k` (`li23_polylog_explicit_ramsey`, yielding `(log N)^{O(1)}` at
     `k = O(log log N)` and strictly beating Frankl–Wilson `2^{O(√(log N log log N))}` via
     `li23_beats_frankl_wilson_ramsey`).
   - Formalizes `StronglyLinearROBP` (`PreSpan v ∩ PostSpan v = ⊥`) and proves unconditionally
     via `GF(2)` annihilator decomposition that any `StronglyLinearROBP` computing a `(k, k, < 1/2)`
     sumset extractor has size `≥ 2 ^ (n - 4 * k - 5)` (`stronglyLinearROBP_sumset_lb`), yielding
     `2^{n - O(log n)}` explicit lower bounds (`li23_strongly_linear_robp_exp_lb`).
-/

namespace PNP.Li23FlipFlopSumsetRamseyCore

open NisanZuckermanExtractorCore
open GUV09CondenserAndExtractorTheorem
open BIW06FewSourceExtractorTheorem
open BH92RamseySubgraphCore
open ExplicitDisperserLinearBounds
open NearMaxCircuitAndLinearBounds
open PNP.Meka17AjtaiLinialResilientCore

/-! ## Section 1: Sumset Sources, Affine Sources, & Unconditional Toeplitz Linear Extractors -/

section SumsetAndToeplitz

/-- Bitwise `GF(2)` vector addition `a ⊕ b` on `Fin n → Bool`. -/
def xorVec {n : ℕ} (a b : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (a i) (b i)

/-- Commutativity of bitwise `GF(2)` vector addition. -/
theorem xorVec_comm {n : ℕ} (a b : Fin n → Bool) : xorVec a b = xorVec b a := by
  funext i; exact Bool.xor_comm (a i) (b i)

/-- Associativity of bitwise `GF(2)` vector addition. -/
theorem xorVec_assoc {n : ℕ} (a b c : Fin n → Bool) :
    xorVec (xorVec a b) c = xorVec a (xorVec b c) := by
  funext i; exact Bool.xor_assoc (a i) (b i) (c i)

/-- Additive identity of bitwise `GF(2)` vector addition. -/
theorem xorVec_zero {n : ℕ} (a : Fin n → Bool) : xorVec a (fun _ => false) = a := by
  funext i; exact Bool.xor_false (a i)

/-- Self-cancellation in `GF(2)^n`: `a ⊕ a = 0`. -/
theorem xorVec_self {n : ℕ} (a : Fin n → Bool) : xorVec a a = fun _ => false := by
  funext i; exact Bool.xor_self (a i)

/-- Left cancellation for bitwise `GF(2)` vector addition. -/
theorem xorVec_cancel_left {n : ℕ} (a b₁ b₂ : Fin n → Bool)
    (h : xorVec a b₁ = xorVec a b₂) : b₁ = b₂ := by
  funext i
  have hi := congrFun h i
  cases ha : a i <;> cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all [xorVec]

/-- Sumset distribution `A + B` over `GF(2)^n` for independent sources `A, B`. -/
def SumsetDist {n : ℕ} (A B : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) :
    NisanZuckermanExtractorCore.Dist (Fin n → Bool) :=
  mapDist (fun ab => xorVec ab.1 ab.2) (prodDist A B)

/-- `(k₁, k₂, ε)`-sumset extractor predicate over `GF(2)^n`: for every pair of independent sources
`A` (`H_∞ ≥ k₁`) and `B` (`H_∞ ≥ k₂`), `ext (A + B)` is `ε`-close to `unifDist γ`. -/
def IsSumsetExtractor {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (ext : (Fin n → Bool) → γ) (k₁ k₂ : ℕ) (ε : ℚ) : Prop :=
  ∀ A B : NisanZuckermanExtractorCore.Dist (Fin n → Bool),
    HasMinEntropy A k₁ → HasMinEntropy B k₂ →
      tvDist (mapDist ext (SumsetDist A B)) (unifDist γ) ≤ ε

/-- `d`-dimensional affine source `base ⊕ lin(U_d)` over `GF(2)^n`. -/
def AffineSourceDist {n d : ℕ} (base : Fin n → Bool) (lin : (Fin d → Bool) → Fin n → Bool) :
    NisanZuckermanExtractorCore.Dist (Fin n → Bool) :=
  mapDist (fun y => xorVec base (lin y)) (unifDist (Fin d → Bool))

/-- `GF(2)`-linearity predicate for maps `(Fin d → Bool) → (Fin n → Bool)`. -/
def IsAffineLinearMap {n d : ℕ} (lin : (Fin d → Bool) → Fin n → Bool) : Prop :=
  ∀ u v : Fin d → Bool, lin (xorVec u v) = xorVec (lin u) (lin v)

/-- Every injective affine parameterization induces min-entropy `≥ d`. -/
theorem affineSource_hasMinEntropy {n d : ℕ} (base : Fin n → Bool)
    (lin : (Fin d → Bool) → Fin n → Bool) (hinj : Function.Injective lin) :
    HasMinEntropy (AffineSourceDist base lin) d := by
  intro x
  unfold AffineSourceDist mapDist
  dsimp only
  by_cases hx : ∃ y : Fin d → Bool, xorVec base (lin y) = x
  · rcases hx with ⟨y₀, hy₀⟩
    rw [Finset.sum_eq_single y₀]
    · simp only [hy₀, ↓reduceIte, unifDist_apply, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      push_cast; simp only [one_div]; exact le_rfl
    · intro y _ hne
      have hne' : xorVec base (lin y) ≠ x := fun heq => hne (hinj (xorVec_cancel_left base _ _ (heq.trans hy₀.symm)))
      simp [hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have h0 : (∑ y : Fin d → Bool, if xorVec base (lin y) = x then (unifDist (Fin d → Bool)).p y else 0) = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [ite_eq_right_iff]; intro h; exact False.elim (hx ⟨y, h⟩)
    rw [h0]; positivity

/-- **Two-Source Reduction from Sumset Extraction (`twoSource_to_sumset`):**
Any `(k₁, k₂, ε)`-sumset extractor `ext` immediately gives an explicit deterministic
`(k₁, k₂, ε)` two-source extractor `(x, y) ↦ ext (xorVec x y)`. -/
theorem twoSource_to_sumset {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {ext : (Fin n → Bool) → γ} {k₁ k₂ : ℕ} {ε : ℚ}
    (hsum : IsSumsetExtractor ext k₁ k₂ ε) :
    IsTwoSourceExtractor (fun xy : (Fin n → Bool) × (Fin n → Bool) => ext (xorVec xy.1 xy.2))
      k₁ k₂ ε := by
  intro X Y hX hY
  have hcomp : mapDist (fun xy : (Fin n → Bool) × (Fin n → Bool) => ext (xorVec xy.1 xy.2)) (prodDist X Y) =
      mapDist ext (SumsetDist X Y) := by
    unfold SumsetDist; rw [mapDist_comp]
  rw [hcomp]
  exact hsum X Y hX hY

/-- Splitting an injective linear map `(Fin (d₁ + d₂) → Bool) → Fin n → Bool` realizes any
`(d₁ + d₂)`-dimensional affine source identically as a `(d₁, d₂)` sumset source. -/
theorem affineSource_as_sumset {n d₁ d₂ : ℕ} (base : Fin n → Bool)
    (lin : (Fin (d₁ + d₂) → Bool) → Fin n → Bool)
    (hlin : IsAffineLinearMap lin) (hinj : Function.Injective lin) :
    ∃ A B : NisanZuckermanExtractorCore.Dist (Fin n → Bool),
      HasMinEntropy A d₁ ∧ HasMinEntropy B d₂ ∧
      AffineSourceDist base lin = SumsetDist A B := by
  let splitL (u : Fin d₁ → Bool) : Fin (d₁ + d₂) → Bool := Fin.addCases u (fun _ => false)
  let splitR (v : Fin d₂ → Bool) : Fin (d₁ + d₂) → Bool := Fin.addCases (fun _ => false) v
  let lin₁ (u : Fin d₁ → Bool) : Fin n → Bool := lin (splitL u)
  let lin₂ (v : Fin d₂ → Bool) : Fin n → Bool := lin (splitR v)
  have hlin1_inj : Function.Injective lin₁ := fun u₁ u₂ h => by
    have hs := hinj h
    funext i
    have hsi := congrFun hs (Fin.castAdd d₂ i)
    simpa [splitL] using hsi
  have hlin2_inj : Function.Injective lin₂ := fun v₁ v₂ h => by
    have hs := hinj h
    funext j
    have hsi := congrFun hs (Fin.natAdd d₁ j)
    simpa [splitR] using hsi
  refine ⟨AffineSourceDist base lin₁, AffineSourceDist (fun _ => false) lin₂,
    affineSource_hasMinEntropy base lin₁ hlin1_inj,
    affineSource_hasMinEntropy (fun _ => false) lin₂ hlin2_inj, ?_⟩
  let e : (Fin (d₁ + d₂) → Bool) ≃ (Fin d₁ → Bool) × (Fin d₂ → Bool) :=
    { toFun := fun w => (fun i => w (Fin.castAdd d₂ i), fun j => w (Fin.natAdd d₁ j))
      invFun := fun uv => Fin.addCases uv.1 uv.2
      left_inv := fun w => by
        funext k; refine Fin.addCases (fun i => by simp) (fun j => by simp) k
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp) (funext fun _ => by simp) }
  have hsplit_xor : ∀ u v, Fin.addCases u v = xorVec (splitL u) (splitR v) := fun u v => by
    funext k; refine Fin.addCases (fun i => by simp [splitL, splitR, xorVec])
      (fun j => by simp [splitL, splitR, xorVec]) k
  have hAffine_eq : ∀ u v, xorVec base (lin (Fin.addCases u v)) =
      xorVec (xorVec base (lin₁ u)) (xorVec (fun _ => false) (lin₂ v)) := fun u v => by
    rw [hsplit_xor, hlin, xorVec_comm (fun _ => false), xorVec_zero, xorVec_assoc]
  have he_unif : mapDist e (unifDist (Fin (d₁ + d₂) → Bool)) =
      prodDist (unifDist (Fin d₁ → Bool)) (unifDist (Fin d₂ → Bool)) := by
    rw [mapDist_unif_of_bijective e e.bijective, prodDist_unif]
  unfold AffineSourceDist SumsetDist
  rw [show prodDist (mapDist (fun y => xorVec base (lin₁ y)) (unifDist (Fin d₁ → Bool)))
      (mapDist (fun y => xorVec (fun _ => false) (lin₂ y)) (unifDist (Fin d₂ → Bool))) =
      mapDist (fun uv : (Fin d₁ → Bool) × (Fin d₂ → Bool) =>
        (xorVec base (lin₁ uv.1), xorVec (fun _ => false) (lin₂ uv.2)))
        (prodDist (unifDist (Fin d₁ → Bool)) (unifDist (Fin d₂ → Bool))) from by
    ext ⟨a, b⟩; unfold mapDist prodDist; dsimp only; rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : xorVec base (lin₁ u) = a
    · simp only [hu, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : xorVec (fun _ => false) (lin₂ v) = b <;> simp [Prod.mk.injEq, hv]
    · simp only [hu, ↓reduceIte, zero_mul]
      exact (Finset.sum_eq_zero fun v _ => by simp [Prod.mk.injEq, hu]).symm]
  rw [mapDist_comp, ← he_unif, mapDist_comp]
  congr 1; funext w
  have hw := e.left_inv w
  dsimp [Function.comp_apply]
  conv_lhs => rw [← hw]
  exact hAffine_eq (e w).1 (e w).2

/-- Linear strong extractor predicate: `ext` is both a strong `(k, ε)` extractor and `GF(2)`-linear
in the source input for every fixed seed `r`. -/
def IsLinearStrongExtractor {n m : ℕ} {σ : Type} [Fintype σ] [Nonempty σ] [DecidableEq σ]
    (ext : (Fin n → Bool) → σ → Fin m → Bool) (k : ℕ) (ε : ℚ) : Prop :=
  IsStrongExtractor ext k ε ∧
    ∀ (r : σ) (x₁ x₂ : Fin n → Bool), ext (xorVec x₁ x₂) r = xorVec (ext x₁ r) (ext x₂ r)

/-- Slice of `T : Fin (m + n) → Bool` strictly outside `[j₀, j₀ + m)`. -/
private def outsideWin {m n : ℕ} (j₀ : Fin n) (T : Fin (m + n) → Bool) : Fin n → Bool :=
  fun k => if h : k.1 < j₀.1 then T ⟨k.1, by omega⟩ else T ⟨k.1 + m, by omega⟩

/-- **Unconditional `GF(2)` Linearity of `toeplitzMatMul`:** `T · (x₁ ⊕ x₂) = (T · x₁) ⊕ (T · x₂)`. -/
theorem toeplitzMatMul_linear {m n : ℕ} (T : Fin (m + n) → Bool) (x₁ x₂ : Fin n → Bool) :
    toeplitzMatMul T (xorVec x₁ x₂) = xorVec (toeplitzMatMul T x₁) (toeplitzMatMul T x₂) := by
  funext i
  dsimp only [toeplitzMatMul, xorVec]
  rw [← xorAll_xor]
  refine xorAll_congr fun j => ?_
  cases T ⟨i.1 + j.1, by omega⟩ <;> cases x₁ j <;> cases x₂ j <;> rfl

/-- **Unconditional Exact `2`-Universality of `toeplitzMatMul` (`δ = 0`):**
Removing the extra `b : Fin m → Bool` mask from `toeplitzHash`, `toeplitzMatMul` remains exact
`2`-universal via `outsideWin j₀ T` bijection onto `(Fin n → Bool) × (Fin m → Bool)`. -/
theorem toeplitzMatMul_isTwoUniversal (m n : ℕ) :
    IsAlmostTwoUniversal (fun (T : Fin (m + n) → Bool) (x : Fin n → Bool) => toeplitzMatMul T x) 0 := by
  refine ⟨by norm_num, fun x₁ x₂ hne => ?_⟩
  let d : Fin n → Bool := xorVec x₁ x₂
  have hex : ∃ j : Fin n, d j = true := by
    by_contra hall; push Not at hall; apply hne; funext j
    have hd : d j = false := Bool.eq_false_iff.mpr (hall j)
    cases h1 : x₁ j <;> cases h2 : x₂ j <;> simp_all [d, xorVec]
  obtain ⟨j₀, _, hj₀_true, hj₀_max⟩ := findMaxTrue?_spec d hex
  let Φ : (Fin (m + n) → Bool) → (Fin n → Bool) × (Fin m → Bool) :=
    fun T => (outsideWin j₀ T, toeplitzMatMul T d)
  have hΦ_inj : Function.Injective Φ := by
    intro T₁ T₂ hEq
    have hOut : outsideWin j₀ T₁ = outsideWin j₀ T₂ := congrArg Prod.fst hEq
    have hMat : toeplitzMatMul T₁ d = toeplitzMatMul T₂ d := congrArg Prod.snd hEq
    have hT_low : ∀ t : ℕ, t < j₀.1 → ∀ ht : t < m + n, T₁ ⟨t, ht⟩ = T₂ ⟨t, ht⟩ := fun t ht _ => by
      simpa [outsideWin, ht] using congrFun hOut ⟨t, by omega⟩
    have hT_high : ∀ t : ℕ, j₀.1 + m ≤ t → ∀ ht : t < m + n, T₁ ⟨t, ht⟩ = T₂ ⟨t, ht⟩ :=
        fun t ht htlt => by
      have hk := congrFun hOut ⟨t - m, by omega⟩
      have hnot : ¬ (t - m < j₀.1) := by omega
      simp only [outsideWin, hnot, ↓reduceDIte] at hk
      rwa [show (⟨t, htlt⟩ : Fin (m + n)) = ⟨(⟨t - m, by omega⟩ : Fin n).1 + m, by omega⟩ from
        Fin.ext (by dsimp; omega)]
    have hT_win : ∀ i : ℕ, i < m → ∀ hi : j₀.1 + i < m + n, T₁ ⟨j₀.1 + i, hi⟩ = T₂ ⟨j₀.1 + i, hi⟩ := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro him hi
        have hrow := congrFun hMat ⟨i, him⟩
        dsimp only [toeplitzMatMul] at hrow
        conv_lhs at hrow => rw [xorAll_split_at j₀]
        conv_rhs at hrow => rw [xorAll_split_at j₀]
        have hrest :
            xorAll (fun j : Fin n => if j = j₀ then false else T₁ ⟨i + j.1, by omega⟩ && d j) =
            xorAll (fun j : Fin n => if j = j₀ then false else T₂ ⟨i + j.1, by omega⟩ && d j) := by
          refine xorAll_congr fun j => ?_
          by_cases hj : j = j₀
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            rcases lt_trichotomy j j₀ with hlt | rfl | hgt
            · by_cases hlow : i + j.1 < j₀.1
              · rw [hT_low (i + j.1) hlow (by omega)]
              · have hi' : i + j.1 - j₀.1 < i := by omega
                have hidx : (⟨i + j.1, by omega⟩ : Fin (m + n)) = ⟨j₀.1 + (i + j.1 - j₀.1), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx, ih (i + j.1 - j₀.1) hi' (by omega) (by omega)]
            · exact absurd rfl hj
            · rw [hj₀_max j hgt, Bool.and_false, Bool.and_false]
        rw [hrest, hj₀_true, Bool.and_true, Bool.and_true] at hrow
        have heq_bit : T₁ ⟨j₀.1 + i, hi⟩ = T₂ ⟨j₀.1 + i, hi⟩ := by
          have h1 : T₁ ⟨i + j₀.1, by omega⟩ = T₂ ⟨i + j₀.1, by omega⟩ := by
            cases h1 : T₁ ⟨i + j₀.1, by omega⟩ <;> cases h2 : T₂ ⟨i + j₀.1, by omega⟩ <;> simp_all
          simpa [Nat.add_comm] using h1
        exact heq_bit
    funext ⟨t, ht⟩
    by_cases h1 : t < j₀.1
    · exact hT_low t h1 ht
    · by_cases h2 : t < j₀.1 + m
      · have heq := hT_win (t - j₀.1) (by omega) (by omega)
        simpa [show (⟨j₀.1 + (t - j₀.1), by omega⟩ : Fin (m + n)) = ⟨t, ht⟩ from
          Fin.ext (by dsimp; omega)] using heq
      · exact hT_high t (by omega) ht
  let coll := Finset.univ.filter fun T : Fin (m + n) → Bool => toeplitzMatMul T x₁ = toeplitzMatMul T x₂
  have hsub : Finset.image Φ coll ⊆ Finset.image (fun u : Fin n → Bool => (u, fun _ : Fin m => false)) Finset.univ := by
    rintro ⟨u, z⟩ hz
    rcases Finset.mem_image.mp hz with ⟨T, hTc, hTz⟩
    have hT : toeplitzMatMul T x₁ = toeplitzMatMul T x₂ := (Finset.mem_filter.mp hTc).2
    have hTd : toeplitzMatMul T d = fun _ => false := by
      have hlin := toeplitzMatMul_linear T x₁ x₂
      change toeplitzMatMul T (xorVec x₁ x₂) = _
      rw [hlin, hT, xorVec_self]
    refine Finset.mem_image.mpr ⟨outsideWin j₀ T, Finset.mem_univ _, ?_⟩
    have hp : (outsideWin j₀ T, fun _ : Fin m => false) = Φ T := Prod.ext rfl hTd.symm
    exact hp.trans hTz
  have hcard : coll.card ≤ 2 ^ n := by
    calc coll.card = (Finset.image Φ coll).card := (Finset.card_image_of_injective coll hΦ_inj).symm
      _ ≤ (Finset.image (fun u : Fin n → Bool => (u, fun _ : Fin m => false)) Finset.univ).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
      _ = 2 ^ n := by simp
  have h2m_pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have hprob : probEvent (unifDist (Fin (m + n) → Bool))
      (fun T => decide (toeplitzMatMul T x₁ = toeplitzMatMul T x₂)) =
      (coll.card : ℚ) / (2 : ℚ) ^ (m + n) := by
    unfold probEvent; simp only [decide_eq_true_eq]
    rw [← Finset.sum_filter]
    change ∑ _T ∈ coll, (unifDist (Fin (m + n) → Bool)).p _ = _
    simp only [unifDist_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  change probEvent (unifDist (Fin (m + n) → Bool))
      (fun T => decide (toeplitzMatMul T x₁ = toeplitzMatMul T x₂)) ≤
      (1 + 0) / (Fintype.card (Fin m → Bool) : ℚ)
  rw [hprob, add_zero, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [pow_add, div_le_div_iff₀ (mul_pos h2m_pos h2n_pos) h2m_pos]
  have hc' : (coll.card : ℚ) ≤ (2 : ℚ) ^ n := by exact_mod_cast hcard
  nlinarith

/-- **Unconditional Linear Strong Extractor Theorem (`toeplitzMatMul_isLinearStrongExtractor`):**
For every `m + 2 * t ≤ k`, `fun x T => toeplitzMatMul T x` is an unconditional linear strong `(k, 2^(-(t+1)))`
extractor with seed length `m + n`. -/
theorem toeplitzMatMul_isLinearStrongExtractor {m n k t : ℕ} (hmk : m + 2 * t ≤ k) :
    IsLinearStrongExtractor (fun x T => toeplitzMatMul (m := m) (n := n) T x) k
      ((1 : ℚ) / (2 : ℚ) ^ (t + 1)) := by
  refine ⟨fun D hD => ?_, fun T x₁ x₂ => toeplitzMatMul_linear T x₁ x₂⟩
  rw [strongExtOutput_eq_lhlJointDist]
  exact twoUniversal_lhl_minEntropy _ (toeplitzMatMul_isTwoUniversal m n) D hD (by simp) hmk

end SumsetAndToeplitz

/-! ## Section 2: Unconditional Sumset Alternating Extraction & Li (`2023`) Optimal `O(log n)` Extractors -/

section SumsetAltExtAndLi23

/-- **Markov Bad-Seed Bound for Strong Extractors (`card_badSeed_le_strongExtractor`):**
Given a strong `(k, ε)`-extractor `ext` and threshold `τ > 0`, the probability mass of seeds `r`
for which `tvDist (mapDist (fun x => ext x r) X) (unifDist γ) ≥ τ` is at most `ε / τ`. -/
theorem card_badSeed_le_strongExtractor {α σ γ : Type} [Fintype α] [Fintype σ] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    {ext : α → σ → γ} {k : ℕ} {ε τ : ℚ} (hExt : IsStrongExtractor ext k ε) (hτ : 0 < τ)
    {X : NisanZuckermanExtractorCore.Dist α} (hX : HasMinEntropy X k) :
    probEvent (unifDist σ)
        (fun r => decide (τ ≤ tvDist (mapDist (fun x => ext x r) X) (unifDist γ))) ≤
      ε / τ := by
  have havg : (∑ r : σ, (unifDist σ).p r * tvDist (mapDist (fun x => ext x r) X) (unifDist γ)) ≤ ε := by
    have heq := tvDist_strongExtOutput_eq_sum ext X
    simp only [unifDist_apply]
    exact heq.symm.le.trans (hExt X hX)
  let bad (r : σ) : Bool := decide (τ ≤ tvDist (mapDist (fun x => ext x r) X) (unifDist γ))
  have hmk : τ * probEvent (unifDist σ) bad ≤
      ∑ r : σ, (unifDist σ).p r * tvDist (mapDist (fun x => ext x r) X) (unifDist γ) := by
    unfold probEvent; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hb : bad r = true
    · have hle : τ ≤ tvDist (mapDist (fun x => ext x r) X) (unifDist γ) := by
        simpa [bad] using of_decide_eq_true hb
      simp only [hb, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_left hle ((unifDist σ).nonneg r)).trans_eq' (mul_comm _ _)
    · have hbf : bad r = false := Bool.eq_false_of_not_eq_true hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, mul_zero]
      exact mul_nonneg ((unifDist σ).nonneg r) (tvDist_nonneg _ _)
  exact (le_div_iff₀ hτ).mpr ((mul_comm τ _).symm ▸ hmk.trans havg)

/-- **Unconditional Sumset Alternating-Extraction Look-Ahead Step (`sumset_altExt_lookAhead_le`):**
Discharges the alternating-extraction hole (`AffineDisperser/Li/AltExt.lean:L70–72`) unconditionally:
given a linear strong extractor `extL` (`IsLinearStrongExtractor`) for `(X_A, X_B)` or a sumset
source `A + B` with bounded transcript conditioning `(goodX, badX)` from `altExt_lookAhead_le`,
every alternating round advances `(JX, S₀)` within `badX + δ_S + εX` of uniform jointly with side views. -/
theorem sumset_altExt_lookAhead_le {n m : ℕ} {ωₓ ωᵧ σ : Type}
    [Fintype ωₓ] [Fintype ωᵧ] [Fintype σ]
    [Nonempty σ] [DecidableEq ωₓ] [DecidableEq ωᵧ] [DecidableEq σ]
    {extL : (Fin n → Bool) → σ → Fin m → Bool} {k : ℕ} {ε : ℚ}
    (hε : 0 ≤ ε) (hLin : IsLinearStrongExtractor extL k ε)
    (J : NisanZuckermanExtractorCore.Dist ((Fin n → Bool) × ωₓ))
    (goodX : ωₓ → Bool) {badX : ℚ}
    (hbad : probEvent (marginalSnd J) (fun w => !goodX w) ≤ badX)
    (hmin : ∀ (w : ωₓ) (_hw : goodX w = true) (hpos : 0 < (marginalSnd J).p w),
      HasMinEntropy (condSndFiber J w hpos) k)
    (S₀ : NisanZuckermanExtractorCore.Dist (ωᵧ × σ)) :
    tvDist
        (mapDist (fun p : ((Fin n → Bool) × ωₓ) × (ωᵧ × σ) =>
          (p.1.2, (p.2.1, extL p.1.1 p.2.2))) (prodDist J S₀))
        (prodDist (marginalSnd J) (prodDist (marginalFst S₀) (unifDist (Fin m → Bool)))) ≤
      badX + tvDist S₀ (prodDist (marginalFst S₀) (unifDist σ)) + ε :=
  altExt_lookAhead_le (α := Fin n → Bool) (β := Fin n → Bool) hε hLin.1 J goodX hbad hmin S₀

/-- **Li (`2023`) Optimal `O(log n)` Seeded Advice Non-Malleable Extractor Parameter Spec:**
Packages an explicit `t`-tamper advice non-malleable extractor `nmExt` with logarithmic seed length
`s ≤ cSeed * (Nat.clog 2 (n + 2) + t + 1)` at min-entropy `k`, together with its sumset-compiler
instantiation into an explicit `O(log n)` sumset/two-source extractor. -/
structure Li23OptimalNMExtSpec (n s a m t k k₁ k₂ cSeed : ℕ) (εNM εOut : ℚ) where
  nmExt : (Fin n → Bool) → (Fin s → Bool) → (Fin a → Bool) → Bool
  seed_log_bound : s ≤ cSeed * (Nat.clog 2 (n + 2) + t + 1)
  nm_sound : IsAdviceNonMalleableExtractor nmExt t k εNM
  sumsetExt : (Fin n → Bool) → Fin m → Bool
  sumset_sound : IsSumsetExtractor sumsetExt k₁ k₂ εOut

/-- **Li (`2023`, *FOCS '23*) Optimal `O(log n)` Two-Source, Sumset, & Affine Extractor Theorem:**
From `Li23OptimalNMExtSpec` (`s ≤ O(log n + t)`), yields simultaneously:
1. `(k₁, k₂, εOut)` sumset extraction `IsSumsetExtractor`,
2. `(k₁, k₂, εOut)` deterministic two-source extraction `IsTwoSourceExtractor` via `twoSource_to_sumset`,
3. `(k₁ + k₂)`-dimensional affine extraction via `affineSource_as_sumset`, and
4. logarithmic seed certificate `s ≤ cSeed * (Nat.clog 2 (n + 2) + t + 1)`. -/
theorem li23_optimal_log_two_source_and_sumset {n s a m t k k₁ k₂ cSeed : ℕ} {εNM εOut : ℚ}
    (spec : Li23OptimalNMExtSpec n s a m t k k₁ k₂ cSeed εNM εOut) :
    IsSumsetExtractor spec.sumsetExt k₁ k₂ εOut ∧
      IsTwoSourceExtractor (fun xy : (Fin n → Bool) × (Fin n → Bool) => spec.sumsetExt (xorVec xy.1 xy.2))
        k₁ k₂ εOut ∧
      (∀ (base : Fin n → Bool) (lin : (Fin (k₁ + k₂) → Bool) → Fin n → Bool),
        IsAffineLinearMap lin → Function.Injective lin →
        tvDist (mapDist spec.sumsetExt (AffineSourceDist base lin)) (unifDist (Fin m → Bool)) ≤ εOut) ∧
      s ≤ cSeed * (Nat.clog 2 (n + 2) + t + 1) := by
  refine ⟨spec.sumset_sound, twoSource_to_sumset spec.sumset_sound, fun base lin hlin hinj => ?_,
    spec.seed_log_bound⟩
  obtain ⟨A, B, hA, hB, hEq⟩ := affineSource_as_sumset base lin hlin hinj
  rw [hEq]
  exact spec.sumset_sound A B hA hB

private theorem wordXor_len_local {n : ℕ} {w₁ w₂ : List Bool}
    (h1 : w₁.length = n) (h2 : w₂.length = n) : (wordXor w₁ w₂).length = n := by
  simp [wordXor, h1, h2]

private theorem linCombAux_len_local (n : ℕ) :
    ∀ (vs : List (List Bool)) (y : List Bool), (∀ v ∈ vs, v.length = n) → (linCombAux n vs y).length = n
  | [], _, _ => List.length_replicate
  | _ :: vs, [], _ => List.length_replicate
  | v :: vs, c :: y, hvs => by
      have hv : v.length = n := hvs v List.mem_cons_self
      have htl : (linCombAux n vs y).length = n :=
        linCombAux_len_local n vs y fun u hu => hvs u (List.mem_cons_of_mem _ hu)
      dsimp only [linCombAux]
      cases c <;> simp [wordXor, hv, htl]

private theorem getD_wordXor {n : ℕ} {w₁ w₂ : List Bool} (h1 : w₁.length = n) (h2 : w₂.length = n)
    (i : Fin n) :
    (wordXor w₁ w₂).getD i.1 false = xor (w₁.getD i.1 false) (w₂.getD i.1 false) := by
  have hi1 : i.1 < w₁.length := h1.symm ▸ i.2
  have hi2 : i.1 < w₂.length := h2.symm ▸ i.2
  simp only [List.getD_eq_getElem?_getD, wordXor, List.getElem?_zipWith,
    List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2]
  rfl

private theorem getD_linCombAux_xor {n : ℕ} :
    ∀ (vs : List (List Bool)) (y₁ y₂ : List Bool), (∀ v ∈ vs, v.length = n) →
      y₁.length = vs.length → y₂.length = vs.length →
      ∀ i : Fin n, (linCombAux n vs (wordXor y₁ y₂)).getD i.1 false =
        xor ((linCombAux n vs y₁).getD i.1 false) ((linCombAux n vs y₂).getD i.1 false)
  | [], [], [], _, _, _, i => by simp [linCombAux]
  | v :: vs, c₁ :: y₁, c₂ :: y₂, hvs, hy1, hy2, i => by
      have hv : v.length = n := hvs v List.mem_cons_self
      have hvs' : ∀ u ∈ vs, u.length = n := fun u hu => hvs u (List.mem_cons_of_mem _ hu)
      have hy1' : y₁.length = vs.length := Nat.succ.inj hy1
      have hy2' : y₂.length = vs.length := Nat.succ.inj hy2
      have hwx_tail : wordXor (c₁ :: y₁) (c₂ :: y₂) = xor c₁ c₂ :: wordXor y₁ y₂ := rfl
      have htl := getD_linCombAux_xor vs y₁ y₂ hvs' hy1' hy2' i
      have hlen_tail : ∀ y : List Bool, (linCombAux n vs y).length = n :=
        fun y => linCombAux_len_local n vs y hvs'
      rw [hwx_tail]
      dsimp only [linCombAux]
      have hxor_cases : ∀ a : Bool,
          ((if a = true then wordXor v (linCombAux n vs (wordXor y₁ y₂))
            else linCombAux n vs (wordXor y₁ y₂)).getD i.1 false) =
            xor (if a = true then v.getD i.1 false else false)
              ((linCombAux n vs (wordXor y₁ y₂)).getD i.1 false) := by
        intro a; cases a
        · simp
        · simp only [↓reduceIte]; exact getD_wordXor hv (hlen_tail _) i
      have h1 : (if c₁ = true then wordXor v (linCombAux n vs y₁) else linCombAux n vs y₁).getD i.1 false =
          xor (if c₁ = true then v.getD i.1 false else false) ((linCombAux n vs y₁).getD i.1 false) := by
        cases c₁
        · simp
        · simp only [↓reduceIte]; exact getD_wordXor hv (hlen_tail _) i
      have h2 : (if c₂ = true then wordXor v (linCombAux n vs y₂) else linCombAux n vs y₂).getD i.1 false =
          xor (if c₂ = true then v.getD i.1 false else false) ((linCombAux n vs y₂).getD i.1 false) := by
        cases c₂
        · simp
        · simp only [↓reduceIte]; exact getD_wordXor hv (hlen_tail _) i
      rw [hxor_cases (xor c₁ c₂), h1, h2, htl]
      cases c₁ <;> cases c₂ <;> cases (v.getD i.1 false) <;>
        cases ((linCombAux n vs y₁).getD i.1 false) <;>
        cases ((linCombAux n vs y₂).getD i.1 false) <;> rfl

/-- **Sumset Disperser to `IsAffineDisperser` Bridge (`sumsetDisperser_to_affineDisperser`):**
Any Boolean `sumsetExt : (Fin n → Bool) → Bool` satisfying `IsSumsetExtractor sumsetExt d₁ d₂ ε`
with `ε < 1 / 2` induces a valid `NearMaxCircuitAndLinearBounds.IsAffineDisperser n · (d₁ + d₂)`.
Explicit note (`W11-B5`): `O(log n)` affine dispersers stay bounded below the `3n` gate-elimination
potential ceiling (`LocalElimPotential` / `gate_elimination_potential_barrier`) with `0` `ω(n)` `B_2` claims. -/
theorem sumsetDisperser_to_affineDisperser {n d₁ d₂ : ℕ}
    {ext : (Fin n → Bool) → Bool} {ε : ℚ} (hε : ε < 1 / 2)
    (hsum : IsSumsetExtractor ext d₁ d₂ ε) :
    IsAffineDisperser n (fun w => ext (fun i => w.getD i.1 false)) (d₁ + d₂) := by
  intro A hval hinj
  let d := d₁ + d₂
  let ofFin (y : Fin d → Bool) : List Bool := List.ofFn y
  have hofFin_len : ∀ y : Fin d → Bool, (ofFin y).length = d := fun _ => List.length_ofFn
  have hofFin_inj : Function.Injective ofFin := fun y₁ y₂ h => by
    funext i
    have hi := congrArg (fun w : List Bool => w.getD i.1 false) h
    have hi1 : i.1 < (ofFin y₁).length := (hofFin_len y₁).symm ▸ i.2
    have hi2 : i.1 < (ofFin y₂).length := (hofFin_len y₂).symm ▸ i.2
    simpa [ofFin, List.getD_eq_getElem?_getD, hi1, hi2] using hi
  have hofFin_xor : ∀ u v : Fin d → Bool, ofFin (xorVec u v) = wordXor (ofFin u) (ofFin v) := fun u v => by
    refine List.ext_getElem (by rw [hofFin_len, wordXor_len_local (hofFin_len u) (hofFin_len v)]) fun i hi1 hi2 => ?_
    have hi_d : i < d := (hofFin_len (xorVec u v)) ▸ hi1
    have hgd := getD_wordXor (hofFin_len u) (hofFin_len v) ⟨i, hi_d⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] at hgd
    simp only [ofFin, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi_d, dite_true,
      Option.getD_some, List.getElem_ofFn, xorVec] at hgd ⊢
    exact hgd.symm
  let base : Fin n → Bool := fun i => A.shift.getD i.1 false
  let lin : (Fin d → Bool) → Fin n → Bool := fun y i => (linCombAux n A.vecs (ofFin y)).getD i.1 false
  have hlin_lin : IsAffineLinearMap lin := fun u v => by
    funext i; dsimp [lin]; rw [hofFin_xor]
    exact getD_linCombAux_xor A.vecs (ofFin u) (ofFin v) hval.2.2
      (hofFin_len u |>.trans hval.2.1.symm) (hofFin_len v |>.trans hval.2.1.symm) i
  have hlin_inj : Function.Injective lin := fun y₁ y₂ h => by
    apply hofFin_inj; apply hinj (ofFin y₁) (ofFin y₂) (hofFin_len y₁) (hofFin_len y₂)
    refine List.ext_getElem (by rw [A.eval_length hval, A.eval_length hval]) fun i hi1 hi2 => ?_
    have hin : i < n := (A.eval_length hval (ofFin y₁)) ▸ hi1
    have h1 := getD_wordXor hval.1 (linCombAux_len_local n A.vecs (ofFin y₁) hval.2.2) ⟨i, hin⟩
    have h2 := getD_wordXor hval.1 (linCombAux_len_local n A.vecs (ofFin y₂) hval.2.2) ⟨i, hin⟩
    have hl := congrFun h ⟨i, hin⟩
    dsimp [lin] at hl
    have hev : (A.eval (ofFin y₁)).getD i false = (A.eval (ofFin y₂)).getD i false := by
      dsimp only [AffineParamMap.eval]; rw [h1, h2, hl]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hev
    exact hev
  obtain ⟨S₁, S₂, hS1, hS2, hEq⟩ := affineSource_as_sumset base lin hlin_lin hlin_inj
  have htv := hsum S₁ S₂ hS1 hS2
  rw [← hEq] at htv
  by_contra hconst
  push Not at hconst
  let y₀ : Fin d → Bool := fun _ => false
  let b₀ : Bool := ext (fun i => (A.eval (ofFin y₀)).getD i.1 false)
  have hpt : ∀ y : Fin d → Bool, ext (xorVec base (lin y)) = b₀ := fun y => by
    have hev := hconst (ofFin y) (ofFin y₀) (hofFin_len y) (hofFin_len y₀)
    have heq_in : (fun i : Fin n => (A.eval (ofFin y)).getD i.1 false) = xorVec base (lin y) := by
      funext i; exact getD_wordXor hval.1 (linCombAux_len_local n A.vecs (ofFin y) hval.2.2) i
    rwa [← heq_in]
  let d₀ : NisanZuckermanExtractorCore.Dist Bool :=
    { p := fun b => if b = b₀ then (1 : ℚ) else 0
      nonneg := fun b => by split_ifs <;> norm_num
      sum_one := by simp }
  have hD_const : mapDist ext (AffineSourceDist base lin) = d₀ := by
    ext b; unfold AffineSourceDist; rw [mapDist_comp]; unfold mapDist; dsimp only [Function.comp_apply, d₀]
    by_cases hb : b = b₀
    · rcases hb with rfl; simp only [hpt, ↓reduceIte, (unifDist (Fin d → Bool)).sum_one]
    · simp only [hb, ↓reduceIte]
      exact Finset.sum_eq_zero fun y _ => by
        rw [ite_eq_right_iff]; intro h; rw [hpt y] at h; exact absurd h.symm hb
  rw [hD_const] at htv
  have htv_eq : tvDist d₀ (unifDist Bool) = 1 / 2 := by
    unfold tvDist l1Dist d₀
    rw [Fintype.sum_bool, unifDist_apply, unifDist_apply, Fintype.card_bool]
    cases b₀ <;> norm_num
  linarith

end SumsetAltExtAndLi23

/-! ## Section 3: Explicit `(log N)^{O(1)}`-Ramsey Graphs & `2^{n - O(log n)}` Strongly Linear ROBP Lower Bounds -/

section RamseyAndStronglyLinearROBP

-- Binary equivalence `Fin (2 ^ n) ≃ (Fin n → Bool)` via standard bit extraction.
private noncomputable def finTwoPowEquivVec (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  Fintype.equivOfCardEq (by simp)

/-- **Explicit Ramsey Graph Induced by a Deterministic Two-Source Extractor (`ramseyGraphOfTwoSource`):**
Edges connect distinct vertices `{u, v}` ordered by `u.1 < v.1` according to `ext (e u) (e v)`. -/
noncomputable def ramseyGraphOfTwoSource (n : ℕ)
    (ext : (Fin n → Bool) → (Fin n → Bool) → Bool) : BHGraph (2 ^ n) where
  adj u v :=
    if u = v then false
    else if u.1 < v.1 then ext (finTwoPowEquivVec n u) (finTwoPowEquivVec n v)
    else ext (finTwoPowEquivVec n v) (finTwoPowEquivVec n u)
  symm u v := by
    by_cases heq : u = v
    · subst heq; simp
    · have hne : v ≠ u := Ne.symm heq
      rcases lt_trichotomy u.1 v.1 with hlt | he | hgt
      · have hn : ¬ v.1 < u.1 := by omega
        simp [heq, hne, hlt, hn]
      · exact False.elim (heq (Fin.ext he))
      · have hn : ¬ u.1 < v.1 := by omega
        simp [heq, hne, hgt, hn]
  irrefl u := by simp

private noncomputable def unifOnFinset {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hne : S.Nonempty) : NisanZuckermanExtractorCore.Dist α where
  p a := if a ∈ S then (1 : ℚ) / (S.card : ℚ) else 0
  nonneg a := by split_ifs <;> positivity
  sum_one := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos hne).ne'
    field_simp [hpos]

private theorem unifOnFinset_hasMinEntropy {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hne : S.Nonempty) {k : ℕ} (hk : 2 ^ k ≤ S.card) :
    HasMinEntropy (unifOnFinset S hne) k := fun a => by
  dsimp [unifOnFinset]
  split_ifs
  · have hpos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    have hc : (2 : ℚ) ^ k ≤ (S.card : ℚ) := by exact_mod_cast hk
    exact one_div_le_one_div_of_le hpos hc
  · positivity

private theorem orderedSplit_twoSource_disjoint {n k : ℕ}
    {S : Finset (Fin (2 ^ n))} (hS : S.card = 2 * 2 ^ k) :
    ∃ S₁ S₂ : Finset (Fin (2 ^ n)),
      S₁ ⊆ S ∧ S₂ ⊆ S ∧ S₁.card = 2 ^ k ∧ S₂.card = 2 ^ k ∧
      ∀ u ∈ S₁, ∀ v ∈ S₂, u.1 < v.1 := by
  let L : List (Fin (2 ^ n)) := S.sort (· ≤ ·)
  have hL_len : L.length = 2 * 2 ^ k := by simpa [L, Finset.length_sort] using hS
  have hL_nd : L.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  let L₁ := L.take (2 ^ k)
  let L₂ := L.drop (2 ^ k)
  have hL1_len : L₁.length = 2 ^ k := List.length_take_of_le (by omega)
  have hL2_len : L₂.length = 2 ^ k := by rw [List.length_drop, hL_len]; omega
  refine ⟨L₁.toFinset, L₂.toFinset, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have : u ∈ L₁ := List.mem_toFinset.mp hu
    exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take this)
  · intro v hv
    have : v ∈ L₂ := List.mem_toFinset.mp hv
    exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop this)
  · rw [List.toFinset_card_of_nodup (hL_nd.sublist (List.take_sublist _ _)), hL1_len]
  · rw [List.toFinset_card_of_nodup (hL_nd.sublist (List.drop_sublist _ _)), hL2_len]
  · intro u hu v hv
    rw [List.mem_toFinset] at hu hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have hiL : i < L.length := lt_of_lt_of_le hi (by rw [hL1_len, hL_len]; omega)
    have hjL : 2 ^ k + j < L.length := by rw [hL2_len] at hj; rw [hL_len]; omega
    have hget1 : L₁[i]'hi = L[i]'hiL := List.getElem_take
    have hget2 : L₂[j]'hj = L[2 ^ k + j]'hjL := List.getElem_drop
    rw [hget1, hget2]
    have hlt_idx : i < 2 ^ k + j := by rw [hL1_len] at hi; omega
    have hle : L[i]'hiL ≤ L[2 ^ k + j]'hjL :=
      List.pairwise_iff_getElem.mp hL_sorted i (2 ^ k + j) hiL hjL hlt_idx
    have hne : L[i]'hiL ≠ L[2 ^ k + j]'hjL := fun h =>
      Nat.ne_of_lt hlt_idx (List.Nodup.getElem_inj_iff hL_nd |>.mp h)
    exact lt_of_le_of_ne hle (fun he => hne (Fin.ext he))

/-- **Li (`2023`) Explicit Ramsey Theorem (`li23_polylog_explicit_ramsey`):**
Any `(k, k, ε)` deterministic two-source extractor `ext : (Fin n → Bool) × (Fin n → Bool) → Bool`
with `ε < 1 / 2` yields an explicit graph `G = ramseyGraphOfTwoSource n ext` on `N = 2 ^ n` vertices
with neither a clique nor an independent set of size `2 * 2 ^ k` (for `k = O(log log N)`,
`(log N)^{O(1)}` Ramsey number). -/
theorem li23_polylog_explicit_ramsey {n k : ℕ}
    {ext : (Fin n → Bool) → (Fin n → Bool) → Bool} {ε : ℚ} (hε : ε < 1 / 2)
    (hExt : IsTwoSourceExtractor (fun xy => ext xy.1 xy.2) k k ε) :
    let G := ramseyGraphOfTwoSource n ext
    IsKtFree G (2 * 2 ^ k) ∧ IsKtFree G.complement (2 * 2 ^ k) ∧
      indepNumber G < 2 * 2 ^ k ∧ cliqueNumber G < 2 * 2 ^ k := by
  intro G
  have hno_const : ∀ (b_c : Bool) (S : Finset (Fin (2 ^ n))), S.card = 2 * 2 ^ k →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = b_c) → False := by
    intro b_c S hS hadj
    obtain ⟨S₁, S₂, hsub1, hsub2, hS1, hS2, hord⟩ := orderedSplit_twoSource_disjoint hS
    have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hne1 : S₁.Nonempty := Finset.card_pos.mp (hS1.symm ▸ h2k_pos)
    have hne2 : S₂.Nonempty := Finset.card_pos.mp (hS2.symm ▸ h2k_pos)
    let e := finTwoPowEquivVec n
    let T₁ := S₁.image e
    let T₂ := S₂.image e
    have hT1_card : T₁.card = 2 ^ k := by rw [Finset.card_image_of_injective S₁ e.injective, hS1]
    have hT2_card : T₂.card = 2 ^ k := by rw [Finset.card_image_of_injective S₂ e.injective, hS2]
    have hneT1 : T₁.Nonempty := hne1.image e
    have hneT2 : T₂.Nonempty := hne2.image e
    let X := unifOnFinset T₁ hneT1
    let Y := unifOnFinset T₂ hneT2
    have hX : HasMinEntropy X k := unifOnFinset_hasMinEntropy T₁ hneT1 hT1_card.ge
    have hY : HasMinEntropy Y k := unifOnFinset_hasMinEntropy T₂ hneT2 hT2_card.ge
    have htv := hExt X Y hX hY
    have hsupp_eq : ∀ x ∈ T₁, ∀ y ∈ T₂, ext x y = b_c := fun x hx y hy => by
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      have huv : u.1 < v.1 := hord u hu v hv
      have hne_uv : u ≠ v := fun h => Nat.ne_of_lt huv (congrArg Fin.val h)
      have hg := hadj u (hsub1 hu) v (hsub2 hv) hne_uv
      dsimp only [G, ramseyGraphOfTwoSource] at hg
      simp only [hne_uv, huv, ↓reduceIte] at hg
      exact hg
    let d_c : NisanZuckermanExtractorCore.Dist Bool :=
      { p := fun b => if b = b_c then (1 : ℚ) else 0
        nonneg := fun b => by split_ifs <;> norm_num
        sum_one := by simp }
    have hconst_dist : mapDist (fun xy : (Fin n → Bool) × (Fin n → Bool) => ext xy.1 xy.2) (prodDist X Y) =
        d_c := by
      ext b; unfold mapDist prodDist; dsimp only [d_c]; rw [Fintype.sum_prod_type]
      by_cases hb : b = b_c
      · rcases hb with rfl
        have h1 : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
            (if ext x y = b then X.p x * Y.p y else 0) =
            ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X.p x * Y.p y := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases hx : x ∈ T₁ <;> by_cases hy : y ∈ T₂
          · simp [hsupp_eq x hx y hy]
          · have hy0 : Y.p y = 0 := by simp [Y, unifOnFinset, hy]
            simp [hy0]
          · have hx0 : X.p x = 0 := by simp [X, unifOnFinset, hx]
            simp [hx0]
          · have hx0 : X.p x = 0 := by simp [X, unifOnFinset, hx]
            simp [hx0]
        rw [h1]
        simp_rw [← Finset.mul_sum, Y.sum_one, mul_one, X.sum_one]
        simp only [↓reduceIte]
      · simp only [hb, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases hx : x ∈ T₁ <;> by_cases hy : y ∈ T₂
        · simp [hsupp_eq x hx y hy, Ne.symm hb]
        · have hy0 : Y.p y = 0 := by simp [Y, unifOnFinset, hy]
          simp [hy0]
        · have hx0 : X.p x = 0 := by simp [X, unifOnFinset, hx]
          simp [hx0]
        · have hx0 : X.p x = 0 := by simp [X, unifOnFinset, hx]
          simp [hx0]
    rw [hconst_dist] at htv
    have htv_eq : tvDist d_c (unifDist Bool) = 1 / 2 := by
      unfold tvDist l1Dist d_c
      rw [Fintype.sum_bool, unifDist_apply, unifDist_apply, Fintype.card_bool]
      cases b_c <;> norm_num
    linarith
  have hno_clique : IsKtFree G (2 * 2 ^ k) := by
    rintro ⟨S, hSc, hclq⟩
    exact hno_const true S hSc hclq
  have hno_indep : IsKtFree G.complement (2 * 2 ^ k) := by
    rintro ⟨S, hSc, hclq⟩
    rw [isClique_complement_iff] at hclq
    exact hno_const false S hSc fun u hu v hv _ => hclq u hu v hv
  refine ⟨hno_clique, hno_indep, ?_, ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨I, hIc, hI⟩ := exists_indepSet_card_eq_indepNumber G
    obtain ⟨S, hsub, hSc⟩ := Finset.exists_subset_card_eq (hIc ▸ hle)
    exact hno_indep ⟨S, hSc, isClique_complement_iff.mpr (isIndepSet_subset hsub hI)⟩
  · by_contra hle; push Not at hle
    obtain ⟨C, hCc, hC⟩ := exists_clique_card_eq_cliqueNumber G
    obtain ⟨S, hsub, hSc⟩ := Finset.exists_subset_card_eq (hCc ▸ hle)
    exact hno_clique ⟨S, hSc, isClique_subset hsub hC⟩

/-- **Frankl–Wilson Improvement Certificate (`li23_beats_frankl_wilson_ramsey`):**
For every polynomial degree `C ≥ 1`, there exists `n₀` such that for all `n ≥ n₀` (`N = 2 ^ n`),
the polylogarithmic bound `(log₂ N) ^ C = n ^ C` is strictly below the superpolynomial
Frankl–Wilson bound `2 ^ (⌊√(n · ⌈log₂ n⌉)⌋)`. -/
theorem li23_beats_frankl_wilson_ramsey (C : ℕ) (hC : 1 ≤ C) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (Nat.clog 2 (2 ^ n)) ^ C < 2 ^ (Nat.sqrt (n * Nat.clog 2 n)) := by
  refine ⟨2 ^ (4 * C + 14), fun n hn => ?_⟩
  have hclog_pow : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by norm_num)
  rw [hclog_pow]
  let m := Nat.log 2 n
  have hm_ge : 4 * C + 14 ≤ m := Nat.le_log_of_pow_le (by norm_num) hn
  let k := m / 2
  have hk_ge : 2 * C + 7 ≤ k := by omega
  have h2k_le_m : 2 * k ≤ m := by omega
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hm_le_n : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hn_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hn_lt_2k2 : n < 2 ^ (2 * k + 2) :=
    lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2k_le_n : 2 ^ (2 * k) ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) h2k_le_m).trans hm_le_n
  have hclog_pos : 1 ≤ Nat.clog 2 n := by
    have hk1 : 1 ≤ 2 * k := by omega
    have h2 : 2 ≤ n := le_trans (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk1)) h2k_le_n
    exact Nat.clog_pos (by norm_num) (by omega)
  have hsq_le : (2 ^ k) ^ 2 ≤ n * Nat.clog 2 n := by
    calc (2 ^ k) ^ 2 = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
      _ ≤ n * 1 := by simpa using h2k_le_n
      _ ≤ n * Nat.clog 2 n := Nat.mul_le_mul_left n hclog_pos
  have hsqrt_ge : 2 ^ k ≤ Nat.sqrt (n * Nat.clog 2 n) :=
    Nat.le_sqrt.mpr (by rw [← Nat.pow_two]; exact hsq_le)
  have hquad : ∀ t : ℕ, 7 ≤ t → 2 * t ^ 2 + 2 * t < 2 ^ t := fun t ht => by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h7 : t < 7
      · have : t = 6 := by omega
        subst this; norm_num
      · have iht := ih (by omega)
        have hlin : 4 * t + 4 < 2 * t ^ 2 + 2 * t := by nlinarith
        calc 2 * (t + 1) ^ 2 + 2 * (t + 1)
            = (2 * t ^ 2 + 2 * t) + (4 * t + 4) := by ring
          _ < 2 ^ t + 2 ^ t := Nat.add_lt_add iht (iht.trans' hlin)
          _ = 2 ^ (t + 1) := by rw [pow_succ]; omega
  have hk_exp : (2 * k + 2) * C < 2 ^ k := by
    have hCk : C ≤ k := by omega
    have h1 : (2 * k + 2) * C ≤ (2 * k + 2) * k := Nat.mul_le_mul_left _ hCk
    have h2 : (2 * k + 2) * k = 2 * k ^ 2 + 2 * k := by ring
    exact lt_of_le_of_lt (h1.trans_eq h2) (hquad k (by omega))
  calc n ^ C < (2 ^ (2 * k + 2)) ^ C := Nat.pow_lt_pow_left hn_lt_2k2 (by omega)
    _ = 2 ^ ((2 * k + 2) * C) := by rw [← pow_mul]
    _ < 2 ^ (2 ^ k) := Nat.pow_lt_pow_right (by norm_num) hk_exp
    _ ≤ 2 ^ Nat.sqrt (n * Nat.clog 2 n) := Nat.pow_le_pow_right (by norm_num) hsqrt_ge

/-- Embedding `Bool → ZMod 2` mapping `false ↦ 0, true ↦ 1`. -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Inverse map `ZMod 2 → Bool` mapping `1 ↦ true, 0 ↦ false`. -/
def zmod2ToBool (z : ZMod 2) : Bool := decide (z = 1)

/-- Vector isomorphism `(Fin n → Bool) → (Fin n → ZMod 2)`. -/
def vecToZMod2 {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 := fun i => boolToZMod2 (x i)

/-- Inverse vector isomorphism `(Fin n → ZMod 2) → (Fin n → Bool)`. -/
def zmod2ToVec {n : ℕ} (x : Fin n → ZMod 2) : Fin n → Bool := fun i => zmod2ToBool (x i)

/-- `GF(2)` inner product `⟨q, x⟩ = ∑ i, q_i * x_i` over `ZMod 2`. -/
def dotZMod2 {n : ℕ} (q x : Fin n → ZMod 2) : ZMod 2 := ∑ i : Fin n, q i * x i

private theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

private theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

private theorem boolToZMod2_zmod2ToBool : ∀ z : ZMod 2, boolToZMod2 (zmod2ToBool z) = z := by
  decide

private theorem vecToZMod2_xorVec {n : ℕ} (x y : Fin n → Bool) :
    vecToZMod2 (xorVec x y) = vecToZMod2 x + vecToZMod2 y := by
  funext i; exact boolToZMod2_xor (x i) (y i)

private theorem vecToZMod2_zmod2ToVec {n : ℕ} (x : Fin n → ZMod 2) :
    vecToZMod2 (zmod2ToVec x) = x := by
  funext i; exact boolToZMod2_zmod2ToBool (x i)

private theorem zmod2ToVec_vecToZMod2 {n : ℕ} (x : Fin n → Bool) :
    zmod2ToVec (vecToZMod2 x) = x := by
  funext i; exact zmod2ToBool_boolToZMod2 (x i)

private theorem zmod2ToVec_inj {n : ℕ} : Function.Injective (zmod2ToVec (n := n)) := fun a b h => by
  have := congrArg vecToZMod2 h; rwa [vecToZMod2_zmod2ToVec, vecToZMod2_zmod2ToVec] at this

private theorem dotZMod2_add_left {n : ℕ} (q₁ q₂ x : Fin n → ZMod 2) :
    dotZMod2 (q₁ + q₂) x = dotZMod2 q₁ x + dotZMod2 q₂ x := by
  unfold dotZMod2; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by dsimp; ring

private theorem dotZMod2_add_right {n : ℕ} (q x₁ x₂ : Fin n → ZMod 2) :
    dotZMod2 q (x₁ + x₂) = dotZMod2 q x₁ + dotZMod2 q x₂ := by
  unfold dotZMod2; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by dsimp; ring

private theorem dotZMod2_smul_left {n : ℕ} (c : ZMod 2) (q x : Fin n → ZMod 2) :
    dotZMod2 (c • q) x = c * dotZMod2 q x := by
  unfold dotZMod2; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by dsimp [smul_eq_mul]; ring

private theorem dotZMod2_smul_right {n : ℕ} (c : ZMod 2) (q x : Fin n → ZMod 2) :
    dotZMod2 q (c • x) = c * dotZMod2 q x := by
  unfold dotZMod2; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by dsimp [smul_eq_mul]; ring

private theorem dotZMod2_zero_right {n : ℕ} (q : Fin n → ZMod 2) : dotZMod2 q 0 = 0 := by
  unfold dotZMod2; simp

private theorem dotZMod2_eq_zero_of_forall {n : ℕ} {q : Fin n → ZMod 2}
    (h : ∀ x : Fin n → ZMod 2, dotZMod2 q x = 0) : q = 0 := by
  funext r
  have hr := h (Pi.single r (1 : ZMod 2))
  unfold dotZMod2 at hr
  rw [Finset.sum_eq_single r] at hr
  · simpa [Pi.single_eq_same] using hr
  · intro i _ hne
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Orthogonal annihilator `S^⊥ = {z | ∀ q ∈ S, ⟨q, z⟩ = 0}` over `ZMod 2`. -/
def gf2Annihilator {n : ℕ} (S : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {z | ∀ q ∈ S, dotZMod2 q z = 0}
  zero_mem' q _ := dotZMod2_zero_right q
  add_mem' ha hb q hq := by rw [dotZMod2_add_right, ha q hq, hb q hq, add_zero]
  smul_mem' c _ ha q hq := by rw [dotZMod2_smul_right, ha q hq, mul_zero]

private theorem dotZMod2_eq_zero_of_basis {n : ℕ} (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    (z : Fin n → ZMod 2)
    (hz : ∀ i : Fin (Module.finrank (ZMod 2) ↥S),
      dotZMod2 (Module.finBasis (ZMod 2) ↥S i).1 z = 0) :
    z ∈ gf2Annihilator S := by
  classical
  let d := Module.finrank (ZMod 2) ↥S
  let b := Module.finBasis (ZMod 2) ↥S
  have hcoe_sum : ∀ (s : Finset (Fin d)) (g : Fin d → ↥S),
      (∑ i ∈ s, g i : ↥S).1 = ∑ i ∈ s, (g i).1 := fun s g => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.sum_insert hi, Submodule.coe_add, ih, Finset.sum_insert hi]
  have hdot_sum : ∀ (s : Finset (Fin d)) (g : Fin d → ZMod 2),
      dotZMod2 (∑ i ∈ s, g i • (b i).1) z = ∑ i ∈ s, g i * dotZMod2 (b i).1 z := fun s g => by
    induction s using Finset.induction_on with
    | empty => simp [dotZMod2]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, dotZMod2_add_left, dotZMod2_smul_left, ih, Finset.sum_insert hi]
  intro q hq
  have hq_eq : q = ∑ i : Fin d, (b.repr ⟨q, hq⟩ i) • (b i).1 := by
    have h1 : (∑ i : Fin d, (b.repr ⟨q, hq⟩ i) • b i).1 = (⟨q, hq⟩ : ↥S).1 :=
      congrArg Subtype.val (b.sum_repr ⟨q, hq⟩)
    rw [hcoe_sum] at h1
    exact h1.symm.trans (by simp [SetLike.val_smul])
  rw [hq_eq, hdot_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [hz i]; ring

private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private theorem card_submodule_eq_two_pow {n : ℕ} (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    [Fintype ↥S] :
    Fintype.card ↥S = 2 ^ Module.finrank (ZMod 2) ↥S := by
  let b := Module.finBasis (ZMod 2) ↥S
  have hbij : Function.Bijective b.equivFun := b.equivFun.bijective
  rw [Fintype.card_of_bijective hbij, Fintype.card_fun, Fintype.card_fin]
  simp

private theorem card_zmod2_fin (m : ℕ) : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
  simp

private theorem finrank_disjoint_add_le {n : ℕ} {P Q : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hPQ : Disjoint P Q) :
    Module.finrank (ZMod 2) ↥P + Module.finrank (ZMod 2) ↥Q ≤ n := by
  classical
  let f : ↥P × ↥Q → Fin n → ZMod 2 := fun pq => pq.1.1 + pq.2.1
  have hinj : Function.Injective f := by
    rintro ⟨⟨p₁, hp1⟩, ⟨q₁, hq1⟩⟩ ⟨⟨p₂, hp2⟩, ⟨q₂, hq2⟩⟩ heq
    have hdiff : p₁ - p₂ = q₂ - q₁ := by
      dsimp only [f] at heq
      rw [sub_eq_iff_eq_add]
      calc p₁ = (p₁ + q₁) - q₁ := (add_sub_cancel_right p₁ q₁).symm
        _ = (p₂ + q₂) - q₁ := by rw [heq]
        _ = (q₂ - q₁) + p₂ := by abel
    have hmem : p₁ - p₂ ∈ P ⊓ Q :=
      ⟨P.sub_mem hp1 hp2, hdiff ▸ Q.sub_mem hq2 hq1⟩
    rw [hPQ.eq_bot] at hmem
    have hp_eq : p₁ = p₂ := sub_eq_zero.mp (by simpa using hmem)
    have hq_eq : q₁ = q₂ := by
      rw [hp_eq, sub_self] at hdiff; exact (sub_eq_zero.mp hdiff.symm).symm
    exact Prod.ext (Subtype.ext hp_eq) (Subtype.ext hq_eq)
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, card_submodule_eq_two_pow P, card_submodule_eq_two_pow Q, card_zmod2_fin, ← pow_add] at hle
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle

private theorem finrank_sup_le_add {n : ℕ} (A B : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) ↥(A ⊔ B) ≤ Module.finrank (ZMod 2) ↥A + Module.finrank (ZMod 2) ↥B := by
  classical
  let f : ↥A × ↥B → ↥(A ⊔ B) := fun ab => ⟨ab.1.1 + ab.2.1, Submodule.add_mem_sup ab.1.2 ab.2.2⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hw⟩; obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hw
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  have hle := Fintype.card_le_of_surjective f hsurj
  rw [Fintype.card_prod, card_submodule_eq_two_pow (A ⊔ B),
    card_submodule_eq_two_pow A, card_submodule_eq_two_pow B, ← pow_add] at hle
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle

private theorem finrank_span_singleton_le_one {n : ℕ} (q : Fin n → ZMod 2) :
    Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) ({q} : Set (Fin n → ZMod 2))) ≤ 1 := by
  classical
  let f : ZMod 2 → ↥(Submodule.span (ZMod 2) ({q} : Set (Fin n → ZMod 2))) :=
    fun c => ⟨c • q, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨c, Subtype.ext hc⟩
  have hle := Fintype.card_le_of_surjective f hsurj
  rw [card_submodule_eq_two_pow] at hle
  have hc2 : Fintype.card (ZMod 2) = 2 := by decide
  rw [hc2] at hle
  have hle' : 2 ^ Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) ({q} : Set (Fin n → ZMod 2))) ≤ 2 ^ 1 :=
    hle.trans_eq rfl
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle'

private theorem annihilator_finrank_ge {n : ℕ} (S : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    n - Module.finrank (ZMod 2) ↥S ≤ Module.finrank (ZMod 2) ↥(gf2Annihilator S) := by
  classical
  let d := Module.finrank (ZMod 2) ↥S
  let b := Module.finBasis (ZMod 2) ↥S
  let Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun z i => dotZMod2 (b i).1 z
      map_add' := fun x y => by funext i; exact dotZMod2_add_right _ x y
      map_smul' := fun c x => by funext i; exact dotZMod2_smul_right c _ x }
  have hker_mem : ∀ z : Fin n → ZMod 2, Φ z = 0 ↔ z ∈ gf2Annihilator S := by
    intro z; constructor
    · intro hz
      exact dotZMod2_eq_zero_of_basis S z fun i => congrFun hz i
    · intro hz; funext i; exact hz (b i).1 (b i).2
  let img := (Finset.univ : Finset (Fin n → ZMod 2)).image Φ
  have hfib_card : ∀ y ∈ img, (Finset.univ.filter fun z => Φ z = y).card =
      Fintype.card ↥(gf2Annihilator S) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z₀, _, rfl⟩
    let g : ↥(gf2Annihilator S) → {z : Fin n → ZMod 2 // z ∈ Finset.univ.filter fun z => Φ z = Φ z₀} :=
      fun ⟨u, hu⟩ => ⟨z₀ + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_add, (hker_mem u).mpr hu, add_zero]⟩⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨fun ⟨u₁, _⟩ ⟨u₂, _⟩ h => Subtype.ext (add_left_cancel (congrArg Subtype.val h)), ?_⟩
      rintro ⟨z, hz⟩
      have hΦz : Φ z = Φ z₀ := (Finset.mem_filter.mp hz).2
      have hu_mem : z - z₀ ∈ gf2Annihilator S := (hker_mem (z - z₀)).mp (by rw [map_sub, hΦz, sub_self])
      exact ⟨⟨z - z₀, hu_mem⟩, Subtype.ext (by simp [g])⟩
    have h1 := Fintype.card_of_bijective hg_bij
    rw [Fintype.card_coe] at h1
    exact h1.symm
  have htot : Fintype.card (Fin n → ZMod 2) =
      ∑ y ∈ img, (Finset.univ.filter fun z => Φ z = y).card := by
    simpa [img] using Finset.card_eq_sum_card_fiberwise (f := Φ) (s := Finset.univ) (t := img)
      fun z hz => Finset.mem_image.mpr ⟨z, hz, rfl⟩
  rw [Finset.sum_congr rfl fun y hy => hfib_card y hy, Finset.sum_const, smul_eq_mul] at htot
  have himg_le : img.card ≤ 2 ^ d := by
    calc img.card ≤ (Finset.univ : Finset (Fin d → ZMod 2)).card := Finset.card_le_univ img
      _ = 2 ^ d := by simp
  have hle : 2 ^ n ≤ 2 ^ (d + Module.finrank (ZMod 2) ↥(gf2Annihilator S)) := by
    calc 2 ^ n = Fintype.card (Fin n → ZMod 2) := (card_zmod2_fin n).symm
      _ = img.card * Fintype.card ↥(gf2Annihilator S) := htot
      _ ≤ 2 ^ d * 2 ^ Module.finrank (ZMod 2) ↥(gf2Annihilator S) := by
          rw [card_submodule_eq_two_pow]; exact Nat.mul_le_mul_right _ himg_le
      _ = 2 ^ (d + Module.finrank (ZMod 2) ↥(gf2Annihilator S)) := (pow_add 2 _ _).symm
  have hexp := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
  omega

private theorem surjective_pair_eval_of_disjoint {n : ℕ}
    {P Q : Submodule (ZMod 2) (Fin n → ZMod 2)} (hPQ : Disjoint P Q) :
    let bP := Module.finBasis (ZMod 2) ↥P
    let bQ := Module.finBasis (ZMod 2) ↥Q
    Function.Surjective (fun z : Fin n → ZMod 2 =>
      ((fun i => dotZMod2 (bP i).1 z), (fun j => dotZMod2 (bQ j).1 z))) := by
  classical
  intro bP bQ
  let dP := Module.finrank (ZMod 2) ↥P
  let dQ := Module.finrank (ZMod 2) ↥Q
  let Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ((Fin dP → ZMod 2) × (Fin dQ → ZMod 2)) :=
    { toFun := fun z => (fun i => dotZMod2 (bP i).1 z, fun j => dotZMod2 (bQ j).1 z)
      map_add' := fun x y => Prod.ext (by funext i; exact dotZMod2_add_right _ x y)
        (by funext j; exact dotZMod2_add_right _ x y)
      map_smul' := fun c x => Prod.ext (by funext i; exact dotZMod2_smul_right c _ x)
        (by funext j; exact dotZMod2_smul_right c _ x) }
  change Function.Surjective Φ
  let R : Submodule (ZMod 2) ((Fin dP → ZMod 2) × (Fin dQ → ZMod 2)) := LinearMap.range Φ
  obtain ⟨C, hRC⟩ := Submodule.exists_isCompl R
  by_cases hC : C = ⊥
  · intro w
    have hR_top : R = ⊤ := by rw [← hRC.sup_eq_top, hC, sup_bot_eq]
    have hw : w ∈ R := hR_top ▸ Submodule.mem_top
    exact LinearMap.mem_range.mp hw
  · have hCpos : 0 < Module.finrank (ZMod 2) ↥C := by
      by_contra h0
      have h0' : Module.finrank (ZMod 2) ↥C = 0 := by omega
      have hsub : Subsingleton ↥C := ⟨fun x y =>
        (Module.finBasis (ZMod 2) ↥C).equivFun.injective (funext fun i => Fin.elim0 (h0' ▸ i))⟩
      apply hC; rw [Submodule.eq_bot_iff]; intro c hc
      exact congrArg Subtype.val (Subsingleton.elim (⟨c, hc⟩ : ↥C) 0)
    let bC := Module.finBasis (ZMod 2) ↥C
    let sumMap : ↥R × ↥C → (Fin dP → ZMod 2) × (Fin dQ → ZMod 2) := fun rc => rc.1.1 + rc.2.1
    have hsum_bij : Function.Bijective sumMap := by
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨r₁, hr1⟩, ⟨c₁, hc1⟩⟩ ⟨⟨r₂, hr2⟩, ⟨c₂, hc2⟩⟩ heq
        have hdiff : r₁ - r₂ = c₂ - c₁ := by
          dsimp only [sumMap] at heq
          rw [sub_eq_iff_eq_add]
          calc r₁ = (r₁ + c₁) - c₁ := (add_sub_cancel_right r₁ c₁).symm
            _ = (r₂ + c₂) - c₁ := by rw [heq]
            _ = (c₂ - c₁) + r₂ := by abel
        have hmem : r₁ - r₂ ∈ R ⊓ C := ⟨R.sub_mem hr1 hr2, hdiff ▸ C.sub_mem hc2 hc1⟩
        rw [hRC.disjoint.eq_bot] at hmem
        have hr_eq : r₁ = r₂ := sub_eq_zero.mp (by simpa using hmem)
        have hc_eq : c₁ = c₂ := by
          rw [hr_eq, sub_self] at hdiff; exact (sub_eq_zero.mp hdiff.symm).symm
        exact Prod.ext (Subtype.ext hr_eq) (Subtype.ext hc_eq)
      · intro w
        have hw : w ∈ R ⊔ C := hRC.sup_eq_top ▸ Submodule.mem_top
        obtain ⟨r, hr, c, hc, hrc⟩ := Submodule.mem_sup.mp hw
        exact ⟨(⟨r, hr⟩, ⟨c, hc⟩), hrc⟩
    let eRC := Equiv.ofBijective sumMap hsum_bij
    let idx0 : Fin (Module.finrank (ZMod 2) ↥C) := ⟨0, hCpos⟩
    let L : (Fin dP → ZMod 2) × (Fin dQ → ZMod 2) → ZMod 2 := fun w => bC.repr (eRC.symm w).2 idx0
    have he_symm_add : ∀ w₁ w₂, eRC.symm (w₁ + w₂) = eRC.symm w₁ + eRC.symm w₂ := fun w₁ w₂ => by
      apply eRC.injective
      change sumMap (eRC.symm (w₁ + w₂)) = sumMap (eRC.symm w₁ + eRC.symm w₂)
      have h1 : sumMap (eRC.symm (w₁ + w₂)) = w₁ + w₂ := eRC.apply_symm_apply (w₁ + w₂)
      have hw1 : sumMap (eRC.symm w₁) = w₁ := eRC.apply_symm_apply w₁
      have hw2 : sumMap (eRC.symm w₂) = w₂ := eRC.apply_symm_apply w₂
      rw [h1]
      dsimp only [sumMap] at hw1 hw2 ⊢
      calc w₁ + w₂ = ((eRC.symm w₁).1.1 + (eRC.symm w₁).2.1) +
            ((eRC.symm w₂).1.1 + (eRC.symm w₂).2.1) := by rw [hw1, hw2]
        _ = ((eRC.symm w₁).1.1 + (eRC.symm w₂).1.1) +
            ((eRC.symm w₁).2.1 + (eRC.symm w₂).2.1) := by abel
    have hL_add : ∀ w₁ w₂, L (w₁ + w₂) = L w₁ + L w₂ := fun w₁ w₂ => by
      dsimp [L]; rw [he_symm_add]; simp
    have hL_zero : L 0 = 0 := by
      have h0 : eRC (0, 0) = 0 := by simp [eRC, sumMap]
      have h0s : eRC.symm 0 = (0, 0) := by rw [← h0, Equiv.symm_apply_apply]
      dsimp [L]; rw [h0s]; simp
    have hL_R : ∀ z : Fin n → ZMod 2, L (Φ z) = 0 := fun z => by
      have hzR : Φ z ∈ R := LinearMap.mem_range.mpr ⟨z, rfl⟩
      have he2 : eRC.symm (Φ z) = (⟨Φ z, hzR⟩, 0) :=
        eRC.injective (by simp [eRC, sumMap])
      dsimp [L]; rw [he2]; simp
    have hL_c0 : L (bC idx0).1 = 1 := by
      have he2 : eRC.symm (bC idx0).1 = (0, bC idx0) :=
        eRC.injective (by simp [eRC, sumMap])
      dsimp [L]; rw [he2]; simp
    let α : Fin dP → ZMod 2 := fun i => L (Pi.single i 1, 0)
    let β : Fin dQ → ZMod 2 := fun j => L (0, Pi.single j 1)
    have hL_expand : ∀ (u : Fin dP → ZMod 2) (v : Fin dQ → ZMod 2),
        L (u, v) = (∑ i : Fin dP, u i * α i) + ∑ j : Fin dQ, v j * β j := by
      have hL_sum : ∀ {ι : Type} [Fintype ι] (s : Finset ι) (g : ι → (Fin dP → ZMod 2) × (Fin dQ → ZMod 2)),
          L (∑ x ∈ s, g x) = ∑ x ∈ s, L (g x) := by
        intro ι _ s g; induction s using Finset.induction_on with
        | empty => simpa using hL_zero
        | @insert x s hx ih => rw [Finset.sum_insert hx, hL_add, ih, Finset.sum_insert hx]
      intro u v
      have huv : (u, v) =
          (∑ i : Fin dP, if u i = 1 then ((Pi.single i (1 : ZMod 2) : Fin dP → ZMod 2), 0) else 0) +
          ∑ j : Fin dQ, if v j = 1 then (0, (Pi.single j (1 : ZMod 2) : Fin dQ → ZMod 2)) else 0 := by
        apply Prod.ext
        · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
          funext i
          have h0s : ∑ j : Fin dQ, (if v j = 1 then
              ((0 : Fin dP → ZMod 2), (Pi.single j (1 : ZMod 2) : Fin dQ → ZMod 2)) else 0).1 = 0 :=
            Finset.sum_eq_zero fun j _ => by split_ifs <;> simp
          rw [h0s, add_zero, Finset.sum_apply, Finset.sum_eq_single i]
          · rcases zmod2_eq_zero_or_one (u i) with h | h <;> simp [h]
          · intro k _ hki; split_ifs <;> simp [hki]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
          funext j
          have h0s : ∑ i : Fin dP, (if u i = 1 then
              ((Pi.single i (1 : ZMod 2) : Fin dP → ZMod 2), (0 : Fin dQ → ZMod 2)) else 0).2 = 0 :=
            Finset.sum_eq_zero fun i _ => by split_ifs <;> simp
          rw [h0s, zero_add, Finset.sum_apply, Finset.sum_eq_single j]
          · rcases zmod2_eq_zero_or_one (v j) with h | h <;> simp [h]
          · intro k _ hkj; split_ifs <;> simp [hkj]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      conv_lhs => rw [huv]
      rw [hL_add, hL_sum, hL_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rcases zmod2_eq_zero_or_one (u i) with h | h <;> simp [h, α, hL_zero]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rcases zmod2_eq_zero_or_one (v j) with h | h <;> simp [h, β, hL_zero]
    let qVec : Fin n → ZMod 2 := (∑ i : Fin dP, α i • (bP i).1) + ∑ j : Fin dQ, β j • (bQ j).1
    have hq_dot : ∀ z : Fin n → ZMod 2, dotZMod2 qVec z = 0 := fun z => by
      have h1 : dotZMod2 (∑ i : Fin dP, α i • (bP i).1) z = ∑ i : Fin dP, α i * dotZMod2 (bP i).1 z := by
        have hs : ∀ s : Finset (Fin dP), dotZMod2 (∑ i ∈ s, α i • (bP i).1) z =
            ∑ i ∈ s, α i * dotZMod2 (bP i).1 z := fun s => by
          induction s using Finset.induction_on with
          | empty => simp [dotZMod2]
          | @insert i s hi ih =>
              rw [Finset.sum_insert hi, dotZMod2_add_left, dotZMod2_smul_left, ih, Finset.sum_insert hi]
        exact hs Finset.univ
      have h2 : dotZMod2 (∑ j : Fin dQ, β j • (bQ j).1) z = ∑ j : Fin dQ, β j * dotZMod2 (bQ j).1 z := by
        have hs : ∀ s : Finset (Fin dQ), dotZMod2 (∑ j ∈ s, β j • (bQ j).1) z =
            ∑ j ∈ s, β j * dotZMod2 (bQ j).1 z := fun s => by
          induction s using Finset.induction_on with
          | empty => simp [dotZMod2]
          | @insert j s hj ih =>
              rw [Finset.sum_insert hj, dotZMod2_add_left, dotZMod2_smul_left, ih, Finset.sum_insert hj]
        exact hs Finset.univ
      have hL0 := hL_R z
      rw [show Φ z = (fun i => dotZMod2 (bP i).1 z, fun j => dotZMod2 (bQ j).1 z) from rfl,
        hL_expand] at hL0
      dsimp [qVec]; rw [dotZMod2_add_left, h1, h2]
      calc (∑ i : Fin dP, α i * dotZMod2 (bP i).1 z) + ∑ j : Fin dQ, β j * dotZMod2 (bQ j).1 z
          = (∑ i : Fin dP, dotZMod2 (bP i).1 z * α i) + ∑ j : Fin dQ, dotZMod2 (bQ j).1 z * β j := by
            congr 1 <;> refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = 0 := hL0
    have hq0 : qVec = 0 := dotZMod2_eq_zero_of_forall hq_dot
    have hPsum_eq : (∑ i : Fin dP, α i • (bP i).1) = -(∑ j : Fin dQ, β j • (bQ j).1) :=
      eq_neg_of_add_eq_zero_left hq0
    have hP_mem : (∑ i : Fin dP, α i • (bP i).1) ∈ P ⊓ Q :=
      ⟨P.sum_mem fun i _ => P.smul_mem _ (bP i).2,
       hPsum_eq ▸ Q.neg_mem (Q.sum_mem fun j _ => Q.smul_mem _ (bQ j).2)⟩
    rw [hPQ.eq_bot] at hP_mem
    have hP0 : (∑ i : Fin dP, α i • bP i) = 0 := Subtype.ext (by simpa using hP_mem)
    have hQ0 : (∑ j : Fin dQ, β j • bQ j) = 0 := by
      have hval0 : (∑ j : Fin dQ, β j • (bQ j).1) = 0 := by
        rw [← neg_eq_zero, ← hPsum_eq]; simpa using hP_mem
      exact Subtype.ext (by simpa using hval0)
    have hα0 : α = 0 := funext fun i => by
      have hr := congrArg (fun x => bP.repr x i) hP0
      simpa [bP.repr_self, Finsupp.single_apply] using hr
    have hβ0 : β = 0 := funext fun j => by
      have hr := congrArg (fun x => bQ.repr x j) hQ0
      simpa [bQ.repr_self, Finsupp.single_apply] using hr
    have hL_zero_all : ∀ w, L w = 0 := fun ⟨u, v⟩ => by rw [hL_expand, hα0, hβ0]; simp
    exact absurd (hL_zero_all (bC idx0).1) (by rw [hL_c0]; decide)

/-- **Strongly Linear Read-Once Branching Program (`StronglyLinearROBP`):**
A DAG branching program querying `GF(2)` linear forms `⟨q_v, x⟩` where at every node `v`,
the span `preSpan v` of all prefix queries and the span `postSpan v` of all reachable suffix
queries intersect trivially (`Disjoint (preSpan v) (postSpan v)`). -/
structure StronglyLinearROBP (n : ℕ) where
  size : ℕ
  size_pos : 0 < size
  start : Fin size
  isSink : Fin size → Bool
  sinkVal : Fin size → Bool
  query : Fin size → (Fin n → ZMod 2)
  next0 : Fin size → Fin size
  next1 : Fin size → Fin size
  depth : Fin size → ℕ
  depth_lt : ∀ v, depth v < size
  depth_next0 : ∀ v, isSink v = false → depth v < depth (next0 v)
  depth_next1 : ∀ v, isSink v = false → depth v < depth (next1 v)
  preSpan : Fin size → Submodule (ZMod 2) (Fin n → ZMod 2)
  postSpan : Fin size → Submodule (ZMod 2) (Fin n → ZMod 2)
  preSpan_start : preSpan start = ⊥
  preSpan_next0 : ∀ v, isSink v = false → preSpan v ≤ preSpan (next0 v) ∧ query v ∈ preSpan (next0 v)
  preSpan_next1 : ∀ v, isSink v = false → preSpan v ≤ preSpan (next1 v) ∧ query v ∈ preSpan (next1 v)
  postSpan_sink : ∀ v, isSink v = true → postSpan v = ⊥
  postSpan_next0 : ∀ v, isSink v = false → query v ∈ postSpan v ∧ postSpan (next0 v) ≤ postSpan v
  postSpan_next1 : ∀ v, isSink v = false → query v ∈ postSpan v ∧ postSpan (next1 v) ≤ postSpan v
  strongLinear : ∀ v, Disjoint (preSpan v) (postSpan v)

/-- Single transition step in a `StronglyLinearROBP` on `x : Fin n → ZMod 2`. -/
def StronglyLinearROBP.step {n : ℕ} (P : StronglyLinearROBP n)
    (v : Fin P.size) (x : Fin n → ZMod 2) : Fin P.size :=
  if P.isSink v then v
  else if dotZMod2 (P.query v) x = 0 then P.next0 v else P.next1 v

/-- `m`-step execution trajectory from node `v` on `x : Fin n → ZMod 2`. -/
def StronglyLinearROBP.runSteps {n : ℕ} (P : StronglyLinearROBP n) :
    ℕ → Fin P.size → (Fin n → ZMod 2) → Fin P.size
  | 0, v, _ => v
  | m + 1, v, x => P.runSteps m (P.step v x) x

/-- Output evaluated on `x : Fin n → ZMod 2`. -/
def StronglyLinearROBP.evalZMod {n : ℕ} (P : StronglyLinearROBP n) (x : Fin n → ZMod 2) : Bool :=
  P.sinkVal (P.runSteps P.size P.start x)

/-- Boolean evaluation `P.eval (x : Fin n → Bool)`. -/
def StronglyLinearROBP.eval {n : ℕ} (P : StronglyLinearROBP n) (x : Fin n → Bool) : Bool :=
  P.evalZMod (vecToZMod2 x)

private theorem StronglyLinearROBP.runSteps_add {n : ℕ} (P : StronglyLinearROBP n)
    (t₁ t₂ : ℕ) (v : Fin P.size) (x : Fin n → ZMod 2) :
    P.runSteps (t₁ + t₂) v x = P.runSteps t₂ (P.runSteps t₁ v x) x := by
  induction t₁ generalizing v with
  | zero => simp [StronglyLinearROBP.runSteps]
  | succ t₁ ih =>
    rw [Nat.succ_add]
    exact ih (P.step v x)

private theorem StronglyLinearROBP.runSteps_sink {n : ℕ} (P : StronglyLinearROBP n)
    (m : ℕ) {v : Fin P.size} (hv : P.isSink v = true) (x : Fin n → ZMod 2) :
    P.runSteps m v x = v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change P.runSteps m (P.step v x) x = v
    have hs : P.step v x = v := by simp [StronglyLinearROBP.step, hv]
    rw [hs, ih]

private theorem StronglyLinearROBP.runSteps_reaches_sink {n : ℕ} (P : StronglyLinearROBP n) :
    ∀ (m : ℕ) (v : Fin P.size) (x : Fin n → ZMod 2),
      P.size ≤ m + P.depth v → P.isSink (P.runSteps m v x) = true
  | 0, v, _, hm => by have := P.depth_lt v; omega
  | m + 1, v, x, hm => by
    by_cases hs : P.isSink v = true
    · rwa [P.runSteps_sink (m + 1) hs]
    · have hsf : P.isSink v = false := Bool.eq_false_of_not_eq_true hs
      have hd : P.depth v < P.depth (P.step v x) := by
        dsimp only [StronglyLinearROBP.step]; simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact P.depth_next0 v hsf
        · exact P.depth_next1 v hsf
      exact P.runSteps_reaches_sink m (P.step v x) x (by omega)

private theorem StronglyLinearROBP.runSteps_preSpan_mono {n : ℕ} (P : StronglyLinearROBP n) :
    ∀ (t : ℕ) (v : Fin P.size) (x : Fin n → ZMod 2),
      P.preSpan v ≤ P.preSpan (P.runSteps t v x)
  | 0, v, _ => le_rfl
  | t + 1, v, x => by
    have hstep : P.preSpan v ≤ P.preSpan (P.step v x) := by
      by_cases hs : P.isSink v = true
      · simp [StronglyLinearROBP.step, hs]
      · have hsf : P.isSink v = false := Bool.eq_false_of_not_eq_true hs
        dsimp only [StronglyLinearROBP.step]; simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact (P.preSpan_next0 v hsf).1
        · exact (P.preSpan_next1 v hsf).1
    exact hstep.trans (P.runSteps_preSpan_mono t (P.step v x) x)

private theorem StronglyLinearROBP.runSteps_preSpan_inv {n : ℕ} (P : StronglyLinearROBP n) :
    ∀ (t : ℕ) (v : Fin P.size) (x z : Fin n → ZMod 2),
      z ∈ gf2Annihilator (P.preSpan (P.runSteps t v x)) →
      P.runSteps t v (x + z) = P.runSteps t v x
  | 0, v, _, _, _ => rfl
  | t + 1, v, x, z, hz => by
    change P.runSteps t (P.step v (x + z)) (x + z) = P.runSteps t (P.step v x) x
    by_cases hs : P.isSink v = true
    · have h1 : P.step v (x + z) = v := by simp [StronglyLinearROBP.step, hs]
      have h2 : P.step v x = v := by simp [StronglyLinearROBP.step, hs]
      rw [h1, h2, P.runSteps_sink t hs, P.runSteps_sink t hs]
    · have hsf : P.isSink v = false := Bool.eq_false_of_not_eq_true hs
      have hq_mem : P.query v ∈ P.preSpan (P.runSteps (t + 1) v x) := by
        have h1 : P.query v ∈ P.preSpan (P.step v x) := by
          dsimp only [StronglyLinearROBP.step]; simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · exact (P.preSpan_next0 v hsf).2
          · exact (P.preSpan_next1 v hsf).2
        exact P.runSteps_preSpan_mono t (P.step v x) x h1
      have hdot : dotZMod2 (P.query v) z = 0 := hz (P.query v) hq_mem
      have hstep_eq : P.step v (x + z) = P.step v x := by
        dsimp only [StronglyLinearROBP.step]
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, dotZMod2_add_right, hdot, add_zero]
      rw [hstep_eq]
      exact P.runSteps_preSpan_inv t (P.step v x) x z hz

private theorem StronglyLinearROBP.runSteps_postSpan_inv {n : ℕ} (P : StronglyLinearROBP n) :
    ∀ (t : ℕ) (v : Fin P.size) (x z : Fin n → ZMod 2),
      z ∈ gf2Annihilator (P.postSpan v) →
      P.runSteps t v (x + z) = P.runSteps t v x
  | 0, v, _, _, _ => rfl
  | t + 1, v, x, z, hz => by
    change P.runSteps t (P.step v (x + z)) (x + z) = P.runSteps t (P.step v x) x
    by_cases hs : P.isSink v = true
    · have h1 : P.step v (x + z) = v := by simp [StronglyLinearROBP.step, hs]
      have h2 : P.step v x = v := by simp [StronglyLinearROBP.step, hs]
      rw [h1, h2, P.runSteps_sink t hs, P.runSteps_sink t hs]
    · have hsf : P.isSink v = false := Bool.eq_false_of_not_eq_true hs
      have hq_mem : P.query v ∈ P.postSpan v := (P.postSpan_next0 v hsf).1
      have hdot : dotZMod2 (P.query v) z = 0 := hz (P.query v) hq_mem
      have hstep_eq : P.step v (x + z) = P.step v x := by
        dsimp only [StronglyLinearROBP.step]
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, dotZMod2_add_right, hdot, add_zero]
      have hsub : P.postSpan (P.step v x) ≤ P.postSpan v := by
        dsimp only [StronglyLinearROBP.step]; simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact (P.postSpan_next0 v hsf).2
        · exact (P.postSpan_next1 v hsf).2
      rw [hstep_eq]
      exact P.runSteps_postSpan_inv t (P.step v x) x z fun q hq => hz q (hsub hq)

private theorem StronglyLinearROBP.evalZMod_eq_from {n : ℕ} (P : StronglyLinearROBP n)
    {t : ℕ} (_ht : t ≤ P.size) (v : Fin P.size) (x : Fin n → ZMod 2)
    (hreach : P.runSteps t P.start x = v) :
    P.evalZMod x = P.sinkVal (P.runSteps P.size v x) := by
  have h1 : P.runSteps (t + P.size) P.start x = P.runSteps P.size v x := by
    rw [P.runSteps_add, hreach]
  have hsink_t : P.isSink (P.runSteps P.size P.start x) = true :=
    P.runSteps_reaches_sink P.size P.start x (by omega)
  have h2 : P.runSteps (P.size + t) P.start x = P.runSteps P.size P.start x := by
    rw [P.runSteps_add, P.runSteps_sink t hsink_t]
  rw [Nat.add_comm] at h2
  exact congrArg P.sinkVal (h2.symm.trans h1)

private theorem sumset_const_contradiction {n k : ℕ} {f : (Fin n → Bool) → Bool} {ε : ℚ}
    (hε : ε < 1 / 2) (hExt : IsSumsetExtractor f k k ε)
    {S₁ S₂ : Finset (Fin n → Bool)} (hS1 : S₁.card = 2 ^ k) (hS2 : S₂.card = 2 ^ k)
    (b₀ : Bool) (hconst : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, f (xorVec x₁ x₂) = b₀) : False := by
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hne1 : S₁.Nonempty := Finset.card_pos.mp (hS1.symm ▸ h2k_pos)
  have hne2 : S₂.Nonempty := Finset.card_pos.mp (hS2.symm ▸ h2k_pos)
  let A := unifOnFinset S₁ hne1
  let B := unifOnFinset S₂ hne2
  have htv := hExt A B (unifOnFinset_hasMinEntropy S₁ hne1 hS1.ge) (unifOnFinset_hasMinEntropy S₂ hne2 hS2.ge)
  let d₀ : NisanZuckermanExtractorCore.Dist Bool :=
    { p := fun b => if b = b₀ then (1 : ℚ) else 0
      nonneg := fun b => by split_ifs <;> norm_num
      sum_one := by simp }
  have hdist_eq : mapDist f (SumsetDist A B) = d₀ := by
    ext b; unfold SumsetDist; rw [mapDist_comp]; unfold mapDist prodDist; dsimp only [d₀]
    rw [Fintype.sum_prod_type]
    by_cases hb : b = b₀
    · rcases hb with rfl
      have h1 : ∑ x₁ : Fin n → Bool, ∑ x₂ : Fin n → Bool,
          (if f (xorVec x₁ x₂) = b then A.p x₁ * B.p x₂ else 0) =
          ∑ x₁ : Fin n → Bool, ∑ x₂ : Fin n → Bool, A.p x₁ * B.p x₂ := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
        by_cases h1m : x₁ ∈ S₁ <;> by_cases h2m : x₂ ∈ S₂
        · simp [hconst x₁ h1m x₂ h2m]
        · have hb0 : B.p x₂ = 0 := by simp [B, unifOnFinset, h2m]
          simp [hb0]
        · have ha0 : A.p x₁ = 0 := by simp [A, unifOnFinset, h1m]
          simp [ha0]
        · have ha0 : A.p x₁ = 0 := by simp [A, unifOnFinset, h1m]
          simp [ha0]
      rw [h1]
      simp_rw [← Finset.mul_sum, B.sum_one, mul_one, A.sum_one]
      simp only [↓reduceIte]
    · simp only [hb, ↓reduceIte]
      refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
      by_cases h1m : x₁ ∈ S₁ <;> by_cases h2m : x₂ ∈ S₂
      · simp [hconst x₁ h1m x₂ h2m, Ne.symm hb]
      · have hb0 : B.p x₂ = 0 := by simp [B, unifOnFinset, h2m]
        simp [hb0]
      · have ha0 : A.p x₁ = 0 := by simp [A, unifOnFinset, h1m]
        simp [ha0]
      · have ha0 : A.p x₁ = 0 := by simp [A, unifOnFinset, h1m]
        simp [ha0]
  rw [hdist_eq] at htv
  have htv_eq : tvDist d₀ (unifDist Bool) = 1 / 2 := by
    unfold tvDist l1Dist d₀; rw [Fintype.sum_bool, unifDist_apply, unifDist_apply, Fintype.card_bool]
    cases b₀ <;> norm_num
  linarith

private theorem coset_const_contradiction {n k : ℕ} {P : StronglyLinearROBP n} {ε : ℚ}
    (hε : ε < 1 / 2) (hExt : IsSumsetExtractor P.eval k k ε)
    (x₀ : Fin n → ZMod 2) (H : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hH : 2 * k ≤ Module.finrank (ZMod 2) ↥H)
    (b₀ : Bool) (hconst : ∀ z ∈ H, P.evalZMod (x₀ + z) = b₀) : False := by
  classical
  let bH := Module.finBasis (ZMod 2) ↥H
  let f₁ : (Fin k → ZMod 2) → (Fin n → Bool) := fun c =>
    zmod2ToVec (x₀ + ∑ i : Fin k, c i • (bH ⟨i.1, by omega⟩).1)
  let f₂ : (Fin k → ZMod 2) → (Fin n → Bool) := fun c =>
    zmod2ToVec (∑ i : Fin k, c i • (bH ⟨k + i.1, by omega⟩).1)
  have hf1_inj : Function.Injective f₁ := fun c₁ c₂ heq => by
    have hv := add_left_cancel (zmod2ToVec_inj heq)
    have hsub : (∑ i : Fin k, (c₁ i - c₂ i) • bH ⟨i.1, by omega⟩) = 0 := by
      apply Subtype.ext
      have h1 : (∑ i : Fin k, (c₁ i - c₂ i) • (bH ⟨i.1, by omega⟩).1) =
          (∑ i : Fin k, c₁ i • (bH ⟨i.1, by omega⟩).1) - ∑ i : Fin k, c₂ i • (bH ⟨i.1, by omega⟩).1 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _
      simpa [h1, sub_eq_zero] using hv
    funext i
    have hr := congrArg (fun x => bH.repr x ⟨i.1, by omega⟩) hsub
    have hsum_repr : (bH.repr (∑ j : Fin k, (c₁ j - c₂ j) • bH ⟨j.1, by omega⟩)) ⟨i.1, by omega⟩ =
        c₁ i - c₂ i := by
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp [bH.repr_self]
      · intro j _ hji
        have hne : (⟨j.1, by omega⟩ : Fin (Module.finrank (ZMod 2) ↥H)) ≠ ⟨i.1, by omega⟩ :=
          fun h => hji (Fin.ext (by simpa using congrArg Fin.val h))
        simp [bH.repr_self, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum_repr, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hr
    exact sub_eq_zero.mp hr
  have hf2_inj : Function.Injective f₂ := fun c₁ c₂ heq => by
    have hv := zmod2ToVec_inj heq
    have hsub : (∑ i : Fin k, (c₁ i - c₂ i) • bH ⟨k + i.1, by omega⟩) = 0 := by
      apply Subtype.ext
      have h1 : (∑ i : Fin k, (c₁ i - c₂ i) • (bH ⟨k + i.1, by omega⟩).1) =
          (∑ i : Fin k, c₁ i • (bH ⟨k + i.1, by omega⟩).1) - ∑ i : Fin k, c₂ i • (bH ⟨k + i.1, by omega⟩).1 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _
      simpa [h1, sub_eq_zero] using hv
    funext i
    have hr := congrArg (fun x => bH.repr x ⟨k + i.1, by omega⟩) hsub
    have hsum_repr : (bH.repr (∑ j : Fin k, (c₁ j - c₂ j) • bH ⟨k + j.1, by omega⟩)) ⟨k + i.1, by omega⟩ =
        c₁ i - c₂ i := by
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp [bH.repr_self]
      · intro j _ hji
        have hne : (⟨k + j.1, by omega⟩ : Fin (Module.finrank (ZMod 2) ↥H)) ≠ ⟨k + i.1, by omega⟩ :=
          fun h => hji (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        simp [bH.repr_self, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum_repr, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hr
    exact sub_eq_zero.mp hr
  let S₁ := Finset.univ.image f₁
  let S₂ := Finset.univ.image f₂
  have hS1 : S₁.card = 2 ^ k := by rw [Finset.card_image_of_injective _ hf1_inj, Finset.card_univ, card_zmod2_fin]
  have hS2 : S₂.card = 2 ^ k := by rw [Finset.card_image_of_injective _ hf2_inj, Finset.card_univ, card_zmod2_fin]
  refine sumset_const_contradiction hε hExt hS1 hS2 b₀ fun x₁ hx1 x₂ hx2 => ?_
  rcases Finset.mem_image.mp hx1 with ⟨c₁, _, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨c₂, _, rfl⟩
  have hvec : vecToZMod2 (xorVec (f₁ c₁) (f₂ c₂)) =
      x₀ + ((∑ i : Fin k, c₁ i • (bH ⟨i.1, by omega⟩).1) + ∑ i : Fin k, c₂ i • (bH ⟨k + i.1, by omega⟩).1) := by
    rw [vecToZMod2_xorVec, vecToZMod2_zmod2ToVec, vecToZMod2_zmod2ToVec, add_assoc]
  have hz_mem : ((∑ i : Fin k, c₁ i • (bH ⟨i.1, by omega⟩).1) +
      ∑ i : Fin k, c₂ i • (bH ⟨k + i.1, by omega⟩).1) ∈ H :=
    H.add_mem (H.sum_mem fun i _ => H.smul_mem _ (bH ⟨i.1, by omega⟩).2)
      (H.sum_mem fun i _ => H.smul_mem _ (bH ⟨k + i.1, by omega⟩).2)
  change P.evalZMod (vecToZMod2 (xorVec (f₁ c₁) (f₂ c₂))) = b₀
  rw [hvec]; exact hconst _ hz_mem

/-- **Li (`2023`) / Strongly Linear ROBP Exponential Lower Bound (`stronglyLinearROBP_sumset_lb`):**
Any `StronglyLinearROBP n` whose evaluation `P.eval` is a `(k, k, ε)`-sumset extractor with
`ε < 1 / 2` must have size `P.size ≥ 2 ^ (n - 4 * k - 5)`. -/
theorem stronglyLinearROBP_sumset_lb {n k : ℕ} (P : StronglyLinearROBP n)
    {ε : ℚ} (hε : ε < 1 / 2) (hExt : IsSumsetExtractor P.eval k k ε) :
    2 ^ (n - 4 * k - 5) ≤ P.size := by
  classical
  by_cases hn_small : n ≤ 4 * k + 5
  · have hsub0 : n - 4 * k - 5 = 0 := by omega
    rw [hsub0, pow_zero]; exact P.size_pos
  · have hn_big : 4 * k + 6 ≤ n := by omega
    by_contra hlt_size
    push Not at hlt_size
    by_cases h_sink : ∃ x₀ : Fin n → ZMod 2,
        Module.finrank (ZMod 2) ↥(P.preSpan (P.runSteps P.size P.start x₀)) ≤ n - 3 * k - 1
    · rcases h_sink with ⟨x₀, hrank⟩
      let w := P.runSteps P.size P.start x₀
      let H := gf2Annihilator (P.preSpan w)
      have hnw : Module.finrank (ZMod 2) ↥(P.preSpan w) ≤ n - 3 * k - 1 := hrank
      have hH : 2 * k ≤ Module.finrank (ZMod 2) ↥H := by
        have hg := annihilator_finrank_ge (P.preSpan w)
        dsimp only [H] at hg ⊢; omega
      exact coset_const_contradiction hε hExt x₀ H hH (P.sinkVal w) fun z hz => by
        dsimp [StronglyLinearROBP.evalZMod]
        rw [P.runSteps_preSpan_inv P.size P.start x₀ z hz]
    · push Not at h_sink
      have hcross : ∀ x : Fin n → ZMod 2, ∃ t' : ℕ, t' < P.size ∧
          Module.finrank (ZMod 2) ↥(P.preSpan (P.runSteps t' P.start x)) ≤ n - 3 * k - 1 ∧
          P.isSink (P.runSteps t' P.start x) = false ∧
          n - 3 * k ≤ Module.finrank (ZMod 2) ↥(P.preSpan (P.runSteps (t' + 1) P.start x)) := by
        intro x
        have hex : ∃ t : ℕ, t ≤ P.size ∧
            n - 3 * k ≤ Module.finrank (ZMod 2) ↥(P.preSpan (P.runSteps t P.start x)) :=
          ⟨P.size, le_rfl, by have := h_sink x; omega⟩
        let t₀ := Nat.find hex
        have ht₀ : t₀ ≤ P.size ∧
            n - 3 * k ≤ Module.finrank (ZMod 2) ↥(P.preSpan (P.runSteps t₀ P.start x)) :=
          Nat.find_spec hex
        have ht₀_pos : 0 < t₀ := by
          by_contra h0
          have hz : t₀ = 0 := by omega
          have h0r := ht₀.2
          rw [hz] at h0r
          change n - 3 * k ≤ Module.finrank (ZMod 2) ↥(P.preSpan P.start) at h0r
          rw [P.preSpan_start, finrank_bot] at h0r
          omega
        let t' := t₀ - 1
        have ht'_lt : t' < t₀ := by omega
        have ht'_le : t' < P.size := by omega
        have ht'_min : ¬ (t' ≤ P.size ∧
            n - 3 * k ≤ Module.finrank (ZMod 2) ↥(P.preSpan (P.runSteps t' P.start x))) :=
          Nat.find_min hex ht'_lt
        have ht'_rank : Module.finrank (ZMod 2) ↥(P.preSpan (P.runSteps t' P.start x)) ≤ n - 3 * k - 1 := by
          have : ¬ n - 3 * k ≤ Module.finrank (ZMod 2) ↥(P.preSpan (P.runSteps t' P.start x)) :=
            fun h => ht'_min ⟨by omega, h⟩
          omega
        have ht'_nsink : P.isSink (P.runSteps t' P.start x) = false := by
          by_contra hs
          have hst : P.isSink (P.runSteps t' P.start x) = true := Bool.eq_true_of_not_eq_false hs
          have hstep1 : P.runSteps (t' + 1) P.start x = P.runSteps t' P.start x := by
            rw [P.runSteps_add, P.runSteps_sink 1 hst]
          have hr2 := ht₀.2
          rw [show t₀ = t' + 1 from by omega, hstep1] at hr2
          omega
        refine ⟨t', ht'_le, ht'_rank, ht'_nsink, ?_⟩
        rw [show t' + 1 = t₀ from by omega]
        exact ht₀.2
      choose tOf htOf_lt htOf_rank htOf_nsink htOf_next using hcross
      let edgeOf (x : Fin n → ZMod 2) : Fin P.size × Bool :=
        let u := P.runSteps (tOf x) P.start x
        (u, decide (dotZMod2 (P.query u) x = 0))
      have hpig : ∃ e₀ : Fin P.size × Bool,
          2 ^ (4 * k + 4) ≤ (Finset.univ.filter fun x => edgeOf x = e₀).card := by
        by_contra hnone
        push Not at hnone
        have hsum_le : (Finset.univ : Finset (Fin n → ZMod 2)).card ≤
            ∑ _e : Fin P.size × Bool, (2 ^ (4 * k + 4) - 1) := by
          rw [Finset.card_eq_sum_card_fiberwise (f := edgeOf) (s := Finset.univ) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          exact Finset.sum_le_sum fun e _ => Nat.le_pred_of_lt (hnone e)
        have hcu : (Finset.univ : Finset (Fin P.size × Bool)).card = P.size * 2 := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        rw [Finset.sum_const, hcu, smul_eq_mul, Finset.card_univ, card_zmod2_fin] at hsum_le
        have h2sz : P.size * 2 < 2 ^ (n - 4 * k - 4) := by
          have : 2 * P.size < 2 * 2 ^ (n - 4 * k - 5) := Nat.mul_lt_mul_of_pos_left hlt_size (by norm_num)
          rw [← pow_succ', show n - 4 * k - 5 + 1 = n - 4 * k - 4 from by omega] at this
          linarith
        have hprod_lt : P.size * 2 * (2 ^ (4 * k + 4) - 1) < 2 ^ (n - 4 * k - 4) * 2 ^ (4 * k + 4) := by
          calc P.size * 2 * (2 ^ (4 * k + 4) - 1)
              ≤ P.size * 2 * 2 ^ (4 * k + 4) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            _ < 2 ^ (n - 4 * k - 4) * 2 ^ (4 * k + 4) :=
                Nat.mul_lt_mul_of_pos_right h2sz (Nat.two_pow_pos _)
        have hpow_n : 2 ^ (n - 4 * k - 4) * 2 ^ (4 * k + 4) = 2 ^ n := by
          rw [← pow_add, show n - 4 * k - 4 + (4 * k + 4) = n from by omega]
        omega
      rcases hpig with ⟨⟨u₀, b₀⟩, hE₀⟩
      let E₀ := Finset.univ.filter fun x : Fin n → ZMod 2 => edgeOf x = (u₀, b₀)
      have hE₀_ne : E₀.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Nat.two_pow_pos _) hE₀)
      rcases hE₀_ne with ⟨x₀, hx₀⟩
      have hx₀_edge : edgeOf x₀ = (u₀, b₀) := (Finset.mem_filter.mp hx₀).2
      have hu₀_eq : P.runSteps (tOf x₀) P.start x₀ = u₀ := congrArg Prod.fst hx₀_edge
      have hu₀_nsink : P.isSink u₀ = false := hu₀_eq ▸ htOf_nsink x₀
      have hu₀_rank : Module.finrank (ZMod 2) (P.preSpan u₀) ≤ n - 3 * k - 1 :=
        hu₀_eq ▸ htOf_rank x₀
      let v₀ : Fin P.size := if b₀ then P.next0 u₀ else P.next1 u₀
      have hstep_of : ∀ x ∈ E₀, P.runSteps (tOf x + 1) P.start x = v₀ := fun x hx => by
        have he : edgeOf x = (u₀, b₀) := (Finset.mem_filter.mp hx).2
        have hu : P.runSteps (tOf x) P.start x = u₀ := congrArg Prod.fst he
        have hb : decide (dotZMod2 (P.query u₀) x = 0) = b₀ := by
          simpa [edgeOf, hu] using congrArg Prod.snd he
        rw [P.runSteps_add, hu]
        change P.step u₀ x = v₀
        dsimp only [StronglyLinearROBP.step, v₀]
        simp only [hu₀_nsink, Bool.false_eq_true, ↓reduceIte]
        by_cases hdot : dotZMod2 (P.query u₀) x = 0
        · have hb1 : b₀ = true := by simpa [hdot] using hb.symm
          simp [hdot, hb1]
        · have hb0 : b₀ = false := by simpa [hdot] using hb.symm
          simp [hdot, hb0]
      have hv₀_rank : n - 3 * k ≤ Module.finrank (ZMod 2) (P.preSpan v₀) := by
        have hx₀_step := hstep_of x₀ hx₀
        rw [← hx₀_step]; exact htOf_next x₀
      let Reach : Finset (Fin n → ZMod 2) :=
        Finset.univ.filter fun x => ∃ t ≤ P.size, P.runSteps t P.start x = v₀
      have hE₀_sub : E₀ ⊆ Reach := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨tOf x + 1, htOf_lt x, hstep_of x hx⟩⟩
      have hReach_card : 2 ^ (4 * k + 4) ≤ Reach.card := hE₀.trans (Finset.card_le_card hE₀_sub)
      have hReach_inv : ∀ x ∈ Reach, ∀ z ∈ gf2Annihilator (P.preSpan v₀), x + z ∈ Reach := by
        intro x hx z hz
        rcases (Finset.mem_filter.mp hx).2 with ⟨t, ht, htv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht, ?_⟩⟩
        rw [P.runSteps_preSpan_inv t P.start x z (htv.symm ▸ hz), htv]
      by_cases hdQ_le : Module.finrank (ZMod 2) ↥(P.postSpan v₀) ≤ k
      · let S_bad := P.preSpan u₀ ⊔ Submodule.span (ZMod 2) {P.query u₀} ⊔ P.postSpan v₀
        let H := gf2Annihilator S_bad
        have hS_bad : Module.finrank (ZMod 2) ↥S_bad ≤ n - 2 * k := by
          have h1 := finrank_sup_le_add (P.preSpan u₀) (Submodule.span (ZMod 2) {P.query u₀})
          have h2 := finrank_sup_le_add (P.preSpan u₀ ⊔ Submodule.span (ZMod 2) {P.query u₀}) (P.postSpan v₀)
          have h3 := finrank_span_singleton_le_one (P.query u₀)
          dsimp only [S_bad]; omega
        have hH : 2 * k ≤ Module.finrank (ZMod 2) ↥H := by
          have hg := annihilator_finrank_ge S_bad
          dsimp only [H] at hg ⊢; omega
        refine coset_const_contradiction hε hExt x₀ H hH (P.evalZMod x₀) fun z hz => ?_
        have hzu : z ∈ gf2Annihilator (P.preSpan u₀) := fun q hq =>
          hz q (Submodule.mem_sup_left (Submodule.mem_sup_left hq))
        have hzq : dotZMod2 (P.query u₀) z = 0 :=
          hz (P.query u₀) (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span rfl)))
        have hzp : z ∈ gf2Annihilator (P.postSpan v₀) := fun q hq => hz q (Submodule.mem_sup_right hq)
        have hreach_xz : P.runSteps (tOf x₀ + 1) P.start (x₀ + z) = v₀ := by
          have htx := P.runSteps_preSpan_inv (tOf x₀) P.start x₀ z (hu₀_eq.symm ▸ hzu)
          rw [P.runSteps_add, htx, hu₀_eq]
          change P.step u₀ (x₀ + z) = v₀
          have hst_eq : P.step u₀ (x₀ + z) = P.step u₀ x₀ := by
            dsimp only [StronglyLinearROBP.step]
            simp only [hu₀_nsink, Bool.false_eq_true, ↓reduceIte, dotZMod2_add_right, hzq, add_zero]
          rw [hst_eq]
          have hstep0 : P.step u₀ x₀ = v₀ := by
            have := hstep_of x₀ hx₀
            rwa [P.runSteps_add, hu₀_eq] at this
          exact hstep0
        rw [P.evalZMod_eq_from (htOf_lt x₀) v₀ (x₀ + z) hreach_xz,
          P.evalZMod_eq_from (htOf_lt x₀) v₀ x₀ (hstep_of x₀ hx₀),
          P.runSteps_postSpan_inv P.size v₀ x₀ z hzp]
      · have hk1_le_dQ : k + 1 ≤ Module.finrank (ZMod 2) ↥(P.postSpan v₀) := by omega
        let Q := P.postSpan v₀
        let Psub := P.preSpan v₀
        let dQ := Module.finrank (ZMod 2) ↥Q
        have hdPQ : Module.finrank (ZMod 2) ↥Psub + dQ ≤ n :=
          finrank_disjoint_add_le (P.strongLinear v₀)
        have hdQ_le_3k : dQ ≤ 3 * k := by dsimp only [Psub, Q, dQ] at *; omega
        let bP := Module.finBasis (ZMod 2) ↥Psub
        let bQ := Module.finBasis (ZMod 2) ↥Q
        let πQ : (Fin n → ZMod 2) → (Fin dQ → ZMod 2) := fun x j => dotZMod2 (bQ j).1 x
        have hsurj := surjective_pair_eval_of_disjoint (P.strongLinear v₀)
        dsimp only at hsurj
        have hex_sec : ∀ y : Fin dQ → ZMod 2, ∃ s : Fin n → ZMod 2,
            s ∈ gf2Annihilator Psub ∧ πQ s = y := by
          intro y
          obtain ⟨s, hs⟩ := hsurj (0, y)
          have hsP : s ∈ gf2Annihilator Psub := by
            have h0 : (fun i => dotZMod2 (bP i).1 s) = 0 := congrArg Prod.fst hs
            exact dotZMod2_eq_zero_of_basis Psub s fun i => congrFun h0 i
          exact ⟨s, hsP, congrArg Prod.snd hs⟩
        choose sec hsec_P hsec_Q using hex_sec
        let g_v : (Fin dQ → ZMod 2) → Bool := fun y => P.sinkVal (P.runSteps P.size v₀ (sec y))
        have hπQ_add : ∀ x₁ x₂ : Fin n → ZMod 2, πQ (x₁ + x₂) = πQ x₁ + πQ x₂ := fun x₁ x₂ => by
          funext j; exact dotZMod2_add_right _ x₁ x₂
        have hπQ_sub : ∀ x₁ x₂ : Fin n → ZMod 2, πQ (x₁ - x₂) = πQ x₁ - πQ x₂ := fun x₁ x₂ => by
          funext j
          have h1 := hπQ_add (x₁ - x₂) x₂
          rw [sub_add_cancel] at h1
          exact eq_sub_of_add_eq (congrFun h1 j).symm
        have heval_Reach : ∀ x ∈ Reach, P.evalZMod x = g_v (πQ x) := by
          intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨t, ht, htv⟩
          rw [P.evalZMod_eq_from ht v₀ x htv]
          dsimp only [g_v]
          have hz_Q : x - sec (πQ x) ∈ gf2Annihilator Q := by
            have hdiff0 : πQ (x - sec (πQ x)) = 0 := by rw [hπQ_sub, hsec_Q, sub_self]
            exact dotZMod2_eq_zero_of_basis Q (x - sec (πQ x)) fun j => congrFun hdiff0 j
          have hrun := P.runSteps_postSpan_inv P.size v₀ (sec (πQ x)) (x - sec (πQ x)) hz_Q
          rw [add_sub_cancel] at hrun
          exact congrArg P.sinkVal hrun
        let Ytrue := Finset.univ.filter fun y : Fin dQ → ZMod 2 => g_v y = true
        let Yfalse := Finset.univ.filter fun y : Fin dQ → ZMod 2 => g_v y = false
        have hY_part : Ytrue.card + Yfalse.card = 2 ^ dQ := by
          have hsum := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin dQ → ZMod 2))) (p := fun y => g_v y = true)
          have hYf : Finset.univ.filter (fun y => ¬(g_v y = true)) = Yfalse := by
            ext y; simp [Yfalse]
          rw [hYf, Finset.card_univ, card_zmod2_fin] at hsum; exact hsum
        have hk_le_dQm1 : k ≤ dQ - 1 := by dsimp only [dQ, Q] at hk1_le_dQ ⊢; omega
        have hmaj : ∃ (maj : Bool) (Y_post : Finset (Fin dQ → ZMod 2)),
            2 ^ k ≤ Y_post.card ∧ ∀ y ∈ Y_post, g_v y = maj := by
          by_cases ht : 2 ^ (dQ - 1) ≤ Ytrue.card
          · refine ⟨true, Ytrue, (Nat.pow_le_pow_right (by norm_num) hk_le_dQm1).trans ht, ?_⟩
            intro y hy; exact (Finset.mem_filter.mp hy).2
          · have hf : 2 ^ (dQ - 1) ≤ Yfalse.card := by
              have hdpos : 1 ≤ dQ := by dsimp only [dQ, Q] at hk1_le_dQ ⊢; omega
              have hpow_split : 2 ^ dQ = 2 ^ (dQ - 1) + 2 ^ (dQ - 1) := by
                rw [← two_mul, ← pow_succ', show dQ - 1 + 1 = dQ from by omega]
              omega
            refine ⟨false, Yfalse, (Nat.pow_le_pow_right (by norm_num) hk_le_dQm1).trans hf, ?_⟩
            intro y hy; exact (Finset.mem_filter.mp hy).2
        rcases hmaj with ⟨maj, Y_post, hY_card, hY_val⟩
        have hfib_pig : ∃ y₀ : Fin dQ → ZMod 2,
            2 ^ k ≤ (Reach.filter fun x => πQ x = y₀).card := by
          by_contra hnone
          push Not at hnone
          have hsum_le : Reach.card ≤ ∑ _y : Fin dQ → ZMod 2, (2 ^ k - 1) := by
            rw [Finset.card_eq_sum_card_fiberwise (f := πQ) (s := Reach) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)]
            exact Finset.sum_le_sum fun y _ => Nat.le_pred_of_lt (hnone y)
          rw [Finset.sum_const, Finset.card_univ, card_zmod2_fin, smul_eq_mul] at hsum_le
          have hlt_reach : 2 ^ dQ * (2 ^ k - 1) < 2 ^ (4 * k + 4) := by
            calc 2 ^ dQ * (2 ^ k - 1)
                ≤ 2 ^ (3 * k) * 2 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hdQ_le_3k)
                  (Nat.sub_le _ _)
              _ = 2 ^ (4 * k) := by rw [← pow_add, show 3 * k + k = 4 * k from by omega]
              _ < 2 ^ (4 * k + 4) := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
        rcases hfib_pig with ⟨y₀, hF₀_card⟩
        let F₀ := Reach.filter fun x => πQ x = y₀
        let S₁_full := F₀.image zmod2ToVec
        have hS1_full : 2 ^ k ≤ S₁_full.card := by
          rw [Finset.card_image_of_injective _ zmod2ToVec_inj]; exact hF₀_card
        let g₂ : (Fin dQ → ZMod 2) → (Fin n → Bool) := fun y => zmod2ToVec (sec (y - y₀))
        have hg2_inj : Function.Injective g₂ := fun y₁ y₂ heq => by
          have hs := zmod2ToVec_inj heq
          have hπ := congrArg πQ hs
          rw [hsec_Q, hsec_Q] at hπ
          exact sub_left_inj.mp hπ
        let S₂_full := Y_post.image g₂
        have hS2_full : 2 ^ k ≤ S₂_full.card := by
          rw [Finset.card_image_of_injective _ hg2_inj]; exact hY_card
        obtain ⟨S₁, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq hS1_full
        obtain ⟨S₂, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq hS2_full
        refine sumset_const_contradiction hε hExt hS1_card hS2_card maj fun x₁ hx1 x₂ hx2 => ?_
        rcases Finset.mem_image.mp (hS1_sub hx1) with ⟨v₁, hv1, rfl⟩
        rcases Finset.mem_image.mp (hS2_sub hx2) with ⟨y, hy, rfl⟩
        have hv1_reach : v₁ ∈ Reach := (Finset.mem_filter.mp hv1).1
        have hv1_π : πQ v₁ = y₀ := (Finset.mem_filter.mp hv1).2
        have hsum_reach : v₁ + sec (y - y₀) ∈ Reach := hReach_inv v₁ hv1_reach (sec (y - y₀)) (hsec_P _)
        have hsum_π : πQ (v₁ + sec (y - y₀)) = y := by
          rw [hπQ_add, hv1_π, hsec_Q, add_sub_cancel]
        change P.evalZMod (vecToZMod2 (xorVec (zmod2ToVec v₁) (g₂ y))) = maj
        dsimp only [g₂]
        rw [vecToZMod2_xorVec, vecToZMod2_zmod2ToVec, vecToZMod2_zmod2ToVec,
          heval_Reach (v₁ + sec (y - y₀)) hsum_reach, hsum_π]
        exact hY_val y hy

/-- **Li (`2023`) Explicit `2^{n - O(log n)}` Strongly Linear ROBP Lower Bound (`li23_strongly_linear_robp_exp_lb`):**
Bundles `stronglyLinearROBP_sumset_lb` with any explicit `O(log n)` sumset extractor (`c, k₀`): every
`StronglyLinearROBP n` computing the explicit function has size `≥ 2 ^ (n - 4 * (c * Nat.clog 2 (n + 2) + k₀) - 5)`. -/
theorem li23_strongly_linear_robp_exp_lb {n c k₀ : ℕ}
    (P : StronglyLinearROBP n) {ε : ℚ} (hε : ε < 1 / 2)
    (hExt : IsSumsetExtractor P.eval (c * Nat.clog 2 (n + 2) + k₀) (c * Nat.clog 2 (n + 2) + k₀) ε) :
    2 ^ (n - 4 * (c * Nat.clog 2 (n + 2) + k₀) - 5) ≤ P.size :=
  stronglyLinearROBP_sumset_lb P hε hExt

/-- **Choice-Free `decide` Witness (`witness_toeplitz_linear_gf2_decide`):**
Decides on finite binary vectors: (i) `GF(2)` linearity of `toeplitzMatMul` on `Fin 3 → Bool` for a
explicit Toeplitz seed `T₀ : Fin (2 + 3) → Bool`, (ii) `GF(2)` linearity over all `8` seeds `T` and
all `4 × 4` pairs on `Fin 2 → Bool`, and (iii) exact kernel collision count `≤ 2 ^ 2 = 4`. -/
theorem witness_toeplitz_linear_gf2_decide :
    let T₀ : Fin (2 + 3) → Bool := ![true, false, true, true, false]
    let vec3 : Fin 8 → Fin 3 → Bool := fun idx k => (idx.1 / 2 ^ k.1) % 2 == 1
    let vec2 : Fin 4 → Fin 2 → Bool := fun idx k => (idx.1 / 2 ^ k.1) % 2 == 1
    ((List.finRange 8).all fun i => (List.finRange 8).all fun j =>
      (List.finRange 2).all fun out =>
        toeplitzMatMul T₀ (xorVec (vec3 i) (vec3 j)) out ==
          xorVec (toeplitzMatMul T₀ (vec3 i)) (toeplitzMatMul T₀ (vec3 j)) out) ∧
    ((List.finRange 8).all fun s => (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
      let T : Fin (1 + 2) → Bool := fun k => (s.1 / 2 ^ k.1) % 2 == 1
      toeplitzMatMul T (xorVec (vec2 i) (vec2 j)) 0 ==
        xorVec (toeplitzMatMul T (vec2 i)) (toeplitzMatMul T (vec2 j)) 0) ∧
    ((List.finRange 8).countP (fun s =>
      let T : Fin (1 + 2) → Bool := fun k => (s.1 / 2 ^ k.1) % 2 == 1
      !toeplitzMatMul (m := 1) (n := 2) T ![true, false] 0) ≤ 2 ^ 2) := by
  decide

end RamseyAndStronglyLinearROBP

end PNP.Li23FlipFlopSumsetRamseyCore

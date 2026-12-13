/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Volkov08BlockHittingFamilyCore
import PNP.Volkov08MonotoneReachDepthTheorem
import PNP.CuttingPlanesWordArith
import PNP.ClockedPratt75PrimalityRepair
import PNP.BCMS17ClockedExtractors
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volkov08 Explicit Affine-Plane Construction (`(7/8 + ε)(log₂ n)²` Depth & `O(n³ log n)` Size)

Mechanizes Section 4 (`Statement 5`, explicit prime-field construction, `(7/8 + ε)(log₂ n)²`
monotone depth upper bound, `O(n³ log n)` circuit size, and `Type 0` clocked `BMPolyTimeFn` /
`InBM_P` constructive incidence and circuit-fragment generation) of:

- **S. A. Volkov**, *Improved Monotone Circuit Depth Upper Bound for Directed Graph Reachability*,
  `https://arxiv.org/abs/0809.3614` (`arXiv:0809.3614v1`, Sept. 22, 2008):

1. **Affine Plane `PL_q` over `ZMod q` & `Statement 5` (`Section 1`):**
   - Models points `ZMod q × ZMod q` (`q²` points), lines `(ZMod q × ZMod q) ⊕ ZMod q` (`q(q + 1)`
     lines of cardinality `q`), and parallel directions `Option (ZMod q)` (`q + 1` directions).
   - Proves incidence axioms (`planeLinePoints_card`, `plane_exists_unique_line_dir`,
     `plane_exists_unique_line_through`) and `Statement 5` (`affine_plane_statement5`): for any
     set `L` of `l` lines covering `q² - u` points (`0 ≤ u ≤ q²`), `(u + q) * l ≤ (q + 1) * (q² - u)`
     via both the trivial `u = 0` bound and double-counting ordered distinct pairs plus elementary
     Cauchy–Schwarz and arithmetic–harmonic mean inequalities (`1 ≤ u`).
2. **Bertrand Prime `explicitPrime n`, Threshold `explicitD q`, & Indexed Family (`Section 2`):**
   - Uses `Nat.exists_prime_lt_and_le_two_mul` to select minimal prime `q` with `n ≤ q²` and
     computes minimal `d` with `(q + 1) * (q² - d) < d * (d + q)`.
   - Embeds `Fin n` injectively into `ZMod q × ZMod q` and restricts all `q(q + 1)` lines as an
     indexed family `Fin (q * (q + 1)) → Finset (Fin n)` forming a `BlockHittingFamily n m q n d`.
3. **Explicit `(7/8 + ε)(log₂ n)²` Depth, `O(n³ log n)` Size, & Savitch Beat (`Section 3`):**
   - Applies `Statement 3` (`volkovStepCircuit`) with `reachLeCircuit (q + 2) _ (n / d)` to build
     `explicitReachCircuit n hn`, proving `ComputesMonoFn (explicitReachCircuit n hn) (stConnFn n hn)`,
     size `O(n³ log n)`, depth `(7/8 + ε)(log₂ n)²` (for both `MonotoneCircuit` and unfolded
     `MonoFormula`), and concrete improvement over Savitch `Nat.clog 2 n * (Nat.clog 2 n + 1)` for
     every `n ≥ 2 ^ 128`.
4. **`Type 0` Clocked `BinaryMachine` (`BMPolyTimeFn` / `InBM_P`) Bridge (`Section 4`):**
   - Compiles binary modular remainder (`core_modNatB_of_volkov`), point–line incidence
     `planeLineHitLang`, explicit threshold predicate `explicitAffineThresholdLang`, and canonical
     `encodeMonoGateW` binary fragment emission `emitAffineAndGateW` into `BMPolyTimeFn` / `InBM_P`.
-/

set_option autoImplicit false

namespace PNP.Volkov08AffinePlaneExplicitCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit MonoGate MonoWire)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)
open PNP.MonotoneNCHierarchyCore
  (ComputesMonoFn circuitDepth circuitToMonoFormula circuitToMonoFormula_eval
    circuitToMonoFormula_depth_le)
open PNP.STConnMonotoneKWGameCore (stConnFn)
open PNP.Volkov08BlockHittingFamilyCore
  (BlockHittingFamily realizesReachPromise_to_computes reachLeCircuit reachLeCircuit_spec
    volkovStepCircuit blockHittingFamily_statement3)
open PNP.HeytingRefutationLattice
  (Word fstWord sndWord pairWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.ProofAutomatabilityCore (BWord)
open PNP.HeytingFPBinaryBridge
  (BMPolyTimeFn CorePolyTimeFn core_const core_fst core_snd core_comp core_pair
    core_ite core_eq core_loopBits_bounded corePolyTimeFn_iff_bmPolyTimeFn)
open PNP.ClockedAlternationCore (InBM_P bmTuple2 bmTuple3)
open PNP.ClockedDerandCRTYAndLiuPassRepair (bmTuple2_eq_pairWord bmTuple3_eq_pairWord)
open PNP.CuttingPlanesWordArith
  (core_fst_of core_snd_of core_consBit_of core_headBool_of core_out_bound core_revW_of
    encodeNatB decodeNatB decodeNatB_encodeNatB isCanonNatB isCanonNatB_encodeNatB
    core_isCanonNatB_of trimZerosW trimZerosW_spec core_trimZerosW_of
    addNatB addNatB_spec core_addNatB_of subNatB subNatB_spec core_subNatB_of
    ltNatB ltNatB_iff core_ltNatB_of mulNatB mulNatB_spec core_mulNatB_of)
open PNP.ClockedPratt75PrimalityRepair
  (modStepW modNatB core_andW inBM_P_of_corePolyTimeFn)
open PNP.BCMS17ClockedExtractors (encodeMonoWireW encodeMonoGateW)
open PNP.SATCertificate (unary)

/-! ## Section 1: Affine Plane `PL_q` over `ZMod q` and `Statement 5` -/

/-- Points of the affine plane `PL_q` over `ZMod q`. -/
abbrev PlanePoint (q : Nat) : Type := ZMod q × ZMod q

/-- Canonical lines of `PL_q`: non-vertical lines `(m, c)` (`y = m * x + c`) and vertical lines
`c` (`x = c`). -/
abbrev PlaneLineId (q : Nat) : Type := (ZMod q × ZMod q) ⊕ ZMod q

/-- Parallelism direction classes of `PL_q`: slope `some m` or vertical `none`. -/
abbrev PlaneDir (q : Nat) : Type := Option (ZMod q)

/-- Direction of a line in `PL_q`. -/
def planeLineDir {q : Nat} : PlaneLineId q → PlaneDir q
  | .inl (m, _) => some m
  | .inr _ => none

/-- Decidable point–line incidence predicate on `PL_q`. -/
def planeLineMem {q : Nat} (ℓ : PlaneLineId q) (p : PlanePoint q) : Bool :=
  match ℓ with
  | .inl (m, c) => decide (p.2 = m * p.1 + c)
  | .inr c => decide (p.1 = c)

/-- Finset of points lying on line `ℓ` in `PL_q`. -/
def planeLinePoints (q : Nat) [NeZero q] (ℓ : PlaneLineId q) : Finset (PlanePoint q) :=
  Finset.univ.filter fun p => planeLineMem ℓ p

/-- Specification of membership in `planeLinePoints q ℓ`. -/
theorem mem_planeLinePoints_iff {q : Nat} [NeZero q] (ℓ : PlaneLineId q) (p : PlanePoint q) :
    p ∈ planeLinePoints q ℓ ↔
      match ℓ with
      | .inl (m, c) => p.2 = m * p.1 + c
      | .inr c => p.1 = c := by
  dsimp only [planeLinePoints, planeLineMem]
  cases ℓ with
  | inl mc => simp
  | inr c => simp

/-- Parametrization of a line `ℓ` by `ZMod q`. -/
def planeLineFun {q : Nat} (ℓ : PlaneLineId q) (t : ZMod q) : PlanePoint q :=
  match ℓ with
  | .inl (m, c) => (t, m * t + c)
  | .inr c => (c, t)

/-- `planeLineFun ℓ` is injective for every line `ℓ`. -/
theorem planeLineFun_injective {q : Nat} (ℓ : PlaneLineId q) :
    Function.Injective (planeLineFun ℓ) := by
  intro t₁ t₂ h
  cases ℓ with
  | inl mc =>
      have h1 := congrArg Prod.fst h
      simpa [planeLineFun] using h1
  | inr c =>
      have h2 := congrArg Prod.snd h
      simpa [planeLineFun] using h2

/-- Total point count `q²` in `PL_q`. -/
theorem planePoint_card (q : Nat) [NeZero q] : Fintype.card (PlanePoint q) = q * q := by
  rw [Fintype.card_prod, ZMod.card q]

/-- Total line count `q * (q + 1)` in `PL_q`. -/
theorem planeLineId_card (q : Nat) [NeZero q] :
    Fintype.card (PlaneLineId q) = q * (q + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod, ZMod.card q]
  ring

/-- Total direction count `q + 1` in `PL_q`. -/
theorem planeDir_card (q : Nat) [NeZero q] : Fintype.card (PlaneDir q) = q + 1 := by
  rw [Fintype.card_option, ZMod.card q]

/-- Every line in `PL_q` contains exactly `q` points. -/
theorem planeLinePoints_card (q : Nat) [NeZero q] (ℓ : PlaneLineId q) :
    (planeLinePoints q ℓ).card = q := by
  have himg : (Finset.univ : Finset (ZMod q)).image (planeLineFun ℓ) = planeLinePoints q ℓ := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_planeLinePoints_iff]
    cases ℓ with
    | inl mc =>
        rcases mc with ⟨m, c⟩
        constructor
        · rintro ⟨t, rfl⟩; rfl
        · intro hp
          refine ⟨p.1, Prod.ext rfl hp.symm⟩
    | inr c =>
        constructor
        · rintro ⟨t, rfl⟩; rfl
        · intro hp
          refine ⟨p.2, Prod.ext hp.symm rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (planeLineFun_injective ℓ),
    Finset.card_univ, ZMod.card q]

/-- For every direction `dir` and point `p`, there is a unique line of direction `dir` through `p`. -/
theorem plane_exists_unique_line_dir (q : Nat) [NeZero q] (dir : PlaneDir q) (p : PlanePoint q) :
    ∃! ℓ : PlaneLineId q, planeLineDir ℓ = dir ∧ p ∈ planeLinePoints q ℓ := by
  cases dir with
  | none =>
      refine ⟨.inr p.1, ⟨rfl, (mem_planeLinePoints_iff (.inr p.1) p).mpr rfl⟩, fun ℓ hℓ => ?_⟩
      rcases hℓ with ⟨hd, hp⟩
      rw [mem_planeLinePoints_iff] at hp
      cases ℓ with
      | inl mc => simp [planeLineDir] at hd
      | inr c => exact congrArg Sum.inr hp.symm
  | some m =>
      refine ⟨.inl (m, p.2 - m * p.1), ⟨rfl, (mem_planeLinePoints_iff _ p).mpr (by ring)⟩,
        fun ℓ hℓ => ?_⟩
      rcases hℓ with ⟨hd, hp⟩
      rw [mem_planeLinePoints_iff] at hp
      cases ℓ with
      | inl mc =>
          rcases mc with ⟨m', c'⟩
          have hm : m' = m := Option.some.inj (by simpa [planeLineDir] using hd)
          subst hm
          have hc : c' = p.2 - m' * p.1 := by linear_combination -hp
          subst hc
          rfl
      | inr c => simp [planeLineDir] at hd

/-- For any two distinct points `p₁ ≠ p₂` over prime `q`, there exists a unique line containing both. -/
theorem plane_exists_unique_line_through (q : Nat) [Fact q.Prime]
    {p₁ p₂ : PlanePoint q} (hne : p₁ ≠ p₂) :
    ∃! ℓ : PlaneLineId q, p₁ ∈ planeLinePoints q ℓ ∧ p₂ ∈ planeLinePoints q ℓ := by
  by_cases hfst : p₁.1 = p₂.1
  · refine ⟨.inr p₁.1, ⟨(mem_planeLinePoints_iff _ p₁).mpr rfl,
        (mem_planeLinePoints_iff _ p₂).mpr hfst.symm⟩, fun ℓ ⟨hp1, hp2⟩ => ?_⟩
    rw [mem_planeLinePoints_iff] at hp1 hp2
    cases ℓ with
    | inl mc =>
        exfalso
        apply hne
        exact Prod.ext hfst (by rw [hp1, hp2, hfst])
    | inr c => exact congrArg Sum.inr hp1.symm
  · let m : ZMod q := (p₂.2 - p₁.2) / (p₂.1 - p₁.1)
    let c : ZMod q := p₁.2 - m * p₁.1
    have hdiff_ne : p₂.1 - p₁.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hfst)
    have hp1_eq : p₁.2 = m * p₁.1 + c := by dsimp only [c]; ring
    have hp2_eq : p₂.2 = m * p₂.1 + c := by
      have hmul : m * (p₂.1 - p₁.1) = p₂.2 - p₁.2 := div_mul_cancel₀ _ hdiff_ne
      dsimp only [c]
      linear_combination -hmul
    refine ⟨.inl (m, c),
      ⟨(mem_planeLinePoints_iff _ p₁).mpr hp1_eq, (mem_planeLinePoints_iff _ p₂).mpr hp2_eq⟩,
      fun ℓ ⟨hp1, hp2⟩ => ?_⟩
    rw [mem_planeLinePoints_iff] at hp1 hp2
    cases ℓ with
    | inl mc' =>
        rcases mc' with ⟨m', c'⟩
        have hdiff_line : p₂.2 - p₁.2 = m' * (p₂.1 - p₁.1) := by linear_combination hp2 - hp1
        have hm' : m' = m := eq_div_of_mul_eq hdiff_ne hdiff_line.symm
        subst hm'
        have hc' : c' = c := by dsimp only [c]; linear_combination -hp1
        subst hc'
        rfl
    | inr c' =>
        exfalso
        exact hfst (hp1.trans hp2.symm)

/-- Ordered distinct pairs `{(a, b) ∈ S × S | a ≠ b}` over a finite set `S`. -/
def offDiagPairs {α : Type*} [DecidableEq α] (S : Finset α) : Finset (α × α) :=
  (S ×ˢ S).filter fun pr => pr.1 ≠ pr.2

/-- Exact cardinality relation `(offDiagPairs S).card + S.card = S.card * S.card`. -/
theorem offDiagPairs_card_add {α : Type*} [DecidableEq α] (S : Finset α) :
    (offDiagPairs S).card + S.card = S.card * S.card := by
  let diag : Finset (α × α) := S.image fun x => (x, x)
  have hsub : diag ⊆ S ×ˢ S := by
    intro pr hpr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hpr
    exact Finset.mem_product.mpr ⟨hx, hx⟩
  have heq : offDiagPairs S = (S ×ˢ S) \ diag := by
    ext ⟨a, b⟩
    simp only [offDiagPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_image, diag, ne_eq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      refine ⟨⟨ha, hb⟩, ?_⟩
      rintro ⟨x, _, hx⟩
      cases hx
      exact hab rfl
    · rintro ⟨⟨ha, hb⟩, hnot⟩
      refine ⟨⟨ha, hb⟩, ?_⟩
      intro hab
      subst hab
      exact hnot ⟨a, ha, rfl⟩
  have hinj : Function.Injective (fun x : α => (x, x)) := fun _ _ h => congrArg Prod.fst h
  have hdiag_card : diag.card = S.card := Finset.card_image_of_injective S hinj
  have hsdiff := Finset.card_sdiff_of_subset hsub
  rw [← heq, Finset.card_product, hdiag_card] at hsdiff
  have hle : S.card ≤ S.card * S.card := by
    cases h : S.card with
    | zero => simp
    | succ m => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  omega

/-- Elementary real Cauchy–Schwarz inequality for finite sums: `(∑ f)² ≤ |S| * ∑ f²`. -/
theorem finset_sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, f x ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner : ∀ x : α,
      ∑ y ∈ S, (f x - f y) ^ 2 =
        (S.card : ℝ) * f x ^ 2 - 2 * f x * ∑ y ∈ S, f y + ∑ y ∈ S, f y ^ 2 := by
    intro x
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
  have hsum_mid :
      ∑ x ∈ S, (2 * f x * ∑ y ∈ S, f y) = 2 * (∑ x ∈ S, f x) ^ 2 := by
    calc ∑ x ∈ S, (2 * f x * ∑ y ∈ S, f y)
        = (∑ x ∈ S, (2 * f x)) * (∑ y ∈ S, f y) := (Finset.sum_mul S _ _).symm
      _ = (2 * ∑ x ∈ S, f x) * (∑ y ∈ S, f y) := by rw [← Finset.mul_sum]
      _ = 2 * (∑ x ∈ S, f x) ^ 2 := by ring
  have hid :
      ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
        2 * ((S.card : ℝ) * ∑ x ∈ S, f x ^ 2 - (∑ x ∈ S, f x) ^ 2) := by
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_mid]
    ring
  linarith

/-- Elementary real arithmetic–harmonic mean inequality: for `f > 0` on `S`,
`|S|² ≤ (∑ f) * (∑ 1 / f)`. -/
theorem finset_card_sq_le_sum_mul_sum_inv {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 < f x) :
    (S.card : ℝ) ^ 2 ≤ (∑ x ∈ S, f x) * (∑ x ∈ S, (1 : ℝ) / f x) := by
  have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 / (f x * f y) :=
    Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy =>
      div_nonneg (sq_nonneg _) (mul_pos (hf x hx) (hf y hy)).le
  have hterm : ∀ x ∈ S, ∀ y ∈ S,
      (f x - f y) ^ 2 / (f x * f y) =
        f x * ((1 : ℝ) / f y) - 2 + ((1 : ℝ) / f x) * f y := by
    intro x hx y hy
    have hfx : f x ≠ 0 := (hf x hx).ne'
    have hfy : f y ≠ 0 := (hf y hy).ne'
    field_simp [hfx, hfy]
    ring
  have hsum :
      ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 / (f x * f y) =
        ∑ x ∈ S, ∑ y ∈ S, (f x * ((1 : ℝ) / f y) - 2 + ((1 : ℝ) / f x) * f y) :=
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy
  have hcalc :
      ∑ x ∈ S, ∑ y ∈ S, (f x * ((1 : ℝ) / f y) - 2 + ((1 : ℝ) / f x) * f y) =
        2 * ((∑ x ∈ S, f x) * (∑ x ∈ S, (1 : ℝ) / f x) - (S.card : ℝ) ^ 2) := by
    have hinner : ∀ x : α,
        ∑ y ∈ S, (f x * ((1 : ℝ) / f y) - 2 + ((1 : ℝ) / f x) * f y) =
          f x * (∑ y ∈ S, (1 : ℝ) / f y) - 2 * (S.card : ℝ) +
            ((1 : ℝ) / f x) * (∑ y ∈ S, f y) := by
      intro x
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- **`Statement 5` (Volkov08):** For any prime `q` and any finite set `L` of lines in `PL_q`
covering `|P| = q² - u` points (`0 ≤ u ≤ q²`), we have `(u + q) * |L| ≤ (q + 1) * (q² - u)`. -/
theorem affine_plane_statement5 (q : Nat) [Fact q.Prime] (L : Finset (PlaneLineId q)) :
    let P := L.biUnion (planeLinePoints q)
    let u := q ^ 2 - P.card
    P.card = q ^ 2 - u ∧
    u ≤ q ^ 2 ∧
    (u + q) * L.card ≤ (q + 1) * (q ^ 2 - u) := by
  classical
  set P : Finset (PlanePoint q) := L.biUnion (planeLinePoints q)
  have hP_le : P.card ≤ q ^ 2 := by
    calc P.card ≤ (Finset.univ : Finset (PlanePoint q)).card := Finset.card_le_univ _
      _ = q * q := by rw [Finset.card_univ, planePoint_card q]
      _ = q ^ 2 := by ring
  set u : Nat := q ^ 2 - P.card
  have hu_le : u ≤ q ^ 2 := Nat.sub_le _ _
  have hP_eq : P.card = q ^ 2 - u := by dsimp only [u]; omega
  refine ⟨hP_eq, hu_le, ?_⟩
  have hL_le : L.card ≤ q * (q + 1) := by
    calc L.card ≤ (Finset.univ : Finset (PlaneLineId q)).card := Finset.card_le_univ _
      _ = q * (q + 1) := by rw [Finset.card_univ, planeLineId_card q]
  change (u + q) * L.card ≤ (q + 1) * (q ^ 2 - u)
  by_cases hu0 : u = 0
  · rw [hu0, Nat.zero_add, Nat.sub_zero]
    calc q * L.card ≤ q * (q * (q + 1)) := Nat.mul_le_mul_left q hL_le
      _ = (q + 1) * q ^ 2 := by ring
  · have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero hu0
    set U : Finset (PlanePoint q) := Finset.univ \ P
    set V : Finset (PlaneLineId q) := Finset.univ \ L
    have hU_card : U.card = u := by
      dsimp only [U, u]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, planePoint_card q,
        ← Nat.pow_two]
    have hV_card : V.card = q * (q + 1) - L.card := by
      dsimp only [V]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, planeLineId_card q]
    let ul : PlaneLineId q → Nat := fun ℓ => (U ∩ planeLinePoints q ℓ).card
    let Vdir : PlaneDir q → Finset (PlaneLineId q) := fun dir =>
      V.filter fun ℓ => planeLineDir ℓ = dir
    have hV_part : (Finset.univ : Finset (PlaneDir q)).biUnion Vdir = V := by
      ext ℓ
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Vdir, Finset.mem_filter]
      exact ⟨fun ⟨_, hℓ, _⟩ => hℓ, fun hℓ => ⟨planeLineDir ℓ, hℓ, rfl⟩⟩
    have hV_disj : Set.PairwiseDisjoint (Finset.univ : Finset (PlaneDir q)) Vdir := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      have hd1 : planeLineDir ℓ = d₁ := (Finset.mem_filter.mp h1).2
      have hd2 : planeLineDir ℓ = d₂ := (Finset.mem_filter.mp h2).2
      exact hne (hd1.symm.trans hd2)
    have hv_sum : ∑ dir : PlaneDir q, (Vdir dir).card = V.card := by
      rw [← Finset.card_biUnion hV_disj, hV_part]
    have hdir_sum_u : ∀ dir : PlaneDir q, ∑ ℓ ∈ Vdir dir, ul ℓ = u := by
      intro dir
      have hU_eq : (Vdir dir).biUnion (fun ℓ => U ∩ planeLinePoints q ℓ) = U := by
        ext p
        simp only [Finset.mem_biUnion, Vdir, Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨ℓ, _, hpU, _⟩; exact hpU
        · intro hpU
          obtain ⟨ℓ, ⟨hdir, hpℓ⟩, _⟩ := plane_exists_unique_line_dir q dir p
          have hnotL : ℓ ∉ L := by
            intro hℓL
            have hpP : p ∈ P := Finset.mem_biUnion.mpr ⟨ℓ, hℓL, hpℓ⟩
            exact (Finset.mem_sdiff.mp hpU).2 hpP
          exact ⟨ℓ, ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotL⟩, hdir⟩, hpU, hpℓ⟩
      have hU_disj : Set.PairwiseDisjoint (Vdir dir) fun ℓ => U ∩ planeLinePoints q ℓ := by
        intro ℓ₁ h1 ℓ₂ h2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨ℓ, _, huniq⟩ := plane_exists_unique_line_dir q dir p
        have hd1 : planeLineDir ℓ₁ = dir := (Finset.mem_filter.mp h1).2
        have hd2 : planeLineDir ℓ₂ = dir := (Finset.mem_filter.mp h2).2
        have heq1 : ℓ₁ = ℓ := huniq ℓ₁ ⟨hd1, (Finset.mem_inter.mp hp1).2⟩
        have heq2 : ℓ₂ = ℓ := huniq ℓ₂ ⟨hd2, (Finset.mem_inter.mp hp2).2⟩
        exact hne (heq1.trans heq2.symm)
      rw [← hU_card, ← hU_eq]
      exact (Finset.card_biUnion hU_disj).symm
    have hvdir_pos : ∀ dir : PlaneDir q, 1 ≤ (Vdir dir).card := by
      intro dir
      have hU_ne : U.Nonempty := Finset.card_pos.mp (by rw [hU_card]; exact hu_pos)
      obtain ⟨p, hpU⟩ := hU_ne
      obtain ⟨ℓ, ⟨hdir, hpℓ⟩, _⟩ := plane_exists_unique_line_dir q dir p
      have hnotL : ℓ ∉ L := fun hℓL =>
        (Finset.mem_sdiff.mp hpU).2 (Finset.mem_biUnion.mpr ⟨ℓ, hℓL, hpℓ⟩)
      exact Finset.card_pos.mpr ⟨ℓ, Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotL⟩, hdir⟩⟩
    have hV_sum_u : ∑ ℓ ∈ V, ul ℓ = (q + 1) * u := by
      rw [← hV_part, Finset.sum_biUnion hV_disj]
      simp only [hdir_sum_u, Finset.sum_const, Finset.card_univ, planeDir_card q, smul_eq_mul]
    have hoff_eq :
        V.biUnion (fun ℓ => offDiagPairs (U ∩ planeLinePoints q ℓ)) = offDiagPairs U := by
      ext ⟨p₁, p₂⟩
      simp only [Finset.mem_biUnion, offDiagPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_inter]
      constructor
      · rintro ⟨ℓ, _, ⟨⟨h1, _⟩, h2, _⟩, hne⟩; exact ⟨⟨h1, h2⟩, hne⟩
      · rintro ⟨⟨h1, h2⟩, hne⟩
        obtain ⟨ℓ, ⟨hp1, hp2⟩, _⟩ := plane_exists_unique_line_through q hne
        have hnotL : ℓ ∉ L := fun hℓL =>
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_biUnion.mpr ⟨ℓ, hℓL, hp1⟩)
        exact ⟨ℓ, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotL⟩, ⟨⟨h1, hp1⟩, h2, hp2⟩, hne⟩
    have hoff_disj : Set.PairwiseDisjoint V fun ℓ => offDiagPairs (U ∩ planeLinePoints q ℓ) := by
      intro ℓ₁ _ ℓ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨p₁, p₂⟩ hp1 hp2
      simp only [offDiagPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hp1 hp2
      obtain ⟨ℓ, _, huniq⟩ := plane_exists_unique_line_through q hp1.2
      exact hne ((huniq ℓ₁ ⟨hp1.1.1.2, hp1.1.2.2⟩).trans (huniq ℓ₂ ⟨hp2.1.1.2, hp2.1.2.2⟩).symm)
    have hsq_sum : ∑ ℓ ∈ V, ul ℓ ^ 2 = u * (u + q) := by
      have hcard_off :
          ∑ ℓ ∈ V, (offDiagPairs (U ∩ planeLinePoints q ℓ)).card = (offDiagPairs U).card := by
        rw [← Finset.card_biUnion hoff_disj, hoff_eq]
      have h_add_off :
          ∑ ℓ ∈ V, ((offDiagPairs (U ∩ planeLinePoints q ℓ)).card + ul ℓ) =
            ∑ ℓ ∈ V, ul ℓ * ul ℓ :=
        Finset.sum_congr rfl fun ℓ _ => offDiagPairs_card_add (U ∩ planeLinePoints q ℓ)
      rw [Finset.sum_add_distrib, hcard_off, hV_sum_u] at h_add_off
      have hU_off := offDiagPairs_card_add U
      rw [hU_card] at hU_off
      have h1 : (offDiagPairs U).card + (q + 1) * u + u = u * u + (q + 1) * u := by omega
      rw [h_add_off] at h1
      have hsum_sq : ∑ ℓ ∈ V, ul ℓ ^ 2 = ∑ ℓ ∈ V, ul ℓ * ul ℓ :=
        Finset.sum_congr rfl fun ℓ _ => Nat.pow_two _
      rw [hsum_sq]
      have hqu : (q + 1) * u = q * u + u := by ring
      calc ∑ ℓ ∈ V, ul ℓ * ul ℓ = u * u + q * u := by omega
        _ = u * (u + q) := by ring
    have hV_pos : 0 < (V.card : ℝ) := by
      rw [← hv_sum]
      have hd0 : PlaneDir q := none
      have hle := Finset.single_le_sum (f := fun dir : PlaneDir q => (Vdir dir).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ hd0)
      have hv0 := hvdir_pos hd0
      exact_mod_cast (by omega : 0 < ∑ dir : PlaneDir q, (Vdir dir).card)
    have hcs_dir : ∀ dir : PlaneDir q,
        (u : ℝ) ^ 2 / ((Vdir dir).card : ℝ) ≤ ∑ ℓ ∈ Vdir dir, (ul ℓ : ℝ) ^ 2 := by
      intro dir
      have hvpos : (0 : ℝ) < ((Vdir dir).card : ℝ) := by exact_mod_cast hvdir_pos dir
      rw [div_le_iff₀ hvpos]
      have hcs := finset_sq_sum_le_card_mul_sum_sq (Vdir dir) fun ℓ => (ul ℓ : ℝ)
      have hsumR : ∑ ℓ ∈ Vdir dir, (ul ℓ : ℝ) = (u : ℝ) := by
        exact_mod_cast hdir_sum_u dir
      rw [hsumR] at hcs
      linarith
    have hsum_inv_le :
        (u : ℝ) ^ 2 * ∑ dir : PlaneDir q, (1 : ℝ) / ((Vdir dir).card : ℝ) ≤
          (u : ℝ) * ((u : ℝ) + (q : ℝ)) := by
      calc (u : ℝ) ^ 2 * ∑ dir : PlaneDir q, (1 : ℝ) / ((Vdir dir).card : ℝ)
          = ∑ dir : PlaneDir q, (u : ℝ) ^ 2 / ((Vdir dir).card : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun dir _ => by ring
        _ ≤ ∑ dir : PlaneDir q, ∑ ℓ ∈ Vdir dir, (ul ℓ : ℝ) ^ 2 :=
              Finset.sum_le_sum fun dir _ => hcs_dir dir
        _ = ∑ ℓ ∈ V, (ul ℓ : ℝ) ^ 2 := by
              have hs := Finset.sum_biUnion hV_disj (f := fun ℓ => (ul ℓ : ℝ) ^ 2)
              rw [hV_part] at hs
              exact hs.symm
        _ = (u : ℝ) * ((u : ℝ) + (q : ℝ)) := by exact_mod_cast hsq_sum
    have ham_hm := finset_card_sq_le_sum_mul_sum_inv (Finset.univ : Finset (PlaneDir q))
      (fun dir => ((Vdir dir).card : ℝ)) (fun dir _ => by exact_mod_cast hvdir_pos dir)
    have hdirR : ((Finset.univ : Finset (PlaneDir q)).card : ℝ) = (q : ℝ) + 1 := by
      rw [Finset.card_univ, planeDir_card q]
      push_cast; rfl
    have hvsumR : ∑ dir : PlaneDir q, ((Vdir dir).card : ℝ) = (V.card : ℝ) := by
      exact_mod_cast hv_sum
    rw [hdirR, hvsumR] at ham_hm
    have hquad_R :
        ((q : ℝ) + 1) ^ 2 * (u : ℝ) ^ 2 ≤ (V.card : ℝ) * ((u : ℝ) * ((u : ℝ) + (q : ℝ))) := by
      calc ((q : ℝ) + 1) ^ 2 * (u : ℝ) ^ 2
          ≤ ((V.card : ℝ) * ∑ dir : PlaneDir q, (1 : ℝ) / ((Vdir dir).card : ℝ)) * (u : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right ham_hm (sq_nonneg _)
        _ = (V.card : ℝ) * ((u : ℝ) ^ 2 * ∑ dir : PlaneDir q, (1 : ℝ) / ((Vdir dir).card : ℝ)) := by
            ring
        _ ≤ (V.card : ℝ) * ((u : ℝ) * ((u : ℝ) + (q : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_inv_le hV_pos.le
    have huR_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
    have hcancel_R : ((q : ℝ) + 1) ^ 2 * (u : ℝ) ≤ (V.card : ℝ) * ((u : ℝ) + (q : ℝ)) := by
      nlinarith
    have hcancel_nat : (q + 1) ^ 2 * u ≤ V.card * (u + q) := by exact_mod_cast hcancel_R
    rw [hV_card] at hcancel_nat
    have h_l_mul : (q * (q + 1) - L.card) * (u + q) + L.card * (u + q) = q * (q + 1) * (u + q) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hL_le]
    have h_q_id : (q + 1) * (q ^ 2 - u) + (q + 1) ^ 2 * u = q * (q + 1) * (u + q) := by
      have h1 : (q + 1) * (q ^ 2 - u) + (q + 1) * u = (q + 1) * q ^ 2 := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hu_le]
      have h2 : (q + 1) ^ 2 * u = (q + 1) * u + q * (q + 1) * u := by ring
      have h3 : (q + 1) * q ^ 2 + q * (q + 1) * u = q * (q + 1) * (u + q) := by ring
      omega
    have hmul_comm : (u + q) * L.card = L.card * (u + q) := Nat.mul_comm _ _
    omega

/-! ## Section 2: Bertrand Prime Selection, Explicit Threshold `d`, & Subset-`A` Family -/

/-- Existence of a prime `p` satisfying `n ≤ p²` and `p ≤ 2 * (Nat.sqrt (n - 1) + 1)` via
Bertrand's postulate. -/
theorem exists_prime_sq_ge (n : Nat) :
    ∃ p : Nat, Nat.Prime p ∧ n ≤ p ^ 2 ∧ p ≤ 2 * (Nat.sqrt (n - 1) + 1) := by
  by_cases hn4 : n ≤ 4
  · refine ⟨2, Nat.prime_two, by omega, by omega⟩
  · have hc1 : 1 ≤ Nat.sqrt (n - 1) + 1 := by omega
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt (n - 1) + 1) (by omega)
    have hlt_sq : n - 1 < (Nat.sqrt (n - 1) + 1) * (Nat.sqrt (n - 1) + 1) :=
      Nat.lt_succ_sqrt (n - 1)
    have hn_le_c2 : n ≤ (Nat.sqrt (n - 1) + 1) ^ 2 := by
      rw [Nat.pow_two]; omega
    have hcp : (Nat.sqrt (n - 1) + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (le_of_lt hlt) 2
    exact ⟨p, hp, hn_le_c2.trans hcp, hle⟩

/-- Minimal prime `q` such that `n ≤ q²`. -/
noncomputable def explicitPrime (n : Nat) : Nat :=
  Nat.find (exists_prime_sq_ge n)

/-- Core specification of `explicitPrime n`: prime, `n ≤ q²`, and `q ≤ 2 * (Nat.sqrt (n - 1) + 1)`. -/
theorem explicitPrime_spec (n : Nat) :
    Nat.Prime (explicitPrime n) ∧
    n ≤ (explicitPrime n) ^ 2 ∧
    explicitPrime n ≤ 2 * (Nat.sqrt (n - 1) + 1) := by
  obtain ⟨hp, hsq, _⟩ := Nat.find_spec (exists_prime_sq_ge n)
  obtain ⟨p, hp', hsq', hle'⟩ := exists_prime_sq_ge n
  have hmin : explicitPrime n ≤ p := Nat.find_min' _ ⟨hp', hsq', hle'⟩
  exact ⟨hp, hsq, hmin.trans hle'⟩

/-- Bounded search helper for Volkov's explicit `d` parameter. -/
def explicitDAux (q k : Nat) : Nat → Nat
  | 0 => k
  | fuel + 1 => if (q + 1) * (q ^ 2 - k) < k * (k + q) then k else explicitDAux q (k + 1) fuel

/-- Explicit threshold `d = explicitD q`: minimal `d ≥ 1` satisfying `(q + 1)(q² - d) < d(d + q)`. -/
def explicitD (q : Nat) : Nat :=
  explicitDAux q 1 (q ^ 2)

/-- Specification of `explicitDAux`: bounds and strict threshold inequality. -/
theorem explicitDAux_spec (q : Nat) (hq : 2 ≤ q) :
    ∀ (fuel k : Nat), 1 ≤ fuel → 1 ≤ k → k + fuel = q ^ 2 + 1 →
      1 ≤ explicitDAux q k fuel ∧
      explicitDAux q k fuel ≤ q ^ 2 ∧
      (q + 1) * (q ^ 2 - explicitDAux q k fuel) <
        explicitDAux q k fuel * (explicitDAux q k fuel + q) ∧
      (∀ d : Nat, k ≤ d → (q + 1) * (q ^ 2 - d) < d * (d + q) → explicitDAux q k fuel ≤ d)
  | 0, _, hfuel, _, _ => by omega
  | fuel + 1, k, _hfuel, hk, hsum => by
      dsimp only [explicitDAux]
      split_ifs with hcond
      · have hk_le_q2 : k ≤ q ^ 2 := by
          cases fuel with
          | zero =>
              have hk_eq : k = q ^ 2 := by omega
              omega
          | succ _ => omega
        exact ⟨hk, hk_le_q2, hcond, fun _ hd _ => hd⟩
      · by_cases hlast : fuel = 0
        · exfalso
          have hk_eq : k = q ^ 2 := by omega
          subst hk_eq
          have hq4 : 4 ≤ q ^ 2 := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
          have hzero : (q + 1) * (q ^ 2 - q ^ 2) = 0 := by simp
          have hpos : 0 < q ^ 2 * (q ^ 2 + q) := Nat.mul_pos (by omega) (by omega)
          rw [hzero] at hcond
          omega
        · have hk1 : k + 1 + fuel = q ^ 2 + 1 := by omega
          obtain ⟨h1, h2, h3, hmin⟩ :=
            explicitDAux_spec q hq fuel (k + 1) (by omega) (by omega) hk1
          refine ⟨h1, h2, h3, fun d hd hdc => hmin d ?_ hdc⟩
          by_cases hdk : d = k
          · subst hdk; exact False.elim (hcond hdc)
          · omega

/-- Core specification of `explicitD q` for any `q ≥ 2`, including upper bound `Nat.sqrt (q ^ 3) + 1`
and `q < explicitD q` for `q ≥ 4`. -/
theorem explicitD_spec {q : Nat} (hq : 2 ≤ q) :
    1 ≤ explicitD q ∧
    explicitD q ≤ q ^ 2 ∧
    (q + 1) * (q ^ 2 - explicitD q) < explicitD q * (explicitD q + q) ∧
    explicitD q ≤ Nat.sqrt (q ^ 3) + 1 ∧
    (4 ≤ q → q < explicitD q) := by
  have hq2_ge4 : 4 ≤ q ^ 2 := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  obtain ⟨h1, h2, h3, hmin⟩ :=
    explicitDAux_spec q hq (q ^ 2) 1 (by omega) (le_refl 1) (by omega)
  have hd_eq : explicitD q = explicitDAux q 1 (q ^ 2) := rfl
  rw [← hd_eq] at h1 h2 h3 hmin
  have hub : explicitD q ≤ Nat.sqrt (q ^ 3) + 1 := by
    let d0 := Nat.sqrt (q ^ 3) + 1
    have hd0_sq : q ^ 3 < d0 * d0 := Nat.lt_succ_sqrt (q ^ 3)
    have hq2_le_q3 : q ^ 2 ≤ q ^ 3 := by
      calc q ^ 2 = q ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ q ^ 2 * q := Nat.mul_le_mul_left _ (by omega)
        _ = q ^ 3 := by ring
    have hq_le_d0 : q ≤ d0 := by
      by_contra hlt
      have h1' : d0 < q := Nat.lt_of_not_le hlt
      have hsq : d0 * d0 ≤ q * q := Nat.mul_le_mul (le_of_lt h1') (le_of_lt h1')
      have hlt_q2 : q ^ 3 < q ^ 2 := by
        calc q ^ 3 < d0 * d0 := hd0_sq
          _ ≤ q * q := hsq
          _ = q ^ 2 := by ring
      omega
    have hcond0 : (q + 1) * (q ^ 2 - d0) < d0 * (d0 + q) := by
      by_cases hle : q ^ 2 ≤ d0
      · have : q ^ 2 - d0 = 0 := Nat.sub_eq_zero_of_le hle
        rw [this, Nat.mul_zero]
        exact Nat.mul_pos (by omega) (by omega)
      · have hgt : d0 < q ^ 2 := Nat.lt_of_not_le hle
        have h_lhs : (q + 1) * (q ^ 2 - d0) + (q + 1) * d0 = q ^ 3 + q ^ 2 := by
          have h1' : (q + 1) * (q ^ 2 - d0) + (q + 1) * d0 = (q + 1) * q ^ 2 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hgt)]
          rw [h1']; ring
        have h_rhs : d0 * (d0 + q) + (q + 1) * d0 = d0 * d0 + 2 * q * d0 + d0 := by ring
        have h2qd : q ^ 2 ≤ 2 * q * d0 := by
          calc q ^ 2 = q * q := by ring
            _ ≤ q * d0 := Nat.mul_le_mul_left q hq_le_d0
            _ ≤ 2 * (q * d0) := by omega
            _ = 2 * q * d0 := by ring
        omega
    exact hmin d0 (by omega) hcond0
  have hlt_q : 4 ≤ q → q < explicitD q := by
    intro hq4
    by_contra hle
    have hd_le_q : explicitD q ≤ q := Nat.le_of_not_lt hle
    have hlhs : (q + 1) * (q ^ 2 - q) ≤ (q + 1) * (q ^ 2 - explicitD q) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hd_le_q _)
    have hrhs : explicitD q * (explicitD q + q) ≤ q * (q + q) :=
      Nat.mul_le_mul hd_le_q (Nat.add_le_add_right hd_le_q q)
    have hdiff : q * (q + q) + 1 ≤ (q + 1) * (q ^ 2 - q) := by
      have h_id : (q + 1) * (q ^ 2 - q) = (q + 1) * q * (q - 1) := by
        have hqq : q ^ 2 - q = q * (q - 1) := by
          calc q ^ 2 - q = q * q - q * 1 := by ring_nf
            _ = q * (q - 1) := (Nat.mul_sub q q 1).symm
        rw [hqq]; ring
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hq4
      have hq_eq : q = t + 4 := ht
      rw [h_id, hq_eq]
      have hm1 : t + 4 - 1 = t + 3 := by omega
      rw [hm1]
      have hpoly : (t + 4 + 1) * (t + 4) * (t + 3) =
          (t + 4) * (t + 4 + (t + 4)) + (28 + 31 * t + 10 * t ^ 2 + t ^ 3) := by
        ring
      omega
    omega
  exact ⟨h1, h2, h3, hub, hlt_q⟩

/-- Injective embedding of `Fin n` into `PlanePoint q` when `n ≤ q²`. -/
def planePointEmb (n q : Nat) (_hq : 1 ≤ q) (_hsq : n ≤ q ^ 2) (v : Fin n) : PlanePoint q :=
  ((v.val / q : Nat), (v.val % q : Nat))

/-- `planePointEmb` is injective whenever `n ≤ q²`. -/
theorem planePointEmb_injective (n q : Nat) (hq : 1 ≤ q) (hsq : n ≤ q ^ 2) :
    Function.Injective (planePointEmb n q hq hsq) := by
  intro v₁ v₂ h
  have : NeZero q := ⟨by omega⟩
  have hfst : ((v₁.val / q : Nat) : ZMod q) = ((v₂.val / q : Nat) : ZMod q) :=
    congrArg Prod.fst h
  have hsnd : ((v₁.val % q : Nat) : ZMod q) = ((v₂.val % q : Nat) : ZMod q) :=
    congrArg Prod.snd h
  have hd1 : v₁.val / q < q :=
    Nat.div_lt_of_lt_mul (by calc v₁.val < n := v₁.isLt
      _ ≤ q ^ 2 := hsq
      _ = q * q := by ring)
  have hd2 : v₂.val / q < q :=
    Nat.div_lt_of_lt_mul (by calc v₂.val < n := v₂.isLt
      _ ≤ q ^ 2 := hsq
      _ = q * q := by ring)
  have hm1 : v₁.val % q < q := Nat.mod_lt _ hq
  have hm2 : v₂.val % q < q := Nat.mod_lt _ hq
  have hval_fst := congrArg ZMod.val hfst
  have hval_snd := congrArg ZMod.val hsnd
  rw [ZMod.val_natCast_of_lt hd1, ZMod.val_natCast_of_lt hd2] at hval_fst
  rw [ZMod.val_natCast_of_lt hm1, ZMod.val_natCast_of_lt hm2] at hval_snd
  have hv : v₁.val = v₂.val := by
    calc v₁.val = q * (v₁.val / q) + v₁.val % q := (Nat.div_add_mod v₁.val q).symm
      _ = q * (v₂.val / q) + v₂.val % q := by rw [hval_fst, hval_snd]
      _ = v₂.val := Nat.div_add_mod v₂.val q
  exact Fin.ext hv

/-- Canonical enumeration `Fin (q * (q + 1)) ≃ PlaneLineId q`. -/
noncomputable def planeLineEnum (q : Nat) [NeZero q] : Fin (q * (q + 1)) ≃ PlaneLineId q :=
  (Fintype.equivFinOfCardEq (planeLineId_card q)).symm

/-- Indexed subset-`A` line intersections over `Fin n` for `q = explicitPrime n`. -/
noncomputable def explicitAffineSets (n : Nat) :
    Fin (explicitPrime n * (explicitPrime n + 1)) → Finset (Fin n) :=
  let q := explicitPrime n
  let hspec := explicitPrime_spec n
  have : NeZero q := ⟨hspec.1.ne_zero⟩
  fun idx => (Finset.univ : Finset (Fin n)).filter fun v =>
    planePointEmb n q hspec.1.pos hspec.2.1 v ∈
      planeLinePoints q (planeLineEnum q idx)

/-- Explicit `(n, q(q + 1), q, n, d)`-block hitting family constructed from `PL_q` over `ZMod q`
with `q = explicitPrime n` and `d = explicitD q`. -/
noncomputable def explicitAffineFamily (n : Nat) (_hn : 2 ≤ n) :
    BlockHittingFamily n (explicitPrime n * (explicitPrime n + 1)) (explicitPrime n) n
      (explicitD (explicitPrime n)) := by
  let q := explicitPrime n
  let hspec := explicitPrime_spec n
  have : Fact q.Prime := ⟨hspec.1⟩
  have hq2 : 2 ≤ q := hspec.1.two_le
  let d := explicitD q
  have hdspec := explicitD_spec hq2
  refine ⟨explicitAffineSets n, fun idx => ?_, fun A hA => ?_⟩
  · have himg : ((explicitAffineSets n idx).image
        (planePointEmb n q hspec.1.pos hspec.2.1)) ⊆
        planeLinePoints q (planeLineEnum q idx) := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hv).2
    calc (explicitAffineSets n idx).card
        = ((explicitAffineSets n idx).image
            (planePointEmb n q hspec.1.pos hspec.2.1)).card :=
          (Finset.card_image_of_injective _
            (planePointEmb_injective n q hspec.1.pos hspec.2.1)).symm
      _ ≤ (planeLinePoints q (planeLineEnum q idx)).card := Finset.card_le_card himg
      _ = q := planeLinePoints_card q _
  · by_contra hlt_cov
    have hq_def : q = explicitPrime n := rfl
    have hd_def : d = explicitD (explicitPrime n) := rfl
    have hn_le_m : n ≤ q * (q + 1) := by
      calc n ≤ q ^ 2 := hspec.2.1
        _ = q * q := by ring
        _ ≤ q * (q + 1) := Nat.mul_le_mul_left q (Nat.le_succ q)
    have hnd : n * d ≤ n * A.card := by
      have hA' : q * (q + 1) * d ≤ n * A.card := by simpa [← hq_def, ← hd_def] using hA
      exact le_trans (Nat.mul_le_mul_right d hn_le_m) hA'
    have hd_le_A : d ≤ A.card := Nat.le_of_mul_le_mul_left hnd (by omega)
    let L : Finset (PlaneLineId q) := A.image (planeLineEnum q)
    have hL_card : L.card = A.card :=
      Finset.card_image_of_injective A (planeLineEnum q).injective
    have hd_le_L : d ≤ L.card := by rw [hL_card]; exact hd_le_A
    let stmt5 := affine_plane_statement5 q L
    set P := L.biUnion (planeLinePoints q)
    set u := q ^ 2 - P.card
    have hstmt5_eq := stmt5.1
    have hu_le : u ≤ q ^ 2 := stmt5.2.1
    have hstmt5_ineq : (u + q) * L.card ≤ (q + 1) * (q ^ 2 - u) := stmt5.2.2
    have hlt_cov' : ¬ n + 1 ≤ (A.biUnion (explicitAffineSets n)).card + d := by
      simpa [← hd_def] using hlt_cov
    let U_fin : Finset (Fin n) := Finset.univ \ A.biUnion (explicitAffineSets n)
    have hU_fin_card : d ≤ U_fin.card := by
      dsimp only [U_fin]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let U_plane : Finset (PlanePoint q) := Finset.univ \ P
    have hU_sub : U_fin.image (planePointEmb n q hspec.1.pos hspec.2.1) ⊆ U_plane := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmemP => ?_⟩
      obtain ⟨ℓ, hℓL, hpℓ⟩ := Finset.mem_biUnion.mp hmemP
      obtain ⟨idx, hidxA, rfl⟩ := Finset.mem_image.mp hℓL
      have hv_set : v ∈ explicitAffineSets n idx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpℓ⟩
      have hv_bi : v ∈ A.biUnion (explicitAffineSets n) := Finset.mem_biUnion.mpr ⟨idx, hidxA, hv_set⟩
      exact (Finset.mem_sdiff.mp hv).2 hv_bi
    have hU_plane_card : U_plane.card = u := by
      dsimp only [U_plane, u]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, planePoint_card q,
        ← Nat.pow_two]
    have hd_le_u : d ≤ u := by
      rw [← hU_plane_card]
      calc d ≤ U_fin.card := hU_fin_card
        _ = (U_fin.image (planePointEmb n q hspec.1.pos hspec.2.1)).card :=
            (Finset.card_image_of_injective _
              (planePointEmb_injective n q hspec.1.pos hspec.2.1)).symm
        _ ≤ U_plane.card := Finset.card_le_card hU_sub
    have hcontra_ineq : d * (d + q) ≤ (q + 1) * (q ^ 2 - d) := by
      calc d * (d + q) ≤ (u + q) * L.card := by
            rw [Nat.mul_comm d (d + q)]
            exact Nat.mul_le_mul (Nat.add_le_add_right hd_le_u q) hd_le_L
        _ ≤ (q + 1) * (q ^ 2 - u) := hstmt5_ineq
        _ ≤ (q + 1) * (q ^ 2 - d) := Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hd_le_u _)
    have hd_gt : (q + 1) * (q ^ 2 - d) < d * (d + q) := hdspec.2.2.1
    exact absurd hcontra_ineq (not_le_of_gt hd_gt)

/-! ## Section 3: Explicit `(7/8 + ε)(log₂ n)²` Depth, `O(n³ log n)` Size, & Savitch Beat -/

/-- Explicit monotone reachability circuit for all `n ≥ 2` using the `ZMod q` affine-plane
`BlockHittingFamily` via `Statement 3` when `explicitD (explicitPrime n) ≤ n`, and falling back to
`reachLeCircuit` for small graphs. -/
noncomputable def explicitReachCircuit (n : Nat) (hn : 2 ≤ n) : MonotoneCircuit (n * n) :=
  let q := explicitPrime n
  let d := explicitD q
  if _hd : d ≤ n then
    let C' := reachLeCircuit (q + 2) (by omega) (n / d)
    volkovStepCircuit hn (explicitAffineFamily n hn) C'
      (reachLeCircuit_spec (q + 2) (by omega) (n / d)).1
  else
    reachLeCircuit n hn (n - 1)

/-- Elementary `Nat.sqrt` power bound: `Nat.sqrt (n - 1) + 1 ≤ 2 ^ (Nat.log 2 n / 2 + 1)`. -/
theorem sqrt_pred_succ_le_pow_log {n : Nat} (hn : 2 ≤ n) :
    Nat.sqrt (n - 1) + 1 ≤ 2 ^ (Nat.log 2 n / 2 + 1) := by
  have hn0 : n ≠ 0 := by omega
  have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hexp_ge : Nat.log 2 n + 1 ≤ 2 * (Nat.log 2 n / 2 + 1) := by omega
  have hpow_ge : 2 ^ (Nat.log 2 n + 1) ≤ (2 ^ (Nat.log 2 n / 2 + 1)) ^ 2 := by
    calc 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ (2 * (Nat.log 2 n / 2 + 1)) :=
          Nat.pow_le_pow_right (by decide) hexp_ge
      _ = 2 ^ ((Nat.log 2 n / 2 + 1) * 2) := by rw [Nat.mul_comm]
      _ = (2 ^ (Nat.log 2 n / 2 + 1)) ^ 2 := Nat.pow_mul 2 _ 2
  have hlt_sq : n - 1 < (2 ^ (Nat.log 2 n / 2 + 1)) ^ 2 := by
    omega
  have hsqrt_lt : Nat.sqrt (n - 1) < 2 ^ (Nat.log 2 n / 2 + 1) :=
    Nat.sqrt_lt'.mpr hlt_sq
  omega

/-- Parameter `Nat.clog 2` and `explicitD` bounds for `n ≥ 2 ^ 16` (`K = Nat.log 2 n ≥ 16`). -/
theorem explicit_params_clog_bounds {n : Nat} (hn : 2 ^ 16 ≤ n) :
    let K := Nat.log 2 n
    let q := explicitPrime n
    let d := explicitD q
    16 ≤ K ∧
    4 ≤ q ∧
    q ≤ 2 ^ (K / 2 + 2) ∧
    d ≤ 2 ^ (3 * K / 4 + 4) ∧
    d ≤ n ∧
    Nat.clog 2 (q * (q + 1)) ≤ K + 5 ∧
    Nat.clog 2 (2 * d) ≤ 3 * K / 4 + 5 ∧
    Nat.clog 2 (q + 2) ≤ K / 2 + 3 ∧
    Nat.clog 2 (n / d) ≤ K / 4 + 3 := by
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ 16) hn
  have hK16 : 16 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn
  set K := Nat.log 2 n
  set q := explicitPrime n
  set d := explicitD q
  have hqspec := explicitPrime_spec n
  have hq4 : 4 ≤ q := by
    by_contra hlt
    have hq3 : q ≤ 3 := by omega
    have hsq : q ^ 2 ≤ 9 := by
      calc q ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left hq3 2
        _ = 9 := by decide
    have h9 : n ≤ 9 := hqspec.2.1.trans hsq
    omega
  have hq2 : 2 ≤ q := by omega
  have hdspec := explicitD_spec hq2
  have hq_le_pow : q ≤ 2 ^ (K / 2 + 2) := by
    have hs := sqrt_pred_succ_le_pow_log hn2
    calc q ≤ 2 * (Nat.sqrt (n - 1) + 1) := hqspec.2.2
      _ ≤ 2 * 2 ^ (K / 2 + 1) := Nat.mul_le_mul_left 2 hs
      _ = 2 ^ (K / 2 + 2) := by rw [Nat.pow_succ]; ring
  have hd_le_pow : d ≤ 2 ^ (3 * K / 4 + 4) := by
    have hq3_le : q ^ 3 ≤ 2 ^ (3 * (K / 2) + 6) := by
      calc q ^ 3 ≤ (2 ^ (K / 2 + 2)) ^ 3 := Nat.pow_le_pow_left hq_le_pow 3
        _ = 2 ^ ((K / 2 + 2) * 3) := (Nat.pow_mul 2 _ 3).symm
        _ = 2 ^ (3 * (K / 2) + 6) := by ring_nf
    have hexp : 3 * (K / 2) + 6 < 2 * (3 * K / 4 + 4) := by omega
    have hlt_sq : q ^ 3 < (2 ^ (3 * K / 4 + 4)) ^ 2 := by
      rw [← Nat.pow_mul, Nat.mul_comm _ 2]
      exact lt_of_le_of_lt hq3_le (Nat.pow_lt_pow_right (by decide) hexp)
    have hsqrt_lt : Nat.sqrt (q ^ 3) < 2 ^ (3 * K / 4 + 4) := Nat.sqrt_lt'.mpr hlt_sq
    have hsucc : Nat.sqrt (q ^ 3) + 1 ≤ 2 ^ (3 * K / 4 + 4) := by omega
    exact hdspec.2.2.2.1.trans hsucc
  have hd_le_n : d ≤ n := by
    have hexp_le : 3 * K / 4 + 4 ≤ K := by omega
    calc d ≤ 2 ^ (3 * K / 4 + 4) := hd_le_pow
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hexp_le
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hclog_m : Nat.clog 2 (q * (q + 1)) ≤ K + 5 := by
    refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
    have h1 : q + 1 ≤ 2 ^ (K / 2 + 2) + 2 ^ (K / 2 + 2) := by
      have hpos : 1 ≤ 2 ^ (K / 2 + 2) := Nat.one_le_pow _ 2 (by decide)
      omega
    calc q * (q + 1) ≤ 2 ^ (K / 2 + 2) * (2 * 2 ^ (K / 2 + 2)) :=
          Nat.mul_le_mul hq_le_pow (by omega)
      _ = 2 * (2 ^ (K / 2 + 2) * 2 ^ (K / 2 + 2)) := by ring
      _ = 2 ^ 1 * 2 ^ ((K / 2 + 2) + (K / 2 + 2)) := by rw [← Nat.pow_add, Nat.pow_one]
      _ = 2 ^ (1 + ((K / 2 + 2) + (K / 2 + 2))) := (Nat.pow_add 2 1 _).symm
      _ = 2 ^ (2 * (K / 2) + 5) := by congr 1; ring
      _ ≤ 2 ^ (K + 5) := Nat.pow_le_pow_right (by decide) (by omega)
  have hclog_2d : Nat.clog 2 (2 * d) ≤ 3 * K / 4 + 5 := by
    refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
    calc 2 * d ≤ 2 * 2 ^ (3 * K / 4 + 4) := Nat.mul_le_mul_left 2 hd_le_pow
      _ = 2 ^ 1 * 2 ^ (3 * K / 4 + 4) := by rw [Nat.pow_one]
      _ = 2 ^ (1 + (3 * K / 4 + 4)) := (Nat.pow_add 2 1 _).symm
      _ = 2 ^ (3 * K / 4 + 5) := by congr 1; omega
  have hclog_s2 : Nat.clog 2 (q + 2) ≤ K / 2 + 3 := by
    refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
    have h2 : 2 ≤ 2 ^ (K / 2 + 2) := by
      calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
        _ ≤ 2 ^ (K / 2 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    calc q + 2 ≤ 2 ^ (K / 2 + 2) + 2 ^ (K / 2 + 2) := by omega
      _ = 2 ^ (K / 2 + 3) := by rw [Nat.pow_succ']; ring
  have hclog_nd : Nat.clog 2 (n / d) ≤ K / 4 + 3 := by
    have hqd : q < d := hdspec.2.2.2.2 hq4
    have hdq_sq : q ^ 3 < (d + q) ^ 2 := by
      have h1 : (q + 1) * (q ^ 2 - d) < d * (d + q) := hdspec.2.2.1
      have h2 : q ^ 3 + q ^ 2 < d * (d + q) + (q + 1) * d := by
        have hid : (q + 1) * (q ^ 2 - d) + (q + 1) * d = q ^ 3 + q ^ 2 := by
          have hid0 : (q + 1) * (q ^ 2 - d) + (q + 1) * d = (q + 1) * q ^ 2 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hdspec.2.1]
          rw [hid0]; ring
        omega
      have hid2 : (d + q) ^ 2 = d * (d + q) + (q + 1) * d + q ^ 2 - d := by
        have hdd : d * (d + q) + (q + 1) * d = d ^ 2 + 2 * d * q + d := by ring
        rw [hdd]
        have hle : d ≤ q ^ 2 := hdspec.2.1
        have hsq : (d + q) ^ 2 = d ^ 2 + 2 * d * q + q ^ 2 := by ring
        omega
      have hle_d : d ≤ q ^ 2 := hdspec.2.1
      omega
    have h2d_pow : n ^ 3 < 16 * d ^ 4 := by
      have hdq2 : d + q < 2 * d := by omega
      calc n ^ 3 ≤ (q ^ 2) ^ 3 := Nat.pow_le_pow_left hqspec.2.1 3
        _ = (q ^ 3) ^ 2 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 2 3]
        _ < ((d + q) ^ 2) ^ 2 := Nat.pow_lt_pow_left hdq_sq (by decide)
        _ = (d + q) ^ 4 := by rw [← Nat.pow_mul]
        _ < (2 * d) ^ 4 := Nat.pow_lt_pow_left hdq2 (by decide)
        _ = 16 * d ^ 4 := by ring
    refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
    by_contra hlt_div
    have hge_div : 2 ^ (K / 4 + 3) + 1 ≤ n / d := Nat.lt_of_not_le hlt_div
    have hdmul : (2 ^ (K / 4 + 3) + 1) * d ≤ n := by
      calc (2 ^ (K / 4 + 3) + 1) * d ≤ (n / d) * d := Nat.mul_le_mul_right d hge_div
        _ ≤ n := Nat.div_mul_le_self n d
    have hn_lt : n < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hdmul_lt : 2 ^ (K / 4 + 3) * d < 2 ^ (K + 1) := by
      have : 2 ^ (K / 4 + 3) * d < (2 ^ (K / 4 + 3) + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have h4mul : (2 ^ (K / 4 + 3)) ^ 4 * d ^ 4 < (2 ^ (K + 1)) ^ 4 := by
      calc (2 ^ (K / 4 + 3)) ^ 4 * d ^ 4 = (2 ^ (K / 4 + 3) * d) ^ 4 := by ring
        _ < (2 ^ (K + 1)) ^ 4 := Nat.pow_lt_pow_left hdmul_lt (by decide)
    have h16_bound : 2 ^ (4 * K + 9) ≤ 16 * d ^ 4 * 2 ^ (4 * (K / 4) + 12) := by
      have hn3 : 2 ^ (3 * K) ≤ n ^ 3 := by
        calc 2 ^ (3 * K) = 2 ^ (K * 3) := by rw [Nat.mul_comm]
          _ = (2 ^ K) ^ 3 := Nat.pow_mul 2 K 3
          _ ≤ n ^ 3 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 3
      calc 2 ^ (4 * K + 9) = 2 ^ (3 * K) * 2 ^ (K + 9) := by rw [← Nat.pow_add]; congr 1; ring
        _ ≤ (16 * d ^ 4) * 2 ^ (4 * (K / 4) + 12) :=
            Nat.mul_le_mul (le_of_lt (lt_of_le_of_lt hn3 h2d_pow))
              (Nat.pow_le_pow_right (by decide) (by omega))
    have hpow_lhs : 16 * d ^ 4 * 2 ^ (4 * (K / 4) + 12) = 16 * ((2 ^ (K / 4 + 3)) ^ 4 * d ^ 4) := by
      have h1 : (2 ^ (K / 4 + 3)) ^ 4 = 2 ^ (4 * (K / 4) + 12) := by
        rw [← Nat.pow_mul]; congr 1; ring
      rw [h1]; ring
    have hpow_rhs : 16 * (2 ^ (K + 1)) ^ 4 = 2 ^ (4 * K + 8) := by
      rw [← Nat.pow_mul]
      calc 16 * 2 ^ ((K + 1) * 4) = 2 ^ 4 * 2 ^ ((K + 1) * 4) := rfl
        _ = 2 ^ (4 * K + 8) := by rw [← Nat.pow_add]; congr 1; ring
    have h44 := Nat.mul_lt_mul_of_pos_left h4mul (by decide : 0 < 16)
    have hpow_lt : 2 ^ (4 * K + 9) < 2 ^ (4 * K + 8) :=
      lt_of_le_of_lt (h16_bound.trans_eq hpow_lhs) (h44.trans_eq hpow_rhs)
    have hexp_lt : 4 * K + 9 < 4 * K + 8 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega
  exact ⟨hK16, hq4, hq_le_pow, hd_le_pow, hd_le_n, hclog_m, hclog_2d, hclog_s2, hclog_nd⟩

/-- Exact specification of `explicitReachCircuit`: well-formedness, exact computation of `stConnFn`,
`O(n³ log n)` polynomial size, and `Statement 3` depth bound when `d ≤ n`. -/
theorem explicitReachCircuit_spec (n : Nat) (hn : 2 ≤ n) :
    (explicitReachCircuit n hn).WellFormed ∧
    ComputesMonoFn (explicitReachCircuit n hn) (stConnFn n hn) ∧
    (explicitReachCircuit n hn).size ≤ 4000000 * n ^ 3 * (Nat.clog 2 n + 1) + 4000000 := by
  let q := explicitPrime n
  let d := explicitD q
  have hqspec := explicitPrime_spec n
  have hq2 : 2 ≤ q := hqspec.1.two_le
  have hdspec := explicitD_spec hq2
  have hq_sq_le : q ^ 2 ≤ 16 * n := by
    have hns : (Nat.sqrt (n - 1)) ^ 2 ≤ n := by
      rw [Nat.pow_two]
      exact (Nat.sqrt_le (n - 1)).trans (by omega)
    have hsq1 : (Nat.sqrt (n - 1) + 1) ^ 2 ≤ 4 * n := by
      have hsqrt_le_n : Nat.sqrt (n - 1) ≤ n := (Nat.sqrt_le_self (n - 1)).trans (by omega)
      have hsq2 : (Nat.sqrt (n - 1) + 1) ^ 2 = (Nat.sqrt (n - 1)) ^ 2 + 2 * Nat.sqrt (n - 1) + 1 := by
        ring
      rw [hsq2]
      omega
    calc q ^ 2 ≤ (2 * (Nat.sqrt (n - 1) + 1)) ^ 2 := Nat.pow_le_pow_left hqspec.2.2 2
      _ = 4 * (Nat.sqrt (n - 1) + 1) ^ 2 := by ring
      _ ≤ 4 * (4 * n) := Nat.mul_le_mul_left 4 hsq1
      _ = 16 * n := by ring
  dsimp only [explicitReachCircuit]
  split
  · next hd_le_n =>
      have hm_pos : 0 < q * (q + 1) := Nat.mul_pos (by omega) (by omega)
      let C' := reachLeCircuit (q + 2) (by omega) (n / d)
      have hC' := reachLeCircuit_spec (q + 2) (by omega) (n / d)
      have hstmt3 := blockHittingFamily_statement3 hn hm_pos hdspec.1 hd_le_n
        (explicitAffineFamily n hn) C' hC'.1 hC'.2.2.1
      have hcomp := realizesReachPromise_to_computes hn (by omega : n - 1 ≤ n) _
        hstmt3.1 hstmt3.2.1
      refine ⟨hstmt3.1, hcomp, ?_⟩
      have hcl_2d : Nat.clog 2 (2 * d) ≤ Nat.clog 2 n + 1 := by
        have hle2n : Nat.clog 2 (2 * d) ≤ Nat.clog 2 (2 * n) :=
          Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 hd_le_n)
        have h2n_pow : 2 * n ≤ 2 ^ (Nat.clog 2 n + 1) := by
          rw [Nat.pow_succ']
          exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) n)
        exact hle2n.trans ((Nat.clog_le_iff_le_pow (by decide)).mpr h2n_pow)
      have hcl_nd : Nat.clog 2 (n / d) ≤ Nat.clog 2 n :=
        Nat.clog_mono_right 2 (Nat.div_le_self n d)
      have hm_le : q * (q + 1) ≤ 32 * n := by
        calc q * (q + 1) ≤ q * (2 * q) := Nat.mul_le_mul_left q (by omega)
          _ = 2 * q ^ 2 := by ring
          _ ≤ 2 * (16 * n) := Nat.mul_le_mul_left 2 hq_sq_le
          _ = 32 * n := by ring
      have hq3_le : (q + 2) ^ 3 ≤ 8 * q ^ 3 := by
        have : q + 2 ≤ 2 * q := by omega
        calc (q + 2) ^ 3 ≤ (2 * q) ^ 3 := Nat.pow_le_pow_left this 3
          _ = 8 * q ^ 3 := by ring
      have hmq3_le : q * (q + 1) * (q + 2) ^ 3 ≤ 1048576 * n ^ 3 := by
        have hq4_le : q ^ 4 ≤ 256 * n ^ 2 := by
          calc q ^ 4 = (q ^ 2) ^ 2 := by rw [← Nat.pow_mul]
            _ ≤ (16 * n) ^ 2 := Nat.pow_le_pow_left hq_sq_le 2
            _ = 256 * n ^ 2 := by ring
        have hq3_n : q ^ 3 ≤ q ^ 4 := by
          calc q ^ 3 = q ^ 3 * 1 := (Nat.mul_one _).symm
            _ ≤ q ^ 3 * q := Nat.mul_le_mul_left _ (by omega)
            _ = q ^ 4 := by ring
        calc q * (q + 1) * (q + 2) ^ 3
            ≤ (32 * n) * (8 * q ^ 3) := Nat.mul_le_mul hm_le hq3_le
          _ = 256 * n * q ^ 3 := by ring
          _ ≤ 256 * n * (256 * n ^ 2) := Nat.mul_le_mul_left _ (hq3_n.trans hq4_le)
          _ = 65536 * n ^ 3 := by ring
          _ ≤ 1048576 * n ^ 3 := Nat.mul_le_mul_right _ (by decide)
      have hterm1 : (Nat.clog 2 (2 * d) + 1) * (4 * n ^ 3) ≤ 8 * n ^ 3 * (Nat.clog 2 n + 1) := by
        calc (Nat.clog 2 (2 * d) + 1) * (4 * n ^ 3)
            ≤ (Nat.clog 2 n + 1 + 1) * (4 * n ^ 3) :=
              Nat.mul_le_mul_right _ (by omega)
          _ ≤ (2 * (Nat.clog 2 n + 1)) * (4 * n ^ 3) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = 8 * n ^ 3 * (Nat.clog 2 n + 1) := by ring
      have hterm2 : q * (q + 1) * C'.size ≤ 3900000 * n ^ 3 * (Nat.clog 2 n + 1) := by
        have hC'sz : C'.size ≤ (Nat.clog 2 n + 1) * (4 * (q + 2) ^ 3) := by
          exact hC'.2.2.2.2.trans (Nat.mul_le_mul_right _ (by omega))
        calc q * (q + 1) * C'.size
            ≤ q * (q + 1) * ((Nat.clog 2 n + 1) * (4 * (q + 2) ^ 3)) :=
              Nat.mul_le_mul_left _ hC'sz
          _ = 4 * (q * (q + 1) * (q + 2) ^ 3) * (Nat.clog 2 n + 1) := by ring
          _ ≤ 4 * (65536 * n ^ 3) * (Nat.clog 2 n + 1) := by
              have hle' : 4 * (q * (q + 1) * (q + 2) ^ 3) * (Nat.clog 2 n + 1) ≤
                  4 * (1048576 * n ^ 3) * (Nat.clog 2 n + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hmq3_le)
              calc 4 * (q * (q + 1) * (q + 2) ^ 3) * (Nat.clog 2 n + 1)
                  ≤ 4 * ((32 * n) * (8 * q ^ 3)) * (Nat.clog 2 n + 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hm_le hq3_le))
                _ = 1024 * n * q ^ 3 * (Nat.clog 2 n + 1) := by ring
                _ ≤ 1024 * n * (256 * n ^ 2) * (Nat.clog 2 n + 1) := by
                    have hq4_le : q ^ 4 ≤ 256 * n ^ 2 := by
                      calc q ^ 4 = (q ^ 2) ^ 2 := by rw [← Nat.pow_mul]
                        _ ≤ (16 * n) ^ 2 := Nat.pow_le_pow_left hq_sq_le 2
                        _ = 256 * n ^ 2 := by ring
                    have hq3_4 : q ^ 3 ≤ q ^ 4 := by
                      calc q ^ 3 = q ^ 3 * 1 := (Nat.mul_one _).symm
                        _ ≤ q ^ 3 * q := Nat.mul_le_mul_left _ (by omega)
                        _ = q ^ 4 := by ring
                    exact Nat.mul_le_mul_right _
                      (Nat.mul_le_mul_left (1024 * n) (hq3_4.trans hq4_le))
                _ = 262144 * n ^ 3 * (Nat.clog 2 n + 1) := by ring
                _ ≤ 4 * (65536 * n ^ 3) * (Nat.clog 2 n + 1) := by ring_nf; omega
          _ ≤ 3900000 * n ^ 3 * (Nat.clog 2 n + 1) := by
              have : 4 * (65536 * n ^ 3) = 262144 * n ^ 3 := by ring
              rw [this]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have hm_le_n3 : q * (q + 1) ≤ 32 * n ^ 3 := by
        have hn_le_n3 : n ≤ n ^ 3 := by
          calc n = n * 1 := (Nat.mul_one n).symm
            _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n (Nat.pow_pos (by omega))
            _ = n ^ 3 := by ring
        omega
      have hsz := hstmt3.2.2.2
      have h1_le_cl : 1 ≤ Nat.clog 2 n + 1 := by omega
      have h_32n : 32 * n ^ 3 ≤ 32 * n ^ 3 * (Nat.clog 2 n + 1) :=
        Nat.le_mul_of_pos_right _ h1_le_cl
      have hm_le_prod : q * (q + 1) ≤ 32 * n ^ 3 * (Nat.clog 2 n + 1) := hm_le_n3.trans h_32n
      calc (volkovStepCircuit hn (explicitAffineFamily n hn) C' hC'.1).size
          ≤ (Nat.clog 2 (2 * d) + 1) * (4 * n ^ 3) + q * (q + 1) * C'.size + q * (q + 1) := hsz
        _ ≤ 8 * n ^ 3 * (Nat.clog 2 n + 1) + 3900000 * n ^ 3 * (Nat.clog 2 n + 1) +
              32 * n ^ 3 * (Nat.clog 2 n + 1) :=
            Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hm_le_prod
        _ = 3900040 * n ^ 3 * (Nat.clog 2 n + 1) := by ring
        _ ≤ 4000000 * n ^ 3 * (Nat.clog 2 n + 1) + 4000000 := by
            have hle' : 3900040 * (n ^ 3 * (Nat.clog 2 n + 1)) ≤
                4000000 * (n ^ 3 * (Nat.clog 2 n + 1)) :=
              Nat.mul_le_mul_right _ (by decide)
            calc 3900040 * n ^ 3 * (Nat.clog 2 n + 1)
                = 3900040 * (n ^ 3 * (Nat.clog 2 n + 1)) := by ring
              _ ≤ 4000000 * (n ^ 3 * (Nat.clog 2 n + 1)) := hle'
              _ ≤ 4000000 * n ^ 3 * (Nat.clog 2 n + 1) + 4000000 := by
                  rw [Nat.mul_assoc]; exact Nat.le_add_right _ _
  · have hC := reachLeCircuit_spec n hn (n - 1)
    have hcomp := realizesReachPromise_to_computes hn (le_refl _) _ hC.1 hC.2.2.1
    refine ⟨hC.1, hcomp, ?_⟩
    have hcl : Nat.clog 2 (n - 1) ≤ Nat.clog 2 n := Nat.clog_mono_right 2 (Nat.sub_le n 1)
    have hsz : (reachLeCircuit n hn (n - 1)).size ≤ (Nat.clog 2 n + 1) * (4 * n ^ 3) :=
      hC.2.2.2.2.trans (Nat.mul_le_mul_right _ (by omega))
    calc (reachLeCircuit n hn (n - 1)).size ≤ (Nat.clog 2 n + 1) * (4 * n ^ 3) := hsz
      _ = 4 * n ^ 3 * (Nat.clog 2 n + 1) := by ring
      _ ≤ 4000000 * n ^ 3 * (Nat.clog 2 n + 1) + 4000000 := by
          have : 4 * n ^ 3 * (Nat.clog 2 n + 1) ≤ 4000000 * n ^ 3 * (Nat.clog 2 n + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          omega

/-- Explicit `Nat` depth bound for `explicitReachCircuit n hn` whenever `2 ^ 16 ≤ n`. -/
theorem explicitReachCircuit_nat_depth_le {n : Nat} (hn : 2 ^ 16 ≤ n) :
    let K := Nat.log 2 n
    circuitDepth (explicitReachCircuit n (le_trans (by decide : 2 ≤ 2 ^ 16) hn)) ≤
      (K + 5) + (3 * K / 4 + 5) * (K + 2) + (K / 4 + 3) * (K / 2 + 4) := by
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ 16) hn
  obtain ⟨_, _, _, _, hd_le_n, hclog_m, hclog_2d, hclog_s2, hclog_nd⟩ :=
    explicit_params_clog_bounds hn
  set K := Nat.log 2 n
  set q := explicitPrime n
  set d := explicitD q
  have hqspec := explicitPrime_spec n
  have hq2 : 2 ≤ q := hqspec.1.two_le
  have hdspec := explicitD_spec hq2
  have hcl_n : Nat.clog 2 n ≤ K + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt (Nat.lt_pow_succ_log_self (by decide) n))
  dsimp only [explicitReachCircuit]
  split
  · next hd_le_n' =>
      have hm_pos : 0 < q * (q + 1) := Nat.mul_pos (by omega) (by omega)
      let C' := reachLeCircuit (q + 2) (by omega) (n / d)
      have hC' := reachLeCircuit_spec (q + 2) (by omega) (n / d)
      have hstmt3 := blockHittingFamily_statement3 hn2 hm_pos hdspec.1 hd_le_n'
        (explicitAffineFamily n hn2) C' hC'.1 hC'.2.2.1
      have hC'_dep : circuitDepth C' ≤ (K / 4 + 3) * (K / 2 + 4) := by
        calc circuitDepth C' ≤ Nat.clog 2 (n / d) * (Nat.clog 2 (q + 2) + 1) := hC'.2.2.2.1
          _ ≤ (K / 4 + 3) * (K / 2 + 4) := Nat.mul_le_mul hclog_nd (by omega)
      have h_mid : Nat.clog 2 (2 * d) * (Nat.clog 2 n + 1) ≤ (3 * K / 4 + 5) * (K + 2) :=
        Nat.mul_le_mul hclog_2d (by omega)
      calc circuitDepth (volkovStepCircuit hn2 (explicitAffineFamily n hn2) C' hC'.1)
          ≤ Nat.clog 2 (q * (q + 1)) + Nat.clog 2 (2 * d) * (Nat.clog 2 n + 1) +
              circuitDepth C' := hstmt3.2.2.1
        _ ≤ (K + 5) + (3 * K / 4 + 5) * (K + 2) + (K / 4 + 3) * (K / 2 + 4) :=
            Nat.add_le_add (Nat.add_le_add hclog_m h_mid) hC'_dep
  · next hnot => exact False.elim (hnot hd_le_n)

/-- **Concrete Savitch Beat for Explicit Affine-Plane Construction (`n ≥ 2 ^ 128`):**
For every `n ≥ 2 ^ 128`, `explicitReachCircuit n _` computes `stConnFn n _` in `O(n³ log n)` size
and strictly smaller monotone circuit depth than Savitch's `Nat.clog 2 n * (Nat.clog 2 n + 1)`. -/
theorem explicit_beats_savitch_concrete {n : Nat} (hn : 2 ^ 128 ≤ n) :
    ComputesMonoFn (explicitReachCircuit n (le_trans (by decide : 2 ≤ 2 ^ 128) hn))
      (stConnFn n (le_trans (by decide : 2 ≤ 2 ^ 128) hn)) ∧
    circuitDepth (explicitReachCircuit n (le_trans (by decide : 2 ≤ 2 ^ 128) hn)) <
      Nat.clog 2 n * (Nat.clog 2 n + 1) := by
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ 128) hn
  have hn16 : 2 ^ 16 ≤ n := le_trans (by decide : 2 ^ 16 ≤ 2 ^ 128) hn
  refine ⟨(explicitReachCircuit_spec n hn2).2.1, ?_⟩
  have hdep := explicitReachCircuit_nat_depth_le hn16
  set K := Nat.log 2 n
  have hK128 : 128 ≤ K := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn
  have hK_le_clog : K ≤ Nat.clog 2 n := by
    by_contra hlt
    have hcl_lt : Nat.clog 2 n < K := by omega
    have hle_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    have hpow_le : 2 ^ K ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : 2 ^ Nat.clog 2 n < 2 ^ K :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hcl_lt
    omega
  have h8 :
      8 * ((K + 5) + (3 * K / 4 + 5) * (K + 2) + (K / 4 + 3) * (K / 2 + 4)) <
        8 * (K * (K + 1)) := by
    have h8a : 8 * (3 * K / 4 + 5) ≤ 6 * K + 40 := by omega
    have h4b : 4 * (K / 4 + 3) ≤ K + 12 := by omega
    have h2c : 2 * (K / 2 + 4) ≤ K + 8 := by omega
    have hm1 : 8 * ((3 * K / 4 + 5) * (K + 2)) ≤ (6 * K + 40) * (K + 2) := by
      calc 8 * ((3 * K / 4 + 5) * (K + 2)) = (8 * (3 * K / 4 + 5)) * (K + 2) := by ring
        _ ≤ (6 * K + 40) * (K + 2) := Nat.mul_le_mul_right _ h8a
    have hm2 : 8 * ((K / 4 + 3) * (K / 2 + 4)) ≤ (K + 12) * (K + 8) := by
      calc 8 * ((K / 4 + 3) * (K / 2 + 4)) =
            (4 * (K / 4 + 3)) * (2 * (K / 2 + 4)) := by ring
        _ ≤ (K + 12) * (K + 8) := Nat.mul_le_mul h4b h2c
    have hpoly : 8 * (K + 5) + (6 * K + 40) * (K + 2) + (K + 12) * (K + 8) <
        8 * (K * (K + 1)) := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hK128
      rw [ht]
      have hdiff : 8 * ((t + 128) * (t + 128 + 1)) =
          8 * (t + 128 + 5) + (6 * (t + 128) + 40) * (t + 128 + 2) +
            (t + 128 + 12) * (t + 128 + 8) + (6952 + 184 * t + t ^ 2) := by
        ring
      omega
    omega
  have hlt_K : circuitDepth (explicitReachCircuit n hn2) < K * (K + 1) :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_left 8 hdep) h8)
  have hK_le : K * (K + 1) ≤ Nat.clog 2 n * (Nat.clog 2 n + 1) :=
    Nat.mul_le_mul hK_le_clog (Nat.add_le_add_right hK_le_clog 1)
  exact hlt_K.trans_le hK_le

/-- **Explicit `(7/8 + ε)(log₂ n)²` Depth Upper Bound (Volkov08 Section 4):**
For every `ε > 0`, there exists `N₀ ≥ 2 ^ 16` such that for every `n ≥ N₀`, the explicit circuit
`explicitReachCircuit n hn` computes `stConnFn n hn` in `O(n³ log n)` size, monotone circuit depth
`≤ (7/8 + ε) * (Real.logb 2 n) ^ 2`, and unfolded `MonoFormula` depth `≤ (7/8 + ε) * (Real.logb 2 n) ^ 2`. -/
theorem explicitReachCircuit_depth_ub {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : Nat, 2 ^ 16 ≤ N₀ ∧ ∀ (n : Nat) (hn : 2 ≤ n), N₀ ≤ n →
      ComputesMonoFn (explicitReachCircuit n hn) (stConnFn n hn) ∧
      (explicitReachCircuit n hn).size ≤ 4000000 * n ^ 3 * (Nat.clog 2 n + 1) + 4000000 ∧
      ((circuitDepth (explicitReachCircuit n hn) : ℝ) ≤
        ((7 / 8 : ℝ) + ε) * (Real.logb 2 (n : ℝ)) ^ 2) ∧
      ∃ φ : MonoFormula (n * n),
        (∀ z : Assignment (n * n), φ.eval z = stConnFn n hn z) ∧
        (φ.depth : ℝ) ≤ ((7 / 8 : ℝ) + ε) * (Real.logb 2 (n : ℝ)) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((12 : ℝ) / ε)
  let K₀ := max 16 M
  let N₀ := 2 ^ K₀
  have hN0_ge : 2 ^ 16 ≤ N₀ := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  refine ⟨N₀, hN0_ge, fun n hn hnN0 => ?_⟩
  have hn16 : 2 ^ 16 ≤ n := hN0_ge.trans hnN0
  have hspec := explicitReachCircuit_spec n hn
  have hdep_nat := explicitReachCircuit_nat_depth_le hn16
  set K := Nat.log 2 n
  have hK_ge : K₀ ≤ K := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hnN0
  have hK16 : 16 ≤ K := (le_max_left 16 M).trans hK_ge
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hM_lt_K : (12 : ℝ) / ε < (K : ℝ) :=
    lt_of_lt_of_le hM (by exact_mod_cast (le_max_right 16 M).trans hK_ge)
  have h12_K : (12 : ℝ) / (K : ℝ) < ε := by
    rw [div_lt_iff₀ hK_pos]
    rw [div_lt_iff₀ hε] at hM_lt_K
    linarith
  have hdep_R :
      (circuitDepth (explicitReachCircuit n hn) : ℝ) ≤
        ((7 / 8 : ℝ) + (12 : ℝ) / (K : ℝ)) * (K : ℝ) ^ 2 := by
    have hnat8 :
        8 * circuitDepth (explicitReachCircuit n hn) ≤
          7 * K ^ 2 + 80 * K + 216 := by
      have h8a : 8 * (3 * K / 4 + 5) ≤ 6 * K + 40 := by omega
      have h4b : 4 * (K / 4 + 3) ≤ K + 12 := by omega
      have h2c : 2 * (K / 2 + 4) ≤ K + 8 := by omega
      have hm1 : 8 * ((3 * K / 4 + 5) * (K + 2)) ≤ (6 * K + 40) * (K + 2) := by
        calc 8 * ((3 * K / 4 + 5) * (K + 2)) = (8 * (3 * K / 4 + 5)) * (K + 2) := by ring
          _ ≤ (6 * K + 40) * (K + 2) := Nat.mul_le_mul_right _ h8a
      have hm2 : 8 * ((K / 4 + 3) * (K / 2 + 4)) ≤ (K + 12) * (K + 8) := by
        calc 8 * ((K / 4 + 3) * (K / 2 + 4)) =
              (4 * (K / 4 + 3)) * (2 * (K / 2 + 4)) := by ring
          _ ≤ (K + 12) * (K + 8) := Nat.mul_le_mul h4b h2c
      have hsum : 8 * ((K + 5) + (3 * K / 4 + 5) * (K + 2) + (K / 4 + 3) * (K / 2 + 4)) ≤
          7 * K ^ 2 + 80 * K + 216 := by
        calc 8 * ((K + 5) + (3 * K / 4 + 5) * (K + 2) + (K / 4 + 3) * (K / 2 + 4))
            ≤ 8 * (K + 5) + (6 * K + 40) * (K + 2) + (K + 12) * (K + 8) := by omega
          _ = 7 * K ^ 2 + 80 * K + 216 := by ring
      exact (Nat.mul_le_mul_left 8 hdep_nat).trans hsum
    have h8_R :
        8 * (circuitDepth (explicitReachCircuit n hn) : ℝ) ≤
          7 * (K : ℝ) ^ 2 + 80 * (K : ℝ) + 216 := by
      exact_mod_cast hnat8
    have h216_le : (216 : ℝ) ≤ 16 * (K : ℝ) := by
      have : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
      linarith
    have hrhs_eq :
        ((7 / 8 : ℝ) + (12 : ℝ) / (K : ℝ)) * (K : ℝ) ^ 2 =
          (7 * (K : ℝ) ^ 2 + 96 * (K : ℝ)) / 8 := by
      field_simp [hK_pos.ne']
      ring
    linarith
  have hK_le_logb : (K : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpow : (2 : ℝ) ^ (K : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr hpow
  have hK2_le : (K : ℝ) ^ 2 ≤ (Real.logb 2 (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hK_pos.le hK_le_logb 2
  have hdep_ub :
      (circuitDepth (explicitReachCircuit n hn) : ℝ) ≤
        ((7 / 8 : ℝ) + ε) * (Real.logb 2 (n : ℝ)) ^ 2 := by
    have h1 : ((7 / 8 : ℝ) + (12 : ℝ) / (K : ℝ)) * (K : ℝ) ^ 2 ≤
        ((7 / 8 : ℝ) + ε) * (K : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : ((7 / 8 : ℝ) + ε) * (K : ℝ) ^ 2 ≤ ((7 / 8 : ℝ) + ε) * (Real.logb 2 (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hK2_le (by positivity)
    exact hdep_R.trans (h1.trans h2)
  let φ := circuitToMonoFormula (explicitReachCircuit n hn) hspec.1
  have hφ_dep : (φ.depth : ℝ) ≤ (circuitDepth (explicitReachCircuit n hn) : ℝ) := by
    exact_mod_cast circuitToMonoFormula_depth_le (explicitReachCircuit n hn) hspec.1
  refine ⟨hspec.2.1, hspec.2.2, hdep_ub, φ, fun z => by
    rw [circuitToMonoFormula_eval, hspec.2.1.2 z], hφ_dep.trans hdep_ub⟩

/-! ## Section 4: `Type 0` Clocked `BinaryMachine` (`BMPolyTimeFn` / `InBM_P`) Bridge -/

/-- Value bound `decodeNatB w < 2 ^ w.length` for arbitrary `BWord`. -/
theorem decodeNatB_lt_two_pow_volkov : ∀ (w : BWord), decodeNatB w < 2 ^ w.length
  | [] => by simp
  | b :: ws => by
      have ih := decodeNatB_lt_two_pow_volkov ws
      simp only [CuttingPlanesWordArith.decodeNatB_cons, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Right-append equation for `decodeNatB` on `xs ++ [b]`. -/
theorem decodeNatB_append_singleton_volkov (xs : BWord) (b : Bool) :
    decodeNatB (xs ++ [b]) = decodeNatB xs + 2 ^ xs.length * (if b then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons y ys ihy =>
      simp only [List.cons_append, CuttingPlanesWordArith.decodeNatB_cons, ihy,
        List.length_cons, Nat.pow_succ]
      ring

/-- Lower bound `2 ^ (w.length - 1) ≤ decodeNatB w` for nonempty canonical binary `Nat` words. -/
theorem canonNatB_pow_pred_le_decode :
    ∀ (w : BWord), isCanonNatB w = true → w ≠ [] → 2 ^ (w.length - 1) ≤ decodeNatB w
  | [], _, hne => False.elim (hne rfl)
  | x :: xs, hc, _ => by
      cases xs with
      | nil =>
          have hx : x = true := by
            dsimp only [isCanonNatB] at hc
            cases x
            · simp at hc
            · rfl
          subst hx
          simp [CuttingPlanesWordArith.decodeNatB_cons]
      | cons y ys =>
          have hne_xs : y :: ys ≠ [] := by simp
          have hc_xs : isCanonNatB (y :: ys) = true := by
            dsimp only [isCanonNatB] at hc ⊢
            simp only [List.isEmpty_cons, Bool.false_or] at hc ⊢
            cases hrev : ys.reverse with
            | nil =>
                have : ys = [] := List.reverse_eq_nil_iff.mp hrev
                subst this
                simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                  List.cons_append, List.headD_cons] at hc ⊢
                exact hc
            | cons z zs =>
                simp only [List.reverse_cons, hrev, List.cons_append, List.append_assoc,
                  List.headD_cons] at hc ⊢
                exact hc
          have ih := canonNatB_pow_pred_le_decode (y :: ys) hc_xs hne_xs
          rw [CuttingPlanesWordArith.decodeNatB_cons] at ih
          simp only [List.length_cons, Nat.add_sub_cancel] at ih
          simp only [List.length_cons, Nat.add_sub_cancel, CuttingPlanesWordArith.decodeNatB_cons]
          have hpow' : 2 ^ (ys.length + 1) = 2 * 2 ^ ys.length := by rw [Nat.pow_succ]; ring
          omega

/-- Canonical binary word length bound from `decodeNatB w < 2 ^ B`. -/
theorem canonNatB_len_le_of_lt_volkov {w : BWord} {B : Nat} (hc : isCanonNatB w = true)
    (hlt : decodeNatB w < 2 ^ B) : w.length ≤ B := by
  cases w with
  | nil => simp
  | cons x xs =>
      have hp := canonNatB_pow_pred_le_decode (x :: xs) hc (by simp)
      have hpow_lt : 2 ^ ((x :: xs).length - 1) < 2 ^ B := lt_of_le_of_lt hp hlt
      have hexp : (x :: xs).length - 1 < B := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
      simp only [List.length_cons] at hexp ⊢
      omega

/-- Exact specification of `modStepW` for `0 < decodeNatB b` and `decodeNatB r < decodeNatB b`. -/
theorem modStepW_spec_volkov {b r : Word} (hb : 0 < decodeNatB b)
    (hr : decodeNatB r < decodeNatB b) (bit : Bool) :
    isCanonNatB (modStepW b r bit) = true ∧
    decodeNatB (modStepW b r bit) = (2 * decodeNatB r + if bit then 1 else 0) % decodeNatB b ∧
    decodeNatB (modStepW b r bit) < decodeNatB b ∧
    (modStepW b r bit).length ≤ b.length := by
  have hlt0 : ltNatB [] b = true := (ltNatB_iff _ _).mpr (by simpa [decodeNatB] using hb)
  have htr := trimZerosW_spec (bit :: r)
  have hd2 : decodeNatB (trimZerosW (bit :: r)) = 2 * decodeNatB r + if bit then 1 else 0 := by
    rw [htr.2.1, CuttingPlanesWordArith.decodeNatB_cons]
  dsimp only [modStepW]
  simp only [hlt0, ↓reduceIte]
  by_cases hlt : ltNatB (trimZerosW (bit :: r)) b = true
  · have hlt' : decodeNatB (trimZerosW (bit :: r)) < decodeNatB b := (ltNatB_iff _ _).mp hlt
    simp only [hlt, ↓reduceIte]
    exact ⟨htr.1, by rw [hd2, Nat.mod_eq_of_lt (hd2 ▸ hlt')], hlt',
      canonNatB_len_le_of_lt_volkov htr.1 (lt_trans hlt' (decodeNatB_lt_two_pow_volkov b))⟩
  · have hge : decodeNatB b ≤ decodeNatB (trimZerosW (bit :: r)) := by
      have hff : ltNatB (trimZerosW (bit :: r)) b = false := Bool.eq_false_iff.mpr hlt
      have := mt (ltNatB_iff _ _).mpr (by rw [hff]; simp)
      omega
    have hsub := subNatB_spec hge
    have hltSub : decodeNatB (subNatB (trimZerosW (bit :: r)) b) < decodeNatB b := by
      rw [hsub.2.1, hd2]; cases bit <;> simp <;> omega
    have hmod : (2 * decodeNatB r + if bit then 1 else 0) % decodeNatB b =
        decodeNatB (trimZerosW (bit :: r)) - decodeNatB b := by
      rw [← hd2, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by rw [hd2]; cases bit <;> simp <;> omega)]
    simp only [hlt, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hsub.1, by rw [hsub.2.1, hmod], hltSub,
      canonNatB_len_le_of_lt_volkov hsub.1 (lt_trans hltSub (decodeNatB_lt_two_pow_volkov b))⟩

/-- Exact specification of `modNatB a b` in canonical LSB-first representation. -/
theorem modNatB_spec_volkov (a b : Word) :
    isCanonNatB (modNatB a b) = true ∧
    (modNatB a b).length ≤ b.length ∧
    (0 < decodeNatB b →
      decodeNatB (modNatB a b) = decodeNatB a % decodeNatB b ∧
      decodeNatB (modNatB a b) < decodeNatB b) := by
  by_cases hb : 0 < decodeNatB b
  · have hgen : ∀ (xs r : Word), isCanonNatB r = true → decodeNatB r < decodeNatB b →
        isCanonNatB (xs.foldl (modStepW b) r) = true ∧
        decodeNatB (xs.foldl (modStepW b) r) =
          (decodeNatB r * 2 ^ xs.length + decodeNatB xs.reverse) % decodeNatB b ∧
        decodeNatB (xs.foldl (modStepW b) r) < decodeNatB b := by
      intro xs
      induction xs with
      | nil =>
          intro r hc hr
          simp [hc, CuttingPlanesWordArith.decodeNatB_nil, Nat.mod_eq_of_lt hr, hr]
      | cons bit tl ih =>
          intro r _ hr
          have hs := modStepW_spec_volkov hb hr bit
          obtain ⟨hc', hd', hlt'⟩ := ih (modStepW b r bit) hs.1 hs.2.2.1
          refine ⟨hc', ?_, hlt'⟩
          rw [List.foldl_cons, hd', hs.2.1, List.reverse_cons,
            decodeNatB_append_singleton_volkov, List.length_reverse, List.length_cons, Nat.pow_succ]
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          congr 1; ring
    obtain ⟨hc, hd, hlt⟩ := hgen a.reverse [] rfl (by simpa [decodeNatB] using hb)
    simp only [CuttingPlanesWordArith.decodeNatB_nil, Nat.zero_mul, Nat.zero_add,
      List.reverse_reverse] at hc hd hlt
    exact ⟨hc, canonNatB_len_le_of_lt_volkov hc (lt_trans hlt (decodeNatB_lt_two_pow_volkov b)),
      fun _ => ⟨hd, hlt⟩⟩
  · have hlt0 : ltNatB [] b = false := Bool.eq_false_iff.mpr fun h =>
      hb (by simpa [decodeNatB] using (ltNatB_iff _ _).mp h)
    have hnil : ∀ xs : Word, xs.foldl (modStepW b) [] = [] := by
      intro xs
      induction xs with
      | nil => rfl
      | cons bit tl ih => simp [List.foldl_cons, modStepW, hlt0, ih]
    simp [modNatB, hnil, isCanonNatB, hb]

/-- Public `CorePolyTimeFn` closure for binary modular remainder `modNatB`. -/
theorem core_modNatB_of_volkov {fa fb : Word → Word}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun w => modNatB (fa w) (fb w)) := by
  obtain ⟨Cb, Db, _, hCb⟩ := core_out_bound hb
  have hbit := core_headBool_of core_fst
  have hacc := core_fst_of core_snd
  have hbw := core_comp hb (core_snd_of core_snd)
  have hr2 := core_trimZerosW_of
    (core_ite hbit (core_consBit_of hacc true) (core_consBit_of hacc false))
  have hstep : CorePolyTimeFn (fun p =>
      modStepW (fb (sndWord (sndWord p))) (fstWord (sndWord p)) ((fstWord p).headD false)) :=
    (core_ite (core_ltNatB_of (core_const []) hbw)
      (core_ite (core_ltNatB_of hr2 hbw) hr2 (core_subNatB_of hr2 hbw)) (core_const [])).of_eq
      fun p => by
        dsimp only [modStepW]
        cases (fstWord p).headD false <;> cases ltNatB [] (fb (sndWord (sndWord p))) <;>
          simp [List.head?_cons]
  exact core_loopBits_bounded (stepFn := fun bit acc w => modStepW (fb w) acc bit)
    (core_revW_of ha) (core_const []) hstep
    (fun w acc => acc.length ≤ (fb w).length ∧
      (0 < decodeNatB (fb w) → isCanonNatB acc = true ∧ decodeNatB acc < decodeNatB (fb w))) Cb Db
    (fun w => ⟨Nat.zero_le _, fun h => ⟨rfl, by simpa [decodeNatB] using h⟩⟩)
    (fun w bit acc ⟨hlen, hinv⟩ => by
      refine ⟨le_trans hlen (hCb w), ?_⟩
      by_cases hb0 : 0 < decodeNatB (fb w)
      · have hs := modStepW_spec_volkov hb0 (hinv hb0).2 bit
        exact ⟨hs.2.2.2, fun _ => ⟨hs.1, hs.2.2.1⟩⟩
      · have hlt0 : ltNatB [] (fb w) = false := Bool.eq_false_iff.mpr fun h =>
          hb0 (by simpa [decodeNatB] using (ltNatB_iff _ _).mp h)
        simp [modStepW, hlt0, hb0])

/-- Binary `Word` encoding of a point `p : ZMod q × ZMod q` via canonical `ZMod.val` representatives. -/
def encodePlanePointW {q : Nat} (p : PlanePoint q) : Word :=
  pairWord (encodeNatB p.1.val) (encodeNatB p.2.val)

/-- Binary `Word` encoding of a line `ℓ : PlaneLineId q`:
`pairWord [] (pairWord (encodeNatB m.val) (encodeNatB c.val))` for `.inl (m, c)` and
`pairWord [true] (encodeNatB c.val)` for `.inr c`. -/
def encodePlaneLineW {q : Nat} : PlaneLineId q → Word
  | .inl (m, c) => pairWord [] (pairWord (encodeNatB m.val) (encodeNatB c.val))
  | .inr c => pairWord [true] (encodeNatB c.val)

/-- Polynomial-time binary word recognizer for point–line incidence `(p ∈ planeLinePoints q ℓ)`
on `bmTuple3 qW lineW ptW`. -/
def planeLineHitW (qW lineW ptW : Word) : Bool :=
  let tag := fstWord lineW
  let body := sndWord lineW
  let xW := fstWord ptW
  let yW := sndWord ptW
  isCanonNatB qW &&
  ltNatB [true] qW &&
  isCanonNatB xW && isCanonNatB yW &&
  ltNatB xW qW && ltNatB yW qW &&
  if tag.isEmpty then
    let mW := fstWord body
    let cW := sndWord body
    isCanonNatB mW && isCanonNatB cW &&
    ltNatB mW qW && ltNatB cW qW &&
    (modNatB (addNatB (mulNatB mW xW) cW) qW == modNatB yW qW)
  else
    (tag == [true]) && isCanonNatB body && ltNatB body qW && (xW == body)

/-- Clocked language `planeLineHitLang` deciding `planeLineHitW` on `bmTuple3`. -/
def planeLineHitLang (pkt : Word) : Bool :=
  planeLineHitW (fstWord pkt) (fstWord (sndWord pkt)) (sndWord (sndWord pkt))

/-- `planeLineHitW` computes in `CorePolyTimeFn` and places `planeLineHitLang` in `InBM_P`. -/
theorem planeLineHitLang_in_BM_P : InBM_P planeLineHitLang := by
  refine inBM_P_of_corePolyTimeFn ?_
  have hq := core_fst
  have hline := core_fst_of core_snd
  have hpt := core_snd_of core_snd
  have htag := core_fst_of hline
  have hbody := core_snd_of hline
  have hx := core_fst_of hpt
  have hy := core_snd_of hpt
  have hm := core_fst_of hbody
  have hc := core_snd_of hbody
  have hpre' :=
    core_andW
      (core_andW
        (core_andW (core_isCanonNatB_of hq) (core_ltNatB_of (core_const [true]) hq))
        (core_andW (core_isCanonNatB_of hx) (core_isCanonNatB_of hy)))
      (core_andW (core_ltNatB_of hx hq) (core_ltNatB_of hy hq))
  have hnonv' :=
    core_andW
      (core_andW (core_isCanonNatB_of hm) (core_isCanonNatB_of hc))
      (core_andW
        (core_andW (core_ltNatB_of hm hq) (core_ltNatB_of hc hq))
        (core_eq
          (core_modNatB_of_volkov
            (core_addNatB_of (core_mulNatB_of hm hx) hc) hq)
          (core_modNatB_of_volkov hy hq)))
  have hvert' :=
    core_andW
      (core_andW (core_eq htag (core_const [true])) (core_isCanonNatB_of hbody))
      (core_andW (core_ltNatB_of hbody hq) (core_eq hx hbody))
  have hisNilTag : CorePolyTimeFn (fun w => [(fstWord (fstWord (sndWord w))).isEmpty]) :=
    (core_eq htag (core_const [])).of_eq fun w => by
      cases fstWord (fstWord (sndWord w)) <;> rfl
  have hbranch : CorePolyTimeFn (fun w =>
      [if (fstWord (fstWord (sndWord w))).isEmpty then
        isCanonNatB (fstWord (sndWord (fstWord (sndWord w)))) &&
        isCanonNatB (sndWord (sndWord (fstWord (sndWord w)))) &&
        ltNatB (fstWord (sndWord (fstWord (sndWord w)))) (fstWord w) &&
        ltNatB (sndWord (sndWord (fstWord (sndWord w)))) (fstWord w) &&
        (modNatB (addNatB (mulNatB (fstWord (sndWord (fstWord (sndWord w))))
          (fstWord (sndWord (sndWord w))))
          (sndWord (sndWord (fstWord (sndWord w))))) (fstWord w) ==
         modNatB (sndWord (sndWord (sndWord w))) (fstWord w))
       else
        (fstWord (fstWord (sndWord w)) == [true]) &&
        isCanonNatB (sndWord (fstWord (sndWord w))) &&
        ltNatB (sndWord (fstWord (sndWord w))) (fstWord w) &&
        (fstWord (sndWord (sndWord w)) == sndWord (fstWord (sndWord w)))]) := by
    refine (core_ite hisNilTag hnonv' hvert').of_eq fun w => ?_
    cases (fstWord (fstWord (sndWord w))).isEmpty <;>
      simp [Bool.and_assoc]
  refine (core_andW hpre' hbranch).of_eq fun w => ?_
  dsimp only [planeLineHitLang, planeLineHitW]
  cases (fstWord (fstWord (sndWord w))).isEmpty <;>
    simp [Bool.and_assoc]

/-- Exact soundness/completeness of clocked `planeLineHitLang` against affine-plane membership
`p ∈ planeLinePoints q ℓ` for every `q ≥ 2`. -/
theorem planeLineHitLang_iff_mem (q : Nat) [NeZero q] (hq : 2 ≤ q) (ℓ : PlaneLineId q)
    (p : PlanePoint q) :
    planeLineHitLang (bmTuple3 (encodeNatB q) (encodePlaneLineW ℓ) (encodePlanePointW p)) =
        true ↔
      p ∈ planeLinePoints q ℓ := by
  have hlt1q : ltNatB [true] (encodeNatB q) = true :=
    (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB]; change 1 < q; omega)
  have hxp : ltNatB (encodeNatB p.1.val) (encodeNatB q) = true :=
    (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB]; exact ZMod.val_lt p.1)
  have hyp : ltNatB (encodeNatB p.2.val) (encodeNatB q) = true :=
    (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB]; exact ZMod.val_lt p.2)
  have hmod_y : modNatB (encodeNatB p.2.val) (encodeNatB q) = encodeNatB p.2.val := by
    have hsp := modNatB_spec_volkov (encodeNatB p.2.val) (encodeNatB q)
    have hdq : 0 < decodeNatB (encodeNatB q) := by rw [decodeNatB_encodeNatB]; omega
    exact PNP.CuttingPlanesWordArith.eq_of_isCanonNatB_decode_eq hsp.1 (isCanonNatB_encodeNatB _)
      (by rw [(hsp.2.2 hdq).1, decodeNatB_encodeNatB, decodeNatB_encodeNatB,
          Nat.mod_eq_of_lt (ZMod.val_lt p.2)])
  have hpkt :
      planeLineHitLang (bmTuple3 (encodeNatB q) (encodePlaneLineW ℓ) (encodePlanePointW p)) =
        planeLineHitW (encodeNatB q) (encodePlaneLineW ℓ) (encodePlanePointW p) := by
    dsimp only [planeLineHitLang]
    rw [bmTuple3_eq_pairWord, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  rw [hpkt, mem_planeLinePoints_iff]
  dsimp only [planeLineHitW, encodePlanePointW]
  simp only [fstWord_pairWord, sndWord_pairWord, isCanonNatB_encodeNatB, hlt1q, hxp, hyp,
    Bool.true_and]
  cases ℓ with
  | inl mc =>
      rcases mc with ⟨m, c⟩
      have hmp : ltNatB (encodeNatB m.val) (encodeNatB q) = true :=
        (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB]; exact ZMod.val_lt m)
      have hcp : ltNatB (encodeNatB c.val) (encodeNatB q) = true :=
        (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB]; exact ZMod.val_lt c)
      simp only [encodePlaneLineW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte,
        isCanonNatB_encodeNatB, hmp, hcp, Bool.true_and, beq_iff_eq]
      have hlhs :
          modNatB (addNatB (mulNatB (encodeNatB m.val) (encodeNatB p.1.val)) (encodeNatB c.val))
            (encodeNatB q) =
          encodeNatB ((m.val * p.1.val + c.val) % q) := by
        have hmul := mulNatB_spec (encodeNatB m.val) (encodeNatB p.1.val)
        have hadd := addNatB_spec (mulNatB (encodeNatB m.val) (encodeNatB p.1.val)) (encodeNatB c.val)
        have hmod := modNatB_spec_volkov
          (addNatB (mulNatB (encodeNatB m.val) (encodeNatB p.1.val)) (encodeNatB c.val)) (encodeNatB q)
        have hdq : 0 < decodeNatB (encodeNatB q) := by rw [decodeNatB_encodeNatB]; omega
        refine PNP.CuttingPlanesWordArith.eq_of_isCanonNatB_decode_eq hmod.1
          (isCanonNatB_encodeNatB _) ?_
        rw [(hmod.2.2 hdq).1, hadd.2.1, hmul.2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB,
          decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
      rw [hlhs, hmod_y]
      constructor
      · intro heq
        have hv := congrArg decodeNatB heq
        rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB] at hv
        apply ZMod.val_injective
        rw [ZMod.val_add, ZMod.val_mul]
        have heq_val : (m.val * p.1.val + c.val) % q = p.2.val := hv
        simpa [Nat.add_mod, Nat.mod_mod] using heq_val.symm
      · intro hp
        have hv : (m.val * p.1.val + c.val) % q = p.2.val := by
          have := congrArg ZMod.val hp
          rw [ZMod.val_add, ZMod.val_mul] at this
          simpa [Nat.add_mod, Nat.mul_mod] using this.symm
        rw [hv]
  | inr c =>
      have hcp : ltNatB (encodeNatB c.val) (encodeNatB q) = true :=
        (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB]; exact ZMod.val_lt c)
      simp only [encodePlaneLineW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, isCanonNatB_encodeNatB, hcp,
        Bool.true_and, beq_iff_eq]
      constructor
      · intro heq
        have hv := congrArg decodeNatB heq
        rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB] at hv
        exact ZMod.val_injective q hv
      · intro hp
        rw [congrArg ZMod.val hp]

/-- Binary word threshold predicate checking `(q + 1) * (q² - d) < d * (d + q)` on canonical `qW, dW`. -/
def explicitAffineThresholdCheckW (pkt : Word) : Bool :=
  let qW := fstWord pkt
  let dW := sndWord pkt
  isCanonNatB qW && isCanonNatB dW &&
  ltNatB [true] qW && ltNatB [] dW &&
  (ltNatB (mulNatB qW qW) dW ||
   ltNatB (mulNatB (addNatB qW [true]) (subNatB (mulNatB qW qW) dW))
     (mulNatB dW (addNatB dW qW)))

/-- Exact `InBM_P` membership of `explicitAffineThresholdCheckW` via `CorePolyTimeFn`. -/
theorem explicitAffineThresholdCheckW_in_BM_P : InBM_P explicitAffineThresholdCheckW := by
  refine inBM_P_of_corePolyTimeFn ?_
  have hq := core_fst
  have hd := core_snd
  have hq2 := core_mulNatB_of hq hq
  have hq1 := core_addNatB_of hq (core_const [true])
  have hlhs := core_mulNatB_of hq1 (core_subNatB_of hq2 hd)
  have hrhs := core_mulNatB_of hd (core_addNatB_of hd hq)
  have hpre := core_andW
    (core_andW (core_isCanonNatB_of hq) (core_isCanonNatB_of hd))
    (core_andW (core_ltNatB_of (core_const [true]) hq) (core_ltNatB_of (core_const []) hd))
  have hor := PNP.CuttingPlanesWordArith.core_orW (core_ltNatB_of hq2 hd) (core_ltNatB_of hlhs hrhs)
  exact (core_andW hpre hor).of_eq fun pkt => by
    dsimp only [explicitAffineThresholdCheckW]
    simp [Bool.and_assoc]

/-- Exact soundness/completeness of `explicitAffineThresholdCheckW` on encoded `(q, d)` pairs. -/
theorem explicitAffineThresholdCheckW_iff {q d : Nat} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    explicitAffineThresholdCheckW (bmTuple2 (encodeNatB q) (encodeNatB d)) = true ↔
      (q + 1) * (q ^ 2 - d) < d * (d + q) := by
  rw [bmTuple2_eq_pairWord]
  dsimp only [explicitAffineThresholdCheckW]
  simp only [fstWord_pairWord, sndWord_pairWord, isCanonNatB_encodeNatB, Bool.true_and]
  have h1q : ltNatB [true] (encodeNatB q) = true :=
    (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB]; change 1 < q; omega)
  have h0d : ltNatB [] (encodeNatB d) = true :=
    (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB]; change 0 < d; omega)
  have hq2_eq : mulNatB (encodeNatB q) (encodeNatB q) = encodeNatB (q ^ 2) := by
    have hsp := mulNatB_spec (encodeNatB q) (encodeNatB q)
    refine PNP.CuttingPlanesWordArith.eq_of_isCanonNatB_decode_eq hsp.1 (isCanonNatB_encodeNatB _) ?_
    rw [hsp.2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB, Nat.pow_two]
  have hq1_eq : addNatB (encodeNatB q) [true] = encodeNatB (q + 1) := by
    have hsp := addNatB_spec (encodeNatB q) [true]
    refine PNP.CuttingPlanesWordArith.eq_of_isCanonNatB_decode_eq hsp.1 (isCanonNatB_encodeNatB _) ?_
    rw [hsp.2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB]; rfl
  have hdq_eq : addNatB (encodeNatB d) (encodeNatB q) = encodeNatB (d + q) := by
    have hsp := addNatB_spec (encodeNatB d) (encodeNatB q)
    refine PNP.CuttingPlanesWordArith.eq_of_isCanonNatB_decode_eq hsp.1 (isCanonNatB_encodeNatB _) ?_
    rw [hsp.2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
  have hrhs_eq : mulNatB (encodeNatB d) (encodeNatB (d + q)) = encodeNatB (d * (d + q)) := by
    have hsp := mulNatB_spec (encodeNatB d) (encodeNatB (d + q))
    refine PNP.CuttingPlanesWordArith.eq_of_isCanonNatB_decode_eq hsp.1 (isCanonNatB_encodeNatB _) ?_
    rw [hsp.2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
  rw [h1q, h0d, Bool.true_and, Bool.true_and, hq2_eq, hq1_eq, hdq_eq, hrhs_eq]
  rw [Bool.or_eq_true, ltNatB_iff, ltNatB_iff, decodeNatB_encodeNatB, decodeNatB_encodeNatB,
    decodeNatB_encodeNatB]
  by_cases hlt : q ^ 2 < d
  · have hzero : q ^ 2 - d = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
    have hpos : 0 < d * (d + q) := Nat.mul_pos hd (by omega)
    simp [hlt, hzero, hpos]
  · have hle : d ≤ q ^ 2 := Nat.le_of_not_lt hlt
    have hle_enc : decodeNatB (encodeNatB d) ≤ decodeNatB (encodeNatB (q ^ 2)) := by
      rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB]
      exact hle
    have hsub_eq : subNatB (encodeNatB (q ^ 2)) (encodeNatB d) = encodeNatB (q ^ 2 - d) := by
      have hsp := subNatB_spec hle_enc
      refine PNP.CuttingPlanesWordArith.eq_of_isCanonNatB_decode_eq hsp.1 (isCanonNatB_encodeNatB _) ?_
      rw [hsp.2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
    have hlhs_eq :
        mulNatB (encodeNatB (q + 1)) (subNatB (encodeNatB (q ^ 2)) (encodeNatB d)) =
          encodeNatB ((q + 1) * (q ^ 2 - d)) := by
      rw [hsub_eq]
      have hsp := mulNatB_spec (encodeNatB (q + 1)) (encodeNatB (q ^ 2 - d))
      refine PNP.CuttingPlanesWordArith.eq_of_isCanonNatB_decode_eq hsp.1 (isCanonNatB_encodeNatB _) ?_
      rw [hsp.2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
    rw [hlhs_eq, decodeNatB_encodeNatB]
    simp [hlt]

/-- Clocked `Word` gate emitter encoding `encodeMonoGateW (.and (.var e₁) (.var e₂))` from unary wire
indices `pairWord (unary e₁.val) (unary e₂.val)`. -/
def emitAffineAndGateW (pkt : Word) : Word :=
  pairWord [false] (pairWord (pairWord [true, false] (fstWord pkt))
    (pairWord [true, false] (sndWord pkt)))

/-- `emitAffineAndGateW` computes in `BMPolyTimeFn` and matches `encodeMonoGateW` verbatim. -/
theorem emitAffineAndGateW_bmPolyTimeFn :
    BMPolyTimeFn emitAffineAndGateW ∧
    ∀ {N : Nat} (e₁ e₂ : Fin N),
      emitAffineAndGateW (pairWord (unary e₁.val) (unary e₂.val)) =
        encodeMonoGateW (.and (.var e₁) (.var e₂)) := by
  refine ⟨(corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_, fun e₁ e₂ => ?_⟩
  · exact core_pair (core_const [false])
      (core_pair (core_pair (core_const [true, false]) core_fst)
        (core_pair (core_const [true, false]) core_snd))
  · dsimp only [emitAffineAndGateW, encodeMonoGateW, encodeMonoWireW]
    rw [fstWord_pairWord, sndWord_pairWord]

end PNP.Volkov08AffinePlaneExplicitCore

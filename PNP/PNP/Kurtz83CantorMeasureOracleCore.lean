/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kurtz (1983) Core: Concrete Clocked Oracle Machines, Cantor Measure, and ROH Foundations

This module builds the self-contained measure-theoretic and complexity-theoretic foundation for
formalizing Stuart A. Kurtz (1983), *"On the random oracle hypothesis"*, *Information and Control*
**57**(1):40–47 (April 1983, `doi:10.1016/s0019-9958(83)80023-0`).

## Contents

1. **Binary Words, Oracle Operations, and Finite Perturbations (`Section 1`):**
   - `Word := List Bool` and `Oracle := Word → Bool`, with `emptyOracle`, `allTrueOracle`,
     `oracleJoin` (`B ⊕ A`), `leftHalf` (`A_0`), `rightHalf` (`A_1`), and the equivalence relation
     `FinitePerturb` (two oracles agreeing off a finite set).
   - Length-monotone bijection `wordToNat` / `natToWord` (`wordEquivNat : Word ≃ Nat`) identifying
     `{0,1}*` with `ℕ` so Cantor-space cylinder coordinates align monotonically with query lengths.
2. **Cantor-Space Dyadic Cylinder Measure (`Section 2`):**
   - Exact dyadic cylinders (`Cylinder`) of rational weight `2^{-|dom|}`, outer measure zero
     (`HasMeasureZero`) and measure one (`HasMeasureOne`), closure under subsets, finite unions,
     and countable unions (`hasMeasureZero_iUnion`), finite-prefix cube covers
     (`hasMeasureZero_of_prefix_cubes`), summable-tail Borel–Cantelli
     (`hasMeasureZero_of_tail_covers`), and a conditional-weight martingale proving that no
     cylinder and not `Set.univ` has measure zero (`not_hasMeasureZero_cylinder`,
     `exists_in_cylinder_of_hasMeasureOne`).
3. **Concrete Clocked Syntactic Oracle Machines (`Section 3`):**
   - Explicit polynomial clocks `PolyBound`, syntactic inductive oracle programs `OracleTerm` with
     step-clocked evaluator `evalTerm` / `evalIter2`, fuel monotonicity, query-count bounds,
     linear query-length bounds (`evalTerm_len_and_queries_le`), oracle trace-agreement
     invariance (`evalTerm_oracle_agree`), and explicit bijective Gödel enumerations
     (`detProgEquivNat`, `npProgEquivNat`, `pspaceProgEquivNat`).
4. **Relativized Complexity Classes, Reducibilities, Immunity, and ROH (`Section 4`):**
   - Concrete `InP`, `InNP`, `InCoNP`, `InPSPACE` (via alternating bit quantification),
     polynomial-time many-one and Turing reducibilities `RedM` (`≤_m^{p,A}`) and `RedT`
     (`≤_T^{p,A}`), `IsSparse`, `IsInfinite`, `IsPImmune`, `IsPBiImmune`, and
     `IsAcceptableRelativization` (invariance under all finite oracle perturbations).
   - Constructive finite-patch invariance (`patchTerm`) proving `InP`, `InNP`, `InCoNP`, and
     `InPSPACE` are preserved by every finite oracle perturbation.
   - Formal statement of Bennett–Gill's Random Oracle Hypothesis in both unrelativized
     (`ROH_unrelativized`, `UnrelativizedROH`) and base-oracle relativized forms
     (`ROH_relativized`, `RelativizedROH`).
-/

set_option autoImplicit false

namespace PNP.Kurtz83CantorMeasureOracleCore

open scoped BigOperators

/-! ## Section 1: Binary Words, Oracles, Joins, Halves, and Finite Perturbations -/

/-- A binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- An oracle assigning a Boolean bit to every binary query string `{0,1}*`. -/
abbrev Oracle := Word → Bool

/-- The empty oracle returning `false` on every query. -/
def emptyOracle : Oracle := fun _ => false

/-- The all-true oracle returning `true` on every query. -/
def allTrueOracle : Oracle := fun _ => true

/-- Disjoint union `B ⊕ A` of a base oracle `B` and an auxiliary oracle `A`:
queries prefixed with `false` are routed to `B`, queries prefixed with `true` to `A`,
and the empty query returns `false`. -/
def oracleJoin (B A : Oracle) : Oracle
  | [] => false
  | false :: w => B w
  | true :: w => A w

/-- Left half `A_0` of an oracle `A`, reading queries prefixed with `false`. -/
def leftHalf (A : Oracle) : Oracle := fun w => A (false :: w)

/-- Right half `A_1` of an oracle `A`, reading queries prefixed with `true`. -/
def rightHalf (A : Oracle) : Oracle := fun w => A (true :: w)

/-- `leftHalf` of `oracleJoin B A` recovers `B`. -/
@[simp] theorem leftHalf_oracleJoin (B A : Oracle) : leftHalf (oracleJoin B A) = B := rfl

/-- `rightHalf` of `oracleJoin B A` recovers `A`. -/
@[simp] theorem rightHalf_oracleJoin (B A : Oracle) : rightHalf (oracleJoin B A) = A := rfl

/-- `leftHalf emptyOracle` equals `emptyOracle`. -/
@[simp] theorem leftHalf_emptyOracle : leftHalf emptyOracle = emptyOracle := rfl

/-- `rightHalf emptyOracle` equals `emptyOracle`. -/
@[simp] theorem rightHalf_emptyOracle : rightHalf emptyOracle = emptyOracle := rfl

/-- Two oracles differ by a finite perturbation if they agree outside some finite set of words. -/
def FinitePerturb (A B : Oracle) : Prop :=
  ∃ S : Finset Word, ∀ w : Word, w ∉ S → A w = B w

/-- `FinitePerturb` is reflexive. -/
theorem finitePerturb_refl (A : Oracle) : FinitePerturb A A :=
  ⟨∅, fun _ _ => rfl⟩

/-- `FinitePerturb` is symmetric. -/
theorem finitePerturb_symm {A B : Oracle} (h : FinitePerturb A B) : FinitePerturb B A := by
  rcases h with ⟨S, hS⟩
  exact ⟨S, fun w hw => (hS w hw).symm⟩

/-- `FinitePerturb` is transitive. -/
theorem finitePerturb_trans {A B C : Oracle}
    (h₁ : FinitePerturb A B) (h₂ : FinitePerturb B C) : FinitePerturb A C := by
  classical
  rcases h₁ with ⟨S₁, hS₁⟩
  rcases h₂ with ⟨S₂, hS₂⟩
  refine ⟨S₁ ∪ S₂, fun w hw => ?_⟩
  have hw1 : w ∉ S₁ := fun h => hw (Finset.mem_union_left S₂ h)
  have hw2 : w ∉ S₂ := fun h => hw (Finset.mem_union_right S₁ h)
  exact (hS₁ w hw1).trans (hS₂ w hw2)

/-- Finite perturbations of `A` induce finite perturbations of `leftHalf A`. -/
theorem finitePerturb_leftHalf {A B : Oracle} (h : FinitePerturb A B) :
    FinitePerturb (leftHalf A) (leftHalf B) := by
  classical
  rcases h with ⟨S, hS⟩
  refine ⟨S.image List.tail, fun w hw => ?_⟩
  apply hS (false :: w)
  intro hmem
  exact hw (Finset.mem_image.mpr ⟨false :: w, hmem, rfl⟩)

/-- Finite perturbations of `A` induce finite perturbations of `rightHalf A`. -/
theorem finitePerturb_rightHalf {A B : Oracle} (h : FinitePerturb A B) :
    FinitePerturb (rightHalf A) (rightHalf B) := by
  classical
  rcases h with ⟨S, hS⟩
  refine ⟨S.image List.tail, fun w hw => ?_⟩
  apply hS (true :: w)
  intro hmem
  exact hw (Finset.mem_image.mpr ⟨true :: w, hmem, rfl⟩)

/-- Finite perturbations are preserved under `oracleJoin`. -/
theorem finitePerturb_oracleJoin {B₁ B₂ A₁ A₂ : Oracle}
    (hB : FinitePerturb B₁ B₂) (hA : FinitePerturb A₁ A₂) :
    FinitePerturb (oracleJoin B₁ A₁) (oracleJoin B₂ A₂) := by
  classical
  rcases hB with ⟨SB, hSB⟩
  rcases hA with ⟨SA, hSA⟩
  refine ⟨SB.image (List.cons false) ∪ SA.image (List.cons true), fun w hw => ?_⟩
  cases w with
  | nil => rfl
  | cons b u =>
    cases b with
    | false =>
      apply hSB u
      intro hu
      exact hw (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
    | true =>
      apply hSA u
      intro hu
      exact hw (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩))

/-- Bijective length-monotone base-2 encoding of binary words into `ℕ`:
`[] ↦ 0`, `false :: w ↦ 2 * wordToNat w + 1`, `true :: w ↦ 2 * wordToNat w + 2`. -/
def wordToNat : Word → Nat
  | [] => 0
  | false :: w => 2 * wordToNat w + 1
  | true :: w => 2 * wordToNat w + 2

/-- Inverse of `wordToNat`, decoding every natural number into its unique binary word. -/
def natToWord : Nat → Word
  | 0 => []
  | n + 1 => (n % 2 == 1) :: natToWord (n / 2)
termination_by n => n

/-- Decoding after encoding recovers the original word. -/
theorem natToWord_wordToNat : ∀ w : Word, natToWord (wordToNat w) = w
  | [] => by simp [wordToNat, natToWord]
  | false :: w => by
    simp only [wordToNat, natToWord]
    have h1 : (2 * wordToNat w) % 2 = 0 := by omega
    have h2 : (2 * wordToNat w) / 2 = wordToNat w := by omega
    simp [h1, h2, natToWord_wordToNat w]
  | true :: w => by
    simp only [wordToNat, natToWord]
    have h1 : (2 * wordToNat w + 1) % 2 = 1 := by omega
    have h2 : (2 * wordToNat w + 1) / 2 = wordToNat w := by omega
    simp [h1, h2, natToWord_wordToNat w]

/-- Encoding after decoding recovers the original natural number. -/
theorem wordToNat_natToWord : ∀ n : Nat, wordToNat (natToWord n) = n
  | 0 => by simp [natToWord, wordToNat]
  | n + 1 => by
    unfold natToWord
    have ih := wordToNat_natToWord (n / 2)
    by_cases h : n % 2 = 1
    · simp only [h, beq_self_eq_true, wordToNat, ih]
      omega
    · have h0 : n % 2 = 0 := by omega
      have hbeq : (n % 2 == 1) = false := by simp [h0]
      simp only [hbeq, wordToNat, ih]
      omega
termination_by n => n

/-- `wordToNat` is injective. -/
theorem wordToNat_injective : Function.Injective wordToNat := fun w₁ w₂ h => by
  have := congrArg natToWord h
  simpa [natToWord_wordToNat] using this

/-- `natToWord` is injective. -/
theorem natToWord_injective : Function.Injective natToWord := fun n₁ n₂ h => by
  have := congrArg wordToNat h
  simpa [wordToNat_natToWord] using this

/-- Explicit bijection `Word ≃ Nat`. -/
def wordEquivNat : Word ≃ Nat where
  toFun := wordToNat
  invFun := natToWord
  left_inv := natToWord_wordToNat
  right_inv := wordToNat_natToWord

/-- Lower bound: `2 ^ w.length - 1 ≤ wordToNat w`. -/
theorem pow_two_sub_one_le_wordToNat : ∀ w : Word, 2 ^ w.length - 1 ≤ wordToNat w
  | [] => by simp [wordToNat]
  | false :: w => by
    have ih := pow_two_sub_one_le_wordToNat w
    have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by omega)
    simp only [List.length_cons, pow_succ, wordToNat]
    omega
  | true :: w => by
    have ih := pow_two_sub_one_le_wordToNat w
    have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by omega)
    simp only [List.length_cons, pow_succ, wordToNat]
    omega

/-- Upper bound: `wordToNat w + 1 < 2 ^ (w.length + 1)`. -/
theorem wordToNat_add_one_lt_pow_two : ∀ w : Word, wordToNat w + 1 < 2 ^ (w.length + 1)
  | [] => by simp [wordToNat]
  | false :: w => by
    have ih := wordToNat_add_one_lt_pow_two w
    simp only [List.length_cons, pow_succ, wordToNat] at ih ⊢
    omega
  | true :: w => by
    have ih := wordToNat_add_one_lt_pow_two w
    simp only [List.length_cons, pow_succ, wordToNat] at ih ⊢
    omega

/-- Length monotonicity of `wordToNat`: strictly shorter words have strictly smaller codes. -/
theorem wordToNat_lt_of_length_lt {w₁ w₂ : Word} (h : w₁.length < w₂.length) :
    wordToNat w₁ < wordToNat w₂ := by
  have h1 := wordToNat_add_one_lt_pow_two w₁
  have h2 := pow_two_sub_one_le_wordToNat w₂
  have hpow : 2 ^ (w₁.length + 1) ≤ 2 ^ w₂.length :=
    Nat.pow_le_pow_right (by omega) h
  omega

/-- Every word of length at most `L` has code strictly below `2 ^ (L + 1) - 1`. -/
theorem wordToNat_lt_pow_succ_sub_one {w : Word} {L : Nat} (h : w.length ≤ L) :
    wordToNat w < 2 ^ (L + 1) - 1 := by
  have h1 := wordToNat_add_one_lt_pow_two w
  have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (L + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ h)
  omega

/-! ## Section 2: Cantor-Space Dyadic Cylinder Measure and Martingale Non-Emptiness -/

/-- A dyadic cylinder in Cantor space `{0,1}^{{0,1}*}`, fixing finitely many distinct
`wordToNat`-indexed oracle coordinates to specified Boolean bits. -/
structure Cylinder where
  -- List of `(coordinate_index, required_bit)` constraints.
  constraints : List (Nat × Bool)
  -- Coordinate indices are pairwise distinct.
  nodup_keys : (constraints.map Prod.fst).Nodup

/-- Membership of an oracle `A` in a dyadic cylinder `c`. -/
def Cylinder.mem (c : Cylinder) (A : Oracle) : Prop :=
  ∀ kv ∈ c.constraints, A (natToWord kv.1) = kv.2

/-- Exact dyadic rational measure `2^{-|dom|}` of a cylinder `c`. -/
def Cylinder.weight (c : Cylinder) : ℚ :=
  (1 / 2 : ℚ) ^ c.constraints.length

/-- The empty cylinder containing every oracle in Cantor space. -/
def Cylinder.empty : Cylinder :=
  ⟨[], List.nodup_nil⟩

/-- Every oracle belongs to the empty cylinder. -/
@[simp] theorem Cylinder.mem_empty (A : Oracle) : Cylinder.empty.mem A := by
  intro kv hkv
  cases hkv

/-- Every cylinder has strictly positive rational weight. -/
theorem Cylinder.weight_pos (c : Cylinder) : 0 < c.weight := by
  unfold Cylinder.weight
  positivity

/-- Every cylinder has non-negative rational weight. -/
theorem Cylinder.weight_nonneg (c : Cylinder) : 0 ≤ c.weight :=
  le_of_lt c.weight_pos

/-- Cantor-space outer measure zero: for every rational `ε > 0`, `S` is covered by a countable
family of dyadic cylinders whose every finite partial weight sum is strictly below `ε`. -/
def HasMeasureZero (S : Set Oracle) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ cover : Nat → Cylinder,
    (∀ A ∈ S, ∃ i : Nat, (cover i).mem A) ∧
    (∀ N : Nat, (Finset.range N).sum (fun i => (cover i).weight) < ε)

/-- Cantor-space measure one: the complement `{A | ¬ Φ A}` has Cantor outer measure zero. -/
def HasMeasureOne (Φ : Oracle → Prop) : Prop :=
  HasMeasureZero {A : Oracle | ¬ Φ A}

/-- Monotonicity of `HasMeasureZero` under subset inclusion. -/
theorem hasMeasureZero_mono {S T : Set Oracle} (hST : S ⊆ T) (hT : HasMeasureZero T) :
    HasMeasureZero S := by
  intro ε hε
  obtain ⟨cover, hcov, hsum⟩ := hT ε hε
  exact ⟨cover, fun A hA => hcov A (hST hA), hsum⟩

/-- Sufficient condition using weak `≤` partial weight bounds. -/
theorem hasMeasureZero_of_le_covers {S : Set Oracle}
    (h : ∀ ε : ℚ, 0 < ε → ∃ cover : Nat → Cylinder,
      (∀ A ∈ S, ∃ i : Nat, (cover i).mem A) ∧
      (∀ N : Nat, (Finset.range N).sum (fun i => (cover i).weight) ≤ ε)) :
    HasMeasureZero S := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨cover, hcov, hsum⟩ := h (ε / 2) hε2
  exact ⟨cover, hcov, fun N => lt_of_le_of_lt (hsum N) (by linarith)⟩

/-- Construct a cylinder fixing coordinate `0` through `m - 1` to `false`. -/
def zeroPrefixCylinder (m : Nat) : Cylinder where
  constraints := (List.range m).map (fun i => (i, false))
  nodup_keys := by
    rw [List.map_map]
    simpa [Function.comp_def] using List.nodup_range (n := m)

/-- Weight of `zeroPrefixCylinder m` is `(1/2)^m`. -/
theorem zeroPrefixCylinder_weight (m : Nat) :
    (zeroPrefixCylinder m).weight = (1 / 2 : ℚ) ^ m := by
  simp [Cylinder.weight, zeroPrefixCylinder]

/-- Geometric tail bound: `∑_{i < N} (1/2)^{i+1} < 1`. -/
theorem sum_half_pow_succ_lt_one (N : Nat) :
    (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1)) < 1 := by
  have h : (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1)) = 1 - (1 / 2 : ℚ) ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ N := by positivity
  linarith

/-- For every rational `ε > 0`, there exists `m : Nat` with `(1/2)^m < ε`. -/
theorem exists_half_pow_lt {ε : ℚ} (hε : 0 < ε) : ∃ m : Nat, (1 / 2 : ℚ) ^ m < ε := by
  refine ⟨ε.den + 1, ?_⟩
  have hnum_pos : (1 : ℚ) ≤ (ε.num : ℚ) := by
    have h1 : (0 : Int) < ε.num := Rat.num_pos.mpr hε
    exact_mod_cast (show (1 : Int) ≤ ε.num by omega)
  have hden_pos : (0 : ℚ) < (ε.den : ℚ) := by exact_mod_cast ε.den_pos
  have hε_eq : ε = (ε.num : ℚ) / (ε.den : ℚ) := (Rat.num_div_den ε).symm
  have hinv_le : (1 : ℚ) / (ε.den : ℚ) ≤ ε := by
    conv_rhs => rw [hε_eq]
    exact div_le_div_of_nonneg_right hnum_pos (le_of_lt hden_pos)
  have h2pow : ((ε.den + 1 : Nat) : ℚ) < (2 : ℚ) ^ (ε.den + 1) := by
    exact_mod_cast Nat.lt_two_pow_self (n := ε.den + 1)
  have hden_lt : (ε.den : ℚ) < (2 : ℚ) ^ (ε.den + 1) := by
    push_cast at h2pow; linarith
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (ε.den + 1) := by positivity
  have hlt : (1 : ℚ) / (2 : ℚ) ^ (ε.den + 1) < (1 : ℚ) / (ε.den : ℚ) :=
    one_div_lt_one_div_of_lt hden_pos hden_lt
  have hpow_eq : (1 / 2 : ℚ) ^ (ε.den + 1) = (1 : ℚ) / (2 : ℚ) ^ (ε.den + 1) := by
    rw [one_div, inv_pow, one_div]
  linarith

/-- The empty set of oracles has Cantor measure zero. -/
theorem hasMeasureZero_empty : HasMeasureZero (∅ : Set Oracle) := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_half_pow_lt hε
  refine ⟨fun i => zeroPrefixCylinder (m + i + 1), fun _ hA => False.elim hA, fun N => ?_⟩
  have hsum : (Finset.range N).sum (fun i => (zeroPrefixCylinder (m + i + 1)).weight) =
      (1 / 2 : ℚ) ^ m * (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [zeroPrefixCylinder_weight, show m + i + 1 = m + (i + 1) by omega, pow_add]
  rw [hsum]
  have hlt := sum_half_pow_succ_lt_one N
  have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ m := by positivity
  have h1 : (1 / 2 : ℚ) ^ m * (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1)) ≤
      (1 / 2 : ℚ) ^ m * 1 := by
    exact mul_le_mul_of_nonneg_left (le_of_lt hlt) hnn
  linarith

/-- Helper lemma: finite sum over a pair-indexed cover is bounded by a double rectangle sum. -/
private theorem sum_pair_cover_le (f : Nat → Nat → ℚ) (hf : ∀ a b, 0 ≤ f a b) (N : Nat) :
    (Finset.range N).sum (fun k => f (Nat.unpair k).1 (Nat.unpair k).2) ≤
      (Finset.range N).sum (fun a => (Finset.range N).sum (fun b => f a b)) := by
  rw [← Finset.sum_product']
  have hsub : (Finset.range N).image Nat.unpair ⊆ Finset.range N ×ˢ Finset.range N := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    have hk' : k < N := Finset.mem_range.mp hk
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · exact lt_of_le_of_lt (Nat.unpair_left_le k) hk'
    · exact lt_of_le_of_lt (Nat.unpair_right_le k) hk'
  have hinj : Set.InjOn Nat.unpair (Finset.range N : Set Nat) :=
    fun a _ b _ h => by
      have := congrArg (fun p => Nat.pair p.1 p.2) h
      simpa [Nat.pair_unpair] using this
  calc (Finset.range N).sum (fun k => f (Nat.unpair k).1 (Nat.unpair k).2)
      = ((Finset.range N).image Nat.unpair).sum (fun p => f p.1 p.2) := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    _ ≤ (Finset.range N ×ˢ Finset.range N).sum (fun p => f p.1 p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf p.1 p.2)

/-- Countable unions of Cantor measure-zero sets have Cantor measure zero. -/
theorem hasMeasureZero_iUnion {S : Nat → Set Oracle} (hS : ∀ n : Nat, HasMeasureZero (S n)) :
    HasMeasureZero (⋃ n : Nat, S n) := by
  intro ε hε
  have hchoose : ∀ n : Nat, ∃ cover : Nat → Cylinder,
      (∀ A ∈ S n, ∃ i : Nat, (cover i).mem A) ∧
      (∀ M : Nat, (Finset.range M).sum (fun i => (cover i).weight) < ε * (1 / 2 : ℚ) ^ (n + 1)) :=
    fun n => hS n (ε * (1 / 2 : ℚ) ^ (n + 1)) (by positivity)
  choose cov hcov_mem hcov_sum using hchoose
  refine ⟨fun k => cov (Nat.unpair k).1 (Nat.unpair k).2, ?_, ?_⟩
  · intro A hA
    rcases Set.mem_iUnion.mp hA with ⟨n, hn⟩
    rcases hcov_mem n A hn with ⟨i, hi⟩
    refine ⟨Nat.pair n i, ?_⟩
    simpa [Nat.unpair_pair] using hi
  · intro N
    have hle := sum_pair_cover_le (fun a b => (cov a b).weight)
      (fun a b => (cov a b).weight_nonneg) N
    have hrow : (Finset.range N).sum (fun a => (Finset.range N).sum (fun b => (cov a b).weight)) ≤
        (Finset.range N).sum (fun a => ε * (1 / 2 : ℚ) ^ (a + 1)) := by
      apply Finset.sum_le_sum
      intro a _
      exact le_of_lt (hcov_sum a N)
    have hgeom : (Finset.range N).sum (fun a => ε * (1 / 2 : ℚ) ^ (a + 1)) < ε := by
      rw [← Finset.mul_sum]
      have h1 := sum_half_pow_succ_lt_one N
      nlinarith
    exact lt_of_le_of_lt (le_trans hle hrow) hgeom

/-- Finite binary unions of measure-zero sets have measure zero. -/
theorem hasMeasureZero_union {S T : Set Oracle}
    (hS : HasMeasureZero S) (hT : HasMeasureZero T) : HasMeasureZero (S ∪ T) := by
  have hseq : HasMeasureZero (⋃ n : Nat, if n = 0 then S else T) := by
    apply hasMeasureZero_iUnion
    intro n
    cases n with
    | zero => simpa using hS
    | succ _ => simpa using hT
  apply hasMeasureZero_mono _ hseq
  intro A hA
  rcases hA with hA | hA
  · exact Set.mem_iUnion.mpr ⟨0, by simpa using hA⟩
  · exact Set.mem_iUnion.mpr ⟨1, by simpa using hA⟩

/-- Countable union indexed by any type `α` equipped with `α ≃ Nat`. -/
theorem hasMeasureZero_iUnion_equiv {α : Type} (e : α ≃ Nat) {S : α → Set Oracle}
    (hS : ∀ a : α, HasMeasureZero (S a)) : HasMeasureZero (⋃ a : α, S a) := by
  have hnat : HasMeasureZero (⋃ n : Nat, S (e.symm n)) :=
    hasMeasureZero_iUnion (fun n => hS (e.symm n))
  apply hasMeasureZero_mono _ hnat
  intro A hA
  rcases Set.mem_iUnion.mp hA with ⟨a, ha⟩
  refine Set.mem_iUnion.mpr ⟨e a, ?_⟩
  simpa [e.symm_apply_apply] using ha

/-- A universally true oracle predicate holds with Cantor measure one. -/
theorem hasMeasureOne_of_forall {Φ : Oracle → Prop} (h : ∀ A, Φ A) : HasMeasureOne Φ := by
  have hempty : {A : Oracle | ¬ Φ A} = ∅ := by
    ext A; simp [h A]
  unfold HasMeasureOne
  rw [hempty]
  exact hasMeasureZero_empty

/-- Monotonicity of `HasMeasureOne`: implication preserves measure-one events. -/
theorem hasMeasureOne_mono {Φ Ψ : Oracle → Prop} (himp : ∀ A, Φ A → Ψ A)
    (hΦ : HasMeasureOne Φ) : HasMeasureOne Ψ :=
  hasMeasureZero_mono (fun A hA hΦA => hA (himp A hΦA)) hΦ

/-- Conjunction of two measure-one events has measure one. -/
theorem hasMeasureOne_and {Φ Ψ : Oracle → Prop}
    (hΦ : HasMeasureOne Φ) (hΨ : HasMeasureOne Ψ) : HasMeasureOne (fun A => Φ A ∧ Ψ A) := by
  unfold HasMeasureOne
  have hsub : {A : Oracle | ¬ (Φ A ∧ Ψ A)} ⊆ {A | ¬ Φ A} ∪ {A | ¬ Ψ A} := by
    intro A hA
    by_cases h1 : Φ A
    · exact Or.inr (fun h2 => hA ⟨h1, h2⟩)
    · exact Or.inl h1
  exact hasMeasureZero_mono hsub (hasMeasureZero_union hΦ hΨ)

/-- Countable intersection of measure-one events has measure one. -/
theorem hasMeasureOne_iInter {Φ : Nat → Oracle → Prop} (hΦ : ∀ n, HasMeasureOne (Φ n)) :
    HasMeasureOne (fun A => ∀ n, Φ n A) := by
  unfold HasMeasureOne
  have hsub : {A : Oracle | ¬ ∀ n, Φ n A} ⊆ ⋃ n : Nat, {A | ¬ Φ n A} := by
    intro A hA
    push Not at hA
    rcases hA with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  exact hasMeasureZero_mono hsub (hasMeasureZero_iUnion hΦ)

/-- Dyadic cylinder fixing the first `N` oracle coordinates (`wordToNat`-indexed) to `f : Fin N → Bool`. -/
def prefixCylinder (N : Nat) (f : Fin N → Bool) : Cylinder where
  constraints := List.ofFn (fun i : Fin N => (i.val, f i))
  nodup_keys := by
    have hmap : (List.ofFn (fun i : Fin N => (i.val, f i))).map Prod.fst = List.range N := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp
    rw [hmap]
    exact List.nodup_range

/-- Weight of `prefixCylinder N f` is `(1/2)^N`. -/
theorem prefixCylinder_weight (N : Nat) (f : Fin N → Bool) :
    (prefixCylinder N f).weight = (1 / 2 : ℚ) ^ N := by
  simp [Cylinder.weight, prefixCylinder]

/-- Oracle `A` belongs to `prefixCylinder N f` iff its first `N` coordinates agree with `f`. -/
theorem prefixCylinder_mem_iff (N : Nat) (f : Fin N → Bool) (A : Oracle) :
    (prefixCylinder N f).mem A ↔ ∀ i : Fin N, A (natToWord i.val) = f i := by
  unfold Cylinder.mem prefixCylinder
  constructor
  · intro h i
    exact h (i.val, f i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h kv hkv
    rcases List.mem_ofFn.mp hkv with ⟨i, rfl⟩
    exact h i

/-- Extract the first `N` oracle coordinates as a finite Boolean vector. -/
def oraclePrefix (N : Nat) (A : Oracle) : Fin N → Bool :=
  fun i => A (natToWord i.val)

/-- Every oracle belongs to its own `prefixCylinder`. -/
theorem mem_prefixCylinder_oraclePrefix (N : Nat) (A : Oracle) :
    (prefixCylinder N (oraclePrefix N A)).mem A :=
  (prefixCylinder_mem_iff N (oraclePrefix N A) A).mpr (fun _ => rfl)

/-- A finite list of cylinders covering `S` with total weight `< ε` yields a countable cover
whose partial sums all remain `< ε`. -/
theorem exists_cover_of_finset {S : Set Oracle} {ε : ℚ} (_hε : 0 < ε)
    (cs : List Cylinder) (hcov : ∀ A ∈ S, ∃ c ∈ cs, c.mem A)
    (hwt : (cs.map Cylinder.weight).sum < ε) :
    ∃ cover : Nat → Cylinder,
      (∀ A ∈ S, ∃ i : Nat, (cover i).mem A) ∧
      (∀ N : Nat, (Finset.range N).sum (fun i => (cover i).weight) < ε) := by
  have hgap : 0 < ε - (cs.map Cylinder.weight).sum := by linarith
  obtain ⟨m, hm⟩ := exists_half_pow_lt hgap
  let pad : Nat → Cylinder := fun j => zeroPrefixCylinder (m + j + 1)
  let cover : Nat → Cylinder := fun i =>
    if h : i < cs.length then cs[i] else pad (i - cs.length)
  refine ⟨cover, ?_, ?_⟩
  · intro A hA
    rcases hcov A hA with ⟨c, hc_mem, hA_c⟩
    rcases List.getElem_of_mem hc_mem with ⟨i, hi, rfl⟩
    refine ⟨i, ?_⟩
    simp [cover, hi, hA_c]
  · intro N
    have hsplit : (Finset.range N).sum (fun i => (cover i).weight) ≤
        (cs.map Cylinder.weight).sum +
          (Finset.range N).sum (fun j => (pad j).weight) := by
      by_cases hN : N ≤ cs.length
      · have hle_cs : (Finset.range N).sum (fun i => (cover i).weight) ≤
            (cs.map Cylinder.weight).sum := by
          have h1 : (Finset.range N).sum (fun i => (cover i).weight) =
              ((cs.take N).map Cylinder.weight).sum := by
            induction N with
            | zero => simp
            | succ k ih =>
              have hk : k < cs.length := by omega
              rw [Finset.sum_range_succ, ih (by omega), List.take_succ_eq_append_getElem hk,
                  List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
              simp [cover, hk]
          rw [h1]
          have h2 : (cs.map Cylinder.weight).sum =
              ((cs.take N).map Cylinder.weight).sum + ((cs.drop N).map Cylinder.weight).sum := by
            conv_lhs => rw [← List.take_append_drop N cs]
            rw [List.map_append, List.sum_append]
          have hdrop_nn : 0 ≤ ((cs.drop N).map Cylinder.weight).sum := by
            apply List.sum_nonneg
            intro x hx
            rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
            exact c.weight_nonneg
          linarith
        have hpad_nn : 0 ≤ (Finset.range N).sum (fun j => (pad j).weight) :=
          Finset.sum_nonneg (fun j _ => (pad j).weight_nonneg)
        linarith
      · have hgt : cs.length < N := Nat.lt_of_not_ge hN
        have hsum_split : (Finset.range N).sum (fun i => (cover i).weight) =
            (Finset.range cs.length).sum (fun i => (cover i).weight) +
            (Finset.range (N - cs.length)).sum (fun j => (cover (cs.length + j)).weight) := by
          have hN_eq : N = cs.length + (N - cs.length) := by omega
          conv_lhs => rw [hN_eq]
          exact Finset.sum_range_add (fun i => (cover i).weight) cs.length (N - cs.length)
        rw [hsum_split]
        have hfirst : (Finset.range cs.length).sum (fun i => (cover i).weight) =
            (cs.map Cylinder.weight).sum := by
          have hgen : ∀ k ≤ cs.length,
              (Finset.range k).sum (fun i => (cover i).weight) =
                ((cs.take k).map Cylinder.weight).sum := by
            intro k hk
            induction k with
            | zero => simp
            | succ j ih =>
              have hj : j < cs.length := by omega
              rw [Finset.sum_range_succ, ih (by omega), List.take_succ_eq_append_getElem hj,
                  List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
              simp [cover, hj]
          simpa using hgen cs.length (le_refl _)
        have hsecond : (Finset.range (N - cs.length)).sum (fun j => (cover (cs.length + j)).weight) ≤
            (Finset.range N).sum (fun j => (pad j).weight) := by
          have hcongr : (Finset.range (N - cs.length)).sum (fun j => (cover (cs.length + j)).weight) =
              (Finset.range (N - cs.length)).sum (fun j => (pad j).weight) := by
            apply Finset.sum_congr rfl
            intro j _
            have hnotlt : ¬ (cs.length + j < cs.length) := by omega
            simp [cover, hnotlt]
          rw [hcongr]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
          · intro j _ _
            exact (pad j).weight_nonneg
        linarith
    have hpad_sum : (Finset.range N).sum (fun j => (pad j).weight) <
        ε - (cs.map Cylinder.weight).sum := by
      have heq : (Finset.range N).sum (fun j => (pad j).weight) =
          (1 / 2 : ℚ) ^ m * (Finset.range N).sum (fun j => (1 / 2 : ℚ) ^ (j + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [pad, zeroPrefixCylinder_weight]
        rw [show m + j + 1 = m + (j + 1) by omega, pow_add]
      rw [heq]
      have h1 := sum_half_pow_succ_lt_one N
      have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ m := by positivity
      have hmul : (1 / 2 : ℚ) ^ m * (Finset.range N).sum (fun j => (1 / 2 : ℚ) ^ (j + 1)) ≤
          (1 / 2 : ℚ) ^ m * 1 := mul_le_mul_of_nonneg_left (le_of_lt h1) hnn
      linarith
    linarith

/-- Finite-prefix cube criterion for Cantor measure zero: if for every `ε > 0` there is a prefix
length `N` and a set `B : Finset (Fin N → Bool)` covering `S` with `|B| / 2^N < ε`, then
`HasMeasureZero S`. -/
theorem hasMeasureZero_of_prefix_cubes {S : Set Oracle}
    (h : ∀ ε : ℚ, 0 < ε → ∃ (N : Nat) (B : Finset (Fin N → Bool)),
      (∀ A ∈ S, oraclePrefix N A ∈ B) ∧
      (B.card : ℚ) / (2 : ℚ) ^ N < ε) :
    HasMeasureZero S := by
  intro ε hε
  obtain ⟨N, B, hcov, hcard⟩ := h ε hε
  let cs : List Cylinder := B.toList.map (prefixCylinder N)
  apply exists_cover_of_finset hε cs
  · intro A hA
    refine ⟨prefixCylinder N (oraclePrefix N A), ?_, mem_prefixCylinder_oraclePrefix N A⟩
    exact List.mem_map.mpr ⟨oraclePrefix N A, Finset.mem_toList.mpr (hcov A hA), rfl⟩
  · have hsum : (cs.map Cylinder.weight).sum = (B.card : ℚ) / (2 : ℚ) ^ N := by
      have hmap : cs.map Cylinder.weight = List.replicate B.toList.length ((1 / 2 : ℚ) ^ N) := by
        apply List.ext_getElem
        · simp [cs]
        · intro i h1 h2
          simp [cs, prefixCylinder_weight]
      rw [hmap, List.sum_replicate, nsmul_eq_mul, Finset.length_toList]
      have hpow : (1 / 2 : ℚ) ^ N = ((2 : ℚ) ^ N)⁻¹ := by rw [one_div, inv_pow]
      rw [hpow, div_eq_mul_inv]
    rw [hsum]
    exact hcard

/-- Borel–Cantelli lemma in Cantor space: if `E n` is covered by a finite list `cs n` of cylinders
whose total weight is at most `(1/2)^(n + 1)` (for all `n ≥ n₀`), then the `limsup` set
`{A | ∀ K, ∃ n ≥ K, A ∈ E n}` has Cantor measure zero. -/
theorem hasMeasureZero_of_tail_covers {E : Nat → Set Oracle} (n₀ : Nat)
    (cs : Nat → List Cylinder)
    (hcov : ∀ n ≥ n₀, ∀ A ∈ E n, ∃ c ∈ cs n, c.mem A)
    (hwt : ∀ n ≥ n₀, ((cs n).map Cylinder.weight).sum ≤ (1 / 2 : ℚ) ^ (n + 1)) :
    HasMeasureZero {A : Oracle | ∀ K : Nat, ∃ n ≥ K, A ∈ E n} := by
  have hsingle : ∀ n ≥ n₀, ∀ ε : ℚ, 0 < ε → ∃ cover : Nat → Cylinder,
      (∀ A ∈ E n, ∃ i : Nat, (cover i).mem A) ∧
      (∀ N : Nat, (Finset.range N).sum (fun i => (cover i).weight) <
        ((cs n).map Cylinder.weight).sum + ε) := by
    intro n hn ε hε
    exact exists_cover_of_finset (by
      have hnn : 0 ≤ ((cs n).map Cylinder.weight).sum := by
        apply List.sum_nonneg
        intro x hx
        rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
        exact c.weight_nonneg
      linarith) (cs n) (hcov n hn) (by linarith)
  intro ε hε
  obtain ⟨m, hm⟩ := exists_half_pow_lt (show (0 : ℚ) < ε / 2 by linarith)
  let K : Nat := max n₀ m
  have htail_cov : ∀ k : Nat, ∃ cover : Nat → Cylinder,
      (∀ A ∈ E (K + k), ∃ i : Nat, (cover i).mem A) ∧
      (∀ M : Nat, (Finset.range M).sum (fun i => (cover i).weight) <
        ((cs (K + k)).map Cylinder.weight).sum + (ε / 2) * (1 / 2 : ℚ) ^ (k + 1)) := by
    intro k
    exact hsingle (K + k) (by omega) ((ε / 2) * (1 / 2 : ℚ) ^ (k + 1)) (by positivity)
  choose cov hcov_k hsum_k using htail_cov
  refine ⟨fun p => cov (Nat.unpair p).1 (Nat.unpair p).2, ?_, ?_⟩
  · intro A hA
    rcases hA K with ⟨n, hn, hAn⟩
    have hn_eq : n = K + (n - K) := by omega
    rw [hn_eq] at hAn
    rcases hcov_k (n - K) A hAn with ⟨i, hi⟩
    refine ⟨Nat.pair (n - K) i, ?_⟩
    simpa [Nat.unpair_pair] using hi
  · intro N
    have hle := sum_pair_cover_le (fun a b => (cov a b).weight)
      (fun a b => (cov a b).weight_nonneg) N
    have hrow : (Finset.range N).sum (fun a => (Finset.range N).sum (fun b => (cov a b).weight)) ≤
        (Finset.range N).sum (fun a =>
          (1 / 2 : ℚ) ^ (K + a + 1) + (ε / 2) * (1 / 2 : ℚ) ^ (a + 1)) := by
      apply Finset.sum_le_sum
      intro a _
      have h1 := le_of_lt (hsum_k a N)
      have h2 := hwt (K + a) (by omega)
      linarith
    rw [Finset.sum_add_distrib] at hrow
    have hpart1 : (Finset.range N).sum (fun a => (1 / 2 : ℚ) ^ (K + a + 1)) < ε / 2 := by
      have heq : (Finset.range N).sum (fun a => (1 / 2 : ℚ) ^ (K + a + 1)) =
          (1 / 2 : ℚ) ^ K * (Finset.range N).sum (fun a => (1 / 2 : ℚ) ^ (a + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [show K + a + 1 = K + (a + 1) by omega, pow_add]
      rw [heq]
      have hK_le : (1 / 2 : ℚ) ^ K ≤ (1 / 2 : ℚ) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right n₀ m)
      have h1 := sum_half_pow_succ_lt_one N
      have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ K := by positivity
      have hmul : (1 / 2 : ℚ) ^ K * (Finset.range N).sum (fun a => (1 / 2 : ℚ) ^ (a + 1)) ≤
          (1 / 2 : ℚ) ^ K * 1 := mul_le_mul_of_nonneg_left (le_of_lt h1) hnn
      linarith
    have hpart2 : (Finset.range N).sum (fun a => (ε / 2) * (1 / 2 : ℚ) ^ (a + 1)) < ε / 2 := by
      rw [← Finset.mul_sum]
      have h1 := sum_half_pow_succ_lt_one N
      nlinarith
    linarith

/-- Check whether a finite Boolean prefix `p` of oracle coordinates is consistent with cylinder `c`. -/
def prefixConsistent (p : List Bool) (c : Cylinder) : Bool :=
  c.constraints.all (fun kv =>
    match p[kv.1]? with
    | none => true
    | some b => b == kv.2)

/-- Number of constraints in cylinder `c` at indices `≥ p.length`. -/
def prefixRemCount (p : List Bool) (c : Cylinder) : Nat :=
  (c.constraints.filter (fun kv => decide (p.length ≤ kv.1))).length

/-- Conditional dyadic measure of cylinder `c` given the finite oracle prefix `p`. -/
def condWeight (p : List Bool) (c : Cylinder) : ℚ :=
  if prefixConsistent p c then (1 / 2 : ℚ) ^ prefixRemCount p c else 0

/-- `condWeight` is always non-negative. -/
theorem condWeight_nonneg (p : List Bool) (c : Cylinder) : 0 ≤ condWeight p c := by
  unfold condWeight
  split_ifs
  · positivity
  · exact le_refl 0

/-- At the empty prefix, `condWeight` equals the cylinder's unconditional weight. -/
@[simp] theorem condWeight_nil (c : Cylinder) : condWeight [] c = c.weight := by
  unfold condWeight prefixConsistent prefixRemCount Cylinder.weight
  simp

/-- Martingale conservation law for `condWeight`: averaging over the next bit `false` / `true`
reproduces the parent conditional weight exactly. -/
theorem condWeight_martingale (p : List Bool) (c : Cylinder) :
    condWeight (p ++ [false]) c + condWeight (p ++ [true]) c = 2 * condWeight p c := by
  have hcons_ext : ∀ b : Bool,
      prefixConsistent (p ++ [b]) c =
        (prefixConsistent p c &&
          c.constraints.all (fun kv => if kv.1 = p.length then b == kv.2 else true)) := by
    intro b
    unfold prefixConsistent
    induction c.constraints with
    | nil => simp
    | cons kv tl ih =>
      simp only [List.all_cons, ih]
      by_cases hlt : kv.1 < p.length
      · have hne : kv.1 ≠ p.length := by omega
        rw [List.getElem?_append_left hlt]
        simp only [hne, ↓reduceIte]
        cases p[kv.1]? <;> simp [Bool.and_assoc]
      · by_cases heq : kv.1 = p.length
        · have hge : p.length ≤ kv.1 := by omega
          have h1 : (p ++ [b])[kv.1]? = some b := by
            rw [List.getElem?_append_right hge, heq, Nat.sub_self]
            simp
          have h2 : p[kv.1]? = none := List.getElem?_eq_none (by omega)
          rw [h1, h2]
          simp only [heq, ↓reduceIte, Bool.true_and]
          cases (b == kv.2) <;> simp
        · have hgt : p.length < kv.1 := by omega
          have h1 : (p ++ [b])[kv.1]? = none := List.getElem?_eq_none (by simp; omega)
          have h2 : p[kv.1]? = none := List.getElem?_eq_none (by omega)
          rw [h1, h2]
          simp [heq]
  by_cases hpc : prefixConsistent p c = false
  · have hcf : prefixConsistent (p ++ [false]) c = false := by rw [hcons_ext, hpc]; rfl
    have hct : prefixConsistent (p ++ [true]) c = false := by rw [hcons_ext, hpc]; rfl
    simp [condWeight, hpc, hcf, hct]
  · have hpc' : prefixConsistent p c = true := Bool.eq_true_of_not_eq_false hpc
    have hrem_eq : prefixRemCount (p ++ [false]) c = prefixRemCount (p ++ [true]) c := by
      simp [prefixRemCount]
    have hrem_split : prefixRemCount p c =
        prefixRemCount (p ++ [false]) c +
          (c.constraints.filter (fun kv => decide (kv.1 = p.length))).length := by
      unfold prefixRemCount
      simp only [List.length_append, List.length_singleton]
      induction c.constraints with
      | nil => simp
      | cons kv tl ih =>
        simp only [List.filter_cons]
        by_cases hlt : kv.1 < p.length
        · have h1 : ¬ (p.length ≤ kv.1) := by omega
          have h2 : ¬ (p.length + 1 ≤ kv.1) := by omega
          have h3 : kv.1 ≠ p.length := by omega
          simp [h1, h2, h3, ih]
        · by_cases heq : kv.1 = p.length
          · have h1 : p.length ≤ kv.1 := by omega
            have h2 : ¬ (p.length + 1 ≤ kv.1) := by omega
            simp only [decide_eq_true h1, decide_eq_false h2, decide_eq_true heq,
              ↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
          · have h1 : p.length ≤ kv.1 := by omega
            have h2 : p.length + 1 ≤ kv.1 := by omega
            simp only [decide_eq_true h1, decide_eq_true h2, decide_eq_false heq,
              ↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
    have hle1 : (c.constraints.filter (fun kv => decide (kv.1 = p.length))).length ≤ 1 := by
      have hsub_nd : ((c.constraints.filter (fun kv => decide (kv.1 = p.length))).map Prod.fst).Nodup := by
        have hsub : (c.constraints.filter (fun kv => decide (kv.1 = p.length))).Sublist c.constraints :=
          List.filter_sublist
        exact c.nodup_keys.sublist (hsub.map Prod.fst)
      have hall_eq : ∀ k ∈ (c.constraints.filter (fun kv => decide (kv.1 = p.length))).map Prod.fst,
          k = p.length := by
        intro k hk
        rcases List.mem_map.mp hk with ⟨kv, hkv, rfl⟩
        exact of_decide_eq_true (List.mem_filter.mp hkv).2
      cases hlist : (c.constraints.filter (fun kv => decide (kv.1 = p.length))).map Prod.fst with
      | nil =>
        have : (c.constraints.filter (fun kv => decide (kv.1 = p.length))).length = 0 := by
          simpa using congrArg List.length hlist
        omega
      | cons a tl =>
        cases tl with
        | nil =>
          have : (c.constraints.filter (fun kv => decide (kv.1 = p.length))).length = 1 := by
            simpa using congrArg List.length hlist
          omega
        | cons b tl' =>
          rw [hlist] at hsub_nd hall_eq
          have ha : a = p.length := hall_eq a (by simp)
          have hb : b = p.length := hall_eq b (by simp)
          have hne : a ≠ b := fun heq => (List.nodup_cons.mp hsub_nd).1 (by simp [heq])
          exact False.elim (hne (ha.trans hb.symm))
    by_cases hzero : (c.constraints.filter (fun kv => decide (kv.1 = p.length))).length = 0
    · have hno : ∀ kv ∈ c.constraints, kv.1 ≠ p.length := by
        intro kv hkv heq
        have hmem : kv ∈ c.constraints.filter (fun kv => decide (kv.1 = p.length)) :=
          List.mem_filter.mpr ⟨hkv, decide_eq_true heq⟩
        have hpos : 0 < (c.constraints.filter (fun kv => decide (kv.1 = p.length))).length :=
          List.length_pos_of_mem hmem
        omega
      have hcF : prefixConsistent (p ++ [false]) c = true := by
        rw [hcons_ext false, hpc']
        simp only [Bool.true_and, List.all_eq_true]
        intro kv hkv
        simp [hno kv hkv]
      have hcT : prefixConsistent (p ++ [true]) c = true := by
        rw [hcons_ext true, hpc']
        simp only [Bool.true_and, List.all_eq_true]
        intro kv hkv
        simp [hno kv hkv]
      have hrem0 : prefixRemCount p c = prefixRemCount (p ++ [false]) c := by omega
      unfold condWeight
      simp only [hcF, hcT, hpc', hrem_eq, hrem0, ↓reduceIte]
      ring
    · have hone : (c.constraints.filter (fun kv => decide (kv.1 = p.length))).length = 1 := by
        omega
      have hne_nil : c.constraints.filter (fun kv => decide (kv.1 = p.length)) ≠ [] := by
        intro hnil; simp [hnil] at hone
      obtain ⟨kv0, hkv0_mem⟩ := List.exists_mem_of_ne_nil _ hne_nil
      have hkv0_in : kv0 ∈ c.constraints := (List.mem_filter.mp hkv0_mem).1
      have hkv0_key : kv0.1 = p.length := of_decide_eq_true (List.mem_filter.mp hkv0_mem).2
      have huniq : ∀ kv ∈ c.constraints, kv.1 = p.length → kv = kv0 := by
        intro kv hkv hkey
        have hmem : kv ∈ c.constraints.filter (fun kv => decide (kv.1 = p.length)) :=
          List.mem_filter.mpr ⟨hkv, decide_eq_true hkey⟩
        cases hf : c.constraints.filter (fun kv => decide (kv.1 = p.length)) with
        | nil => rw [hf] at hmem; cases hmem
        | cons x xs =>
          cases xs with
          | nil =>
            rw [hf] at hmem hkv0_mem
            exact (List.mem_singleton.mp hmem).trans (List.mem_singleton.mp hkv0_mem).symm
          | cons y ys =>
            rw [hf] at hone
            simp at hone
      have hrem1 : prefixRemCount p c = prefixRemCount (p ++ [false]) c + 1 := by omega
      have hcMatch : prefixConsistent (p ++ [kv0.2]) c = true := by
        rw [hcons_ext kv0.2, hpc']
        simp only [Bool.true_and, List.all_eq_true]
        intro kv hkv
        by_cases hkey : kv.1 = p.length
        · have heq := huniq kv hkv hkey
          subst heq
          simp [hkey]
        · simp [hkey]
      have hcMiss : prefixConsistent (p ++ [!kv0.2]) c = false := by
        rw [hcons_ext (!kv0.2), hpc']
        simp only [Bool.true_and]
        apply Bool.eq_false_iff.mpr
        intro hall
        have h' := List.all_eq_true.mp hall kv0 hkv0_in
        simp only [hkv0_key, ↓reduceIte] at h'
        cases hb : kv0.2 <;> simp [hb] at h'
      cases hb : kv0.2 with
      | false =>
        rw [hb] at hcMatch hcMiss
        simp only [Bool.not_false] at hcMiss
        unfold condWeight
        simp only [hcMatch, hcMiss, hpc', hrem1, ↓reduceIte, Bool.false_eq_true, add_zero, pow_succ]
        ring
      | true =>
        rw [hb] at hcMatch hcMiss
        simp only [Bool.not_true] at hcMiss
        unfold condWeight
        simp only [hcMatch, hcMiss, hpc', hrem_eq, hrem1, ↓reduceIte, Bool.false_eq_true, zero_add,
          pow_succ]
        ring

/-- Conditional weight scales by at most `2^|p|` relative to unconditional weight. -/
theorem condWeight_le_pow_mul_weight (p : List Bool) (c : Cylinder) :
    condWeight p c ≤ (2 : ℚ) ^ p.length * c.weight := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton p b ih =>
    have hmart := condWeight_martingale p c
    have hnn_f := condWeight_nonneg (p ++ [false]) c
    have hnn_t := condWeight_nonneg (p ++ [true]) c
    have hstep : condWeight (p ++ [b]) c ≤ 2 * condWeight p c := by
      cases b <;> linarith
    simp only [List.length_append, List.length_singleton, pow_succ]
    linarith

/-- If cylinder `c` covers oracle `A` and `p` is a prefix of `A` longer than all keys of `c`,
then `condWeight p c = 1`. -/
theorem condWeight_eq_one_of_mem {A : Oracle} {c : Cylinder} (hA : c.mem A)
    {p : List Bool} (hp_agree : ∀ i : Nat, (hi : i < p.length) → p[i] = A (natToWord i))
    (hp_long : ∀ kv ∈ c.constraints, kv.1 < p.length) :
    condWeight p c = 1 := by
  unfold condWeight
  have hcons : prefixConsistent p c = true := by
    unfold prefixConsistent
    apply List.all_eq_true.mpr
    intro kv hkv
    have hlt := hp_long kv hkv
    rw [List.getElem?_eq_getElem hlt, hp_agree kv.1 hlt, hA kv hkv]
    simp
  have hrem : prefixRemCount p c = 0 := by
    unfold prefixRemCount
    have hnil : c.constraints.filter (fun kv => decide (p.length ≤ kv.1)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro kv hkv
      have hlt := hp_long kv hkv
      simp [Nat.not_le.mpr hlt]
    simp [hnil]
  simp [hcons, hrem]

/-- Upper bound on all coordinate indices appearing in a list of constraints. -/
def maxKeyBound (l : List (Nat × Bool)) : Nat :=
  l.foldl (fun acc kv => max acc (kv.1 + 1)) 0

/-- Every key in `l` is strictly smaller than `maxKeyBound l`. -/
theorem lt_maxKeyBound {l : List (Nat × Bool)} {kv : Nat × Bool} (hkv : kv ∈ l) :
    kv.1 < maxKeyBound l := by
  have haux : ∀ (xs : List (Nat × Bool)) (init : Nat),
      (∀ x ∈ xs, x.1 < xs.foldl (fun acc y => max acc (y.1 + 1)) init) ∧
      init ≤ xs.foldl (fun acc y => max acc (y.1 + 1)) init := by
    intro xs
    induction xs with
    | nil => intro init; exact ⟨fun _ h => (by cases h), le_refl init⟩
    | cons y ys ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init (y.1 + 1))
      refine ⟨?_, le_trans (le_max_left _ _) h2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) h2)
      · exact h1 x hx'
  exact (haux l 0).1 kv hkv

/-- No dyadic cylinder has Cantor outer measure zero (proved via the `condWeight` martingale). -/
theorem not_hasMeasureZero_cylinder (c₀ : Cylinder) :
    ¬ HasMeasureZero {A : Oracle | c₀.mem A} := by
  intro hzero
  let L : Nat := maxKeyBound c₀.constraints
  have hL : ∀ kv ∈ c₀.constraints, kv.1 < L := fun _ h => lt_maxKeyBound h
  let p₀ : List Bool := List.ofFn (fun i : Fin L =>
    match c₀.constraints.find? (fun kv => kv.1 == i.val) with
    | some kv => kv.2
    | none => false)
  have hp₀_len : p₀.length = L := List.length_ofFn
  have hp₀_c₀ : ∀ kv, (hkv : kv ∈ c₀.constraints) →
      p₀[kv.1]'(by rw [hp₀_len]; exact hL kv hkv) = kv.2 := by
    intro kv hkv
    simp only [p₀, List.getElem_ofFn]
    have hfind : c₀.constraints.find? (fun x => x.1 == kv.1) = some kv := by
      have hsome : (c₀.constraints.find? (fun x => x.1 == kv.1)).isSome :=
        List.find?_isSome.mpr ⟨kv, hkv, by simp⟩
      rcases Option.isSome_iff_exists.mp hsome with ⟨x, hx⟩
      have hx_in : x ∈ c₀.constraints := List.mem_of_find?_eq_some hx
      have hx_key : x.1 = kv.1 := of_decide_eq_true (by simpa using List.find?_some hx)
      have hxe : x = kv := by
        have hnd := c₀.nodup_keys
        rcases List.getElem_of_mem hx_in with ⟨ix, hix, rfl⟩
        rcases List.getElem_of_mem hkv with ⟨ik, hik, hkv_eq⟩
        have hmap_eq : (c₀.constraints.map Prod.fst)[ix]'(by simpa using hix) =
            (c₀.constraints.map Prod.fst)[ik]'(by simpa using hik) := by
          simp [hkv_eq, hx_key]
        have heq_idx : ix = ik := by
          have hfin : (⟨ix, by simpa using hix⟩ : Fin (c₀.constraints.map Prod.fst).length) =
              ⟨ik, by simpa using hik⟩ := (List.nodup_iff_injective_getElem.mp hnd) hmap_eq
          exact congrArg Fin.val hfin
        subst heq_idx
        exact hkv_eq
      rw [hx, hxe]
    simp [hfind]
  obtain ⟨cover, hcov, hsum⟩ := hzero ((1 / 2 : ℚ) ^ (L + 1)) (by positivity)
  have hp₀_bound : ∀ N : Nat,
      (Finset.range N).sum (fun i => condWeight p₀ (cover i)) ≤ 1 / 2 := by
    intro N
    have hle : (Finset.range N).sum (fun i => condWeight p₀ (cover i)) ≤
        (2 : ℚ) ^ L * (Finset.range N).sum (fun i => (cover i).weight) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have := condWeight_le_pow_mul_weight p₀ (cover i)
      rwa [hp₀_len] at this
    have hs := hsum N
    have hpow : (2 : ℚ) ^ L * ((1 / 2 : ℚ) ^ (L + 1)) = 1 / 2 := by
      rw [pow_succ, one_div, inv_pow]
      field_simp
    have hpos : (0 : ℚ) < (2 : ℚ) ^ L := by positivity
    nlinarith
  have hstep : ∀ p : List Bool,
      (∀ N : Nat, (Finset.range N).sum (fun i => condWeight p (cover i)) ≤ 1 / 2) →
      ∃ b : Bool,
        ∀ N : Nat, (Finset.range N).sum (fun i => condWeight (p ++ [b]) (cover i)) ≤ 1 / 2 := by
    intro p hp
    by_contra hboth
    push Not at hboth
    obtain ⟨Nf, hNf⟩ := hboth false
    obtain ⟨Nt, hNt⟩ := hboth true
    let N := max Nf Nt
    have hsumF : (Finset.range N).sum (fun i => condWeight (p ++ [false]) (cover i)) > 1 / 2 :=
      lt_of_lt_of_le hNf (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_left Nf Nt)) (fun _ _ _ => condWeight_nonneg _ _))
    have hsumT : (Finset.range N).sum (fun i => condWeight (p ++ [true]) (cover i)) > 1 / 2 :=
      lt_of_lt_of_le hNt (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_right Nf Nt)) (fun _ _ _ => condWeight_nonneg _ _))
    have hmart : (Finset.range N).sum (fun i => condWeight (p ++ [false]) (cover i)) +
        (Finset.range N).sum (fun i => condWeight (p ++ [true]) (cover i)) =
        2 * (Finset.range N).sum (fun i => condWeight p (cover i)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact condWeight_martingale p (cover i)
    have hpN := hp N
    linarith
  let build : (k : Nat) → {p : List Bool //
      p.length = L + k ∧
      (∀ N : Nat, (Finset.range N).sum (fun i => condWeight p (cover i)) ≤ 1 / 2)} :=
    Nat.rec
      ⟨p₀, by rw [hp₀_len]; simp, hp₀_bound⟩
      (fun k prev =>
        let b := Classical.choose (hstep prev.1 prev.2.2)
        let hb := Classical.choose_spec (hstep prev.1 prev.2.2)
        ⟨prev.1 ++ [b], by simp [prev.2.1]; omega, hb⟩)
  have hbuild_ext : ∀ k : Nat, ∃ b : Bool, (build (k + 1)).1 = (build k).1 ++ [b] := by
    intro k
    exact ⟨Classical.choose (hstep (build k).1 (build k).2.2), rfl⟩
  have hbuild_agree : ∀ k₁ k₂ : Nat, (hle : k₁ ≤ k₂) →
      ∀ i : Nat, (hi : i < (build k₁).1.length) →
        (build k₂).1[i]'(by
          have h1 := (build k₁).2.1
          have h2 := (build k₂).2.1
          rw [h1] at hi; rw [h2]
          exact Nat.lt_of_lt_of_le hi (Nat.add_le_add_left hle L)) =
          (build k₁).1[i]'hi := by
    intro k₁ k₂ hle
    induction hle with
    | refl => intro i _; rfl
    | @step m hkm ih =>
      intro i hi
      rcases hbuild_ext m with ⟨b, hb⟩
      have hlen1 := (build k₁).2.1
      have hlenm := (build m).2.1
      have him : i < (build m).1.length := by
        rw [hlen1] at hi; rw [hlenm]
        exact Nat.lt_of_lt_of_le hi (Nat.add_le_add_left hkm L)
      have h1 : (build (m + 1)).1[i]'(by simp [hb]; omega) = (build m).1[i]'him := by
        simp [hb, List.getElem_append_left him]
      exact h1.trans (ih i hi)
  let A_at : Nat → Bool := fun idx =>
    (build (idx + 1)).1[idx]'(by have := (build (idx + 1)).2.1; omega)
  let A : Oracle := fun w => A_at (wordToNat w)
  have hA_prefix : ∀ k : Nat, ∀ i : Nat, (hi : i < (build k).1.length) →
      (build k).1[i]'hi = A (natToWord i) := by
    intro k i hi
    have hEq : A (natToWord i) = A_at i := congrArg A_at (wordToNat_natToWord i)
    rw [hEq]
    by_cases hle : k ≤ i + 1
    · exact (hbuild_agree k (i + 1) hle i hi).symm
    · exact hbuild_agree (i + 1) k (by omega) i (by have := (build (i + 1)).2.1; omega)
  have hA_c₀ : c₀.mem A := by
    intro kv hkv
    have hlt : kv.1 < L := hL kv hkv
    have h0len : (build 0).1.length = L := by simpa using (build 0).2.1
    have h1 := hA_prefix 0 kv.1 (by omega)
    have h2 : (build 0).1[kv.1]'(by omega) = p₀[kv.1]'(by rw [hp₀_len]; exact hlt) := rfl
    rw [← h1, h2, hp₀_c₀ kv hkv]
  obtain ⟨idx, hidx⟩ := hcov A hA_c₀
  let K : Nat := maxKeyBound (cover idx).constraints
  have hcw1 : condWeight (build K).1 (cover idx) = 1 :=
    condWeight_eq_one_of_mem hidx (hA_prefix K) (fun kv hkv => by
      have hlen := (build K).2.1
      have hlt := lt_maxKeyBound hkv
      omega)
  have hsum_le := (build K).2.2 (idx + 1)
  have hterm_le : condWeight (build K).1 (cover idx) ≤
      (Finset.range (idx + 1)).sum (fun i => condWeight (build K).1 (cover i)) :=
    Finset.single_le_sum (fun i _ => condWeight_nonneg _ _)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  linarith

/-- Cantor space itself does not have measure zero. -/
theorem not_hasMeasureZero_univ : ¬ HasMeasureZero (Set.univ : Set Oracle) := by
  have heq : (Set.univ : Set Oracle) = {A : Oracle | Cylinder.empty.mem A} := by
    ext A; simp
  rw [heq]
  exact not_hasMeasureZero_cylinder Cylinder.empty

/-- Every measure-one predicate is satisfied by at least one oracle in Cantor space. -/
theorem exists_of_hasMeasureOne {Φ : Oracle → Prop} (hΦ : HasMeasureOne Φ) :
    ∃ A : Oracle, Φ A := by
  by_contra h
  push Not at h
  exact not_hasMeasureZero_univ (hasMeasureZero_mono (fun A _ => h A) hΦ)

/-- Cylinder density: every measure-one predicate holds for at least one oracle inside every
dyadic cylinder `c`. -/
theorem exists_in_cylinder_of_hasMeasureOne (c : Cylinder) {Φ : Oracle → Prop}
    (hΦ : HasMeasureOne Φ) : ∃ A : Oracle, c.mem A ∧ Φ A := by
  by_contra h
  push Not at h
  exact not_hasMeasureZero_cylinder c (hasMeasureZero_mono (fun A hA => h A hA) hΦ)

/-- Every measure-one predicate is consistent with every finite set of oracle constraints, and
its negation cannot also have measure one. -/
theorem not_hasMeasureOne_and_not {Φ : Oracle → Prop}
    (h1 : HasMeasureOne Φ) (h2 : HasMeasureOne (fun A => ¬ Φ A)) : False := by
  obtain ⟨A, hA1, hA2⟩ := exists_of_hasMeasureOne (hasMeasureOne_and h1 h2)
  exact hA2 hA1

/-! ## Section 3: Polynomial Clocks and Concrete Syntactic Oracle Machines -/

/-- Explicit polynomial time/space bound `c * (n + 1)^d + c`. -/
structure PolyBound where
  -- Leading and constant coefficient `c`.
  c : Nat
  -- Degree `d`.
  d : Nat
  deriving DecidableEq, Repr

/-- Evaluate a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.c * (n + 1) ^ p.d + p.c

/-- `PolyBound.eval` is monotone in input length `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    p.eval n₁ ≤ p.eval n₂ := by
  unfold PolyBound.eval
  have hpow : (n₁ + 1) ^ p.d ≤ (n₂ + 1) ^ p.d := Nat.pow_le_pow_left (Nat.succ_le_succ h) p.d
  exact Nat.add_le_add_right (Nat.mul_le_mul_left p.c hpow) p.c

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Upper-bounding sum of two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound := ⟨p.c + q.c, max p.d q.d⟩

/-- `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.eval PolyBound.add
  have hp : (n + 1) ^ p.d ≤ (n + 1) ^ max p.d q.d :=
    Nat.pow_le_pow_right (by omega) (le_max_left p.d q.d)
  have hq : (n + 1) ^ q.d ≤ (n + 1) ^ max p.d q.d :=
    Nat.pow_le_pow_right (by omega) (le_max_right p.d q.d)
  have h1 : p.c * (n + 1) ^ p.d ≤ p.c * (n + 1) ^ max p.d q.d := Nat.mul_le_mul_left _ hp
  have h2 : q.c * (n + 1) ^ q.d ≤ q.c * (n + 1) ^ max p.d q.d := Nat.mul_le_mul_left _ hq
  dsimp only
  rw [Nat.add_mul]
  omega

/-- Constant scaling of a `PolyBound`. -/
def PolyBound.scale (k : Nat) (p : PolyBound) : PolyBound := ⟨k * p.c, p.d⟩

/-- `k * p.eval n = (p.scale k).eval n`. -/
theorem PolyBound.eval_scale (k : Nat) (p : PolyBound) (n : Nat) :
    (p.scale k).eval n = k * p.eval n := by
  unfold PolyBound.scale PolyBound.eval
  ring

/-- Upper-bounding product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound := ⟨(p.c + 1) * (q.c + 1) * 4, p.d + q.d⟩

/-- `(p.eval n) * (q.eval n) ≤ (p.mul q).eval n`. -/
theorem PolyBound.le_mul (p q : PolyBound) (n : Nat) :
    p.eval n * q.eval n ≤ (p.mul q).eval n := by
  unfold PolyBound.eval PolyBound.mul
  have h1 : 1 ≤ (n + 1) ^ p.d := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (n + 1) ^ q.d := Nat.one_le_pow _ _ (by omega)
  have hp : p.c * (n + 1) ^ p.d + p.c ≤ 2 * (p.c + 1) * (n + 1) ^ p.d := by nlinarith
  have hq : q.c * (n + 1) ^ q.d + q.c ≤ 2 * (q.c + 1) * (n + 1) ^ q.d := by nlinarith
  have hprod : (p.c * (n + 1) ^ p.d + p.c) * (q.c * (n + 1) ^ q.d + q.c) ≤
      (2 * (p.c + 1) * (n + 1) ^ p.d) * (2 * (q.c + 1) * (n + 1) ^ q.d) :=
    Nat.mul_le_mul hp hq
  rw [pow_add]
  nlinarith

/-- Composition upper bound `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.c * (2 * q.c + 1) ^ p.d + p.c, p.d * q.d⟩

/-- Composition upper bound lemma. -/
theorem PolyBound.le_comp (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.eval PolyBound.comp
  dsimp only
  have hq1 : 1 ≤ (n + 1) ^ q.d := Nat.one_le_pow _ _ (by omega)
  have hq_le : q.eval n + 1 ≤ (2 * q.c + 1) * (n + 1) ^ q.d := by
    unfold PolyBound.eval
    nlinarith
  have hpow : (q.eval n + 1) ^ p.d ≤ ((2 * q.c + 1) * (n + 1) ^ q.d) ^ p.d :=
    Nat.pow_le_pow_left hq_le p.d
  rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm q.d p.d] at hpow
  have h1 : p.c * (q.eval n + 1) ^ p.d ≤ p.c * ((2 * q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d)) :=
    Nat.mul_le_mul_left p.c hpow
  have h2 : 1 ≤ (n + 1) ^ (p.d * q.d) := Nat.one_le_pow _ _ (by omega)
  have h3 : p.c * (2 * q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d) =
      p.c * ((2 * q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d)) := by ring
  have h4 : p.c ≤ p.c * (n + 1) ^ (p.d * q.d) := Nat.le_mul_of_pos_right p.c (by omega)
  change p.c * (q.eval n + 1) ^ p.d + p.c ≤
      (p.c * (2 * q.c + 1) ^ p.d + p.c) * (n + 1) ^ (p.d * q.d) +
        (p.c * (2 * q.c + 1) ^ p.d + p.c)
  rw [Nat.add_mul, h3]
  omega

/-- Elementary exponential-beats-monomial inequality: for every `d`, eventually `(n + 1)^d < 2^n`. -/
theorem exists_pow_lt_two_pow (c d : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, c * (n + 1) ^ d + c < 2 ^ n := by
  have hquad : ∀ m : Nat, m ≥ 4 → m * m ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      have : 2 * k + 1 ≤ k * k := by nlinarith
      nlinarith
  let t := max 4 (c + d + 2)
  refine ⟨2 * t * (d + 2), fun n hn => ?_⟩
  let q := n / (d + 2)
  have hq_ge : 2 * t ≤ q := by
    have : 2 * t * (d + 2) ≤ n := hn
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr this
  have hq_mul : q * (d + 2) ≤ n := Nat.div_mul_le_self n (d + 2)
  have hn_le_q : n + 1 ≤ (d + 2) * (q + 1) := by
    have hrem : (d + 2) * q + n % (d + 2) = n := Nat.div_add_mod n (d + 2)
    have hmod : n % (d + 2) < d + 2 := Nat.mod_lt n (by omega)
    nlinarith
  have hd2_le : d + 2 ≤ q := by omega
  have hq1_le : (d + 2) * (q + 1) ≤ (q + 1) * (q + 1) := Nat.mul_le_mul_right _ (by omega)
  have hq1_pow : (q + 1) * (q + 1) ≤ 2 ^ (q + 1) := hquad (q + 1) (by omega)
  have hstep1 : n + 1 ≤ 2 ^ (q + 1) := le_trans hn_le_q (le_trans hq1_le hq1_pow)
  have hpow_d : (n + 1) ^ d ≤ 2 ^ ((q + 1) * d) := by
    calc (n + 1) ^ d ≤ (2 ^ (q + 1)) ^ d := Nat.pow_le_pow_left hstep1 d
      _ = 2 ^ ((q + 1) * d) := (Nat.pow_mul 2 (q + 1) d).symm
  have hc_lt : 2 * c + 1 < 2 ^ (2 * q - d) := by
    have h1 : 2 * c + 1 < 2 * q - d := by omega
    have h2 : 2 * q - d < 2 ^ (2 * q - d) := Nat.lt_two_pow_self
    exact lt_trans h1 h2
  have hexp : (q + 1) * d + (2 * q - d) ≤ n := by
    have hdq : d ≤ 2 * q := by omega
    have hsub : (q + 1) * d + (2 * q - d) = q * (d + 2) := by
      have : (q + 1) * d + (2 * q - d) + d = q * (d + 2) + d := by
        have h1 : (2 * q - d) + d = 2 * q := Nat.sub_add_cancel hdq
        linarith
      omega
    omega
  have hpow_le : 2 ^ ((q + 1) * d) * 2 ^ (2 * q - d) ≤ 2 ^ n := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) hexp
  have h1_le : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have htot : c * (n + 1) ^ d + c < (2 * c + 1) * (n + 1) ^ d := by nlinarith
  have hmul1 : (2 * c + 1) * (n + 1) ^ d ≤ (2 * c + 1) * 2 ^ ((q + 1) * d) :=
    Nat.mul_le_mul_left _ hpow_d
  have hmul2 : (2 * c + 1) * 2 ^ ((q + 1) * d) < 2 ^ (2 * q - d) * 2 ^ ((q + 1) * d) :=
    Nat.mul_lt_mul_of_pos_right hc_lt (Nat.two_pow_pos _)
  have hmul3 : 2 ^ (2 * q - d) * 2 ^ ((q + 1) * d) = 2 ^ ((q + 1) * d) * 2 ^ (2 * q - d) :=
    Nat.mul_comm _ _
  omega

/-- Every `PolyBound` is eventually strictly dominated by `2 ^ n`. -/
theorem PolyBound.exists_lt_two_pow (p : PolyBound) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, p.eval n < 2 ^ n :=
  exists_pow_lt_two_pow p.c p.d

/-- Syntactic AST for concrete clocked polynomial-time oracle programs operating on binary words.
Each evaluation step consumes fuel and preserves a strict linear upper bound on intermediate
word lengths and oracle query lengths. -/
inductive OracleTerm : Type where
  -- Read word register `i` from the local environment (`[]` if out of bounds).
  | var (i : Nat)
  -- Emit a fixed binary word literal.
  | constWord (w : Word)
  -- Prepend bit `b` to the word returned by `e`.
  | consBit (b : Bool) (e : OracleTerm)
  -- Drop the leading bit of the word returned by `e` (`[]` on `[]`).
  | tailWord (e : OracleTerm)
  -- Extract the leading bit as a singleton word (`[]` on `[]`).
  | headWord (e : OracleTerm)
  -- Word equality test returning `[true]` if equal and `[]` otherwise.
  | eqWord (e₁ e₂ : OracleTerm)
  -- Conditional branch testing non-emptiness of `c`.
  | ite (c t e : OracleTerm)
  -- Local `let` binding pushing `e₁`'s result onto the front of the environment for `e₂`.
  | letIn (e₁ e₂ : OracleTerm)
  -- Adaptive oracle query: evaluate `e` to `q`, query `A q`, and record `q` in the query trace.
  | query (e : OracleTerm)
  -- Subroutine invocation: evaluate `sub` in the clean 2-word environment `[v₁, v₂]`.
  | call2 (e₁ e₂ sub : OracleTerm)
  -- Emit `List.replicate (p.eval |v|) false` consuming `p.eval |v| + 1` units of fuel.
  | repFalse (p : PolyBound) (e : OracleTerm)
  -- Bounded two-accumulator loop iterating `|cnt|` times over `step1` and `step2`.
  | iter2 (cnt init1 init2 step1 step2 : OracleTerm)
  deriving DecidableEq, Repr

/-- Maximum length of any word in an environment list. -/
def maxEnvLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxEnvLen ws)

/-- Indexing into `env` yields a word of length at most `maxEnvLen env`. -/
theorem getD_length_le_maxEnvLen : ∀ (env : List Word) (i : Nat),
    (env.getD i []).length ≤ maxEnvLen env
  | [], _ => by simp [maxEnvLen]
  | w :: ws, 0 => by simp [maxEnvLen]
  | w :: ws, i + 1 => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, maxEnvLen]
    exact le_trans (getD_length_le_maxEnvLen ws i) (le_max_right _ _)

/-- Maximum constant-literal length appearing inside an `OracleTerm` (at least `1`). -/
def maxConstLen : OracleTerm → Nat
  | .var _ => 1
  | .constWord w => max 1 w.length
  | .consBit _ e => maxConstLen e
  | .tailWord e => maxConstLen e
  | .headWord e => maxConstLen e
  | .eqWord e₁ e₂ => max (maxConstLen e₁) (maxConstLen e₂)
  | .ite c t e => max (maxConstLen c) (max (maxConstLen t) (maxConstLen e))
  | .letIn e₁ e₂ => max (maxConstLen e₁) (maxConstLen e₂)
  | .query e => maxConstLen e
  | .call2 e₁ e₂ sub => max (maxConstLen e₁) (max (maxConstLen e₂) (maxConstLen sub))
  | .repFalse _ e => maxConstLen e
  | .iter2 cnt i1 i2 s1 s2 =>
      max (maxConstLen cnt)
        (max (maxConstLen i1) (max (maxConstLen i2) (max (maxConstLen s1) (maxConstLen s2))))

/-- `maxConstLen` is always at least `1`. -/
theorem one_le_maxConstLen : ∀ t : OracleTerm, 1 ≤ maxConstLen t
  | .var _ => le_refl 1
  | .constWord _ => le_max_left 1 _
  | .consBit _ e => one_le_maxConstLen e
  | .tailWord e => one_le_maxConstLen e
  | .headWord e => one_le_maxConstLen e
  | .eqWord e₁ _ => le_trans (one_le_maxConstLen e₁) (le_max_left _ _)
  | .ite c _ _ => le_trans (one_le_maxConstLen c) (le_max_left _ _)
  | .letIn e₁ _ => le_trans (one_le_maxConstLen e₁) (le_max_left _ _)
  | .query e => one_le_maxConstLen e
  | .call2 e₁ _ _ => le_trans (one_le_maxConstLen e₁) (le_max_left _ _)
  | .repFalse _ e => one_le_maxConstLen e
  | .iter2 cnt _ _ _ _ => le_trans (one_le_maxConstLen cnt) (le_max_left _ _)

mutual
/-- Operational step-clocked evaluator for `OracleTerm`, returning
`(output_word, query_trace, remaining_fuel)`. -/
def evalTerm (A : Oracle) : Nat → List Word → OracleTerm → Option (Word × List Word × Nat)
  | 0, _, _ => none
  | fuel + 1, env, .var i => some (env.getD i [], [], fuel)
  | fuel + 1, _, .constWord w => some (w, [], fuel)
  | fuel + 1, env, .consBit b e =>
      match evalTerm A fuel env e with
      | none => none
      | some (v, tr, f') => some (b :: v, tr, min f' fuel)
  | fuel + 1, env, .tailWord e =>
      match evalTerm A fuel env e with
      | none => none
      | some (v, tr, f') => some (v.tail, tr, min f' fuel)
  | fuel + 1, env, .headWord e =>
      match evalTerm A fuel env e with
      | none => none
      | some (v, tr, f') => some (match v with | [] => [] | b :: _ => [b], tr, min f' fuel)
  | fuel + 1, env, .eqWord e₁ e₂ =>
      match evalTerm A fuel env e₁ with
      | none => none
      | some (v₁, tr₁, f₁) =>
          match evalTerm A (min f₁ fuel) env e₂ with
          | none => none
          | some (v₂, tr₂, f₂) =>
              some (if v₁ == v₂ then [true] else [], tr₁ ++ tr₂, min f₂ (min f₁ fuel))
  | fuel + 1, env, .ite c t e =>
      match evalTerm A fuel env c with
      | none => none
      | some (vc, trc, fc) =>
          match evalTerm A (min fc fuel) env (if vc.isEmpty then e else t) with
          | none => none
          | some (v, tr, f') => some (v, trc ++ tr, min f' (min fc fuel))
  | fuel + 1, env, .letIn e₁ e₂ =>
      match evalTerm A fuel env e₁ with
      | none => none
      | some (v₁, tr₁, f₁) =>
          match evalTerm A (min f₁ fuel) (v₁ :: env) e₂ with
          | none => none
          | some (v₂, tr₂, f₂) => some (v₂, tr₁ ++ tr₂, min f₂ (min f₁ fuel))
  | fuel + 1, env, .query e =>
      match evalTerm A fuel env e with
      | none => none
      | some (q, tr, f') =>
          some (if A q then [true] else [], tr ++ [q], min f' fuel)
  | fuel + 1, env, .call2 e₁ e₂ sub =>
      match evalTerm A fuel env e₁ with
      | none => none
      | some (v₁, tr₁, f₁) =>
          match evalTerm A (min f₁ fuel) env e₂ with
          | none => none
          | some (v₂, tr₂, f₂) =>
              match evalTerm A (min f₂ (min f₁ fuel)) [v₁, v₂] sub with
              | none => none
              | some (v₃, tr₃, f₃) =>
                  some (v₃, tr₁ ++ tr₂ ++ tr₃, min f₃ (min f₂ (min f₁ fuel)))
  | fuel + 1, env, .repFalse p e =>
      match evalTerm A fuel env e with
      | none => none
      | some (v, tr, f') =>
          let k := p.eval v.length
          if k + 1 ≤ min f' fuel then
            some (List.replicate k false, tr, min f' fuel - (k + 1))
          else
            none
  | fuel + 1, env, .iter2 cnt i1 i2 s1 s2 =>
      match evalTerm A fuel env cnt with
      | none => none
      | some (vc, trc, fc) =>
          match evalTerm A (min fc fuel) env i1 with
          | none => none
          | some (v1, tr1, f1) =>
              match evalTerm A (min f1 (min fc fuel)) env i2 with
              | none => none
              | some (v2, tr2, f2) =>
                  evalIter2 A (min f2 (min f1 (min fc fuel))) env s1 s2 vc v1 v2
                    (trc ++ tr1 ++ tr2)
termination_by fuel => fuel
decreasing_by all_goals omega

/-- Operational loop evaluator for `OracleTerm.iter2`. -/
def evalIter2 (A : Oracle) : Nat → List Word → OracleTerm → OracleTerm →
    Word → Word → Word → List Word → Option (Word × List Word × Nat)
  | fuel, _, _, _, [], a1, _, tr => some (a1, tr, fuel)
  | 0, _, _, _, _ :: _, _, _, _ => none
  | fuel + 1, env, s1, s2, b :: vc', a1, a2, tr =>
      match evalTerm A fuel (a1 :: a2 :: (b :: vc') :: env) s1 with
      | none => none
      | some (a1', tr1, f1) =>
          match evalTerm A (min f1 fuel) (a1 :: a2 :: (b :: vc') :: env) s2 with
          | none => none
          | some (a2', tr2, f2) =>
              evalIter2 A (min f2 (min f1 fuel)) env s1 s2 vc' a1' a2' (tr ++ tr1 ++ tr2)
termination_by fuel => fuel
decreasing_by all_goals omega
end

/-- Remaining fuel never exceeds initial fuel for `evalTerm` and `evalIter2`. -/
theorem evalTerm_and_iter_rem_le (A : Oracle) :
    ∀ fuel : Nat,
      (∀ env t v tr rem, evalTerm A fuel env t = some (v, tr, rem) → rem ≤ fuel) ∧
      (∀ env s1 s2 vc a1 a2 tr0 v tr rem,
        evalIter2 A fuel env s1 s2 vc a1 a2 tr0 = some (v, tr, rem) → rem ≤ fuel) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    constructor
    · intro env t v tr rem hev
      cases fuel with
      | zero => simp [evalTerm] at hev
      | succ fuel =>
        cases t <;> simp only [evalTerm] at hev
        all_goals
          try (simp only [Option.some.injEq, Prod.mk.injEq] at hev; omega)
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          cases h2 : evalTerm A _ env _ <;> rw [h2] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          cases h2 : evalTerm A _ env _ <;> rw [h2] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          cases h2 : evalTerm A _ _ _ <;> rw [h2] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          cases h2 : evalTerm A _ env _ <;> rw [h2] at hev <;> simp at hev
          cases h3 : evalTerm A _ _ _ <;> rw [h3] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            split_ifs at hev
            simp only [Option.some.injEq, Prod.mk.injEq] at hev; omega
        · cases hc : evalTerm A fuel env _ <;> rw [hc] at hev <;> simp at hev
          cases hi1 : evalTerm A _ env _ <;> rw [hi1] at hev <;> simp at hev
          cases hi2 : evalTerm A _ env _ <;> rw [hi2] at hev <;> simp at hev
          have h := (ih _ (by omega)).2 _ _ _ _ _ _ _ _ _ _ hev
          omega
    · intro env s1 s2 vc a1 a2 tr0 v tr rem hev
      cases vc with
      | nil => simp [evalIter2] at hev; omega
      | cons b vc' =>
        cases fuel with
        | zero => simp [evalIter2] at hev
        | succ fuel =>
          simp only [evalIter2] at hev
          cases h1 : evalTerm A fuel _ s1 <;> rw [h1] at hev <;> simp at hev
          cases h2 : evalTerm A _ _ s2 <;> rw [h2] at hev <;> simp at hev
          have h := (ih _ (by omega)).2 _ _ _ _ _ _ _ _ _ _ hev
          omega

/-- Remaining fuel never exceeds initial fuel for `evalTerm`. -/
theorem evalTerm_rem_le {A : Oracle} {fuel : Nat} {env : List Word} {t : OracleTerm}
    {v : Word} {tr : List Word} {rem : Nat}
    (h : evalTerm A fuel env t = some (v, tr, rem)) : rem ≤ fuel :=
  (evalTerm_and_iter_rem_le A fuel).1 env t v tr rem h

/-- Fuel monotonicity for `evalTerm` and `evalIter2`: adding extra fuel shifts remaining fuel
by the exact surplus while preserving output and query trace. -/
theorem evalTerm_and_iter_fuel_mono (A : Oracle) :
    ∀ fuel : Nat,
      (∀ d env t v tr rem, evalTerm A fuel env t = some (v, tr, rem) →
        evalTerm A (fuel + d) env t = some (v, tr, rem + d)) ∧
      (∀ d env s1 s2 vc a1 a2 tr0 v tr rem,
        evalIter2 A fuel env s1 s2 vc a1 a2 tr0 = some (v, tr, rem) →
        evalIter2 A (fuel + d) env s1 s2 vc a1 a2 tr0 = some (v, tr, rem + d)) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    constructor
    · intro d env t v tr rem hev
      cases fuel with
      | zero => simp [evalTerm] at hev
      | succ fuel =>
        have hadd : fuel + 1 + d = (fuel + d) + 1 := by omega
        rw [hadd]
        cases t with
        | var i =>
          simp only [evalTerm, Option.some.injEq, Prod.mk.injEq] at hev ⊢
          rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
        | constWord w =>
          simp only [evalTerm, Option.some.injEq, Prod.mk.injEq] at hev ⊢
          rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
        | consBit b e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            simp only [Option.some.injEq, Prod.mk.injEq] at hev
            have hf1 := evalTerm_rem_le h1
            have h1' := (ih fuel (by omega)).1 d env e v1 tr1 f1 h1
            rw [h1']; dsimp only; simp only [Option.some.injEq, Prod.mk.injEq]
            rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
        | tailWord e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            simp only [Option.some.injEq, Prod.mk.injEq] at hev
            have hf1 := evalTerm_rem_le h1
            have h1' := (ih fuel (by omega)).1 d env e v1 tr1 f1 h1
            rw [h1']; dsimp only; simp only [Option.some.injEq, Prod.mk.injEq]
            rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
        | headWord e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            simp only [Option.some.injEq, Prod.mk.injEq] at hev
            have hf1 := evalTerm_rem_le h1
            have h1' := (ih fuel (by omega)).1 d env e v1 tr1 f1 h1
            rw [h1']; dsimp only; simp only [Option.some.injEq, Prod.mk.injEq]
            rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
        | eqWord e₁ e₂ =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e₁ with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 env e₂ with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; dsimp only at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              have hf2 := evalTerm_rem_le h2
              have h1' := (ih fuel (by omega)).1 d env e₁ v1 tr1 f1 h1
              have h2' := (ih f1 (by omega)).1 d env e₂ v2 tr2 f2 h2
              rw [h1']; dsimp only
              rw [Nat.min_eq_left (show f1 + d ≤ fuel + d by omega), h2']; dsimp only
              simp only [Option.some.injEq, Prod.mk.injEq]
              rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
        | ite c t e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env c with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨vc, trc, fc⟩
            rw [h1] at hev; dsimp only at hev
            have hfc := evalTerm_rem_le h1
            rw [Nat.min_eq_left hfc] at hev
            cases h2 : evalTerm A fc env (if vc.isEmpty then e else t) with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; dsimp only at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              have hf2 := evalTerm_rem_le h2
              have h1' := (ih fuel (by omega)).1 d env c vc trc fc h1
              have h2' := (ih fc (by omega)).1 d env (if vc.isEmpty then e else t) v2 tr2 f2 h2
              rw [h1']; dsimp only
              rw [Nat.min_eq_left (show fc + d ≤ fuel + d by omega), h2']; dsimp only
              simp only [Option.some.injEq, Prod.mk.injEq]
              rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
        | letIn e₁ e₂ =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e₁ with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 (v1 :: env) e₂ with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; dsimp only at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              have hf2 := evalTerm_rem_le h2
              have h1' := (ih fuel (by omega)).1 d env e₁ v1 tr1 f1 h1
              have h2' := (ih f1 (by omega)).1 d (v1 :: env) e₂ v2 tr2 f2 h2
              rw [h1']; dsimp only
              rw [Nat.min_eq_left (show f1 + d ≤ fuel + d by omega), h2']; dsimp only
              simp only [Option.some.injEq, Prod.mk.injEq]
              rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
        | query e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨q, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            simp only [Option.some.injEq, Prod.mk.injEq] at hev
            have hf1 := evalTerm_rem_le h1
            have h1' := (ih fuel (by omega)).1 d env e q tr1 f1 h1
            rw [h1']; dsimp only; simp only [Option.some.injEq, Prod.mk.injEq]
            rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
        | call2 e₁ e₂ sub =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e₁ with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 env e₂ with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; dsimp only at hev
              have hf2 := evalTerm_rem_le h2
              rw [Nat.min_eq_left hf2] at hev
              cases h3 : evalTerm A f2 [v1, v2] sub with
              | none => rw [h3] at hev; cases hev
              | some r3 =>
                rcases r3 with ⟨v3, tr3, f3⟩
                rw [h3] at hev; dsimp only at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                have hf3 := evalTerm_rem_le h3
                have h1' := (ih fuel (by omega)).1 d env e₁ v1 tr1 f1 h1
                have h2' := (ih f1 (by omega)).1 d env e₂ v2 tr2 f2 h2
                have h3' := (ih f2 (by omega)).1 d [v1, v2] sub v3 tr3 f3 h3
                rw [h1']; dsimp only
                rw [Nat.min_eq_left (show f1 + d ≤ fuel + d by omega), h2']; dsimp only
                rw [Nat.min_eq_left (show f2 + d ≤ f1 + d by omega), h3']; dsimp only
                simp only [Option.some.injEq, Prod.mk.injEq]
                rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
        | repFalse p e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            have h1' := (ih fuel (by omega)).1 d env e v1 tr1 f1 h1
            rw [h1']; dsimp only
            rw [Nat.min_eq_left (show f1 + d ≤ fuel + d by omega)]
            split_ifs at hev with hk
            have hk' : p.eval v1.length + 1 ≤ f1 + d := by omega
            simp only [hk', ↓reduceIte]
            simp only [Option.some.injEq, Prod.mk.injEq] at hev ⊢
            rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
        | iter2 cnt i1 i2 s1 s2 =>
          simp only [evalTerm] at hev ⊢
          cases hc : evalTerm A fuel env cnt with
          | none => rw [hc] at hev; cases hev
          | some rc =>
            rcases rc with ⟨vc, trc, fc⟩
            rw [hc] at hev; dsimp only at hev
            have hfc := evalTerm_rem_le hc
            rw [Nat.min_eq_left hfc] at hev
            cases hi1 : evalTerm A fc env i1 with
            | none => rw [hi1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              rw [hi1] at hev; dsimp only at hev
              have hf1 := evalTerm_rem_le hi1
              rw [Nat.min_eq_left hf1] at hev
              cases hi2 : evalTerm A f1 env i2 with
              | none => rw [hi2] at hev; cases hev
              | some r2 =>
                rcases r2 with ⟨v2, tr2, f2⟩
                rw [hi2] at hev; dsimp only at hev
                have hf2 := evalTerm_rem_le hi2
                rw [Nat.min_eq_left hf2] at hev
                have hc' := (ih fuel (by omega)).1 d env cnt vc trc fc hc
                have hi1' := (ih fc (by omega)).1 d env i1 v1 tr1 f1 hi1
                have hi2' := (ih f1 (by omega)).1 d env i2 v2 tr2 f2 hi2
                have hit' := (ih f2 (by omega)).2 d env s1 s2 vc v1 v2
                  (trc ++ tr1 ++ tr2) v tr rem hev
                rw [hc']; dsimp only
                rw [Nat.min_eq_left (show fc + d ≤ fuel + d by omega), hi1']; dsimp only
                rw [Nat.min_eq_left (show f1 + d ≤ fc + d by omega), hi2']; dsimp only
                rw [Nat.min_eq_left (show f2 + d ≤ f1 + d by omega)]
                exact hit'
    · intro d env s1 s2 vc a1 a2 tr0 v tr rem hev
      cases vc with
      | nil =>
        simp only [evalIter2, Option.some.injEq, Prod.mk.injEq] at hev ⊢
        rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
      | cons b vc' =>
        cases fuel with
        | zero => simp [evalIter2] at hev
        | succ fuel =>
          have hadd : fuel + 1 + d = (fuel + d) + 1 := by omega
          rw [hadd]
          simp only [evalIter2] at hev ⊢
          cases h1 : evalTerm A fuel (a1 :: a2 :: (b :: vc') :: env) s1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨a1', tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 (a1 :: a2 :: (b :: vc') :: env) s2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨a2', tr2, f2⟩
              rw [h2] at hev; dsimp only at hev
              have hf2 := evalTerm_rem_le h2
              rw [Nat.min_eq_left hf2] at hev
              have h1' := (ih fuel (by omega)).1 d _ s1 a1' tr1 f1 h1
              have h2' := (ih f1 (by omega)).1 d _ s2 a2' tr2 f2 h2
              have hit' := (ih f2 (by omega)).2 d env s1 s2 vc' a1' a2'
                (tr0 ++ tr1 ++ tr2) v tr rem hev
              rw [h1']; dsimp only
              rw [Nat.min_eq_left (show f1 + d ≤ fuel + d by omega), h2']; dsimp only
              rw [Nat.min_eq_left (show f2 + d ≤ f1 + d by omega)]
              exact hit'

/-- Fuel monotonicity for `evalTerm`. -/
theorem evalTerm_fuel_mono {A : Oracle} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {env : List Word} {t : OracleTerm} {v : Word} {tr : List Word} {rem : Nat}
    (h : evalTerm A fuel env t = some (v, tr, rem)) :
    evalTerm A fuel' env t = some (v, tr, rem + (fuel' - fuel)) := by
  have heq := (evalTerm_and_iter_fuel_mono A fuel).1 (fuel' - fuel) env t v tr rem h
  rwa [show fuel + (fuel' - fuel) = fuel' by omega] at heq

/-- Combined query-count and linear word/query-length invariant for `evalTerm` and `evalIter2`. -/
theorem evalTerm_and_iter_bounds (A : Oracle) :
    ∀ fuel : Nat,
      (∀ env t v tr rem, evalTerm A fuel env t = some (v, tr, rem) →
        tr.length ≤ fuel - rem ∧
        v.length ≤ max (maxEnvLen env) (maxConstLen t) + (fuel - rem) ∧
        ∀ q ∈ tr, q.length ≤ max (maxEnvLen env) (maxConstLen t) + (fuel - rem)) ∧
      (∀ env s1 s2 vc a1 a2 tr0 v tr rem,
        evalIter2 A fuel env s1 s2 vc a1 a2 tr0 = some (v, tr, rem) →
        tr.length ≤ tr0.length + (fuel - rem) ∧
        v.length ≤ max (max (maxEnvLen env) (max vc.length (max a1.length a2.length)))
          (max (maxConstLen s1) (maxConstLen s2)) + (fuel - rem) ∧
        ∀ q ∈ tr, q ∈ tr0 ∨
          q.length ≤ max (max (maxEnvLen env) (max vc.length (max a1.length a2.length)))
            (max (maxConstLen s1) (maxConstLen s2)) + (fuel - rem)) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    constructor
    · intro env t v tr rem hev
      cases fuel with
      | zero => simp [evalTerm] at hev
      | succ fuel =>
        cases t with
        | var i =>
          simp only [evalTerm, Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          refine ⟨by simp, ?_, fun _ h => by cases h⟩
          have := getD_length_le_maxEnvLen env i
          omega
        | constWord w =>
          simp only [evalTerm, Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          refine ⟨by simp, ?_, fun _ h => by cases h⟩
          simp only [maxConstLen]
          omega
        | consBit b e =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e with
          | none => simp [h1] at hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            simp only [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            obtain ⟨htr, hv, hq⟩ := (ih fuel (by omega)).1 env e v1 tr1 f1 h1
            simp only [maxConstLen, List.length_cons, Nat.min_eq_left hf1]
            exact ⟨by omega, by omega, fun q hqm => by have := hq q hqm; omega⟩
        | tailWord e =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e with
          | none => simp [h1] at hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            simp only [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            obtain ⟨htr, hv, hq⟩ := (ih fuel (by omega)).1 env e v1 tr1 f1 h1
            simp only [maxConstLen, List.length_tail, Nat.min_eq_left hf1]
            exact ⟨by omega, by omega, fun q hqm => by have := hq q hqm; omega⟩
        | headWord e =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e with
          | none => simp [h1] at hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            simp only [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            obtain ⟨htr, hv, hq⟩ := (ih fuel (by omega)).1 env e v1 tr1 f1 h1
            have h1c := one_le_maxConstLen e
            simp only [maxConstLen, Nat.min_eq_left hf1]
            refine ⟨by omega, ?_, fun q hqm => by have := hq q hqm; omega⟩
            cases v1 with
            | nil => simp
            | cons _ _ => simp; omega
        | eqWord e₁ e₂ =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e₁ with
          | none => simp [h1] at hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            simp only [h1] at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 env e₂ with
            | none => simp [h2] at hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              simp only [h2] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hf2 := evalTerm_rem_le h2
              obtain ⟨htr1, _, hq1⟩ := (ih fuel (by omega)).1 env e₁ v1 tr1 f1 h1
              obtain ⟨htr2, _, hq2⟩ := (ih f1 (by omega)).1 env e₂ v2 tr2 f2 h2
              have h1c := one_le_maxConstLen e₁
              simp only [maxConstLen, List.length_append, Nat.min_eq_left hf2]
              refine ⟨by omega, ?_, fun q hqm => ?_⟩
              · split_ifs
                · simp; omega
                · simp
              · rcases List.mem_append.mp hqm with hqm | hqm
                · have := hq1 q hqm; omega
                · have := hq2 q hqm; omega
        | ite c t e =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env c with
          | none => simp [h1] at hev
          | some r1 =>
            rcases r1 with ⟨vc, trc, fc⟩
            simp only [h1] at hev
            have hfc := evalTerm_rem_le h1
            rw [Nat.min_eq_left hfc] at hev
            cases h2 : evalTerm A fc env (if vc.isEmpty then e else t) with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              simp only [h2] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hf2 := evalTerm_rem_le h2
              obtain ⟨htr1, _, hq1⟩ := (ih fuel (by omega)).1 env c vc trc fc h1
              obtain ⟨htr2, hv2, hq2⟩ := (ih fc (by omega)).1 env _ v2 tr2 f2 h2
              have hmc : maxConstLen (if vc.isEmpty then e else t) ≤
                  maxConstLen (.ite c t e) := by
                simp only [maxConstLen]; split_ifs <;> omega
              simp only [List.length_append, Nat.min_eq_left hf2]
              refine ⟨by omega, by omega, fun q hqm => ?_⟩
              rcases List.mem_append.mp hqm with hqm | hqm
              · have := hq1 q hqm; simp only [maxConstLen]; omega
              · have := hq2 q hqm; omega
        | letIn e₁ e₂ =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e₁ with
          | none => simp [h1] at hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            simp only [h1] at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 (v1 :: env) e₂ with
            | none => simp [h2] at hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              simp only [h2] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hf2 := evalTerm_rem_le h2
              obtain ⟨htr1, hv1, hq1⟩ := (ih fuel (by omega)).1 env e₁ v1 tr1 f1 h1
              obtain ⟨htr2, hv2, hq2⟩ := (ih f1 (by omega)).1 (v1 :: env) e₂ v2 tr2 f2 h2
              simp only [maxEnvLen] at hv2 hq2
              simp only [maxConstLen, List.length_append, Nat.min_eq_left hf2]
              refine ⟨by omega, by omega, fun q hqm => ?_⟩
              rcases List.mem_append.mp hqm with hqm | hqm
              · have := hq1 q hqm; omega
              · have := hq2 q hqm; omega
        | query e =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e with
          | none => simp [h1] at hev
          | some r1 =>
            rcases r1 with ⟨q0, tr1, f1⟩
            simp only [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            obtain ⟨htr1, hq0_len, hq1⟩ := (ih fuel (by omega)).1 env e q0 tr1 f1 h1
            have h1c := one_le_maxConstLen e
            simp only [maxConstLen, List.length_append, List.length_singleton, Nat.min_eq_left hf1]
            refine ⟨by omega, ?_, fun q hqm => ?_⟩
            · split_ifs
              · simp; omega
              · simp
            · rcases List.mem_append.mp hqm with hqm | hqm
              · have := hq1 q hqm; omega
              · simp only [List.mem_singleton] at hqm
                subst hqm; omega
        | call2 e₁ e₂ sub =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e₁ with
          | none => simp [h1] at hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            simp only [h1] at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 env e₂ with
            | none => simp [h2] at hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              simp only [h2] at hev
              have hf2 := evalTerm_rem_le h2
              rw [Nat.min_eq_left hf2] at hev
              cases h3 : evalTerm A f2 [v1, v2] sub with
              | none => simp [h3] at hev
              | some r3 =>
                rcases r3 with ⟨v3, tr3, f3⟩
                simp only [h3] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have hf3 := evalTerm_rem_le h3
                obtain ⟨htr1, hv1, hq1⟩ := (ih fuel (by omega)).1 env e₁ v1 tr1 f1 h1
                obtain ⟨htr2, hv2, hq2⟩ := (ih f1 (by omega)).1 env e₂ v2 tr2 f2 h2
                obtain ⟨htr3, hv3, hq3⟩ := (ih f2 (by omega)).1 [v1, v2] sub v3 tr3 f3 h3
                simp only [maxEnvLen] at hv3 hq3
                simp only [maxConstLen, List.length_append, Nat.min_eq_left hf3]
                refine ⟨by omega, by omega, fun q hqm => ?_⟩
                rcases List.mem_append.mp hqm with hqm | hqm
                · rcases List.mem_append.mp hqm with hqm | hqm
                  · have := hq1 q hqm; omega
                  · have := hq2 q hqm; omega
                · have := hq3 q hqm; omega
        | repFalse p e =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e with
          | none => simp [h1] at hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            simp only [h1] at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            split_ifs at hev with hk
            simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            obtain ⟨htr1, _, hq1⟩ := (ih fuel (by omega)).1 env e v1 tr1 f1 h1
            simp only [maxConstLen, List.length_replicate]
            exact ⟨by omega, by omega, fun q hqm => by have := hq1 q hqm; omega⟩
        | iter2 cnt i1 i2 s1 s2 =>
          simp only [evalTerm] at hev
          cases hc : evalTerm A fuel env cnt with
          | none => simp [hc] at hev
          | some rc =>
            rcases rc with ⟨vc, trc, fc⟩
            simp only [hc] at hev
            have hfc := evalTerm_rem_le hc
            rw [Nat.min_eq_left hfc] at hev
            cases hi1 : evalTerm A fc env i1 with
            | none => simp [hi1] at hev
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              simp only [hi1] at hev
              have hf1 := evalTerm_rem_le hi1
              rw [Nat.min_eq_left hf1] at hev
              cases hi2 : evalTerm A f1 env i2 with
              | none => simp [hi2] at hev
              | some r2 =>
                rcases r2 with ⟨v2, tr2, f2⟩
                simp only [hi2] at hev
                have hf2 := evalTerm_rem_le hi2
                rw [Nat.min_eq_left hf2] at hev
                have hfrem := (evalTerm_and_iter_rem_le A f2).2 env s1 s2 vc v1 v2
                  (trc ++ tr1 ++ tr2) v tr rem hev
                obtain ⟨htrc, hvc, hqc⟩ := (ih fuel (by omega)).1 env cnt vc trc fc hc
                obtain ⟨htr1, hv1, hq1⟩ := (ih fc (by omega)).1 env i1 v1 tr1 f1 hi1
                obtain ⟨htr2, hv2, hq2⟩ := (ih f1 (by omega)).1 env i2 v2 tr2 f2 hi2
                obtain ⟨htrit, hvit, hqit⟩ := (ih f2 (by omega)).2 env s1 s2 vc v1 v2
                  (trc ++ tr1 ++ tr2) v tr rem hev
                simp only [List.length_append] at htrit
                let M0 := max (maxEnvLen env) (maxConstLen (.iter2 cnt i1 i2 s1 s2))
                have hM_env : maxEnvLen env ≤ M0 := le_max_left _ _
                have hM_cnt : maxConstLen cnt ≤ M0 :=
                  le_trans (le_max_left _ _) (le_max_right _ _)
                have hM_i1 : maxConstLen i1 ≤ M0 :=
                  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
                have hM_i2 : maxConstLen i2 ≤ M0 :=
                  le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
                    (le_max_right _ _)) (le_max_right _ _)
                have hM_s1 : maxConstLen s1 ≤ M0 :=
                  le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
                    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
                have hM_s2 : maxConstLen s2 ≤ M0 :=
                  le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
                    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
                have hf2_le_f1 : f2 ≤ f1 := hf2
                have hf1_le_fc : f1 ≤ fc := hf1
                have hfc_le_fuel : fc ≤ fuel := hfc
                have hsub_c : fuel - fc ≤ fuel + 1 - f2 :=
                  le_trans (Nat.sub_le_sub_right (Nat.le_succ fuel) fc)
                    (Nat.sub_le_sub_left (le_trans hf2_le_f1 hf1_le_fc) (fuel + 1))
                have hsub_1 : fc - f1 ≤ fuel + 1 - f2 :=
                  le_trans (Nat.sub_le_sub_right (le_trans hfc_le_fuel (Nat.le_succ fuel)) f1)
                    (Nat.sub_le_sub_left hf2_le_f1 (fuel + 1))
                have hsub_2 : f1 - f2 ≤ fuel + 1 - f2 :=
                  Nat.sub_le_sub_right (le_trans (le_trans hf1_le_fc hfc_le_fuel) (Nat.le_succ fuel)) f2
                have hvc_le : vc.length ≤ M0 + (fuel + 1 - f2) :=
                  le_trans hvc (Nat.add_le_add (max_le hM_env hM_cnt) hsub_c)
                have hv1_le : v1.length ≤ M0 + (fuel + 1 - f2) :=
                  le_trans hv1 (Nat.add_le_add (max_le hM_env hM_i1) hsub_1)
                have hv2_le : v2.length ≤ M0 + (fuel + 1 - f2) :=
                  le_trans hv2 (Nat.add_le_add (max_le hM_env hM_i2) hsub_2)
                have hm_lhs :
                    max (max (maxEnvLen env) (max vc.length (max v1.length v2.length)))
                      (max (maxConstLen s1) (maxConstLen s2)) ≤ M0 + (fuel + 1 - f2) :=
                  max_le
                    (max_le (le_trans hM_env (Nat.le_add_right _ _))
                      (max_le hvc_le (max_le hv1_le hv2_le)))
                    (max_le (le_trans hM_s1 (Nat.le_add_right _ _))
                      (le_trans hM_s2 (Nat.le_add_right _ _)))
                have hf2_le_fuel1 : f2 ≤ fuel + 1 :=
                  le_trans (le_trans (le_trans hf2_le_f1 hf1_le_fc) hfc_le_fuel) (Nat.le_succ fuel)
                have hsub_eq : (fuel + 1 - f2) + (f2 - rem) = fuel + 1 - rem :=
                  Nat.sub_add_sub_cancel hf2_le_fuel1 hfrem
                have hm_base :
                    max (max (maxEnvLen env) (max vc.length (max v1.length v2.length)))
                      (max (maxConstLen s1) (maxConstLen s2)) + (f2 - rem) ≤
                    M0 + (fuel + 1 - rem) := by
                  have hadd_le := Nat.add_le_add_right hm_lhs (f2 - rem)
                  rw [Nat.add_assoc, hsub_eq] at hadd_le
                  exact hadd_le
                have htr_tot : tr.length ≤ fuel + 1 - rem := by
                  have htr_sum : trc.length + tr1.length + tr2.length ≤
                      (fuel - fc) + (fc - f1) + (f1 - f2) :=
                    Nat.add_le_add (Nat.add_le_add htrc htr1) htr2
                  have hcan1 : (fuel - fc) + (fc - f1) = fuel - f1 :=
                    Nat.sub_add_sub_cancel hfc_le_fuel hf1_le_fc
                  have hcan2 : (fuel - f1) + (f1 - f2) = fuel - f2 :=
                    Nat.sub_add_sub_cancel (le_trans hf1_le_fc hfc_le_fuel) hf2_le_f1
                  have hcan3 : (fuel - f2) + (f2 - rem) = fuel - rem :=
                    Nat.sub_add_sub_cancel (le_trans hf2_le_f1 (le_trans hf1_le_fc hfc_le_fuel)) hfrem
                  have hsub1 : (fuel - fc) + (fc - f1) + (f1 - f2) + (f2 - rem) ≤ fuel + 1 - rem := by
                    rw [hcan1, hcan2, hcan3]
                    exact Nat.sub_le_sub_right (Nat.le_succ fuel) rem
                  exact le_trans htrit (le_trans (Nat.add_le_add_right htr_sum _) hsub1)
                have hsub_cr : fuel - fc ≤ fuel + 1 - rem :=
                  le_trans hsub_c (Nat.sub_le_sub_left hfrem (fuel + 1))
                have hsub_1r : fc - f1 ≤ fuel + 1 - rem :=
                  le_trans hsub_1 (Nat.sub_le_sub_left hfrem (fuel + 1))
                have hsub_2r : f1 - f2 ≤ fuel + 1 - rem :=
                  le_trans hsub_2 (Nat.sub_le_sub_left hfrem (fuel + 1))
                refine ⟨htr_tot, le_trans hvit hm_base, fun q hqm => ?_⟩
                rcases hqit q hqm with h0 | hnew
                · rcases List.mem_append.mp h0 with h0 | h0
                  · rcases List.mem_append.mp h0 with h0 | h0
                    · exact le_trans (hqc q h0) (Nat.add_le_add (max_le hM_env hM_cnt) hsub_cr)
                    · exact le_trans (hq1 q h0) (Nat.add_le_add (max_le hM_env hM_i1) hsub_1r)
                  · exact le_trans (hq2 q h0) (Nat.add_le_add (max_le hM_env hM_i2) hsub_2r)
                · exact le_trans hnew hm_base
    · intro env s1 s2 vc a1 a2 tr0 v tr rem hev
      cases vc with
      | nil =>
        simp only [evalIter2, Option.some.injEq, Prod.mk.injEq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩
        exact ⟨by omega, by omega, fun q hqm => Or.inl hqm⟩
      | cons b vc' =>
        cases fuel with
        | zero => simp [evalIter2] at hev
        | succ fuel =>
          simp only [evalIter2] at hev
          cases h1 : evalTerm A fuel (a1 :: a2 :: (b :: vc') :: env) s1 with
          | none => simp [h1] at hev
          | some r1 =>
            rcases r1 with ⟨a1', tr1, f1⟩
            simp only [h1] at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 (a1 :: a2 :: (b :: vc') :: env) s2 with
            | none => simp [h2] at hev
            | some r2 =>
              rcases r2 with ⟨a2', tr2, f2⟩
              simp only [h2] at hev
              have hf2 := evalTerm_rem_le h2
              rw [Nat.min_eq_left hf2] at hev
              have hfrem := (evalTerm_and_iter_rem_le A f2).2 env s1 s2 vc' a1' a2'
                (tr0 ++ tr1 ++ tr2) v tr rem hev
              obtain ⟨htr1, ha1', hq1⟩ := (ih fuel (by omega)).1 _ s1 a1' tr1 f1 h1
              obtain ⟨htr2, ha2', hq2⟩ := (ih f1 (by omega)).1 _ s2 a2' tr2 f2 h2
              obtain ⟨htrit, hvit, hqit⟩ := (ih f2 (by omega)).2 env s1 s2 vc' a1' a2'
                (tr0 ++ tr1 ++ tr2) v tr rem hev
              simp only [maxEnvLen, List.length_cons] at ha1' ha2' hq1 hq2
              simp only [List.length_append] at htrit
              simp only [List.length_cons]
              let M1 := max (max (maxEnvLen env) (max (vc'.length + 1) (max a1.length a2.length)))
                (max (maxConstLen s1) (maxConstLen s2))
              have hM_env : maxEnvLen env ≤ M1 := le_trans (le_max_left _ _) (le_max_left _ _)
              have hM_vc1 : vc'.length + 1 ≤ M1 :=
                le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
              have hM_vc : vc'.length ≤ M1 := le_trans (Nat.le_succ _) hM_vc1
              have hM_a1 : a1.length ≤ M1 :=
                le_trans (le_max_left _ _)
                  (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
              have hM_a2 : a2.length ≤ M1 :=
                le_trans (le_max_right _ _)
                  (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
              have hM_s1 : maxConstLen s1 ≤ M1 := le_trans (le_max_left _ _) (le_max_right _ _)
              have hM_s2 : maxConstLen s2 ≤ M1 := le_trans (le_max_right _ _) (le_max_right _ _)
              have hM_e : max a1.length (max a2.length (max (vc'.length + 1) (maxEnvLen env))) ≤ M1 :=
                max_le hM_a1 (max_le hM_a2 (max_le hM_vc1 hM_env))
              have hM_step : max (max a1.length (max a2.length
                  (max (vc'.length + 1) (maxEnvLen env)))) (maxConstLen s1) ≤ M1 :=
                max_le hM_e hM_s1
              have hM_step2 : max (max a1.length (max a2.length
                  (max (vc'.length + 1) (maxEnvLen env)))) (maxConstLen s2) ≤ M1 :=
                max_le hM_e hM_s2
              have hsub1 : fuel - f1 ≤ fuel + 1 - f2 :=
                le_trans (Nat.sub_le_sub_right (Nat.le_succ fuel) f1) (Nat.sub_le_sub_left hf2 (fuel + 1))
              have hsub2 : f1 - f2 ≤ fuel + 1 - f2 :=
                Nat.sub_le_sub_right (le_trans hf1 (Nat.le_succ fuel)) f2
              have hm_lhs : max (max (maxEnvLen env) (max vc'.length (max a1'.length a2'.length)))
                  (max (maxConstLen s1) (maxConstLen s2)) ≤ M1 + (fuel + 1 - f2) :=
                max_le (max_le (le_trans hM_env (Nat.le_add_right _ _))
                  (max_le (le_trans hM_vc (Nat.le_add_right _ _))
                    (max_le (le_trans ha1' (Nat.add_le_add hM_step hsub1))
                      (le_trans ha2' (Nat.add_le_add hM_step2 hsub2)))))
                  (max_le (le_trans hM_s1 (Nat.le_add_right _ _)) (le_trans hM_s2 (Nat.le_add_right _ _)))
              have hm_base : max (max (maxEnvLen env) (max vc'.length (max a1'.length a2'.length)))
                  (max (maxConstLen s1) (maxConstLen s2)) + (f2 - rem) ≤ M1 + (fuel + 1 - rem) := by
                have hadd := Nat.add_le_add_right hm_lhs (f2 - rem)
                have hf2_le := le_trans (le_trans hf2 hf1) (Nat.le_succ fuel)
                rw [Nat.add_assoc, Nat.sub_add_sub_cancel hf2_le hfrem] at hadd
                exact hadd
              have htr_tot : tr.length ≤ tr0.length + (fuel + 1 - rem) := by
                have h12 : tr1.length + tr2.length ≤ fuel - f2 := by
                  rw [← Nat.sub_add_sub_cancel hf1 hf2]; exact Nat.add_le_add htr1 htr2
                have hcan : (fuel - f2) + (f2 - rem) = fuel - rem :=
                  Nat.sub_add_sub_cancel (le_trans hf2 hf1) hfrem
                have hle := Nat.sub_le_sub_right (Nat.le_succ fuel) rem
                omega
              refine ⟨htr_tot, le_trans hvit hm_base, fun q hqm => ?_⟩
              rcases hqit q hqm with h0 | hnew
              · rcases List.mem_append.mp h0 with h0 | h0
                · rcases List.mem_append.mp h0 with h0 | h0
                  · exact Or.inl h0
                  · exact Or.inr (le_trans (hq1 q h0) (Nat.add_le_add hM_step
                      (le_trans hsub1 (Nat.sub_le_sub_left hfrem (fuel + 1)))))
                · exact Or.inr (le_trans (hq2 q h0) (Nat.add_le_add hM_step2
                    (le_trans hsub2 (Nat.sub_le_sub_left hfrem (fuel + 1)))))
              · exact Or.inr (le_trans hnew hm_base)

/-- Query-count upper bound: `tr.length ≤ fuel`. -/
theorem evalTerm_trace_len_le {A : Oracle} {fuel : Nat} {env : List Word} {t : OracleTerm}
    {v : Word} {tr : List Word} {rem : Nat}
    (h : evalTerm A fuel env t = some (v, tr, rem)) : tr.length ≤ fuel := by
  have h1 := (evalTerm_and_iter_bounds A fuel).1 env t v tr rem h
  omega

/-- Linear query-length upper bound: every query in `tr` has length at most
`max (maxEnvLen env) (maxConstLen t) + fuel`. -/
theorem evalTerm_queries_len_le {A : Oracle} {fuel : Nat} {env : List Word} {t : OracleTerm}
    {v : Word} {tr : List Word} {rem : Nat}
    (h : evalTerm A fuel env t = some (v, tr, rem)) :
    ∀ q ∈ tr, q.length ≤ max (maxEnvLen env) (maxConstLen t) + fuel := by
  intro q hq
  have h1 := (evalTerm_and_iter_bounds A fuel).1 env t v tr rem h
  have h2 := h1.2.2 q hq
  omega

/-- Oracle trace-agreement invariance: if `A` and `A'` agree on every query in `tr`,
then `evalTerm A' fuel env t = some (v, tr, rem)`. -/
theorem evalTerm_oracle_agree {A A' : Oracle} {fuel : Nat} {env : List Word} {t : OracleTerm}
    {v : Word} {tr : List Word} {rem : Nat}
    (h : evalTerm A fuel env t = some (v, tr, rem)) (hagr : ∀ q ∈ tr, A q = A' q) :
    evalTerm A' fuel env t = some (v, tr, rem) := by
  have hmain : ∀ f : Nat,
      (∀ env t v tr rem, evalTerm A f env t = some (v, tr, rem) →
        (∀ q ∈ tr, A q = A' q) → evalTerm A' f env t = some (v, tr, rem)) ∧
      (∀ env s1 s2 vc a1 a2 tr0 v tr rem,
        evalIter2 A f env s1 s2 vc a1 a2 tr0 = some (v, tr, rem) →
        (∀ q ∈ tr, A q = A' q) →
        evalIter2 A' f env s1 s2 vc a1 a2 tr0 = some (v, tr, rem)) := by
    intro f
    induction f using Nat.strong_induction_on with
    | h f ih =>
      have hsub : ∀ g env s1 s2 vc a1 a2 tr0 v tr rem,
          evalIter2 A g env s1 s2 vc a1 a2 tr0 = some (v, tr, rem) → ∀ q ∈ tr0, q ∈ tr := by
        intro g
        induction g using Nat.strong_induction_on with
        | h g ihg =>
          intro env s1 s2 vc a1 a2 tr0 v tr rem hev q hq
          cases vc with
          | nil =>
            simp only [evalIter2, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨_, rfl, _⟩; exact hq
          | cons b vc' =>
            cases g with
            | zero => simp [evalIter2] at hev
            | succ g =>
              simp only [evalIter2] at hev
              cases h1 : evalTerm A g (a1 :: a2 :: (b :: vc') :: env) s1 with
              | none => rw [h1] at hev; cases hev
              | some r1 =>
                rcases r1 with ⟨a1', tr1, f1⟩
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalTerm A (min f1 g) (a1 :: a2 :: (b :: vc') :: env) s2 with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                  rcases r2 with ⟨a2', tr2, f2⟩
                  rw [h2] at hev; dsimp only at hev
                  exact ihg (min f2 (min f1 g)) (by omega) env s1 s2 vc' a1' a2'
                    (tr0 ++ tr1 ++ tr2) v tr rem hev q (by simp [hq])
      constructor
      · intro env t v tr rem hev ha
        cases f with
        | zero => simp [evalTerm] at hev
        | succ f =>
          cases t with
          | var i => simpa [evalTerm] using hev
          | constWord w => simpa [evalTerm] using hev
          | consBit b e =>
            simp only [evalTerm] at hev ⊢
            cases h1 : evalTerm A f env e with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              rw [h1] at hev; dsimp only at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              rw [(ih f (by omega)).1 env e v1 tr1 f1 h1 ha]
          | tailWord e =>
            simp only [evalTerm] at hev ⊢
            cases h1 : evalTerm A f env e with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              rw [h1] at hev; dsimp only at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              rw [(ih f (by omega)).1 env e v1 tr1 f1 h1 ha]
          | headWord e =>
            simp only [evalTerm] at hev ⊢
            cases h1 : evalTerm A f env e with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              rw [h1] at hev; dsimp only at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              rw [(ih f (by omega)).1 env e v1 tr1 f1 h1 ha]
          | eqWord e₁ e₂ =>
            simp only [evalTerm] at hev ⊢
            cases h1 : evalTerm A f env e₁ with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              rw [h1] at hev; dsimp only at hev
              cases h2 : evalTerm A (min f1 f) env e₂ with
              | none => rw [h2] at hev; cases hev
              | some r2 =>
                rcases r2 with ⟨v2, tr2, f2⟩
                rw [h2] at hev; dsimp only at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                rw [(ih f (by omega)).1 env e₁ v1 tr1 f1 h1 (fun q hq => ha q (by simp [hq]))]
                dsimp only
                rw [(ih (min f1 f) (by omega)).1 env e₂ v2 tr2 f2 h2
                      (fun q hq => ha q (by simp [hq]))]
          | ite c t e =>
            simp only [evalTerm] at hev ⊢
            cases h1 : evalTerm A f env c with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨vc, trc, fc⟩
              rw [h1] at hev; dsimp only at hev
              cases h2 : evalTerm A (min fc f) env (if vc.isEmpty then e else t) with
              | none => rw [h2] at hev; cases hev
              | some r2 =>
                rcases r2 with ⟨v2, tr2, f2⟩
                rw [h2] at hev; dsimp only at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                rw [(ih f (by omega)).1 env c vc trc fc h1 (fun q hq => ha q (by simp [hq]))]
                dsimp only
                rw [(ih (min fc f) (by omega)).1 env (if vc.isEmpty then e else t) v2 tr2 f2 h2
                      (fun q hq => ha q (by simp [hq]))]
          | letIn e₁ e₂ =>
            simp only [evalTerm] at hev ⊢
            cases h1 : evalTerm A f env e₁ with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              rw [h1] at hev; dsimp only at hev
              cases h2 : evalTerm A (min f1 f) (v1 :: env) e₂ with
              | none => rw [h2] at hev; cases hev
              | some r2 =>
                rcases r2 with ⟨v2, tr2, f2⟩
                rw [h2] at hev; dsimp only at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                rw [(ih f (by omega)).1 env e₁ v1 tr1 f1 h1 (fun q hq => ha q (by simp [hq]))]
                dsimp only
                rw [(ih (min f1 f) (by omega)).1 (v1 :: env) e₂ v2 tr2 f2 h2
                      (fun q hq => ha q (by simp [hq]))]
          | query e =>
            simp only [evalTerm] at hev ⊢
            cases h1 : evalTerm A f env e with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨q0, tr1, f1⟩
              rw [h1] at hev; dsimp only at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hq0 : A q0 = A' q0 := ha q0 (by simp)
              rw [(ih f (by omega)).1 env e q0 tr1 f1 h1 (fun q hq => ha q (by simp [hq]))]
              simp [hq0]
          | call2 e₁ e₂ sub =>
            simp only [evalTerm] at hev ⊢
            cases h1 : evalTerm A f env e₁ with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              rw [h1] at hev; dsimp only at hev
              cases h2 : evalTerm A (min f1 f) env e₂ with
              | none => rw [h2] at hev; cases hev
              | some r2 =>
                rcases r2 with ⟨v2, tr2, f2⟩
                rw [h2] at hev; dsimp only at hev
                cases h3 : evalTerm A (min f2 (min f1 f)) [v1, v2] sub with
                | none => rw [h3] at hev; cases hev
                | some r3 =>
                  rcases r3 with ⟨v3, tr3, f3⟩
                  rw [h3] at hev; dsimp only at hev
                  simp only [Option.some.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩
                  rw [(ih f (by omega)).1 env e₁ v1 tr1 f1 h1 (fun q hq => ha q (by simp [hq]))]
                  dsimp only
                  rw [(ih (min f1 f) (by omega)).1 env e₂ v2 tr2 f2 h2
                        (fun q hq => ha q (by simp [hq]))]
                  dsimp only
                  rw [(ih (min f2 (min f1 f)) (by omega)).1 [v1, v2] sub v3 tr3 f3 h3
                        (fun q hq => ha q (by simp [hq]))]
          | repFalse p e =>
            simp only [evalTerm] at hev ⊢
            cases h1 : evalTerm A f env e with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              rw [h1] at hev; dsimp only at hev
              split_ifs at hev with hk
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              rw [(ih f (by omega)).1 env e v1 tr1 f1 h1 ha]
              simp [hk]
          | iter2 cnt i1 i2 s1 s2 =>
            simp only [evalTerm] at hev ⊢
            cases hc : evalTerm A f env cnt with
            | none => rw [hc] at hev; cases hev
            | some rc =>
              rcases rc with ⟨vc, trc, fc⟩
              rw [hc] at hev; dsimp only at hev
              cases hi1 : evalTerm A (min fc f) env i1 with
              | none => rw [hi1] at hev; cases hev
              | some r1 =>
                rcases r1 with ⟨v1, tr1, f1⟩
                rw [hi1] at hev; dsimp only at hev
                cases hi2 : evalTerm A (min f1 (min fc f)) env i2 with
                | none => rw [hi2] at hev; cases hev
                | some r2 =>
                  rcases r2 with ⟨v2, tr2, f2⟩
                  rw [hi2] at hev; dsimp only at hev
                  have hmem := hsub _ _ _ _ _ _ _ _ _ _ _ hev
                  rw [(ih f (by omega)).1 env cnt vc trc fc hc
                        (fun q hq => ha q (hmem q (by simp [hq])))]
                  dsimp only
                  rw [(ih (min fc f) (by omega)).1 env i1 v1 tr1 f1 hi1
                        (fun q hq => ha q (hmem q (by simp [hq])))]
                  dsimp only
                  rw [(ih (min f1 (min fc f)) (by omega)).1 env i2 v2 tr2 f2 hi2
                        (fun q hq => ha q (hmem q (by simp [hq])))]
                  dsimp only
                  exact (ih (min f2 (min f1 (min fc f))) (by omega)).2 _ _ _ _ _ _ _ _ _ _ hev ha
      · intro env s1 s2 vc a1 a2 tr0 v tr rem hev ha
        cases vc with
        | nil => simpa [evalIter2] using hev
        | cons b vc' =>
          cases f with
          | zero => simp [evalIter2] at hev
          | succ f =>
            simp only [evalIter2] at hev ⊢
            cases h1 : evalTerm A f (a1 :: a2 :: (b :: vc') :: env) s1 with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨a1', tr1, f1⟩
              rw [h1] at hev; dsimp only at hev
              cases h2 : evalTerm A (min f1 f) (a1 :: a2 :: (b :: vc') :: env) s2 with
              | none => rw [h2] at hev; cases hev
              | some r2 =>
                rcases r2 with ⟨a2', tr2, f2⟩
                rw [h2] at hev; dsimp only at hev
                have hmem := hsub _ _ _ _ _ _ _ _ _ _ _ hev
                rw [(ih f (by omega)).1 _ s1 a1' tr1 f1 h1
                      (fun q hq => ha q (hmem q (by simp [hq])))]
                dsimp only
                rw [(ih (min f1 f) (by omega)).1 _ s2 a2' tr2 f2 h2
                      (fun q hq => ha q (hmem q (by simp [hq])))]
                dsimp only
                exact (ih (min f2 (min f1 f)) (by omega)).2 _ _ _ _ _ _ _ _ _ _ hev ha
  exact (hmain fuel).1 env t v tr rem h hagr

/-- Full option-level oracle agreement invariance when `A` and `A'` agree on all words up to
`max (maxEnvLen env) (maxConstLen t) + fuel`. -/
theorem evalTerm_oracle_agree_le_len {A A' : Oracle} {fuel : Nat} {env : List Word}
    {t : OracleTerm}
    (hagr : ∀ q : Word, q.length ≤ max (maxEnvLen env) (maxConstLen t) + fuel → A q = A' q) :
    evalTerm A fuel env t = evalTerm A' fuel env t := by
  cases hA : evalTerm A fuel env t with
  | some r =>
    rcases r with ⟨v, tr, rem⟩
    exact (evalTerm_oracle_agree hA (fun q hq =>
      hagr q (evalTerm_queries_len_le hA q hq))).symm
  | none =>
    cases hA' : evalTerm A' fuel env t with
    | none => rfl
    | some r =>
      rcases r with ⟨v, tr, rem⟩
      have hback := evalTerm_oracle_agree hA' (fun q hq =>
        (hagr q (evalTerm_queries_len_le hA' q hq)).symm)
      rw [hA] at hback
      cases hback

/-- Concrete clocked deterministic polynomial-time oracle program. -/
structure DetOracleProg where
  -- Syntactic program body evaluated on environment `[x]`.
  body : OracleTerm
  -- Polynomial step clock evaluated at `x.length`.
  clock : PolyBound
  deriving DecidableEq, Repr

/-- Execute a `DetOracleProg` on oracle `A` and input word `x`. -/
def DetOracleProg.run (M : DetOracleProg) (A : Oracle) (x : Word) :
    Option (Word × List Word × Nat) :=
  evalTerm A (M.clock.eval x.length) [x] M.body

/-- Boolean acceptance predicate of a `DetOracleProg` (`true` iff halting with non-empty word). -/
def DetOracleProg.accepts (M : DetOracleProg) (A : Oracle) (x : Word) : Bool :=
  match M.run A x with
  | some (v, _, _) => !v.isEmpty
  | none => false

/-- Total polynomial-time decision of a language `L` by a `DetOracleProg` relative to `A`. -/
def DetOracleProg.decides (M : DetOracleProg) (A : Oracle) (L : Word → Prop) : Prop :=
  ∀ x : Word, ∃ v tr rem, M.run A x = some (v, tr, rem) ∧ (L x ↔ (!v.isEmpty) = true)

/-- If `M` decides `L` relative to `A`, then `L x ↔ M.accepts A x = true`. -/
theorem DetOracleProg.decides_iff_accepts {M : DetOracleProg} {A : Oracle} {L : Word → Prop}
    (h : M.decides A L) (x : Word) : L x ↔ M.accepts A x = true := by
  rcases h x with ⟨v, tr, rem, hrun, hiff⟩
  unfold DetOracleProg.accepts
  rw [hrun]
  exact hiff

/-- Concrete clocked nondeterministic polynomial-time oracle program. -/
structure NPOracleProg where
  -- Syntactic verifier body evaluated on environment `[x, w]`.
  body : OracleTerm
  -- Polynomial step clock evaluated at `x.length`.
  clock : PolyBound
  -- Polynomial witness length bound evaluated at `x.length`.
  witBound : PolyBound
  deriving DecidableEq, Repr

/-- Boolean run of an `NPOracleProg` on a specific witness `w`. -/
def NPOracleProg.verify (M : NPOracleProg) (A : Oracle) (x w : Word) : Bool :=
  match evalTerm A (M.clock.eval x.length) [x, w] M.body with
  | some (v, _, _) => !v.isEmpty
  | none => false

/-- Existential acceptance of an `NPOracleProg` relative to `A`. -/
def NPOracleProg.accepts (M : NPOracleProg) (A : Oracle) (x : Word) : Prop :=
  ∃ w : Word, w.length ≤ M.witBound.eval x.length ∧ M.verify A x w = true

/-- Total polynomial-time nondeterministic decision of a language `L` by an `NPOracleProg`
relative to `A` (halting within `M.clock` on every witness of length at most `M.witBound`). -/
def NPOracleProg.decides (M : NPOracleProg) (A : Oracle) (L : Word → Prop) : Prop :=
  (∀ x w : Word, w.length ≤ M.witBound.eval x.length →
    ∃ v tr rem, evalTerm A (M.clock.eval x.length) [x, w] M.body = some (v, tr, rem)) ∧
  (∀ x : Word, L x ↔ M.accepts A x)

/-- Alternating bit-quantification evaluator (`APTIME^A = PSPACE^A`): alternates `∃` (`isEx = true`)
and `∀` (`isEx = false`) over `k` bits, passing the accumulated `k`-bit word to `pred`. -/
def evalAltBits : Nat → Bool → Word → (Word → Bool) → Bool
  | 0, _, acc, pred => pred acc
  | k + 1, true, acc, pred =>
      evalAltBits k false (false :: acc) pred || evalAltBits k false (true :: acc) pred
  | k + 1, false, acc, pred =>
      evalAltBits k true (false :: acc) pred && evalAltBits k true (true :: acc) pred

/-- `evalAltBits` agrees whenever the leaf predicate agrees on all words of length `k + acc.length`. -/
theorem evalAltBits_congr : ∀ (k : Nat) (isEx : Bool) (acc : Word) (p₁ p₂ : Word → Bool),
    (∀ w : Word, w.length = k + acc.length → p₁ w = p₂ w) →
    evalAltBits k isEx acc p₁ = evalAltBits k isEx acc p₂
  | 0, _, acc, _, _, h => h acc (by simp)
  | k + 1, true, acc, p₁, p₂, h => by
    simp only [evalAltBits]
    rw [evalAltBits_congr k false (false :: acc) p₁ p₂ (fun w hw => h w (by simp at hw ⊢; omega)),
        evalAltBits_congr k false (true :: acc) p₁ p₂ (fun w hw => h w (by simp at hw ⊢; omega))]
  | k + 1, false, acc, p₁, p₂, h => by
    simp only [evalAltBits]
    rw [evalAltBits_congr k true (false :: acc) p₁ p₂ (fun w hw => h w (by simp at hw ⊢; omega)),
        evalAltBits_congr k true (true :: acc) p₁ p₂ (fun w hw => h w (by simp at hw ⊢; omega))]

/-- Enumerate all binary words of exact length `n`. -/
def allWordsEq : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWordsEq n).map (List.cons false) ++ (allWordsEq n).map (List.cons true)

/-- Membership in `allWordsEq n` is equivalent to `w.length = n`. -/
theorem mem_allWordsEq_iff : ∀ (n : Nat) (w : Word), w ∈ allWordsEq n ↔ w.length = n
  | 0, [] => by simp [allWordsEq]
  | 0, _ :: _ => by simp [allWordsEq]
  | n + 1, [] => by simp [allWordsEq]
  | n + 1, b :: ws => by
    cases b <;> simp [allWordsEq, mem_allWordsEq_iff n ws]

/-- Enumerate all binary words of length at most `m`. -/
def allWordsLe : Nat → List Word
  | 0 => [[]]
  | m + 1 => allWordsLe m ++ allWordsEq (m + 1)

/-- Membership in `allWordsLe m` is equivalent to `w.length ≤ m`. -/
theorem mem_allWordsLe_iff : ∀ (m : Nat) (w : Word), w ∈ allWordsLe m ↔ w.length ≤ m
  | 0, w => by
    simp only [allWordsLe, List.mem_singleton]
    cases w <;> simp
  | m + 1, w => by
    simp only [allWordsLe, List.mem_append, mem_allWordsLe_iff m w, mem_allWordsEq_iff (m + 1) w]
    omega

/-- Quantifier discipline for a `PSPACEOracleProg`: existential (`NP`), universal (`co-NP`), or
alternating (`APTIME = PSPACE`). -/
inductive QuantMode : Type where
  -- Existential quantification over all words of length at most `altBound`.
  | existLe
  -- Universal quantification over all words of length at most `altBound`.
  | forallLe
  -- Alternating `∃/∀` quantification over `altBound` bits.
  | alternating
  deriving DecidableEq, Repr

/-- Concrete alternating polynomial-time (`PSPACE^A`) oracle program. -/
structure PSPACEOracleProg where
  -- Syntactic leaf verifier body evaluated on environment `[x, w]`.
  body : OracleTerm
  -- Polynomial step clock for the leaf verifier evaluated at `x.length`.
  clock : PolyBound
  -- Polynomial quantifier/witness length bound evaluated at `x.length`.
  altBound : PolyBound
  -- Quantifier mode (`existLe`, `forallLe`, or `alternating`).
  mode : QuantMode
  deriving DecidableEq, Repr

/-- Boolean acceptance of a `PSPACEOracleProg` relative to oracle `A`. -/
def PSPACEOracleProg.accepts (M : PSPACEOracleProg) (A : Oracle) (x : Word) : Bool :=
  let leaf : Word → Bool := fun w =>
    match evalTerm A (M.clock.eval x.length) [x, w] M.body with
    | some (v, _, _) => !v.isEmpty
    | none => false
  match M.mode with
  | .existLe => (allWordsLe (M.altBound.eval x.length)).any leaf
  | .forallLe => (allWordsLe (M.altBound.eval x.length)).all leaf
  | .alternating => evalAltBits (M.altBound.eval x.length) true [] leaf

/-- Total polynomial-space decision of a language `L` by a `PSPACEOracleProg` relative to `A`
(halting within `M.clock` on every quantified word of length at most `M.altBound`). -/
def PSPACEOracleProg.decides (M : PSPACEOracleProg) (A : Oracle) (L : Word → Prop) : Prop :=
  (∀ x w : Word, w.length ≤ M.altBound.eval x.length →
    ∃ v tr rem, evalTerm A (M.clock.eval x.length) [x, w] M.body = some (v, tr, rem)) ∧
  (∀ x : Word, L x ↔ M.accepts A x = true)

/-- Explicit injective Gödel encoding of `PolyBound` into `ℕ`. -/
def encodePolyBound (p : PolyBound) : Nat := Nat.pair p.c p.d

/-- Inverse Gödel decoding of `PolyBound` from `ℕ`. -/
def decodePolyBound (n : Nat) : PolyBound :=
  ⟨(Nat.unpair n).1, (Nat.unpair n).2⟩

/-- Explicit bijection `PolyBound ≃ Nat`. -/
def polyBoundEquivNat : PolyBound ≃ Nat where
  toFun := encodePolyBound
  invFun := decodePolyBound
  left_inv p := by simp [encodePolyBound, decodePolyBound, Nat.unpair_pair]
  right_inv n := by simp [encodePolyBound, decodePolyBound, Nat.pair_unpair]

/-- Explicit injective Gödel encoding of `OracleTerm` into `ℕ`. -/
def encodeOracleTerm : OracleTerm → Nat
  | .var i => 12 * i
  | .constWord w => 12 * wordToNat w + 1
  | .consBit b e => 12 * Nat.pair (if b then 1 else 0) (encodeOracleTerm e) + 2
  | .tailWord e => 12 * encodeOracleTerm e + 3
  | .headWord e => 12 * encodeOracleTerm e + 4
  | .eqWord e₁ e₂ => 12 * Nat.pair (encodeOracleTerm e₁) (encodeOracleTerm e₂) + 5
  | .ite c t e =>
      12 * Nat.pair (encodeOracleTerm c) (Nat.pair (encodeOracleTerm t) (encodeOracleTerm e)) + 6
  | .letIn e₁ e₂ => 12 * Nat.pair (encodeOracleTerm e₁) (encodeOracleTerm e₂) + 7
  | .query e => 12 * encodeOracleTerm e + 8
  | .call2 e₁ e₂ sub =>
      12 * Nat.pair (encodeOracleTerm e₁)
        (Nat.pair (encodeOracleTerm e₂) (encodeOracleTerm sub)) + 9
  | .repFalse p e => 12 * Nat.pair (encodePolyBound p) (encodeOracleTerm e) + 10
  | .iter2 cnt i1 i2 s1 s2 =>
      12 * Nat.pair (encodeOracleTerm cnt)
        (Nat.pair (encodeOracleTerm i1)
          (Nat.pair (encodeOracleTerm i2)
            (Nat.pair (encodeOracleTerm s1) (encodeOracleTerm s2)))) + 11

/-- Helper lemma: `(Nat.unpair (n / 12)).1 < n` for `n > 0`. -/
private theorem unpair_left_div12_lt {n : Nat} (hn : 0 < n) : (Nat.unpair (n / 12)).1 < n := by
  have h1 := Nat.unpair_left_le (n / 12)
  omega

/-- Helper lemma: `(Nat.unpair (n / 12)).2 < n` for `n > 0`. -/
private theorem unpair_right_div12_lt {n : Nat} (hn : 0 < n) : (Nat.unpair (n / 12)).2 < n := by
  have h1 := Nat.unpair_right_le (n / 12)
  omega

/-- Gödel decoding of `OracleTerm` from `ℕ` (left-inverse to `encodeOracleTerm`). -/
def decodeOracleTerm (n : Nat) : OracleTerm :=
  let q := n / 12
  match n % 12 with
  | 0 => .var q
  | 1 => .constWord (natToWord q)
  | 2 =>
      if _h : 0 < n then
        let p := Nat.unpair q
        .consBit (p.1 == 1) (decodeOracleTerm p.2)
      else .var 0
  | 3 => if _h : 0 < n then .tailWord (decodeOracleTerm q) else .var 0
  | 4 => if _h : 0 < n then .headWord (decodeOracleTerm q) else .var 0
  | 5 =>
      if _h : 0 < n then
        let p := Nat.unpair q
        .eqWord (decodeOracleTerm p.1) (decodeOracleTerm p.2)
      else .var 0
  | 6 =>
      if _h : 0 < n then
        let p1 := Nat.unpair q
        let p2 := Nat.unpair p1.2
        .ite (decodeOracleTerm p1.1) (decodeOracleTerm p2.1) (decodeOracleTerm p2.2)
      else .var 0
  | 7 =>
      if _h : 0 < n then
        let p := Nat.unpair q
        .letIn (decodeOracleTerm p.1) (decodeOracleTerm p.2)
      else .var 0
  | 8 => if _h : 0 < n then .query (decodeOracleTerm q) else .var 0
  | 9 =>
      if _h : 0 < n then
        let p1 := Nat.unpair q
        let p2 := Nat.unpair p1.2
        .call2 (decodeOracleTerm p1.1) (decodeOracleTerm p2.1) (decodeOracleTerm p2.2)
      else .var 0
  | 10 =>
      if _h : 0 < n then
        let p := Nat.unpair q
        .repFalse (decodePolyBound p.1) (decodeOracleTerm p.2)
      else .var 0
  | _ =>
      if _h : 0 < n then
        let p1 := Nat.unpair q
        let p2 := Nat.unpair p1.2
        let p3 := Nat.unpair p2.2
        let p4 := Nat.unpair p3.2
        .iter2 (decodeOracleTerm p1.1) (decodeOracleTerm p2.1)
          (decodeOracleTerm p3.1) (decodeOracleTerm p4.1) (decodeOracleTerm p4.2)
      else .var 0
termination_by n
decreasing_by
  all_goals
    try (have := Nat.unpair_left_le (n / 12); omega)
    try (have := Nat.unpair_right_le (n / 12); omega)
    try (have h1 := Nat.unpair_right_le (n / 12);
         have h2 := Nat.unpair_left_le (Nat.unpair (n / 12)).2; omega)
    try (have h1 := Nat.unpair_right_le (n / 12);
         have h2 := Nat.unpair_right_le (Nat.unpair (n / 12)).2; omega)
    try (have h1 := Nat.unpair_right_le (n / 12);
         have h2 := Nat.unpair_right_le (Nat.unpair (n / 12)).2;
         have h3 := Nat.unpair_left_le (Nat.unpair (Nat.unpair (n / 12)).2).2; omega)
    try (have h1 := Nat.unpair_right_le (n / 12);
         have h2 := Nat.unpair_right_le (Nat.unpair (n / 12)).2;
         have h3 := Nat.unpair_right_le (Nat.unpair (Nat.unpair (n / 12)).2).2;
         have h4 := Nat.unpair_left_le (Nat.unpair (Nat.unpair (Nat.unpair (n / 12)).2).2).2; omega)
    try (have h1 := Nat.unpair_right_le (n / 12);
         have h2 := Nat.unpair_right_le (Nat.unpair (n / 12)).2;
         have h3 := Nat.unpair_right_le (Nat.unpair (Nat.unpair (n / 12)).2).2;
         have h4 := Nat.unpair_right_le (Nat.unpair (Nat.unpair (Nat.unpair (n / 12)).2).2).2; omega)

/-- `decodeOracleTerm` is a left inverse of `encodeOracleTerm`. -/
theorem decodeOracleTerm_encodeOracleTerm : ∀ t : OracleTerm,
    decodeOracleTerm (encodeOracleTerm t) = t
  | .var i => by
    unfold encodeOracleTerm
    rw [decodeOracleTerm]
    simp
  | .constWord w => by
    unfold encodeOracleTerm
    rw [decodeOracleTerm]
    have h1 : (12 * wordToNat w + 1) / 12 = wordToNat w := by omega
    have h2 : (12 * wordToNat w + 1) % 12 = 1 := by omega
    simp [h1, h2, natToWord_wordToNat]
  | .consBit b e => by
    unfold encodeOracleTerm
    rw [decodeOracleTerm]
    have h1 : (12 * Nat.pair (if b then 1 else 0) (encodeOracleTerm e) + 2) / 12 =
        Nat.pair (if b then 1 else 0) (encodeOracleTerm e) := by omega
    have h2 : (12 * Nat.pair (if b then 1 else 0) (encodeOracleTerm e) + 2) % 12 = 2 := by omega
    have hpos : 0 < 12 * Nat.pair (if b then 1 else 0) (encodeOracleTerm e) + 2 := by omega
    simp only [h1, h2, hpos, ↓reduceDIte, Nat.unpair_pair, decodeOracleTerm_encodeOracleTerm e]
    cases b <;> rfl
  | .tailWord e => by
    unfold encodeOracleTerm
    rw [decodeOracleTerm]
    have h1 : (12 * encodeOracleTerm e + 3) / 12 = encodeOracleTerm e := by omega
    have h2 : (12 * encodeOracleTerm e + 3) % 12 = 3 := by omega
    have hpos : 0 < 12 * encodeOracleTerm e + 3 := by omega
    simp [h1, h2, hpos, decodeOracleTerm_encodeOracleTerm e]
  | .headWord e => by
    unfold encodeOracleTerm
    rw [decodeOracleTerm]
    have h1 : (12 * encodeOracleTerm e + 4) / 12 = encodeOracleTerm e := by omega
    have h2 : (12 * encodeOracleTerm e + 4) % 12 = 4 := by omega
    have hpos : 0 < 12 * encodeOracleTerm e + 4 := by omega
    simp [h1, h2, hpos, decodeOracleTerm_encodeOracleTerm e]
  | .eqWord e₁ e₂ => by
    unfold encodeOracleTerm
    rw [decodeOracleTerm]
    have h1 : (12 * Nat.pair (encodeOracleTerm e₁) (encodeOracleTerm e₂) + 5) / 12 =
        Nat.pair (encodeOracleTerm e₁) (encodeOracleTerm e₂) := by omega
    have h2 : (12 * Nat.pair (encodeOracleTerm e₁) (encodeOracleTerm e₂) + 5) % 12 = 5 := by omega
    have hpos : 0 < 12 * Nat.pair (encodeOracleTerm e₁) (encodeOracleTerm e₂) + 5 := by omega
    simp [h1, h2, hpos, Nat.unpair_pair,
      decodeOracleTerm_encodeOracleTerm e₁, decodeOracleTerm_encodeOracleTerm e₂]
  | .ite c t e => by
    unfold encodeOracleTerm
    rw [decodeOracleTerm]
    have h1 : (12 * Nat.pair (encodeOracleTerm c)
        (Nat.pair (encodeOracleTerm t) (encodeOracleTerm e)) + 6) / 12 =
        Nat.pair (encodeOracleTerm c)
          (Nat.pair (encodeOracleTerm t) (encodeOracleTerm e)) := by omega
    have h2 : (12 * Nat.pair (encodeOracleTerm c)
        (Nat.pair (encodeOracleTerm t) (encodeOracleTerm e)) + 6) % 12 = 6 := by omega
    have hpos : 0 < 12 * Nat.pair (encodeOracleTerm c)
        (Nat.pair (encodeOracleTerm t) (encodeOracleTerm e)) + 6 := by omega
    simp [h1, h2, hpos, Nat.unpair_pair,
      decodeOracleTerm_encodeOracleTerm c, decodeOracleTerm_encodeOracleTerm t,
      decodeOracleTerm_encodeOracleTerm e]
  | .letIn e₁ e₂ => by
    unfold encodeOracleTerm
    rw [decodeOracleTerm]
    have h1 : (12 * Nat.pair (encodeOracleTerm e₁) (encodeOracleTerm e₂) + 7) / 12 =
        Nat.pair (encodeOracleTerm e₁) (encodeOracleTerm e₂) := by omega
    have h2 : (12 * Nat.pair (encodeOracleTerm e₁) (encodeOracleTerm e₂) + 7) % 12 = 7 := by omega
    have hpos : 0 < 12 * Nat.pair (encodeOracleTerm e₁) (encodeOracleTerm e₂) + 7 := by omega
    simp [h1, h2, hpos, Nat.unpair_pair,
      decodeOracleTerm_encodeOracleTerm e₁, decodeOracleTerm_encodeOracleTerm e₂]
  | .query e => by
    unfold encodeOracleTerm
    rw [decodeOracleTerm]
    have h1 : (12 * encodeOracleTerm e + 8) / 12 = encodeOracleTerm e := by omega
    have h2 : (12 * encodeOracleTerm e + 8) % 12 = 8 := by omega
    have hpos : 0 < 12 * encodeOracleTerm e + 8 := by omega
    simp [h1, h2, hpos, decodeOracleTerm_encodeOracleTerm e]
  | .call2 e₁ e₂ sub => by
    unfold encodeOracleTerm
    rw [decodeOracleTerm]
    have h1 : (12 * Nat.pair (encodeOracleTerm e₁)
        (Nat.pair (encodeOracleTerm e₂) (encodeOracleTerm sub)) + 9) / 12 =
        Nat.pair (encodeOracleTerm e₁)
          (Nat.pair (encodeOracleTerm e₂) (encodeOracleTerm sub)) := by omega
    have h2 : (12 * Nat.pair (encodeOracleTerm e₁)
        (Nat.pair (encodeOracleTerm e₂) (encodeOracleTerm sub)) + 9) % 12 = 9 := by omega
    have hpos : 0 < 12 * Nat.pair (encodeOracleTerm e₁)
        (Nat.pair (encodeOracleTerm e₂) (encodeOracleTerm sub)) + 9 := by omega
    simp [h1, h2, hpos, Nat.unpair_pair,
      decodeOracleTerm_encodeOracleTerm e₁, decodeOracleTerm_encodeOracleTerm e₂,
      decodeOracleTerm_encodeOracleTerm sub]
  | .repFalse p e => by
    cases p with
    | mk c d =>
      unfold encodeOracleTerm
      rw [decodeOracleTerm]
      have h1 : (12 * Nat.pair (encodePolyBound ⟨c, d⟩) (encodeOracleTerm e) + 10) / 12 =
          Nat.pair (encodePolyBound ⟨c, d⟩) (encodeOracleTerm e) := by omega
      have h2 : (12 * Nat.pair (encodePolyBound ⟨c, d⟩) (encodeOracleTerm e) + 10) % 12 = 10 := by
        omega
      have hpos : 0 < 12 * Nat.pair (encodePolyBound ⟨c, d⟩) (encodeOracleTerm e) + 10 := by omega
      dsimp only
      rw [h1, h2]
      simp only [hpos, ↓reduceDIte, Nat.unpair_pair, decodeOracleTerm_encodeOracleTerm e]
      simp [encodePolyBound, decodePolyBound, Nat.unpair_pair]
  | .iter2 cnt i1 i2 s1 s2 => by
    unfold encodeOracleTerm
    rw [decodeOracleTerm]
    have h1 : (12 * Nat.pair (encodeOracleTerm cnt)
        (Nat.pair (encodeOracleTerm i1)
          (Nat.pair (encodeOracleTerm i2)
            (Nat.pair (encodeOracleTerm s1) (encodeOracleTerm s2)))) + 11) / 12 =
        Nat.pair (encodeOracleTerm cnt)
          (Nat.pair (encodeOracleTerm i1)
            (Nat.pair (encodeOracleTerm i2)
              (Nat.pair (encodeOracleTerm s1) (encodeOracleTerm s2)))) := by omega
    have h2 : (12 * Nat.pair (encodeOracleTerm cnt)
        (Nat.pair (encodeOracleTerm i1)
          (Nat.pair (encodeOracleTerm i2)
            (Nat.pair (encodeOracleTerm s1) (encodeOracleTerm s2)))) + 11) % 12 = 11 := by omega
    have hpos : 0 < 12 * Nat.pair (encodeOracleTerm cnt)
        (Nat.pair (encodeOracleTerm i1)
          (Nat.pair (encodeOracleTerm i2)
            (Nat.pair (encodeOracleTerm s1) (encodeOracleTerm s2)))) + 11 := by omega
    simp [h1, h2, hpos, Nat.unpair_pair,
      decodeOracleTerm_encodeOracleTerm cnt, decodeOracleTerm_encodeOracleTerm i1,
      decodeOracleTerm_encodeOracleTerm i2, decodeOracleTerm_encodeOracleTerm s1,
      decodeOracleTerm_encodeOracleTerm s2]

/-- `encodeOracleTerm` is injective. -/
theorem encodeOracleTerm_injective : Function.Injective encodeOracleTerm := fun t₁ t₂ h => by
  have := congrArg decodeOracleTerm h
  simpa [decodeOracleTerm_encodeOracleTerm] using this

/-- Explicit Gödel encoding of `DetOracleProg`. -/
def encodeDetProg (M : DetOracleProg) : Nat :=
  Nat.pair (encodeOracleTerm M.body) (encodePolyBound M.clock)

/-- Gödel decoding of `DetOracleProg`. -/
def decodeDetProg (n : Nat) : DetOracleProg :=
  ⟨decodeOracleTerm (Nat.unpair n).1, decodePolyBound (Nat.unpair n).2⟩

/-- `decodeDetProg` is a left inverse of `encodeDetProg`. -/
theorem decodeDetProg_encodeDetProg (M : DetOracleProg) :
    decodeDetProg (encodeDetProg M) = M := by
  cases M
  simp [encodeDetProg, decodeDetProg, Nat.unpair_pair,
    decodeOracleTerm_encodeOracleTerm, encodePolyBound, decodePolyBound]

/-- Explicit Gödel encoding of `NPOracleProg`. -/
def encodeNPProg (M : NPOracleProg) : Nat :=
  Nat.pair (encodeOracleTerm M.body)
    (Nat.pair (encodePolyBound M.clock) (encodePolyBound M.witBound))

/-- Gödel decoding of `NPOracleProg`. -/
def decodeNPProg (n : Nat) : NPOracleProg :=
  let p := Nat.unpair n
  let q := Nat.unpair p.2
  ⟨decodeOracleTerm p.1, decodePolyBound q.1, decodePolyBound q.2⟩

/-- `decodeNPProg` is a left inverse of `encodeNPProg`. -/
theorem decodeNPProg_encodeNPProg (M : NPOracleProg) :
    decodeNPProg (encodeNPProg M) = M := by
  cases M
  simp [encodeNPProg, decodeNPProg, Nat.unpair_pair,
    decodeOracleTerm_encodeOracleTerm, encodePolyBound, decodePolyBound]

/-- Encode `QuantMode` as `0, 1, 2`. -/
def encodeQuantMode : QuantMode → Nat
  | .existLe => 0
  | .forallLe => 1
  | .alternating => 2

/-- Decode `QuantMode` from `ℕ`. -/
def decodeQuantMode : Nat → QuantMode
  | 0 => .existLe
  | 1 => .forallLe
  | _ => .alternating

/-- Explicit Gödel encoding of `PSPACEOracleProg`. -/
def encodePSPACEProg (M : PSPACEOracleProg) : Nat :=
  Nat.pair (encodeOracleTerm M.body)
    (Nat.pair (encodePolyBound M.clock)
      (Nat.pair (encodePolyBound M.altBound) (encodeQuantMode M.mode)))

/-- Gödel decoding of `PSPACEOracleProg`. -/
def decodePSPACEProg (n : Nat) : PSPACEOracleProg :=
  let p := Nat.unpair n
  let q := Nat.unpair p.2
  let r := Nat.unpair q.2
  ⟨decodeOracleTerm p.1, decodePolyBound q.1, decodePolyBound r.1, decodeQuantMode r.2⟩

/-- `decodePSPACEProg` is a left inverse of `encodePSPACEProg`. -/
theorem decodePSPACEProg_encodePSPACEProg (M : PSPACEOracleProg) :
    decodePSPACEProg (encodePSPACEProg M) = M := by
  rcases M with ⟨b, c, a, m⟩
  cases m <;>
    simp [encodePSPACEProg, decodePSPACEProg, encodeQuantMode, decodeQuantMode, Nat.unpair_pair,
      decodeOracleTerm_encodeOracleTerm, encodePolyBound, decodePolyBound]

/-- Bijective enumeration `DetOracleProg ≃ Nat` via `Denumerable`. -/
noncomputable def detProgEquivNat : DetOracleProg ≃ Nat := by
  letI : Infinite DetOracleProg :=
    Infinite.of_injective (fun n : Nat => ⟨.var n, ⟨1, 0⟩⟩)
      (fun a b h => by cases h; rfl)
  letI : Encodable DetOracleProg :=
    ⟨encodeDetProg, fun n => some (decodeDetProg n), fun M => by
      simp [decodeDetProg_encodeDetProg]⟩
  letI : Denumerable DetOracleProg := Denumerable.ofEncodableOfInfinite DetOracleProg
  exact Denumerable.eqv DetOracleProg

/-- Bijective enumeration `NPOracleProg ≃ Nat` via `Denumerable`. -/
noncomputable def npProgEquivNat : NPOracleProg ≃ Nat := by
  letI : Infinite NPOracleProg :=
    Infinite.of_injective (fun n : Nat => ⟨.var n, ⟨1, 0⟩, ⟨1, 0⟩⟩)
      (fun a b h => by cases h; rfl)
  letI : Encodable NPOracleProg :=
    ⟨encodeNPProg, fun n => some (decodeNPProg n), fun M => by
      simp [decodeNPProg_encodeNPProg]⟩
  letI : Denumerable NPOracleProg := Denumerable.ofEncodableOfInfinite NPOracleProg
  exact Denumerable.eqv NPOracleProg

/-- Bijective enumeration `PSPACEOracleProg ≃ Nat` via `Denumerable`. -/
noncomputable def pspaceProgEquivNat : PSPACEOracleProg ≃ Nat := by
  letI : Infinite PSPACEOracleProg :=
    Infinite.of_injective (fun n : Nat => ⟨.var n, ⟨1, 0⟩, ⟨1, 0⟩, .existLe⟩)
      (fun a b h => by cases h; rfl)
  letI : Encodable PSPACEOracleProg :=
    ⟨encodePSPACEProg, fun n => some (decodePSPACEProg n), fun M => by
      simp [decodePSPACEProg_encodePSPACEProg]⟩
  letI : Denumerable PSPACEOracleProg := Denumerable.ofEncodableOfInfinite PSPACEOracleProg
  exact Denumerable.eqv PSPACEOracleProg

/-! ## Section 4: Complexity Classes, Reducibilities, Immunity, Patch Invariance, and ROH -/

/-- Relativized deterministic polynomial time `P^A`. -/
def InP (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ M : DetOracleProg, M.decides A L

/-- Relativized nondeterministic polynomial time `NP^A`. -/
def InNP (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ M : NPOracleProg, M.decides A L

/-- Relativized co-nondeterministic polynomial time `co-NP^A`. -/
def InCoNP (A : Oracle) (L : Word → Prop) : Prop :=
  InNP A (fun x => ¬ L x)

/-- Relativized polynomial space `PSPACE^A` (via alternating polynomial time `APTIME^A`). -/
def InPSPACE (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ M : PSPACEOracleProg, M.decides A L

/-- Relativized polynomial-time many-one reducibility `L₁ ≤_m^{p,A} L₂`. -/
def RedM (A : Oracle) (L₁ L₂ : Word → Prop) : Prop :=
  ∃ M : DetOracleProg, ∀ x : Word, ∃ v tr rem,
    M.run A x = some (v, tr, rem) ∧ (L₁ x ↔ L₂ v)

/-- Relativized polynomial-time Turing reducibility `L₁ ≤_T^{p,A} L₂` via oracle join `A ⊕ L₂`. -/
def RedT (A : Oracle) (L₁ L₂ : Word → Prop) : Prop :=
  ∃ B : Oracle, (∀ w : Word, B w = true ↔ L₂ w) ∧ InP (oracleJoin A B) L₁

/-- A language is sparse if the number of accepted strings of length `n` is polynomially bounded. -/
def IsSparse (L : Word → Prop) : Prop :=
  ∃ p : PolyBound, ∀ n : Nat,
    letI := Classical.decPred L
    (Finset.univ.filter (fun f : Fin n → Bool => L (List.ofFn f))).card ≤ p.eval n

/-- A language is infinite if it contains strings of arbitrarily large length. -/
def IsInfinite (L : Word → Prop) : Prop :=
  ∀ N : Nat, ∃ x : Word, N ≤ x.length ∧ L x

/-- A language `L` is `P^A`-immune if `L` is infinite and contains no infinite `P^A` subset. -/
def IsPImmune (A : Oracle) (L : Word → Prop) : Prop :=
  IsInfinite L ∧ ∀ L' : Word → Prop, InP A L' → (∀ x, L' x → L x) → ¬ IsInfinite L'

/-- A language `L` is `P^A`-bi-immune if both `L` and its complement are `P^A`-immune. -/
def IsPBiImmune (A : Oracle) (L : Word → Prop) : Prop :=
  IsPImmune A L ∧ IsPImmune A (fun x => ¬ L x)

/-- An oracle property `Φ : Oracle → Prop` is an acceptable finite-perturbation-invariant
relativization if its truth value is preserved under every finite modification of the oracle. -/
def IsAcceptableRelativization (Φ : Oracle → Prop) : Prop :=
  ∀ A B : Oracle, FinitePerturb A B → (Φ A ↔ Φ B)

/-- `P^A`-immune languages cannot belong to `P^A`. -/
theorem isPImmune_not_inP {A : Oracle} {L : Word → Prop} (h : IsPImmune A L) : ¬ InP A L :=
  fun hP => h.2 L hP (fun _ hx => hx) h.1

/-- `P^A`-bi-immune languages cannot belong to `P^A`. -/
theorem isPBiImmune_not_inP {A : Oracle} {L : Word → Prop} (h : IsPBiImmune A L) : ¬ InP A L :=
  isPImmune_not_inP h.1

/-- `P^A` is closed under complement. -/
theorem inP_complement {A : Oracle} {L : Word → Prop} (h : InP A L) :
    InP A (fun x => ¬ L x) := by
  rcases h with ⟨M, hM⟩
  refine ⟨⟨.ite M.body (.constWord []) (.constWord [true]),
    ⟨M.clock.c + 2, M.clock.d⟩⟩, ?_⟩
  intro x
  rcases hM x with ⟨v, tr, rem, hrun, hiff⟩
  have hle : M.clock.eval x.length + 2 ≤ (PolyBound.mk (M.clock.c + 2) M.clock.d).eval x.length := by
    unfold PolyBound.eval
    have hpow : 1 ≤ (x.length + 1) ^ M.clock.d := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hrun' := evalTerm_fuel_mono (show M.clock.eval x.length ≤
      (PolyBound.mk (M.clock.c + 2) M.clock.d).eval x.length - 1 by omega) hrun
  have hfuel : (PolyBound.mk (M.clock.c + 2) M.clock.d).eval x.length =
      ((PolyBound.mk (M.clock.c + 2) M.clock.d).eval x.length - 1) + 1 := by omega
  unfold DetOracleProg.run
  rw [hfuel]
  simp only [evalTerm, hrun']
  have hmin : min (rem + ((PolyBound.mk (M.clock.c + 2) M.clock.d).eval x.length - 1 -
      M.clock.eval x.length))
      ((PolyBound.mk (M.clock.c + 2) M.clock.d).eval x.length - 1) =
      rem + ((PolyBound.mk (M.clock.c + 2) M.clock.d).eval x.length - 1 -
        M.clock.eval x.length) := by
    have := evalTerm_rem_le hrun
    omega
  rw [hmin]
  have hrem_pos : 1 ≤ rem + ((PolyBound.mk (M.clock.c + 2) M.clock.d).eval x.length - 1 -
      M.clock.eval x.length) := by omega
  cases hv : v.isEmpty with
  | true =>
    let f0 := rem + ((PolyBound.mk (M.clock.c + 2) M.clock.d).eval x.length - 1 -
        M.clock.eval x.length) - 1
    have hf0 : rem + ((PolyBound.mk (M.clock.c + 2) M.clock.d).eval x.length - 1 -
        M.clock.eval x.length) = f0 + 1 := by omega
    rw [hf0]
    simp only [↓reduceIte, evalTerm]
    exact ⟨[true], tr ++ [], _, rfl, by simp [hiff, hv]⟩
  | false =>
    let f0 := rem + ((PolyBound.mk (M.clock.c + 2) M.clock.d).eval x.length - 1 -
        M.clock.eval x.length) - 1
    have hf0 : rem + ((PolyBound.mk (M.clock.c + 2) M.clock.d).eval x.length - 1 -
        M.clock.eval x.length) = f0 + 1 := by omega
    rw [hf0]
    simp only [Bool.false_eq_true, ↓reduceIte, evalTerm]
    exact ⟨[], tr ++ [], _, rfl, by simp [hiff, hv]⟩

/-- Two environments with identical `getD i []` for all `i` evaluate identically under `evalTerm`. -/
theorem evalTerm_env_ext (A : Oracle) :
    ∀ fuel : Nat,
      (∀ env₁ env₂ t, (∀ i, env₁.getD i [] = env₂.getD i []) →
        evalTerm A fuel env₁ t = evalTerm A fuel env₂ t) ∧
      (∀ env₁ env₂ s1 s2 vc a1 a2 tr0, (∀ i, env₁.getD i [] = env₂.getD i []) →
        evalIter2 A fuel env₁ s1 s2 vc a1 a2 tr0 = evalIter2 A fuel env₂ s1 s2 vc a1 a2 tr0) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    have hcons_ext : ∀ (w : Word) (e1 e2 : List Word),
        (∀ i, e1.getD i [] = e2.getD i []) →
        ∀ i, (w :: e1).getD i [] = (w :: e2).getD i [] := by
      intro w e1 e2 h i
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        simpa [List.getD_eq_getElem?_getD] using h i
    constructor
    · intro env₁ env₂ t h
      cases fuel with
      | zero => simp [evalTerm]
      | succ fuel =>
        cases t with
        | var i => simp only [evalTerm, h i]
        | constWord w => simp only [evalTerm]
        | consBit b e =>
          simp only [evalTerm, (ih fuel (by omega)).1 env₁ env₂ e h]
        | tailWord e =>
          simp only [evalTerm, (ih fuel (by omega)).1 env₁ env₂ e h]
        | headWord e =>
          simp only [evalTerm, (ih fuel (by omega)).1 env₁ env₂ e h]
        | eqWord e₁ e₂ =>
          simp only [evalTerm, (ih fuel (by omega)).1 env₁ env₂ e₁ h]
          cases evalTerm A fuel env₂ e₁ with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            simp only [(ih (min f1 fuel) (by omega)).1 env₁ env₂ e₂ h]
        | ite c t e =>
          simp only [evalTerm, (ih fuel (by omega)).1 env₁ env₂ c h]
          cases evalTerm A fuel env₂ c with
          | none => rfl
          | some rc =>
            rcases rc with ⟨vc, trc, fc⟩
            simp only [(ih (min fc fuel) (by omega)).1 env₁ env₂ _ h]
        | letIn e₁ e₂ =>
          simp only [evalTerm, (ih fuel (by omega)).1 env₁ env₂ e₁ h]
          cases evalTerm A fuel env₂ e₁ with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            simp only [(ih (min f1 fuel) (by omega)).1 (v1 :: env₁) (v1 :: env₂) e₂
              (hcons_ext v1 env₁ env₂ h)]
        | query e =>
          simp only [evalTerm, (ih fuel (by omega)).1 env₁ env₂ e h]
        | call2 e₁ e₂ sub =>
          simp only [evalTerm, (ih fuel (by omega)).1 env₁ env₂ e₁ h]
          cases evalTerm A fuel env₂ e₁ with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            simp only [(ih (min f1 fuel) (by omega)).1 env₁ env₂ e₂ h]
        | repFalse p e =>
          simp only [evalTerm, (ih fuel (by omega)).1 env₁ env₂ e h]
        | iter2 cnt i1 i2 s1 s2 =>
          simp only [evalTerm, (ih fuel (by omega)).1 env₁ env₂ cnt h]
          cases evalTerm A fuel env₂ cnt with
          | none => rfl
          | some rc =>
            rcases rc with ⟨vc, trc, fc⟩
            simp only [(ih (min fc fuel) (by omega)).1 env₁ env₂ i1 h]
            cases evalTerm A (min fc fuel) env₂ i1 with
            | none => rfl
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              simp only [(ih (min f1 (min fc fuel)) (by omega)).1 env₁ env₂ i2 h]
              cases evalTerm A (min f1 (min fc fuel)) env₂ i2 with
              | none => rfl
              | some r2 =>
                rcases r2 with ⟨v2, tr2, f2⟩
                exact (ih (min f2 (min f1 (min fc fuel))) (by omega)).2
                  env₁ env₂ s1 s2 vc v1 v2 (trc ++ tr1 ++ tr2) h
    · intro env₁ env₂ s1 s2 vc a1 a2 tr0 h
      cases vc with
      | nil => simp [evalIter2]
      | cons b vc' =>
        cases fuel with
        | zero => simp [evalIter2]
        | succ fuel =>
          simp only [evalIter2]
          have he3 := hcons_ext a1 _ _ (hcons_ext a2 _ _ (hcons_ext (b :: vc') env₁ env₂ h))
          rw [(ih fuel (by omega)).1 _ _ s1 he3]
          cases evalTerm A fuel (a1 :: a2 :: (b :: vc') :: env₂) s1 with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨a1', tr1, f1⟩
            dsimp only
            rw [(ih (min f1 fuel) (by omega)).1 _ _ s2 he3]
            cases evalTerm A (min f1 fuel) (a1 :: a2 :: (b :: vc') :: env₂) s2 with
            | none => rfl
            | some r2 =>
              rcases r2 with ⟨a2', tr2, f2⟩
              dsimp only
              exact (ih (min f2 (min f1 fuel)) (by omega)).2
                env₁ env₂ s1 s2 vc' a1' a2' (tr0 ++ tr1 ++ tr2) h

/-- Every `P^A` language belongs to `NP^A`. -/
theorem inP_imp_inNP {A : Oracle} {L : Word → Prop} (h : InP A L) : InNP A L := by
  rcases h with ⟨M, hM⟩
  refine ⟨⟨.call2 (.var 0) (.constWord []) M.body, ⟨M.clock.c + 4, M.clock.d⟩, ⟨0, 0⟩⟩, ?_, ?_⟩
  · intro x w _
    rcases hM x with ⟨v, tr, rem, hrun, _⟩
    set F := (PolyBound.mk (M.clock.c + 4) M.clock.d).eval x.length
    have hle : M.clock.eval x.length + 3 ≤ F := by
      unfold F PolyBound.eval
      have hpow : 1 ≤ (x.length + 1) ^ M.clock.d := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hrun' := evalTerm_fuel_mono (show M.clock.eval x.length ≤ F - 3 by omega) hrun
    have hget : ∀ i : Nat, ([x] : List Word).getD i [] = ([x, []] : List Word).getD i [] := by
      intro i; cases i with | zero => rfl | succ j => cases j <;> rfl
    have hrun_pad : evalTerm A (F - 3) [x, []] M.body =
        some (v, tr, rem + (F - 3 - M.clock.eval x.length)) := by
      rw [← (evalTerm_env_ext A (F - 3)).1 [x] [x, []] M.body hget]; exact hrun'
    have hrem := evalTerm_rem_le hrun
    refine ⟨v, tr, rem + (F - 3 - M.clock.eval x.length), ?_⟩
    have hF3 : F = (F - 3) + 3 := by omega
    rw [hF3]
    simp only [evalTerm, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      Nat.min_eq_left (show F - 3 + 1 ≤ F - 3 + 2 by omega),
      Nat.min_eq_left (show F - 3 ≤ F - 3 + 1 by omega), hrun_pad, List.nil_append]
    have hmin : min (rem + (F - 3 - M.clock.eval x.length)) (F - 3) =
        rem + (F - 3 - M.clock.eval x.length) := by omega
    simp [hmin]
  · intro x
    rcases hM x with ⟨v, tr, rem, hrun, hiff⟩
    set F := (PolyBound.mk (M.clock.c + 4) M.clock.d).eval x.length
    have hle : M.clock.eval x.length + 3 ≤ F := by
      unfold F PolyBound.eval
      have hpow : 1 ≤ (x.length + 1) ^ M.clock.d := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have heval : ∀ w : Word, evalTerm A F [x, w] (.call2 (.var 0) (.constWord []) M.body) =
        some (v, tr, rem + (F - 3 - M.clock.eval x.length)) := by
      intro w
      have hrun' := evalTerm_fuel_mono (show M.clock.eval x.length ≤ F - 3 by omega) hrun
      have hget : ∀ i : Nat, ([x] : List Word).getD i [] = ([x, []] : List Word).getD i [] := by
        intro i; cases i with | zero => rfl | succ j => cases j <;> rfl
      have hrun_pad : evalTerm A (F - 3) [x, []] M.body =
          some (v, tr, rem + (F - 3 - M.clock.eval x.length)) := by
        rw [← (evalTerm_env_ext A (F - 3)).1 [x] [x, []] M.body hget]; exact hrun'
      have hrem := evalTerm_rem_le hrun
      have hF3 : F = (F - 3) + 3 := by omega
      rw [hF3]
      simp only [evalTerm, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        Nat.min_eq_left (show F - 3 + 1 ≤ F - 3 + 2 by omega),
        Nat.min_eq_left (show F - 3 ≤ F - 3 + 1 by omega), hrun_pad, List.nil_append]
      have hmin : min (rem + (F - 3 - M.clock.eval x.length)) (F - 3) =
          rem + (F - 3 - M.clock.eval x.length) := by omega
      simp [hmin]
    unfold NPOracleProg.accepts NPOracleProg.verify
    constructor
    · intro hLx; exact ⟨[], by simp [PolyBound.eval], by rw [heval []]; exact hiff.mp hLx⟩
    · rintro ⟨w, _, hw⟩; rw [heval w] at hw; exact hiff.mpr hw

/-- Every `P^A` language belongs to `co-NP^A`. -/
theorem inP_imp_inCoNP {A : Oracle} {L : Word → Prop} (h : InP A L) : InCoNP A L :=
  inP_imp_inNP (inP_complement h)

/-- `L ∈ co-NP^A` iff its complement is in `NP^A`. -/
theorem inCoNP_iff_inNP_not (A : Oracle) (L : Word → Prop) :
    InCoNP A L ↔ InNP A (fun x => ¬ L x) := Iff.rfl

/-- Every `NP^A` language belongs to `PSPACE^A`. -/
theorem inNP_imp_inPSPACE {A : Oracle} {L : Word → Prop} (h : InNP A L) : InPSPACE A L := by
  rcases h with ⟨M, htot, hdec⟩
  refine ⟨⟨M.body, M.clock, M.witBound, .existLe⟩, htot, fun x => ?_⟩
  rw [hdec x]
  unfold NPOracleProg.accepts NPOracleProg.verify PSPACEOracleProg.accepts
  simp only [List.any_eq_true, mem_allWordsLe_iff]

/-- Every `co-NP^A` language belongs to `PSPACE^A`. -/
theorem inCoNP_imp_inPSPACE {A : Oracle} {L : Word → Prop} (h : InCoNP A L) : InPSPACE A L := by
  rcases h with ⟨M, htot, hdec⟩
  let negBody : OracleTerm := .ite M.body (.constWord []) (.constWord [true])
  let clk : PolyBound := ⟨M.clock.c + 2, M.clock.d⟩
  have heval : ∀ (x w : Word), w.length ≤ M.witBound.eval x.length →
      ∃ v tr rem, evalTerm A (M.clock.eval x.length) [x, w] M.body = some (v, tr, rem) ∧
        evalTerm A (clk.eval x.length) [x, w] negBody =
          some (if v.isEmpty then [true] else [], tr,
            rem + (clk.eval x.length - 1 - M.clock.eval x.length) - 1) := by
    intro x w hw
    rcases htot x w hw with ⟨v, tr, rem, hrun⟩
    have hle : M.clock.eval x.length + 2 ≤ clk.eval x.length := by
      unfold clk PolyBound.eval
      have hpow : 1 ≤ (x.length + 1) ^ M.clock.d := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hrun' := evalTerm_fuel_mono (show M.clock.eval x.length ≤ clk.eval x.length - 1 by omega) hrun
    have hrem := evalTerm_rem_le hrun
    refine ⟨v, tr, rem, hrun, ?_⟩
    have hF1 : clk.eval x.length = (clk.eval x.length - 1) + 1 := by omega
    rw [hF1]
    simp only [negBody, evalTerm, hrun',
      Nat.min_eq_left (show rem + (clk.eval x.length - 1 - M.clock.eval x.length) ≤
        clk.eval x.length - 1 by omega)]
    let f0 := rem + (clk.eval x.length - 1 - M.clock.eval x.length) - 1
    have hf0 : rem + (clk.eval x.length - 1 - M.clock.eval x.length) = f0 + 1 := by omega
    rw [hf0]
    cases hv : v.isEmpty <;> simp [evalTerm, f0]
  refine ⟨⟨negBody, clk, M.witBound, .forallLe⟩, ?_, ?_⟩
  · intro x w hw
    rcases heval x w hw with ⟨v, tr, rem, _, hneg⟩
    exact ⟨_, _, _, hneg⟩
  · intro x
    have hnot : L x ↔ ¬ M.accepts A x := by
      have h1 := hdec x
      constructor
      · intro hLx hacc; exact (h1.mpr hacc) hLx
      · intro hna; by_contra hno; exact hna (h1.mp hno)
    rw [hnot]
    unfold NPOracleProg.accepts NPOracleProg.verify PSPACEOracleProg.accepts
    simp only [List.all_eq_true, mem_allWordsLe_iff, not_exists, not_and]
    constructor
    · intro hall w hw
      rcases heval x w hw with ⟨v, tr, rem, hrun, hneg⟩
      rw [hneg]
      have hfalse := hall w hw
      rw [hrun] at hfalse
      cases hv : v.isEmpty <;> simp [hv] at hfalse ⊢
    · intro hall w hw hacc
      rcases heval x w hw with ⟨v, tr, rem, hrun, hneg⟩
      have htrue := hall w hw
      rw [hneg] at htrue
      rw [hrun] at hacc
      cases hv : v.isEmpty <;> simp [hv] at hacc htrue

/-- Constant empty language is in `P^A` for every oracle `A`. -/
theorem inP_const_false (A : Oracle) : InP A (fun _ => False) :=
  ⟨⟨.constWord [], ⟨1, 0⟩⟩, fun x => ⟨[], [], 1, by simp [DetOracleProg.run, PolyBound.eval, evalTerm],
    by simp⟩⟩

/-- Constant universal language is in `P^A` for every oracle `A`. -/
theorem inP_const_true (A : Oracle) : InP A (fun _ => True) :=
  ⟨⟨.constWord [true], ⟨1, 0⟩⟩, fun x => ⟨[true], [], 1,
    by simp [DetOracleProg.run, PolyBound.eval, evalTerm], by simp⟩⟩

/-- Formal unrelativized Bennett–Gill Random Oracle Hypothesis for a predicate `Φ`. -/
def ROH_unrelativized (Φ : Oracle → Prop) : Prop :=
  HasMeasureOne Φ → Φ emptyOracle

/-- Formal relativized-over-base-oracle Random Oracle Hypothesis for a predicate `Φ`. -/
def ROH_relativized (Φ : Oracle → Prop) : Prop :=
  ∀ B : Oracle, HasMeasureOne (fun A => Φ (oracleJoin B A)) → Φ B

/-- Universal Unrelativized Random Oracle Hypothesis over all finite-perturbation-invariant
relativized statements. -/
def UnrelativizedROH : Prop :=
  ∀ Φ : Oracle → Prop, IsAcceptableRelativization Φ → ROH_unrelativized Φ

/-- Universal Relativized Random Oracle Hypothesis over all finite-perturbation-invariant
relativized statements. -/
def RelativizedROH : Prop :=
  ∀ Φ : Oracle → Prop, IsAcceptableRelativization Φ → ROH_relativized Φ

end PNP.Kurtz83CantorMeasureOracleCore

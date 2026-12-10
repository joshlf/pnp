/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Boppana86MonotoneDepthCircuitCore
import PNP.LRT22EntropyAndInfoTheoryCore

/-!
# Composition Complexity, Self-Containing Reduction, and Partial Hamming Weight Key Lemma

This module formalizes `k`-local function composition (`CC_k`), self-containing families,
variable-query reduction, the partial Hamming weight information-theoretic key lemma, and the
total Hamming weight composition lower bound from Victor Lecomte, Prasanna Ramakrishnan, and
Li-Yang Tan, *"The Composition Complexity of Majority"*, *37th Computational Complexity Conference
(CCC 2022)*, LIPIcs Vol. 234, Art. 19, pp. 19:1–19:26, `https://doi.org/10.4230/LIPIcs.CCC.2022.19`
and `https://doi.org/10.48550/arXiv.2205.02374`.

## Main Components

1. **Bit-Flip Operations, `k`-Locality, and `compComplexity` (`Section 1`):**
   - `flipBit`, `setBit`, `hammingWeight` update identities, `DependsOn`, `IsKLocal`,
     `CompDecomp`, and `compComplexity` (`CC_k`).
2. **Self-Containing Families and Query-Degree Reduction (`Section 2`):**
   - `SelfContaining`, `maj_selfContaining`, `every_var_queried_maj`, `every_var_queried_hw`,
     `exists_low_deg_subset`, and `lemma11_query_reduction` using integer floor `q := ⌊mk / (n - n')⌋`.
3. **Partial Hamming Weight Key Lemma (`Section 3`):**
   - `exists_upward_jump` (telescoping sparse jump bound) and `lemma26_partial_hw_condEntropy_le`
     unified at cutoff `C₀ = 23` (`Pr[X^{⊕ i} ∉ D] ≤ 2^{-23q}` and
     `H[X_i | g_1(X), ..., g_m(X)] ≤ 1 + Pr[X^{⊕ i} ∉ D] - 2^{-23q}`).
4. **Total `HW_n` Lower Bound and Partial `Cor 27` (`Section 4`):**
   - `lemma22_total_hw_mutualInfo_lb`, `cor23_total_hw_m_lb`, `thm24_hw_compComplexity_lb`,
     and `cor27_partial_hw_m_lb` (`C = 24`).
-/

set_option autoImplicit false

namespace PNP.LRT22CompositionAndPartialHWCore

open scoped BigOperators
open Finset
open PNP.Boppana86
open PNP.LRT22EntropyAndInfoTheoryCore

/-! ## Section 1: Input Operations, `k`-Locality, and Composition Complexity -/

/-- Flip coordinate `i` of Boolean vector `x : Fin n → Bool` (`x^{⊕ i}`). -/
def flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

/-- Set coordinate `i` of Boolean vector `x : Fin n → Bool` to `b` (`x^{i ↦ b}`). -/
def setBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  Function.update x i b

/-- Flipping coordinate `i` negates `x i`. -/
@[simp] theorem flipBit_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipBit x i i = !x i := by
  simp [flipBit]

/-- Flipping coordinate `i` leaves all other coordinates `j ≠ i` unchanged. -/
@[simp] theorem flipBit_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, h]

/-- `flipBit` is an involution. -/
@[simp] theorem flipBit_flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Setting coordinate `i` sets `x i` to `b`. -/
@[simp] theorem setBit_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    setBit x i b i = b := by
  simp [setBit]

/-- Setting coordinate `i` preserves all `j ≠ i`. -/
@[simp] theorem setBit_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (b : Bool) (h : j ≠ i) :
    setBit x i b j = x j := by
  simp [setBit, h]

/-- Setting coordinate `i` to `false` on `flipBit x i` gives `setBit x i false`. -/
@[simp] theorem setBit_flipBit_false {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    setBit (flipBit x i) i false = setBit x i false := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- `setBit x i false` equals `x` when `x i = false` and `flipBit x i` when `x i = true`. -/
theorem setBit_false_eq_ite {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    setBit x i false = if x i then flipBit x i else x := by
  ext j
  by_cases h : j = i
  · subst h; cases hx : x j <;> simp [hx]
  · cases hx : x i <;> simp [h]

/-- Flipping a `false` coordinate increases `hammingWeight` by `1`. -/
theorem hammingWeight_flipBit_of_false {n : ℕ} (x : Fin n → Bool) (i : Fin n) (h : x i = false) :
    hammingWeight (flipBit x i) = hammingWeight x + 1 := by
  unfold hammingWeight
  have heq : (Finset.univ.filter fun j : Fin n => flipBit x i j = true) =
      insert i (Finset.univ.filter fun j : Fin n => x j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [hj]
  rw [heq, Finset.card_insert_of_notMem]
  simp [h]

/-- Flipping a `true` coordinate decreases `hammingWeight` by `1`. -/
theorem hammingWeight_flipBit_of_true {n : ℕ} (x : Fin n → Bool) (i : Fin n) (h : x i = true) :
    hammingWeight (flipBit x i) + 1 = hammingWeight x := by
  have h1 := hammingWeight_flipBit_of_false (flipBit x i) i (by simp [h])
  simpa using h1.symm

/-- Setting a `true` coordinate to `false` decreases `hammingWeight` by `1`. -/
theorem hammingWeight_setBit_false_of_true {n : ℕ} (x : Fin n → Bool) (i : Fin n) (h : x i = true) :
    hammingWeight (setBit x i false) + 1 = hammingWeight x := by
  have hset : setBit x i false = flipBit x i := by
    rw [setBit_false_eq_ite, h]; rfl
  rw [hset]
  exact hammingWeight_flipBit_of_true x i h

/-- Setting a `false` coordinate to `false` leaves `hammingWeight` unchanged. -/
theorem hammingWeight_setBit_false_of_false {n : ℕ} (x : Fin n → Bool) (i : Fin n) (h : x i = false) :
    hammingWeight (setBit x i false) = hammingWeight x := by
  have hset : setBit x i false = x := by rw [setBit_false_eq_ite, h]; rfl
  rw [hset]

/-- `hammingWeight x ≤ n` for any `x : Fin n → Bool`. -/
theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  unfold hammingWeight
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- A function `g` depends only on coordinates in `I` if flipping any `i ∉ I` preserves `g`. -/
def DependsOn {n : ℕ} {D : Type*} (I : Finset (Fin n)) (g : (Fin n → Bool) → D) : Prop :=
  ∀ x : Fin n → Bool, ∀ i ∉ I, g (flipBit x i) = g x

/-- Agreement on `I` forces equality of any function depending only on `I`. -/
theorem DependsOn.eq_of_agree {n : ℕ} {D : Type*} {I : Finset (Fin n)}
    {g : (Fin n → Bool) → D} (hg : DependsOn I g) :
    ∀ x y : Fin n → Bool, (∀ i ∈ I, x i = y i) → g x = g y := by
  suffices h : ∀ d : ℕ, ∀ x y : Fin n → Bool,
      (Finset.univ.filter fun i : Fin n => x i ≠ y i).card ≤ d →
      (∀ i ∈ I, x i = y i) → g x = g y from
    fun x y hxy => h n x y (le_trans (Finset.card_filter_le _ _) (by simp)) hxy
  intro d
  induction d with
  | zero =>
      intro x y hcard _
      have he : Finset.univ.filter (fun i : Fin n => x i ≠ y i) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hxy : x = y := by
        ext i
        by_contra hne
        have hmem : i ∈ Finset.univ.filter (fun i : Fin n => x i ≠ y i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [he] at hmem
        exact Finset.notMem_empty i hmem
      subst hxy; rfl
  | succ d ih =>
      intro x y hcard hagree
      by_cases hzero : (Finset.univ.filter fun i : Fin n => x i ≠ y i).card = 0
      · exact ih x y (by omega) hagree
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
        rw [Finset.mem_filter] at hi
        have hiI : i ∉ I := fun hmem => hi.2 (hagree i hmem)
        have hflip : g (flipBit x i) = g x := hg x i hiI
        have hcard' : (Finset.univ.filter fun j : Fin n => flipBit x i j ≠ y j).card ≤ d := by
          have hsub : Finset.univ.filter (fun j : Fin n => flipBit x i j ≠ y j) ⊆
              (Finset.univ.filter fun j : Fin n => x j ≠ y j).erase i := by
            intro j hj
            rw [Finset.mem_filter] at hj
            have hji : j ≠ i := by
              intro heq; subst heq
              simp only [flipBit_self] at hj
              cases hx : x j <;> cases hy : y j <;> simp_all
            rw [Finset.mem_erase, Finset.mem_filter]
            exact ⟨hji, Finset.mem_univ j, by simpa [hji] using hj.2⟩
          have hi_mem : i ∈ Finset.univ.filter (fun j : Fin n => x j ≠ y j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2⟩
          have her := Finset.card_erase_lt_of_mem hi_mem
          exact Nat.le_of_lt_succ (lt_of_le_of_lt (Finset.card_le_card hsub) (lt_of_lt_of_le her hcard))
        have hagree' : ∀ j ∈ I, flipBit x i j = y j := fun j hj => by
          have hji : j ≠ i := fun heq => hiI (heq ▸ hj)
          simp [hji, hagree j hj]
        rw [← hflip]
        exact ih (flipBit x i) y hcard' hagree'

/-- A Boolean function `g` is `k`-local if it depends on at most `k` coordinates. -/
def IsKLocal {n : ℕ} (k : ℕ) (g : (Fin n → Bool) → Bool) : Prop :=
  ∃ I : Finset (Fin n), I.card ≤ k ∧ DependsOn I g

/-- `k`-composition complexity `CC_k(f)`: minimum `m` such that `f(x) = h(g_1(x), ..., g_m(x))`
with each `g_j` being `k`-local. -/
noncomputable def compComplexity {n : ℕ} {D : Type} (k : ℕ) (f : (Fin n → Bool) → D) : ℕ :=
  sInf { m : ℕ | ∃ (g : Fin m → (Fin n → Bool) → Bool) (h : (Fin m → Bool) → D),
    (∀ j, IsKLocal k (g j)) ∧ ∀ x, f x = h (fun j => g j x) }

/-- Explicit `k`-local composition decomposition of `f` using `m` inner Boolean functions with
witnessed query supports `supp j`. -/
structure CompDecomp {n : ℕ} {D : Type} (k m : ℕ) (f : (Fin n → Bool) → D) where
  -- Inner Boolean functions.
  g : Fin m → (Fin n → Bool) → Bool
  -- Witnessed coordinate support queried by each inner function.
  supp : Fin m → Finset (Fin n)
  -- Each support has size at most `k`.
  supp_card : ∀ j, (supp j).card ≤ k
  -- Each inner function depends only on `supp j`.
  g_depends : ∀ j, DependsOn (supp j) (g j)
  -- Outer combining function.
  h : (Fin m → Bool) → D
  -- Exact computation witness `f x = h(g_1(x), ..., g_m(x))`.
  computes : ∀ x, f x = h (fun j => g j x)

/-- Upper bound on `compComplexity` from an explicit `CompDecomp`. -/
theorem compComplexity_le_of_decomp {n : ℕ} {D : Type} {k m : ℕ} {f : (Fin n → Bool) → D}
    (C : CompDecomp k m f) : compComplexity k f ≤ m :=
  Nat.sInf_le ⟨C.g, C.h, fun j => ⟨C.supp j, C.supp_card j, C.g_depends j⟩, C.computes⟩

/-- Every function has a trivial `n`-component `1`-local decomposition when `1 ≤ k`. -/
theorem exists_compDecomp_of_pos {n k : ℕ} {D : Type} (hk : 1 ≤ k)
    (f : (Fin n → Bool) → D) : Nonempty (CompDecomp k n f) := by
  refine ⟨⟨fun j x => x j, fun j => {j}, fun j => by simpa using hk,
    fun j x i hi => by
      have hij : j ≠ i := fun h => hi (by simp [h])
      simp [hij],
    f, fun x => rfl⟩⟩

/-- Extract an optimal `CompDecomp k (compComplexity k f) f` whenever any decomposition exists. -/
theorem exists_optimal_compDecomp {n k : ℕ} {D : Type} (f : (Fin n → Bool) → D)
    (hex : ∃ m, Nonempty (CompDecomp k m f)) :
    Nonempty (CompDecomp k (compComplexity k f) f) := by
  obtain ⟨m, ⟨C⟩⟩ := hex
  have hne : ({ m : ℕ | ∃ (g : Fin m → (Fin n → Bool) → Bool) (h : (Fin m → Bool) → D),
      (∀ j, IsKLocal k (g j)) ∧ ∀ x, f x = h (fun j => g j x) }).Nonempty :=
    ⟨m, C.g, C.h, fun j => ⟨C.supp j, C.supp_card j, C.g_depends j⟩, C.computes⟩
  obtain ⟨g, h, hloc, hcomp⟩ := Nat.sInf_mem hne
  choose supp hcard hdep using hloc
  exact ⟨⟨g, supp, hcard, hdep, h, hcomp⟩⟩

/-- Number of inner functions in `C` whose support includes variable `i`. -/
def CompDecomp.varDeg {n k m : ℕ} {D : Type} {f : (Fin n → Bool) → D}
    (C : CompDecomp k m f) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin m => i ∈ C.supp j).card

/-- Double counting: total variable query degree across all `n` variables is at most `m * k`. -/
theorem CompDecomp.sum_varDeg_le {n k m : ℕ} {D : Type} {f : (Fin n → Bool) → D}
    (C : CompDecomp k m f) : ∑ i : Fin n, C.varDeg i ≤ m * k := by
  have hrew : ∑ i : Fin n, C.varDeg i = ∑ j : Fin m, (C.supp j).card := by
    unfold CompDecomp.varDeg
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hrew]
  calc ∑ j : Fin m, (C.supp j).card ≤ ∑ _j : Fin m, k :=
        Finset.sum_le_sum fun j _ => C.supp_card j
    _ = m * k := by simp

/-! ## Section 2: Self-Containing Families and Variable-Query Reduction -/

/-- A family of Boolean functions `F` is self-containing if restricting any slice `F n` to any
`n'`-element coordinate subset `I` yields a subfunction computing `F n'`. -/
def SelfContaining (F : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∀ (n' n : ℕ), n' ≤ n → ∀ (I : Finset (Fin n)), I.card = n' →
    ∃ (e : Fin n' ≃ I) (c : Fin n → Bool),
      ∀ x : Fin n' → Bool,
        F n (fun i => if hi : i ∈ I then x (e.symm ⟨i, hi⟩) else c i) = F n' x

/-- **Fact 2.6 (`Maj`):** Majority `{maj n}` is self-containing. -/
theorem maj_selfContaining : SelfContaining maj := by
  intro n' n hn' I hI
  let e : Fin n' ≃ I := (Finset.equivFinOfCardEq hI).symm
  let J : Finset (Fin n) := Finset.univ \ I
  have hJ : J.card = n - n' := by
    dsimp [J]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI]
  let ones : ℕ := (n + 1) / 2 - (n' + 1) / 2
  have hones_le : ones ≤ J.card := by dsimp [ones]; rw [hJ]; omega
  obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hones_le
  refine ⟨e, fun i => decide (i ∈ S), fun x => ?_⟩
  let y : Fin n → Bool := fun i => if hi : i ∈ I then x (e.symm ⟨i, hi⟩) else decide (i ∈ S)
  have hdisj : Disjoint (I.filter fun i => y i = true) (J.filter fun i => y i = true) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi2).1).2 (Finset.mem_filter.mp hi1).1
  have hunion : (Finset.univ.filter fun i : Fin n => y i = true) =
      (I.filter fun i => y i = true) ∪ (J.filter fun i => y i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff,
      J]
    tauto
  have hcardI : (I.filter fun i => y i = true).card = hammingWeight x := by
    unfold hammingWeight
    refine Finset.card_bij (fun i hi => e.symm ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [y, hi.1] using hi.2
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 : (⟨i₁, (Finset.mem_filter.mp hi₁).1⟩ : I) = ⟨i₂, (Finset.mem_filter.mp hi₂).1⟩ :=
        e.symm.injective h
      exact congrArg Subtype.val h1
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨(e t).1, Finset.mem_filter.mpr ⟨(e t).2, ?_⟩, ?_⟩
      · simpa [y, (e t).2] using ht.2
      · simp
  have hcardJ : (J.filter fun i => y i = true).card = ones := by
    have hfeq : (J.filter fun i => y i = true) = S := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hiJ, hy⟩
        have hiI : i ∉ I := (Finset.mem_sdiff.mp hiJ).2
        simpa [y, hiI] using hy
      · intro hiS
        have hiJ := hSJ hiS
        have hiI : i ∉ I := (Finset.mem_sdiff.mp hiJ).2
        exact ⟨hiJ, by simp [y, hiI, hiS]⟩
    rw [hfeq, hScard]
  have hhw : hammingWeight y = hammingWeight x + ones := by
    unfold hammingWeight at hcardI ⊢
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcardI, hcardJ]
  unfold maj thK
  change decide ((n + 1) / 2 ≤ hammingWeight y) = decide ((n' + 1) / 2 ≤ hammingWeight x)
  rw [hhw]
  apply decide_eq_decide.mpr
  dsimp [ones]
  omega

/-- Restricting `hammingWeight n` to any `n'`-element subset `I` (fixing outside bits to `false`)
recovers `hammingWeight n'`. -/
theorem hw_restrict_eq {n' n : ℕ} (I : Finset (Fin n)) (hI : I.card = n') :
    let e : Fin n' ≃ I := (Finset.equivFinOfCardEq hI).symm
    ∀ x : Fin n' → Bool,
      hammingWeight (fun i => if hi : i ∈ I then x (e.symm ⟨i, hi⟩) else false) =
        hammingWeight x := by
  intro e x
  unfold hammingWeight
  refine Finset.card_bij (fun i hi => e.symm ⟨i, by
      rw [Finset.mem_filter] at hi
      by_contra hnot
      simp [hnot] at hi⟩) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    have hiI : i ∈ I := by
      by_contra hnot; simp [hnot] at hi
    exact ⟨Finset.mem_univ _, by simpa [hiI] using hi.2⟩
  · intro i₁ hi₁ i₂ hi₂ h
    have hi1 : i₁ ∈ I := by rw [Finset.mem_filter] at hi₁; by_contra hnot; simp [hnot] at hi₁
    have hi2 : i₂ ∈ I := by rw [Finset.mem_filter] at hi₂; by_contra hnot; simp [hnot] at hi₂
    have h' : e.symm ⟨i₁, hi1⟩ = e.symm ⟨i₂, hi2⟩ := h
    exact congrArg Subtype.val (e.symm.injective h')
  · intro t ht
    rw [Finset.mem_filter] at ht
    refine ⟨(e t).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simpa [(e t).2] using ht.2

/-- Every variable is queried at least once in any `CompDecomp` of `maj n` (`1 ≤ n`). -/
theorem every_var_queried_maj {n k m : ℕ} (hn : 1 ≤ n) (C : CompDecomp k m (maj n)) :
    ∀ i : Fin n, 1 ≤ C.varDeg i := by
  intro i
  by_contra h0
  have hzero : C.varDeg i = 0 := Nat.eq_zero_of_not_pos h0
  have hnot : ∀ j : Fin m, i ∉ C.supp j := by
    intro j hj
    have hpos : 0 < C.varDeg i :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    omega
  have hflip : ∀ x : Fin n → Bool, maj n (flipBit x i) = maj n x := by
    intro x
    rw [C.computes, C.computes]
    congr 1
    funext j
    exact C.g_depends j x i (hnot j)
  let t : ℕ := (n + 1) / 2 - 1
  have ht_le : t ≤ (Finset.univ.erase i : Finset (Fin n)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    dsimp [t]; omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq ht_le
  have hiA : i ∉ A := fun h => (Finset.mem_erase.mp (hAsub h)).1 rfl
  let x : Fin n → Bool := indicator A
  have hx_false : x i = false := by simp [x, indicator, hiA]
  have hmaj_x : maj n x = false := by
    unfold maj thK
    rw [hammingWeight_indicator, hAcard]
    exact decide_eq_false (by dsimp [t]; omega)
  have hmaj_flip : maj n (flipBit x i) = true := by
    unfold maj thK
    rw [hammingWeight_flipBit_of_false x i hx_false, hammingWeight_indicator, hAcard]
    exact decide_eq_true (by dsimp [t]; omega)
  have heq := hflip x
  rw [hmaj_x, hmaj_flip] at heq
  cases heq

/-- Every variable is queried at least once in any `CompDecomp` of `hammingWeight`. -/
theorem every_var_queried_hw {n k m : ℕ}
    (C : CompDecomp k m (fun x : Fin n → Bool => hammingWeight x)) :
    ∀ i : Fin n, 1 ≤ C.varDeg i := by
  intro i
  by_contra h0
  have hzero : C.varDeg i = 0 := Nat.eq_zero_of_not_pos h0
  have hnot : ∀ j : Fin m, i ∉ C.supp j := by
    intro j hj
    have hpos : 0 < C.varDeg i :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    omega
  let x : Fin n → Bool := fun _ => false
  have hflip : hammingWeight (flipBit x i) = hammingWeight x := by
    rw [C.computes, C.computes]
    congr 1
    funext j
    exact C.g_depends j x i (hnot j)
  rw [hammingWeight_flipBit_of_false x i rfl] at hflip
  omega

/-- Markov degree selection: for any `n' < n`, there exists an `n'`-element variable subset `I`
on which every variable has query degree at most `⌊(m * k) / (n - n')⌋`. -/
theorem exists_low_deg_subset {n n' k m : ℕ} {D : Type} {f : (Fin n → Bool) → D}
    (hn' : n' < n) (C : CompDecomp k m f) :
    ∃ I : Finset (Fin n), I.card = n' ∧ ∀ i ∈ I, C.varDeg i ≤ (m * k) / (n - n') := by
  let q : ℕ := (m * k) / (n - n')
  let Good : Finset (Fin n) := Finset.univ.filter fun i => C.varDeg i ≤ q
  let Bad : Finset (Fin n) := Finset.univ.filter fun i => q + 1 ≤ C.varDeg i
  have hsplit : Good.card + Bad.card = n := by
    have hdisj : Disjoint Good Bad := Finset.disjoint_left.mpr fun i h1 h2 => by
      rw [Finset.mem_filter] at h1 h2; omega
    have hunion : Good ∪ Bad = Finset.univ := by
      ext i
      simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (le_or_gt (C.varDeg i) q)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hgood : n' ≤ Good.card := by
    by_contra hlt
    have hbad : n - n' + 1 ≤ Bad.card := by omega
    have hsum_bad : Bad.card * (q + 1) ≤ ∑ i : Fin n, C.varDeg i := by
      calc Bad.card * (q + 1) = ∑ _i ∈ Bad, (q + 1) := by simp
        _ ≤ ∑ i ∈ Bad, C.varDeg i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin n, C.varDeg i :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ Bad)
    have hlt_mk : m * k < (n - n' + 1) * (q + 1) := by
      have hpos : 0 < n - n' := by omega
      have hdiv := Nat.lt_mul_div_succ (m * k) hpos
      dsimp [q] at hdiv ⊢
      nlinarith
    have hle_mk := le_trans (Nat.mul_le_mul_right (q + 1) hbad) (le_trans hsum_bad C.sum_varDeg_le)
    omega
  obtain ⟨I, hIG, hIcard⟩ := Finset.exists_subset_card_eq hgood
  exact ⟨I, hIcard, fun i hi => (Finset.mem_filter.mp (hIG hi)).2⟩

/-- **Lemma 11 (Variable-Query Reduction):** restricting a `CompDecomp k m f_n` via `e : Fin n' ≃ I`
and outside bits `c` yields a `CompDecomp k m` on `Fin n' → Bool` preserving degree bounds on `I`. -/
def lemma11_query_reduction {n n' k m : ℕ} {D : Type} {f : (Fin n → Bool) → D}
    (C : CompDecomp k m f) (I : Finset (Fin n)) (e : Fin n' ≃ I) (c : Fin n → Bool) :
    CompDecomp k m (fun x : Fin n' → Bool =>
      f (fun i => if hi : i ∈ I then x (e.symm ⟨i, hi⟩) else c i)) where
  g j x := C.g j (fun i => if hi : i ∈ I then x (e.symm ⟨i, hi⟩) else c i)
  supp j := (I.attach.filter fun s => s.1 ∈ C.supp j).image fun s => e.symm s
  supp_card j := by
    calc ((I.attach.filter fun s => s.1 ∈ C.supp j).image fun s => e.symm s).card
        ≤ (I.attach.filter fun s => s.1 ∈ C.supp j).card := Finset.card_image_le
      _ ≤ (C.supp j).card := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro s hs; exact (Finset.mem_filter.mp hs).2
          · intro s₁ _ s₂ _ h; exact Subtype.ext h
      _ ≤ k := C.supp_card j
  g_depends j x t ht := by
    dsimp only
    apply (C.g_depends j).eq_of_agree
    intro i hi
    by_cases hiI : i ∈ I
    · have hne : e.symm ⟨i, hiI⟩ ≠ t := by
        intro heq
        apply ht
        rw [Finset.mem_image]
        exact ⟨⟨i, hiI⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach I ⟨i, hiI⟩, hi⟩, heq⟩
      simp [hiI, hne]
    · simp [hiI]
  h := C.h
  computes x := C.computes _

/-- Degree preservation under `lemma11_query_reduction`:
`(lemma11_query_reduction C I e c).varDeg t = C.varDeg (e t).1`. -/
theorem lemma11_varDeg_eq {n n' k m : ℕ} {D : Type} {f : (Fin n → Bool) → D}
    (C : CompDecomp k m f) (I : Finset (Fin n)) (e : Fin n' ≃ I) (c : Fin n → Bool)
    (t : Fin n') :
    (lemma11_query_reduction C I e c).varDeg t = C.varDeg (e t).1 := by
  unfold CompDecomp.varDeg lemma11_query_reduction
  dsimp only
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
  constructor
  · rintro ⟨s, hs, hst⟩
    have hse : s = e t := e.symm.injective (by simpa using hst)
    simpa [hse] using hs
  · intro hmem
    exact ⟨e t, hmem, e.symm_apply_apply t⟩

/-! ## Section 3: Upward Jump and Partial Hamming Weight Key Lemma (`Lemma 26`, `C₀ = 23`) -/

private lemma sum_Icc_sub_pred (p : ℕ → ℝ) :
    ∀ w₀ : ℕ, ∑ w ∈ Finset.Icc 1 w₀, (p w - p (w - 1)) = p w₀ - p 0
  | 0 => by simp
  | w₀ + 1 => by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ w₀ + 1), sum_Icc_sub_pred p w₀]
      simp only [Nat.add_sub_cancel]
      ring

/-- Telescoping jump lemma: a nonnegative sequence `p` with `p 0 = 0`, at most `K` nonzero entries
on `[1, n + 1]`, and reaching value `≥ M` has an upward jump `p w - p (w - 1) ≥ M / K`. -/
theorem exists_upward_jump (p : ℕ → ℝ) (hp0 : p 0 = 0) (hpnn : ∀ w, 0 ≤ p w)
    (n K : ℕ) (hK : 0 < K) (M : ℝ) (hM0 : 0 ≤ M)
    (hsupp : ((Finset.Icc 1 (n + 1)).filter fun w => p w ≠ 0).card ≤ K)
    (hreach : ∃ w₀ ∈ Finset.Icc 1 (n + 1), M ≤ p w₀) :
    ∃ w ∈ Finset.Icc 1 (n + 1), M / (K : ℝ) ≤ p w - p (w - 1) := by
  by_cases hMz : M = 0
  · subst hMz
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    rw [hp0, sub_zero, zero_div]
    exact hpnn 1
  have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMz)
  obtain ⟨w₀, hw₀, hw₀_ge⟩ := hreach
  rw [Finset.mem_Icc] at hw₀
  let S : Finset ℕ := (Finset.Icc 1 w₀).filter fun w => p (w - 1) < p w
  have hS_sub : S ⊆ (Finset.Icc 1 (n + 1)).filter fun w => p w ≠ 0 := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    rw [Finset.mem_Icc] at hw ⊢
    have hpos : 0 < p w := lt_of_le_of_lt (hpnn (w - 1)) hw.2
    exact ⟨⟨hw.1.1, le_trans hw.1.2 hw₀.2⟩, ne_of_gt hpos⟩
  have hS_le : S.card ≤ K := le_trans (Finset.card_le_card hS_sub) hsupp
  have hsum_le : p w₀ ≤ ∑ w ∈ S, (p w - p (w - 1)) := by
    have htele : p w₀ = ∑ w ∈ Finset.Icc 1 w₀, (p w - p (w - 1)) := by
      rw [sum_Icc_sub_pred p w₀, hp0, sub_zero]
    rw [htele, Finset.sum_filter]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hlt
    · exact le_rfl
    · exact sub_nonpos.mpr (not_lt.mp hlt)
  have hS_sum : M ≤ ∑ w ∈ S, (p w - p (w - 1)) := le_trans hw₀_ge hsum_le
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hS_sum
    linarith
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  by_contra hnone
  push Not at hnone
  have hlt_all : ∀ w ∈ S, p w - p (w - 1) < M / (K : ℝ) := fun w hw => by
    have hw_mem := hS_sub hw
    rw [Finset.mem_filter] at hw_mem
    exact hnone w hw_mem.1
  have hsum_lt : ∑ w ∈ S, (p w - p (w - 1)) < ∑ _w ∈ S, (M / (K : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hS_ne hlt_all
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
  have hS_real : (S.card : ℝ) ≤ K := Nat.cast_le.mpr hS_le
  have hle_M : (S.card : ℝ) * (M / (K : ℝ)) ≤ M := by
    calc (S.card : ℝ) * (M / (K : ℝ)) ≤ (K : ℝ) * (M / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hS_real (div_nonneg hM0 (le_of_lt hKpos))
      _ = M := mul_div_cancel₀ M (ne_of_gt hKpos)
  linarith

private lemma zpow_ratio_step_ineq_clean {a b δ A2 : ℝ} (hδ0 : 0 < δ) (hA2_lt : A2 ≤ δ)
    (hb0 : 0 ≤ b) (hba : b ≤ a - δ) :
    (A2 + b) / (a + b) ≤ 1 / 2 - (δ / 2 - A2) / (2 * a - δ) := by
  have ha_ge : δ ≤ a := by linarith
  have hpos1 : 0 < a + b := by linarith
  have hpos2 : 0 < 2 * a - δ := by linarith
  have hrhs : 1 / 2 - (δ / 2 - A2) / (2 * a - δ) = (A2 + a - δ) / (2 * a - δ) := by
    field_simp [ne_of_gt hpos2]
    ring
  rw [hrhs, div_le_div_iff₀ hpos1 hpos2]
  have hdiff : (A2 + a - δ) * (a + b) - (A2 + b) * (2 * a - δ) = (a - b - δ) * (a - A2) := by
    ring
  have hf1 : 0 ≤ a - b - δ := by linarith
  have hf2 : 0 ≤ a - A2 := by linarith
  linarith [mul_nonneg hf1 hf2]

/-- Bounded Hamming weight as an element of `Fin (n + 1)`. -/
def hwFin {n : ℕ} (x : Fin n → Bool) : Fin (n + 1) :=
  ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩

/-- Core fiber step for `Lemma 26`: on any good fiber `S_v`, `H[X_i | |X|]` under uniform `S_v`
is at most `1 - 2^{-(6q + 15)}`. -/
theorem lemma26_good_fiber_step {n q : ℕ} (hq : 1 ≤ q) (D : Finset (Fin n → Bool))
    (i : Fin n) (S_v : Finset (Fin n → Bool)) (hSv : S_v.Nonempty)
    (hSv_sub : S_v ⊆ D)
    (hSv_flip : ∀ x ∈ S_v, flipBit x i ∈ S_v ↔ flipBit x i ∈ D)
    (hWv_card : (S_v.image hammingWeight).card ≤ 2 ^ q)
    (hbad_le : (FinDist.uniform S_v hSv).probEvent (fun x => flipBit x i ∉ D) ≤
      (2 : ℝ) ^ (-(23 * (q : ℤ)) + 1)) :
    condEntropy (FinDist.uniform S_v hSv) (fun x => x i) hwFin ≤
      1 - (2 : ℝ) ^ (-(6 * (q : ℤ) + 15)) := by
  let μv := FinDist.uniform S_v hSv
  let N : ℝ := S_v.card
  have hNpos : 0 < N := Nat.cast_pos.mpr hSv.card_pos
  have hNne : N ≠ 0 := ne_of_gt hNpos
  let A : ℕ → Finset (Fin n → Bool) := fun w =>
    S_v.filter fun x => flipBit x i ∈ D ∧ hammingWeight (setBit x i false) + 1 = w
  let p : ℕ → ℝ := fun w => ((A w).card : ℝ) / N
  have hp0 : p 0 = 0 := by
    have h0 : A 0 = ∅ := Finset.filter_eq_empty_iff.mpr fun x _ => by omega
    simp [p, h0]
  have hpnn : ∀ w, 0 ≤ p w := fun w => div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
  have hp1 : ∀ w, p w ≤ 1 := fun w => by
    dsimp [p, N]
    exact (div_le_one hNpos).mpr (Nat.cast_le.mpr (Finset.card_filter_le _ _))
  have hsupp_card : ((Finset.Icc 1 (n + 1)).filter fun w => p w ≠ 0).card ≤ 2 ^ (q + 1) := by
    have hin : ((Finset.Icc 1 (n + 1)).filter fun w => p w ≠ 0).card ≤
        (S_v.image hammingWeight).card := by
      refine Finset.card_le_card_of_injOn (fun w => w - 1) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_filter] at hw
        have hAne : (A w).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hw.2
          simp [p, hemp]
        obtain ⟨x, hx⟩ := hAne
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_coe, Finset.mem_image]
        have hset_mem : setBit x i false ∈ S_v := by
          rw [setBit_false_eq_ite]
          split_ifs
          · exact (hSv_flip x hx.1).mpr hx.2.1
          · exact hx.1
        have hweq : hammingWeight (setBit x i false) = w - 1 := by
          have := hx.2.2; omega
        exact ⟨setBit x i false, hset_mem, hweq⟩
      · intro w₁ hw₁ w₂ hw₂ h
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hw₁ hw₂
        dsimp only at h
        omega
    have h2 : 2 ^ q ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans hin (le_trans hWv_card h2)
  have hsum_p : ∑ w ∈ Finset.Icc 1 (n + 1), p w =
      μv.probEvent (fun x => flipBit x i ∈ D) := by
    have hdisj : (Finset.Icc 1 (n + 1) : Set ℕ).PairwiseDisjoint A := by
      intro w₁ _ w₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
        rw [Finset.mem_filter] at hx₁ hx₂
        exact hne (by omega)
    have hbi : (Finset.Icc 1 (n + 1)).biUnion A = S_v.filter (fun x => flipBit x i ∈ D) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, A]
      constructor
      · rintro ⟨w, _, hxS, hflip, _⟩; exact ⟨hxS, hflip⟩
      · rintro ⟨hxS, hflip⟩
        have hle := hammingWeight_le (setBit x i false)
        exact ⟨hammingWeight (setBit x i false) + 1, ⟨by omega, by omega⟩, hxS, hflip, rfl⟩
    have hcard_sum : ∑ w ∈ Finset.Icc 1 (n + 1), (A w).card =
        (S_v.filter fun x => flipBit x i ∈ D).card := by
      rw [← Finset.card_biUnion hdisj, hbi]
    dsimp [p, μv]
    rw [FinDist.probEvent_uniform, ← Finset.sum_div, ← Nat.cast_sum, hcard_sum]
  have hgood_sum : 1 / 2 ≤ ∑ w ∈ Finset.Icc 1 (n + 1), p w := by
    rw [hsum_p]
    have hadd := μv.probEvent_add_not (fun x => flipBit x i ∈ D)
    have hle_half : (2 : ℝ) ^ (-(23 * (q : ℤ)) + 1) ≤ 1 / 2 := by
      have : -(23 * (q : ℤ)) + 1 ≤ (-1 : ℤ) := by omega
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
    linarith
  have hreach : ∃ w₀ ∈ Finset.Icc 1 (n + 1), (2 : ℝ) ^ (-(q : ℤ) - 2) ≤ p w₀ := by
    by_contra hnone
    push Not at hnone
    let F := (Finset.Icc 1 (n + 1)).filter fun w => p w ≠ 0
    have hsum_F : ∑ w ∈ Finset.Icc 1 (n + 1), p w = ∑ w ∈ F, p w := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : p w = 0 <;> simp [hw]
    have hF_le : F.card ≤ 2 ^ (q + 1) := hsupp_card
    have hF_ne : F.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hsum_F
      linarith
    have hF_lt : ∑ w ∈ F, p w < (F.card : ℝ) * (2 : ℝ) ^ (-(q : ℤ) - 2) := by
      calc ∑ w ∈ F, p w < ∑ _w ∈ F, (2 : ℝ) ^ (-(q : ℤ) - 2) := by
            refine Finset.sum_lt_sum_of_nonempty hF_ne fun w hw => ?_
            rw [Finset.mem_filter] at hw
            exact hnone w hw.1
        _ = (F.card : ℝ) * (2 : ℝ) ^ (-(q : ℤ) - 2) := by simp
    have hK_real : (F.card : ℝ) ≤ (2 : ℝ) ^ ((q : ℤ) + 1) := by
      have h1 : (F.card : ℝ) ≤ ((2 ^ (q + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hF_le
      have h2 : ((2 ^ (q + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((q : ℤ) + 1) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Nat.cast_add, Nat.cast_one]
      linarith
    have hprod_le : (F.card : ℝ) * (2 : ℝ) ^ (-(q : ℤ) - 2) ≤ 1 / 2 := by
      calc (F.card : ℝ) * (2 : ℝ) ^ (-(q : ℤ) - 2)
          ≤ (2 : ℝ) ^ ((q : ℤ) + 1) * (2 : ℝ) ^ (-(q : ℤ) - 2) :=
            mul_le_mul_of_nonneg_right hK_real (by positivity)
        _ = (2 : ℝ) ^ (-1 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; omega
        _ = 1 / 2 := by norm_num
    linarith
  obtain ⟨wStar, hwStar_mem, hwStar_jump⟩ :=
    exists_upward_jump p hp0 hpnn n (2 ^ (q + 1)) (by positivity)
      ((2 : ℝ) ^ (-(q : ℤ) - 2)) (by positivity) hsupp_card hreach
  have hwStar_ge : (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) ≤ p wStar - p (wStar - 1) := by
    have hdiv : (2 : ℝ) ^ (-(q : ℤ) - 2) / ((2 ^ (q + 1) : ℕ) : ℝ) =
        (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) := by
      have hcast : ((2 ^ (q + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((q : ℤ) + 1) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Nat.cast_add, Nat.cast_one]
      rw [hcast, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    linarith
  let uStar : ℕ := wStar - 1
  have huStar_succ : uStar + 1 = wStar := by
    rw [Finset.mem_Icc] at hwStar_mem; omega
  have huStar_le : uStar ≤ n := by
    rw [Finset.mem_Icc] at hwStar_mem; omega
  let uFin : Fin (n + 1) := ⟨uStar, Nat.lt_succ_of_le huStar_le⟩
  let A₀ : ℕ → Finset (Fin n → Bool) := fun w => (A w).filter fun x => x i = false
  let A₁ : ℕ → Finset (Fin n → Bool) := fun w => (A w).filter fun x => x i = true
  have hpair_card : ∀ w : ℕ, (A₀ w).card = (A₁ w).card := by
    intro w
    refine Finset.card_bij (fun x _ => flipBit x i) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      rcases hx with ⟨hxA, hxf⟩
      rw [Finset.mem_filter] at hxA
      rcases hxA with ⟨hxS, hflipD, hhw⟩
      refine ⟨Finset.mem_filter.mpr ⟨(hSv_flip x hxS).mpr hflipD, ?_, ?_⟩, ?_⟩
      · simpa using hSv_sub hxS
      · simpa using hhw
      · simp [hxf]
    · intro x₁ _ x₂ _ h
      have := congrArg (fun y => flipBit y i) h
      simpa using this
    · intro y hy
      rw [Finset.mem_filter] at hy
      rcases hy with ⟨hyA, hyt⟩
      rw [Finset.mem_filter] at hyA
      rcases hyA with ⟨hyS, hflipD, hhw⟩
      refine ⟨flipBit y i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(hSv_flip y hyS).mpr hflipD, by simpa using hSv_sub hyS, by simpa using hhw⟩,
        by simp [hyt]⟩, by simp⟩
  have hA_split : ∀ w : ℕ, (A w).card = 2 * (A₀ w).card ∧ (A w).card = 2 * (A₁ w).card := by
    intro w
    have hdisj : Disjoint (A₀ w) (A₁ w) := Finset.disjoint_left.mpr fun x h1 h2 => by
      rw [Finset.mem_filter] at h1 h2; simp_all
    have hunion : A₀ w ∪ A₁ w = A w := by
      ext x; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]
      cases x i <;> tauto
    have hsum : (A w).card = (A₀ w).card + (A₁ w).card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hpeq := hpair_card w
    omega
  have hp_half0 : ∀ w : ℕ, ((A₀ w).card : ℝ) / N = p w / 2 := fun w => by
    have hcast : ((A w).card : ℝ) = 2 * ((A₀ w).card : ℝ) := by exact_mod_cast (hA_split w).1
    dsimp [p]; rw [hcast]; ring
  have hp_half1 : ∀ w : ℕ, ((A₁ w).card : ℝ) / N = p w / 2 := fun w => by
    have hcast : ((A w).card : ℝ) = 2 * ((A₁ w).card : ℝ) := by exact_mod_cast (hA_split w).2
    dsimp [p]; rw [hcast]; ring
  have hsub_u : A₀ wStar ∪ A₁ uStar ⊆ S_v.filter (fun x => hwFin x = uFin) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx0 | hx1
    · rw [Finset.mem_filter] at hx0
      rcases hx0 with ⟨hxA, hxf⟩
      rw [Finset.mem_filter] at hxA ⊢
      refine ⟨hxA.1, Fin.ext ?_⟩
      change hammingWeight x = uStar
      rw [← hammingWeight_setBit_false_of_false x i hxf]
      omega
    · rw [Finset.mem_filter] at hx1
      rcases hx1 with ⟨hxA, hxt⟩
      rw [Finset.mem_filter] at hxA ⊢
      refine ⟨hxA.1, Fin.ext ?_⟩
      change hammingWeight x = uStar
      have hset := hammingWeight_setBit_false_of_true x i hxt
      omega
  have hdisj_u : Disjoint (A₀ wStar) (A₁ uStar) := Finset.disjoint_left.mpr fun x h1 h2 => by
    rw [Finset.mem_filter] at h1 h2; simp_all
  have hw_prob_lb : (p wStar + p uStar) / 2 ≤ μv.probEvent (fun x => hwFin x = uFin) := by
    have hcard_le : (A₀ wStar).card + (A₁ uStar).card ≤
        (S_v.filter fun x => hwFin x = uFin).card := by
      rw [← Finset.card_union_of_disjoint hdisj_u]
      exact Finset.card_le_card hsub_u
    have hdiv : (((A₀ wStar).card : ℝ) + ((A₁ uStar).card : ℝ)) / N ≤
        ((S_v.filter fun x => hwFin x = uFin).card : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (le_of_lt hNpos)
    rw [add_div, hp_half0 wStar, hp_half1 uStar] at hdiv
    simpa [μv, FinDist.probEvent_uniform, add_div] using hdiv
  have hpow34 : (2 : ℝ) ^ (-(2 * (q : ℤ) + 4)) = (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) / 2 := by
    rw [show (-(2 * (q : ℤ) + 4)) = -(2 * (q : ℤ) + 3) - 1 by omega,
      zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]
  have huStar_pos : 0 < (μv.map hwFin).prob uFin := by
    have hp_ge : (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) ≤ p wStar := by linarith [hpnn uStar]
    have hlb : (2 : ℝ) ^ (-(2 * (q : ℤ) + 4)) ≤ (p wStar + p uStar) / 2 := by
      linarith [hpnn uStar, hpow34]
    have hev : (μv.map hwFin).prob uFin = μv.probEvent (fun x => hwFin x = uFin) := rfl
    rw [hev]
    exact lt_of_lt_of_le (by positivity) (le_trans hlb hw_prob_lb)
  have hw_prob_ge : (2 : ℝ) ^ (-(2 * (q : ℤ) + 4)) ≤ (μv.map hwFin).prob uFin := by
    have hp_ge : (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) ≤ p wStar := by linarith [hpnn uStar]
    have hev : (μv.map hwFin).prob uFin = μv.probEvent (fun x => hwFin x = uFin) := rfl
    rw [hev]
    linarith [hpnn uStar, hpow34]
  have hxi_ub : μv.probEvent (fun x => x i = true ∧ hwFin x = uFin) ≤
      (2 : ℝ) ^ (-(23 * (q : ℤ)) + 1) + p uStar / 2 := by
    have hsub1 : S_v.filter (fun x => x i = true ∧ hwFin x = uFin) ⊆
        S_v.filter (fun x => flipBit x i ∉ D) ∪ A₁ uStar := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_union]
      by_cases hf : flipBit x i ∈ D
      · right
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨hx.1, hf, ?_⟩, hx.2.1⟩
        have hhwx : hammingWeight x = uStar := congrArg Fin.val hx.2.2
        have hset := hammingWeight_setBit_false_of_true x i hx.2.1
        omega
      · left
        exact Finset.mem_filter.mpr ⟨hx.1, hf⟩
    have hcard_ub : (S_v.filter fun x => x i = true ∧ hwFin x = uFin).card ≤
        (S_v.filter fun x => flipBit x i ∉ D).card + (A₁ uStar).card :=
      le_trans (Finset.card_le_card hsub1) (Finset.card_union_le _ _)
    have hdiv : ((S_v.filter fun x => x i = true ∧ hwFin x = uFin).card : ℝ) / N ≤
        ((S_v.filter fun x => flipBit x i ∉ D).card : ℝ) / N + ((A₁ uStar).card : ℝ) / N := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_ub) (le_of_lt hNpos)
    rw [hp_half1 uStar] at hdiv
    have h1 : ((S_v.filter fun x => x i = true ∧ hwFin x = uFin).card : ℝ) / N =
        μv.probEvent (fun x => x i = true ∧ hwFin x = uFin) :=
      (FinDist.probEvent_uniform S_v hSv _).symm
    have h2 : ((S_v.filter fun x => flipBit x i ∉ D).card : ℝ) / N =
        μv.probEvent (fun x => flipBit x i ∉ D) :=
      (FinDist.probEvent_uniform S_v hSv _).symm
    linarith
  have hcond_prob_le :
      (μv.condOn hwFin uFin huStar_pos).probEvent (fun x => x i = true) ≤
        1 / 2 - (2 : ℝ) ^ (-(2 * (q : ℤ) + 6)) := by
    have hrew : (μv.condOn hwFin uFin huStar_pos).probEvent (fun x => x i = true) =
        μv.probEvent (fun x => x i = true ∧ hwFin x = uFin) /
          μv.probEvent (fun x => hwFin x = uFin) := by
      unfold FinDist.probEvent FinDist.condOn
      dsimp only
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x i = true <;> by_cases hw : hwFin x = uFin <;> simp [hx, hw]
      rfl
    rw [hrew]
    have hnum_nn : 0 ≤ μv.probEvent (fun x => x i = true ∧ hwFin x = uFin) :=
      μv.probEvent_nonneg _
    have hpos_den : 0 < (p wStar + p uStar) / 2 := by
      have hp_ge : (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) ≤ p wStar := by linarith [hpnn uStar]
      linarith [hpnn uStar, show (0 : ℝ) < (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) by positivity]
    have hdiv1 : μv.probEvent (fun x => x i = true ∧ hwFin x = uFin) /
        μv.probEvent (fun x => hwFin x = uFin) ≤
        ((2 : ℝ) ^ (-(23 * (q : ℤ)) + 1) + p uStar / 2) / ((p wStar + p uStar) / 2) := by
      gcongr
    have hdiv2 : ((2 : ℝ) ^ (-(23 * (q : ℤ)) + 1) + p uStar / 2) / ((p wStar + p uStar) / 2) =
        ((2 : ℝ) ^ (-(23 * (q : ℤ)) + 2) + p uStar) / (p wStar + p uStar) := by
      have h2exp : (2 : ℝ) ^ (-(23 * (q : ℤ)) + 1) * 2 = (2 : ℝ) ^ (-(23 * (q : ℤ)) + 2) := by
        rw [show (-(23 * (q : ℤ)) + 2) = 1 + (-(23 * (q : ℤ)) + 1) by omega,
          zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
      rw [← h2exp]
      field_simp [show p wStar + p uStar ≠ 0 by linarith]
    have hA2_le : (2 : ℝ) ^ (-(23 * (q : ℤ)) + 2) ≤ (2 : ℝ) ^ (-(2 * (q : ℤ) + 5)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have h5_le_3 : (2 : ℝ) ^ (-(2 * (q : ℤ) + 5)) ≤ (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hstep := zpow_ratio_step_ineq_clean (a := p wStar) (b := p uStar)
      (δ := (2 : ℝ) ^ (-(2 * (q : ℤ) + 3))) (A2 := (2 : ℝ) ^ (-(23 * (q : ℤ)) + 2))
      (by positivity) (le_trans hA2_le h5_le_3) (hpnn uStar) (by linarith)
    have htail : (2 : ℝ) ^ (-(2 * (q : ℤ) + 6)) ≤
        ((2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) / 2 - (2 : ℝ) ^ (-(23 * (q : ℤ)) + 2)) /
          (2 * p wStar - (2 : ℝ) ^ (-(2 * (q : ℤ) + 3))) := by
      have hnum : (2 : ℝ) ^ (-(2 * (q : ℤ) + 5)) ≤
          (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) / 2 - (2 : ℝ) ^ (-(23 * (q : ℤ)) + 2) := by
        have h45 : (2 : ℝ) ^ (-(2 * (q : ℤ) + 4)) = 2 * (2 : ℝ) ^ (-(2 * (q : ℤ) + 5)) := by
          rw [show (-(2 * (q : ℤ) + 4)) = 1 + -(2 * (q : ℤ) + 5) by omega,
            zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        linarith
      have hnum_nn : 0 ≤ (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) / 2 - (2 : ℝ) ^ (-(23 * (q : ℤ)) + 2) :=
        le_trans (by positivity) hnum
      have hden_pos : 0 < 2 * p wStar - (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) := by
        linarith [hpnn uStar, hwStar_ge, show (0 : ℝ) < (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) by positivity]
      have hden_le : 2 * p wStar - (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) ≤ 2 := by
        linarith [hp1 wStar, show (0 : ℝ) < (2 : ℝ) ^ (-(2 * (q : ℤ) + 3)) by positivity]
      have h56 : (2 : ℝ) ^ (-(2 * (q : ℤ) + 6)) = (2 : ℝ) ^ (-(2 * (q : ℤ) + 5)) / 2 := by
        rw [show (-(2 * (q : ℤ) + 6)) = -(2 * (q : ℤ) + 5) - 1 by omega,
          zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]
      rw [h56]
      gcongr
    linarith
  have hbin_u : binEntropy ((μv.condOn hwFin uFin huStar_pos).probEvent
      (fun x => x i = true)) ≤ 1 - (2 : ℝ) ^ (-(4 * (q : ℤ) + 11)) := by
    have hnn : 0 ≤ (μv.condOn hwFin uFin huStar_pos).probEvent (fun x => x i = true) :=
      FinDist.probEvent_nonneg _ _
    have hb := binEntropy_le_of_le_half_sub hnn (by positivity) hcond_prob_le
    have hsq : 2 * ((2 : ℝ) ^ (-(2 * (q : ℤ) + 6))) ^ 2 = (2 : ℝ) ^ (-(4 * (q : ℤ) + 11)) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    linarith
  change condEntropy μv (fun x => x i) hwFin ≤ 1 - (2 : ℝ) ^ (-(6 * (q : ℤ) + 15))
  rw [condEntropy_bool_eq_sum]
  have hterm_le : ∀ w : Fin (n + 1),
      (if hw : 0 < (μv.map hwFin).prob w then
        (μv.map hwFin).prob w *
          binEntropy ((μv.condOn hwFin w hw).probEvent (fun x => x i = true))
       else 0) ≤
      (if w = uFin then
        (μv.map hwFin).prob w * (1 - (2 : ℝ) ^ (-(4 * (q : ℤ) + 11)))
       else (μv.map hwFin).prob w) := by
    intro w
    by_cases heq : w = uFin
    · subst heq
      simp only [huStar_pos, dite_true, ite_true]
      exact mul_le_mul_of_nonneg_left hbin_u (le_of_lt huStar_pos)
    · simp only [heq, ite_false]
      split_ifs with hw
      · exact mul_le_of_le_one_right (le_of_lt hw)
          (binEntropy_le_one (FinDist.probEvent_nonneg _ _) (FinDist.probEvent_le_one _ _))
      · exact (μv.map hwFin).nonneg w
  have hsum_le1 : ∑ w : Fin (n + 1), (if w = uFin then
        (μv.map hwFin).prob w * (1 - (2 : ℝ) ^ (-(4 * (q : ℤ) + 11)))
       else (μv.map hwFin).prob w) =
      1 - (μv.map hwFin).prob uFin * (2 : ℝ) ^ (-(4 * (q : ℤ) + 11)) := by
    have hpt : ∀ w : Fin (n + 1),
        (if w = uFin then
          (μv.map hwFin).prob w * (1 - (2 : ℝ) ^ (-(4 * (q : ℤ) + 11)))
         else (μv.map hwFin).prob w) =
        (μv.map hwFin).prob w -
          (if w = uFin then
            (μv.map hwFin).prob w * (2 : ℝ) ^ (-(4 * (q : ℤ) + 11))
           else 0) := fun w => by
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, (μv.map hwFin).sum_one]
    simp
  have hprod_lb : (2 : ℝ) ^ (-(6 * (q : ℤ) + 15)) ≤
      (μv.map hwFin).prob uFin * (2 : ℝ) ^ (-(4 * (q : ℤ) + 11)) := by
    have heq : (2 : ℝ) ^ (-(6 * (q : ℤ) + 15)) =
        (2 : ℝ) ^ (-(2 * (q : ℤ) + 4)) * (2 : ℝ) ^ (-(4 * (q : ℤ) + 11)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    rw [heq]
    exact mul_le_mul_of_nonneg_right hw_prob_ge (by positivity)
  calc (∑ w : Fin (n + 1), if hw : 0 < (μv.map hwFin).prob w then
        (μv.map hwFin).prob w *
          binEntropy ((μv.condOn hwFin w hw).probEvent fun ω => ω i = true) else 0)
      ≤ ∑ w : Fin (n + 1), if w = uFin then
          (μv.map hwFin).prob w * (1 - (2 : ℝ) ^ (-(4 * (q : ℤ) + 11)))
        else (μv.map hwFin).prob w := Finset.sum_le_sum fun w _ => hterm_le w
    _ = 1 - (μv.map hwFin).prob uFin * (2 : ℝ) ^ (-(4 * (q : ℤ) + 11)) := hsum_le1
    _ ≤ 1 - (2 : ℝ) ^ (-(6 * (q : ℤ) + 15)) := by linarith

/-- **Lemma 26 (Partial Hamming Weight Key Lemma, Repaired at `C₀ = 23`):**
For any nonempty `D ⊆ (Fin n → Bool)`, `f` matching `hammingWeight` on `D`, `CompDecomp k m f`,
and variable `i` queried at most `q` times,
`H[X_i | g_1(X), ..., g_m(X)] ≤ 1 + Pr_{X ~ D}[X^{⊕ i} ∉ D] - 2^{-23q}`. -/
theorem lemma26_partial_hw_condEntropy_le {n k m q : ℕ} (D : Finset (Fin n → Bool))
    (hD : D.Nonempty) (f : (Fin n → Bool) → ℕ) (hf : ∀ x ∈ D, f x = hammingWeight x)
    (C : CompDecomp k m f) (i : Fin n) (hq : C.varDeg i ≤ q) :
    let μD := FinDist.uniform D hD
    condEntropy μD (fun x => x i) (fun x j => C.g j x) ≤
      1 + μD.probEvent (fun x => flipBit x i ∉ D) - (2 : ℝ) ^ (-(23 * (q : ℤ))) := by
  intro μD
  let p_bad := μD.probEvent (fun x => flipBit x i ∉ D)
  by_cases hq0 : q = 0
  · subst hq0
    have hdeg0 : C.varDeg i = 0 := Nat.eq_zero_of_le_zero hq
    have hnot : ∀ j : Fin m, i ∉ C.supp j := fun j hj => by
      have : 0 < C.varDeg i :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      omega
    have hbad1 : p_bad = 1 := by
      have hall : ∀ x ∈ D, flipBit x i ∉ D := by
        intro x hxD hflipD
        have hf_eq : f (flipBit x i) = f x := by
          rw [C.computes, C.computes]
          congr 1; funext j; exact C.g_depends j x i (hnot j)
        rw [hf _ hxD, hf _ hflipD] at hf_eq
        cases hx : x i
        · rw [hammingWeight_flipBit_of_false x i hx] at hf_eq; omega
        · have := hammingWeight_flipBit_of_true x i hx; omega
      have heq : D.filter (fun x => flipBit x i ∉ D) = D :=
        Finset.filter_eq_self.mpr hall
      dsimp [p_bad, μD]
      rw [FinDist.probEvent_uniform, heq, div_self (Nat.cast_ne_zero.mpr hD.card_pos.ne')]
    have hle1 : condEntropy μD (fun x => x i) (fun x j => C.g j x) ≤ 1 :=
      le_trans (condEntropy_le_entropy _ _ _) (entropy_bool_le_one _ _)
    simp only [Nat.cast_zero, mul_zero, neg_zero, zpow_zero]
    linarith
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  by_cases hp_gt : (2 : ℝ) ^ (-(23 * (q : ℤ))) < p_bad
  · have hle1 : condEntropy μD (fun x => x i) (fun x j => C.g j x) ≤ 1 :=
      le_trans (condEntropy_le_entropy _ _ _) (entropy_bool_le_one _ _)
    linarith
  have hp_le : p_bad ≤ (2 : ℝ) ^ (-(23 * (q : ℤ))) := not_lt.mp hp_gt
  let J_i : Finset (Fin m) := Finset.univ.filter fun j => i ∈ C.supp j
  let J_rest : Finset (Fin m) := Finset.univ.filter fun j => i ∉ C.supp j
  have hJ_card : J_i.card ≤ q := hq
  let Y_rest : (Fin n → Bool) → (J_rest → Bool) := fun x j => C.g j.1 x
  have hdet : ∃ φ : (Fin m → Bool) → (J_rest → Bool) × Fin (n + 1),
      ∀ x, 0 < μD.prob x → (Y_rest x, hwFin x) = φ (fun j => C.g j x) := by
    refine ⟨fun u => (fun j => u j.1, ⟨min (C.h u) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩),
      fun x hx => ?_⟩
    have hxD : x ∈ D := by
      by_contra hnot
      dsimp [μD, FinDist.uniform] at hx
      simp [hnot] at hx
    refine Prod.ext rfl (Fin.ext ?_)
    simp [hwFin, ← C.computes x, hf x hxD, Nat.min_eq_left (hammingWeight_le x)]
  have hcoarsen : condEntropy μD (fun x => x i) (fun x j => C.g j x) ≤
      condEntropy μD (fun x => x i) (fun x => (Y_rest x, hwFin x)) :=
    condEntropy_le_of_det μD (fun x => x i) (fun x j => C.g j x)
      (fun x => (Y_rest x, hwFin x)) hdet
  rw [condEntropy_pair_partition_eq] at hcoarsen
  let bad_v : (J_rest → Bool) → ℝ := fun v =>
    if hv : 0 < (μD.map Y_rest).prob v then
      (μD.condOn Y_rest v hv).probEvent (fun x => flipBit x i ∉ D)
    else 0
  have hbad_nn : ∀ v, 0 ≤ bad_v v := fun v => by
    dsimp [bad_v]; split_ifs
    · exact FinDist.probEvent_nonneg _ _
    · exact le_rfl
  have hbad_avg : ∑ v : (J_rest → Bool), (μD.map Y_rest).prob v * bad_v v ≤ p_bad := by
    have heq := FinDist.probEvent_eq_sum_condOn μD Y_rest (fun x => flipBit x i ∉ D)
    have hsum_eq : ∑ v : (J_rest → Bool), (μD.map Y_rest).prob v * bad_v v =
        ∑ v : (J_rest → Bool),
          if hv : 0 < (μD.map Y_rest).prob v then
            (μD.map Y_rest).prob v *
              (μD.condOn Y_rest v hv).probEvent (fun x => flipBit x i ∉ D)
          else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp [bad_v]; split_ifs <;> simp
    rw [hsum_eq, ← heq]
  have hmarkov := FinDist.markov_good_prob (μD.map Y_rest).prob (μD.map Y_rest).nonneg
    (μD.map Y_rest).sum_one bad_v hbad_nn p_bad hbad_avg
  have hfiber : ∀ v : (J_rest → Bool),
      (if hv : 0 < (μD.map Y_rest).prob v then
        (μD.map Y_rest).prob v * condEntropy (μD.condOn Y_rest v hv) (fun x => x i) hwFin
       else 0) ≤
      (if bad_v v ≤ 2 * p_bad then
        (μD.map Y_rest).prob v * (1 - (2 : ℝ) ^ (-(6 * (q : ℤ) + 15)))
       else (μD.map Y_rest).prob v) := by
    intro v
    by_cases hg : bad_v v ≤ 2 * p_bad
    · simp only [hg, ite_true]
      split_ifs with hv
      · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hv)
        let Sv := D.filter (fun x => Y_rest x = v)
        have hSv_ne : Sv.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : (μD.map Y_rest).prob v = 0 := by
            unfold FinDist.map; dsimp only [μD, FinDist.uniform]
            refine Finset.sum_eq_zero fun x _ => ?_
            split_ifs with hY hxD <;> [exfalso; rfl; rfl]
            have hxSv : x ∈ Sv := Finset.mem_filter.mpr ⟨hxD, hY⟩
            rw [hemp] at hxSv; exact (Finset.notMem_empty x hxSv).elim
          linarith
        have hcond_eq : μD.condOn Y_rest v hv = FinDist.uniform Sv hSv_ne :=
          FinDist.condOn_uniform D hD Y_rest v hv hSv_ne
        rw [hcond_eq]
        have hSv_sub : Sv ⊆ D := Finset.filter_subset _ _
        have hSv_flip : ∀ x ∈ Sv, flipBit x i ∈ Sv ↔ flipBit x i ∈ D := by
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨fun h => h.1, fun hD' => ⟨hD', funext fun j => ?_⟩⟩
          have hj : i ∉ C.supp j.1 := (Finset.mem_filter.mp j.2).2
          simpa [Y_rest, C.g_depends j.1 x i hj] using congrFun hx.2 j
        have hWv_card : (Sv.image hammingWeight).card ≤ 2 ^ q := by
          let φ : (J_i → Bool) → ℕ := fun u =>
            C.h (fun j => if hj : j ∈ J_rest then v ⟨j, hj⟩ else u ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, by
                by_contra hnot
                exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩)⟩⟩)
          have him_sub : Sv.image hammingWeight ⊆ Finset.univ.image φ := by
            intro w hw
            rw [Finset.mem_image] at hw ⊢
            obtain ⟨x, hxSv, rfl⟩ := hw
            rw [Finset.mem_filter] at hxSv
            refine ⟨fun j => C.g j.1 x, Finset.mem_univ _, ?_⟩
            calc φ (fun j => C.g j.1 x) = C.h (fun j => C.g j x) := by
                  dsimp only [φ]; congr 1; funext j
                  split_ifs with hj
                  · exact (congrFun hxSv.2 ⟨j, hj⟩).symm
                  · rfl
              _ = f x := (C.computes x).symm
              _ = hammingWeight x := hf x hxSv.1
          calc (Sv.image hammingWeight).card ≤ (Finset.univ.image φ).card :=
                Finset.card_le_card him_sub
            _ ≤ (Finset.univ : Finset (J_i → Bool)).card := Finset.card_image_le
            _ = Fintype.card (J_i → Bool) := Finset.card_univ
            _ = 2 ^ J_i.card := by simp [Fintype.card_bool]
            _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hJ_card
        have hbad_v_le : (FinDist.uniform Sv hSv_ne).probEvent (fun x => flipBit x i ∉ D) ≤
            (2 : ℝ) ^ (-(23 * (q : ℤ)) + 1) := by
          have hb_eq : bad_v v = (FinDist.uniform Sv hSv_ne).probEvent (fun x => flipBit x i ∉ D) := by
            dsimp [bad_v]; simp only [hv, dite_true, hcond_eq]
          have h2p : 2 * p_bad ≤ (2 : ℝ) ^ (-(23 * (q : ℤ)) + 1) := by
            have hmul : 2 * (2 : ℝ) ^ (-(23 * (q : ℤ))) = (2 : ℝ) ^ (-(23 * (q : ℤ)) + 1) := by
              rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
            linarith
          linarith
        exact lemma26_good_fiber_step hq1 D i Sv hSv_ne hSv_sub hSv_flip hWv_card hbad_v_le
      · have hzb : (μD.map Y_rest).prob v = 0 :=
          le_antisymm (not_lt.mp hv) ((μD.map Y_rest).nonneg v)
        simp [hzb]
    · simp only [hg, ite_false]
      split_ifs with hv
      · exact mul_le_of_le_one_right (le_of_lt hv)
          (le_trans (condEntropy_le_entropy _ _ _) (entropy_bool_le_one _ _))
      · exact (μD.map Y_rest).nonneg v
  have hsum_all : (∑ v : (J_rest → Bool),
      if bad_v v ≤ 2 * p_bad then
        (μD.map Y_rest).prob v * (1 - (2 : ℝ) ^ (-(6 * (q : ℤ) + 15)))
      else (μD.map Y_rest).prob v) =
      1 - (∑ v : (J_rest → Bool), if bad_v v ≤ 2 * p_bad then (μD.map Y_rest).prob v else 0) *
        (2 : ℝ) ^ (-(6 * (q : ℤ) + 15)) := by
    have hpt : ∀ v : (J_rest → Bool),
        (if bad_v v ≤ 2 * p_bad then
          (μD.map Y_rest).prob v * (1 - (2 : ℝ) ^ (-(6 * (q : ℤ) + 15)))
         else (μD.map Y_rest).prob v) =
        (μD.map Y_rest).prob v -
          (if bad_v v ≤ 2 * p_bad then (μD.map Y_rest).prob v else 0) *
            (2 : ℝ) ^ (-(6 * (q : ℤ) + 15)) := fun v => by
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, (μD.map Y_rest).sum_one, Finset.sum_mul]
  have hbound_616 : (2 : ℝ) ^ (-(6 * (q : ℤ) + 16)) ≤
      (∑ v : (J_rest → Bool), if bad_v v ≤ 2 * p_bad then (μD.map Y_rest).prob v else 0) *
        (2 : ℝ) ^ (-(6 * (q : ℤ) + 15)) := by
    have heq : (2 : ℝ) ^ (-(6 * (q : ℤ) + 16)) = (1 / 2) * (2 : ℝ) ^ (-(6 * (q : ℤ) + 15)) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    rw [heq]
    exact mul_le_mul_of_nonneg_right hmarkov (by positivity)
  have h23_le_616 : (2 : ℝ) ^ (-(23 * (q : ℤ))) ≤ (2 : ℝ) ^ (-(6 * (q : ℤ) + 16)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hp_bad_nn : 0 ≤ p_bad := FinDist.probEvent_nonneg _ _
  calc condEntropy μD (fun x => x i) (fun x j => C.g j x)
      ≤ ∑ v : (J_rest → Bool), if hv : 0 < (μD.map Y_rest).prob v then
          (μD.map Y_rest).prob v * condEntropy (μD.condOn Y_rest v hv) (fun x => x i) hwFin
        else 0 := hcoarsen
    _ ≤ ∑ v : (J_rest → Bool), if bad_v v ≤ 2 * p_bad then
          (μD.map Y_rest).prob v * (1 - (2 : ℝ) ^ (-(6 * (q : ℤ) + 15)))
        else (μD.map Y_rest).prob v := Finset.sum_le_sum fun v _ => hfiber v
    _ = 1 - (∑ v : (J_rest → Bool), if bad_v v ≤ 2 * p_bad then (μD.map Y_rest).prob v else 0) *
          (2 : ℝ) ^ (-(6 * (q : ℤ) + 15)) := hsum_all
    _ ≤ 1 - (2 : ℝ) ^ (-(6 * (q : ℤ) + 16)) := by linarith [hbound_616]
    _ ≤ 1 + p_bad - (2 : ℝ) ^ (-(23 * (q : ℤ))) := by linarith [h23_le_616, hp_bad_nn]

/-! ## Section 4: Total `HW_n` Lower Bound and Partial `Cor 27` (`C = 24`) -/

/-- **Lemma 22 (Total `HW_n` Mutual Information Lower Bound):**
If `HW_n = h(g_1, ..., g_m)` and variable `i` is queried at most `q` times, then under the uniform
input distribution `X ~ {0, 1}^n`, `I[X_i : g_1(X), ..., g_m(X)] ≥ 2^{-23q}`. -/
theorem lemma22_total_hw_mutualInfo_lb {n k m q : ℕ}
    (C : CompDecomp k m (fun x : Fin n → Bool => hammingWeight x)) (i : Fin n)
    (hq : C.varDeg i ≤ q) :
    let μ := FinDist.uniform (Finset.univ : Finset (Fin n → Bool)) Finset.univ_nonempty
    (2 : ℝ) ^ (-(23 * (q : ℤ))) ≤ mutualInfo μ (fun x => x i) (fun x j => C.g j x) := by
  intro μ
  have hlem := lemma26_partial_hw_condEntropy_le Finset.univ Finset.univ_nonempty
    hammingWeight (fun _ _ => rfl) C i hq
  have hbad0 : μ.probEvent (fun x => flipBit x i ∉ (Finset.univ : Finset (Fin n → Bool))) = 0 := by
    simp [FinDist.probEvent]
  have hent_xi : entropy μ (fun x => x i) = 1 := by
    rw [entropy_bool_eq_binEntropy]
    have hprob : μ.probEvent (fun x => x i = true) = 1 / 2 := by
      have hcard : (Finset.univ.filter fun x : Fin n → Bool => x i = true).card * 2 = 2 ^ n := by
        let A₀ := Finset.univ.filter fun x : Fin n → Bool => x i = false
        let A₁ := Finset.univ.filter fun x : Fin n → Bool => x i = true
        have hbij : A₀.card = A₁.card := Finset.card_bij (fun x _ => flipBit x i)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [(Finset.mem_filter.mp hx).2]⟩)
          (fun x₁ _ x₂ _ h => by simpa using congrArg (fun y => flipBit y i) h)
          (fun y hy => ⟨flipBit y i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [(Finset.mem_filter.mp hy).2]⟩, by simp⟩)
        have hdisj : Disjoint A₀ A₁ := Finset.disjoint_left.mpr fun x h1 h2 => by
          rw [Finset.mem_filter] at h1 h2; simp_all
        have hunion : A₀ ∪ A₁ = Finset.univ := by
          ext x; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases x i <;> tauto
        have hsum : A₀.card + A₁.card = 2 ^ n := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
        change (Finset.univ.filter fun x : Fin n → Bool => x i = true).card * 2 = 2 ^ n
        change A₁.card * 2 = 2 ^ n
        omega
      dsimp [μ]
      rw [FinDist.probEvent_uniform, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      have hcast : ((Finset.univ.filter fun x : Fin n → Bool => x i = true).card : ℝ) * 2 =
          ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hcard
      have hpos : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
      linarith
    rw [hprob, binEntropy_half]
  unfold mutualInfo
  rw [hent_xi]
  dsimp only at hlem
  rw [hbad0] at hlem
  linarith

/-- **Corollary 27 (Partial Hamming Weight Lower Bound, Repaired `C = 24`):**
If `∀ x ∈ D, f x = |x|`, `C : CompDecomp k m f`, every variable has query degree at most `q`
(`1 ≤ q`), and `∀ i, Pr_{X ~ D}[X^{⊕ i} ∉ D] ≤ 2^{-24q}`, then
`m + (n - log₂ |D|) ≥ n · 2^{-24q}`. -/
theorem cor27_partial_hw_m_lb {n k m q : ℕ} (hq : 1 ≤ q)
    (D : Finset (Fin n → Bool)) (hD : D.Nonempty) (f : (Fin n → Bool) → ℕ)
    (hf : ∀ x ∈ D, f x = hammingWeight x) (C : CompDecomp k m f)
    (hdeg : ∀ i : Fin n, C.varDeg i ≤ q)
    (hflip : ∀ i : Fin n,
      (FinDist.uniform D hD).probEvent (fun x => flipBit x i ∉ D) ≤ (2 : ℝ) ^ (-(24 * (q : ℤ)))) :
    (m : ℝ) + ((n : ℝ) - log2 (D.card : ℝ)) ≥ (n : ℝ) * (2 : ℝ) ^ (-(24 * (q : ℤ))) := by
  let μD := FinDist.uniform D hD
  let G : (Fin n → Bool) → (Fin m → Bool) := fun x j => C.g j x
  have hmi_ub : mutualInfo μD id G ≤ (m : ℝ) := by
    rw [mutualInfo_symm]
    have hdet : ∃ φ : (Fin n → Bool) → (Fin m → Bool), ∀ x, 0 < μD.prob x → G x = φ (id x) :=
      ⟨G, fun _ _ => rfl⟩
    have hcond0 : condEntropy μD G id = 0 := condEntropy_eq_zero_of_det μD id G hdet
    unfold mutualInfo
    rw [hcond0, sub_zero]
    calc entropy μD G ≤ ∑ j : Fin m, entropy μD (fun x => C.g j x) :=
          entropy_pi_le_sum m μD G
      _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => entropy_bool_le_one μD _
      _ = (m : ℝ) := by simp
  have hcond_sum : condEntropy μD id G ≤
      ∑ i : Fin n, (1 + (2 : ℝ) ^ (-(24 * (q : ℤ))) - (2 : ℝ) ^ (-(23 * (q : ℤ)))) := by
    calc condEntropy μD id G ≤ ∑ i : Fin n, condEntropy μD (fun x => x i) G :=
          condEntropy_pi_le_sum n μD id G
      _ ≤ ∑ _i : Fin n, (1 + (2 : ℝ) ^ (-(24 * (q : ℤ))) - (2 : ℝ) ^ (-(23 * (q : ℤ)))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hlem := lemma26_partial_hw_condEntropy_le D hD f hf C i (hdeg i)
          dsimp only at hlem
          linarith [hflip i]
  have hgap : (2 : ℝ) ^ (-(24 * (q : ℤ))) ≤
      (2 : ℝ) ^ (-(23 * (q : ℤ))) - (2 : ℝ) ^ (-(24 * (q : ℤ))) := by
    have hhalf : (2 : ℝ) ^ (-(24 * (q : ℤ))) ≤ (2 : ℝ) ^ (-(23 * (q : ℤ))) / 2 := by
      have heq : (2 : ℝ) ^ (-(23 * (q : ℤ))) / 2 = (2 : ℝ) ^ (-(23 * (q : ℤ)) - 1) := by
        rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]
      rw [heq]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    linarith
  have hent_id : entropy μD id = log2 (D.card : ℝ) := entropy_id_uniform D hD
  unfold mutualInfo at hmi_ub
  rw [hent_id] at hmi_ub
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcond_sum
  nlinarith

/-- **Corollary 23 (Total `HW_n` Lower Bound):**
If `HW_n = h(g_1, ..., g_m)` and every variable is queried at most `q` times, then `m ≥ n · 2^{-23q}`. -/
theorem cor23_total_hw_m_lb {n k m q : ℕ}
    (C : CompDecomp k m (fun x : Fin n → Bool => hammingWeight x))
    (hdeg : ∀ i : Fin n, C.varDeg i ≤ q) :
    (n : ℝ) * (2 : ℝ) ^ (-(23 * (q : ℤ))) ≤ (m : ℝ) := by
  let μ := FinDist.uniform (Finset.univ : Finset (Fin n → Bool)) Finset.univ_nonempty
  let G : (Fin n → Bool) → (Fin m → Bool) := fun x j => C.g j x
  have hmi_ub : mutualInfo μ id G ≤ (m : ℝ) := by
    rw [mutualInfo_symm]; unfold mutualInfo
    rw [condEntropy_eq_zero_of_det μ id G ⟨G, fun _ _ => rfl⟩, sub_zero]
    calc entropy μ G ≤ ∑ j : Fin m, entropy μ (fun x => C.g j x) := entropy_pi_le_sum m μ G
      _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => entropy_bool_le_one μ _
      _ = (m : ℝ) := by simp
  have hmi_lb : (n : ℝ) * (2 : ℝ) ^ (-(23 * (q : ℤ))) ≤ mutualInfo μ id G := by
    have hent : entropy μ id = (n : ℝ) := by
      rw [entropy_id_uniform, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, log2_pow, log2_two, mul_one]
    have hcond_le : condEntropy μ id G ≤ ∑ i : Fin n, condEntropy μ (fun x => x i) G :=
      condEntropy_pi_le_sum n μ id G
    have hsum_xi : ∑ i : Fin n, (1 - condEntropy μ (fun x => x i) G) ≥
        (n : ℝ) * (2 : ℝ) ^ (-(23 * (q : ℤ))) := by
      have hpt : ∀ i : Fin n, (2 : ℝ) ^ (-(23 * (q : ℤ))) ≤
          1 - condEntropy μ (fun x => x i) G := fun i => by
        have hlem := lemma22_total_hw_mutualInfo_lb C i (hdeg i)
        dsimp only at hlem
        have hle1 : entropy μ (fun x => x i) ≤ 1 := entropy_bool_le_one μ _
        unfold mutualInfo at hlem; linarith
      calc (n : ℝ) * (2 : ℝ) ^ (-(23 * (q : ℤ)))
          = ∑ _i : Fin n, (2 : ℝ) ^ (-(23 * (q : ℤ))) := by simp
        _ ≤ ∑ i : Fin n, (1 - condEntropy μ (fun x => x i) G) := Finset.sum_le_sum fun i _ => hpt i
    unfold mutualInfo; rw [hent]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsum_xi
    linarith
  exact le_trans hmi_lb hmi_ub

/-- Elementary bound: `q + 1 ≤ 2 ^ q` for all `q : ℕ`. -/
theorem nat_add_one_le_two_pow (q : ℕ) : q + 1 ≤ 2 ^ q := by
  induction q with
  | zero => decide
  | succ q ih =>
      have : 2 ^ (q + 1) = 2 ^ q + 2 ^ q := by ring
      omega

/-- **Theorem 24 (Composition Complexity of `HW_n`):**
For all `1 ≤ k ≤ n`, `CC_k(HW_n) ≥ (1 / 54) * (n / k) * ln k`. -/
theorem thm24_hw_compComplexity_lb :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      c₀ * ((n : ℝ) / k) * Real.log k ≤
        (compComplexity k (fun x : Fin n → Bool => hammingWeight x) : ℝ) := by
  refine ⟨1 / 54, by norm_num, fun n k hk hkn => ?_⟩
  by_cases hk1 : k = 1
  · subst hk1; simp
  have hk2 : 2 ≤ k := by omega
  have hn2 : 2 ≤ n := le_trans hk2 hkn
  obtain ⟨C⟩ := exists_optimal_compDecomp (fun x : Fin n → Bool => hammingWeight x)
    ⟨n, exists_compDecomp_of_pos hk _⟩
  let m := compComplexity k (fun x : Fin n → Bool => hammingWeight x)
  have hmk_ge_n : n ≤ m * k := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, C.varDeg i := Finset.sum_le_sum fun i _ => every_var_queried_hw C i
      _ ≤ m * k := C.sum_varDeg_le
  let n' : ℕ := n / 2
  have hn'_pos : 1 ≤ n' := by dsimp [n']; omega
  have hn'_lt : n' < n := by dsimp [n']; omega
  let q : ℕ := (m * k) / (n - n')
  have hq_pos : 1 ≤ q := Nat.div_pos (le_trans (Nat.sub_le n n') hmk_ge_n) (by omega)
  obtain ⟨I, hIcard, hIdeg⟩ := exists_low_deg_subset hn'_lt C
  let e : Fin n' ≃ I := (Finset.equivFinOfCardEq hIcard).symm
  let C_red := lemma11_query_reduction C I e (fun _ => false)
  have heq_hw : (fun x : Fin n' → Bool =>
      hammingWeight (fun i => if hi : i ∈ I then x (e.symm ⟨i, hi⟩) else false)) =
      (fun x : Fin n' → Bool => hammingWeight x) := funext (hw_restrict_eq I hIcard)
  let C' : CompDecomp k m (fun x : Fin n' → Bool => hammingWeight x) :=
    { g := C_red.g, supp := C_red.supp, supp_card := C_red.supp_card,
      g_depends := C_red.g_depends, h := C_red.h,
      computes := fun x => by
        rw [← congrFun heq_hw x]
        exact C_red.computes x }
  have hdeg' : ∀ t : Fin n', C'.varDeg t ≤ q := fun t => by
    change C_red.varDeg t ≤ q
    rw [lemma11_varDeg_eq]
    exact hIdeg (e t).1 (e t).2
  have hcor := cor23_total_hw_m_lb C' hdeg'
  have hmk_lt : m * k < (n - n') * (q + 1) := Nat.lt_mul_div_succ (m * k) (by omega)
  have hmk_le : m * k ≤ 2 * n * q := by
    have h1 : (n - n') * (q + 1) ≤ n * (2 * q) :=
      Nat.mul_le_mul (Nat.sub_le n n') (by omega)
    nlinarith
  have hn'_ge : (n : ℝ) ≤ 3 * (n' : ℝ) := by
    have : n ≤ 3 * n' := by dsimp [n']; omega
    exact_mod_cast this
  have hk_real : (0 : ℝ) < k := by positivity
  have hm_ub : (m : ℝ) ≤ 2 * (n : ℝ) * q / k := by
    rw [le_div_iff₀ hk_real]
    exact_mod_cast hmk_le
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpow_le : (k : ℝ) ≤ 6 * (q : ℝ) * (2 : ℝ) ^ (23 * (q : ℤ)) := by
    have h1 : (n' : ℝ) * (2 : ℝ) ^ (-(23 * (q : ℤ))) ≤ 2 * (n : ℝ) * q / k := le_trans hcor hm_ub
    have h2 : (n : ℝ) / 3 * (2 : ℝ) ^ (-(23 * (q : ℤ))) ≤ 2 * (n : ℝ) * q / k :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h1
    have h3 : (2 : ℝ) ^ (-(23 * (q : ℤ))) / 3 ≤ 2 * (q : ℝ) / k := by
      have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hn_pos))
      field_simp [ne_of_gt hn_pos, ne_of_gt hk_real] at this ⊢; linarith
    have h4 : (k : ℝ) * (2 : ℝ) ^ (-(23 * (q : ℤ))) ≤ 6 * (q : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hk_real] at h3; linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (2 : ℝ) ^ (23 * (q : ℤ)))
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one] at h5
    linarith
  have hpow_nat : k ≤ 2 ^ (24 * q + 3) := by
    have hq_pow : q ≤ 2 ^ q := le_trans (Nat.le_succ q) (nat_add_one_le_two_pow q)
    have h6 : 6 * q * 2 ^ (23 * q) ≤ 2 ^ (24 * q + 3) := by
      calc 6 * q * 2 ^ (23 * q) ≤ 8 * 2 ^ q * 2 ^ (23 * q) := by gcongr; norm_num
        _ = 2 ^ 3 * (2 ^ q * 2 ^ (23 * q)) := by ring
        _ = 2 ^ (24 * q + 3) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have hcast : ((6 * q * 2 ^ (23 * q) : ℕ) : ℝ) = 6 * (q : ℝ) * (2 : ℝ) ^ (23 * (q : ℤ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
        ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    have h6_real : 6 * (q : ℝ) * (2 : ℝ) ^ (23 * (q : ℤ)) ≤ ((2 ^ (24 * q + 3) : ℕ) : ℝ) := by
      rw [← hcast]; exact_mod_cast h6
    exact_mod_cast le_trans hpow_le h6_real
  have hlog2_k : Real.log k ≤ (27 : ℝ) * q := by
    have hle_log := Real.log_le_log hk_real (by exact_mod_cast hpow_nat : (k : ℝ) ≤ 2 ^ (24 * q + 3))
    rw [Real.log_pow] at hle_log
    have hq_real : (1 : ℝ) ≤ q := by exact_mod_cast hq_pos
    have h24 := mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_one) (by positivity : 0 ≤ ((24 * q + 3 : ℕ) : ℝ))
    have h27 : ((24 * q + 3 : ℕ) : ℝ) ≤ 27 * (q : ℝ) := by push_cast; linarith
    linarith
  have hq_mk : (n : ℝ) * q ≤ 2 * (m : ℝ) * k := by
    have h1 := Nat.mul_le_mul_left 2 (Nat.mul_div_le (m * k) (n - n'))
    have h2 : n ≤ 2 * (n - n') := by dsimp [n']; omega
    have h3 : n * q ≤ 2 * m * k :=
      le_trans (Nat.mul_le_mul_right q h2)
        (by rw [Nat.mul_assoc]; exact le_trans h1 (le_of_eq (Nat.mul_assoc 2 m k).symm))
    exact_mod_cast h3
  have hrew : (1 / 54 : ℝ) * ((n : ℝ) / k) * Real.log k = ((n : ℝ) * Real.log k / 54) / k := by ring
  rw [hrew, div_le_iff₀ hk_real]
  linarith [mul_le_mul_of_nonneg_left (by linarith : Real.log k / 27 ≤ q) (le_of_lt hn_pos)]
end PNP.LRT22CompositionAndPartialHWCore

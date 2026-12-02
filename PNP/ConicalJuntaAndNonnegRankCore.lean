/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeterministicQueryLiftingCore
import PNP.AlgebraicNaturalProofsCore
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conical Juntas, Nonnegative Matrix Rank, Rectangle Covers, & LP Duality

This module builds the core algebraic, combinatorial, and linear-programming foundations for
the nonnegative-junta characterization of communication rectangles of Göös, Lovett, Meka,
Watson, and Zuckerman (*STOC 2015*, pp. 257–266; *SIAM J. Comput.* 45(5):1835–1869, 2016,
`doi:10.1137/15m103145x`):

1. **Conjunctions (`Cube n`), Canonical Enumeration (`allCubes`), & Conical Juntas (`ConicalJunta`):**
   - Formalizes Boolean conjunctions / subcubes `Cube n` of width `c.width = c.fixed.length`,
     constructs a complete canonical enumeration `allCubes n d` of size at most `(2 * n + 1) ^ d`,
     and defines nonnegative linear combinations `ConicalJunta n F` (`∑ w_C · 𝟙_C`, `w_C ≥ 0`)
     along with exact (`HasConicalDeg`), approximate (`HasApproxConicalDeg`), and zero-on-zeros
     approximate (`HasZeroOnZerosApproxConicalDeg`) junta degrees.
   - Proves `subcubePartition_to_conicalJunta_spec` and `queryDT_to_conicalJunta_spec`
     (`conicalDeg(f) ≤ UC(f) ≤ D^{dt}(f)`), `hasConicalDeg_n`, and `coalesceConicalJunta`.
2. **Finite-Dimensional Farkas Duality & Dual Witness Characterization:**
   - Proves the finite-dimensional Fourier–Motzkin Farkas dichotomy (`farkas_system_dichotomy`,
     `farkas_cone_dichotomy`) over any linearly ordered field `F` (both `ℚ` and `ℝ`).
   - Establishes the exact dual characterization of conical junta degree
     (`hasConicalDeg_iff_no_dual_witness`), the robust dual characterization of zero-on-zeros
     approximate conical degree (`hasZeroOnZerosApproxConicalDeg_iff_no_dual`), and
     equivalence of rational and real exact conical degree (`hasConicalDeg_rat_iff_real`).
3. **Nonnegative Rank (`HasNonnegRank`), Cover/Partition Hierarchy, & Junta Compilation:**
   - Defines nonnegative matrix factor rank (`HasNonnegRank`, `nonnegRank`), `1`-monochromatic
     rectangle covers (`HasRectCover`), and disjoint `1`-monochromatic partitions
     (`HasOneRectPartition`).
   - Proves the full hierarchy `rank_F(M) ≤ nonnegRank(M) ≤ part1(M) ≤ χ(M)`,
     `cover1(M) ≤ nonnegRank(M)` for `0`-`1` matrices, `log₂ nonnegRank(M_f) ≤ D^{cc}(f)`, and the
     direct conical-junta-to-rectangle compilation upper bound
     `conicalJunta_lift_nonnegRank`: `nonnegRank(M_{f ∘ Ind_m^n}) ≤ (2 * n + 1)^d * m^d`.

## References

- Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman (2015 / 2016),
  *Rectangles are nonnegative juntas*, *STOC 2015*, pp. 257–266, `doi:10.1145/2746539.2746596`;
  *SIAM J. Comput.* 45(5):1835–1869 (2016), `doi:10.1137/15m103145x`.
- Mihalis Yannakakis (1991), *Expressing combinatorial optimization problems by linear programs*,
  *J. Comput. System Sci.* 43(3):441–466.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ConicalJuntaAndNonnegRankCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.GGKSResolutionLifting (indAssign allXOn allXOn_length_le exists_mem_allXOn_agree)
open PNP.DeterministicQueryLiftingCore
open PNP.AlgebraicNaturalProofsCore (HasFactorRank Matrix.rank_le_of_hasFactorRank)

/-! ## Section 1: List Summations, Conjunctions (`Cube`), & Conical Juntas -/

/-- Safe indexed access helper avoiding parser ambiguity on parenthesized list expressions. -/
def listAt {α : Type} (l : List α) (i : Fin l.length) : α :=
  l[i.val]'i.isLt

/-- Generic list summation `∑_{x ∈ l} f x` over any commutative additive monoid `F`. -/
def listSum {α F : Type} [AddCommMonoid F] (l : List α) (f : α → F) : F :=
  l.foldr (fun x acc => f x + acc) 0

/-- `listSum` over the empty list equals `0`. -/
@[simp] theorem listSum_nil {α F : Type} [AddCommMonoid F] (f : α → F) :
    listSum [] f = 0 := rfl

/-- `listSum` over `x :: xs` equals `f x + listSum xs f`. -/
@[simp] theorem listSum_cons {α F : Type} [AddCommMonoid F] (x : α) (xs : List α)
    (f : α → F) : listSum (x :: xs) f = f x + listSum xs f := rfl

/-- `listSum` distributes over list append. -/
theorem listSum_append {α F : Type} [AddCommMonoid F] (l₁ l₂ : List α) (f : α → F) :
    listSum (l₁ ++ l₂) f = listSum l₁ f + listSum l₂ f := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

/-- `listSum` over a mapped list equals `listSum` of the composition. -/
theorem listSum_map {α β F : Type} [AddCommMonoid F] (l : List α) (g : α → β)
    (f : β → F) : listSum (l.map g) f = listSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Pointwise congruence on list members for `listSum`. -/
theorem listSum_congr {α F : Type} [AddCommMonoid F] {l : List α} {f g : α → F}
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [listSum_cons]
      rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- Additivity of `listSum`. -/
theorem listSum_add {α F : Type} [AddCommMonoid F] (l : List α) (f g : α → F) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [listSum_cons, ih]
      ac_rfl

/-- Left scalar distributivity of `listSum` over a semiring. -/
theorem listSum_mul_left {α F : Type} [NonUnitalNonAssocSemiring F] (l : List α) (c : F)
    (f : α → F) : listSum l (fun x => c * f x) = c * listSum l f := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [listSum_cons, ih, mul_add]

/-- Right scalar distributivity of `listSum` over a semiring. -/
theorem listSum_mul_right {α F : Type} [NonUnitalNonAssocSemiring F] (l : List α) (c : F)
    (f : α → F) : listSum l (fun x => f x * c) = listSum l f * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [listSum_cons, ih, add_mul]

/-- Scalar multiplication distributes across `listSum`. -/
theorem listSum_smul {α F V : Type} [AddCommMonoid V] [Monoid F] [DistribMulAction F V]
    (l : List α) (c : F) (f : α → V) :
    listSum l (fun x => c • f x) = c • listSum l f := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [listSum_cons, ih, smul_add]

/-- Pointwise monotonicity of `listSum` in an ordered additive monoid. -/
theorem listSum_le_listSum {α F : Type} [AddCommMonoid F] [PartialOrder F]
    [IsOrderedAddMonoid F] {l : List α} {f g : α → F}
    (h : ∀ x ∈ l, f x ≤ g x) : listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih =>
      simp only [listSum_cons]
      exact add_le_add (h x List.mem_cons_self)
        (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Nonnegativity of `listSum` from termwise nonnegativity. -/
theorem listSum_nonneg {α F : Type} [AddCommMonoid F] [PartialOrder F]
    [IsOrderedAddMonoid F] {l : List α} {f : α → F}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ listSum l f := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih =>
      simp only [listSum_cons]
      exact add_nonneg (h x List.mem_cons_self)
        (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Nonpositivity of `listSum` from termwise nonpositivity. -/
theorem listSum_nonpos {α F : Type} [AddCommMonoid F] [PartialOrder F]
    [IsOrderedAddMonoid F] {l : List α} {f : α → F}
    (h : ∀ x ∈ l, f x ≤ 0) : listSum l f ≤ 0 := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih =>
      simp only [listSum_cons]
      exact add_nonpos (h x List.mem_cons_self)
        (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Every `listSum` of `0` equals `0`. -/
theorem listSum_eq_zero {α F : Type} [AddCommMonoid F] {l : List α} {f : α → F}
    (h : ∀ x ∈ l, f x = 0) : listSum l f = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [listSum_cons, h x List.mem_cons_self,
        ih fun y hy => h y (List.mem_cons_of_mem x hy), add_zero]

/-- Double-sum interchange for `listSum`. -/
theorem listSum_swap {α β F : Type} [AddCommMonoid F] (A : List α) (B : List β)
    (f : α → β → F) :
    listSum A (fun a => listSum B (fun b => f a b)) =
      listSum B (fun b => listSum A (fun a => f a b)) := by
  induction A with
  | nil =>
      symm
      exact listSum_eq_zero fun _ _ => rfl
  | cons a as ih =>
      simp only [listSum_cons, ih, listSum_add]

/-- `listSum` over `l` where all terms except one duplicate-free member `a` vanish equals `f a`. -/
theorem listSum_single_nodup {α F : Type} [AddCommMonoid F] {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → F} (hz : ∀ y ∈ l, y ≠ a → f y = 0) :
    listSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      simp only [listSum_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hxs : listSum xs f = 0 :=
          listSum_eq_zero fun y hy =>
            hz y (List.mem_cons_of_mem a hy) (fun h => hx_not (h ▸ hy))
        rw [hxs, add_zero]
      · have hfx : f x = 0 := hz x List.mem_cons_self (fun h => hx_not (h ▸ hmem))
        rw [hfx, zero_add, ih hxs_nd hmem fun y hy hne =>
          hz y (List.mem_cons_of_mem x hy) hne]

/-- Ring homomorphism preservation for `listSum`. -/
theorem listSum_ringHom_map {α R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (l : List α) (f : α → R) :
    φ (listSum l f) = listSum l (fun x => φ (f x)) := by
  induction l with
  | nil => exact map_zero φ
  | cons x xs ih => simp only [listSum_cons, map_add, ih]

/-- `listSum` over `l` equals `Finset.univ` sum over `Fin l.length`. -/
theorem listSum_eq_fin_sum {α F : Type} [AddCommMonoid F] (l : List α) (f : α → F) :
    listSum l f = ∑ i : Fin l.length, f (listAt l i) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [listSum_cons, List.length_cons, Fin.sum_univ_succ, ih]
      rfl

/-- Every `x : Assignment n` appears in `allAssignments n`. -/
theorem mem_allAssignments_cube : ∀ {n : Nat} (x : Assignment n), x ∈ allAssignments n
  | 0, x => by
      have hx : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [hx]; exact List.mem_cons_self
  | n + 1, x => by
      dsimp only [allAssignments]
      let f : Assignment n := fun j => x j.succ
      have hf : f ∈ allAssignments n := mem_allAssignments_cube f
      have hre : x = fun i => Fin.cases (x 0) f i := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      cases hx0 : x 0 with
      | false =>
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨f, hf, by rw [← hx0]; exact hre.symm⟩
      | true =>
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨f, hf, by rw [← hx0]; exact hre.symm⟩

/-- `allAssignments n` is duplicate-free. -/
theorem allAssignments_nodup_cube : ∀ n : Nat, (allAssignments n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
      dsimp only [allAssignments]
      have ih := allAssignments_nodup_cube n
      let g : Bool → Assignment n → Assignment (n + 1) := fun b f i => Fin.cases b f i
      have hinj : ∀ b : Bool, Function.Injective (g b) := by
        intro b f₁ f₂ hEq
        funext j
        have := congrFun hEq j.succ
        simpa [g] using this
      rw [List.nodup_append]
      refine ⟨ih.map (hinj false), ih.map (hinj true), fun x hx y hy hxy => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      have h0 := congrFun hxy 0
      simp at h0

/-- Length of `allAssignments n` is `2 ^ n`. -/
theorem allAssignments_length_cube : ∀ n : Nat, (allAssignments n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      dsimp only [allAssignments]
      rw [List.length_append, List.length_map, List.length_map,
        allAssignments_length_cube n, Nat.pow_succ, Nat.mul_two]

/-- Equivalence between `Assignment n` and `Fin (allAssignments n).length`. -/
noncomputable def assignmentFinEquiv (n : Nat) :
    Assignment n ≃ Fin (allAssignments n).length where
  toFun z := ⟨(allAssignments n).idxOf z, List.idxOf_lt_length_iff.mpr (mem_allAssignments_cube z)⟩
  invFun i := listAt (allAssignments n) i
  left_inv z := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_allAssignments_cube z))
  right_inv i := Fin.ext ((allAssignments_nodup_cube n).idxOf_getElem i.val i.isLt)

/-- A Boolean conjunction / subcube on `{0, 1}^n` fixing a duplicate-free list `fixed` of
coordinates to `assign`. -/
structure Cube (n : Nat) where
  -- Duplicate-free list of fixed variable coordinates.
  fixed : List (Fin n)
  -- Duplicate-freeness witness for `fixed`.
  fixed_nodup : fixed.Nodup
  -- Target Boolean values on `fixed`.
  assign : Fin n → Bool

/-- Width (number of fixed literals) of a conjunction `c : Cube n`. -/
def Cube.width {n : Nat} (c : Cube n) : Nat :=
  c.fixed.length

/-- Boolean membership test `c.mem z` checking whether `z : Assignment n` satisfies conjunction `c`. -/
def Cube.mem {n : Nat} (c : Cube n) (z : Assignment n) : Bool :=
  c.fixed.all fun v => z v == c.assign v

/-- `{0, 1}`-valued indicator function of a conjunction `c : Cube n` in semiring `F`. -/
def Cube.ind {n : Nat} (F : Type) [Zero F] [One F] (c : Cube n) (z : Assignment n) : F :=
  if c.mem z then 1 else 0

/-- Convert a `Subcube n α` from `DeterministicQueryLiftingCore` into a `Cube n`. -/
def Cube.ofSubcube {n : Nat} {α : Type} (c : Subcube n α) : Cube n :=
  ⟨c.fixed, c.fixed_nodup, c.assign⟩

/-- Convert a `Cube n` into a `Subcube n α` with output label `val`. -/
def Cube.toSubcube {n : Nat} {α : Type} (c : Cube n) (val : α) : Subcube n α :=
  ⟨c.fixed, c.fixed_nodup, c.assign, val⟩

/-- `Cube.ofSubcube` preserves membership identically. -/
@[simp] theorem Cube.ofSubcube_mem {n : Nat} {α : Type} (c : Subcube n α)
    (z : Assignment n) : (Cube.ofSubcube c).mem z = c.mem z := rfl

/-- `Cube.toSubcube` preserves membership identically. -/
@[simp] theorem Cube.toSubcube_mem {n : Nat} {α : Type} (c : Cube n) (val : α)
    (z : Assignment n) : (c.toSubcube val).mem z = c.mem z := rfl

private def stepCube {n : Nat} (p : Fin n × Bool) (c : Cube n) : Option (Cube n) :=
  if h : p.1 ∈ c.fixed then none
  else some ⟨p.1 :: c.fixed, List.nodup_cons.mpr ⟨h, c.fixed_nodup⟩,
    fun w => if w = p.1 then p.2 else c.assign w⟩

private def finBoolPairs (n : Nat) : List (Fin n × Bool) :=
  (List.finRange n).flatMap fun v => [(v, false), (v, true)]

private theorem finBoolPairs_length (n : Nat) : (finBoolPairs n).length = 2 * n := by
  dsimp only [finBoolPairs]
  have hfl : ∀ (l : List (Fin n)),
      (l.flatMap fun v => [(v, false), (v, true)]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
  rw [hfl, List.length_finRange]

private theorem mem_finBoolPairs {n : Nat} (v : Fin n) (b : Bool) :
    (v, b) ∈ finBoolPairs n := by
  dsimp only [finBoolPairs]
  refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
  cases b <;> simp

/-- Computable enumeration of all `Cube n` representations of exact width `k`. -/
def allCubesExact (n : Nat) : Nat → List (Cube n)
  | 0 => [⟨[], List.nodup_nil, fun _ => false⟩]
  | k + 1 =>
      (finBoolPairs n).flatMap fun p =>
        (allCubesExact n k).filterMap (stepCube p)

private theorem filterMap_length_le {α β : Type} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := filterMap_length_le f xs
      dsimp only [List.filterMap_cons]
      cases f x <;> simp only [List.length_cons] <;> omega

private theorem flatMap_length_le_mul_core {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ c) : (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := h x List.mem_cons_self
      have h2 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
      omega

/-- Cardinality bound `(allCubesExact n k).length ≤ (2 * n) ^ k`. -/
theorem allCubesExact_length_le (n : Nat) :
    ∀ k : Nat, (allCubesExact n k).length ≤ (2 * n) ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
      dsimp only [allCubesExact]
      have ih := allCubesExact_length_le n k
      have hfl := flatMap_length_le_mul_core (finBoolPairs n)
        (fun p => (allCubesExact n k).filterMap (stepCube p)) ((2 * n) ^ k) fun p _ =>
          Nat.le_trans (filterMap_length_le (stepCube p) (allCubesExact n k)) ih
      rw [finBoolPairs_length, Nat.mul_comm] at hfl
      simpa [Nat.pow_succ] using hfl

/-- Every `c ∈ allCubesExact n k` has width equal to `k`. -/
theorem allCubesExact_width {n : Nat} :
    ∀ (k : Nat) {c : Cube n}, c ∈ allCubesExact n k → c.width = k
  | 0, c, hc => by
      rcases List.mem_singleton.mp hc with rfl
      rfl
  | k + 1, c, hc => by
      dsimp only [allCubesExact] at hc
      obtain ⟨p, _, hc'⟩ := List.mem_flatMap.mp hc
      obtain ⟨c0, hc0, hstep⟩ := List.mem_filterMap.mp hc'
      dsimp only [stepCube] at hstep
      split at hstep
      · cases hstep
      · cases hstep
        have ih := allCubesExact_width k hc0
        simpa [Cube.width, List.length_cons] using ih

private theorem exists_cube_in_allCubesExact {n : Nat} :
    ∀ (k : Nat) (fs : List (Fin n)), fs.Nodup → fs.length = k →
      ∀ (assign : Fin n → Bool),
        ∃ c' ∈ allCubesExact n k, c'.fixed = fs ∧ ∀ u ∈ fs, c'.assign u = assign u
  | 0, [], _, _, _ =>
      ⟨⟨[], List.nodup_nil, fun _ => false⟩, List.mem_cons_self, rfl,
        fun _ h => False.elim (List.not_mem_nil h)⟩
  | 0, _ :: _, _, hlen, _ => by simp at hlen
  | k + 1, [], _, hlen, _ => by simp at hlen
  | k + 1, v :: vs, hnd, hlen, assign => by
      obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
      have hvslen : vs.length = k := by simpa using hlen
      obtain ⟨c', hc'mem, hc'fix, hc'ag⟩ := exists_cube_in_allCubesExact k vs hvs_nd hvslen assign
      have hv_not_c' : v ∉ c'.fixed := hc'fix ▸ hv_not
      let cNew : Cube n :=
        ⟨v :: c'.fixed, List.nodup_cons.mpr ⟨hv_not_c', c'.fixed_nodup⟩,
          fun w => if w = v then assign v else c'.assign w⟩
      have hstep : stepCube (v, assign v) c' = some cNew := by
        dsimp only [stepCube]
        simp only [hv_not_c', ↓reduceDIte]
        rfl
      refine ⟨cNew, ?_, ?_, fun u hu => ?_⟩
      · dsimp only [allCubesExact]
        exact List.mem_flatMap.mpr ⟨(v, assign v), mem_finBoolPairs v (assign v),
          List.mem_filterMap.mpr ⟨c', hc'mem, hstep⟩⟩
      · simp [cNew, hc'fix]
      · rcases List.mem_cons.mp hu with rfl | hus
        · simp [cNew]
        · have huv : u ≠ v := fun h => hv_not (h ▸ hus)
          simp only [cNew, huv, ↓reduceIte]
          exact hc'ag u hus

/-- Complete computable list of canonical cubes of width at most `d`. -/
def allCubes (n d : Nat) : List (Cube n) :=
  (List.range (d + 1)).flatMap (allCubesExact n)

private theorem range_map_pow_mul (x : Nat) :
    ∀ m : Nat, ((List.range m).map fun k => x ^ (k + 1)).sum =
      x * ((List.range m).map fun k => x ^ k).sum
  | 0 => by simp
  | m + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        range_map_pow_mul x m, Nat.mul_add, Nat.pow_succ, Nat.mul_comm (x ^ m) x]

private theorem range_map_pow_shift (x : Nat) :
    ∀ m : Nat, ((List.range (m + 1)).map fun k => x ^ k).sum =
      1 + ((List.range m).map fun k => x ^ (k + 1)).sum
  | 0 => by simp
  | m + 1 => by
      conv_lhs => rw [List.range_succ]
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        range_map_pow_shift x m]
      conv_rhs => rw [List.range_succ]
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      omega

private theorem sum_geom_le_pow_succ (x : Nat) :
    ∀ d : Nat, ((List.range (d + 1)).map fun k => x ^ k).sum ≤ (x + 1) ^ d
  | 0 => by simp
  | d + 1 => by
      have ih := sum_geom_le_pow_succ x d
      have hmul_le := range_map_pow_mul x (d + 1)
      have hsum_split := range_map_pow_shift x (d + 1)
      have hpow1 : 1 ≤ (x + 1) ^ d := Nat.pow_pos (by omega)
      rw [show d + 1 + 1 = d + 2 from rfl, hsum_split, hmul_le, Nat.pow_succ, Nat.mul_add,
        Nat.mul_one]
      have hxm := Nat.mul_le_mul_left x ih
      rw [Nat.mul_comm ((x + 1) ^ d) x]
      omega

private theorem flatMap_length_sum {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun a => (f a).length).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem sum_map_le_sum_map {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Size upper bound `(allCubes n d).length ≤ (2 * n + 1) ^ d`. -/
theorem allCubes_length_le (n d : Nat) : (allCubes n d).length ≤ (2 * n + 1) ^ d := by
  dsimp only [allCubes]
  rw [flatMap_length_sum]
  have h1 : ((List.range (d + 1)).map fun k => (allCubesExact n k).length).sum ≤
      ((List.range (d + 1)).map fun k => (2 * n) ^ k).sum :=
    sum_map_le_sum_map _ _ _ fun k _ => allCubesExact_length_le n k
  exact Nat.le_trans h1 (sum_geom_le_pow_succ (2 * n) d)

/-- Every `c ∈ allCubes n d` has width at most `d`. -/
theorem allCubes_width_le {n d : Nat} {c : Cube n} (hc : c ∈ allCubes n d) : c.width ≤ d := by
  dsimp only [allCubes] at hc
  obtain ⟨k, hk, hc'⟩ := List.mem_flatMap.mp hc
  have hk_lt := List.mem_range.mp hk
  rw [allCubesExact_width k hc']
  omega

private theorem list_all_congr_assign {n : Nat} (z : Assignment n) :
    ∀ (fs : List (Fin n)) (a₁ a₂ : Fin n → Bool),
      (∀ u ∈ fs, a₁ u = a₂ u) →
      (fs.all fun v => z v == a₁ v) = (fs.all fun v => z v == a₂ v)
  | [], _, _, _ => rfl
  | v :: vs, a₁, a₂, h => by
      simp only [List.all_cons, h v List.mem_cons_self]
      congr 1
      exact list_all_congr_assign z vs a₁ a₂ fun u hu => h u (List.mem_cons_of_mem v hu)

/-- Completeness of `allCubes n d`: every `c : Cube n` of width `≤ d` has an extensionally
equivalent representative `c' ∈ allCubes n d`. -/
theorem exists_mem_allCubes_equiv {n d : Nat} (c : Cube n) (hw : c.width ≤ d) :
    ∃ c' ∈ allCubes n d, ∀ z : Assignment n, c'.mem z = c.mem z := by
  obtain ⟨c', hc'mem, hc'fix, hc'ag⟩ :=
    exists_cube_in_allCubesExact c.width c.fixed c.fixed_nodup rfl c.assign
  refine ⟨c', ?_, fun z => ?_⟩
  · dsimp only [allCubes]
    exact List.mem_flatMap.mpr ⟨c.width, List.mem_range.mpr (by omega), hc'mem⟩
  · dsimp only [Cube.mem]
    rw [hc'fix]
    exact list_all_congr_assign z c.fixed c'.assign c.assign hc'ag

/-- Weighted conjunction term `(weight, cube)` in a conical junta over `F`. -/
structure ConicalTerm (n : Nat) (F : Type) where
  -- Nonnegative scalar weight of this conjunction.
  weight : F
  -- Conjunction cube indicator.
  cube : Cube n

/-- A **nonnegative / conical junta** over `{0, 1}^n` with coefficients in `F`:
a finite nonnegative linear combination `∑ w_C · 𝟙_C` (`w_C ≥ 0`). -/
structure ConicalJunta (n : Nat) (F : Type) [Zero F] [LE F] where
  -- List of weighted conjunction terms.
  terms : List (ConicalTerm n F)
  -- Proof that every term carries a nonnegative weight.
  nonneg : ∀ t ∈ terms, 0 ≤ t.weight

/-- Maximum conjunction width (`conicalDeg` upper bound) of a `ConicalJunta n F`. -/
def ConicalJunta.width {n : Nat} {F : Type} [Zero F] [LE F] (J : ConicalJunta n F) : Nat :=
  J.terms.foldl (fun acc t => max acc t.cube.width) 0

private theorem foldl_max_ge_core {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
    ∀ x ∈ l, f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
      simp only [List.foldl_cons]
      have h := ih (max init (f x))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h.1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) h.1
      · exact h.2 y hmem

/-- Every term in `J : ConicalJunta n F` has cube width at most `J.width`. -/
theorem ConicalJunta.term_width_le {n : Nat} {F : Type} [Zero F] [LE F] (J : ConicalJunta n F)
    {t : ConicalTerm n F} (ht : t ∈ J.terms) : t.cube.width ≤ J.width :=
  (foldl_max_ge_core J.terms (fun x => x.cube.width) 0).2 t ht

/-- Bound `J.width ≤ d` holds whenever every term has `t.cube.width ≤ d`. -/
theorem ConicalJunta.width_le_of_all {n : Nat} {F : Type} [Zero F] [LE F]
    (J : ConicalJunta n F) (d : Nat) (h : ∀ t ∈ J.terms, t.cube.width ≤ d) : J.width ≤ d := by
  have hgen : ∀ (ts : List (ConicalTerm n F)) (init : Nat),
      init ≤ d → (∀ t ∈ ts, t.cube.width ≤ d) →
      ts.foldl (fun acc t => max acc t.cube.width) init ≤ d := by
    intro ts
    induction ts with
    | nil => intro init hi _; exact hi
    | cons t ts ih =>
        intro init hi hts
        simp only [List.foldl_cons]
        exact ih (max init t.cube.width) (max_le hi (hts t List.mem_cons_self))
          fun s hs => hts s (List.mem_cons_of_mem t hs)
  exact hgen J.terms 0 (Nat.zero_le d) h

/-- Evaluate a `ConicalJunta n F` at Boolean assignment `z : Assignment n`. -/
def ConicalJunta.eval {n : Nat} {F : Type} [Semiring F] [LE F]
    (J : ConicalJunta n F) (z : Assignment n) : F :=
  listSum J.terms fun t => t.weight * t.cube.ind F z

/-- Every `ConicalJunta n F` evaluates nonnegatively everywhere. -/
theorem ConicalJunta.eval_nonneg {n : Nat} {F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] (J : ConicalJunta n F) (z : Assignment n) :
    0 ≤ J.eval z := by
  apply listSum_nonneg
  intro t ht
  have hw := J.nonneg t ht
  have hind : (0 : F) ≤ t.cube.ind F z := by
    dsimp only [Cube.ind]
    split <;> [exact zero_le_one; exact le_rfl]
  exact mul_nonneg hw hind

/-- Indicator `0/1` representation of a Boolean function `f : Assignment n → Bool` in `F`. -/
def boolInd {n : Nat} (F : Type) [Zero F] [One F] (f : Assignment n → Bool)
    (z : Assignment n) : F :=
  if f z then 1 else 0

/-- Exact realization predicate: `J` computes `h : Assignment n → F` everywhere. -/
def ConicalJunta.Computes {n : Nat} {F : Type} [Semiring F] [LE F]
    (J : ConicalJunta n F) (h : Assignment n → F) : Prop :=
  ∀ z : Assignment n, J.eval z = h z

/-- Pointwise `ε`-approximate realization predicate for a Boolean function `f`. -/
def ConicalJunta.ApproxComputes {n : Nat} {F : Type} [Ring F] [LinearOrder F]
    (J : ConicalJunta n F) (f : Assignment n → Bool) (ε : F) : Prop :=
  ∀ z : Assignment n, |J.eval z - boolInd F f z| ≤ ε

/-- Zero-on-zeros `ε`-approximate realization: `J` vanishes identically on `f⁻¹(false)` and
stays within `1 ± ε` on `f⁻¹(true)`. -/
def ConicalJunta.ZeroOnZerosApprox {n : Nat} {F : Type} [Ring F] [LinearOrder F]
    (J : ConicalJunta n F) (f : Assignment n → Bool) (ε : F) : Prop :=
  (∀ z : Assignment n, f z = false → J.eval z = 0) ∧
  (∀ z : Assignment n, f z = true → 1 - ε ≤ J.eval z ∧ J.eval z ≤ 1 + ε)

/-- Function `h : Assignment n → F` has **exact conical junta degree at most `d`**
(`deg_+(h) ≤ d`). -/
def HasConicalDeg {n : Nat} {F : Type} [Semiring F] [LE F]
    (h : Assignment n → F) (d : Nat) : Prop :=
  ∃ J : ConicalJunta n F, J.width ≤ d ∧ J.Computes h

/-- Boolean function `f` has `ε`-approximate conical junta degree at most `d`. -/
def HasApproxConicalDeg {n : Nat} {F : Type} [Ring F] [LinearOrder F]
    (f : Assignment n → Bool) (ε : F) (d : Nat) : Prop :=
  ∃ J : ConicalJunta n F, J.width ≤ d ∧ J.ApproxComputes f ε

/-- Boolean function `f` has zero-on-zeros `ε`-approximate conical junta degree at most `d`. -/
def HasZeroOnZerosApproxConicalDeg {n : Nat} {F : Type} [Ring F] [LinearOrder F]
    (f : Assignment n → Bool) (ε : F) (d : Nat) : Prop :=
  ∃ J : ConicalJunta n F, J.width ≤ d ∧ J.ZeroOnZerosApprox f ε

/-- Zero-on-zeros `ε`-approximation immediately implies two-sided `ε`-approximation. -/
theorem ConicalJunta.ZeroOnZerosApprox.toApprox {n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {J : ConicalJunta n F} {f : Assignment n → Bool} {ε : F}
    (hε : 0 ≤ ε) (hz : J.ZeroOnZerosApprox f ε) : J.ApproxComputes f ε := by
  intro z
  cases hf : f z with
  | false =>
      rw [hz.1 z hf]
      simp [boolInd, hf, hε]
  | true =>
      obtain ⟨hlo, hhi⟩ := hz.2 z hf
      simp only [boolInd, hf, ↓reduceIte]
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Every `SubcubePartition f` of codimension `≤ d` compiles to an exact `ConicalJunta n F`
of width `≤ d` computing `boolInd F f` (`conicalDeg(f) ≤ UC(f)`). -/
def subcubePartition_to_conicalJunta {n : Nat} (F : Type) [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] {f : Assignment n → Bool} (P : SubcubePartition f) :
    ConicalJunta n F where
  terms := (P.cubes.filter fun c => c.val).map fun c => ⟨1, Cube.ofSubcube c⟩
  nonneg t ht := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    exact zero_le_one

private theorem mem_subcubes_unique_of_filter_len {n : Nat} (l : List (Subcube n Bool))
    (z : Assignment n) (hlen : (l.filter fun c => c.mem z).length = 1)
    {c₀ c : Subcube n Bool} (hc₀ : c₀ ∈ l) (hc₀z : c₀.mem z = true)
    (hc : c ∈ l) (hcz : c.mem z = true) : c = c₀ := by
  induction l with
  | nil => cases hc₀
  | cons a as ih =>
      simp only [List.filter_cons] at hlen
      cases haz : a.mem z with
      | false =>
          simp only [haz, Bool.false_eq_true, ↓reduceIte] at hlen
          rcases List.mem_cons.mp hc₀ with rfl | hc₀'
          · rw [haz] at hc₀z; cases hc₀z
          · rcases List.mem_cons.mp hc with rfl | hc'
            · rw [haz] at hcz; cases hcz
            · exact ih hlen hc₀' hc'
      | true =>
          simp only [haz, ↓reduceIte, List.length_cons] at hlen
          have hnil : as.filter (fun c => c.mem z) = [] :=
            List.eq_nil_of_length_eq_zero (by omega)
          have hin_a : ∀ d ∈ as, d.mem z = true → False := fun d hd hdz => by
            have hm : d ∈ as.filter (fun c => c.mem z) := List.mem_filter.mpr ⟨hd, hdz⟩
            rw [hnil] at hm
            cases hm
          rcases List.mem_cons.mp hc₀ with rfl | hc₀'
          · rcases List.mem_cons.mp hc with rfl | hc'
            · rfl
            · exact False.elim (hin_a c hc' hcz)
          · exact False.elim (hin_a c₀ hc₀' hc₀z)

private theorem listSum_filter_subcube_one {n : Nat} {F : Type} [CommSemiring F]
    (l : List (Subcube n Bool)) (z : Assignment n)
    (hlen : (l.filter fun c => c.mem z).length = 1)
    {c₀ : Subcube n Bool} (hc₀ : c₀ ∈ l) (hc₀z : c₀.mem z = true) (hc₀val : c₀.val = true) :
    listSum (l.filter fun c => c.val) (fun c => if c.mem z then (1 : F) else 0) = 1 := by
  induction l with
  | nil => cases hc₀
  | cons a as ih =>
      simp only [List.filter_cons] at hlen ⊢
      cases haval : a.val with
      | false =>
          simp only [haval, Bool.false_eq_true, ↓reduceIte]
          cases haz : a.mem z with
          | false =>
              simp only [haz, Bool.false_eq_true, ↓reduceIte] at hlen
              rcases List.mem_cons.mp hc₀ with rfl | hc₀'
              · rw [haval] at hc₀val; cases hc₀val
              · exact ih hlen hc₀'
          | true =>
              simp only [haz, ↓reduceIte, List.length_cons] at hlen
              have hnil : as.filter (fun c => c.mem z) = [] :=
                List.eq_nil_of_length_eq_zero (by omega)
              rcases List.mem_cons.mp hc₀ with rfl | hc₀'
              · rw [haval] at hc₀val; cases hc₀val
              · exfalso
                have hm : c₀ ∈ as.filter (fun c => c.mem z) := List.mem_filter.mpr ⟨hc₀', hc₀z⟩
                rw [hnil] at hm; cases hm
      | true =>
          simp only [haval, ↓reduceIte, listSum_cons]
          cases haz : a.mem z with
          | false =>
              simp only [haz, Bool.false_eq_true, ↓reduceIte, zero_add] at hlen ⊢
              rcases List.mem_cons.mp hc₀ with rfl | hc₀'
              · rw [haz] at hc₀z; cases hc₀z
              · exact ih hlen hc₀'
          | true =>
              simp only [haz, ↓reduceIte, List.length_cons] at hlen ⊢
              have hnil : as.filter (fun c => c.mem z) = [] :=
                List.eq_nil_of_length_eq_zero (by omega)
              have hrest0 : listSum (as.filter fun c => c.val)
                  (fun c => if c.mem z then (1 : F) else 0) = 0 := by
                apply listSum_eq_zero
                intro c hc
                have hcm := (List.mem_filter.mp hc).1
                have hcf : c.mem z = false := by
                  by_contra hnt
                  have hm : c ∈ as.filter (fun c => c.mem z) :=
                    List.mem_filter.mpr ⟨hcm, Bool.eq_true_of_not_eq_false hnt⟩
                  rw [hnil] at hm; cases hm
                simp [hcf]
              rw [hrest0, add_zero]

/-- Correctness and width bound of `subcubePartition_to_conicalJunta`. -/
theorem subcubePartition_to_conicalJunta_spec {n : Nat} (F : Type) [CommSemiring F]
    [PartialOrder F] [IsOrderedRing F] {f : Assignment n → Bool}
    (P : SubcubePartition f) {d : Nat} (hd : ∀ c ∈ P.cubes, c.fixed.length ≤ d) :
    (subcubePartition_to_conicalJunta F P).width ≤ d ∧
    (subcubePartition_to_conicalJunta F P).Computes (boolInd F f) := by
  refine ⟨?_, ?_⟩
  · apply ConicalJunta.width_le_of_all
    intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    exact hd c (List.mem_filter.mp hc).1
  · intro z
    dsimp only [ConicalJunta.eval, subcubePartition_to_conicalJunta, boolInd]
    rw [listSum_map]
    have huniq := P.unique z
    have hne : P.cubes.filter (fun c => c.mem z) ≠ [] :=
      List.ne_nil_of_length_pos (by omega)
    obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨hc₀_mem, hc₀_z⟩ := List.mem_filter.mp hc₀
    have hf_eq : f z = c₀.val := P.monochromatic c₀ hc₀_mem z hc₀_z
    rw [hf_eq]
    cases hc₀_val : c₀.val with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply listSum_eq_zero
        intro c hc
        have hctrue := (List.mem_filter.mp hc).2
        have hcm : (Cube.ofSubcube c).mem z = false := by
          cases hmz : (Cube.ofSubcube c).mem z with
          | false => rfl
          | true =>
              have hceq := mem_subcubes_unique_of_filter_len P.cubes z huniq hc₀_mem hc₀_z
                (List.mem_filter.mp hc).1 hmz
              subst hceq
              rw [hc₀_val] at hctrue
              cases hctrue
        simp [Cube.ind, hcm]
    | true =>
        simp only [↓reduceIte]
        have hsub : ∀ c ∈ P.cubes.filter fun c => c.val,
            1 * (Cube.ofSubcube c).ind F z = if c.mem z then 1 else 0 := fun c _ => by
          simp only [one_mul, Cube.ind, Cube.ofSubcube_mem]
          by_cases hm : c.mem z = true <;> simp [hm]
        rw [listSum_congr hsub]
        exact listSum_filter_subcube_one P.cubes z huniq hc₀_mem hc₀_z hc₀_val

private def dtTermsAux {n : Nat} (F : Type) [One F] :
    QueryDT n Bool → (fixed : List (Fin n)) → fixed.Nodup → (Fin n → Bool) →
      List (ConicalTerm n F)
  | .leaf false, _, _, _ => []
  | .leaf true, fixed, hnd, assign => [⟨1, ⟨fixed, hnd, assign⟩⟩]
  | .branch v k, fixed, hnd, assign =>
      if hv : v ∈ fixed then
        dtTermsAux F (k (assign v)) fixed hnd assign
      else
        dtTermsAux F (k false) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
          (fun w => if w = v then false else assign w) ++
        dtTermsAux F (k true) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
          (fun w => if w = v then true else assign w)

private theorem dtTermsAux_width_le {n : Nat} (F : Type) [One F] :
    ∀ (t : QueryDT n Bool) (fixed : List (Fin n)) (hnd : fixed.Nodup)
      (assign : Fin n → Bool) {ct : ConicalTerm n F},
      ct ∈ dtTermsAux F t fixed hnd assign → ct.cube.width ≤ fixed.length + dtDepth t
  | .leaf false, _, _, _, _, h => False.elim (List.not_mem_nil h)
  | .leaf true, fixed, hnd, _, _, h => by
      rcases List.mem_singleton.mp h with rfl
      simp [Cube.width, dtDepth]
  | .branch v k, fixed, hnd, assign, ct, h => by
      dsimp only [dtTermsAux] at h
      by_cases hv : v ∈ fixed
      · simp only [hv, ↓reduceDIte] at h
        have ih := dtTermsAux_width_le F (k (assign v)) fixed hnd assign h
        dsimp only [dtDepth]
        cases hav : assign v <;> rw [hav] at ih <;> omega
      · simp only [hv, ↓reduceDIte] at h
        dsimp only [dtDepth]
        rcases List.mem_append.mp h with hL | hR
        · have ih := dtTermsAux_width_le F (k false) (v :: fixed)
            (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hL
          simp only [List.length_cons] at ih
          have := Nat.le_max_left (dtDepth (k false)) (dtDepth (k true))
          omega
        · have ih := dtTermsAux_width_le F (k true) (v :: fixed)
            (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hR
          simp only [List.length_cons] at ih
          have := Nat.le_max_right (dtDepth (k false)) (dtDepth (k true))
          omega

private theorem dtTermsAux_weights_one {n : Nat} (F : Type) [One F] :
    ∀ (t : QueryDT n Bool) (fixed : List (Fin n)) (hnd : fixed.Nodup)
      (assign : Fin n → Bool) {ct : ConicalTerm n F},
      ct ∈ dtTermsAux F t fixed hnd assign → ct.weight = 1
  | .leaf false, _, _, _, _, h => False.elim (List.not_mem_nil h)
  | .leaf true, _, _, _, _, h => by
      rcases List.mem_singleton.mp h with rfl; rfl
  | .branch v k, fixed, hnd, assign, ct, h => by
      dsimp only [dtTermsAux] at h
      by_cases hv : v ∈ fixed
      · simp only [hv, ↓reduceDIte] at h
        exact dtTermsAux_weights_one F (k (assign v)) fixed hnd assign h
      · simp only [hv, ↓reduceDIte] at h
        rcases List.mem_append.mp h with hL | hR
        · exact dtTermsAux_weights_one F (k false) _ _ _ hL
        · exact dtTermsAux_weights_one F (k true) _ _ _ hR

private theorem dtTermsAux_extends {n : Nat} (F : Type) [One F] :
    ∀ (t : QueryDT n Bool) (fixed : List (Fin n)) (hnd : fixed.Nodup)
      (assign : Fin n → Bool) {ct : ConicalTerm n F},
      ct ∈ dtTermsAux F t fixed hnd assign →
      ∀ u ∈ fixed, u ∈ ct.cube.fixed ∧ ct.cube.assign u = assign u
  | .leaf false, _, _, _, _, h => False.elim (List.not_mem_nil h)
  | .leaf true, fixed, hnd, assign, ct, h => by
      rcases List.mem_singleton.mp h with rfl
      intro u hu
      exact ⟨hu, rfl⟩
  | .branch v k, fixed, hnd, assign, ct, h => by
      dsimp only [dtTermsAux] at h
      by_cases hv : v ∈ fixed
      · simp only [hv, ↓reduceDIte] at h
        exact dtTermsAux_extends F (k (assign v)) fixed hnd assign h
      · simp only [hv, ↓reduceDIte] at h
        rcases List.mem_append.mp h with hL | hR
        · intro u hu
          have huv : u ≠ v := fun heq => hv (heq ▸ hu)
          have ih := dtTermsAux_extends F (k false) (v :: fixed)
            (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hL u (List.mem_cons_of_mem v hu)
          simpa [huv] using ih
        · intro u hu
          have huv : u ≠ v := fun heq => hv (heq ▸ hu)
          have ih := dtTermsAux_extends F (k true) (v :: fixed)
            (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hR u (List.mem_cons_of_mem v hu)
          simpa [huv] using ih

private theorem dtTermsAux_eval {n : Nat} (F : Type) [CommSemiring F] :
    ∀ (t : QueryDT n Bool) (fixed : List (Fin n)) (hnd : fixed.Nodup)
      (assign z : Assignment n),
      (∀ u ∈ fixed, z u = assign u) →
      listSum (dtTermsAux F t fixed hnd assign) (fun ct => ct.weight * ct.cube.ind F z) =
        if t.eval z then 1 else 0
  | .leaf b, fixed, hnd, assign, z, hag => by
      cases b
      · simp [dtTermsAux, QueryTFNP.QueryDT.eval]
      · dsimp only [dtTermsAux, QueryTFNP.QueryDT.eval]
        have hmem : (⟨fixed, hnd, assign⟩ : Cube n).mem z = true :=
          List.all_eq_true.mpr fun u hu => beq_iff_eq.mpr (hag u hu)
        simp [Cube.ind, hmem]
  | .branch v k, fixed, hnd, assign, z, hag => by
      by_cases hv : v ∈ fixed
      · simp only [dtTermsAux, hv, ↓reduceDIte]
        have heq := dtTermsAux_eval F (k (assign v)) fixed hnd assign z hag
        have hz : z v = assign v := hag v hv
        change _ = if (k (z v)).eval z then 1 else 0
        rw [heq, hz]
      · simp only [dtTermsAux, hv, ↓reduceDIte, listSum_append]
        change _ = if (k (z v)).eval z then 1 else 0
        cases hzv : z v with
        | false =>
            have hL := dtTermsAux_eval F (k false) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
              (fun w => if w = v then false else assign w) z fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hus
                · simpa using hzv
                · have huv : u ≠ v := fun h => hv (h ▸ hus)
                  simp only [huv, ↓reduceIte]; exact hag u hus
            have hR0 : listSum (dtTermsAux F (k true) (v :: fixed)
                (List.nodup_cons.mpr ⟨hv, hnd⟩)
                (fun w => if w = v then true else assign w))
                (fun ct => ct.weight * ct.cube.ind F z) = 0 := by
              apply listSum_eq_zero
              intro ct hct
              obtain ⟨hv_mem, hv_eq⟩ := dtTermsAux_extends F (k true) (v :: fixed)
                (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hct v List.mem_cons_self
              have hnot : ct.cube.mem z = false := by
                by_contra hnt
                have hall := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hnt) v hv_mem
                have hzv_eq := eq_of_beq hall
                simp only [↓reduceIte] at hv_eq
                rw [hzv, hv_eq] at hzv_eq
                cases hzv_eq
              simp [Cube.ind, hnot]
            rw [hL, hR0, add_zero]
        | true =>
            have hR := dtTermsAux_eval F (k true) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
              (fun w => if w = v then true else assign w) z fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hus
                · simpa using hzv
                · have huv : u ≠ v := fun h => hv (h ▸ hus)
                  simp only [huv, ↓reduceIte]; exact hag u hus
            have hL0 : listSum (dtTermsAux F (k false) (v :: fixed)
                (List.nodup_cons.mpr ⟨hv, hnd⟩)
                (fun w => if w = v then false else assign w))
                (fun ct => ct.weight * ct.cube.ind F z) = 0 := by
              apply listSum_eq_zero
              intro ct hct
              obtain ⟨hv_mem, hv_eq⟩ := dtTermsAux_extends F (k false) (v :: fixed)
                (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hct v List.mem_cons_self
              have hnot : ct.cube.mem z = false := by
                by_contra hnt
                have hall := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hnt) v hv_mem
                have hzv_eq := eq_of_beq hall
                simp only [↓reduceIte] at hv_eq
                rw [hzv, hv_eq] at hzv_eq
                cases hzv_eq
              simp [Cube.ind, hnot]
            rw [hL0, hR, zero_add]

/-- Compile any deterministic decision tree `t : QueryDT n Bool` into an exact `ConicalJunta n F`
of width at most `dtDepth t`. -/
def queryDT_to_conicalJunta {n : Nat} (F : Type) [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] (t : QueryDT n Bool) : ConicalJunta n F where
  terms := dtTermsAux F t [] List.nodup_nil (fun _ => false)
  nonneg ct hct := by
    rw [dtTermsAux_weights_one F t [] List.nodup_nil _ hct]
    exact zero_le_one

/-- Correctness and width bound `conicalDeg(f) ≤ D^{dt}(f)` via `queryDT_to_conicalJunta`. -/
theorem queryDT_to_conicalJunta_spec {n : Nat} (F : Type) [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] (t : QueryDT n Bool) {f : Assignment n → Bool} (hcomp : dtComputeFn t f) :
    (queryDT_to_conicalJunta F t).width ≤ dtDepth t ∧
    (queryDT_to_conicalJunta F t).Computes (boolInd F f) := by
  refine ⟨?_, fun z => ?_⟩
  · apply ConicalJunta.width_le_of_all
    intro ct hct
    have hw := dtTermsAux_width_le F t [] List.nodup_nil _ hct
    simpa using hw
  · dsimp only [ConicalJunta.eval, queryDT_to_conicalJunta, boolInd]
    rw [dtTermsAux_eval F t [] List.nodup_nil _ z (fun _ h => False.elim (List.not_mem_nil h))]
    rw [hcomp z]

/-- Decision-tree depth upper bounds conical junta degree:
`HasDTDepth f d → HasConicalDeg (boolInd F f) d`. -/
theorem hasDTDepth_implies_hasConicalDeg {n d : Nat} (F : Type) [CommSemiring F]
    [PartialOrder F] [IsOrderedRing F] {f : Assignment n → Bool} (hdt : HasDTDepth f d) :
    HasConicalDeg (boolInd F f) d := by
  obtain ⟨t, hdep, hcomp⟩ := hdt
  obtain ⟨hw, hEval⟩ := queryDT_to_conicalJunta_spec F t hcomp
  exact ⟨queryDT_to_conicalJunta F t, Nat.le_trans hw hdep, hEval⟩

/-- Every nonnegative function `h : Assignment n → F` has conical junta degree at most `n`. -/
theorem hasConicalDeg_n {n : Nat} {F : Type} [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
    (h : Assignment n → F) (hnn : ∀ z : Assignment n, 0 ≤ h z) :
    HasConicalDeg h n := by
  let pointCube : Assignment n → Cube n := fun a =>
    ⟨List.finRange n, List.nodup_finRange n, a⟩
  let J : ConicalJunta n F :=
    { terms := (allAssignments n).map fun a => ⟨h a, pointCube a⟩
      nonneg := fun t ht => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
        exact hnn a }
  refine ⟨J, ConicalJunta.width_le_of_all J n fun t ht => ?_, fun z => ?_⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    simp [Cube.width, pointCube]
  · dsimp only [ConicalJunta.eval, J]
    rw [listSum_map]
    have haz : ∀ a ∈ allAssignments n, a ≠ z →
        h a * (pointCube a).ind F z = 0 := fun a _ hne => by
      have hm : (pointCube a).mem z = false := by
        by_contra hnt
        have hall := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hnt)
        exact hne (funext fun i => (eq_of_beq (hall i (List.mem_finRange i))).symm)
      simp [Cube.ind, hm]
    rw [listSum_single_nodup (allAssignments_nodup_cube n) (mem_allAssignments_cube z) haz]
    have hmem : (pointCube z).mem z = true :=
      List.all_eq_true.mpr fun i _ => beq_self_eq_true (z i)
    simp [Cube.ind, hmem]

private def matchCubeBool (n : Nat) (c₁ c₂ : Cube n) : Bool :=
  (allAssignments n).all fun z => c₂.mem z == c₁.mem z

/-- Coalesce any `J : ConicalJunta n F` with `J.width ≤ d` into an equivalent conical junta whose
terms are indexed by `allCubes n d` (hence at most `(2 * n + 1) ^ d` terms). -/
def coalesceConicalJunta {n d : Nat} {F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] (J : ConicalJunta n F) : ConicalJunta n F where
  terms := (List.finRange (allCubes n d).length).map fun i =>
    { weight := listSum J.terms fun t =>
        if (allCubes n d).findIdx (matchCubeBool n t.cube) == i.val then t.weight else 0
      cube := listAt (allCubes n d) i }
  nonneg := fun t ht => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    apply listSum_nonneg
    intro s hs
    split <;> [exact J.nonneg s hs; exact le_rfl]

private theorem findIdx_lt_of_exists {α : Type} (l : List α) (p : α → Bool)
    (hex : ∃ a ∈ l, p a = true) : l.findIdx p < l.length := by
  induction l with
  | nil => obtain ⟨_, h, _⟩ := hex; cases h
  | cons x xs ih =>
      simp only [List.findIdx_cons, List.length_cons]
      cases hpx : p x with
      | true => simp
      | false =>
          obtain ⟨a, ha, hpa⟩ := hex
          rcases List.mem_cons.mp ha with rfl | hxs
          · rw [hpa] at hpx; cases hpx
          · have hlt := ih ⟨a, hxs, hpa⟩
            simp [Nat.succ_lt_succ hlt]

private theorem findIdx_getElem_true {α : Type} (l : List α) (p : α → Bool)
    (h : l.findIdx p < l.length) : p (l[l.findIdx p]'h) = true := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
      by_cases hpx : p x = true
      · simp [List.findIdx_cons, hpx]
      · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
        have h' : xs.findIdx p < xs.length := by
          simp only [List.findIdx_cons, List.length_cons, hpxf] at h
          simpa using h
        have ih' := ih h'
        simpa [List.findIdx_cons, hpxf] using ih'

/-- Specification of `coalesceConicalJunta`: preserves evaluation identically when `J.width ≤ d`,
bounds term count by `(2 * n + 1) ^ d`, and ensures every cube lies in `allCubes n d`. -/
theorem coalesceConicalJunta_spec {n d : Nat} {F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] (J : ConicalJunta n F) (hw : J.width ≤ d) :
    (coalesceConicalJunta (d := d) J).terms.length ≤ (2 * n + 1) ^ d ∧
    (coalesceConicalJunta (d := d) J).width ≤ d ∧
    (∀ ct ∈ (coalesceConicalJunta (d := d) J).terms, ct.cube ∈ allCubes n d) ∧
    (∀ z : Assignment n, (coalesceConicalJunta (d := d) J).eval z = J.eval z) := by
  refine ⟨?_, ?_, ?_, fun z => ?_⟩
  · dsimp only [coalesceConicalJunta]
    rw [List.length_map, List.length_finRange]
    exact allCubes_length_le n d
  · apply ConicalJunta.width_le_of_all
    intro ct hct
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hct
    exact allCubes_width_le (List.getElem_mem i.isLt)
  · intro ct hct
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hct
    exact List.getElem_mem i.isLt
  · dsimp only [ConicalJunta.eval, coalesceConicalJunta]
    rw [listSum_map]
    have hmul : ∀ i ∈ List.finRange (allCubes n d).length,
        (listSum J.terms fun t =>
          if (allCubes n d).findIdx (matchCubeBool n t.cube) == i.val then t.weight else 0) *
          (listAt (allCubes n d) i).ind F z =
        listSum J.terms fun t =>
          (if (allCubes n d).findIdx (matchCubeBool n t.cube) == i.val then t.weight else 0) *
            (listAt (allCubes n d) i).ind F z := fun i _ =>
      (listSum_mul_right J.terms _ _).symm
    rw [listSum_congr hmul, listSum_swap]
    apply listSum_congr
    intro t ht
    have htw : t.cube.width ≤ d := Nat.le_trans (J.term_width_le ht) hw
    obtain ⟨c', hc'mem, hc'ag⟩ := exists_mem_allCubes_equiv t.cube htw
    have hex : ∃ a ∈ allCubes n d, matchCubeBool n t.cube a = true :=
      ⟨c', hc'mem, List.all_eq_true.mpr fun w _ => beq_iff_eq.mpr (hc'ag w)⟩
    have hlt := findIdx_lt_of_exists (allCubes n d) (matchCubeBool n t.cube) hex
    have htrue := findIdx_getElem_true (allCubes n d) (matchCubeBool n t.cube) hlt
    let idx : Fin (allCubes n d).length := ⟨(allCubes n d).findIdx (matchCubeBool n t.cube), hlt⟩
    have hz : ∀ j ∈ List.finRange (allCubes n d).length, j ≠ idx →
        (if (allCubes n d).findIdx (matchCubeBool n t.cube) == j.val then t.weight else 0) *
          (listAt (allCubes n d) j).ind F z = 0 := fun j _ hne => by
      have hne_val : (allCubes n d).findIdx (matchCubeBool n t.cube) ≠ j.val :=
        fun h => hne (Fin.ext h.symm)
      simp [beq_false_of_ne hne_val]
    rw [listSum_single_nodup (List.nodup_finRange _) (List.mem_finRange idx) hz]
    simp only [idx, beq_self_eq_true, ↓reduceIte]
    have hmem_eq : (listAt (allCubes n d) idx).mem z = t.cube.mem z := by
      have h1 := eq_of_beq (List.all_eq_true.mp htrue z (mem_allAssignments_cube z))
      exact h1
    change t.weight * Cube.ind F (listAt (allCubes n d) idx) z = t.weight * Cube.ind F t.cube z
    simp only [Cube.ind]
    by_cases hm : t.cube.mem z = true <;> simp [hmem_eq, hm]

/-! ## Section 2: Finite-Dimensional Farkas Duality & Dual Witness Characterization -/

/-- Dot product of two vectors `u, v : Fin N → F`. -/
def vecDot {N : Nat} {F : Type} [AddCommMonoid F] [Mul F] (u v : Fin N → F) : F :=
  ∑ i : Fin N, u i * v i

/-- `vecDot` splits on `Fin (N + 1)` via `Fin.cons` and `Fin.tail`. -/
theorem vecDot_cons {N : Nat} {F : Type} [CommSemiring F] (u : Fin (N + 1) → F)
    (a : F) (v : Fin N → F) :
    vecDot u (Fin.cons a v) = u 0 * a + vecDot (Fin.tail u) v := by
  dsimp only [vecDot]
  rw [Fin.sum_univ_succ]
  rfl

/-- `vecDot` is linear in the first argument: `vecDot (a + b) v = vecDot a v + vecDot b v`. -/
theorem vecDot_add_left {N : Nat} {F : Type} [CommSemiring F] (a b v : Fin N → F) :
    vecDot (a + b) v = vecDot a v + vecDot b v := by
  dsimp only [vecDot]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `vecDot` scales linearly in the first argument. -/
theorem vecDot_smul_left {N : Nat} {F : Type} [CommSemiring F] (c : F) (a v : Fin N → F) :
    vecDot (c • a) v = c * vecDot a v := by
  dsimp only [vecDot]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- `vecDot` vanishes when the first argument is `0`. -/
@[simp] theorem vecDot_zero_left {N : Nat} {F : Type} [CommSemiring F] (v : Fin N → F) :
    vecDot (0 : Fin N → F) v = 0 := by
  simp [vecDot]

/-- Nonnegative conic hull `InCone F L v`: `v` is a finite nonnegative linear combination of
elements in `L`. -/
inductive InCone (F : Type) {V : Type} [AddCommMonoid V] [SMul F V] [Zero F] [LE F]
    (L : List V) : V → Prop where
  | zero : InCone F L 0
  | add {x y : V} : InCone F L x → InCone F L y → InCone F L (x + y)
  | smul_mem {c : F} {w : V} : 0 ≤ c → w ∈ L → InCone F L (c • w)

/-- Scaling preserves membership in `InCone`. -/
theorem InCone.smul {F V : Type} [Semiring F] [PartialOrder F] [IsOrderedRing F]
    [AddCommMonoid V] [Module F V] {L : List V} {c : F} (hc : 0 ≤ c) {v : V}
    (hv : InCone F L v) : InCone F L (c • v) := by
  induction hv with
  | zero => simpa using InCone.zero
  | add _ _ ihx ihy => rw [smul_add]; exact InCone.add ihx ihy
  | smul_mem hc' hw =>
      rw [smul_smul]
      exact InCone.smul_mem (mul_nonneg hc hc') hw

/-- Monotonicity of `InCone` under list inclusion. -/
theorem InCone.mono {F V : Type} [AddCommMonoid V] [SMul F V] [Zero F] [LE F]
    {L₁ L₂ : List V} (hsub : ∀ w ∈ L₁, w ∈ L₂) {v : V} (hv : InCone F L₁ v) :
    InCone F L₂ v := by
  induction hv with
  | zero => exact InCone.zero
  | add _ _ ihx ihy => exact InCone.add ihx ihy
  | smul_mem hc hw => exact InCone.smul_mem hc (hsub _ hw)

/-- `vecDot` nonpositivity on `InCone`: if `∀ w ∈ L, vecDot w ψ ≤ 0`, then `vecDot v ψ ≤ 0`
for every `v ∈ InCone F L`. -/
theorem vecDot_le_zero_of_inCone {N : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {L : List (Fin N → F)} {ψ : Fin N → F}
    (hL : ∀ w ∈ L, vecDot w ψ ≤ 0) {v : Fin N → F} (hv : InCone F L v) :
    vecDot v ψ ≤ 0 := by
  induction hv with
  | zero => simp
  | add _ _ ihx ihy => rw [vecDot_add_left]; exact add_nonpos ihx ihy
  | smul_mem hc hw =>
      rw [vecDot_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos hc (hL _ hw)

/-- Every `listSum` of nonnegatively weighted elements of `L` lies in `InCone F L`. -/
theorem listSum_inCone {F V α : Type} [AddCommMonoid V] [SMul F V] [Zero F] [LE F]
    (L : List V) (l : List α) (w : α → F) (g : α → V)
    (hw : ∀ a ∈ l, 0 ≤ w a) (hg : ∀ a ∈ l, g a ∈ L) :
    InCone F L (listSum l fun a => w a • g a) := by
  induction l with
  | nil => exact InCone.zero
  | cons a as ih =>
      simp only [listSum_cons]
      exact InCone.add
        (InCone.smul_mem (hw a List.mem_cons_self) (hg a List.mem_cons_self))
        (ih (fun x hx => hw x (List.mem_cons_of_mem a hx))
          (fun x hx => hg x (List.mem_cons_of_mem a hx)))

/-- Every `v ∈ InCone F L` can be written as `listSum` of nonnegative weights over `Fin L.length`. -/
theorem inCone_iff_exists_fin_weights {F V : Type} [Semiring F] [PartialOrder F]
    [IsOrderedRing F] [AddCommMonoid V] [Module F V] (L : List V) (v : V) :
    InCone F L v ↔
      ∃ cs : Fin L.length → F, (∀ i, 0 ≤ cs i) ∧
        listSum (List.finRange L.length) (fun i => cs i • listAt L i) = v := by
  constructor
  · intro hv
    induction hv with
    | zero =>
        refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
        apply listSum_eq_zero
        intro i _
        simp
    | add _ _ ihx ihy =>
        obtain ⟨cx, hcx, hx⟩ := ihx
        obtain ⟨cy, hcy, hy⟩ := ihy
        refine ⟨fun i => cx i + cy i, fun i => add_nonneg (hcx i) (hcy i), ?_⟩
        have hcongr : ∀ i ∈ List.finRange L.length,
            (cx i + cy i) • listAt L i =
              cx i • listAt L i + cy i • listAt L i :=
          fun i _ => add_smul (cx i) (cy i) _
        rw [listSum_congr hcongr, listSum_add, hx, hy]
    | @smul_mem c w hc hw =>
        classical
        let idx : Fin L.length := ⟨L.idxOf w, List.idxOf_lt_length_iff.mpr hw⟩
        refine ⟨fun i => if i = idx then c else 0, fun i => ?_, ?_⟩
        · dsimp only; split <;> [exact hc; exact le_rfl]
        · have hz : ∀ j ∈ List.finRange L.length, j ≠ idx →
              (if j = idx then c else 0) • listAt L j = 0 := fun j _ hne => by
            simp [hne]
          rw [listSum_single_nodup (List.nodup_finRange _) (List.mem_finRange idx) hz]
          simp only [↓reduceIte, idx, listAt]
          rw [List.getElem_idxOf]
  · rintro ⟨cs, hcs, rfl⟩
    exact listSum_inCone L (List.finRange L.length) cs (fun i => listAt L i)
      (fun i _ => hcs i) (fun i _ => List.getElem_mem i.isLt)

/-- Image of `InCone` under `Fin.tail` when preimages lift with `0`-th coordinate `0`. -/
private theorem inCone_tail_lift {N : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] (L : List (Fin (N + 1) → F)) (L' : List (Fin N → F))
    (hlift : ∀ w' ∈ L', ∃ w : Fin (N + 1) → F, w 0 = 0 ∧ Fin.tail w = w' ∧ InCone F L w) :
    ∀ {r' : Fin N → F}, InCone F L' r' →
      ∃ r : Fin (N + 1) → F, r 0 = 0 ∧ Fin.tail r = r' ∧ InCone F L r := by
  intro r' hr'
  induction hr' with
  | zero => exact ⟨0, rfl, rfl, InCone.zero⟩
  | @add x' y' _ _ ihx ihy =>
      obtain ⟨x, hx0, hxt, hxC⟩ := ihx
      obtain ⟨y, hy0, hyt, hyC⟩ := ihy
      refine ⟨x + y, ?_, ?_, InCone.add hxC hyC⟩
      · simp [hx0, hy0]
      · ext i; simp [Fin.tail, ← hxt, ← hyt]
  | @smul_mem c w' hc hw' =>
      obtain ⟨w, hw0, hwt, hwC⟩ := hlift w' hw'
      refine ⟨c • w, ?_, ?_, hwC.smul hc⟩
      · simp [hw0]
      · ext i; simp [Fin.tail, ← hwt]

private def bmaxList {F : Type} [LinearOrder F] : List (F × Bool) → Option (F × Bool)
  | [] => none
  | x :: xs =>
      match bmaxList xs with
      | none => some x
      | some (v, s) =>
          if v < x.1 then some x
          else if x.1 < v then some (v, s)
          else some (v, s || x.2)

private theorem bmaxList_spec {F : Type} [LinearOrder F] :
    ∀ l : List (F × Bool),
      match bmaxList l with
      | none => l = []
      | some (m, sm) =>
          (∃ x ∈ l, x.1 = m ∧ (sm = true → x.2 = true)) ∧
          (∀ x ∈ l, x.1 ≤ m ∧ (x.1 = m → x.2 = true → sm = true))
  | [] => rfl
  | x :: xs => by
      have ih := bmaxList_spec xs
      dsimp only [bmaxList]
      cases hxs : bmaxList xs with
      | none =>
          rw [hxs] at ih; subst ih
          refine ⟨⟨x, List.mem_cons_self, rfl, fun h => h⟩, fun y hy => ?_⟩
          rcases List.mem_singleton.mp hy with rfl
          exact ⟨le_rfl, fun _ h => h⟩
      | some vs =>
          obtain ⟨v, s⟩ := vs
          rw [hxs] at ih
          dsimp only
          obtain ⟨⟨y, hy_mem, hy_eq, hy_tr⟩, hall⟩ := ih
          split_ifs with h1 h2
          · refine ⟨⟨x, List.mem_cons_self, rfl, fun h => h⟩, fun z hz => ?_⟩
            rcases List.mem_cons.mp hz with rfl | hzs
            · exact ⟨le_rfl, fun _ h => h⟩
            · have hzle := (hall z hzs).1
              exact ⟨le_trans hzle (le_of_lt h1), fun hzx _ =>
                absurd (hzx ▸ hzle) (not_le_of_gt h1)⟩
          · refine ⟨⟨y, List.mem_cons_of_mem x hy_mem, hy_eq, hy_tr⟩, fun z hz => ?_⟩
            rcases List.mem_cons.mp hz with rfl | hzs
            · exact ⟨le_of_lt h2, fun hxv _ => absurd hxv (ne_of_lt h2)⟩
            · exact hall z hzs
          · have hvx : v = x.1 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
            refine ⟨?_, fun z hz => ?_⟩
            · by_cases hx2 : x.2 = true
              · exact ⟨x, List.mem_cons_self, hvx.symm, fun _ => hx2⟩
              · have hxf : x.2 = false := Bool.eq_false_iff.mpr hx2
                exact ⟨y, List.mem_cons_of_mem x hy_mem, hy_eq, fun hsm => by
                  rw [hxf, Bool.or_false] at hsm; exact hy_tr hsm⟩
            · rcases List.mem_cons.mp hz with rfl | hzs
              · exact ⟨le_of_eq hvx.symm, fun _ hx2 => by simp [hx2]⟩
              · obtain ⟨hzle, hztr⟩ := hall z hzs
                exact ⟨hzle, fun hzv hz2 => by simp [hztr hzv hz2]⟩

private def bminList {F : Type} [Ring F] [LinearOrder F] (l : List (F × Bool)) :
    Option (F × Bool) :=
  (bmaxList (l.map fun x => (-x.1, x.2))).map fun p => (-p.1, p.2)

private theorem bminList_spec {F : Type} [Ring F] [LinearOrder F] [IsStrictOrderedRing F]
    (l : List (F × Bool)) :
    match bminList l with
    | none => l = []
    | some (m, sm) =>
        (∃ x ∈ l, x.1 = m ∧ (sm = true → x.2 = true)) ∧
        (∀ x ∈ l, m ≤ x.1 ∧ (x.1 = m → x.2 = true → sm = true)) := by
  have h := bmaxList_spec (l.map fun x => (-x.1, x.2))
  dsimp only [bminList]
  cases hm : bmaxList (l.map fun x => (-x.1, x.2)) with
  | none =>
      rw [hm] at h
      exact List.map_eq_nil_iff.mp h
  | some p =>
      obtain ⟨v, s⟩ := p
      rw [hm] at h
      obtain ⟨⟨y, hy_mem, hy_eq, hy_tr⟩, hall⟩ := h
      obtain ⟨x, hx_mem, hxy_eq⟩ := List.mem_map.mp hy_mem
      have hxv1 : -x.1 = v := by
        have := congrArg Prod.fst hxy_eq
        exact this.trans hy_eq
      have hxv : x.1 = -v := neg_eq_iff_eq_neg.mp hxv1
      have htr' : s = true → x.2 = true := fun hs => by
        have := hy_tr hs
        rw [← hxy_eq] at this
        exact this
      refine ⟨⟨x, hx_mem, hxv, htr'⟩, fun z hz => ?_⟩
      obtain ⟨hle, htr⟩ := hall (-z.1, z.2) (List.mem_map.mpr ⟨z, hz, rfl⟩)
      dsimp only at hle htr
      exact ⟨neg_le.mp hle, fun hzm hz2 => htr (by rw [hzm, neg_neg]) hz2⟩

private theorem exists_between_bounds {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (lw ls uw us : List F)
    (hww : ∀ a ∈ lw, ∀ b ∈ uw, a ≤ b)
    (hws : ∀ a ∈ lw, ∀ b ∈ us, a < b)
    (hsw : ∀ a ∈ ls, ∀ b ∈ uw, a < b)
    (hss : ∀ a ∈ ls, ∀ b ∈ us, a < b) :
    ∃ x : F, (∀ a ∈ lw, a ≤ x) ∧ (∀ a ∈ ls, a < x) ∧ (∀ b ∈ uw, x ≤ b) ∧ (∀ b ∈ us, x < b) := by
  let L := lw.map (·, false) ++ ls.map (·, true)
  let U := uw.map (·, false) ++ us.map (·, true)
  have hL := bmaxList_spec L
  have hU := bminList_spec U
  cases hLo : bmaxList L with
  | none =>
      rw [hLo] at hL
      have hlw : lw = [] := by
        have := List.append_eq_nil_iff.mp hL
        exact List.map_eq_nil_iff.mp this.1
      have hls : ls = [] := by
        have := List.append_eq_nil_iff.mp hL
        exact List.map_eq_nil_iff.mp this.2
      subst hlw; subst hls
      cases hUo : bminList U with
      | none =>
          rw [hUo] at hU
          have huw : uw = [] := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp hU).1
          have hus : us = [] := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp hU).2
          subst huw; subst hus
          exact ⟨0, fun _ h => False.elim (List.not_mem_nil h),
            fun _ h => False.elim (List.not_mem_nil h),
            fun _ h => False.elim (List.not_mem_nil h),
            fun _ h => False.elim (List.not_mem_nil h)⟩
      | some p =>
          obtain ⟨hi, sh⟩ := p
          rw [hUo] at hU
          refine ⟨hi - 1, fun _ h => False.elim (List.not_mem_nil h),
            fun _ h => False.elim (List.not_mem_nil h), fun b hb => ?_, fun b hb => ?_⟩
          · have hle := (hU.2 (b, false) (List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩))).1
            linarith
          · have hle := (hU.2 (b, true) (List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩))).1
            linarith
  | some pl =>
      obtain ⟨lo, sl⟩ := pl
      rw [hLo] at hL
      cases hUo : bminList U with
      | none =>
          rw [hUo] at hU
          have huw : uw = [] := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp hU).1
          have hus : us = [] := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp hU).2
          subst huw; subst hus
          refine ⟨lo + 1, fun a ha => ?_, fun a ha => ?_,
            fun _ h => False.elim (List.not_mem_nil h),
            fun _ h => False.elim (List.not_mem_nil h)⟩
          · have hle := (hL.2 (a, false) (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩))).1
            linarith
          · have hle := (hL.2 (a, true) (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩))).1
            linarith
      | some ph =>
          obtain ⟨hi, sh⟩ := ph
          rw [hUo] at hU
          obtain ⟨⟨xl, hxl_mem, hxl_eq, hxl_tr⟩, hLall⟩ := hL
          obtain ⟨⟨xu, hxu_mem, hxu_eq, hxu_tr⟩, hUall⟩ := hU
          have hlohi : lo ≤ hi := by
            rcases List.mem_append.mp hxl_mem with h1 | h2 <;>
              rcases List.mem_append.mp hxu_mem with h3 | h4
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h3
              dsimp only at hxl_eq hxu_eq; rw [← hxl_eq, ← hxu_eq]; exact hww a ha b hb
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h4
              dsimp only at hxl_eq hxu_eq; rw [← hxl_eq, ← hxu_eq]; exact le_of_lt (hws a ha b hb)
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h2
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h3
              dsimp only at hxl_eq hxu_eq; rw [← hxl_eq, ← hxu_eq]; exact le_of_lt (hsw a ha b hb)
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h2
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h4
              dsimp only at hxl_eq hxu_eq; rw [← hxl_eq, ← hxu_eq]; exact le_of_lt (hss a ha b hb)
          by_cases hlt : lo < hi
          · refine ⟨(lo + hi) / 2, fun a ha => ?_, fun a ha => ?_, fun b hb => ?_, fun b hb => ?_⟩
            · have := (hLall (a, false) (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩))).1
              linarith
            · have := (hLall (a, true) (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩))).1
              linarith
            · have := (hUall (b, false) (List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩))).1
              linarith
            · have := (hUall (b, true) (List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩))).1
              linarith
          · have heq : lo = hi := le_antisymm hlohi (not_lt.mp hlt)
            subst heq
            have hsl_false : sl = false := by
              by_contra hnt
              have hslt : sl = true := Bool.eq_true_of_not_eq_false hnt
              have hxl2 := hxl_tr hslt
              rcases List.mem_append.mp hxl_mem with h1 | h2
              · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1; cases hxl2
              · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h2
                rcases List.mem_append.mp hxu_mem with h3 | h4
                · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h3
                  have hlt' := hsw a ha b hb
                  dsimp only at hxl_eq hxu_eq
                  rw [hxl_eq, hxu_eq] at hlt'; exact lt_irrefl _ hlt'
                · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h4
                  have hlt' := hss a ha b hb
                  dsimp only at hxl_eq hxu_eq
                  rw [hxl_eq, hxu_eq] at hlt'; exact lt_irrefl _ hlt'
            have hsh_false : sh = false := by
              by_contra hnt
              have hsht : sh = true := Bool.eq_true_of_not_eq_false hnt
              have hxu2 := hxu_tr hsht
              rcases List.mem_append.mp hxu_mem with h3 | h4
              · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h3; cases hxu2
              · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h4
                rcases List.mem_append.mp hxl_mem with h1 | h2
                · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
                  have hlt' := hws a ha b hb
                  dsimp only at hxl_eq hxu_eq
                  rw [hxl_eq, hxu_eq] at hlt'; exact lt_irrefl _ hlt'
                · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h2
                  have hlt' := hss a ha b hb
                  dsimp only at hxl_eq hxu_eq
                  rw [hxl_eq, hxu_eq] at hlt'; exact lt_irrefl _ hlt'
            refine ⟨lo, fun a ha => ?_, fun a ha => ?_, fun b hb => ?_, fun b hb => ?_⟩
            · exact (hLall (a, false) (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩))).1
            · obtain ⟨hle, htr⟩ :=
                hLall (a, true) (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
              refine lt_of_le_of_ne hle fun heq' => ?_
              have := htr heq' rfl
              rw [hsl_false] at this; cases this
            · exact (hUall (b, false) (List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩))).1
            · obtain ⟨hle, htr⟩ :=
                hUall (b, true) (List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
              refine lt_of_le_of_ne hle fun heq' => ?_
              have := htr heq'.symm rfl
              rw [hsh_false] at this; cases this

/-- **Finite-Dimensional Fourier–Motzkin Farkas Dichotomy** over any linearly ordered field `F`:
for any finite lists of weak inequalities `W` (`vecDot w ψ ≤ 0`) and strict inequalities `S`
(`vecDot s ψ < 0`), either a separating vector `ψ : Fin N → F` exists, or some `s₀ ∈ S` has
`-s₀ ∈ InCone F (W ++ S)`. -/
theorem farkas_system_dichotomy {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ∀ (N : Nat) (W S : List (Fin N → F)),
      (∃ ψ : Fin N → F, (∀ w ∈ W, vecDot w ψ ≤ 0) ∧ (∀ s ∈ S, vecDot s ψ < 0)) ∨
      (∃ s₀ ∈ S, InCone F (W ++ S) (-s₀))
  | 0, W, S => by
      cases S with
      | nil =>
          left
          refine ⟨Fin.elim0, fun _ _ => by simp [vecDot], fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons s₀ ss =>
          right
          refine ⟨s₀, List.mem_cons_self, ?_⟩
          have h0 : -s₀ = 0 := funext fun i => Fin.elim0 i
          rw [h0]
          exact InCone.zero
  | N + 1, W, S => by
      let W0 := W.filter fun w => decide (w 0 = 0)
      let WP := W.filter fun w => decide (0 < w 0)
      let WN := W.filter fun w => decide (w 0 < 0)
      let S0 := S.filter fun s => decide (s 0 = 0)
      let SP := S.filter fun s => decide (0 < s 0)
      let SN := S.filter fun s => decide (s 0 < 0)
      let elimPair : (Fin (N + 1) → F) → (Fin (N + 1) → F) → Fin N → F :=
        fun p n => (-n 0) • Fin.tail p + (p 0) • Fin.tail n
      let W' : List (Fin N → F) :=
        W0.map Fin.tail ++ (WP.flatMap fun p => WN.map fun n => elimPair p n)
      let S' : List (Fin N → F) :=
        S0.map Fin.tail ++
        (SP.flatMap fun p => WN.map fun n => elimPair p n) ++
        (WP.flatMap fun p => SN.map fun n => elimPair p n) ++
        (SP.flatMap fun p => SN.map fun n => elimPair p n)
      have hW0 : ∀ w ∈ W0, w ∈ W ∧ w 0 = 0 := fun w hw =>
        ⟨(List.mem_filter.mp hw).1, of_decide_eq_true (List.mem_filter.mp hw).2⟩
      have hWP : ∀ p ∈ WP, p ∈ W ∧ 0 < p 0 := fun p hp =>
        ⟨(List.mem_filter.mp hp).1, of_decide_eq_true (List.mem_filter.mp hp).2⟩
      have hWN : ∀ n ∈ WN, n ∈ W ∧ n 0 < 0 := fun n hn =>
        ⟨(List.mem_filter.mp hn).1, of_decide_eq_true (List.mem_filter.mp hn).2⟩
      have hS0 : ∀ s ∈ S0, s ∈ S ∧ s 0 = 0 := fun s hs =>
        ⟨(List.mem_filter.mp hs).1, of_decide_eq_true (List.mem_filter.mp hs).2⟩
      have hSP : ∀ p ∈ SP, p ∈ S ∧ 0 < p 0 := fun p hp =>
        ⟨(List.mem_filter.mp hp).1, of_decide_eq_true (List.mem_filter.mp hp).2⟩
      have hSN : ∀ n ∈ SN, n ∈ S ∧ n 0 < 0 := fun n hn =>
        ⟨(List.mem_filter.mp hn).1, of_decide_eq_true (List.mem_filter.mp hn).2⟩
      rcases farkas_system_dichotomy N W' S' with ⟨ψ', hW'sat, hS'sat⟩ | ⟨s', hs'mem, hs'cone⟩
      · left
        let lw := WN.map fun n => -(vecDot (Fin.tail n) ψ') / n 0
        let ls := SN.map fun n => -(vecDot (Fin.tail n) ψ') / n 0
        let uw := WP.map fun p => -(vecDot (Fin.tail p) ψ') / p 0
        let us := SP.map fun p => -(vecDot (Fin.tail p) ψ') / p 0
        have hpair : ∀ p n : Fin (N + 1) → F, 0 < p 0 → n 0 < 0 →
            (vecDot (elimPair p n) ψ' ≤ 0 ↔
              -(vecDot (Fin.tail n) ψ') / n 0 ≤ -(vecDot (Fin.tail p) ψ') / p 0) ∧
            (vecDot (elimPair p n) ψ' < 0 ↔
              -(vecDot (Fin.tail n) ψ') / n 0 < -(vecDot (Fin.tail p) ψ') / p 0) := by
          intro p n hp0 hn0
          have hnn : 0 < -n 0 := by linarith
          have hdot : vecDot (elimPair p n) ψ' =
              (-n 0) * vecDot (Fin.tail p) ψ' + (p 0) * vecDot (Fin.tail n) ψ' := by
            dsimp only [elimPair]
            rw [vecDot_add_left, vecDot_smul_left, vecDot_smul_left]
          have hpos_div : ∀ a : F, -a / n 0 = a / (-n 0) := fun a => by
            rw [div_neg, neg_div]
          rw [hpos_div]
          constructor
          · rw [hdot, div_le_div_iff₀ hnn hp0]
            constructor <;> intro h <;> linarith
          · rw [hdot, div_lt_div_iff₀ hnn hp0]
            constructor <;> intro h <;> linarith
        obtain ⟨ψ₀, hlw, hls, huw, hus⟩ := exists_between_bounds lw ls uw us
          (fun a ha b hb => by
            obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
            have hpn := (hpair p n (hWP p hp).2 (hWN n hn).2).1
            exact hpn.mp (hW'sat _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨n, hn, rfl⟩⟩))))
          (fun a ha b hb => by
            obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
            have hpn := (hpair p n (hSP p hp).2 (hWN n hn).2).2
            exact hpn.mp (hS'sat _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨n, hn, rfl⟩⟩))))))
          (fun a ha b hb => by
            obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
            have hpn := (hpair p n (hWP p hp).2 (hSN n hn).2).2
            exact hpn.mp (hS'sat _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨n, hn, rfl⟩⟩)))))
          (fun a ha b hb => by
            obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
            have hpn := (hpair p n (hSP p hp).2 (hSN n hn).2).2
            exact hpn.mp (hS'sat _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨n, hn, rfl⟩⟩))))
        refine ⟨Fin.cons ψ₀ ψ', fun w hw => ?_, fun s hs => ?_⟩
        · rw [vecDot_cons]
          rcases lt_trichotomy (w 0) 0 with hneg | hzero | hpos
          · have hwN : w ∈ WN := List.mem_filter.mpr ⟨hw, decide_eq_true hneg⟩
            have hle := hlw _ (List.mem_map.mpr ⟨w, hwN, rfl⟩)
            rw [div_le_iff_of_neg hneg] at hle
            linarith
          · have hw0 : w ∈ W0 := List.mem_filter.mpr ⟨hw, decide_eq_true hzero⟩
            have hsat := hW'sat (Fin.tail w) (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw0, rfl⟩))
            rw [hzero, zero_mul, zero_add]
            exact hsat
          · have hwP : w ∈ WP := List.mem_filter.mpr ⟨hw, decide_eq_true hpos⟩
            have hle := huw _ (List.mem_map.mpr ⟨w, hwP, rfl⟩)
            rw [le_div_iff₀ hpos] at hle
            linarith
        · rw [vecDot_cons]
          rcases lt_trichotomy (s 0) 0 with hneg | hzero | hpos
          · have hsN : s ∈ SN := List.mem_filter.mpr ⟨hs, decide_eq_true hneg⟩
            have hlt := hls _ (List.mem_map.mpr ⟨s, hsN, rfl⟩)
            rw [div_lt_iff_of_neg hneg] at hlt
            linarith
          · have hs0 : s ∈ S0 := List.mem_filter.mpr ⟨hs, decide_eq_true hzero⟩
            have hsat := hS'sat (Fin.tail s) (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs0, rfl⟩))))
            rw [hzero, zero_mul, zero_add]
            exact hsat
          · have hsP : s ∈ SP := List.mem_filter.mpr ⟨hs, decide_eq_true hpos⟩
            have hlt := hus _ (List.mem_map.mpr ⟨s, hsP, rfl⟩)
            rw [lt_div_iff₀ hpos] at hlt
            linarith
      · right
        have hWlift : ∀ v' ∈ W', ∃ v : Fin (N + 1) → F,
            v 0 = 0 ∧ Fin.tail v = v' ∧ InCone F (W ++ S) v := by
          intro v' hv'
          rcases List.mem_append.mp hv' with h1 | h2
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h1
            obtain ⟨hwW, hw0⟩ := hW0 w hw
            refine ⟨w, hw0, rfl, InCone.mono (fun _ h => List.mem_append_left _ h) ?_⟩
            simpa using InCone.smul_mem (zero_le_one : (0 : F) ≤ 1) hwW
          · obtain ⟨p, hp, hpn⟩ := List.mem_flatMap.mp h2
            obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hpn
            obtain ⟨hpW, hp0⟩ := hWP p hp
            obtain ⟨hnW, hn0⟩ := hWN n hn
            refine ⟨(-n 0) • p + (p 0) • n, ?_, ?_, InCone.add
              (InCone.smul_mem (le_of_lt (by linarith)) (List.mem_append_left _ hpW))
              (InCone.smul_mem (le_of_lt hp0) (List.mem_append_left _ hnW))⟩
            · simp; ring
            · ext i; rfl
        have hSlift : ∀ v' ∈ S', ∃ s₀ ∈ S, ∃ c : F, 0 < c ∧ ∃ r : Fin (N + 1) → F,
            InCone F (W ++ S) r ∧
            (c • s₀ + r) 0 = 0 ∧ Fin.tail (c • s₀ + r) = v' := by
          intro v' hv'
          rcases List.mem_append.mp hv' with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h1
                obtain ⟨hsS, hs0⟩ := hS0 s hs
                refine ⟨s, hsS, 1, zero_lt_one, 0, InCone.zero, ?_, ?_⟩
                · simp [hs0]
                · ext i; simp [Fin.tail]
              · obtain ⟨p, hp, hpn⟩ := List.mem_flatMap.mp h2
                obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hpn
                obtain ⟨hpS, hp0⟩ := hSP p hp
                obtain ⟨hnW, hn0⟩ := hWN n hn
                refine ⟨p, hpS, -n 0, by linarith, (p 0) • n,
                  InCone.smul_mem (le_of_lt hp0) (List.mem_append_left _ hnW), ?_, ?_⟩
                · simp; ring
                · ext i; rfl
            · obtain ⟨p, hp, hpn⟩ := List.mem_flatMap.mp h3
              obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hpn
              obtain ⟨hpW, hp0⟩ := hWP p hp
              obtain ⟨hnS, hn0⟩ := hSN n hn
              refine ⟨n, hnS, p 0, hp0, (-n 0) • p,
                InCone.smul_mem (le_of_lt (by linarith)) (List.mem_append_left _ hpW), ?_, ?_⟩
              · simp; ring
              · ext i; simp [elimPair, Fin.tail]; ring
          · obtain ⟨p, hp, hpn⟩ := List.mem_flatMap.mp h4
            obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hpn
            obtain ⟨hpS, hp0⟩ := hSP p hp
            obtain ⟨hnS, hn0⟩ := hSN n hn
            refine ⟨p, hpS, -n 0, by linarith, (p 0) • n,
              InCone.smul_mem (le_of_lt hp0) (List.mem_append_right _ hnS), ?_, ?_⟩
            · simp; ring
            · ext i; rfl
        have hWS_lift : ∀ v' ∈ W' ++ S', ∃ v : Fin (N + 1) → F,
            v 0 = 0 ∧ Fin.tail v = v' ∧ InCone F (W ++ S) v := by
          intro v' hv'
          rcases List.mem_append.mp hv' with hw' | hs'
          · exact hWlift v' hw'
          · obtain ⟨s₀, hs₀, c, hc, r, hr, h0, ht⟩ := hSlift v' hs'
            exact ⟨c • s₀ + r, h0, ht,
              InCone.add (InCone.smul_mem (le_of_lt hc) (List.mem_append_right _ hs₀)) hr⟩
        obtain ⟨r, hr0, hrt, hrC⟩ := inCone_tail_lift (W ++ S) (W' ++ S') hWS_lift hs'cone
        obtain ⟨s₀, hs₀S, c, hc, r_s, hr_sC, hs0, hst⟩ := hSlift s' hs'mem
        have hsum_zero : c • s₀ + (r_s + r) = 0 := by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · change (c • s₀ + (r_s + r)) 0 = (0 : F)
            have h1 := hs0
            have h2 := hr0
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
            linarith
          · change (c • s₀ + (r_s + r)) j.succ = (0 : F)
            have h1 := congrFun hst j
            have h2 := congrFun hrt j
            simp only [Fin.tail, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h1 h2 ⊢
            linarith
        have hneg_eq : -s₀ = c⁻¹ • (r_s + r) := by
          have hc_ne : c ≠ 0 := ne_of_gt hc
          ext i
          have hi := congrFun hsum_zero i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.neg_apply] at hi ⊢
          calc -s₀ i = c⁻¹ * (c * (-s₀ i)) := by field_simp
            _ = c⁻¹ * (-(c * s₀ i)) := by ring
            _ = c⁻¹ * (r_s i + r i) := by rw [show -(c * s₀ i) = r_s i + r i by linarith]
        refine ⟨s₀, hs₀S, ?_⟩
        rw [hneg_eq]
        exact (InCone.add hr_sC hrC).smul (inv_nonneg.mpr (le_of_lt hc))

/-- **Farkas' Cone Separation Lemma** over any linearly ordered field `F`:
a target vector `b : Fin N → F` lies in `InCone F W` if and only if no separating hyperplane
`ψ : Fin N → F` satisfies `∀ w ∈ W, vecDot w ψ ≤ 0` and `0 < vecDot b ψ`. -/
theorem farkas_cone_dichotomy {N : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (W : List (Fin N → F)) (b : Fin N → F) :
    InCone F W b ↔
      ¬ ∃ ψ : Fin N → F, (∀ w ∈ W, vecDot w ψ ≤ 0) ∧ 0 < vecDot b ψ := by
  constructor
  · intro hb ⟨ψ, hW, hpos⟩
    have hle := vecDot_le_zero_of_inCone hW hb
    exact absurd hpos (not_lt.mpr hle)
  · intro hno
    rcases farkas_system_dichotomy N W [-b] with ⟨ψ, hW, hS⟩ | ⟨s₀, hs₀, hcone⟩
    · exfalso
      apply hno
      refine ⟨ψ, hW, ?_⟩
      have hneg : vecDot (-b) ψ < 0 := hS (-b) List.mem_cons_self
      have hdot_neg : vecDot (-b) ψ = -vecDot b ψ := by
        dsimp only [vecDot]; simp
      linarith
    · rcases List.mem_singleton.mp hs₀ with rfl
      have hcone' : InCone F (W ++ [-b]) b := by simpa using hcone
      have hsplit : ∀ {v : Fin N → F}, InCone F (W ++ [-b]) v →
          ∃ u : Fin N → F, ∃ c : F, InCone F W u ∧ 0 ≤ c ∧ v = u + c • (-b) := by
        intro v hv
        induction hv with
        | zero => exact ⟨0, 0, InCone.zero, le_rfl, by simp⟩
        | add _ _ ihx ihy =>
            obtain ⟨ux, cx, hux, hcx, rfl⟩ := ihx
            obtain ⟨uy, cy, huy, hcy, rfl⟩ := ihy
            refine ⟨ux + uy, cx + cy, InCone.add hux huy, add_nonneg hcx hcy, ?_⟩
            rw [add_smul]; abel
        | smul_mem hc hw =>
            rcases List.mem_append.mp hw with hwW | hwS
            · exact ⟨_ , 0, InCone.smul_mem hc hwW, le_rfl, by simp⟩
            · rcases List.mem_singleton.mp hwS with rfl
              exact ⟨0, _, InCone.zero, hc, by simp⟩
      obtain ⟨u, c, hu, hc, heq⟩ := hsplit hcone'
      have hb_eq : b = (1 + c)⁻¹ • u := by
        have hpos : (0 : F) < 1 + c := by linarith
        have hne : (1 + c : F) ≠ 0 := ne_of_gt hpos
        ext i
        have hi := congrFun heq i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hi ⊢
        have h1 : (1 + c) * b i = u i := by linarith
        calc b i = (1 + c)⁻¹ * ((1 + c) * b i) := by field_simp
          _ = (1 + c)⁻¹ * u i := by rw [h1]
      rw [hb_eq]
      exact hu.smul (inv_nonneg.mpr (by linarith))

/-- Inner product `⟨ψ, h⟩ = ∑_{z ∈ {0, 1}^n} ψ z · h z` over `Assignment n → F`. -/
def dotAssign {n : Nat} {F : Type} [AddCommMonoid F] [Mul F]
    (ψ h : Assignment n → F) : F :=
  listSum (allAssignments n) fun z => ψ z * h z

/-- L1 norm `‖ψ‖₁ = ∑_{z ∈ {0, 1}^n} |ψ z|` on `Assignment n → F`. -/
def l1NormAssign {n : Nat} {F : Type} [Ring F] [LinearOrder F]
    (ψ : Assignment n → F) : F :=
  listSum (allAssignments n) fun z => |ψ z|

/-- Equivalence between `dotAssign` and `vecDot` along `assignmentFinEquiv n`. -/
theorem dotAssign_eq_vecDot {n : Nat} {F : Type} [CommSemiring F]
    (ψ h : Assignment n → F) :
    dotAssign ψ h =
      vecDot (fun i => h ((assignmentFinEquiv n).symm i))
        (fun i => ψ ((assignmentFinEquiv n).symm i)) := by
  dsimp only [dotAssign, vecDot, assignmentFinEquiv]
  rw [listSum_eq_fin_sum]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Equivalence of `HasConicalDeg h d` with membership of `h` in the `allCubes n d` cone. -/
theorem hasConicalDeg_iff_inCone {n d : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] (h : Assignment n → F) :
    HasConicalDeg h d ↔
      InCone F ((allCubes n d).map fun c i => c.ind F ((assignmentFinEquiv n).symm i))
        (fun i => h ((assignmentFinEquiv n).symm i)) := by
  constructor
  · rintro ⟨J, hw, hcomp⟩
    obtain ⟨_, _, hmem, hev⟩ := coalesceConicalJunta_spec (d := d) J hw
    let J' := coalesceConicalJunta (d := d) J
    have heq : (fun i => h ((assignmentFinEquiv n).symm i)) =
        listSum J'.terms fun t => t.weight • (fun i => t.cube.ind F ((assignmentFinEquiv n).symm i)) := by
      ext i
      rw [← hcomp ((assignmentFinEquiv n).symm i), ← hev ((assignmentFinEquiv n).symm i)]
      dsimp only [ConicalJunta.eval, J']
      clear hev hcomp hw
      induction J'.terms with
      | nil => simp
      | cons t ts ih => simp [listSum_cons, ih]
    rw [heq]
    exact listSum_inCone _ J'.terms (fun t => t.weight)
      (fun t i => t.cube.ind F ((assignmentFinEquiv n).symm i))
      (fun t ht => J'.nonneg t ht)
      (fun t ht => List.mem_map.mpr ⟨t.cube, hmem t ht, rfl⟩)
  · intro hin
    rw [inCone_iff_exists_fin_weights] at hin
    obtain ⟨cs, hcs, hsum⟩ := hin
    let genList := (allCubes n d).map fun c i => c.ind F ((assignmentFinEquiv n).symm i)
    let J : ConicalJunta n F :=
      { terms := (List.finRange (allCubes n d).length).map fun i =>
          { weight := listSum (List.finRange genList.length) fun k =>
              if k.val = i.val then cs k else 0
            cube := listAt (allCubes n d) i }
        nonneg := fun t ht => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
          apply listSum_nonneg
          intro k _
          split <;> [exact hcs k; exact le_rfl] }
    refine ⟨J, ConicalJunta.width_le_of_all J d fun t ht => ?_, fun z => ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      exact allCubes_width_le (List.getElem_mem i.isLt)
    · have hlen : genList.length = (allCubes n d).length := List.length_map _
      have heval_sum : J.eval z = listSum (List.finRange genList.length) fun k =>
          cs k * (listAt (allCubes n d) ⟨k.val, hlen ▸ k.isLt⟩).ind F z := by
        dsimp only [ConicalJunta.eval, J]
        rw [listSum_map]
        have h1 : ∀ i ∈ List.finRange (allCubes n d).length,
            (listSum (List.finRange genList.length) fun k =>
              if k.val = i.val then cs k else 0) * (listAt (allCubes n d) i).ind F z =
            listSum (List.finRange genList.length) fun k =>
              (if k.val = i.val then cs k else 0) * (listAt (allCubes n d) i).ind F z :=
          fun i _ => (listSum_mul_right _ _ _).symm
        rw [listSum_congr h1, listSum_swap]
        apply listSum_congr
        intro k _
        let idx : Fin (allCubes n d).length := ⟨k.val, hlen ▸ k.isLt⟩
        have hz : ∀ j ∈ List.finRange (allCubes n d).length, j ≠ idx →
            (if k.val = j.val then cs k else 0) * (listAt (allCubes n d) j).ind F z = 0 :=
          fun j _ hne => by
            have hne' : k.val ≠ j.val := fun h => hne (Fin.ext h.symm)
            simp [hne']
        rw [listSum_single_nodup (List.nodup_finRange _) (List.mem_finRange idx) hz]
        simp [idx]
      have hcoord := congrFun hsum (assignmentFinEquiv n z)
      have hleft : (listSum (List.finRange genList.length) fun k =>
          cs k • listAt genList k) (assignmentFinEquiv n z) =
          listSum (List.finRange genList.length) fun k =>
            cs k * (listAt (allCubes n d) ⟨k.val, hlen ▸ k.isLt⟩).ind F z := by
        clear heval_sum hcoord
        induction List.finRange genList.length with
        | nil => simp
        | cons k ks ih =>
            simp only [listSum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
            congr 1
            have hkget : listAt genList k =
                fun i => (listAt (allCubes n d) ⟨k.val, hlen ▸ k.isLt⟩).ind F
                  ((assignmentFinEquiv n).symm i) := by
              dsimp only [listAt, genList]
              exact List.getElem_map _
            rw [hkget]
            simp
      rw [heval_sum, ← hleft, hcoord]
      simp

/-- **Exact Farkas Duality Characterization of Conical Junta Degree (`hasConicalDeg_iff_no_dual_witness`):**
`HasConicalDeg h d` fails if and only if there exists a dual witness `ψ : Assignment n → F` with
`0 < dotAssign ψ h` and `dotAssign ψ (c.ind F) ≤ 0` for every width-`≤ d` conjunction `c`. -/
theorem hasConicalDeg_iff_no_dual_witness {n d : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (h : Assignment n → F) :
    HasConicalDeg h d ↔
      ¬ ∃ ψ : Assignment n → F,
        (∀ c : Cube n, c.width ≤ d → dotAssign ψ (c.ind F) ≤ 0) ∧
        0 < dotAssign ψ h := by
  rw [hasConicalDeg_iff_inCone, farkas_cone_dichotomy]
  refine not_congr ⟨fun ⟨φ, hW, hpos⟩ => ?_, fun ⟨ψ, hC, hpos⟩ => ?_⟩
  · refine ⟨fun z => φ (assignmentFinEquiv n z), fun c hc => ?_, ?_⟩
    · obtain ⟨c', hc'mem, hc'ag⟩ := exists_mem_allCubes_equiv c hc
      have hle := hW (fun i => c'.ind F ((assignmentFinEquiv n).symm i))
        (List.mem_map.mpr ⟨c', hc'mem, rfl⟩)
      have hind_eq : c.ind F = c'.ind F := by
        ext z; simp [Cube.ind, hc'ag z]
      rw [hind_eq, dotAssign_eq_vecDot]
      simpa using hle
    · rw [dotAssign_eq_vecDot]
      simpa using hpos
  · refine ⟨fun i => ψ ((assignmentFinEquiv n).symm i), fun w hw => ?_, ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      have hle := hC c (allCubes_width_le hc)
      rw [dotAssign_eq_vecDot] at hle
      simpa using hle
    · rw [dotAssign_eq_vecDot] at hpos
      simpa using hpos

private theorem weight_mul_ind_le_listSum {n : Nat} {F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] (ts : List (ConicalTerm n F)) (hnn : ∀ t ∈ ts, 0 ≤ t.weight)
    {t : ConicalTerm n F} (ht : t ∈ ts) (z : Assignment n) :
    t.weight * t.cube.ind F z ≤ listSum ts fun s => s.weight * s.cube.ind F z := by
  induction ts with
  | nil => cases ht
  | cons s ss ih =>
      simp only [listSum_cons]
      rcases List.mem_cons.mp ht with rfl | hss
      · have hs_nn : 0 ≤ listSum ss fun r => r.weight * r.cube.ind F z :=
          listSum_nonneg fun r hr => mul_nonneg (hnn r (List.mem_cons_of_mem _ hr))
            (by dsimp only [Cube.ind]; split <;> [exact zero_le_one; exact le_rfl])
        exact le_add_of_nonneg_right hs_nn
      · have hs0 : 0 ≤ s.weight * s.cube.ind F z :=
          mul_nonneg (hnn s List.mem_cons_self)
            (by dsimp only [Cube.ind]; split <;> [exact zero_le_one; exact le_rfl])
        exact le_trans (ih (fun r hr => hnn r (List.mem_cons_of_mem s hr)) hss)
          (le_add_of_nonneg_left hs0)

/-- Weak duality soundness: any robust dual witness `ψ` supported on `f⁻¹(true)` with
`ε * l1NormAssign ψ < dotAssign ψ (boolInd F f)` blocks `HasZeroOnZerosApproxConicalDeg f ε d`. -/
theorem dual_witness_blocks_approx_conicalDeg {n d : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {f : Assignment n → Bool} {ε : F} (_hε : 0 ≤ ε)
    (ψ : Assignment n → F)
    (hsupp : ∀ z : Assignment n, f z = false → ψ z = 0)
    (hcubes : ∀ c : Cube n, c.width ≤ d → (∀ z, c.mem z = true → f z = true) →
      dotAssign ψ (c.ind F) ≤ 0)
    (hcorr : ε * l1NormAssign ψ < dotAssign ψ (boolInd F f)) :
    ¬ HasZeroOnZerosApproxConicalDeg f ε d := by
  rintro ⟨J, hJw, hJz, hJone⟩
  have h1 : dotAssign ψ J.eval ≤ 0 := by
    dsimp only [dotAssign, ConicalJunta.eval]
    have h1a : listSum (allAssignments n) (fun z => ψ z * listSum J.terms fun t => t.weight * t.cube.ind F z) =
        listSum J.terms fun t => t.weight * dotAssign ψ (t.cube.ind F) := by
      have hstep : ∀ z ∈ allAssignments n,
          ψ z * (listSum J.terms fun t => t.weight * t.cube.ind F z) =
          listSum J.terms fun t => t.weight * (ψ z * t.cube.ind F z) := fun z _ => by
        rw [← listSum_mul_left]
        apply listSum_congr
        intro t _
        ring
      rw [listSum_congr hstep, listSum_swap]
      apply listSum_congr
      intro t _
      dsimp only [dotAssign]
      rw [← listSum_mul_left]
    rw [h1a]
    apply listSum_nonpos
    intro t ht
    by_cases htw : t.weight = 0
    · rw [htw, zero_mul]
    · have htw_pos : 0 < t.weight := lt_of_le_of_ne (J.nonneg t ht) (Ne.symm htw)
      have hsub : ∀ z : Assignment n, t.cube.mem z = true → f z = true := by
        intro z hzm
        by_contra hf_false
        have hff : f z = false := Bool.eq_false_iff.mpr hf_false
        have h0 := hJz z hff
        have hterm_le : t.weight * t.cube.ind F z ≤ J.eval z :=
          weight_mul_ind_le_listSum J.terms J.nonneg ht z
        have hind1 : t.cube.ind F z = 1 := by simp [Cube.ind, hzm]
        rw [hind1, mul_one, h0] at hterm_le
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (J.nonneg t ht)
        (hcubes t.cube (Nat.le_trans (J.term_width_le ht) hJw) hsub)
  have h2 : dotAssign ψ (boolInd F f) - ε * l1NormAssign ψ ≤ dotAssign ψ J.eval := by
    dsimp only [dotAssign, l1NormAssign] at h1 hcorr ⊢
    have hdiff : listSum (allAssignments n) (fun z => ψ z * boolInd F f z) -
        listSum (allAssignments n) (fun z => ψ z * J.eval z) =
        listSum (allAssignments n) (fun z => ψ z * (boolInd F f z - J.eval z)) := by
      have h1' : listSum (allAssignments n) (fun z => ψ z * J.eval z) +
          listSum (allAssignments n) (fun z => ψ z * (boolInd F f z - J.eval z)) =
          listSum (allAssignments n) (fun z => ψ z * boolInd F f z) := by
        rw [← listSum_add]
        apply listSum_congr
        intro z _
        ring
      linarith
    have hbound : listSum (allAssignments n) (fun z => ψ z * (boolInd F f z - J.eval z)) ≤
        ε * listSum (allAssignments n) (fun z => |ψ z|) := by
      rw [← listSum_mul_left]
      apply listSum_le_listSum
      intro z _
      cases hf : f z with
      | false =>
          rw [hsupp z hf, zero_mul, abs_zero, mul_zero]
      | true =>
          obtain ⟨hlo, hhi⟩ := hJone z hf
          have hsub_abs : |boolInd F f z - J.eval z| ≤ ε := by
            simp only [boolInd, hf, ↓reduceIte]
            exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          calc ψ z * (boolInd F f z - J.eval z)
              ≤ |ψ z * (boolInd F f z - J.eval z)| := le_abs_self _
            _ = |ψ z| * |boolInd F f z - J.eval z| := abs_mul _ _
            _ ≤ |ψ z| * ε := mul_le_mul_of_nonneg_left hsub_abs (abs_nonneg _)
            _ = ε * |ψ z| := mul_comm _ _
    linarith
  linarith

/-- Equivalence of rational and real exact conical junta degree (`conicalDeg_ℚ = conicalDeg_ℝ`)
for any Boolean function `f`. -/
theorem hasConicalDeg_rat_iff_real {n d : Nat} (f : Assignment n → Bool) :
    HasConicalDeg (boolInd ℚ f) d ↔ HasConicalDeg (boolInd ℝ f) d := by
  constructor
  · rintro ⟨J, hw, hcomp⟩
    let Jℝ : ConicalJunta n ℝ :=
      { terms := J.terms.map fun t => ⟨(t.weight : ℝ), t.cube⟩
        nonneg := fun t ht => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
          exact Rat.cast_nonneg.mpr (J.nonneg s hs) }
    refine ⟨Jℝ, ConicalJunta.width_le_of_all Jℝ d fun t ht => ?_, fun z => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact Nat.le_trans (J.term_width_le hs) hw
    · have h1 : Jℝ.eval z = (Rat.castHom ℝ) (J.eval z) := by
        dsimp only [ConicalJunta.eval, Jℝ]
        rw [listSum_map, listSum_ringHom_map (Rat.castHom ℝ)]
        apply listSum_congr
        intro s _
        simp only [RingHom.coe_coe, Rat.cast_mul, Cube.ind]
        cases s.cube.mem z <;> simp
      rw [h1]
      change ((J.eval z : ℚ) : ℝ) = _
      rw [hcomp z]
      dsimp only [boolInd]
      cases f z <;> simp
  · intro hℝ
    by_contra hno
    rw [hasConicalDeg_iff_no_dual_witness] at hno
    push Not at hno
    obtain ⟨ψ, hcubes, hpos⟩ := hno
    rw [hasConicalDeg_iff_no_dual_witness] at hℝ
    apply hℝ
    refine ⟨fun z => (ψ z : ℝ), fun c hc => ?_, ?_⟩
    · have hle : (Rat.castHom ℝ) (dotAssign ψ (c.ind ℚ)) ≤ 0 := Rat.cast_nonpos.mpr (hcubes c hc)
      have heq : dotAssign (fun z => (ψ z : ℝ)) (c.ind ℝ) =
          (Rat.castHom ℝ) (dotAssign ψ (c.ind ℚ)) := by
        dsimp only [dotAssign]
        rw [listSum_ringHom_map (Rat.castHom ℝ)]
        apply listSum_congr
        intro z _
        simp only [RingHom.coe_coe, Rat.cast_mul, Cube.ind]
        cases c.mem z <;> simp
      rwa [heq]
    · have hlt : (0 : ℝ) < (Rat.castHom ℝ) (dotAssign ψ (boolInd ℚ f)) :=
        Rat.cast_pos.mpr hpos
      have heq : dotAssign (fun z => (ψ z : ℝ)) (boolInd ℝ f) =
          (Rat.castHom ℝ) (dotAssign ψ (boolInd ℚ f)) := by
        dsimp only [dotAssign]
        rw [listSum_ringHom_map (Rat.castHom ℝ)]
        apply listSum_congr
        intro z _
        simp only [RingHom.coe_coe, Rat.cast_mul, boolInd]
        cases f z <;> simp
      rwa [heq]

/-! ## Section 3: Nonnegative Rank, Cover/Partition Hierarchy, & Junta Compilation -/

/-- Boolean communication matrix `M_f` over semiring `F`. -/
def commMatrix (F : Type) [Zero F] [One F] {X Y : Type} (f : X → Y → Bool) : Matrix X Y F :=
  Matrix.of fun x y => if f x y then 1 else 0

/-- **Nonnegative matrix factor rank (`HasNonnegRank M r`):**
matrix `M : Matrix X Y F` decomposes as `M = ∑_{t < r} u_t v_t^T` with `u_t, v_t ≥ 0` entrywise. -/
def HasNonnegRank {X Y F : Type} [CommSemiring F] [LE F] (M : Matrix X Y F) (r : Nat) : Prop :=
  ∃ (u : Fin r → X → F) (v : Fin r → Y → F),
    (∀ t x, 0 ≤ u t x) ∧ (∀ t y, 0 ≤ v t y) ∧
    M = ∑ t : Fin r, Matrix.vecMulVec (u t) (v t)

/-- Minimum nonnegative rank `nonnegRank M` (`Nat.sInf` over `{ r | HasNonnegRank M r }`). -/
noncomputable def nonnegRank {X Y F : Type} [CommSemiring F] [LE F] (M : Matrix X Y F) : Nat :=
  sInf { r : Nat | HasNonnegRank M r }

/-- Every `HasNonnegRank M r` forgets nonnegativity to `HasFactorRank M r`. -/
theorem hasNonnegRank_implies_hasFactorRank {X Y F : Type} [CommSemiring F] [LE F]
    {M : Matrix X Y F} {r : Nat} (h : HasNonnegRank M r) : HasFactorRank M r := by
  obtain ⟨u, v, _, _, hM⟩ := h
  exact ⟨u, v, hM⟩

/-- **Real/Field Rank Lower Bound (`matrix_rank_le_of_hasNonnegRank`):**
`M.rank ≤ r` whenever `HasNonnegRank M r` over any field `F`. -/
theorem matrix_rank_le_of_hasNonnegRank {X Y F : Type} [Fintype Y] [DecidableEq Y]
    [Field F] [LE F] {M : Matrix X Y F} {r : Nat} (h : HasNonnegRank M r) :
    M.rank ≤ r :=
  Matrix.rank_le_of_hasFactorRank (hasNonnegRank_implies_hasFactorRank h)

/-- Monotonicity of `HasNonnegRank`: enlarging `r₁ ≤ r₂` preserves `HasNonnegRank`. -/
theorem hasNonnegRank_mono {X Y F : Type} [CommSemiring F] [Preorder F]
    {M : Matrix X Y F} {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) (h : HasNonnegRank M r₁) :
    HasNonnegRank M r₂ := by
  obtain ⟨u, v, hu, hv, rfl⟩ := h
  refine ⟨fun t x => if ht : t.val < r₁ then u ⟨t.val, ht⟩ x else 0,
          fun t y => if ht : t.val < r₁ then v ⟨t.val, ht⟩ y else 0,
          fun t x => by dsimp only; split <;> [exact hu _ x; exact le_rfl],
          fun t y => by dsimp only; split <;> [exact hv _ y; exact le_rfl], ?_⟩
  ext x y
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  let g : Nat → F := fun k => if hk : k < r₁ then u ⟨k, hk⟩ x * v ⟨k, hk⟩ y else 0
  have hL : (∑ t : Fin r₁, u t x * v t y) = ∑ k ∈ Finset.range r₁, g k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [g, t.isLt]
  have hR : (∑ t : Fin r₂, (if ht : t.val < r₁ then u ⟨t.val, ht⟩ x else 0) *
      (if ht : t.val < r₁ then v ⟨t.val, ht⟩ y else 0)) = ∑ k ∈ Finset.range r₂, g k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t.val < r₁ <;> simp [g, ht]
  rw [hL, hR]
  refine Finset.sum_subset (Finset.range_mono hle) fun k _ hnot => ?_
  rw [Finset.mem_range] at hnot
  simp [g, hnot]

/-- Subadditivity of `HasNonnegRank`: `HasNonnegRank (M₁ + M₂) (r₁ + r₂)`. -/
theorem hasNonnegRank_add {X Y F : Type} [CommSemiring F] [LE F]
    {M₁ M₂ : Matrix X Y F} {r₁ r₂ : Nat}
    (h₁ : HasNonnegRank M₁ r₁) (h₂ : HasNonnegRank M₂ r₂) :
    HasNonnegRank (M₁ + M₂) (r₁ + r₂) := by
  obtain ⟨u₁, v₁, hu₁, hv₁, rfl⟩ := h₁
  obtain ⟨u₂, v₂, hu₂, hv₂, rfl⟩ := h₂
  refine ⟨fun t x => if ht : t.val < r₁ then u₁ ⟨t.val, ht⟩ x else u₂ ⟨t.val - r₁, by omega⟩ x,
          fun t y => if ht : t.val < r₁ then v₁ ⟨t.val, ht⟩ y else v₂ ⟨t.val - r₁, by omega⟩ y,
          fun t x => by dsimp only; split <;> [exact hu₁ _ x; exact hu₂ _ x],
          fun t y => by dsimp only; split <;> [exact hv₁ _ y; exact hv₂ _ y], ?_⟩
  ext x y
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp [Fin.castAdd, t.isLt]
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hge : ¬ (r₁ + t.val < r₁) := by omega
    simp only [Fin.natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Nonnegative scalar multiplication preserves `HasNonnegRank`. -/
theorem hasNonnegRank_smul {X Y F : Type} [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
    {M : Matrix X Y F} {r : Nat} (c : F) (hc : 0 ≤ c) (h : HasNonnegRank M r) :
    HasNonnegRank (c • M) r := by
  obtain ⟨u, v, hu, hv, rfl⟩ := h
  refine ⟨fun t x => c * u t x, v, fun t x => mul_nonneg hc (hu t x), hv, ?_⟩
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm

/-- Submatrix restriction preserves `HasNonnegRank`. -/
theorem hasNonnegRank_submatrix {X X' Y Y' F : Type} [CommSemiring F] [LE F]
    {M : Matrix X Y F} {r : Nat} (h : HasNonnegRank M r) (φ : X' → X) (ψ : Y' → Y) :
    HasNonnegRank (M.submatrix φ ψ) r := by
  obtain ⟨u, v, hu, hv, rfl⟩ := h
  refine ⟨fun t x' => u t (φ x'), fun t y' => v t (ψ y'),
    fun t x' => hu t (φ x'), fun t y' => hv t (ψ y'), ?_⟩
  ext x' y'
  simp [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Every entrywise-nonnegative finite matrix `M` satisfies `HasNonnegRank M (Fintype.card X)`. -/
theorem hasNonnegRank_card_rows {X Y F : Type} [Fintype X] [DecidableEq X]
    [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
    (M : Matrix X Y F) (hnn : ∀ x y, 0 ≤ M x y) :
    HasNonnegRank M (Fintype.card X) := by
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  refine ⟨fun t x => if e x = t then 1 else 0,
          fun t y => M (e.symm t) y,
          fun t x => by dsimp only; split <;> [exact zero_le_one; exact le_rfl],
          fun t y => hnn (e.symm t) y, ?_⟩
  ext x y
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single (e x)]
  · simp
  · intro t _ hne
    simp [Ne.symm hne]
  · intro hnot; exact absurd (Finset.mem_univ (e x)) hnot

/-- Existence witness for `nonnegRank`: every entrywise-nonnegative matrix satisfies
`HasNonnegRank M (nonnegRank M)` and `nonnegRank M ≤ Fintype.card X`. -/
theorem nonnegRank_spec {X Y F : Type} [Fintype X] [DecidableEq X]
    [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
    (M : Matrix X Y F) (hnn : ∀ x y, 0 ≤ M x y) :
    HasNonnegRank M (nonnegRank M) ∧ nonnegRank M ≤ Fintype.card X := by
  have hex : ({r : Nat | HasNonnegRank M r}).Nonempty :=
    ⟨Fintype.card X, hasNonnegRank_card_rows M hnn⟩
  exact ⟨Nat.sInf_mem hex, Nat.sInf_le (hasNonnegRank_card_rows M hnn)⟩

/-- Upper bound: `HasNonnegRank M r → nonnegRank M ≤ r`. -/
theorem nonnegRank_le_of_hasNonnegRank {X Y F : Type} [CommSemiring F] [LE F]
    {M : Matrix X Y F} {r : Nat} (h : HasNonnegRank M r) :
    nonnegRank M ≤ r :=
  Nat.sInf_le h

/-- Real/field rank is always at most nonnegative rank (`M.rank ≤ nonnegRank M`) for any
nonnegative matrix `M`. -/
theorem matrix_rank_le_nonnegRank {X Y F : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Field F] [PartialOrder F] [IsOrderedRing F]
    (M : Matrix X Y F) (hnn : ∀ x y, 0 ≤ M x y) :
    M.rank ≤ nonnegRank M :=
  matrix_rank_le_of_hasNonnegRank (nonnegRank_spec M hnn).1

/-- A `1`-monochromatic combinatorial rectangle cover of size `r` (`cover1(f) ≤ r`). -/
def HasRectCover {X Y : Type} (f : X → Y → Bool) (r : Nat) : Prop :=
  ∃ (A : Fin r → X → Bool) (B : Fin r → Y → Bool),
    ∀ x y, f x y = true ↔ ∃ t : Fin r, A t x = true ∧ B t y = true

/-- A disjoint `1`-monochromatic combinatorial rectangle partition of size `r` (`part1(f) ≤ r`). -/
def HasOneRectPartition {X Y : Type} (f : X → Y → Bool) (r : Nat) : Prop :=
  ∃ (A : Fin r → X → Bool) (B : Fin r → Y → Bool),
    (∀ x y, f x y = true ↔ ∃ t : Fin r, A t x = true ∧ B t y = true) ∧
    (∀ t₁ t₂ x y, A t₁ x = true → B t₁ y = true → A t₂ x = true → B t₂ y = true → t₁ = t₂)

/-- Every disjoint `1`-partition is a `1`-cover (`cover1(f) ≤ part1(f)`). -/
theorem hasOneRectPartition_implies_hasRectCover {X Y : Type} {f : X → Y → Bool} {r : Nat}
    (h : HasOneRectPartition f r) : HasRectCover f r :=
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1⟩

/-- Every disjoint `1`-partition gives a `0`-`1` nonnegative factorization
(`nonnegRank(M_f) ≤ part1(f)`). -/
theorem hasOneRectPartition_implies_hasNonnegRank {X Y F : Type}
    [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
    {f : X → Y → Bool} {r : Nat} (h : HasOneRectPartition f r) :
    HasNonnegRank (commMatrix F f) r := by
  obtain ⟨A, B, hcov, hdisj⟩ := h
  refine ⟨fun t x => if A t x then 1 else 0,
          fun t y => if B t y then 1 else 0,
          fun t x => by by_cases hA : A t x = true <;> simp [hA],
          fun t y => by by_cases hB : B t y = true <;> simp [hB], ?_⟩
  ext x y
  simp only [commMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  cases hf : f x y with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      have hnot : ¬ (A t x = true ∧ B t y = true) := fun hp => by
        have ht := (hcov x y).mpr ⟨t, hp⟩
        rw [ht] at hf; cases hf
      cases hA : A t x <;> cases hB : B t y <;> simp_all
  | true =>
      simp only [↓reduceIte]
      obtain ⟨t₀, ht₀A, ht₀B⟩ := (hcov x y).mp hf
      symm
      rw [Finset.sum_eq_single t₀]
      · simp [ht₀A, ht₀B]
      · intro t _ hne
        have hnot : ¬ (A t x = true ∧ B t y = true) := fun ⟨hA, hB⟩ =>
          hne (hdisj t t₀ x y hA hB ht₀A ht₀B)
        cases hA : A t x <;> cases hB : B t y <;> simp_all
      · intro hnot; exact absurd (Finset.mem_univ t₀) hnot

private theorem sublist_getElem_lift {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ →
      ∃ f : Fin l₁.length → Fin l₂.length,
        Function.Injective f ∧ ∀ i : Fin l₁.length, l₂[(f i).val]'(f i).isLt = l₁[i.val]'i.isLt
  | [], _, .slnil => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | [], _ :: l₂, .cons _ h =>
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | _ :: l₁, _ :: l₂, .cons a h => by
      obtain ⟨f, hinj, heq⟩ := sublist_getElem_lift h
      refine ⟨fun i => ⟨(f i).val + 1, Nat.succ_lt_succ (f i).isLt⟩, fun i j hij => ?_, fun i => ?_⟩
      · apply hinj
        apply Fin.ext
        have hv : (⟨(f i).val + 1, Nat.succ_lt_succ (f i).isLt⟩ : Fin (_ :: l₂).length).val =
            (⟨(f j).val + 1, Nat.succ_lt_succ (f j).isLt⟩ : Fin (_ :: l₂).length).val :=
          congrArg Fin.val hij
        dsimp only at hv
        omega
      · exact heq i
  | x :: l₁, _ :: l₂, .cons_cons _ h => by
      obtain ⟨f, hinj, heq⟩ := sublist_getElem_lift h
      refine ⟨fun i => Fin.cases ⟨0, Nat.zero_lt_succ _⟩
          (fun j => ⟨(f j).val + 1, Nat.succ_lt_succ (f j).isLt⟩) i, ?_, ?_⟩
      · intro i j hij
        dsimp only at hij
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j' => simp at hij
        | succ i' =>
            cases j using Fin.cases with
            | zero => simp at hij
            | succ j' =>
                simp only [Fin.cases_succ, Fin.mk.injEq] at hij
                exact congrArg Fin.succ (hinj (Fin.ext (by omega)))
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact heq j

/-- Every `MonoRectPartition f` extracts a disjoint `1`-partition of size at most `P.size`
(`part1(f) ≤ χ(f)`). -/
theorem monoRectPartition_implies_hasOneRectPartition {X Y : Type} {f : X → Y → Bool}
    (P : MonoRectPartition f) :
    ∃ k ≤ P.size, HasOneRectPartition f k := by
  let ones := P.parts.filter fun rc => rc.val
  obtain ⟨emb, hemb_inj, hemb_eq⟩ := sublist_getElem_lift (List.filter_sublist : ones.Sublist P.parts)
  refine ⟨ones.length, List.length_filter_le _ _, ?_⟩
  refine ⟨fun t x => (ones[t.val]'t.isLt).A x, fun t y => (ones[t.val]'t.isLt).B y, ?_, ?_⟩
  · intro x y
    constructor
    · intro hfx
      obtain ⟨rc, hrc_mem, hrc_xy⟩ := P.covers x y
      have hrc_val : rc.val = true := by
        have hm := P.monochromatic rc hrc_mem x y hrc_xy
        rw [hfx] at hm; exact hm.symm
      have hrc_in : rc ∈ ones := List.mem_filter.mpr ⟨hrc_mem, hrc_val⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hrc_in
      refine ⟨⟨k, hk⟩, ?_, ?_⟩
      · have hm : (ones[k]'hk).mem x y = true := hget ▸ hrc_xy
        exact (Bool.and_eq_true_iff.mp hm).1
      · have hm : (ones[k]'hk).mem x y = true := hget ▸ hrc_xy
        exact (Bool.and_eq_true_iff.mp hm).2
    · rintro ⟨t, hA, hB⟩
      have hmem : ones[t.val]'t.isLt ∈ ones := List.getElem_mem t.isLt
      have hrc_mem := (List.mem_filter.mp hmem).1
      have hrc_val := (List.mem_filter.mp hmem).2
      have hxy : (ones[t.val]'t.isLt).mem x y = true := by simp [MonoRect.mem, hA, hB]
      rw [P.monochromatic _ hrc_mem x y hxy, hrc_val]
  · intro t₁ t₂ x y hA₁ hB₁ hA₂ hB₂
    by_contra hne
    have hne_emb : (emb t₁).val ≠ (emb t₂).val := fun h => hne (hemb_inj (Fin.ext h))
    dsimp only at hA₁ hB₁ hA₂ hB₂
    have hm1 : (P.parts[(emb t₁).val]'(emb t₁).isLt).mem x y = true := by
      rw [hemb_eq t₁]
      exact Bool.and_eq_true_iff.mpr ⟨hA₁, hB₁⟩
    have hm2 : (P.parts[(emb t₂).val]'(emb t₂).isLt).mem x y = true := by
      rw [hemb_eq t₂]
      exact Bool.and_eq_true_iff.mpr ⟨hA₂, hB₂⟩
    exact P.disjoint _ _ (emb t₁).isLt (emb t₂).isLt hne_emb x y ⟨hm1, hm2⟩

/-- **Nonnegative Rank Upper-Bounds `1`-Rectangle Cover Number (`cover1(M_f) ≤ nonnegRank(M_f)`):**
any nonnegative factorization `commMatrix F f = ∑_{t < r} u_t v_t^T` over a linearly ordered field `F`
yields a `1`-monochromatic rectangle cover of size `r`. -/
theorem hasNonnegRank_implies_hasRectCover {X Y F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {f : X → Y → Bool} {r : Nat}
    (h : HasNonnegRank (commMatrix F f) r) : HasRectCover f r := by
  classical
  obtain ⟨u, v, hu, hv, hM⟩ := h
  refine ⟨fun t x => decide (0 < u t x), fun t y => decide (0 < v t y), fun x y => ?_⟩
  have hxy := congrFun (congrFun hM x) y
  simp only [commMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply] at hxy
  constructor
  · intro hf
    simp only [hf, ↓reduceIte] at hxy
    have hpos : (0 : F) < ∑ t : Fin r, u t x * v t y := by linarith
    have hex : ∃ t : Fin r, 0 < u t x * v t y := by
      by_contra hno
      push Not at hno
      have hle : ∑ t : Fin r, u t x * v t y ≤ 0 := Finset.sum_nonpos fun t _ => hno t
      linarith
    obtain ⟨t, htpos⟩ := hex
    have hut : 0 < u t x := by
      by_contra hle
      have h0 : u t x = 0 := le_antisymm (not_lt.mp hle) (hu t x)
      rw [h0, zero_mul] at htpos
      exact lt_irrefl _ htpos
    have hvt : 0 < v t y := by
      by_contra hle
      have h0 : v t y = 0 := le_antisymm (not_lt.mp hle) (hv t y)
      rw [h0, mul_zero] at htpos
      exact lt_irrefl _ htpos
    exact ⟨t, decide_eq_true hut, decide_eq_true hvt⟩
  · rintro ⟨t₀, htA, htB⟩
    have hut₀ : 0 < u t₀ x := of_decide_eq_true htA
    have hvt₀ : 0 < v t₀ y := of_decide_eq_true htB
    have hterm_pos : 0 < u t₀ x * v t₀ y := mul_pos hut₀ hvt₀
    have hsum_pos : 0 < ∑ t : Fin r, u t x * v t y := by
      have hsub : u t₀ x * v t₀ y ≤ ∑ t : Fin r, u t x * v t y :=
        Finset.single_le_sum (fun t _ => mul_nonneg (hu t x) (hv t y)) (Finset.mem_univ t₀)
      exact lt_of_lt_of_le hterm_pos hsub
    rw [← hxy] at hsum_pos
    by_contra hf
    have hff : f x y = false := Bool.eq_false_iff.mpr hf
    rw [hff] at hsum_pos
    simp at hsum_pos

/-- **Deterministic Communication Bounds Nonnegative Rank (`nonnegRank(M_f) ≤ 2 ^ D^{cc}(f)`):**
every protocol `π` computing `f` yields `HasNonnegRank (commMatrix F f) (2 ^ π.ccCost)` and
`Nat.log 2 (nonnegRank (commMatrix F f)) ≤ π.ccCost`. -/
theorem detComm_to_nonnegRank {X Y F : Type} [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
    {f : X → Y → Bool} (π : DetCommProtocol X Y Bool) (hF : π.ComputesFn f) :
    HasNonnegRank (commMatrix F f) (2 ^ π.ccCost) := by
  obtain ⟨P, hP⟩ := rectPartition_le_two_pow_ccCost π hF
  obtain ⟨k, hk, hpart⟩ := monoRectPartition_implies_hasOneRectPartition P
  exact hasNonnegRank_mono (Nat.le_trans hk hP) (hasOneRectPartition_implies_hasNonnegRank hpart)

/-- Logarithmic nonnegative-rank communication lower bound: `Nat.log 2 (nonnegRank (commMatrix F f)) ≤ π.ccCost`. -/
theorem log2_nonnegRank_le_ccCost {X Y F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] {f : X → Y → Bool} (π : DetCommProtocol X Y Bool) (hF : π.ComputesFn f) :
    Nat.log 2 (nonnegRank (commMatrix F f)) ≤ π.ccCost := by
  have hle : nonnegRank (commMatrix F f) ≤ 2 ^ π.ccCost :=
    nonnegRank_le_of_hasNonnegRank (detComm_to_nonnegRank π hF)
  by_cases h0 : nonnegRank (commMatrix F f) = 0
  · rw [h0, Nat.log_zero_right]; exact Nat.zero_le _
  · by_contra hgt
    have hlt : π.ccCost + 1 ≤ Nat.log 2 (nonnegRank (commMatrix F f)) := by omega
    have hpow := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt).trans
      (Nat.pow_log_le_self 2 (by omega))
    have h2 : 2 ^ π.ccCost < 2 ^ (π.ccCost + 1) := by
      rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ π.ccCost := Nat.pow_pos (by decide)
      omega
    omega

private theorem all_eq_if_neq {n m : Nat} (v : Fin n) (x α : XDom n m) (a : Fin m) :
    ∀ (vs : List (Fin n)), v ∉ vs →
      (vs.all fun u => x u == if u = v then a else α u) = (vs.all fun u => x u == α u)
  | [], _ => rfl
  | w :: ws, hw => by
      have hwv : w ≠ v := fun h => hw (h ▸ List.mem_cons_self)
      have hws : v ∉ ws := fun h => hw (List.mem_cons_of_mem w h)
      simp only [List.all_cons, hwv, ↓reduceIte, all_eq_if_neq v x α a ws hws]

private theorem allXOn_filter_unique_core {n m : Nat} (hm : 0 < m) (x : XDom n m) :
    ∀ (I : List (Fin n)), I.Nodup →
      ((allXOn hm I).filter fun α => I.all fun v => x v == α v).length = 1
  | [], _ => by simp [allXOn]
  | v :: vs, hnd => by
      obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [allXOn]
      have hflat : ∀ (as : List (Fin m)), as.Nodup →
          ((as.flatMap fun a => (allXOn hm vs).map fun α => fun w => if w = v then a else α w).filter
            fun αx => (v :: vs).all fun u => x u == αx u).length =
            if x v ∈ as then 1 else 0 := by
        intro as has_nd
        induction as with
        | nil => simp
        | cons a rest ih =>
            obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp has_nd
            rw [List.flatMap_cons, List.filter_append, List.length_append, ih hrest_nd]
            have hmap_f : ∀ (l : List (XDom n m)) (g : XDom n m → XDom n m) (p : XDom n m → Bool),
                ((l.map g).filter p).length = (l.filter fun α => p (g α)).length := by
              intro l g p; induction l with | nil => rfl | cons q qs ihq =>
                simp only [List.map_cons, List.filter_cons]; cases p (g q) <;> simp [ihq]
            rw [hmap_f]
            by_cases hax : a = x v
            · subst hax
              have hnot_in : x v ∉ rest := ha_not
              simp only [List.mem_cons_self, hnot_in, ↓reduceIte, Nat.add_zero]
              have hcongr : (allXOn hm vs).filter
                    (fun α => (v :: vs).all fun u => x u == if u = v then x v else α u) =
                  (allXOn hm vs).filter (fun α => vs.all fun u => x u == α u) := by
                congr 1; funext α
                simp only [List.all_cons, ↓reduceIte, beq_self_eq_true, Bool.true_and,
                  all_eq_if_neq v x α (x v) vs hv_not]
              rw [hcongr, allXOn_filter_unique_core hm x vs hvs_nd]
            · have hfalse : ((allXOn hm vs).filter fun α =>
                  (v :: vs).all fun u => x u == if u = v then a else α u).length = 0 := by
                have hzero : ∀ l : List (XDom n m),
                    ((l.filter fun α => (v :: vs).all fun u => x u == if u = v then a else α u)).length = 0 := by
                  intro l
                  induction l with
                  | nil => rfl
                  | cons q qs ihq =>
                      have hb : (x v == a) = false := beq_false_of_ne (Ne.symm hax)
                      simp [List.filter_cons, List.all_cons, hb, ihq]
                exact hzero _
              have hmem_iff : (x v ∈ a :: rest) ↔ (x v ∈ rest) := by
                simp [List.mem_cons, Ne.symm hax]
              rw [hfalse, Nat.zero_add]
              by_cases hxr : x v ∈ rest
              · simp [hmem_iff.mpr hxr, hxr]
              · have hxnr : x v ∉ a :: rest := fun h => hxr (hmem_iff.mp h)
                simp [hxr, hxnr]
      have hfin := hflat (List.finRange m) (List.nodup_finRange m)
      simpa [List.mem_finRange] using hfin

/-- A single conjunction `c : Cube n` lifted by `Ind_m^n` (`0 < m`) has nonnegative rank at most
`m ^ c.width`. -/
theorem cube_lift_hasNonnegRank {n m : Nat} (F : Type) [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] (hm : 0 < m) (c : Cube n) :
    HasNonnegRank (commMatrix F (liftedFn c.mem m)) (m ^ c.width) := by
  let alphas := allXOn hm c.fixed
  have hlen : alphas.length ≤ m ^ c.width := allXOn_length_le hm c.fixed
  refine hasNonnegRank_mono hlen ?_
  refine ⟨fun t x => if c.fixed.all (fun v => x v == (alphas[t.val]'t.isLt) v) then 1 else 0,
          fun t y => if c.fixed.all (fun v => y v ((alphas[t.val]'t.isLt) v) == c.assign v) then 1 else 0,
          fun t x => by
            by_cases h : (c.fixed.all fun v => x v == (alphas[t.val]'t.isLt) v) = true <;> simp [h],
          fun t y => by
            by_cases h : (c.fixed.all fun v => y v ((alphas[t.val]'t.isLt) v) == c.assign v) = true <;>
              simp [h], ?_⟩
  ext x y
  simp only [commMatrix, Matrix.of_apply, liftedFn, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have huniq : (alphas.filter fun α => c.fixed.all fun v => x v == α v).length = 1 :=
    allXOn_filter_unique_core hm x c.fixed c.fixed_nodup
  have hex : ∃ α ∈ alphas, (c.fixed.all fun v => x v == α v) = true := by
    have hne : alphas.filter (fun α => c.fixed.all fun v => x v == α v) ≠ [] :=
      List.ne_nil_of_length_pos (by omega)
    obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨α, (List.mem_filter.mp hα).1, (List.mem_filter.mp hα).2⟩
  obtain ⟨α₀, hα₀mem, hα₀x⟩ := hex
  obtain ⟨k₀, hk₀, hgetk₀⟩ := List.mem_iff_getElem.mp hα₀mem
  let t₀ : Fin alphas.length := ⟨k₀, hk₀⟩
  have ht₀_x : (c.fixed.all fun v => x v == (alphas[t₀.val]'t₀.isLt) v) = true :=
    hgetk₀.symm ▸ hα₀x
  have hother : ∀ t : Fin alphas.length, t ≠ t₀ →
      (c.fixed.all fun v => x v == (alphas[t.val]'t.isLt) v) = false := by
    intro t hne
    by_contra hnt
    have ht_x : (c.fixed.all fun v => x v == (alphas[t.val]'t.isLt) v) = true :=
      Bool.eq_true_of_not_eq_false hnt
    have hcount2 : ∀ (l : List (XDom n m)) (p : XDom n m → Bool) (i j : Fin l.length),
        i ≠ j → p (l[i.val]'i.isLt) = true → p (l[j.val]'j.isLt) = true →
        2 ≤ (l.filter p).length := by
      intro l p i j hij hi hj
      clear huniq hα₀mem hα₀x hgetk₀ ht₀_x hnt ht_x hne
      induction l with
      | nil => exact Fin.elim0 i
      | cons a as ihl =>
          cases i using Fin.cases with
          | zero =>
              cases j using Fin.cases with
              | zero => exact absurd rfl hij
              | succ j' =>
                  change p a = true at hi
                  change p (as[j'.val]'j'.isLt) = true at hj
                  simp only [List.filter_cons, hi, ↓reduceIte, List.length_cons]
                  have hm : as[j'.val]'j'.isLt ∈ as.filter p :=
                    List.mem_filter.mpr ⟨List.getElem_mem j'.isLt, hj⟩
                  have hpos := List.length_pos_of_mem hm
                  omega
          | succ i' =>
              cases j using Fin.cases with
              | zero =>
                  change p (as[i'.val]'i'.isLt) = true at hi
                  change p a = true at hj
                  simp only [List.filter_cons, hj, ↓reduceIte, List.length_cons]
                  have hm : as[i'.val]'i'.isLt ∈ as.filter p :=
                    List.mem_filter.mpr ⟨List.getElem_mem i'.isLt, hi⟩
                  have hpos := List.length_pos_of_mem hm
                  omega
              | succ j' =>
                  change p (as[i'.val]'i'.isLt) = true at hi
                  change p (as[j'.val]'j'.isLt) = true at hj
                  have hne' : i' ≠ j' := fun h => hij (by subst h; rfl)
                  have ih := ihl i' j' hne' hi hj
                  simp only [List.filter_cons]
                  cases p a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
    have h2 := hcount2 alphas (fun α => c.fixed.all fun v => x v == α v) t t₀ hne ht_x ht₀_x
    omega
  have hy_eq : c.fixed.all (fun v => y v ((alphas[t₀.val]'t₀.isLt) v) == c.assign v) =
      c.mem (indAssign x y) := by
    dsimp only [Cube.mem, indAssign, GGKSResolutionLifting.indexGadget]
    have hx_ag := List.all_eq_true.mp ht₀_x
    clear huniq hα₀mem hα₀x hgetk₀ ht₀_x hother
    have haux : ∀ (fs : List (Fin n)), fs.Nodup →
        (∀ v ∈ fs, x v = (alphas[t₀.val]'t₀.isLt) v) →
        (fs.all fun v => y v ((alphas[t₀.val]'t₀.isLt) v) == c.assign v) =
          (fs.all fun v => y v (x v) == c.assign v) := by
      intro fs hfs hfx
      induction fs with
      | nil => rfl
      | cons v vs ih =>
          have hv := hfx v List.mem_cons_self
          have htail := ih (List.nodup_cons.mp hfs).2
            fun u hu => hfx u (List.mem_cons_of_mem v hu)
          simp only [List.all_cons, hv, htail]
    exact haux c.fixed c.fixed_nodup fun v hv => eq_of_beq (hx_ag v hv)
  symm
  rw [Finset.sum_eq_single t₀]
  · simp only [ht₀_x, ↓reduceIte, hy_eq, one_mul]
    by_cases hmem : c.mem (indAssign x y) = true <;> simp [hmem]
  · intro t _ hne
    rw [hother t hne]
    simp
  · intro hnot; exact absurd (Finset.mem_univ t₀) hnot

/-- **Direct Conical-Junta-to-Rectangle Compilation (`conicalJunta_lift_nonnegRank`):**
any exact conical junta `J` of width `≤ d` for `boolInd F f` lifts along `Ind_m^n` (`0 < m`) to
a nonnegative factorization of `commMatrix F (liftedFn f m)` of rank at most `(2 * n + 1) ^ d * m ^ d`
(and at most `m ^ (2 * d)` whenever `2 * n + 1 ≤ m`). -/
theorem conicalJunta_lift_nonnegRank {n m d : Nat} (F : Type) [CommSemiring F]
    [PartialOrder F] [IsOrderedRing F] (hm : 0 < m)
    {f : Assignment n → Bool} (hdeg : HasConicalDeg (boolInd F f) d) :
    HasNonnegRank (commMatrix F (liftedFn f m)) ((2 * n + 1) ^ d * m ^ d) := by
  obtain ⟨J, hw, hcomp⟩ := hdeg
  obtain ⟨hlen, _, hmem, hev⟩ := coalesceConicalJunta_spec (d := d) J hw
  let J' := coalesceConicalJunta (d := d) J
  have hterms : ∀ (ts : List (ConicalTerm n F)),
      (∀ t ∈ ts, 0 ≤ t.weight) → (∀ t ∈ ts, t.cube.width ≤ d) →
      HasNonnegRank
        (Matrix.of fun (x : XDom n m) (y : YDom n m) =>
          listSum ts fun t => t.weight * t.cube.ind F (indAssign x y))
        (ts.length * m ^ d) := by
    intro ts hnn hwd
    induction ts with
    | nil =>
        simp only [List.length_nil, Nat.zero_mul]
        refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
        ext x y
        simp
    | cons t rest ih =>
        have ht_nn : 0 ≤ t.weight := hnn t List.mem_cons_self
        have ht_wd : t.cube.width ≤ d := hwd t List.mem_cons_self
        have hih := ih (fun s hs => hnn s (List.mem_cons_of_mem t hs))
          (fun s hs => hwd s (List.mem_cons_of_mem t hs))
        have hpow_le : m ^ t.cube.width ≤ m ^ d := Nat.pow_le_pow_right hm ht_wd
        have ht_rank : HasNonnegRank (t.weight • commMatrix F (liftedFn t.cube.mem m)) (m ^ d) :=
          hasNonnegRank_smul t.weight ht_nn
            (hasNonnegRank_mono hpow_le (cube_lift_hasNonnegRank F hm t.cube))
        have hsum_eq :
            (Matrix.of fun (x : XDom n m) (y : YDom n m) =>
              listSum (t :: rest) fun s => s.weight * s.cube.ind F (indAssign x y)) =
            t.weight • commMatrix F (liftedFn t.cube.mem m) +
            Matrix.of fun (x : XDom n m) (y : YDom n m) =>
              listSum rest fun s => s.weight * s.cube.ind F (indAssign x y) := by
          ext x y
          simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
            commMatrix, liftedFn, listSum_cons, Cube.ind]
          change t.weight * (if t.cube.mem (indAssign x y) then 1 else 0) +
              (listSum rest fun s => s.weight * (if s.cube.mem (indAssign x y) then 1 else 0)) =
            t.weight * (if t.cube.mem (indAssign x y) then 1 else 0) +
              (listSum rest fun s => s.weight * (if s.cube.mem (indAssign x y) then 1 else 0))
          rfl
        rw [hsum_eq, List.length_cons, Nat.succ_mul, Nat.add_comm]
        exact hasNonnegRank_add ht_rank hih
  have hmain := hterms J'.terms J'.nonneg fun t ht => allCubes_width_le (hmem t ht)
  have hmat_eq :
      (Matrix.of fun (x : XDom n m) (y : YDom n m) =>
        listSum J'.terms fun t => t.weight * t.cube.ind F (indAssign x y)) =
      commMatrix F (liftedFn f m) := by
    ext x y
    simp only [Matrix.of_apply, commMatrix, liftedFn]
    have h1 : J'.eval (indAssign x y) = J.eval (indAssign x y) := hev (indAssign x y)
    have h2 : J.eval (indAssign x y) = boolInd F f (indAssign x y) := hcomp (indAssign x y)
    have h3 : J'.eval (indAssign x y) = boolInd F f (indAssign x y) := h1.trans h2
    change J'.eval (indAssign x y) = boolInd F f (indAssign x y)
    exact h3
  rw [hmat_eq] at hmain
  exact hasNonnegRank_mono (Nat.mul_le_mul_right (m ^ d) hlen) hmain

end PNP.ConicalJuntaAndNonnegRankCore

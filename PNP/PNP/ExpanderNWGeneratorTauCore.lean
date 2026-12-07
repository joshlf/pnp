/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import PNP.ABSRWBoundaryExpansion
import PNP.BoundaryExpanderKCNFCore

/-!
# Expander Nisan–Wigderson Generators, `k`-Immunity, & Multi-Characteristic `τ`-CNF Core

This module constructs the shared combinatorial, circuit-theoretic, and formula infrastructure
for unconditional exponential (`2^{Ω(n)}`) proof-complexity lower bounds on Nisan–Wigderson
(`NW_{A, f}`) generator tautologies `τ(G)_b` and refutations `tauCNF G b` in the framework of
Alekhnovich–Ben-Sasson–Razborov–Wigderson (*FOCS 2000* / *SICOMP* 2004) and Razborov
(*Comput. Complex.* 2003 / *Ann. Math.* 2015, doi:10.4007/annals.2015.181.2.1):

1. **Bipartite `(r, d, c)`-Expander Designs & `4×`-Stretching Explicit Expanders (`Section 1`):**
   - Defines `SetSystem m n`, `setSystemToMatrix`, `IsExpanderNWDesign A r d c`, and proves exact
     round-trip equivalence with `ABSRWGenerator.matrixSetSystem`.
   - Proves by choice-free finite counting (`absrw4x_counting_step_bound`) the unconditional
     existence and computable extraction of a `(4 * n) × n` `(n / 854, 8, 2)`-boundary expander
     `explicitExpanderMat4x n`, unlocking `4×` linear-stretch `Mod_3` masking.

2. **`k`-Immunity & Explicit Nonlinear Base Gadgets (`Section 2`):**
   - Formalizes `IsKImmune f k` (any partial restriction fixing `< k` coordinates leaves both
     outputs `false` and `true` reachable) and `IsCoordSensitive f pos`.
   - Proves `d`-immunity for `xorFn d` (`xorCircuit d`) and exact `7`-immunity plus
     non-`𝔽₂`-affinity for `xorAnd62Fn` (`xorAndCircuit 6`, `d = 8`, `k = 7`).

3. **Pure Combinators, `nwMultiCircuit`, `nwMod3MaskedCircuit`, & `nwAllFieldCircuit` (`Section 3`):**
   - Builds `disj2Gates`, `muxGates`, `mod3AddPairGates`, `mod3MaskedBaseCircuit`, the multi-output
     combinator `nwMultiCircuit`, `nwMod3MaskedCircuit`, and `muxMultiCircuit`.
   - Constructs `nwAllFieldCircuit n` (`6 * (n + 8) + 1 → 8 * (n + 8)`) multiplexing between
     `nwXorCircuit 8 (explicitExpanderMat (4 * (n + 8)))` and
     `nwMod3MaskedCircuit (explicitExpanderMat4x (n + 8))`, packaged as `nwAllFieldGen : PCGen`.

4. **Canonical `nwEval`, `nwTauCNF`, Non-Image Existence, & `PCGen` Families (`Section 4`):**
   - Packages `nwEval`, `nwTauCNF`, `nwTauFormula`, stretching range-avoidance witness existence,
     and the canonical `PCGen` families `abrwLinearPCGen`, `abrwXorAnd62PCGen`,
     `abrwNonlinearQuadPCGen`, and `nwAllFieldGen`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ExpanderNWGeneratorTauCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.NearMaxCircuitAndLinearBounds (lookup_eq_getElem lookup_append_left_lt
  lookup_append_singleton_eq)
open PNP.ConstructiveKarpLipton (emptyOracle evalPure)
open PNP.OracleCircuit (lookup evalGates)
open PNP.HardnessVsRandomnessNW (finsetElems restrictBit nwGen finVecToWord wordToFinVec
  lookup_finVecToWord finVecToWord_length finVecToWord_wordToFinVec wordToFinVec_finVecToWord
  mem_finsetElems nodup_length_le_of_subset finsetOfNodupList mem_finsetOfNodupList)
open PNP.ProofComplexityGenerators
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ABSRWGenerator hiding Word
open PNP.BoundaryExpanderKCNFCore (mod3VarU mod3VarV Mod3ValidAssign mod3ColVal encodeZMod3Pair
  zmodRowEval)

private theorem flipBit_eq_local {n : Nat} (x : Fin n → Bool) (j : Fin n) :
    ABSRWGenerator.flipBit x j j = !(x j) := by
  simp [ABSRWGenerator.flipBit]

/-! ## Section 1: Expander `SetSystem`s & Computable `4×`-Stretching Boundary Expanders -/

/-- Bipartite Nisan–Wigderson set system assigning a subset `S i ⊆ Fin n` to each output `i : Fin m`. -/
abbrev SetSystem (m n : Nat) : Type :=
  Fin m → Finset (Fin n)

/-- Convert a `SetSystem m n` into its binary incidence matrix `F2Matrix m n`. -/
def setSystemToMatrix {m n : Nat} (S : SetSystem m n) : F2Matrix m n :=
  fun i j => decide (j ∈ S i)

/-- Converting a `SetSystem m n` to `F2Matrix m n` and back via `matrixSetSystem` is the identity. -/
@[simp] theorem matrixSetSystem_setSystemToMatrix {m n : Nat} (S : SetSystem m n) :
    matrixSetSystem (setSystemToMatrix S) = S := by
  funext i
  ext j
  dsimp only [matrixSetSystem]
  rw [mem_finsetOfNodupList, mem_rowSupport_iff, setSystemToMatrix, decide_eq_true_eq]

/-- Converting an `F2Matrix m n` to `SetSystem m n` via `matrixSetSystem` and back is the identity. -/
@[simp] theorem setSystemToMatrix_matrixSetSystem {m n : Nat} (A : F2Matrix m n) :
    setSystemToMatrix (matrixSetSystem A) = A := by
  funext i j
  dsimp only [setSystemToMatrix, matrixSetSystem]
  have hiff : j ∈ finsetOfNodupList (rowSupport A i) (rowSupport_nodup A i) ↔ A i j = true := by
    rw [mem_finsetOfNodupList, mem_rowSupport_iff]
  cases hA : A i j
  · exact decide_eq_false (fun hm => by have := hiff.mp hm; rw [hA] at this; cases this)
  · exact decide_eq_true (hiff.mpr hA)

/-- Unified `(r, d, c)`-expander `NW` design predicate: constant row weight `d` and
`(r, c)`-unique-neighbor boundary expansion `|∂₁(I)| ≥ c * |I|` for `I.Nodup`, `I.length ≤ r`. -/
def IsExpanderNWDesign {m n : Nat} (A : F2Matrix m n) (r d c : Nat) : Prop :=
  HasExactRowWeight A d ∧ IsBoundaryExpander A r c

/-- Canonical `2×`-stretching `NW` set system derived from `explicitExpanderMat n`. -/
def explicitNWSetSystem (n : Nat) : SetSystem (2 * n) n :=
  matrixSetSystem (explicitExpanderMat n)

/-- For all `n ≥ 8`, `explicitExpanderMat n` is an `(n / 604, 8, 2)`-expander `NW` design. -/
theorem explicitExpanderMat_isExpanderNWDesign (n : Nat) (hn : 8 ≤ n) :
    IsExpanderNWDesign (explicitExpanderMat n) (n / 604) 8 2 :=
  ⟨explicitExpanderMat_exactRowWeight n hn, explicitExpanderMat_boundary_expander n hn⟩

/-- **Parameterized Counting Inequality (`absrwMul_counting_step_bound`):**
for `1 ≤ k`, `182250 * k ≤ C ^ 2`, `1 ≤ s`, and `C * s ≤ n`,
`2 ^ s * C(k * n, s) * C(n, 5s) * C(5s, 8)^s ≤ C(n, 8)^s`. -/
theorem absrwMul_counting_step_bound {k C n s : Nat} (hk : 1 ≤ k) (hC : 182250 * k ≤ C * C)
    (hs : 1 ≤ s) (hr : C * s ≤ n) :
    2 ^ s * Nat.choose (k * n) s * Nat.choose n (5 * s) * (Nat.choose (5 * s) 8) ^ s ≤
      (Nat.choose n 8) ^ s := by
  have hn : 1 ≤ n := by
    have hCk : 1 ≤ C := by
      rcases Nat.eq_zero_or_pos C with rfl | hpos
      · exfalso; omega
      · exact hpos
    have := Nat.mul_le_mul hCk hs
    omega
  have h5s : 5 * s ≤ n := by
    have hC5 : 5 ≤ C := by
      by_contra hlt
      have : C * C ≤ 16 := by nlinarith
      omega
    exact Nat.le_trans (Nat.mul_le_mul_right s hC5) hr
  have hpos : 0 < n ^ (8 * s) * s ^ s * (5 * s) ^ (5 * s) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos hs)) (Nat.pow_pos (by omega))
  have hratio : (Nat.choose (5 * s) 8) ^ s * n ^ (8 * s) ≤
      (5 * s) ^ (8 * s) * (Nat.choose n 8) ^ s := by
    have hp := Nat.pow_le_pow_left (choose_mul_pow_le_choose h5s 8) s
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hp
    exact hp
  have hc1 : Nat.choose (k * n) s * s ^ s ≤ (3 * k * n) ^ s := by
    have := choose_mul_self_pow_le (k * n) s
    have heq : 3 * (k * n) = 3 * k * n := by ring
    rwa [heq] at this
  have hc2 : Nat.choose n (5 * s) * (5 * s) ^ (5 * s) ≤ (3 * n) ^ (5 * s) :=
    choose_mul_self_pow_le n (5 * s)
  have hconst : (182250 * k) * s ^ 2 ≤ n ^ 2 := by
    calc (182250 * k) * s ^ 2 ≤ (C * C) * (s * s) := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hC
      _ = (C * s) * (C * s) := by ring
      _ ≤ n * n := Nat.mul_le_mul hr hr
      _ = n ^ 2 := (Nat.pow_two n).symm
  have hcore : (6 * k) * 3 ^ 5 * 5 ^ 8 * n ^ 6 * s ^ 8 ≤ 5 ^ 5 * n ^ 8 * s ^ 6 := by
    have h1 : (6 * k) * 3 ^ 5 * 5 ^ 8 * n ^ 6 * s ^ 8 =
        ((182250 * k) * s ^ 2) * (5 ^ 5 * n ^ 6 * s ^ 6) := by ring
    have h2 : 5 ^ 5 * n ^ 8 * s ^ 6 = n ^ 2 * (5 ^ 5 * n ^ 6 * s ^ 6) := by ring
    rw [h1, h2]
    exact Nat.mul_le_mul_right _ hconst
  have hcore_pow := Nat.pow_le_pow_left hcore s
  have hL_pow : 2 ^ s * (3 * k * n) ^ s * (3 * n) ^ (5 * s) * (5 * s) ^ (8 * s) =
      ((6 * k) * 3 ^ 5 * 5 ^ 8 * n ^ 6 * s ^ 8) ^ s := by
    have h3n : (3 * n) ^ (5 * s) = ((3 * n) ^ 5) ^ s := Nat.pow_mul (3 * n) 5 s
    have h5sp : (5 * s) ^ (8 * s) = ((5 * s) ^ 8) ^ s := Nat.pow_mul (5 * s) 8 s
    rw [h3n, h5sp, ← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow]
    congr 1; ring
  have hR_pow : (5 ^ 5 * n ^ 8 * s ^ 6) ^ s = n ^ (8 * s) * s ^ s * (5 * s) ^ (5 * s) := by
    have h5sp : (5 * s) ^ (5 * s) = ((5 * s) ^ 5) ^ s := Nat.pow_mul (5 * s) 5 s
    have hn8 : n ^ (8 * s) = (n ^ 8) ^ s := Nat.pow_mul n 8 s
    rw [h5sp, hn8, ← Nat.mul_pow, ← Nat.mul_pow]
    congr 1; ring
  have hfull :
      (2 ^ s * Nat.choose (k * n) s * Nat.choose n (5 * s) * (Nat.choose (5 * s) 8) ^ s) *
        (n ^ (8 * s) * s ^ s * (5 * s) ^ (5 * s)) ≤
      (Nat.choose n 8) ^ s * (n ^ (8 * s) * s ^ s * (5 * s) ^ (5 * s)) := by
    calc (2 ^ s * Nat.choose (k * n) s * Nat.choose n (5 * s) * (Nat.choose (5 * s) 8) ^ s) *
            (n ^ (8 * s) * s ^ s * (5 * s) ^ (5 * s))
        = 2 ^ s * (Nat.choose (k * n) s * s ^ s) * (Nat.choose n (5 * s) * (5 * s) ^ (5 * s)) *
            ((Nat.choose (5 * s) 8) ^ s * n ^ (8 * s)) := by ring
      _ ≤ 2 ^ s * (3 * k * n) ^ s * (3 * n) ^ (5 * s) * ((5 * s) ^ (8 * s) * (Nat.choose n 8) ^ s) := by
            apply Nat.mul_le_mul
            · apply Nat.mul_le_mul
              · exact Nat.mul_le_mul_left _ hc1
              · exact hc2
            · exact hratio
      _ = (2 ^ s * (3 * k * n) ^ s * (3 * n) ^ (5 * s) * (5 * s) ^ (8 * s)) * (Nat.choose n 8) ^ s := by
            ring
      _ = ((6 * k) * 3 ^ 5 * 5 ^ 8 * n ^ 6 * s ^ 8) ^ s * (Nat.choose n 8) ^ s := by rw [hL_pow]
      _ ≤ (5 ^ 5 * n ^ 8 * s ^ 6) ^ s * (Nat.choose n 8) ^ s := Nat.mul_le_mul_right _ hcore_pow
      _ = (Nat.choose n 8) ^ s * (n ^ (8 * s) * s ^ s * (5 * s) ^ (5 * s)) := by
            rw [hR_pow, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hfull hpos

/-- **4×-Stretching Counting Inequality (`absrw4x_counting_step_bound`):**
for `1 ≤ s` and `854 * s ≤ n`,
`2 ^ s * C(4n, s) * C(n, 5s) * C(5s, 8)^s ≤ C(n, 8)^s`. -/
theorem absrw4x_counting_step_bound {n s : Nat} (hs : 1 ≤ s) (hr : 854 * s ≤ n) :
    2 ^ s * Nat.choose (4 * n) s * Nat.choose n (5 * s) * (Nat.choose (5 * s) 8) ^ s ≤
      (Nat.choose n 8) ^ s :=
  absrwMul_counting_step_bound (k := 4) (C := 854) (by decide) (by decide) hs hr

private theorem memBool_iff_local {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with h1 | h2
        · exact (of_decide_eq_true h1) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp h2)
      · intro h
        rcases List.mem_cons.mp h with rfl | h2
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr h2))

private theorem filter_or_len_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.filter_cons]
      cases p x <;> cases q x <;> simp <;> omega

private theorem filter_any_len_le {α β : Type} (l : List α) (ps : List β) (f : β → α → Bool) :
    (l.filter (fun x => ps.any (fun p => f p x))).length ≤
      (ps.map (fun p => (l.filter (f p)).length)).sum := by
  induction ps with
  | nil =>
      simp only [List.any_nil, List.map_nil, List.sum_nil]
      have h0 : ∀ (xs : List α), (xs.filter (fun _ => false)).length = 0 := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => exact ih
      rw [h0 l]
  | cons p ps ih =>
      simp only [List.any_cons, List.map_cons, List.sum_cons]
      exact Nat.le_trans (filter_or_len_le l (f p) (fun x => ps.any (fun q => f q x)))
        (Nat.add_le_add_left ih _)

private theorem sum_const_le_local {α : Type} (l : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      omega

private theorem list_sum_map_mul_right_local {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map f).sum * c = (l.map (fun x => f x * c)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]

private theorem list_sum_map_le_local {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem list_range_succ_cons_local (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  cases i <;> simp

private theorem geom_pow2_sum_lt_local (r : Nat) :
    ((List.range r).map fun s0 => 2 ^ (r - (s0 + 1))).sum < 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [list_range_succ_cons_local, List.map_cons, List.sum_cons, List.map_map, Nat.add_sub_cancel]
      have hmap : (List.range r).map ((fun s0 => 2 ^ (r + 1 - (s0 + 1))) ∘ (· + 1)) =
          (List.range r).map (fun s0 => 2 ^ (r - (s0 + 1))) := by
        refine List.map_congr_left fun s0 _ => ?_
        simp only [Function.comp]
        congr 1; omega
      rw [hmap, Nat.pow_succ 2 r]
      omega

private theorem allPosOk_eq_all_I_local {α : Type} (p : α → Bool) {m : Nat} (I : List (Fin m))
    (rows : List α) (hlen : rows.length = m) :
    allPosOk p m (fun idx => memBool idx (I.map Fin.val)) rows =
      I.all (fun i => match rows[i.val]? with | some r => p r | none => false) := by
  suffices hgen : ∀ (k : Nat) (xs : List α) (S : List Nat),
      xs.length = k →
      allPosOk p k (fun idx => memBool idx S) xs =
        (List.range k).all (fun idx =>
          if memBool idx S = true then
            match xs[idx]? with | some r => p r | none => false
          else true) by
    rw [hgen m rows (I.map Fin.val) hlen]
    cases hL : (List.range m).all (fun idx =>
        if memBool idx (I.map Fin.val) = true then
          match rows[idx]? with | some r => p r | none => false
        else true) with
    | true =>
        symm; rw [List.all_eq_true] at hL ⊢
        intro i hi
        have hmem : memBool i.val (I.map Fin.val) = true :=
          memBool_iff_local.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)
        have hri := hL i.val (List.mem_range.mpr i.isLt)
        rw [hmem] at hri; simpa using hri
    | false =>
        symm; refine Bool.eq_false_iff.mpr fun hR => ?_
        have hT : (List.range m).all (fun idx =>
            if memBool idx (I.map Fin.val) = true then
              match rows[idx]? with | some r => p r | none => false
            else true) = true := by
          rw [List.all_eq_true]
          intro idx _
          cases hm : memBool idx (I.map Fin.val) with
          | false => rfl
          | true =>
              simp only [↓reduceIte]
              obtain ⟨i, hi, hival⟩ := List.mem_map.mp (memBool_iff_local.mp hm)
              rw [← hival]; exact List.all_eq_true.mp hR i hi
        rw [hT] at hL; cases hL
  intro k
  induction k with
  | zero => intro xs S _; simp [allPosOk]
  | succ k ih =>
      intro xs S hxs
      cases xs with
      | nil => cases hxs
      | cons x xs' =>
          have hxs' : xs'.length = k := Nat.succ.inj hxs
          let S' := S.filterMap (fun t => match t with | 0 => none | u + 1 => some u)
          have hshift : ∀ idx : Nat, memBool (idx + 1) S = memBool idx S' := by
            intro idx
            cases h1 : memBool (idx + 1) S with
            | true =>
                symm; exact memBool_iff_local.mpr
                  (List.mem_filterMap.mpr ⟨idx + 1, memBool_iff_local.mp h1, rfl⟩)
            | false =>
                symm; refine Bool.eq_false_iff.mpr fun h2 => ?_
                obtain ⟨t, ht, hteq⟩ := List.mem_filterMap.mp (memBool_iff_local.mp h2)
                cases t with
                | zero => cases hteq
                | succ u =>
                    have hu : u = idx := Option.some.inj hteq
                    subst hu
                    have := memBool_iff_local.mpr ht
                    rw [h1] at this; cases this
          have hfn : (fun idx => memBool (idx + 1) S) = (fun idx => memBool idx S') :=
            funext hshift
          rw [allPosOk, hfn, ih xs' S' hxs', list_range_succ_cons_local, List.all_cons, List.all_map]
          congr 1; congr 1; funext idx
          simp only [Function.comp, List.getElem?_cons_succ, hshift idx]

private theorem countMask_fin_nodup_local {m : Nat} (I : List (Fin m)) (hnd : I.Nodup) :
    countMask m (fun idx => memBool idx (I.map Fin.val)) = I.length := by
  suffices hgen : ∀ (k : Nat) (S : List Nat), S.Nodup → (∀ t ∈ S, t < k) →
      countMask k (fun idx => memBool idx S) = S.length by
    have hnd_map : (I.map Fin.val).Nodup := hnd.map fun a b hab => Fin.ext hab
    have hlt_map : ∀ t ∈ I.map Fin.val, t < m := fun t ht => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; exact i.isLt
    rw [hgen m (I.map Fin.val) hnd_map hlt_map, List.length_map]
  intro k
  induction k with
  | zero =>
      intro S _ hlt
      cases S with
      | nil => rfl
      | cons t _ => exact False.elim (Nat.not_lt_zero t (hlt t List.mem_cons_self))
  | succ k ih =>
      intro S hndS hltS
      let S' := S.filterMap (fun t => match t with | 0 => none | u + 1 => some u)
      have hshift : (fun idx => memBool (idx + 1) S) = (fun idx => memBool idx S') := by
        funext idx
        cases h1 : memBool (idx + 1) S with
        | true =>
            symm; exact memBool_iff_local.mpr
              (List.mem_filterMap.mpr ⟨idx + 1, memBool_iff_local.mp h1, rfl⟩)
        | false =>
            symm; refine Bool.eq_false_iff.mpr fun h2 => ?_
            obtain ⟨t, ht, hteq⟩ := List.mem_filterMap.mp (memBool_iff_local.mp h2)
            cases t with
            | zero => cases hteq
            | succ u =>
                have hu : u = idx := Option.some.inj hteq
                subst hu
                have := memBool_iff_local.mpr ht; rw [h1] at this; cases this
      have hndS' : S'.Nodup := by
        dsimp only [S']; clear hshift hltS
        induction S with
        | nil => exact List.nodup_nil
        | cons x xs ihs =>
            obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hndS
            cases x with
            | zero => exact ihs hxs_nd
            | succ u =>
                dsimp only [List.filterMap]
                refine List.nodup_cons.mpr ⟨fun hm => ?_, ihs hxs_nd⟩
                obtain ⟨t, ht, hteq⟩ := List.mem_filterMap.mp hm
                cases t with
                | zero => cases hteq
                | succ v =>
                    have hv : v = u := Option.some.inj hteq
                    subst hv; exact hx_nin ht
      have hltS' : ∀ t ∈ S', t < k := by
        intro t ht
        obtain ⟨x, hx, hxeq⟩ := List.mem_filterMap.mp ht
        cases x with
        | zero => cases hxeq
        | succ u =>
            have hu : u = t := Option.some.inj hxeq
            subst hu; have := hltS (u + 1) hx; omega
      have hlen_split : (if memBool 0 S = true then 1 else 0) + S'.length = S.length := by
        clear hshift hltS hndS' hltS'; dsimp only [S']
        induction S with
        | nil => rfl
        | cons x xs ihs =>
            obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hndS
            have ih' := ihs hxs_nd
            cases x with
            | zero =>
                have h0in : memBool 0 (0 :: xs) = true := memBool_iff_local.mpr List.mem_cons_self
                have h0nin : memBool 0 xs = false :=
                  Bool.eq_false_iff.mpr fun hm => hx_nin (memBool_iff_local.mp hm)
                rw [h0nin] at ih'
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at ih'
                rw [h0in]; dsimp only [List.filterMap]; rw [List.length_cons, ih']
                simp only [↓reduceIte]; omega
            | succ u =>
                have h0eq : memBool 0 ((u + 1) :: xs) = memBool 0 xs := by
                  dsimp only [memBool, List.any_cons]; simp
                rw [h0eq]; dsimp only [List.filterMap]; rw [List.length_cons, List.length_cons]; omega
      rw [countMask, hshift, ih S' hndS' hltS', hlen_split]

/-- Boolean check that a `(k * n)`-row tuple fails vertex expansion `5` up to size `n / C`. -/
def isBadExpanderMulRows (k C n : Nat) (rows : List (List (Fin n))) : Bool :=
  let r := n / C
  (List.range r).any fun s0 =>
    let s := s0 + 1
    (subsetsOfLen s (List.finRange (k * n))).any fun I =>
      (subsetsOfLen (5 * s) (List.finRange n)).any fun J =>
        I.all fun i => match rows[i.val]? with
          | some row => row.all fun j => memBool j J
          | none => false

/-- **Unconditional Finite-Counting Existence of `(k * n) × n` Expanders:**
for `1 ≤ k`, `182250 * k ≤ C * C`, and `8 ≤ n`, there exists a `(k * n)`-tuple of `8`-subsets
with `isBadExpanderMulRows k C n rows = false`. -/
theorem exists_good_expanderMul_rows (k C n : Nat) (hk : 1 ≤ k) (hC : 182250 * k ≤ C * C)
    (hn : 8 ≤ n) :
    ∃ rows ∈ allTuples (subsetsOfLen 8 (List.finRange n)) (k * n),
      isBadExpanderMulRows k C n rows = false := by
  let U := subsetsOfLen 8 (List.finRange n)
  let allG := allTuples U (k * n)
  let r := n / C
  have hU_len : U.length = Nat.choose n 8 := by
    dsimp only [U]; rw [subsetsOfLen_length, List.length_finRange]
  have hall_len : allG.length = (Nat.choose n 8) ^ (k * n) := by
    dsimp only [allG]; rw [allTuples_length, hU_len]
  have hbad_lt : (allG.filter (isBadExpanderMulRows k C n)).length < allG.length := by
    let levelPred : Nat → List (List (Fin n)) → Bool := fun s0 rows =>
      let s := s0 + 1
      (subsetsOfLen s (List.finRange (k * n))).any fun I =>
        (subsetsOfLen (5 * s) (List.finRange n)).any fun J =>
          I.all fun i => match rows[i.val]? with
            | some row => row.all fun j => memBool j J
            | none => false
    have h1 : (allG.filter (isBadExpanderMulRows k C n)).length ≤
        ((List.range r).map fun s0 => (allG.filter (levelPred s0)).length).sum :=
      filter_any_len_le allG (List.range r) levelPred
    have hlevel : ∀ s0 ∈ List.range r,
        2 ^ (s0 + 1) * (allG.filter (levelPred s0)).length ≤ allG.length := by
      intro s0 hs0
      have hs0_lt : s0 < r := List.mem_range.mp hs0
      let s := s0 + 1
      have hs_pos : 1 ≤ s := Nat.succ_pos s0
      have hC0 : 0 < C := by
        rcases Nat.eq_zero_or_pos C with rfl | hpos
        · exfalso; omega
        · exact hpos
      have hCr : C * s ≤ n := by
        have h1 : s ≤ n / C := hs0_lt
        have h2 : C * (n / C) ≤ n := Nat.mul_div_le n C
        exact Nat.le_trans (Nat.mul_le_mul_left C h1) h2
      have hsub1 := filter_any_len_le allG (subsetsOfLen s (List.finRange (k * n)))
        (fun I rows => (subsetsOfLen (5 * s) (List.finRange n)).any fun J =>
          I.all fun i => match rows[i.val]? with
            | some row => row.all fun j => memBool j J
            | none => false)
      have hperI : ∀ I ∈ subsetsOfLen s (List.finRange (k * n)),
          (allG.filter (fun rows =>
            (subsetsOfLen (5 * s) (List.finRange n)).any fun J =>
              I.all fun i => match rows[i.val]? with
                | some row => row.all fun j => memBool j J
                | none => false)).length ≤
          Nat.choose n (5 * s) * ((Nat.choose (5 * s) 8) ^ s * (Nat.choose n 8) ^ (k * n - s)) := by
        intro I hI
        obtain ⟨hI_len, hI_sub⟩ := (mem_subsetsOfLen_iff s (List.finRange (k * n)) I).mp hI
        have hI_nd : I.Nodup := (List.nodup_finRange (k * n)).sublist hI_sub
        have hsub2 := filter_any_len_le allG (subsetsOfLen (5 * s) (List.finRange n))
          (fun J rows => I.all fun i => match rows[i.val]? with
            | some row => row.all fun j => memBool j J
            | none => false)
        have hperJ : ∀ J ∈ subsetsOfLen (5 * s) (List.finRange n),
            (allG.filter (fun rows => I.all fun i => match rows[i.val]? with
              | some row => row.all fun j => memBool j J
              | none => false)).length ≤
            (Nat.choose (5 * s) 8) ^ s * (Nat.choose n 8) ^ (k * n - s) := by
          intro J hJ
          obtain ⟨hJ_len, hJ_sub⟩ := (mem_subsetsOfLen_iff (5 * s) (List.finRange n) J).mp hJ
          let pJ : List (Fin n) → Bool := fun row => row.all fun j => memBool j J
          have hfeq : allG.filter (fun rows => I.all fun i => match rows[i.val]? with
                | some row => pJ row | none => false) =
              allG.filter (allPosOk pJ (k * n) (fun idx => memBool idx (I.map Fin.val))) := by
            refine List.filter_congr fun rows hrows => ?_
            have hrl := ((mem_allTuples_iff U (k * n) rows).mp hrows).1
            rw [allPosOk_eq_all_I_local pJ I rows hrl]
            congr 1; funext i; cases rows[i.val]? <;> rfl
          rw [hfeq]
          have hcnt := count_tuples_restricted U pJ (k * n) (fun idx => memBool idx (I.map Fin.val))
          rw [countMask_fin_nodup_local I hI_nd, hI_len, hU_len] at hcnt
          rw [hcnt]
          have hfp := filter_subsets_in_J_le n 8 J hJ_sub
          rw [hJ_len] at hfp
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfp s)
        have hsumJ := sum_const_le_local (subsetsOfLen (5 * s) (List.finRange n)) _ _ hperJ
        rw [subsetsOfLen_length, List.length_finRange] at hsumJ
        exact Nat.le_trans hsub2 hsumJ
      have hsumI := sum_const_le_local (subsetsOfLen s (List.finRange (k * n))) _ _ hperI
      rw [subsetsOfLen_length, List.length_finRange] at hsumI
      have htot := Nat.le_trans hsub1 hsumI
      have hs_le_kn : s ≤ k * n := by
        have hk_ge1 : k ≥ 1 := hk
        have : s ≤ n := by nlinarith
        nlinarith
      have hpow_split : (Nat.choose n 8) ^ (k * n) =
          (Nat.choose n 8) ^ s * (Nat.choose n 8) ^ (k * n - s) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hs_le_kn]
      have hstep := absrwMul_counting_step_bound hk hC hs_pos hCr
      calc 2 ^ s * (allG.filter (levelPred s0)).length
          ≤ 2 ^ s * (Nat.choose (k * n) s *
              (Nat.choose n (5 * s) *
                ((Nat.choose (5 * s) 8) ^ s * (Nat.choose n 8) ^ (k * n - s)))) :=
              Nat.mul_le_mul_left _ htot
        _ = (2 ^ s * Nat.choose (k * n) s * Nat.choose n (5 * s) *
              (Nat.choose (5 * s) 8) ^ s) * (Nat.choose n 8) ^ (k * n - s) := by ring
        _ ≤ (Nat.choose n 8) ^ s * (Nat.choose n 8) ^ (k * n - s) :=
              Nat.mul_le_mul_right _ hstep
        _ = allG.length := by rw [← hpow_split, ← hall_len]
    have hmul_sum : 2 ^ r * (allG.filter (isBadExpanderMulRows k C n)).length < 2 ^ r * allG.length := by
      have h2 := Nat.mul_le_mul_right (2 ^ r) h1
      rw [list_sum_map_mul_right_local (2 ^ r)] at h2
      have hterm : ∀ s0 ∈ List.range r,
          (allG.filter (levelPred s0)).length * 2 ^ r ≤
            2 ^ (r - (s0 + 1)) * allG.length := by
        intro s0 hs0
        have hs0_lt : s0 < r := List.mem_range.mp hs0
        have hpow2 : 2 ^ r = 2 ^ (r - (s0 + 1)) * 2 ^ (s0 + 1) := by
          rw [← Nat.pow_add, Nat.sub_add_cancel hs0_lt]
        rw [Nat.mul_comm, hpow2, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (hlevel s0 hs0)
      have h3 := list_sum_map_le_local (List.range r)
        (fun s0 => (allG.filter (levelPred s0)).length * 2 ^ r)
        (fun s0 => 2 ^ (r - (s0 + 1)) * allG.length)
        hterm
      have h3' := Nat.le_trans h2 h3
      have hmulr : ((List.range r).map fun s0 => 2 ^ (r - (s0 + 1)) * allG.length).sum =
          ((List.range r).map fun s0 => 2 ^ (r - (s0 + 1))).sum * allG.length := by
        symm; exact list_sum_map_mul_right_local allG.length (List.range r) _
      rw [hmulr] at h3'
      have hall_pos : 0 < allG.length := by rw [hall_len]; exact Nat.pow_pos (Nat.choose_pos hn)
      have hfinal := Nat.lt_of_le_of_lt h3'
        (Nat.mul_lt_mul_of_pos_right (geom_pow2_sum_lt_local r) hall_pos)
      rwa [Nat.mul_comm _ (2 ^ r)] at hfinal
    exact Nat.lt_of_mul_lt_mul_left hmul_sum
  have hneg : ∃ rows ∈ allG, isBadExpanderMulRows k C n rows = false := by
    by_contra hnone
    have hall_true : ∀ rows ∈ allG, isBadExpanderMulRows k C n rows = true := fun rows hr => by
      cases hb : isBadExpanderMulRows k C n rows with
      | true => rfl
      | false => exact False.elim (hnone ⟨rows, hr, hb⟩)
    have hfeq : allG.filter (isBadExpanderMulRows k C n) = allG :=
      List.filter_eq_self.mpr hall_true
    rw [hfeq] at hbad_lt
    exact Nat.lt_irrefl _ hbad_lt
  exact hneg

/-- Computable canonical `(k * n)`-row list of `8`-subsets of `Fin n`. -/
def canonicalExpanderMulRows (k C n : Nat) : List (List (Fin n)) :=
  match (allTuples (subsetsOfLen 8 (List.finRange n)) (k * n)).find?
      (fun rows => !(isBadExpanderMulRows k C n rows)) with
  | some rows => rows
  | none => List.replicate (k * n) ((List.finRange n).take 8)

/-- `canonicalExpanderMulRows k C n` lies in `allTuples` and passes `isBadExpanderMulRows`. -/
theorem canonicalExpanderMulRows_spec (k C n : Nat) (hk : 1 ≤ k) (hC : 182250 * k ≤ C * C)
    (hn : 8 ≤ n) :
    canonicalExpanderMulRows k C n ∈ allTuples (subsetsOfLen 8 (List.finRange n)) (k * n) ∧
    isBadExpanderMulRows k C n (canonicalExpanderMulRows k C n) = false := by
  dsimp only [canonicalExpanderMulRows]
  cases hf : (allTuples (subsetsOfLen 8 (List.finRange n)) (k * n)).find?
      (fun rows => !(isBadExpanderMulRows k C n rows)) with
  | some rows =>
      have hmem := List.mem_of_find?_eq_some hf
      have hok := List.find?_some hf
      have hfalse : isBadExpanderMulRows k C n rows = false := by
        cases hb : isBadExpanderMulRows k C n rows with
        | false => rfl
        | true => rw [hb] at hok; cases hok
      exact ⟨hmem, hfalse⟩
  | none =>
      exfalso
      obtain ⟨rows, hmem, hfalse⟩ := exists_good_expanderMul_rows k C n hk hC hn
      have h1 := List.find?_eq_none.mp hf rows hmem
      simp [hfalse] at h1

/-- **Parameterized Stretching Boundary-Expander Matrix (`explicitExpanderMatMul`):**
a `(k * n) × n` binary matrix over `𝔽₂` with exact row weight `8` and `(n / C, 2)`-boundary
expansion whenever `1 ≤ k`, `182250 * k ≤ C * C`, and `8 ≤ n`. -/
def explicitExpanderMatMul (k C n : Nat) : F2Matrix (k * n) n :=
  let rows := canonicalExpanderMulRows k C n
  fun i j => memBool j (rows.getD i.val [])

/-- Exact `rowSupport` of `explicitExpanderMatMul k C n`. -/
theorem rowSupport_explicitExpanderMatMul (k C n : Nat) (hk : 1 ≤ k) (hC : 182250 * k ≤ C * C)
    (hn : 8 ≤ n) (i : Fin (k * n)) :
    rowSupport (explicitExpanderMatMul k C n) i = (canonicalExpanderMulRows k C n).getD i.val [] := by
  obtain ⟨hmem, _⟩ := canonicalExpanderMulRows_spec k C n hk hC hn
  obtain ⟨hlen, hall⟩ := (mem_allTuples_iff _ _ _).mp hmem
  have hilt : i.val < (canonicalExpanderMulRows k C n).length := by rw [hlen]; exact i.isLt
  have hrow_in : (canonicalExpanderMulRows k C n).getD i.val [] ∈
      subsetsOfLen 8 (List.finRange n) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
    exact hall _ (List.getElem_mem hilt)
  obtain ⟨_, hsub⟩ := (mem_subsetsOfLen_iff 8 (List.finRange n) _).mp hrow_in
  have hfilter_eq : ∀ {l r : List (Fin n)}, l.Nodup → r.Sublist l →
      l.filter (fun j => memBool j r) = r := by
    intro l r hnd hsr
    induction hsr with
    | slnil => rfl
    | cons a hsr' ih =>
        obtain ⟨ha_nin, hl'_nd⟩ := List.nodup_cons.mp hnd
        rw [List.filter_cons]
        have hnin : memBool a _ = false :=
          Bool.eq_false_iff.mpr fun hm => ha_nin (hsr'.subset (memBool_iff_local.mp hm))
        rw [hnin]; exact ih hl'_nd
    | @cons_cons l₁ l₂ a hsr' ih =>
        obtain ⟨ha_nin, hl'_nd⟩ := List.nodup_cons.mp hnd
        rw [List.filter_cons]
        have hin : memBool a (a :: l₁) = true := memBool_iff_local.mpr List.mem_cons_self
        rw [hin]; simp only [↓reduceIte]; congr 1
        have hcongr : ∀ x ∈ l₂, memBool x (a :: l₁) = memBool x l₁ := fun x hx => by
          have hne : x ≠ a := fun h => ha_nin (h ▸ hx)
          dsimp only [memBool, List.any_cons]
          rw [decide_eq_false hne, Bool.false_or]
        rw [List.filter_congr hcongr]; exact ih hl'_nd
  exact hfilter_eq (List.nodup_finRange n) hsub

/-- Every row of `explicitExpanderMatMul k C n` has exact Hamming weight `8`. -/
theorem explicitExpanderMatMul_exactRowWeight (k C n : Nat) (hk : 1 ≤ k)
    (hC : 182250 * k ≤ C * C) (hn : 8 ≤ n) :
    HasExactRowWeight (explicitExpanderMatMul k C n) 8 := by
  intro i
  rw [rowSupport_explicitExpanderMatMul k C n hk hC hn i]
  obtain ⟨hmem, _⟩ := canonicalExpanderMulRows_spec k C n hk hC hn
  obtain ⟨hlen, hall⟩ := (mem_allTuples_iff _ _ _).mp hmem
  have hilt : i.val < (canonicalExpanderMulRows k C n).length := by rw [hlen]; exact i.isLt
  have hrow_in : (canonicalExpanderMulRows k C n).getD i.val [] ∈
      subsetsOfLen 8 (List.finRange n) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
    exact hall _ (List.getElem_mem hilt)
  exact ((mem_subsetsOfLen_iff 8 (List.finRange n) _).mp hrow_in).1

/-- Vertex expansion `5` up to `n / C` for `explicitExpanderMatMul k C n`. -/
theorem explicitExpanderMatMul_vertex_expander (k C n : Nat) (hk : 1 ≤ k)
    (hC : 182250 * k ≤ C * C) (hn : 8 ≤ n) :
    IsVertexExpander (explicitExpanderMatMul k C n) (n / C) 5 := by
  intro I hnd hlen
  by_cases hI0 : I.length = 0
  · rw [hI0]; exact Nat.zero_le _
  · by_contra hlt
    have hnb_le : (neighbors (explicitExpanderMatMul k C n) I).length ≤ 5 * I.length := by omega
    let s := I.length
    have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hI0
    have hs_lt : s - 1 < n / C := by omega
    let Ic := (List.finRange (k * n)).filter (fun i => memBool i I)
    have hIc_mem : ∀ i : Fin (k * n), i ∈ Ic ↔ i ∈ I := fun i => by
      simp only [Ic, List.mem_filter, List.mem_finRange, true_and, memBool_iff_local]
    have hIc_nd : Ic.Nodup := (List.nodup_finRange (k * n)).filter _
    have hIc_len : Ic.length = s :=
      Nat.le_antisymm
        (nodup_length_le_of_subset hIc_nd fun i hi => (hIc_mem i).mp hi)
        (nodup_length_le_of_subset hnd fun i hi => (hIc_mem i).mpr hi)
    have hIc_in : Ic ∈ subsetsOfLen s (List.finRange (k * n)) :=
      (mem_subsetsOfLen_iff s (List.finRange (k * n)) Ic).mpr ⟨hIc_len, List.filter_sublist⟩
    let nb := neighbors (explicitExpanderMatMul k C n) I
    have hnb_nd : nb.Nodup := neighbors_nodup (explicitExpanderMatMul k C n) I
    let comp := (List.finRange n).filter (fun j => !memBool j nb)
    have hcomp_nd : comp.Nodup := (List.nodup_finRange n).filter _
    have hcomp_len : comp.length = n - nb.length := by
      have hnb_f : ((List.finRange n).filter (fun j => memBool j nb)).length = nb.length :=
        Nat.le_antisymm
          (nodup_length_le_of_subset ((List.nodup_finRange n).filter _) fun j hj =>
            memBool_iff_local.mp (List.mem_filter.mp hj).2)
          (nodup_length_le_of_subset hnb_nd fun j hj =>
            List.mem_filter.mpr ⟨List.mem_finRange j, memBool_iff_local.mpr hj⟩)
      have htot : ∀ (l : List (Fin n)) (p : Fin n → Bool),
          (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
        intro l p
        induction l with
        | nil => rfl
        | cons x xs ih =>
            rw [List.filter_cons, List.filter_cons]
            cases p x <;> simp <;> omega
      have ht := htot (List.finRange n) (fun j => memBool j nb)
      rw [hnb_f, List.length_finRange] at ht
      dsimp only [comp]; omega
    have h5s_le_n : 5 * s ≤ n := by
      have hC0 : 0 < C := by
        rcases Nat.eq_zero_or_pos C with rfl | hpos
        · exfalso; omega
        · exact hpos
      have hC5 : 5 ≤ C := by
        by_contra hlt5
        have : C * C ≤ 16 := by nlinarith
        omega
      have h1 : s ≤ n / C := hlen
      have h2 : C * (n / C) ≤ n := Nat.mul_div_le n C
      exact Nat.le_trans (Nat.mul_le_mul_right s hC5) (Nat.le_trans (Nat.mul_le_mul_left C h1) h2)
    let extra := comp.take (5 * s - nb.length)
    have hextra_len : extra.length = 5 * s - nb.length := by
      dsimp only [extra]; rw [List.length_take, hcomp_len]; omega
    have hraw_nd : (nb ++ extra).Nodup := by
      refine List.nodup_append.mpr ⟨hnb_nd, hcomp_nd.sublist (List.take_sublist _ _),
        fun a ha b hb hab => ?_⟩
      subst hab
      have hbc : a ∈ comp := (List.take_sublist _ _).subset hb
      have hnf := (List.mem_filter.mp hbc).2
      have htf := memBool_iff_local.mpr ha
      rw [htf] at hnf; cases hnf
    let J := (List.finRange n).filter (fun j => memBool j (nb ++ extra))
    have hJ_mem : ∀ j : Fin n, j ∈ J ↔ j ∈ nb ++ extra := fun j => by
      simp only [J, List.mem_filter, List.mem_finRange, true_and, memBool_iff_local]
    have hJ_nd : J.Nodup := (List.nodup_finRange n).filter _
    have hJ_len : J.length = 5 * s := by
      have heq : J.length = (nb ++ extra).length :=
        Nat.le_antisymm
          (nodup_length_le_of_subset hJ_nd fun j hj => (hJ_mem j).mp hj)
          (nodup_length_le_of_subset hraw_nd fun j hj => (hJ_mem j).mpr hj)
      have hnb_le' : nb.length ≤ 5 * s := hnb_le
      rw [heq, List.length_append, hextra_len]; omega
    have hJ_in : J ∈ subsetsOfLen (5 * s) (List.finRange n) :=
      (mem_subsetsOfLen_iff (5 * s) (List.finRange n) J).mpr ⟨hJ_len, List.filter_sublist⟩
    obtain ⟨hmem_rows, hbad_false⟩ := canonicalExpanderMulRows_spec k C n hk hC hn
    obtain ⟨hlen_rows, _⟩ := (mem_allTuples_iff _ _ _).mp hmem_rows
    have hbad_true : isBadExpanderMulRows k C n (canonicalExpanderMulRows k C n) = true := by
      dsimp only [isBadExpanderMulRows]
      rw [List.any_eq_true]
      refine ⟨s - 1, List.mem_range.mpr hs_lt, ?_⟩
      have hs_eq : s - 1 + 1 = s := by omega
      simp only [hs_eq]
      rw [List.any_eq_true]
      refine ⟨Ic, hIc_in, ?_⟩
      rw [List.any_eq_true]
      refine ⟨J, hJ_in, ?_⟩
      rw [List.all_eq_true]
      intro i hi
      have hiI : i ∈ I := (hIc_mem i).mp hi
      have hilt : i.val < (canonicalExpanderMulRows k C n).length := by rw [hlen_rows]; exact i.isLt
      rw [List.getElem?_eq_getElem hilt, List.all_eq_true]
      intro j hj
      have hj_row : j ∈ (canonicalExpanderMulRows k C n).getD i.val [] := by
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
      have hAij : explicitExpanderMatMul k C n i j = true := by
        dsimp only [explicitExpanderMatMul]
        exact memBool_iff_local.mpr hj_row
      have hj_nb : j ∈ nb := (mem_neighbors_iff (explicitExpanderMatMul k C n) I j).mpr ⟨i, hiI, hAij⟩
      exact memBool_iff_local.mpr ((hJ_mem j).mpr (List.mem_append_left extra hj_nb))
    rw [hbad_false] at hbad_true
    cases hbad_true

/-- **Unconditional Boundary Expansion of `explicitExpanderMatMul k C n`:**
`(n / C, 2)`-unique-neighbor boundary expansion for every `n ≥ 8`. -/
theorem explicitExpanderMatMul_boundary_expander (k C n : Nat) (hk : 1 ≤ k)
    (hC : 182250 * k ≤ C * C) (hn : 8 ≤ n) :
    IsBoundaryExpander (explicitExpanderMatMul k C n) (n / C) 2 :=
  vertexExpander_to_boundaryExpander (explicitExpanderMatMul k C n)
    (fun i => Nat.le_of_eq (explicitExpanderMatMul_exactRowWeight k C n hk hC hn i))
    (explicitExpanderMatMul_vertex_expander k C n hk hC hn)

/-- Combined `(n / C, 8, 2)`-expander `NW` design certificate for `explicitExpanderMatMul k C n`. -/
theorem explicitExpanderMatMul_isExpanderNWDesign (k C n : Nat) (hk : 1 ≤ k)
    (hC : 182250 * k ≤ C * C) (hn : 8 ≤ n) :
    IsExpanderNWDesign (explicitExpanderMatMul k C n) (n / C) 8 2 :=
  ⟨explicitExpanderMatMul_exactRowWeight k C n hk hC hn,
   explicitExpanderMatMul_boundary_expander k C n hk hC hn⟩

/-- **Computable `4×`-Stretching Boundary-Expander Matrix (`explicitExpanderMat4x`):**
a `(4 * n) × n` binary matrix over `𝔽₂` with exact row weight `8` and `(n / 854, 2)`-boundary
expansion for every `n ≥ 8`. -/
def explicitExpanderMat4x (n : Nat) : F2Matrix (4 * n) n :=
  explicitExpanderMatMul 4 854 n

/-- Every row of `explicitExpanderMat4x n` (`n ≥ 8`) has exact Hamming weight `8`. -/
theorem explicitExpanderMat4x_exactRowWeight (n : Nat) (hn : 8 ≤ n) :
    HasExactRowWeight (explicitExpanderMat4x n) 8 :=
  explicitExpanderMatMul_exactRowWeight 4 854 n (by decide) (by decide) hn

/-- `(n / 854, 2)`-boundary expansion of `explicitExpanderMat4x n` for `n ≥ 8`. -/
theorem explicitExpanderMat4x_boundary_expander (n : Nat) (hn : 8 ≤ n) :
    IsBoundaryExpander (explicitExpanderMat4x n) (n / 854) 2 :=
  explicitExpanderMatMul_boundary_expander 4 854 n (by decide) (by decide) hn

/-- Combined `(n / 854, 8, 2)`-expander `NW` design certificate for `explicitExpanderMat4x n`. -/
theorem explicitExpanderMat4x_isExpanderNWDesign (n : Nat) (hn : 8 ≤ n) :
    IsExpanderNWDesign (explicitExpanderMat4x n) (n / 854) 8 2 :=
  explicitExpanderMatMul_isExpanderNWDesign 4 854 n (by decide) (by decide) hn

/-- **Computable `8×`-Stretching Boundary-Expander Matrix (`explicitExpanderMat8x`):**
a `(8 * n) × n` binary matrix over `𝔽₂` with exact row weight `8` and `(n / 1208, 2)`-boundary
expansion for every `n ≥ 8`. -/
def explicitExpanderMat8x (n : Nat) : F2Matrix (8 * n) n :=
  explicitExpanderMatMul 8 1208 n

/-- Every row of `explicitExpanderMat8x n` (`n ≥ 8`) has exact Hamming weight `8`. -/
theorem explicitExpanderMat8x_exactRowWeight (n : Nat) (hn : 8 ≤ n) :
    HasExactRowWeight (explicitExpanderMat8x n) 8 :=
  explicitExpanderMatMul_exactRowWeight 8 1208 n (by decide) (by decide) hn

/-- `(n / 1208, 2)`-boundary expansion of `explicitExpanderMat8x n` for `n ≥ 8`. -/
theorem explicitExpanderMat8x_boundary_expander (n : Nat) (hn : 8 ≤ n) :
    IsBoundaryExpander (explicitExpanderMat8x n) (n / 1208) 2 :=
  explicitExpanderMatMul_boundary_expander 8 1208 n (by decide) (by decide) hn

/-- Combined `(n / 1208, 8, 2)`-expander `NW` design certificate for `explicitExpanderMat8x n`. -/
theorem explicitExpanderMat8x_isExpanderNWDesign (n : Nat) (hn : 8 ≤ n) :
    IsExpanderNWDesign (explicitExpanderMat8x n) (n / 1208) 8 2 :=
  explicitExpanderMatMul_isExpanderNWDesign 8 1208 n (by decide) (by decide) hn

/-- Canonical `4×`-stretching `NW` set system derived from `explicitExpanderMat4x n`. -/
def explicitNW4xSetSystem (n : Nat) : SetSystem (4 * n) n :=
  matrixSetSystem (explicitExpanderMat4x n)

/-- Canonical `8×`-stretching `NW` set system derived from `explicitExpanderMat8x n`. -/
def explicitNW8xSetSystem (n : Nat) : SetSystem (8 * n) n :=
  matrixSetSystem (explicitExpanderMat8x n)

/-! ## Section 2: `k`-Immunity, Coordinate Sensitivity, & Explicit Nonlinear Gadgets -/

/-- A Boolean predicate `f : (Fin d → Bool) → Bool` is **`k`-immune** if every partial assignment
fixing strictly fewer than `k` coordinates admits both a `false`-extension and a `true`-extension. -/
def IsKImmune {d : Nat} (f : (Fin d → Bool) → Bool) (k : Nat) : Prop :=
  ∀ (T : Finset (Fin d)) (vals : Fin d → Bool),
    T.card < k →
    (∃ x₀ : Fin d → Bool, (∀ j ∈ T, x₀ j = vals j) ∧ f x₀ = false) ∧
    (∃ x₁ : Fin d → Bool, (∀ j ∈ T, x₁ j = vals j) ∧ f x₁ = true)

/-- A Boolean predicate `f` is **coordinate-sensitive** at position `pos : Fin d` if flipping
`pos` always toggles `f` on every input vector. -/
def IsCoordSensitive {d : Nat} (f : (Fin d → Bool) → Bool) (pos : Fin d) : Prop :=
  ∀ x : Fin d → Bool, f (ABSRWGenerator.flipBit x pos) = !(f x)

/-- Canonical `d`-ary parity function `x₀ ⊕ ⋯ ⊕ x_{d-1}`. -/
def xorFn (d : Nat) (v : Fin d → Bool) : Bool :=
  xorList v (List.finRange d)

/-- `xorFn d` evaluates identically to `evalPure (xorCircuit d) (finVecToWord v)`. -/
@[simp] theorem evalPure_xorCircuit_eq_xorFn (d : Nat) (v : Fin d → Bool) :
    evalPure (xorCircuit d) (finVecToWord v) = xorFn d v :=
  xorCircuit_eval d v

private theorem xorList_flipBit_pos {d : Nat} (x : Fin d → Bool) (pos : Fin d) :
    ∀ l : List (Fin d), l.Nodup →
      xorList (ABSRWGenerator.flipBit x pos) l = if pos ∈ l then !(xorList x l) else xorList x l
  | [], _ => rfl
  | j :: js, hnd => by
      obtain ⟨hj_nin, hjs_nd⟩ := List.nodup_cons.mp hnd
      have ih := xorList_flipBit_pos x pos js hjs_nd
      dsimp only [xorList]
      by_cases hpj : pos = j
      · subst hpj
        simp only [List.mem_cons, true_or, ↓reduceIte, flipBit_eq_local]
        have hnot : (if pos ∈ js then !xorList x js else xorList x js) = xorList x js := by
          simp [hj_nin]
        rw [ih, hnot]
        cases x pos <;> cases xorList x js <;> rfl
      · have hne : j ≠ pos := fun h => hpj h.symm
        rw [flipBit_ne x hne, ih]
        simp only [List.mem_cons, hpj, false_or]
        by_cases hmem : pos ∈ js
        · simp only [hmem, ↓reduceIte]; cases x j <;> cases xorList x js <;> rfl
        · simp only [hmem, ↓reduceIte]

/-- `xorFn d` is coordinate-sensitive at every position `pos : Fin d`. -/
theorem xorFn_coordSensitive (d : Nat) (pos : Fin d) : IsCoordSensitive (xorFn d) pos := by
  intro x
  dsimp only [xorFn]
  rw [xorList_flipBit_pos x pos (List.finRange d) (List.nodup_finRange d)]
  simp [List.mem_finRange pos]

/-- Monotonicity of `IsKImmune`: `k'-immunity` implies `k`-immunity whenever `k ≤ k'`. -/
theorem isKImmune_mono {d k k' : Nat} {f : (Fin d → Bool) → Bool}
    (hle : k ≤ k') (hk : IsKImmune f k') : IsKImmune f k :=
  fun T vals hT => hk T vals (Nat.lt_of_lt_of_le hT hle)

/-- `xorFn d` is unconditionally `d`-immune (`IsKImmune (xorFn d) d`). -/
theorem xorFn_isKImmune (d : Nat) : IsKImmune (xorFn d) d := by
  intro T vals hT
  have hlt : T.card < (Finset.univ : Finset (Fin d)).card := by simpa using hT
  have hsub : T ⊂ (Finset.univ : Finset (Fin d)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, fun h => by
      rw [h] at hlt; exact Nat.lt_irrefl _ hlt⟩
  obtain ⟨pos, _, hpos_nin⟩ := Finset.exists_of_ssubset hsub
  have hflip := xorFn_coordSensitive d pos vals
  have hagree : ∀ j ∈ T, ABSRWGenerator.flipBit vals pos j = vals j := fun j hj =>
    flipBit_ne vals (fun h => hpos_nin (h ▸ hj))
  cases hv : xorFn d vals with
  | false =>
      exact ⟨⟨vals, fun _ _ => rfl, hv⟩,
        ⟨ABSRWGenerator.flipBit vals pos, hagree, by rw [hflip, hv]; rfl⟩⟩
  | true =>
      exact ⟨⟨ABSRWGenerator.flipBit vals pos, hagree, by rw [hflip, hv]; rfl⟩,
        ⟨vals, fun _ _ => rfl, hv⟩⟩

/-- Canonical `8`-bit `XOR-AND` nonlinear function `x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ ⊕ x₄ ⊕ x₅ ⊕ (x₆ ∧ x₇)`. -/
def xorAnd62Fn (v : Fin 8 → Bool) : Bool :=
  xor (xor (xor (xor (xor (v 0) (v 1)) (v 2)) (v 3)) (v 4)) (xor (v 5) (v 6 && v 7))

/-- `xorAndCircuit 6` evaluates identically to `xorAnd62Fn`. -/
theorem evalPure_xorAnd62_eq (v : Fin 8 → Bool) :
    evalPure (xorAndCircuit 6) (finVecToWord v) = xorAnd62Fn v := by
  rw [xorAndCircuit_eval_word]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.append_assoc,
    List.cons_append, xorList, Bool.xor_false, Bool.xor_assoc]
  change (xor (lookup (finVecToWord v) (0 : Fin 8).val)
    (xor (lookup (finVecToWord v) (1 : Fin 8).val)
      (xor (lookup (finVecToWord v) (2 : Fin 8).val)
        (xor (lookup (finVecToWord v) (3 : Fin 8).val)
          (xor (lookup (finVecToWord v) (4 : Fin 8).val)
            (xor (lookup (finVecToWord v) (5 : Fin 8).val)
              (lookup (finVecToWord v) (6 : Fin 8).val &&
                lookup (finVecToWord v) (7 : Fin 8).val))))))) = xorAnd62Fn v
  rw [lookup_finVecToWord v 0, lookup_finVecToWord v 1, lookup_finVecToWord v 2,
    lookup_finVecToWord v 3, lookup_finVecToWord v 4, lookup_finVecToWord v 5,
    lookup_finVecToWord v 6, lookup_finVecToWord v 7]
  dsimp only [xorAnd62Fn]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;>
    cases v 4 <;> cases v 5 <;> cases v 6 <;> cases v 7 <;> rfl

/-- `xorAnd62Fn` flips whenever any linear coordinate `pos ∈ {0, 1, 2, 3, 4, 5}` flips. -/
theorem xorAnd62Fn_linear_sensitive (pos : Fin 8) (hpos : pos.val < 6) :
    IsCoordSensitive xorAnd62Fn pos := by
  intro x
  fin_cases pos <;>
    first
    | exact absurd hpos (by decide)
    | (dsimp only [xorAnd62Fn, ABSRWGenerator.flipBit]
       cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
         cases x 4 <;> cases x 5 <;> cases x 6 <;> cases x 7 <;> decide)

/-- **`7`-Immunity of `xorAnd62Fn` (`xorAnd62Fn_isKImmune`):**
fixing any `≤ 6` of the `8` coordinates of `xorAnd62Fn` still allows both `false` and `true`
outputs (`c + k - d = 2 + 7 - 8 = 1` over `(r, 8, 2)`-boundary expanders). -/
theorem xorAnd62Fn_isKImmune : IsKImmune xorAnd62Fn 7 := by
  intro T vals hT
  by_cases hlin : ∃ pos : Fin 8, pos.val < 6 ∧ pos ∉ T
  · obtain ⟨pos, hpos6, hpos_nin⟩ := hlin
    have hflip := xorAnd62Fn_linear_sensitive pos hpos6 vals
    have hagree : ∀ j ∈ T, ABSRWGenerator.flipBit vals pos j = vals j := fun j hj =>
      flipBit_ne vals (fun h => hpos_nin (h ▸ hj))
    cases hv : xorAnd62Fn vals with
    | false =>
        exact ⟨⟨vals, fun _ _ => rfl, hv⟩,
          ⟨ABSRWGenerator.flipBit vals pos, hagree, by rw [hflip, hv]; rfl⟩⟩
    | true =>
        exact ⟨⟨ABSRWGenerator.flipBit vals pos, hagree, by rw [hflip, hv]; rfl⟩,
          ⟨vals, fun _ _ => rfl, hv⟩⟩
  · have hall6 : ∀ pos : Fin 8, pos.val < 6 → pos ∈ T := fun pos hp =>
      Classical.byContradiction fun hnin => hlin ⟨pos, hp, hnin⟩
    let S6 : Finset (Fin 8) := Finset.univ.filter (fun p : Fin 8 => p.val < 6)
    have hS6_sub : S6 ⊆ T := fun p hp => hall6 p (Finset.mem_filter.mp hp).2
    have hS6_card : S6.card = 6 := by decide
    have hTeq : T = S6 := (Finset.eq_of_subset_of_card_le hS6_sub (by omega)).symm
    have h6nin : (6 : Fin 8) ∉ T := by rw [hTeq]; decide
    have h7nin : (7 : Fin 8) ∉ T := by rw [hTeq]; decide
    let x00 : Fin 8 → Bool := fun j => if j = 6 ∨ j = 7 then false else vals j
    let x11 : Fin 8 → Bool := fun j => if j = 6 ∨ j = 7 then true else vals j
    have ha00 : ∀ j ∈ T, x00 j = vals j := fun j hj => by
      have hne6 : j ≠ 6 := fun h => h6nin (h ▸ hj)
      have hne7 : j ≠ 7 := fun h => h7nin (h ▸ hj)
      simp [x00, hne6, hne7]
    have ha11 : ∀ j ∈ T, x11 j = vals j := fun j hj => by
      have hne6 : j ≠ 6 := fun h => h6nin (h ▸ hj)
      have hne7 : j ≠ 7 := fun h => h7nin (h ▸ hj)
      simp [x11, hne6, hne7]
    have hflip_and : xorAnd62Fn x11 = !(xorAnd62Fn x00) := by
      dsimp only [xorAnd62Fn, x00, x11]
      simp only [Fin.reduceEq, false_or, or_self, ↓reduceIte, or_false, or_true]
      cases vals 0 <;> cases vals 1 <;> cases vals 2 <;> cases vals 3 <;>
        cases vals 4 <;> cases vals 5 <;> rfl
    cases hv : xorAnd62Fn x00 with
    | false => exact ⟨⟨x00, ha00, hv⟩, ⟨x11, ha11, by rw [hflip_and, hv]; rfl⟩⟩
    | true => exact ⟨⟨x11, ha11, by rw [hflip_and, hv]; rfl⟩, ⟨x00, ha00, hv⟩⟩

/-- **`xorAnd62Fn` is Non-`𝔽₂`-Affine (`xorAnd62Fn_not_f2_affine`):**
witnessed by its nonzero discrete second derivative at `(6, 7)`. -/
theorem xorAnd62Fn_not_f2_affine :
    ∀ (c : Bool) (w : Fin 8 → Bool), xorAnd62Fn ≠ fun x => xor c (f2Dot w x) := by
  intro c w heq
  have h1 : discreteSecondDeriv xorAnd62Fn 6 7 = true := by decide
  have h2 : discreteSecondDeriv (fun x => xor c (f2Dot w x)) 6 7 = false :=
    discreteSecondDeriv_affine c w 6 7
  rw [heq] at h1; rw [h1] at h2; cases h2

/-! ## Section 3: Pure Gate Combinators, `nwMultiCircuit`, `nwMod3MaskedCircuit`, & `nwAllFieldCircuit` -/

private theorem evalGates_step_one (x acc : Word) (g : OracleCircuit.Gate) :
    evalGates emptyOracle x [g] acc = acc ++ [g.eval emptyOracle x acc] := rfl

private theorem evalGates_two (x acc : Word) (g₁ g₂ : OracleCircuit.Gate) :
    evalGates emptyOracle x [g₁, g₂] acc =
      let a₁ := acc ++ [g₁.eval emptyOracle x acc]
      a₁ ++ [g₂.eval emptyOracle x a₁] := rfl

private theorem zmod3_cases_local (t : ZMod 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  rcases t with ⟨v, hv⟩
  interval_cases v
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private theorem valid_gate_of_prefix {n : Nat} {gs₁ gs₂ : List OracleCircuit.Gate}
    (h1 : ∀ i : Fin gs₁.length, OracleCircuit.Gate.valid n i.val gs₁[i.val] = true)
    (h2 : ∀ i : Fin gs₂.length, OracleCircuit.Gate.valid n (gs₁.length + i.val) gs₂[i.val] = true) :
    ∀ (idx : Nat) (hidx : idx < (gs₁ ++ gs₂).length),
      OracleCircuit.Gate.valid n idx ((gs₁ ++ gs₂).get ⟨idx, hidx⟩) = true := by
  intro idx hidx
  rw [List.get_eq_getElem]
  by_cases hlt : idx < gs₁.length
  · rw [List.getElem_append_left hlt]; exact h1 ⟨idx, hlt⟩
  · have hge : gs₁.length ≤ idx := Nat.le_of_not_lt hlt
    have his : idx - gs₁.length < gs₂.length := by rw [List.length_append] at hidx; omega
    rw [List.getElem_append_right hge]
    have heq : gs₁.length + (idx - gs₁.length) = idx := Nat.add_sub_cancel' hge
    simpa only [heq] using h2 ⟨idx - gs₁.length, his⟩

private theorem getElem_append_left_eq {α : Type _} {as bs : List α} {i : Nat}
    (hi : i < (as ++ bs).length) (hi1 : i < as.length) :
    GetElem.getElem (as ++ bs) i hi = as[i]'hi1 :=
  Option.some.inj (by
    rw [← List.getElem?_eq_getElem hi, ← List.getElem?_eq_getElem hi1, List.getElem?_append_left hi1])

private theorem getElem_append_right_eq {α : Type _} {as bs : List α} {i : Nat}
    (hle : as.length ≤ i) (hi : i < (as ++ bs).length) (hi2 : i - as.length < bs.length) :
    GetElem.getElem (as ++ bs) i hi = bs[i - as.length]'hi2 :=
  Option.some.inj (by
    rw [← List.getElem?_eq_getElem hi, ← List.getElem?_eq_getElem hi2, List.getElem?_append_right hle])

/-- Pure 4-gate `OR` subcircuit `a ∨ b = ¬(¬a ∧ ¬b)` starting at gate index `base`. -/
def disj2Gates (a b base : Nat) : List OracleCircuit.Gate :=
  [.neg a, .neg b, .conj base (base + 1), .neg (base + 2)]

/-- `disj2Gates` has exact length `4`. -/
@[simp] theorem disj2Gates_length (a b base : Nat) : (disj2Gates a b base).length = 4 := rfl

/-- Every gate in `disj2Gates` is oracle-free (`isPureGate`). -/
theorem disj2Gates_pure (a b base : Nat) :
    ∀ g ∈ disj2Gates a b base, isPureGate g = true := by
  intro g hg
  simp only [disj2Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> rfl

/-- Exact evaluation of `disj2Gates a b acc.length` at output index `acc.length + 3`. -/
theorem evalGates_disj2Gates (x acc : Word) {a b : Nat} (ha : a < acc.length) (hb : b < acc.length) :
    let out := evalGates emptyOracle x (disj2Gates a b acc.length) acc
    out.length = acc.length + 4 ∧
    (∀ t, t < acc.length → lookup out t = lookup acc t) ∧
    lookup out (acc.length + 3) = (lookup acc a || lookup acc b) := by
  dsimp only
  let L := acc.length
  let va := lookup acc a
  let vb := lookup acc b
  let w1 := acc ++ [!va]
  let w2 := w1 ++ [!vb]
  let w3 := w2 ++ [!va && !vb]
  let w4 := w3 ++ [!(!va && !vb)]
  have hl1 : w1.length = L + 1 := by simp [w1, L]
  have hl2 : w2.length = L + 2 := by simp [w2, hl1]
  have hl3 : w3.length = L + 3 := by simp [w3, hl2]
  have hl4 : w4.length = L + 4 := by simp [w4, hl3]
  have ha1 : lookup w1 a = va := lookup_append_left_lt ha
  have hb1 : lookup w1 b = vb := lookup_append_left_lt hb
  have hg0_2 : lookup w2 L = !va := by
    rw [lookup_append_left_lt (by rw [hl1]; exact Nat.lt_succ_self L)]
    exact lookup_append_singleton_eq rfl
  have hg1_2 : lookup w2 (L + 1) = !vb := by
    rw [← hl1]; exact lookup_append_singleton_eq rfl
  have hg2_3 : lookup w3 (L + 2) = (!va && !vb) := by
    rw [← hl2]; exact lookup_append_singleton_eq rfl
  have hev : evalGates emptyOracle x (disj2Gates a b L) acc = w4 := by
    dsimp only [disj2Gates]
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, va]
    change evalGates emptyOracle x [.neg b, .conj L (L + 1), .neg (L + 2)] w1 = w4
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hb1, vb]
    change evalGates emptyOracle x [.conj L (L + 1), .neg (L + 2)] w2 = w4
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hg0_2, hg1_2]
    change evalGates emptyOracle x [.neg (L + 2)] w3 = w4
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hg2_3]
    rfl
  rw [hev]
  refine ⟨hl4, fun t ht => ?_, ?_⟩
  · have ht1 : t < w1.length := by rw [hl1]; omega
    have ht2 : t < w2.length := by rw [hl2]; omega
    have ht3 : t < w3.length := by rw [hl3]; omega
    rw [lookup_append_left_lt ht3, lookup_append_left_lt ht2, lookup_append_left_lt ht1,
      lookup_append_left_lt ht]
  · rw [← hl3, lookup_append_singleton_eq rfl]
    show (!(!va && !vb)) = (va || vb)
    cases va <;> cases vb <;> rfl

/-- Pure 7-gate 2-to-1 multiplexer `if sel then a else b` starting at index `base`. -/
def muxGates (sel a b base : Nat) : List OracleCircuit.Gate :=
  [.neg sel, .conj sel a, .conj base b] ++ disj2Gates (base + 1) (base + 2) (base + 3)

/-- `muxGates` has exact length `7`. -/
@[simp] theorem muxGates_length (sel a b base : Nat) : (muxGates sel a b base).length = 7 := rfl

/-- Every gate in `muxGates` is pure (oracle-free). -/
theorem muxGates_pure (sel a b base : Nat) :
    ∀ g ∈ muxGates sel a b base, isPureGate g = true := by
  intro g hg
  simp only [muxGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (rfl | rfl | rfl) | h2
  · rfl
  · rfl
  · rfl
  · exact disj2Gates_pure _ _ _ g h2

/-- Exact evaluation of `muxGates sel a b acc.length` at output index `acc.length + 6`. -/
theorem evalGates_muxGates (x acc : Word) {sel a b : Nat}
    (hs : sel < acc.length) (ha : a < acc.length) (hb : b < acc.length) :
    let out := evalGates emptyOracle x (muxGates sel a b acc.length) acc
    out.length = acc.length + 7 ∧
    (∀ t, t < acc.length → lookup out t = lookup acc t) ∧
    lookup out (acc.length + 6) =
      if lookup acc sel then lookup acc a else lookup acc b := by
  dsimp only
  let L := acc.length
  let vs := lookup acc sel
  let va := lookup acc a
  let vb := lookup acc b
  let w1 := acc ++ [!vs]
  let w2 := w1 ++ [vs && va]
  let w3 := w2 ++ [!vs && vb]
  have hl1 : w1.length = L + 1 := by simp [w1, L]
  have hl2 : w2.length = L + 2 := by simp [w2, hl1]
  have hl3 : w3.length = L + 3 := by simp [w3, hl2]
  have hpre : evalGates emptyOracle x [.neg sel, .conj sel a, .conj L b] acc = w3 := by
    have hsl : lookup w1 sel = vs := lookup_append_left_lt hs
    have hal : lookup w1 a = va := lookup_append_left_lt ha
    have hbl1 : lookup w1 b = vb := lookup_append_left_lt hb
    have hbl2 : lookup w2 b = vb := by
      rw [lookup_append_left_lt (by rw [hl1]; exact Nat.lt_trans hb (Nat.lt_succ_self _)), hbl1]
    have hLl : lookup w2 L = !vs := by
      rw [lookup_append_left_lt (by rw [hl1]; exact Nat.lt_succ_self L)]
      exact lookup_append_singleton_eq rfl
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, vs]
    change evalGates emptyOracle x [.conj sel a, .conj L b] w1 = w3
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hsl, hal]
    change evalGates emptyOracle x [.conj L b] w2 = w3
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hLl, hbl2]
    rfl
  dsimp only [muxGates]
  rw [OracleCircuit.evalGates_append, hpre, show L + 3 = w3.length from hl3.symm]
  have hd := evalGates_disj2Gates x w3 (a := L + 1) (b := L + 2) (by omega) (by omega)
  have h1 : lookup w3 (L + 1) = (vs && va) := by
    rw [lookup_append_left_lt (by rw [hl2]; exact Nat.lt_succ_self (L + 1)),
      ← hl1, lookup_append_singleton_eq rfl]
  have h2 : lookup w3 (L + 2) = (!vs && vb) := by
    rw [← hl2, lookup_append_singleton_eq rfl]
  refine ⟨by rw [hd.1, hl3], fun t ht => ?_, ?_⟩
  · have ht3 : t < w3.length := by rw [hl3]; omega
    rw [hd.2.1 t ht3, lookup_append_left_lt (by rw [hl2]; omega),
      lookup_append_left_lt (by rw [hl1]; omega), lookup_append_left_lt ht]
  · have hidx : L + 6 = w3.length + 3 := by rw [hl3]
    rw [hidx, hd.2.2, h1, h2]
    show (vs && va || !vs && vb) = if vs then va else vb
    cases vs <;> cases va <;> cases vb <;> rfl

/-- Normalize `(u, v)` into one-hot indicators `(u0 := u∧¬v, v0 := v∧¬u, z0 := ¬u0∧¬v0)` in `7` gates
at indices `base + 2`, `base + 3`, `base + 6`. -/
def normZMod3Gates (u v base : Nat) : List OracleCircuit.Gate :=
  [ .neg v,
    .neg u,
    .conj u base,
    .conj v (base + 1),
    .neg (base + 2),
    .neg (base + 3),
    .conj (base + 4) (base + 5) ]

/-- `normZMod3Gates` has length `7`. -/
@[simp] theorem normZMod3Gates_length (u v base : Nat) : (normZMod3Gates u v base).length = 7 := rfl

/-- `normZMod3Gates` is pure. -/
theorem normZMod3Gates_pure (u v base : Nat) :
    ∀ g ∈ normZMod3Gates u v base, isPureGate g = true := by
  intro g hg
  simp only [normZMod3Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Exact evaluation of `normZMod3Gates u v acc.length`. -/
theorem evalGates_normZMod3 (x acc : Word) {u v : Nat} (hu : u < acc.length) (hv : v < acc.length) :
    let out := evalGates emptyOracle x (normZMod3Gates u v acc.length) acc
    let vu := lookup acc u
    let vv := lookup acc v
    out.length = acc.length + 7 ∧
    (∀ t, t < acc.length → lookup out t = lookup acc t) ∧
    lookup out (acc.length + 2) = (vu && !vv) ∧
    lookup out (acc.length + 3) = (vv && !vu) ∧
    lookup out (acc.length + 6) = (!(vu && !vv) && !(vv && !vu)) := by
  dsimp only
  let L := acc.length
  let vu := lookup acc u
  let vv := lookup acc v
  let w1 := acc ++ [!vv]
  let w2 := w1 ++ [!vu]
  let w3 := w2 ++ [vu && !vv]
  let w4 := w3 ++ [vv && !vu]
  let w5 := w4 ++ [!(vu && !vv)]
  let w6 := w5 ++ [!(vv && !vu)]
  let w7 := w6 ++ [!(vu && !vv) && !(vv && !vu)]
  have hl1 : w1.length = L + 1 := by simp [w1, L]
  have hl2 : w2.length = L + 2 := by simp [w2, hl1]
  have hl3 : w3.length = L + 3 := by simp [w3, hl2]
  have hl4 : w4.length = L + 4 := by simp [w4, hl3]
  have hl5 : w5.length = L + 5 := by simp [w5, hl4]
  have hl6 : w6.length = L + 6 := by simp [w6, hl5]
  have hl7 : w7.length = L + 7 := by simp [w7, hl6]
  have hpre : evalGates emptyOracle x (normZMod3Gates u v L) acc = w7 := by
    have hu_w1 : u < w1.length := by rw [hl1]; change u < acc.length + 1; omega
    have hv_w1 : v < w1.length := by rw [hl1]; change v < acc.length + 1; omega
    have hu1 : lookup w1 u = vu := lookup_append_left_lt hu
    have hu2 : lookup w2 u = vu := by rw [lookup_append_left_lt hu_w1, hu1]
    have hv2 : lookup w2 v = vv := by rw [lookup_append_left_lt hv_w1, lookup_append_left_lt hv]
    have g0_2 : lookup w2 L = !vv := by
      rw [lookup_append_left_lt (by rw [hl1]; exact Nat.lt_succ_self L)]
      exact lookup_append_singleton_eq rfl
    have hv3 : lookup w3 v = vv := by
      rw [lookup_append_left_lt (by rw [hl2]; change v < acc.length + 2; omega), hv2]
    have g1_3 : lookup w3 (L + 1) = !vu := by
      rw [lookup_append_left_lt (by rw [hl2]; exact Nat.lt_succ_self (L + 1)), ← hl1]
      exact lookup_append_singleton_eq rfl
    have g2_4 : lookup w4 (L + 2) = (vu && !vv) := by
      rw [lookup_append_left_lt (by rw [hl3]; exact Nat.lt_succ_self (L + 2)), ← hl2]
      exact lookup_append_singleton_eq rfl
    have g3_5 : lookup w5 (L + 3) = (vv && !vu) := by
      rw [lookup_append_left_lt (by rw [hl4]; exact Nat.lt_succ_self (L + 3)), ← hl3]
      exact lookup_append_singleton_eq rfl
    have g4_6 : lookup w6 (L + 4) = !(vu && !vv) := by
      rw [lookup_append_left_lt (by rw [hl5]; exact Nat.lt_succ_self (L + 4)), ← hl4]
      exact lookup_append_singleton_eq rfl
    have g5_6 : lookup w6 (L + 5) = !(vv && !vu) := by
      rw [← hl5]; exact lookup_append_singleton_eq rfl
    dsimp only [normZMod3Gates]
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, vv]
    change evalGates emptyOracle x
      [.neg u, .conj u L, .conj v (L + 1), .neg (L + 2), .neg (L + 3), .conj (L + 4) (L + 5)] w1 = w7
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hu1, vu]
    change evalGates emptyOracle x
      [.conj u L, .conj v (L + 1), .neg (L + 2), .neg (L + 3), .conj (L + 4) (L + 5)] w2 = w7
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hu2, g0_2]
    change evalGates emptyOracle x
      [.conj v (L + 1), .neg (L + 2), .neg (L + 3), .conj (L + 4) (L + 5)] w3 = w7
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hv3, g1_3]
    change evalGates emptyOracle x [.neg (L + 2), .neg (L + 3), .conj (L + 4) (L + 5)] w4 = w7
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, g2_4]
    change evalGates emptyOracle x [.neg (L + 3), .conj (L + 4) (L + 5)] w5 = w7
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, g3_5]
    change evalGates emptyOracle x [.conj (L + 4) (L + 5)] w6 = w7
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, g4_6, g5_6]
    rfl
  rw [hpre]
  refine ⟨hl7, fun t ht => ?_, ?_, ?_, ?_⟩
  · iterate 6 (rw [lookup_append_left_lt (by omega)])
    exact lookup_append_left_lt ht
  · iterate 4 (rw [lookup_append_left_lt (by omega)])
    rw [← hl2]; exact lookup_append_singleton_eq rfl
  · iterate 3 (rw [lookup_append_left_lt (by omega)])
    rw [← hl3]; exact lookup_append_singleton_eq rfl
  · rw [← hl6]; exact lookup_append_singleton_eq rfl

/-- 11-gate 3-term sum-of-products `(a₁∧b₁) ∨ (a₂∧b₂) ∨ (a₃∧b₃)` starting at `base`
(output at `base + 10`). -/
def sumTerm3Gates (a₁ b₁ a₂ b₂ a₃ b₃ base : Nat) : List OracleCircuit.Gate :=
  [ .conj a₁ b₁, .conj a₂ b₂, .conj a₃ b₃ ] ++
    disj2Gates base (base + 1) (base + 3) ++
    disj2Gates (base + 6) (base + 2) (base + 7)

/-- `sumTerm3Gates` has length `11`. -/
@[simp] theorem sumTerm3Gates_length (a₁ b₁ a₂ b₂ a₃ b₃ base : Nat) :
    (sumTerm3Gates a₁ b₁ a₂ b₂ a₃ b₃ base).length = 11 := rfl

/-- `sumTerm3Gates` is pure. -/
theorem sumTerm3Gates_pure (a₁ b₁ a₂ b₂ a₃ b₃ base : Nat) :
    ∀ g ∈ sumTerm3Gates a₁ b₁ a₂ b₂ a₃ b₃ base, isPureGate g = true := by
  intro g hg
  simp only [sumTerm3Gates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((rfl | rfl | rfl) | h1) | h2
  · rfl
  · rfl
  · rfl
  · exact disj2Gates_pure _ _ _ g h1
  · exact disj2Gates_pure _ _ _ g h2

/-- Exact evaluation of `sumTerm3Gates` at output index `acc.length + 10`. -/
theorem evalGates_sumTerm3 (x acc : Word) {a₁ b₁ a₂ b₂ a₃ b₃ : Nat}
    (_ha₁ : a₁ < acc.length) (_hb₁ : b₁ < acc.length)
    (ha₂ : a₂ < acc.length) (hb₂ : b₂ < acc.length)
    (ha₃ : a₃ < acc.length) (hb₃ : b₃ < acc.length) :
    let out := evalGates emptyOracle x (sumTerm3Gates a₁ b₁ a₂ b₂ a₃ b₃ acc.length) acc
    out.length = acc.length + 11 ∧
    (∀ t, t < acc.length → lookup out t = lookup acc t) ∧
    lookup out (acc.length + 10) =
      ((lookup acc a₁ && lookup acc b₁) ||
       (lookup acc a₂ && lookup acc b₂) ||
       (lookup acc a₃ && lookup acc b₃)) := by
  dsimp only
  let L := acc.length
  let t₁ := lookup acc a₁ && lookup acc b₁
  let t₂ := lookup acc a₂ && lookup acc b₂
  let t₃ := lookup acc a₃ && lookup acc b₃
  let w1 := acc ++ [t₁]
  let w2 := w1 ++ [t₂]
  let w3 := w2 ++ [t₃]
  have hl1 : w1.length = L + 1 := by simp [w1, L]
  have hl2 : w2.length = L + 2 := by simp [w2, hl1]
  have hl3 : w3.length = L + 3 := by simp [w3, hl2]
  have hpre : evalGates emptyOracle x [.conj a₁ b₁, .conj a₂ b₂, .conj a₃ b₃] acc = w3 := by
    have ha2_1 : lookup w1 a₂ = lookup acc a₂ := lookup_append_left_lt ha₂
    have hb2_1 : lookup w1 b₂ = lookup acc b₂ := lookup_append_left_lt hb₂
    have ha3_2 : lookup w2 a₃ = lookup acc a₃ := by
      rw [lookup_append_left_lt (by rw [hl1]; exact Nat.lt_trans ha₃ (Nat.lt_succ_self _)),
        lookup_append_left_lt ha₃]
    have hb3_2 : lookup w2 b₃ = lookup acc b₃ := by
      rw [lookup_append_left_lt (by rw [hl1]; exact Nat.lt_trans hb₃ (Nat.lt_succ_self _)),
        lookup_append_left_lt hb₃]
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, t₁]
    change evalGates emptyOracle x [.conj a₂ b₂, .conj a₃ b₃] w1 = w3
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, ha2_1, hb2_1, t₂]
    change evalGates emptyOracle x [.conj a₃ b₃] w2 = w3
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, ha3_2, hb3_2, t₃]
    rfl
  dsimp only [sumTerm3Gates]
  rw [OracleCircuit.evalGates_append, OracleCircuit.evalGates_append, hpre,
    show L + 3 = w3.length from hl3.symm]
  have hd1 := evalGates_disj2Gates x w3 (a := L) (b := L + 1)
    (by rw [hl3]; omega) (by rw [hl3]; omega)
  set w4 := evalGates emptyOracle x (disj2Gates L (L + 1) w3.length) w3
  have hw4_len : w4.length = L + 7 := by rw [hd1.1, hl3]
  rw [show L + 7 = w4.length from hw4_len.symm]
  have hd2 := evalGates_disj2Gates x w4 (a := L + 6) (b := L + 2)
    (by rw [hw4_len]; omega) (by rw [hw4_len]; omega)
  have hw3_0 : lookup w3 L = t₁ := by
    rw [lookup_append_left_lt (by rw [hl2]; omega),
      lookup_append_left_lt (by rw [hl1]; omega)]
    exact lookup_append_singleton_eq rfl
  have hw3_1 : lookup w3 (L + 1) = t₂ := by
    rw [lookup_append_left_lt (by rw [hl2]; omega), ← hl1]
    exact lookup_append_singleton_eq rfl
  have hw3_2 : lookup w3 (L + 2) = t₃ := by
    rw [← hl2]; exact lookup_append_singleton_eq rfl
  have hw4_6 : lookup w4 (L + 6) = (t₁ || t₂) := by
    have h6 : L + 6 = w3.length + 3 := by rw [hl3]
    rw [h6, hd1.2.2, hw3_0, hw3_1]
  have hw4_2 : lookup w4 (L + 2) = t₃ := by
    rw [hd1.2.1 (L + 2) (by rw [hl3]; omega), hw3_2]
  refine ⟨by rw [hd2.1, hw4_len], fun t ht => ?_, ?_⟩
  · have htw4 : t < w4.length := by rw [hw4_len]; omega
    have htw3 : t < w3.length := by rw [hl3]; omega
    rw [hd2.2.1 t htw4, hd1.2.1 t htw3,
      lookup_append_left_lt (by rw [hl2]; omega),
      lookup_append_left_lt (by rw [hl1]; omega),
      lookup_append_left_lt ht]
  · have h10 : L + 10 = w4.length + 3 := by rw [hw4_len]
    rw [h10, hd2.2.2, hw4_6, hw4_2]

/-- 36-gate `ZMod 3` pair adder taking `(u₁, v₁)` and `(u₂, v₂)` and emitting canonical
`encodeZMod3Pair (pairZMod3 u₁ v₁ + pairZMod3 u₂ v₂)` at `(base + 24, base + 35)`. -/
def mod3AddPairGates (u₁ v₁ u₂ v₂ base : Nat) : List OracleCircuit.Gate :=
  normZMod3Gates u₁ v₁ base ++
    normZMod3Gates u₂ v₂ (base + 7) ++
    sumTerm3Gates (base + 6) (base + 9) (base + 2) (base + 13) (base + 3) (base + 10) (base + 14) ++
    sumTerm3Gates (base + 6) (base + 10) (base + 3) (base + 13) (base + 2) (base + 9) (base + 25)

/-- `mod3AddPairGates` has length `36`. -/
@[simp] theorem mod3AddPairGates_length (u₁ v₁ u₂ v₂ base : Nat) :
    (mod3AddPairGates u₁ v₁ u₂ v₂ base).length = 36 := rfl

/-- Every gate in `mod3AddPairGates` is pure. -/
theorem mod3AddPairGates_pure (u₁ v₁ u₂ v₂ base : Nat) :
    ∀ g ∈ mod3AddPairGates u₁ v₁ u₂ v₂ base, isPureGate g = true := by
  intro g hg
  simp only [mod3AddPairGates, List.mem_append] at hg
  rcases hg with ((h1 | h2) | h3) | h4
  · exact normZMod3Gates_pure _ _ _ g h1
  · exact normZMod3Gates_pure _ _ _ g h2
  · exact sumTerm3Gates_pure _ _ _ _ _ _ _ g h3
  · exact sumTerm3Gates_pure _ _ _ _ _ _ _ g h4

/-- Decode a Boolean pair `(u, v)` to `ZMod 3` (`(0,0)↦0, (1,0)↦1, (0,1)↦2, (1,1)↦0`). -/
def pairZMod3 (u v : Bool) : ZMod 3 :=
  (if u then 1 else 0) + (if v then 2 else 0)

/-- Exact evaluation of `mod3AddPairGates u₁ v₁ u₂ v₂ acc.length` returning
`encodeZMod3Pair (pairZMod3 u₁ v₁ + pairZMod3 u₂ v₂)` at `(acc.length + 24, acc.length + 35)`. -/
theorem evalGates_mod3AddPair (x acc : Word) {u₁ v₁ u₂ v₂ : Nat}
    (hu₁ : u₁ < acc.length) (hv₁ : v₁ < acc.length)
    (hu₂ : u₂ < acc.length) (hv₂ : v₂ < acc.length) :
    let out := evalGates emptyOracle x (mod3AddPairGates u₁ v₁ u₂ v₂ acc.length) acc
    let s := pairZMod3 (lookup acc u₁) (lookup acc v₁) + pairZMod3 (lookup acc u₂) (lookup acc v₂)
    out.length = acc.length + 36 ∧
    (∀ t, t < acc.length → lookup out t = lookup acc t) ∧
    lookup out (acc.length + 24) = (encodeZMod3Pair s).1 ∧
    lookup out (acc.length + 35) = (encodeZMod3Pair s).2 := by
  dsimp only
  let L := acc.length
  dsimp only [mod3AddPairGates]
  rw [OracleCircuit.evalGates_append, OracleCircuit.evalGates_append,
    OracleCircuit.evalGates_append]
  have h1 := evalGates_normZMod3 x acc hu₁ hv₁
  set w1 := evalGates emptyOracle x (normZMod3Gates u₁ v₁ L) acc
  have hw1_len : w1.length = L + 7 := h1.1
  rw [show L + 7 = w1.length from hw1_len.symm]
  have hu2_1 : u₂ < w1.length := by rw [hw1_len]; omega
  have hv2_1 : v₂ < w1.length := by rw [hw1_len]; omega
  have h2 := evalGates_normZMod3 x w1 hu2_1 hv2_1
  set w2 := evalGates emptyOracle x (normZMod3Gates u₂ v₂ w1.length) w1
  have hw2_len : w2.length = L + 14 := by rw [h2.1, hw1_len]
  rw [show L + 14 = w2.length from hw2_len.symm]
  have h3 := evalGates_sumTerm3 x w2 (a₁ := L + 6) (b₁ := L + 9) (a₂ := L + 2)
    (b₂ := L + 13) (a₃ := L + 3) (b₃ := L + 10)
    (by rw [hw2_len]; omega) (by rw [hw2_len]; omega) (by rw [hw2_len]; omega)
    (by rw [hw2_len]; omega) (by rw [hw2_len]; omega) (by rw [hw2_len]; omega)
  set w3 := evalGates emptyOracle x
    (sumTerm3Gates (L + 6) (L + 9) (L + 2) (L + 13) (L + 3) (L + 10) w2.length) w2
  have hw3_len : w3.length = L + 25 := by rw [h3.1, hw2_len]
  rw [show L + 25 = w3.length from hw3_len.symm]
  have h4 := evalGates_sumTerm3 x w3 (a₁ := L + 6) (b₁ := L + 10) (a₂ := L + 3)
    (b₂ := L + 13) (a₃ := L + 2) (b₃ := L + 9)
    (by rw [hw3_len]; omega) (by rw [hw3_len]; omega) (by rw [hw3_len]; omega)
    (by rw [hw3_len]; omega) (by rw [hw3_len]; omega) (by rw [hw3_len]; omega)
  set w4 := evalGates emptyOracle x
    (sumTerm3Gates (L + 6) (L + 10) (L + 3) (L + 13) (L + 2) (L + 9) w3.length) w3
  have hw2_u2 : lookup w1 u₂ = lookup acc u₂ := h1.2.1 u₂ hu₂
  have hw2_v2 : lookup w1 v₂ = lookup acc v₂ := h1.2.1 v₂ hv₂
  have hl2 : lookup w2 (L + 2) = (lookup acc u₁ && !lookup acc v₁) := by
    rw [h2.2.1 (L + 2) (by rw [hw1_len]; omega)]; exact h1.2.2.1
  have hl3 : lookup w2 (L + 3) = (lookup acc v₁ && !lookup acc u₁) := by
    rw [h2.2.1 (L + 3) (by rw [hw1_len]; omega)]; exact h1.2.2.2.1
  have hl6 : lookup w2 (L + 6) =
      (!(lookup acc u₁ && !lookup acc v₁) && !(lookup acc v₁ && !lookup acc u₁)) := by
    rw [h2.2.1 (L + 6) (by rw [hw1_len]; omega)]; exact h1.2.2.2.2
  have hl9 : lookup w2 (L + 9) = (lookup acc u₂ && !lookup acc v₂) := by
    rw [show L + 9 = w1.length + 2 from by rw [hw1_len], h2.2.2.1, hw2_u2, hw2_v2]
  have hl10 : lookup w2 (L + 10) = (lookup acc v₂ && !lookup acc u₂) := by
    rw [show L + 10 = w1.length + 3 from by rw [hw1_len], h2.2.2.2.1, hw2_u2, hw2_v2]
  have hl13 : lookup w2 (L + 13) =
      (!(lookup acc u₂ && !lookup acc v₂) && !(lookup acc v₂ && !lookup acc u₂)) := by
    rw [show L + 13 = w1.length + 6 from by rw [hw1_len], h2.2.2.2.2, hw2_u2, hw2_v2]
  have hw3_2 : lookup w3 (L + 2) = lookup w2 (L + 2) := h3.2.1 _ (by rw [hw2_len]; omega)
  have hw3_3 : lookup w3 (L + 3) = lookup w2 (L + 3) := h3.2.1 _ (by rw [hw2_len]; omega)
  have hw3_6 : lookup w3 (L + 6) = lookup w2 (L + 6) := h3.2.1 _ (by rw [hw2_len]; omega)
  have hw3_9 : lookup w3 (L + 9) = lookup w2 (L + 9) := h3.2.1 _ (by rw [hw2_len]; omega)
  have hw3_10 : lookup w3 (L + 10) = lookup w2 (L + 10) := h3.2.1 _ (by rw [hw2_len]; omega)
  have hw3_13 : lookup w3 (L + 13) = lookup w2 (L + 13) := h3.2.1 _ (by rw [hw2_len]; omega)
  have h24 : lookup w4 (L + 24) =
      lookup w3 (w2.length + 10) := by
    rw [h4.2.1 (L + 24) (by rw [hw3_len]; omega), hw2_len]
  have h35 : L + 35 = w3.length + 10 := by rw [hw3_len]
  refine ⟨by rw [h4.1, hw3_len], fun t ht => ?_, ?_, ?_⟩
  · rw [h4.2.1 t (by rw [hw3_len]; omega), h3.2.1 t (by rw [hw2_len]; omega),
      h2.2.1 t (by rw [hw1_len]; omega), h1.2.1 t ht]
  · rw [h24, h3.2.2, hl2, hl3, hl6, hl9, hl10, hl13]
    cases lookup acc u₁ <;> cases lookup acc v₁ <;>
      cases lookup acc u₂ <;> cases lookup acc v₂ <;> decide
  · rw [h35, h4.2.2, hw3_2, hw3_3, hw3_6, hw3_9, hw3_10, hw3_13,
      hl2, hl3, hl6, hl9, hl10, hl13]
    cases lookup acc u₁ <;> cases lookup acc v₁ <;>
      cases lookup acc u₂ <;> cases lookup acc v₂ <;> decide

/-- One step adding input pair `(2*t, 2*t + 1)` into the running `ZMod 3` accumulator. -/
def mod3FoldStep (t : Nat) : List OracleCircuit.Gate :=
  let base := 2 + 38 * t
  let uAcc := if t = 0 then 0 else base - 12
  let vAcc := if t = 0 then 1 else base - 1
  [.input (2 * t), .input (2 * t + 1)] ++ mod3AddPairGates uAcc vAcc base (base + 1) (base + 2)

/-- Gate list accumulating `D` `(ZMod 3)` input pairs. -/
def mod3FoldGates : Nat → List OracleCircuit.Gate
  | 0 => [.falsum, .falsum]
  | D + 1 => mod3FoldGates D ++ mod3FoldStep D

/-- `mod3FoldGates D` has exact length `2 + 38 * D`. -/
@[simp] theorem mod3FoldGates_length (D : Nat) : (mod3FoldGates D).length = 2 + 38 * D := by
  induction D with
  | zero => rfl
  | succ D ih =>
      simp only [mod3FoldGates, mod3FoldStep, List.length_append, List.length_cons,
        List.length_nil, mod3AddPairGates_length, ih]
      omega

/-- Every gate in `mod3FoldGates D` is pure. -/
theorem mod3FoldGates_pure (D : Nat) : ∀ g ∈ mod3FoldGates D, isPureGate g = true := by
  induction D with
  | zero =>
      intro g hg
      simp only [mod3FoldGates, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> rfl
  | succ D ih =>
      intro g hg
      simp only [mod3FoldGates, mod3FoldStep, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      rcases hg with h1 | (rfl | rfl) | h2
      · exact ih g h1
      · rfl
      · rfl
      · exact mod3AddPairGates_pure _ _ _ _ _ g h2

/-- Evaluation of `mod3FoldGates D` on input `x` yields canonical `encodeZMod3Pair` of the
prefix sum `(∑ t < D, pairZMod3 (lookup x (2 * t)) (lookup x (2 * t + 1)))`. -/
theorem evalGates_mod3FoldGates (D : Nat) (x : Word) :
    let out := evalGates emptyOracle x (mod3FoldGates D) []
    let uIdx := if D = 0 then 0 else 2 + 38 * D - 12
    let vIdx := if D = 0 then 1 else 2 + 38 * D - 1
    let sum : ZMod 3 :=
      ((List.range D).map fun t => pairZMod3 (lookup x (2 * t)) (lookup x (2 * t + 1))).sum
    out.length = 2 + 38 * D ∧
    lookup out uIdx = (encodeZMod3Pair sum).1 ∧
    lookup out vIdx = (encodeZMod3Pair sum).2 := by
  induction D with
  | zero => simp [mod3FoldGates, encodeZMod3Pair, evalGates, OracleCircuit.Gate.eval, lookup]
  | succ D ih =>
      dsimp only
      set acc := evalGates emptyOracle x (mod3FoldGates D) []
      have hacc_len : acc.length = 2 + 38 * D := ih.1
      let uAcc := if D = 0 then 0 else 2 + 38 * D - 12
      let vAcc := if D = 0 then 1 else 2 + 38 * D - 1
      have hu_lt : uAcc < acc.length := by rw [hacc_len]; dsimp only [uAcc]; split_ifs <;> omega
      have hv_lt : vAcc < acc.length := by rw [hacc_len]; dsimp only [vAcc]; split_ifs <;> omega
      have hstep_app :
          evalGates emptyOracle x (mod3FoldGates (D + 1)) [] =
            evalGates emptyOracle x (mod3FoldStep D) acc := by
        dsimp only [mod3FoldGates]; rw [OracleCircuit.evalGates_append]
      rw [hstep_app]
      let acc1 := acc ++ [lookup x (2 * D)] ++ [lookup x (2 * D + 1)]
      have hl1 : acc1.length = 2 + 38 * D + 2 := by simp [acc1, hacc_len]
      have hpre :
          evalGates emptyOracle x [.input (2 * D), .input (2 * D + 1)] acc = acc1 := by
        rw [evalGates]; simp only [OracleCircuit.Gate.eval]; rfl
      dsimp only [mod3FoldStep]
      rw [OracleCircuit.evalGates_append, hpre, show 2 + 38 * D + 2 = acc1.length from hl1.symm]
      have hadd := evalGates_mod3AddPair x acc1 (u₁ := uAcc) (v₁ := vAcc)
        (u₂ := 2 + 38 * D) (v₂ := 2 + 38 * D + 1)
        (by rw [hl1]; exact Nat.lt_trans hu_lt (by omega))
        (by rw [hl1]; exact Nat.lt_trans hv_lt (by omega))
        (by rw [hl1]; omega) (by rw [hl1]; omega)
      have hu1_eq : lookup acc1 uAcc = lookup acc uAcc := by
        dsimp only [acc1]
        rw [lookup_append_left_lt (by rw [List.length_append, List.length_singleton]; omega),
          lookup_append_left_lt hu_lt]
      have hv1_eq : lookup acc1 vAcc = lookup acc vAcc := by
        dsimp only [acc1]
        rw [lookup_append_left_lt (by rw [List.length_append, List.length_singleton]; omega),
          lookup_append_left_lt hv_lt]
      have hu2_eq : lookup acc1 (2 + 38 * D) = lookup x (2 * D) := by
        dsimp only [acc1]
        rw [lookup_append_left_lt (by simp [hacc_len]), ← hacc_len, lookup_append_singleton_eq rfl]
      have hv2_eq : lookup acc1 (2 + 38 * D + 1) = lookup x (2 * D + 1) := by
        have hl' : (acc ++ [lookup x (2 * D)]).length = 2 + 38 * D + 1 := by simp [hacc_len]
        dsimp only [acc1]; rw [← hl', lookup_append_singleton_eq rfl]
      have hsum_step :
          ((List.range (D + 1)).map fun t => pairZMod3 (lookup x (2 * t)) (lookup x (2 * t + 1))).sum =
            ((List.range D).map fun t => pairZMod3 (lookup x (2 * t)) (lookup x (2 * t + 1))).sum +
              pairZMod3 (lookup x (2 * D)) (lookup x (2 * D + 1)) := by
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hpair_eq :
          pairZMod3 (lookup acc uAcc) (lookup acc vAcc) =
            ((List.range D).map fun t => pairZMod3 (lookup x (2 * t)) (lookup x (2 * t + 1))).sum := by
        rw [ih.2.1, ih.2.2]
        rcases zmod3_cases_local ((List.range D).map
            (fun t => pairZMod3 (lookup x (2 * t)) (lookup x (2 * t + 1)))).sum with h | h | h <;>
          rw [h] <;> decide
      have hu_out : 2 + 38 * (D + 1) - 12 = acc1.length + 24 := by rw [hl1]; omega
      have hv_out : 2 + 38 * (D + 1) - 1 = acc1.length + 35 := by rw [hl1]; omega
      refine ⟨by rw [hadd.1, hl1]; omega, ?_, ?_⟩
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hu_out, hsum_step]
        rw [hadd.2.2.1, hu1_eq, hv1_eq, hu2_eq, hv2_eq, hpair_eq]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hv_out, hsum_step]
        rw [hadd.2.2.2, hu1_eq, hv1_eq, hu2_eq, hv2_eq, hpair_eq]

/-- 2-output masked `ZMod 3` row gadget on `2 * D + 1` inputs `(u₀, v₀, ..., u_{D-1}, v_{D-1}, m)`
computing `encodeZMod3Pair (∑ t, val(u_t, v_t)) ⊕ (m, m)`. -/
def mod3MaskedBaseCircuit (D : Nat) : MultiOutputCircuit :=
  let base := 2 + 38 * D
  let uSum := if D = 0 then 0 else base - 12
  let vSum := if D = 0 then 1 else base - 1
  { inLen := 2 * D + 1
    gates := mod3FoldGates D ++ [.input (2 * D)] ++
      xor2Gates uSum base (base + 1) ++ xor2Gates vSum base (base + 8)
    outputs := [base + 7, base + 14] }

/-- Gate count of `mod3MaskedBaseCircuit D`. -/
@[simp] theorem mod3MaskedBaseCircuit_gates_length (D : Nat) :
    (mod3MaskedBaseCircuit D).gates.length = 2 + 38 * D + 15 := by
  simp only [mod3MaskedBaseCircuit, List.length_append, mod3FoldGates_length,
    List.length_cons, List.length_nil, xor2Gates_length]

/-- `mod3MaskedBaseCircuit D` is always oracle-free (`IsPure`). -/
theorem mod3MaskedBaseCircuit_pure (D : Nat) : (mod3MaskedBaseCircuit D).IsPure := by
  intro g hg
  simp only [mod3MaskedBaseCircuit, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with ((h1 | rfl) | h2) | h3
  · exact mod3FoldGates_pure D g h1
  · rfl
  · exact xor2Gates_pure _ _ _ g h2
  · exact xor2Gates_pure _ _ _ g h3

/-- `mod3MaskedBaseCircuit D` is always well-formed (`WellFormed`). -/
theorem mod3MaskedBaseCircuit_wf (D : Nat) : (mod3MaskedBaseCircuit D).WellFormed := by
  let L := 2 + 38 * D
  let uSum := if D = 0 then 0 else L - 12
  let vSum := if D = 0 then 1 else L - 1
  have hfold : ∀ k, k ≤ D →
      let gs := mod3FoldGates k
      ∀ (i : Nat) (hi : i < gs.length),
        OracleCircuit.Gate.valid (2 * D + 1) i (gs.get ⟨i, hi⟩) = true := by
    intro k hk
    induction k with
    | zero =>
        intro gs i hi
        have hi2 : i = 0 ∨ i = 1 := by simp [gs, mod3FoldGates] at hi; omega
        rcases hi2 with rfl | rfl <;> rfl
    | succ k ih =>
        intro gs i hi
        dsimp only [gs, mod3FoldGates] at hi ⊢
        refine valid_gate_of_prefix (fun idx => ih (Nat.le_of_lt hk) idx.val idx.isLt)
          (fun idx => ?_) i hi
        rw [mod3FoldGates_length]
        let b := 2 + 38 * k
        let ua := if k = 0 then 0 else b - 12
        let va := if k = 0 then 1 else b - 1
        have hua : ua < b := by dsimp only [ua, b]; split_ifs <;> omega
        have hva : va < b := by dsimp only [va, b]; split_ifs <;> omega
        have hkD : 2 * k + 1 < 2 * D + 1 := by omega
        have hkD0 : 2 * k < 2 * D + 1 := by omega
        rcases idx with ⟨m, hm_lt⟩
        have hm38 : m < 38 := by
          simpa [mod3FoldStep, mod3AddPairGates_length] using hm_lt
        have hm : m = 0 ∨ m = 1 ∨ (2 ≤ m ∧ m < 38) := by omega
        rcases hm with rfl | rfl | ⟨hm2, hm38'⟩
        · simp [mod3FoldStep, OracleCircuit.Gate.valid, hkD0]
        · simp [mod3FoldStep, OracleCircuit.Gate.valid, hkD]
        · let addGs := mod3AddPairGates ua va b (b + 1) (b + 2)
          obtain ⟨o, ho, hm_eq⟩ : ∃ o < 36, m = 2 + o := ⟨m - 2, by omega, by omega⟩
          subst hm_eq
          let preGs : List OracleCircuit.Gate := [.input (2 * k), .input (2 * k + 1)]
          let stepGs := preGs ++ addGs
          have hstep_len : 2 + o < stepGs.length := by simp [stepGs, preGs, addGs]; omega
          have hadd_len : o < addGs.length := by simp [addGs]; exact ho
          have hget : stepGs[2 + o]'hstep_len = addGs[o]'hadd_len := by
            have h := getElem_append_right_eq (as := preGs) (bs := addGs) (i := 2 + o)
              (by simp [preGs]) hstep_len (by simp [preGs]; exact hadd_len)
            have ha : 2 + o - preGs.length = o := by simp [preGs]
            exact h.trans (by simp [ha])
          change OracleCircuit.Gate.valid (2 * D + 1) (2 + 38 * k + (2 + o)) (stepGs[2 + o]'hstep_len) = true
          rw [hget, show 2 + 38 * k + (2 + o) = 2 + 38 * k + 2 + o by omega]
          interval_cases o <;>
            simp [addGs, mod3AddPairGates, normZMod3Gates, sumTerm3Gates, disj2Gates,
              OracleCircuit.Gate.valid] <;> omega
  refine ⟨?_, ?_⟩
  · intro i hi
    have hpref1 := hfold D (Nat.le_refl D)
    let gs1 := mod3FoldGates D ++ [.input (2 * D)]
    have hgs1_len : gs1.length = L + 1 := by simp [gs1, L]
    have hv1 : ∀ idx : Fin gs1.length,
        OracleCircuit.Gate.valid (2 * D + 1) idx.val gs1[idx.val] = true := fun idx => by
      dsimp only [gs1]
      refine valid_gate_of_prefix (fun j => hpref1 j.val j.isLt) (fun j => ?_) idx.val idx.isLt
      have hj_lt : j.val < 1 := j.isLt
      have hj0 : j.val = 0 := by omega
      simp [hj0, OracleCircuit.Gate.valid]
    let gs2 := gs1 ++ xor2Gates uSum L (L + 1)
    have hgs2_len : gs2.length = L + 8 := by simp [gs2, hgs1_len]
    have hv2 : ∀ idx : Fin gs2.length,
        OracleCircuit.Gate.valid (2 * D + 1) idx.val gs2[idx.val] = true := fun idx => by
      dsimp only [gs2]
      refine valid_gate_of_prefix hv1 (fun j => ?_) idx.val idx.isLt
      rw [hgs1_len]
      have huL : uSum < L := by dsimp only [uSum, L]; split_ifs <;> omega
      rcases j with ⟨k, hk⟩
      simp only [xor2Gates_length] at hk
      interval_cases k <;> simp [xor2Gates, OracleCircuit.Gate.valid] <;> omega
    have hgs3 : (mod3MaskedBaseCircuit D).gates = gs2 ++ xor2Gates vSum L (L + 8) := rfl
    have hi3 : i < (gs2 ++ xor2Gates vSum L (L + 8)).length := hgs3 ▸ hi
    have hv3 := valid_gate_of_prefix hv2 (fun j => by
      rw [hgs2_len]
      have hvL : vSum < L := by dsimp only [vSum, L]; split_ifs <;> omega
      rcases j with ⟨k, hk⟩
      simp only [xor2Gates_length] at hk
      interval_cases k <;> simp [xor2Gates, OracleCircuit.Gate.valid] <;> omega) i hi3
    dsimp only [mod3MaskedBaseCircuit]
    rw [List.get_eq_getElem] at hv3
    exact hv3
  · intro o ho
    rw [mod3MaskedBaseCircuit_gates_length]
    simp only [mod3MaskedBaseCircuit, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> omega

/-- Exact 2-bit evaluation of `mod3MaskedBaseCircuit D` on input word `x`. -/
theorem mod3MaskedBaseCircuit_eval (D : Nat) (x : Word) :
    let sum : ZMod 3 :=
      ((List.range D).map fun t => pairZMod3 (lookup x (2 * t)) (lookup x (2 * t + 1))).sum
    let m := lookup x (2 * D)
    evalMulti (mod3MaskedBaseCircuit D) x =
      [xor (encodeZMod3Pair sum).1 m, xor (encodeZMod3Pair sum).2 m] := by
  dsimp only
  let L := 2 + 38 * D
  let uSum := if D = 0 then 0 else L - 12
  let vSum := if D = 0 then 1 else L - 1
  have hfold := evalGates_mod3FoldGates D x
  obtain ⟨w0, hw0_def⟩ : ∃ w : Word, evalGates emptyOracle x (mod3FoldGates D) [] = w := ⟨_, rfl⟩
  dsimp only at hfold
  rw [hw0_def] at hfold
  have hw0_len : w0.length = L := hfold.1
  let w1 := w0 ++ [lookup x (2 * D)]
  have hw1_len : w1.length = L + 1 := by simp [w1, hw0_len]
  have hpre : evalGates emptyOracle x (mod3FoldGates D ++ [.input (2 * D)]) [] = w1 := by
    rw [OracleCircuit.evalGates_append, hw0_def]; rfl
  have hxor1 := evalGates_xor2Gates x w1 (a := uSum) (b := L)
    (by rw [hw1_len]; dsimp only [uSum, L]; split_ifs <;> omega) (by rw [hw1_len]; omega)
  obtain ⟨w2, hw2_def⟩ : ∃ w : Word, evalGates emptyOracle x (xor2Gates uSum L w1.length) w1 = w := ⟨_, rfl⟩
  rw [hw2_def] at hxor1
  have hw2_len : w2.length = L + 8 := by
    rw [← hw2_def, evalGates_length, xor2Gates_length, hw1_len]
  have hxor2 := evalGates_xor2Gates x w2 (a := vSum) (b := L)
    (by rw [hw2_len]; dsimp only [vSum, L]; split_ifs <;> omega) (by rw [hw2_len]; omega)
  obtain ⟨w3, hw3_def⟩ : ∃ w : Word, evalGates emptyOracle x (xor2Gates vSum L w2.length) w2 = w := ⟨_, rfl⟩
  rw [hw3_def] at hxor2
  have hu_w1 : lookup w1 uSum = lookup w0 uSum :=
    lookup_append_left_lt (by rw [hw0_len]; dsimp only [uSum, L]; split_ifs <;> omega)
  have hm_w1 : lookup w1 L = lookup x (2 * D) := by
    rw [← hw0_len]; exact lookup_append_singleton_eq rfl
  have hv_w2 : lookup w2 vSum = lookup w0 vSum := by
    rw [← hw2_def, lookup_evalGates_of_lt _ _ _ _ (by rw [hw1_len]; dsimp only [vSum, L]; split_ifs <;> omega)]
    exact lookup_append_left_lt (by rw [hw0_len]; dsimp only [vSum, L]; split_ifs <;> omega)
  have hm_w2 : lookup w2 L = lookup x (2 * D) := by
    rw [← hw2_def, lookup_evalGates_of_lt _ _ _ _ (by rw [hw1_len]; omega), hm_w1]
  have h_out0 : lookup w3 (L + 7) = lookup w2 (w1.length + 6) := by
    rw [← hw3_def, lookup_evalGates_of_lt _ _ _ _ (by rw [hw2_len]; omega), hw1_len]
  have h_out1 : L + 14 = w2.length + 6 := by rw [hw2_len]
  have hgs_eq : (mod3MaskedBaseCircuit D).gates =
      mod3FoldGates D ++ [.input (2 * D)] ++ xor2Gates uSum L (L + 1) ++
        xor2Gates vSum L (L + 8) := rfl
  have heq_gs : evalGates emptyOracle x (mod3MaskedBaseCircuit D).gates [] = w3 := by
    rw [hgs_eq, OracleCircuit.evalGates_append, OracleCircuit.evalGates_append, hpre,
      show L + 1 = w1.length from hw1_len.symm, hw2_def,
      show L + 8 = w2.length from hw2_len.symm, hw3_def]
  have hm_eq : evalMulti (mod3MaskedBaseCircuit D) x =
      [evalPureAt (mod3MaskedBaseCircuit D).gates x (L + 7),
       evalPureAt (mod3MaskedBaseCircuit D).gates x (L + 14)] := rfl
  rw [hm_eq]
  dsimp only [evalPureAt]
  rw [heq_gs]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
  · rw [h_out0, hxor1, hu_w1, hm_w1, hfold.2.1]
  · rw [h_out1, hxor2, hv_w2, hm_w2, hfold.2.2]

/-- Relocated gate list for `m` multi-output copies of `C` wired by `wireMap : Fin m → Nat → Nat`. -/
def nwMultiGates {m : Nat} (wireMap : Fin m → Nat → Nat) (C : MultiOutputCircuit) :
    Nat → List OracleCircuit.Gate
  | 0 => []
  | j + 1 =>
      let w := if h : j < m then wireMap ⟨j, h⟩ else fun _ => 0
      nwMultiGates wireMap C j ++ C.gates.map (relocGate w (j * C.gates.length))

/-- `nwMultiGates wireMap C j` has exact length `j * C.gates.length`. -/
@[simp] theorem nwMultiGates_length {m : Nat} (wireMap : Fin m → Nat → Nat)
    (C : MultiOutputCircuit) (j : Nat) :
    (nwMultiGates wireMap C j).length = j * C.gates.length := by
  induction j with
  | zero => simp [nwMultiGates]
  | succ j ih => rw [nwMultiGates, List.length_append, List.length_map, ih, Nat.succ_mul]

/-- Multi-output Nisan–Wigderson circuit combinator mapping `d` seed inputs to
`m * C.outputs.length` output bits. -/
def nwMultiCircuit {m : Nat} (d : Nat) (wireMap : Fin m → Nat → Nat)
    (C : MultiOutputCircuit) : MultiOutputCircuit where
  inLen := d
  gates := nwMultiGates wireMap C m
  outputs := (List.finRange m).flatMap fun i =>
    C.outputs.map fun o => i.val * C.gates.length + o

/-- Size and dimension summary for `nwMultiCircuit d wireMap C`. -/
theorem nwMultiCircuit_size {m : Nat} (d : Nat) (wireMap : Fin m → Nat → Nat)
    (C : MultiOutputCircuit) :
    (nwMultiCircuit d wireMap C).inLen = d ∧
    (nwMultiCircuit d wireMap C).outputs.length = m * C.outputs.length ∧
    (nwMultiCircuit d wireMap C).gates.length = m * C.gates.length := by
  refine ⟨rfl, ?_, nwMultiGates_length wireMap C m⟩
  dsimp only [nwMultiCircuit]
  have hlen : ∀ l : List (Fin m),
      (l.flatMap fun i : Fin m => C.outputs.map fun o => i.val * C.gates.length + o).length =
        l.length * C.outputs.length := by
    intro l; induction l with
    | nil => simp
    | cons _ _ ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
          List.length_cons, Nat.succ_mul]
        omega
  rw [hlen, List.length_finRange]

/-- `nwMultiCircuit` is pure whenever `C` is pure. -/
theorem nwMultiCircuit_pure {m : Nat} (d : Nat) (wireMap : Fin m → Nat → Nat)
    (C : MultiOutputCircuit) (hp : C.IsPure) : (nwMultiCircuit d wireMap C).IsPure := by
  intro g hg
  have hgen : ∀ j, ∀ g ∈ nwMultiGates wireMap C j, isPureGate g = true := by
    intro j; induction j with
    | zero => intro _ h; cases h
    | succ j ih =>
        intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact ih g h1
        · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp h2
          exact relocGate_pure _ _ g₀ (hp g₀ hg₀)
  exact hgen m g hg

/-- `nwMultiCircuit` is well-formed whenever `C` is well-formed and `wireMap` sends valid inputs
of `C` strictly below `d`. -/
theorem nwMultiCircuit_wf {m : Nat} (d : Nat) (wireMap : Fin m → Nat → Nat)
    (C : MultiOutputCircuit) (hwf : C.WellFormed)
    (hmap : ∀ (i : Fin m) (idx : Nat), idx < C.inLen → wireMap i idx < d) :
    (nwMultiCircuit d wireMap C).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hgen : ∀ k, k ≤ m → ∀ idx : Fin (nwMultiGates wireMap C k).length,
        OracleCircuit.Gate.valid d idx.val ((nwMultiGates wireMap C k).get idx) = true := by
      intro k; induction k with
      | zero => intro _ idx; exact False.elim (Nat.not_lt_zero _ idx.isLt)
      | succ k ih =>
          intro hkm idx
          let gsPrev := nwMultiGates wireMap C k
          let gsCur := nwMultiGates wireMap C (k + 1)
          have hcurL : gsCur.length = (k + 1) * C.gates.length := nwMultiGates_length wireMap C (k + 1)
          have hpref : gsPrev.length = k * C.gates.length := nwMultiGates_length wireMap C k
          have hi' : idx.val < (k + 1) * C.gates.length := hcurL ▸ idx.isLt
          let w := if h : k < m then wireMap ⟨k, h⟩ else fun _ => 0
          have hsplit : gsCur = gsPrev ++ C.gates.map (relocGate w (k * C.gates.length)) := rfl
          change OracleCircuit.Gate.valid d idx.val gsCur[idx.val] = true
          by_cases hlt : idx.val < gsPrev.length
          · rw [show gsCur[idx.val] = gsPrev[idx.val] by simp only [hsplit, List.getElem_append_left hlt]]
            exact ih (Nat.le_of_lt hkm) ⟨idx.val, hlt⟩
          · have hge : gsPrev.length ≤ idx.val := Nat.le_of_not_lt hlt
            let o := idx.val - k * C.gates.length
            have ho : o < C.gates.length := by dsimp only [o]; rw [Nat.succ_mul] at hi'; omega
            have hget : gsCur[idx.val] = relocGate w (k * C.gates.length) C.gates[o] := by
              simp only [hsplit, List.getElem_append_right hge, List.getElem_map]
              congr 1; simp [o, hpref]
            rw [hget]
            have hgv := hwf.1 o ho
            cases hgo : C.gates[o] with
            | falsum => rfl
            | verum => rfl
            | input jdx =>
                rw [hgo] at hgv
                have hidx : jdx < C.inLen := of_decide_eq_true hgv
                dsimp only [relocGate, OracleCircuit.Gate.valid]
                rw [decide_eq_true_eq]
                dsimp only [w]
                have hklt : k < m := Nat.lt_of_succ_le hkm
                simp only [hklt, ↓reduceDIte]
                exact hmap ⟨k, hkm⟩ jdx hidx
            | neg a =>
                rw [hgo] at hgv
                have ha : a < o := of_decide_eq_true hgv
                dsimp only [relocGate, OracleCircuit.Gate.valid]; rw [decide_eq_true_eq]; dsimp only [o] at ha; omega
            | conj a b =>
                rw [hgo] at hgv
                obtain ⟨ha, hb⟩ := of_decide_eq_true hgv
                dsimp only [relocGate, OracleCircuit.Gate.valid]; rw [decide_eq_true_eq]; dsimp only [o] at ha hb; omega
            | oracle is =>
                rw [hgo] at hgv
                dsimp only [relocGate, OracleCircuit.Gate.valid] at hgv ⊢
                rw [List.all_eq_true] at hgv ⊢
                intro u hu
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
                have halt : a < o := of_decide_eq_true (hgv a ha)
                rw [decide_eq_true_eq]; dsimp only [o] at halt; omega
    exact hgen m (Nat.le_refl m) ⟨i, hi⟩
  · intro out hout
    simp only [nwMultiCircuit, List.mem_flatMap, List.mem_map] at hout
    obtain ⟨i, _, o, ho, rfl⟩ := hout
    dsimp only [nwMultiCircuit]
    rw [nwMultiGates_length]
    exact ProofComplexityGenerators.block_lt i.isLt (hwf.2 o ho)

/-- Block evaluation of `nwMultiGates`: gate `(t, o)` reads `x_t` matching `wireMap ⟨t, ht⟩`
whenever `wireMap` sends valid inputs of `C` to positions matching `x_t` and out-of-range inputs
of `C` are unused (`C.WellFormed`). -/
theorem evalPureAt_nwMultiGates {m : Nat} (wireMap : Fin m → Nat → Nat) (C : MultiOutputCircuit)
    (z : Word) {t : Nat} (ht : t < m) (x_t : Word)
    (hx : ∀ idx, lookup z (wireMap ⟨t, ht⟩ idx) = lookup x_t idx)
    (o : Nat) (ho : o < C.gates.length) :
    evalPureAt (nwMultiGates wireMap C m) z (t * C.gates.length + o) = evalPureAt C.gates x_t o := by
  have hgen : ∀ k, k ≤ m → t < k →
      evalPureAt (nwMultiGates wireMap C k) z (t * C.gates.length + o) = evalPureAt C.gates x_t o := by
    intro k; induction k with
    | zero => intro _ h0; exact absurd h0 (Nat.not_lt_zero _)
    | succ k ih =>
        intro hk htk
        have hlen : (evalGates emptyOracle z (nwMultiGates wireMap C k) []).length =
            k * C.gates.length := by
          rw [evalGates_length, List.length_nil, Nat.zero_add, nwMultiGates_length]
        rcases Nat.lt_succ_iff_lt_or_eq.mp htk with hlt | heq
        · have hprev_lt : t * C.gates.length + o <
              (evalGates emptyOracle z (nwMultiGates wireMap C k) []).length := by
            rw [hlen]; exact ProofComplexityGenerators.block_lt hlt ho
          rw [← ih (Nat.le_of_lt hk) hlt]
          dsimp only [evalPureAt, nwMultiGates]
          rw [OracleCircuit.evalGates_append, lookup_evalGates_of_lt _ _ _ _ hprev_lt]
        · subst heq
          dsimp only [evalPureAt, nwMultiGates]
          rw [OracleCircuit.evalGates_append]
          simp only [ht, ↓reduceDIte]
          let acc := evalGates emptyOracle z (nwMultiGates wireMap C t) []
          have hrel := evalGates_reloc emptyOracle z x_t (wireMap ⟨t, ht⟩) hx acc C.gates []
          rw [hlen, List.append_nil] at hrel
          rw [hrel, ← hlen, lookup_append_right_add]
  exact hgen m (Nat.le_refl m) ht

/-- Exact output evaluation of `nwMultiCircuit d wireMap C` at `(i, q)`. -/
theorem evalMulti_nwMultiCircuit_get {m : Nat} (d : Nat) (wireMap : Fin m → Nat → Nat)
    (C : MultiOutputCircuit) (z : Word) (i : Fin m) (q : Fin C.outputs.length)
    (x_i : Word) (hx : ∀ idx, lookup z (wireMap i idx) = lookup x_i idx)
    (hwf : C.WellFormed) :
    lookup (evalMulti (nwMultiCircuit d wireMap C) z) (i.val * C.outputs.length + q.val) =
      lookup (evalMulti C x_i) q.val := by
  have hlen : i.val * C.outputs.length + q.val <
      (evalMulti (nwMultiCircuit d wireMap C) z).length := by
    rw [evalMulti_length, (nwMultiCircuit_size d wireMap C).2.1]
    exact ProofComplexityGenerators.block_lt i.isLt q.isLt
  have hlen_out : i.val * C.outputs.length + q.val < (nwMultiCircuit d wireMap C).outputs.length := by
    rw [(nwMultiCircuit_size d wireMap C).2.1]
    exact ProofComplexityGenerators.block_lt i.isLt q.isLt
  have hget_out : (nwMultiCircuit d wireMap C).outputs[i.val * C.outputs.length + q.val]'hlen_out =
      i.val * C.gates.length + C.outputs[q.val] := by
    dsimp only [nwMultiCircuit]
    have hsplit : ∀ (l : List (Fin m)), ∀ a (ha : a < l.length) b (hb : b < C.outputs.length),
        let flat := l.flatMap fun k => C.outputs.map fun o => k.val * C.gates.length + o
        ∀ hfl : a * C.outputs.length + b < flat.length,
          flat[a * C.outputs.length + b]'hfl = l[a].val * C.gates.length + C.outputs[b] := by
      intro l
      induction l with
      | nil => intro a ha; exact absurd ha (Nat.not_lt_zero _)
      | cons k ks ih =>
          intro a ha b hb flat hfl
          cases a with
          | zero =>
              dsimp only [flat]
              simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add]
              rw [List.getElem_append_left (by simp [hb]), List.getElem_map]
              rfl
          | succ a' =>
              have ha' : a' < ks.length := Nat.lt_of_succ_lt_succ ha
              have hlen_hd : (C.outputs.map fun o => k.val * C.gates.length + o).length =
                  C.outputs.length := List.length_map _
              have hge : C.outputs.length ≤ (a' + 1) * C.outputs.length + b := by
                rw [Nat.succ_mul]; omega
              dsimp only [flat]
              simp only [List.flatMap_cons]
              rw [List.getElem_append_right (by rw [hlen_hd]; exact hge)]
              have harith : (a' + 1) * C.outputs.length + b -
                  (List.map (fun o => k.val * C.gates.length + o) C.outputs).length =
                  a' * C.outputs.length + b := by
                rw [hlen_hd, Nat.succ_mul]; omega
              simp only [harith]
              have hk_len : ∀ l' : List (Fin m),
                  (l'.flatMap fun k => C.outputs.map fun o =>
                    k.val * C.gates.length + o).length = l'.length * C.outputs.length := by
                intro l'
                induction l' with
                | nil => simp
                | cons _ tl ih2 =>
                    simp only [List.flatMap_cons, List.length_append, List.length_map, ih2,
                      List.length_cons, Nat.succ_mul]
                    rw [Nat.add_comm]
              exact ih a' ha' b hb (by rw [hk_len ks]; exact ProofComplexityGenerators.block_lt ha' hb)
    have hfr_len : (List.finRange m).length = m := List.length_finRange
    have hfr_len_flat : ((List.finRange m).flatMap fun k => C.outputs.map fun o =>
        k.val * C.gates.length + o).length = m * C.outputs.length := by
      have hsz := (nwMultiCircuit_size d wireMap C).2.1
      dsimp only [nwMultiCircuit] at hsz
      exact hsz
    have hs := hsplit (List.finRange m) i.val (by rw [hfr_len]; exact i.isLt) q.val q.isLt
      (by rw [hfr_len_flat]; exact ProofComplexityGenerators.block_lt i.isLt q.isLt)
    simp only [List.getElem_finRange] at hs
    exact hs
  have hlen_map : i.val * C.outputs.length + q.val <
      ((nwMultiCircuit d wireMap C).outputs.map (evalPureAt (nwMultiCircuit d wireMap C).gates z)).length := by
    rw [List.length_map]; exact hlen_out
  have hlhs_map : lookup (evalMulti (nwMultiCircuit d wireMap C) z) (i.val * C.outputs.length + q.val) =
      evalPureAt (nwMultiGates wireMap C m) z
        ((nwMultiCircuit d wireMap C).outputs[i.val * C.outputs.length + q.val]'hlen_out) := by
    dsimp only [evalMulti]
    rw [lookup_eq_getElem hlen_map, List.getElem_map]
    rfl
  have hql_map : q.val < (C.outputs.map (evalPureAt C.gates x_i)).length := by
    rw [List.length_map]; exact q.isLt
  have hrhs_map : lookup (evalMulti C x_i) q.val = evalPureAt C.gates x_i (C.outputs[q.val]) := by
    dsimp only [evalMulti]
    rw [lookup_eq_getElem hql_map, List.getElem_map]
  rw [hlhs_map, hrhs_map, hget_out]
  exact evalPureAt_nwMultiGates wireMap C z i.isLt x_i hx _ (hwf.2 _ (List.getElem_mem q.isLt))

/-- Input wire mapping for row `i` of `nwMod3MaskedCircuit` given an `m × n` matrix `A` with row
weight `D`: reads `(2 * col, 2 * col + 1)` from `uv` (`Fin (2 * n)`) and mask bit `2 * n + i`. -/
def mod3MaskedWireMap {m n : Nat} (A : F2Matrix m n) (D : Nat) (i : Fin m) (idx : Nat) : Nat :=
  let rs := rowSupport A i
  if idx < 2 * D then
    match rs[idx / 2]? with
    | some j => if idx % 2 = 0 then 2 * j.val else 2 * j.val + 1
    | none => 2 * n + m
  else if idx = 2 * D then 2 * n + i.val
  else 2 * n + m

/-- `mod3MaskedWireMap` maps every valid input index `< 2 * D + 1` strictly below `2 * n + m`
whenever every row of `A` has exact Hamming weight `D`. -/
theorem mod3MaskedWireMap_lt {m n D : Nat} (A : F2Matrix m n) (hwt : HasExactRowWeight A D)
    (i : Fin m) {idx : Nat} (hidx : idx < 2 * D + 1) :
    mod3MaskedWireMap A D i idx < 2 * n + m := by
  dsimp only [mod3MaskedWireMap]
  let rs := rowSupport A i
  by_cases hlt : idx < 2 * D
  · simp only [hlt, ↓reduceIte]
    have hdiv : idx / 2 < rs.length := by dsimp only [rs]; rw [hwt i]; omega
    change (match rs[idx / 2]? with | some j => _ | none => 2 * n + m) < 2 * n + m
    rw [List.getElem?_eq_getElem hdiv]
    have hj := (rs[idx / 2]'hdiv).isLt
    by_cases he : idx % 2 = 0 <;> simp only [he, ↓reduceIte] <;> omega
  · have heq : idx = 2 * D := by omega
    simp only [hlt, ↓reduceIte, heq, Nat.lt_irrefl]
    have hi := i.isLt
    omega

/-- Masked `Mod_3` multi-output Nisan–Wigderson circuit on `2 * n + m` seed/mask bits outputting
`2 * m` bits: `(encodeZMod3Pair (zmodRowEval A (mod3ColVal y) i) ⊕ (mask i, mask i))_{i < m}`. -/
def nwMod3MaskedCircuit {m n : Nat} (D : Nat) (A : F2Matrix m n) : MultiOutputCircuit :=
  nwMultiCircuit (2 * n + m) (mod3MaskedWireMap A D) (mod3MaskedBaseCircuit D)

/-- Exact input, gate, and output dimensions of `nwMod3MaskedCircuit D A`. -/
theorem nwMod3MaskedCircuit_size {m n : Nat} (D : Nat) (A : F2Matrix m n) :
    (nwMod3MaskedCircuit D A).inLen = 2 * n + m ∧
    (nwMod3MaskedCircuit D A).outputs.length = 2 * m ∧
    (nwMod3MaskedCircuit D A).gates.length = m * (2 + 38 * D + 15) := by
  have hs := nwMultiCircuit_size (2 * n + m) (mod3MaskedWireMap A D) (mod3MaskedBaseCircuit D)
  dsimp only [nwMod3MaskedCircuit]
  refine ⟨hs.1, ?_, ?_⟩
  · have hout : (mod3MaskedBaseCircuit D).outputs.length = 2 := by simp [mod3MaskedBaseCircuit]
    rw [hs.2.1, hout, Nat.mul_comm]
  · rw [hs.2.2, mod3MaskedBaseCircuit_gates_length]

/-- `nwMod3MaskedCircuit D A` is always oracle-free (`IsPure`). -/
theorem nwMod3MaskedCircuit_pure {m n : Nat} (D : Nat) (A : F2Matrix m n) :
    (nwMod3MaskedCircuit D A).IsPure :=
  nwMultiCircuit_pure _ _ _ (mod3MaskedBaseCircuit_pure D)

/-- `nwMod3MaskedCircuit D A` is well-formed whenever `A` has exact row weight `D`. -/
theorem nwMod3MaskedCircuit_wf {m n : Nat} (D : Nat) (A : F2Matrix m n)
    (hwt : HasExactRowWeight A D) : (nwMod3MaskedCircuit D A).WellFormed :=
  nwMultiCircuit_wf _ _ _ (mod3MaskedBaseCircuit_wf D) fun i idx hidx =>
    mod3MaskedWireMap_lt A hwt i (idx := idx) hidx

/-- Concatenate a `2 * n`-bit `Mod_3` vector `y` and `m`-bit mask `mask` into a `(2 * n + m)`-bit
input word for `nwMod3MaskedCircuit`. -/
def packMod3Mask {m n : Nat} (y : Assignment (2 * n)) (mask : Fin m → Bool) : Word :=
  finVecToWord y ++ finVecToWord mask

/-- Length of `packMod3Mask y mask` equals `2 * n + m`. -/
@[simp] theorem packMod3Mask_length {m n : Nat} (y : Assignment (2 * n)) (mask : Fin m → Bool) :
    (packMod3Mask y mask).length = 2 * n + m := by
  simp [packMod3Mask, finVecToWord_length]

/-- Reading input `idx` of `packMod3Mask y mask`. -/
theorem lookup_packMod3Mask {m n : Nat} (y : Assignment (2 * n)) (mask : Fin m → Bool)
    (idx : Nat) :
    lookup (packMod3Mask y mask) idx =
      if h1 : idx < 2 * n then y ⟨idx, h1⟩
      else if h2 : idx < 2 * n + m then mask ⟨idx - 2 * n, by omega⟩
      else false := by
  dsimp only [packMod3Mask]
  by_cases h1 : idx < 2 * n
  · rw [lookup_append_left_lt (by rw [finVecToWord_length]; exact h1)]
    have hy := lookup_finVecToWord y ⟨idx, h1⟩
    simp only [h1, ↓reduceDIte]
    exact hy
  · have hidx_eq : idx = (finVecToWord y).length + (idx - 2 * n) := by
      rw [finVecToWord_length]; omega
    conv_lhs => rw [hidx_eq]
    rw [lookup_append_right_add]
    by_cases h2 : idx < 2 * n + m
    · simp only [h1, ↓reduceDIte, h2]
      exact lookup_finVecToWord mask ⟨idx - 2 * n, by omega⟩
    · simp only [h1, ↓reduceDIte, h2]
      exact lookup_of_le (by rw [finVecToWord_length]; omega)

private theorem rowSupport_map_sum_eq_zmodRowEval {m n : Nat} (A : F2Matrix m n)
    (x : Fin n → ZMod 3) (i : Fin m) :
    ((rowSupport A i).map x).sum = zmodRowEval A x i := rfl

/-- Exact evaluation of `nwMod3MaskedCircuit D A` on `packMod3Mask y mask` at output row `i`. -/
theorem nwMod3MaskedCircuit_eval {m n D : Nat} (A : F2Matrix m n) (hwt : HasExactRowWeight A D)
    (y : Assignment (2 * n)) (mask : Fin m → Bool) (i : Fin m) :
    lookup (evalMulti (nwMod3MaskedCircuit D A) (packMod3Mask y mask)) (2 * i.val) =
      xor (encodeZMod3Pair (zmodRowEval A (mod3ColVal y) i)).1 (mask i) ∧
    lookup (evalMulti (nwMod3MaskedCircuit D A) (packMod3Mask y mask)) (2 * i.val + 1) =
      xor (encodeZMod3Pair (zmodRowEval A (mod3ColVal y) i)).2 (mask i) := by
  let x_i : Word :=
    ((List.range (2 * D)).map fun idx =>
        lookup (packMod3Mask y mask) (mod3MaskedWireMap A D i idx)) ++ [mask i]
  have hx_i_len : x_i.length = 2 * D + 1 := by simp [x_i]
  have hx : ∀ idx, lookup (packMod3Mask y mask) (mod3MaskedWireMap A D i idx) = lookup x_i idx := by
    intro idx
    by_cases hlt : idx < 2 * D
    · have hlen1 : idx < ((List.range (2 * D)).map fun k =>
          lookup (packMod3Mask y mask) (mod3MaskedWireMap A D i k)).length := by simpa using hlt
      rw [lookup_append_left_lt hlen1, lookup_eq_getElem hlen1]
      simp [hlt]
    · by_cases heq : idx = 2 * D
      · subst heq
        have hlen1 : ((List.range (2 * D)).map fun k =>
            lookup (packMod3Mask y mask) (mod3MaskedWireMap A D i k)).length = 2 * D := by simp
        dsimp only [x_i]
        rw [lookup_append_singleton_eq hlen1]
        dsimp only [mod3MaskedWireMap]
        simp only [Nat.lt_irrefl, ↓reduceIte, lookup_packMod3Mask]
        have h1 : ¬ 2 * n + i.val < 2 * n := by omega
        have h2 : 2 * n + i.val < 2 * n + m := by have := i.isLt; omega
        simp only [h1, ↓reduceDIte, h2, Nat.add_sub_cancel_left]
      · have hgt : 2 * D < idx := by omega
        have hle_x : x_i.length ≤ idx := by rw [hx_i_len]; omega
        rw [lookup_of_le hle_x]
        dsimp only [mod3MaskedWireMap]
        simp only [hlt, heq, ↓reduceIte]
        exact lookup_of_le (by rw [packMod3Mask_length])
  have hev_base := mod3MaskedBaseCircuit_eval D x_i
  have hsum_eq :
      ((List.range D).map fun t => pairZMod3 (lookup x_i (2 * t)) (lookup x_i (2 * t + 1))).sum =
        zmodRowEval A (mod3ColVal y) i := by
    rw [← rowSupport_map_sum_eq_zmodRowEval A (mod3ColVal y) i]
    have hlen_rs : (rowSupport A i).length = D := hwt i
    let rs := rowSupport A i
    have hmap_eq :
        (List.range D).map (fun t => pairZMod3 (lookup x_i (2 * t)) (lookup x_i (2 * t + 1))) =
          rs.map (mod3ColVal y) := by
      refine List.ext_getElem (by simp [rs, hlen_rs]) fun t ht1 ht2 => ?_
      have htD : t < D := by simpa using ht1
      have h2t : 2 * t < 2 * D := by omega
      have h2t1 : 2 * t + 1 < 2 * D := by omega
      rw [List.getElem_map, List.getElem_range, List.getElem_map, ← hx (2 * t), ← hx (2 * t + 1)]
      dsimp only [mod3MaskedWireMap]
      have hdiv0 : (2 * t) / 2 = t := by omega
      have hdiv1 : (2 * t + 1) / 2 = t := by omega
      have hmod0 : (2 * t) % 2 = 0 := by omega
      have hmod1 : (2 * t + 1) % 2 ≠ 0 := by omega
      simp only [h2t, h2t1, ↓reduceIte, hdiv0, hdiv1, hmod0, hmod1]
      have hrs_t : t < rs.length := by dsimp only [rs]; rw [hlen_rs]; exact htD
      change pairZMod3 (lookup (packMod3Mask y mask) (match rs[t]? with
          | some j => 2 * j.val | none => 2 * n + m))
        (lookup (packMod3Mask y mask) (match rs[t]? with
          | some j => 2 * j.val + 1 | none => 2 * n + m)) = mod3ColVal y (rs[t]'hrs_t)
      rw [List.getElem?_eq_getElem hrs_t]
      have hc0 : 2 * (rs[t]'hrs_t).val < 2 * n := by have := (rs[t]'hrs_t).isLt; omega
      have hc1 : 2 * (rs[t]'hrs_t).val + 1 < 2 * n := by have := (rs[t]'hrs_t).isLt; omega
      rw [lookup_packMod3Mask, lookup_packMod3Mask]
      simp only [hc0, hc1, ↓reduceDIte]
      rfl
    rw [hmap_eq]
  have hm_eq : lookup x_i (2 * D) = mask i := by
    rw [← hx (2 * D)]
    dsimp only [mod3MaskedWireMap]
    simp only [Nat.lt_irrefl, ↓reduceIte, lookup_packMod3Mask]
    have h1 : ¬ 2 * n + i.val < 2 * n := by omega
    have h2 : 2 * n + i.val < 2 * n + m := by have := i.isLt; omega
    simp only [h1, ↓reduceDIte, h2, Nat.add_sub_cancel_left]
  rw [hsum_eq, hm_eq] at hev_base
  have hq0 := evalMulti_nwMultiCircuit_get (2 * n + m) (mod3MaskedWireMap A D)
    (mod3MaskedBaseCircuit D) (packMod3Mask y mask) i ⟨0, by simp [mod3MaskedBaseCircuit]⟩ x_i hx
    (mod3MaskedBaseCircuit_wf D)
  have hq1 := evalMulti_nwMultiCircuit_get (2 * n + m) (mod3MaskedWireMap A D)
    (mod3MaskedBaseCircuit D) (packMod3Mask y mask) i ⟨1, by simp [mod3MaskedBaseCircuit]⟩ x_i hx
    (mod3MaskedBaseCircuit_wf D)
  rw [show i.val * (mod3MaskedBaseCircuit D).outputs.length + (0 : Nat) = 2 * i.val by
    simp [mod3MaskedBaseCircuit, Nat.mul_comm]] at hq0
  rw [show i.val * (mod3MaskedBaseCircuit D).outputs.length + (1 : Nat) = 2 * i.val + 1 by
    simp [mod3MaskedBaseCircuit, Nat.mul_comm]] at hq1
  rw [hev_base] at hq0 hq1
  exact ⟨hq0, hq1⟩

/-- Canonical row mask bit extracted from candidate `b : Word` (`b_{2i} ∧ b_{2i+1}`). -/
def maskOfWord {m : Nat} (b : Word) (i : Fin m) : Bool :=
  lookup b (2 * i.val) && lookup b (2 * i.val + 1)

/-- Canonical `ZMod 3` right-hand side extracted from candidate `b : Word` after unmasking
by `maskOfWord b`. -/
def rhsOfWord {m : Nat} (b : Word) (i : Fin m) : ZMod 3 :=
  pairZMod3 (xor (lookup b (2 * i.val)) (maskOfWord b i))
    (xor (lookup b (2 * i.val + 1)) (maskOfWord b i))

/-- Re-encoding `rhsOfWord b i` and unmasking by `maskOfWord b i` recovers `(b_{2i}, b_{2i+1})`. -/
theorem encodeZMod3Pair_rhsOfWord {m : Nat} (b : Word) (i : Fin m) :
    xor (encodeZMod3Pair (rhsOfWord b i)).1 (maskOfWord b i) = lookup b (2 * i.val) ∧
    xor (encodeZMod3Pair (rhsOfWord b i)).2 (maskOfWord b i) = lookup b (2 * i.val + 1) := by
  dsimp only [rhsOfWord, maskOfWord]
  suffices h : ∀ u v : Bool,
      xor (encodeZMod3Pair (pairZMod3 (xor u (u && v)) (xor v (u && v)))).1 (u && v) = u ∧
      xor (encodeZMod3Pair (pairZMod3 (xor u (u && v)) (xor v (u && v)))).2 (u && v) = v from
    h (lookup b (2 * i.val)) (lookup b (2 * i.val + 1))
  intro u v
  cases u <;> cases v <;> decide

/-- Injectivity of `encodeZMod3Pair`: two `ZMod 3` scalars with equal canonical encodings are equal. -/
theorem encodeZMod3Pair_injective {t₁ t₂ : ZMod 3} (h : encodeZMod3Pair t₁ = encodeZMod3Pair t₂) :
    t₁ = t₂ := by
  fin_cases t₁ <;> fin_cases t₂ <;> first | rfl | exact absurd h (by decide)

/-- **Avoidance-to-Unsat Bridge for `nwMod3MaskedCircuit`:**
if no `y` hits `b` under `maskOfWord b`, then `mod3LinearSystemCNF A (rhsOfWord b)` is
unconditionally unsatisfiable. -/
theorem nwMod3Masked_avoid_implies_mod3_unsat {m n D : Nat} (A : F2Matrix m n)
    (hwt : HasExactRowWeight A D) {b : Word} (hb : b.length = 2 * m)
    (havoid : ∀ y : Assignment (2 * n),
      evalMulti (nwMod3MaskedCircuit D A) (packMod3Mask y (maskOfWord (m := m) b)) ≠ b) :
    (BoundaryExpanderKCNFCore.mod3LinearSystemCNF A (rhsOfWord b)).Unsatisfiable := by
  intro y
  by_contra hsat
  have htrue : (BoundaryExpanderKCNFCore.mod3LinearSystemCNF A (rhsOfWord b)).eval y = true :=
    Bool.eq_true_of_not_eq_false hsat
  have heval := (BoundaryExpanderKCNFCore.mod3LinearSystemCNF_eval_iff A (rhsOfWord b) y).mp htrue
  apply havoid y
  refine List.ext_getElem (by
    rw [evalMulti_length, (nwMod3MaskedCircuit_size D A).2.1, hb]) fun idx h1 h2 => ?_
  have him : idx / 2 < m := by rw [hb] at h2; omega
  let i : Fin m := ⟨idx / 2, him⟩
  have hev := nwMod3MaskedCircuit_eval A hwt y (maskOfWord (m := m) b) i
  rw [heval.2] at hev
  have hrec := encodeZMod3Pair_rhsOfWord b i
  rw [← hev.1] at hrec
  rw [← hev.2] at hrec
  rw [← lookup_eq_getElem h1, ← lookup_eq_getElem h2]
  rcases Nat.even_or_odd' idx with ⟨k, rfl | rfl⟩
  · have hdiv : 2 * k / 2 = k := by omega
    simpa [i, hdiv] using hrec.1
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    simpa [i, hdiv] using hrec.2

/-- Wire relocation map inside `muxMultiCircuit`: valid payload inputs `idx < L` shift by `+1`;
out-of-range inputs point to sentinel `1 + K` (guaranteed `false` on `1 + K`-bit inputs). -/
def muxInputMap (K L idx : Nat) : Nat :=
  if idx < L then idx + 1 else 1 + K

/-- Build `M` multiplexer blocks selecting between `outs₁.getD i 0` and `g₁ + outs₂.getD i 0`. -/
def muxLayerGates (g₁ g₂ : Nat) (outs₁ outs₂ : List Nat) : Nat → List OracleCircuit.Gate
  | 0 => []
  | i + 1 =>
      muxLayerGates g₁ g₂ outs₁ outs₂ i ++
        muxGates (g₁ + g₂) (outs₁.getD i 0) (g₁ + outs₂.getD i 0) (g₁ + g₂ + 1 + 7 * i)

/-- Length of `muxLayerGates` equals `7 * M`. -/
@[simp] theorem muxLayerGates_length (g₁ g₂ : Nat) (outs₁ outs₂ : List Nat) (M : Nat) :
    (muxLayerGates g₁ g₂ outs₁ outs₂ M).length = 7 * M := by
  induction M with
  | zero => simp [muxLayerGates]
  | succ i ih => simp [muxLayerGates, ih]; omega

/-- Every gate in `muxLayerGates` is pure. -/
theorem muxLayerGates_pure (g₁ g₂ : Nat) (outs₁ outs₂ : List Nat) :
    ∀ M, ∀ g ∈ muxLayerGates g₁ g₂ outs₁ outs₂ M, isPureGate g = true
  | 0, _, h => nomatch h
  | i + 1, g, h => by
      rcases List.mem_append.mp h with h1 | h2
      · exact muxLayerGates_pure g₁ g₂ outs₁ outs₂ i g h1
      · exact muxGates_pure _ _ _ _ g h2

/-- **Pure 2-to-1 Multiplexed Multi-Output Circuit (`muxMultiCircuit`):**
takes selector bit `0` and `K` shared payload wires `1..K`, computing `G₁` when `s = true` and `G₂`
when `s = false`. -/
def muxMultiCircuit (K : Nat) (G₁ G₂ : MultiOutputCircuit) : MultiOutputCircuit :=
  let g₁ := G₁.gates.length
  let g₂ := G₂.gates.length
  let M := G₁.outputs.length
  { inLen := 1 + K
    gates := G₁.gates.map (relocGate (muxInputMap K G₁.inLen) 0) ++
      G₂.gates.map (relocGate (muxInputMap K G₂.inLen) g₁) ++
      [.input 0] ++
      muxLayerGates g₁ g₂ G₁.outputs G₂.outputs M
    outputs := (List.range M).map fun i => g₁ + g₂ + 1 + 7 * i + 6 }

/-- `muxMultiCircuit K G₁ G₂` is pure whenever both `G₁` and `G₂` are pure. -/
theorem muxMultiCircuit_pure (K : Nat) (G₁ G₂ : MultiOutputCircuit)
    (h1 : G₁.IsPure) (h2 : G₂.IsPure) : (muxMultiCircuit K G₁ G₂).IsPure := by
  intro g hg
  simp only [muxMultiCircuit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((hg1 | hg2) | rfl) | hmux
  · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg1
    exact relocGate_pure _ _ g₀ (h1 g₀ hg₀)
  · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg2
    exact relocGate_pure _ _ g₀ (h2 g₀ hg₀)
  · rfl
  · exact muxLayerGates_pure _ _ _ _ _ g hmux

/-- `muxMultiCircuit K G₁ G₂` is well-formed whenever `G₁, G₂` are well-formed, fit within `K`,
and have matching output lengths. -/
theorem muxMultiCircuit_wf (K : Nat) (G₁ G₂ : MultiOutputCircuit)
    (hwf1 : G₁.WellFormed) (hwf2 : G₂.WellFormed)
    (h1K : G₁.inLen ≤ K) (h2K : G₂.inLen ≤ K) (hm : G₁.outputs.length = G₂.outputs.length) :
    (muxMultiCircuit K G₁ G₂).WellFormed := by
  let g₁ := G₁.gates.length
  let g₂ := G₂.gates.length
  let M := G₁.outputs.length
  let pre1 := G₁.gates.map (relocGate (muxInputMap K G₁.inLen) 0)
  let pre2 := G₂.gates.map (relocGate (muxInputMap K G₂.inLen) g₁)
  let pre12 := pre1 ++ pre2
  let pre12s := pre12 ++ [.input 0]
  have hp1 : pre1.length = g₁ := List.length_map _
  have hp2 : pre2.length = g₂ := List.length_map _
  have hp12 : pre12.length = g₁ + g₂ := by simp [pre12, hp1, hp2]
  have hp12s : pre12s.length = g₁ + g₂ + 1 := by simp [pre12s, hp12]
  have hrelValid : ∀ (G : MultiOutputCircuit) (hGK : G.inLen ≤ K) (off : Nat),
      G.WellFormed →
      ∀ (i : Nat) (hi : i < G.gates.length),
        OracleCircuit.Gate.valid (1 + K) (off + i)
          (relocGate (muxInputMap K G.inLen) off G.gates[i]) = true := by
    intro G hGK off hwf i hi
    have hgv := hwf.1 i hi
    cases hg : G.gates[i] with
    | falsum => rfl
    | verum => rfl
    | input idx =>
        rw [hg] at hgv
        have hlt : idx < G.inLen := of_decide_eq_true hgv
        simp only [relocGate, OracleCircuit.Gate.valid, muxInputMap, hlt, ↓reduceIte, decide_true,
          decide_eq_true_eq]
        omega
    | neg a =>
        rw [hg] at hgv
        have ha : a < i := of_decide_eq_true hgv
        simp only [relocGate, OracleCircuit.Gate.valid, decide_eq_true_eq]; omega
    | conj a b =>
        rw [hg] at hgv
        obtain ⟨ha, hb⟩ := of_decide_eq_true hgv
        simp only [relocGate, OracleCircuit.Gate.valid, decide_eq_true_eq]; omega
    | oracle is =>
        rw [hg] at hgv
        simp only [relocGate, OracleCircuit.Gate.valid, List.all_eq_true, List.mem_map] at hgv ⊢
        rintro _ ⟨a, ha, rfl⟩
        have halt := of_decide_eq_true (hgv a ha)
        rw [decide_eq_true_eq]; omega
  have hv12 : ∀ idx : Fin pre12.length,
      OracleCircuit.Gate.valid (1 + K) idx.val pre12[idx.val] = true := fun idx => by
    dsimp only [pre12]
    refine valid_gate_of_prefix
      (fun j => by
        have h := hrelValid G₁ h1K 0 hwf1 j.val (by simpa [pre1] using j.isLt)
        simpa [pre1] using h)
      (fun j => by
        have h := hrelValid G₂ h2K g₁ hwf2 j.val (by simpa [pre2] using j.isLt)
        simpa [pre1, pre2, hp1] using h)
      idx.val idx.isLt
  have hv12s : ∀ idx : Fin pre12s.length,
      OracleCircuit.Gate.valid (1 + K) idx.val pre12s[idx.val] = true := fun idx => by
    dsimp only [pre12s]
    refine valid_gate_of_prefix hv12 (fun j => by
      have hj0 : j.val = 0 := by have hlt : j.val < 1 := j.isLt; omega
      simp [hj0, OracleCircuit.Gate.valid]) idx.val idx.isLt
  have hml : ∀ t : Nat, t ≤ M →
      let layer := muxLayerGates g₁ g₂ G₁.outputs G₂.outputs t
      ∀ idx : Fin layer.length,
        OracleCircuit.Gate.valid (1 + K) (g₁ + g₂ + 1 + idx.val)
          (layer.get idx) = true := by
    intro t ht
    induction t with
    | zero => intro layer idx; exact absurd idx.isLt (by simp [layer])
    | succ t ih =>
        intro layer1 ⟨k, hk_lt⟩
        have hlen_t : (muxLayerGates g₁ g₂ G₁.outputs G₂.outputs t).length = 7 * t :=
          muxLayerGates_length _ _ _ _ t
        have hilt : t < M := ht
        have ho1 : G₁.outputs.getD t 0 < g₁ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
          exact hwf1.2 _ (List.getElem_mem hilt)
        have ho2 : G₂.outputs.getD t 0 < g₂ := by
          have ht2 : t < G₂.outputs.length := hm ▸ hilt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2, Option.getD_some]
          exact hwf2.2 _ (List.getElem_mem ht2)
        let layerT := muxLayerGates g₁ g₂ G₁.outputs G₂.outputs t
        let mg := muxGates (g₁ + g₂) (G₁.outputs.getD t 0) (g₁ + G₂.outputs.getD t 0)
          (g₁ + g₂ + 1 + 7 * t)
        have hlen_both : (layerT ++ mg).length = 7 * t + 7 := by
          rw [List.length_append, hlen_t, muxGates_length]
        dsimp only [layer1] at hk_lt
        have hk_both : k < (layerT ++ mg).length := by
          dsimp only [layerT, mg]; exact hk_lt
        rw [List.get_eq_getElem]
        rcases Nat.lt_or_ge k (7 * t) with hlt_prev | hge_prev
        · have hk_t : k < layerT.length := by dsimp only [layerT]; rw [hlen_t]; exact hlt_prev
          have hget : (layer1[k]'hk_lt) = (layerT[k]'hk_t) :=
            getElem_append_left_eq (as := layerT) (bs := mg) hk_both hk_t
          rw [hget]
          exact ih (Nat.le_of_lt ht) ⟨k, hk_t⟩
        · have hk7 : k < 7 * t + 7 := by rw [← hlen_both]; exact hk_both
          obtain ⟨o, ho, hk_eq⟩ : ∃ o < 7, k = 7 * t + o := ⟨k - 7 * t, by omega, by omega⟩
          subst hk_eq
          have hmg_len : o < mg.length := by simpa [mg] using ho
          have hget : (layer1[7 * t + o]'hk_lt) = (mg[o]'hmg_len) := by
            have h := getElem_append_right_eq (as := layerT) (bs := mg) (i := 7 * t + o)
              (by dsimp only [layerT]; rw [hlen_t]; omega) hk_both (by
                dsimp only [layerT]; rw [hlen_t]; simp [ho, hmg_len])
            have ha : 7 * t + o - layerT.length = o := by
              dsimp only [layerT]; rw [hlen_t]; omega
            exact h.trans (by simp [ha])
          have ho1' : G₁.outputs[t]?.getD 0 < g₁ := by rw [← List.getD_eq_getElem?_getD]; exact ho1
          have ho2' : G₂.outputs[t]?.getD 0 < g₂ := by rw [← List.getD_eq_getElem?_getD]; exact ho2
          rw [hget, show g₁ + g₂ + 1 + (7 * t + o) = g₁ + g₂ + 1 + 7 * t + o by omega]
          interval_cases o <;>
            simp [mg, muxGates, disj2Gates, OracleCircuit.Gate.valid] <;> omega
  refine ⟨?_, ?_⟩
  · intro i hi
    dsimp only [muxMultiCircuit]
    exact valid_gate_of_prefix hv12s (fun j => by
      have h := hml M (Nat.le_refl M) j
      rwa [← hp12s] at h) i hi
  · intro out hout
    simp only [muxMultiCircuit, List.mem_map, List.mem_range] at hout
    obtain ⟨i, hi, rfl⟩ := hout
    simp only [muxMultiCircuit, List.length_append, List.length_map, List.length_cons,
      List.length_nil, muxLayerGates_length]
    omega

/-- Exact evaluation of `muxMultiCircuit K G₁ G₂` on any input `x` of length `1 + K` (`lookup x 0`
selects `G₁` when `true`, `G₂` when `false`, reading `x.tail.take Gᵢ.inLen`). -/
theorem evalMulti_muxMultiCircuit {K : Nat} (G₁ G₂ : MultiOutputCircuit)
    (hwf1 : G₁.WellFormed) (hwf2 : G₂.WellFormed)
    (h1K : G₁.inLen ≤ K) (h2K : G₂.inLen ≤ K) (hm : G₁.outputs.length = G₂.outputs.length)
    {x : Word} (hx : x.length = 1 + K) :
    evalMulti (muxMultiCircuit K G₁ G₂) x =
      if lookup x 0 then evalMulti G₁ (x.tail.take G₁.inLen)
      else evalMulti G₂ (x.tail.take G₂.inLen) := by
  let g₁ := G₁.gates.length
  let g₂ := G₂.gates.length
  let M := G₁.outputs.length
  let x₁ := x.tail.take G₁.inLen
  let x₂ := x.tail.take G₂.inLen
  have hmap : ∀ (G : MultiOutputCircuit) (hGK : G.inLen ≤ K) (idx : Nat),
      lookup x (muxInputMap K G.inLen idx) = lookup (x.tail.take G.inLen) idx := by
    intro G hGK idx
    have htail_len : x.tail.length = K := by simp [List.length_tail, hx]
    have htake_len : (x.tail.take G.inLen).length = G.inLen := by
      rw [List.length_take, htail_len]; exact Nat.min_eq_left hGK
    by_cases hlt : idx < G.inLen
    · simp only [muxInputMap, hlt, ↓reduceIte]
      have hidx1 : idx + 1 < x.length := by rw [hx]; omega
      have hidxf : idx < (x.tail.take G.inLen).length := by rw [htake_len]; exact hlt
      rw [lookup_eq_getElem hidx1, lookup_eq_getElem hidxf, List.getElem_take]
      rcases List.exists_cons_of_length_pos (by omega : 0 < x.length) with ⟨hd, tl, hxc⟩
      subst hxc
      simp
    · simp only [muxInputMap, hlt, ↓reduceIte]
      rw [lookup_of_le (by rw [hx]), lookup_of_le (by rw [htake_len]; omega)]
  have hw1_len : (evalGates emptyOracle x
      (G₁.gates.map (relocGate (muxInputMap K G₁.inLen) 0)) []).length = g₁ := by
    rw [evalGates_length, List.length_nil, Nat.zero_add, List.length_map]
  have hw1_eq : evalGates emptyOracle x
      (G₁.gates.map (relocGate (muxInputMap K G₁.inLen) 0)) [] =
      evalGates emptyOracle x₁ G₁.gates [] := by
    have h := evalGates_reloc emptyOracle x x₁ (muxInputMap K G₁.inLen) (hmap G₁ h1K) [] G₁.gates []
    simpa using h
  let w₁ := evalGates emptyOracle x
    (G₁.gates.map (relocGate (muxInputMap K G₁.inLen) 0)) []
  have hw2_eq : evalGates emptyOracle x
      (G₂.gates.map (relocGate (muxInputMap K G₂.inLen) g₁)) w₁ =
      w₁ ++ evalGates emptyOracle x₂ G₂.gates [] := by
    have h := evalGates_reloc emptyOracle x x₂ (muxInputMap K G₂.inLen) (hmap G₂ h2K) w₁ G₂.gates []
    have hw1_len' : w₁.length = g₁ := hw1_len
    rw [hw1_len', List.append_nil] at h
    exact h
  let w₁₂ := w₁ ++ evalGates emptyOracle x₂ G₂.gates []
  have hw2_len : (evalGates emptyOracle x₂ G₂.gates []).length = g₂ := by
    rw [evalGates_length, List.length_nil, Nat.zero_add]
  have hw12_len : w₁₂.length = g₁ + g₂ := by
    dsimp only [w₁₂]
    rw [List.length_append, show w₁.length = g₁ from hw1_len, hw2_len]
  let w₁₂s := w₁₂ ++ [lookup x 0]
  have hw12s_len : w₁₂s.length = g₁ + g₂ + 1 := by simp [w₁₂s, hw12_len]
  have hpre_gs :
      evalGates emptyOracle x
        (G₁.gates.map (relocGate (muxInputMap K G₁.inLen) 0) ++
          G₂.gates.map (relocGate (muxInputMap K G₂.inLen) g₁) ++ [.input 0]) [] = w₁₂s := by
    rw [OracleCircuit.evalGates_append, OracleCircuit.evalGates_append, hw2_eq]
    rfl
  have hmux_eval : ∀ k, k ≤ M →
      let acc := evalGates emptyOracle x (muxLayerGates g₁ g₂ G₁.outputs G₂.outputs k) w₁₂s
      acc.length = g₁ + g₂ + 1 + 7 * k ∧
      (∀ t, t < g₁ + g₂ + 1 → lookup acc t = lookup w₁₂s t) ∧
      (∀ t, t < k →
        lookup acc (g₁ + g₂ + 1 + 7 * t + 6) =
          if lookup x 0 then evalPureAt G₁.gates x₁ (G₁.outputs.getD t 0)
          else evalPureAt G₂.gates x₂ (G₂.outputs.getD t 0)) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨by dsimp only [muxLayerGates]; exact hw12s_len, fun _ _ => rfl,
          fun t ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ k ih =>
        have ih' := ih (Nat.le_of_lt hk)
        set acc0 := evalGates emptyOracle x (muxLayerGates g₁ g₂ G₁.outputs G₂.outputs k) w₁₂s
        have hacc0_len : acc0.length = g₁ + g₂ + 1 + 7 * k := ih'.1
        have hkM : k < M := hk
        have ho1 : G₁.outputs.getD k 0 < g₁ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkM, Option.getD_some]
          exact hwf1.2 _ (List.getElem_mem hkM)
        have ho2 : G₂.outputs.getD k 0 < g₂ := by
          have hk2 : k < G₂.outputs.length := hm ▸ hkM
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
          exact hwf2.2 _ (List.getElem_mem hk2)
        have hm_k := evalGates_muxGates x acc0 (sel := g₁ + g₂)
          (a := G₁.outputs.getD k 0) (b := g₁ + G₂.outputs.getD k 0)
          (by rw [hacc0_len]; omega) (by rw [hacc0_len]; omega) (by rw [hacc0_len]; omega)
        have hstep_app :
            evalGates emptyOracle x (muxLayerGates g₁ g₂ G₁.outputs G₂.outputs (k + 1)) w₁₂s =
              evalGates emptyOracle x
                (muxGates (g₁ + g₂) (G₁.outputs.getD k 0) (g₁ + G₂.outputs.getD k 0) acc0.length)
                acc0 := by
          dsimp only [muxLayerGates]; rw [OracleCircuit.evalGates_append, hacc0_len]
        rw [hstep_app]
        have hsel_eq : lookup acc0 (g₁ + g₂) = lookup x 0 := by
          rw [ih'.2.1 (g₁ + g₂) (by omega), ← hw12_len]
          exact lookup_append_singleton_eq rfl
        have ha_eq : lookup acc0 (G₁.outputs.getD k 0) =
            evalPureAt G₁.gates x₁ (G₁.outputs.getD k 0) := by
          rw [ih'.2.1 _ (by omega)]
          dsimp only [w₁₂s, w₁₂]
          rw [lookup_append_left_lt (by rw [hw12_len]; omega),
            lookup_append_left_lt (by rw [hw1_len]; exact ho1)]
          dsimp only [w₁] at hw1_eq ⊢
          rw [hw1_eq]; rfl
        have hb_eq : lookup acc0 (g₁ + G₂.outputs.getD k 0) =
            evalPureAt G₂.gates x₂ (G₂.outputs.getD k 0) := by
          rw [ih'.2.1 _ (by omega)]
          dsimp only [w₁₂s, w₁₂]
          rw [lookup_append_left_lt (by rw [hw12_len]; omega), ← hw1_len, lookup_append_right_add]
          rfl
        refine ⟨by rw [hm_k.1, hacc0_len]; omega, fun t ht => ?_, fun t ht => ?_⟩
        · rw [hm_k.2.1 t (by rw [hacc0_len]; omega), ih'.2.1 t ht]
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · rw [hm_k.2.1 _ (by rw [hacc0_len]; omega)]
            exact ih'.2.2 t hlt
          · have hidx_eq : g₁ + g₂ + 1 + 7 * t + 6 = acc0.length + 6 := by rw [hacc0_len]
            rw [hidx_eq, hm_k.2.2, hsel_eq, ha_eq, hb_eq]
  have hfull := hmux_eval M (Nat.le_refl M)
  have htot_eq : evalGates emptyOracle x (muxMultiCircuit K G₁ G₂).gates [] =
      evalGates emptyOracle x (muxLayerGates g₁ g₂ G₁.outputs G₂.outputs M) w₁₂s := by
    dsimp only [muxMultiCircuit]
    rw [OracleCircuit.evalGates_append, hpre_gs]
  cases hs : lookup x 0 with
  | true =>
      simp only [↓reduceIte]
      refine List.ext_getElem (by simp [muxMultiCircuit, evalMulti_length]) fun i hi1 hi2 => ?_
      have hiM : i < M := by simpa [muxMultiCircuit] using hi1
      have hlo : i < (muxMultiCircuit K G₁ G₂).outputs.length := by
        simp [muxMultiCircuit]; exact hiM
      have hl_mux : evalMulti (muxMultiCircuit K G₁ G₂) x =
          (muxMultiCircuit K G₁ G₂).outputs.map
            (evalPureAt (muxMultiCircuit K G₁ G₂).gates x) := rfl
      have hl_1 : evalMulti G₁ x₁ = G₁.outputs.map (evalPureAt G₁.gates x₁) := rfl
      have hl_mux_len : i < ((muxMultiCircuit K G₁ G₂).outputs.map
          (evalPureAt (muxMultiCircuit K G₁ G₂).gates x)).length := by
        rw [List.length_map]; exact hlo
      have hl_1_len : i < (G₁.outputs.map (evalPureAt G₁.gates x₁)).length := by
        rw [List.length_map]; exact hiM
      rw [← lookup_eq_getElem hi1, ← lookup_eq_getElem hi2]
      change lookup (evalMulti (muxMultiCircuit K G₁ G₂) x) i = lookup (evalMulti G₁ x₁) i
      rw [hl_mux, hl_1, lookup_eq_getElem hl_mux_len, lookup_eq_getElem hl_1_len,
        List.getElem_map, List.getElem_map]
      have hout_i : (muxMultiCircuit K G₁ G₂).outputs[i]'hlo = g₁ + g₂ + 1 + 7 * i + 6 := by
        simp [muxMultiCircuit, g₁, g₂]
      rw [hout_i]
      dsimp only [evalPureAt]
      rw [htot_eq]
      have hres := hfull.2.2 i hiM
      simp only [evalPureAt, hs, ↓reduceIte] at hres
      rw [hres, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiM, Option.getD_some]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine List.ext_getElem (by simp [muxMultiCircuit, evalMulti_length, hm]) fun i hi1 hi2 => ?_
      have hiM : i < M := by simpa [muxMultiCircuit] using hi1
      have hi2' : i < G₂.outputs.length := hm ▸ hiM
      have hlo : i < (muxMultiCircuit K G₁ G₂).outputs.length := by
        simp [muxMultiCircuit]; exact hiM
      have hl_mux : evalMulti (muxMultiCircuit K G₁ G₂) x =
          (muxMultiCircuit K G₁ G₂).outputs.map
            (evalPureAt (muxMultiCircuit K G₁ G₂).gates x) := rfl
      have hl_2 : evalMulti G₂ x₂ = G₂.outputs.map (evalPureAt G₂.gates x₂) := rfl
      have hl_mux_len : i < ((muxMultiCircuit K G₁ G₂).outputs.map
          (evalPureAt (muxMultiCircuit K G₁ G₂).gates x)).length := by
        rw [List.length_map]; exact hlo
      have hl_2_len : i < (G₂.outputs.map (evalPureAt G₂.gates x₂)).length := by
        rw [List.length_map]; exact hi2'
      rw [← lookup_eq_getElem hi1, ← lookup_eq_getElem hi2]
      change lookup (evalMulti (muxMultiCircuit K G₁ G₂) x) i = lookup (evalMulti G₂ x₂) i
      rw [hl_mux, hl_2, lookup_eq_getElem hl_mux_len, lookup_eq_getElem hl_2_len,
        List.getElem_map, List.getElem_map]
      have hout_i : (muxMultiCircuit K G₁ G₂).outputs[i]'hlo = g₁ + g₂ + 1 + 7 * i + 6 := by
        simp [muxMultiCircuit, g₁, g₂]
      rw [hout_i]
      dsimp only [evalPureAt]
      rw [htot_eq]
      have hres := hfull.2.2 i hiM
      simp only [evalPureAt, hs, Bool.false_eq_true, ↓reduceIte] at hres
      rw [hres, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2', Option.getD_some]

/-- **Branch Inheritance of Range Avoidance:** any non-image `b` of `muxMultiCircuit K G₁ G₂`
simultaneously avoids both branches `G₁` and `G₂`. -/
theorem isAvoidSolution_muxMultiCircuit {K : Nat} (G₁ G₂ : MultiOutputCircuit)
    (hwf1 : G₁.WellFormed) (hwf2 : G₂.WellFormed)
    (h1K : G₁.inLen ≤ K) (h2K : G₂.inLen ≤ K) (hm : G₁.outputs.length = G₂.outputs.length)
    {b : Word} (hav : IsAvoidSolution (muxMultiCircuit K G₁ G₂) b) :
    IsAvoidSolution G₁ b ∧ IsAvoidSolution G₂ b := by
  obtain ⟨hb_len, hb_avoid⟩ := hav
  have hM : (muxMultiCircuit K G₁ G₂).outputs.length = G₁.outputs.length := by
    simp [muxMultiCircuit]
  have hb1 : b.length = G₁.outputs.length := hb_len.trans hM
  have hb2 : b.length = G₂.outputs.length := hb1.trans hm
  constructor
  · refine ⟨hb1, fun u hu heq => ?_⟩
    let pad := List.replicate (K - G₁.inLen) false
    let x := true :: (u ++ pad)
    have hx_len : x.length = 1 + K := by simp [x, pad, hu]; omega
    have htake : x.tail.take G₁.inLen = u := by
      dsimp only [x]
      rw [List.tail_cons, List.take_append_of_le_length (by rw [hu])]
      exact List.take_of_length_le (by rw [hu])
    have hev := evalMulti_muxMultiCircuit G₁ G₂ hwf1 hwf2 h1K h2K hm hx_len
    simp only [lookup, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte, htake] at hev
    exact hb_avoid x (by simpa [muxMultiCircuit] using hx_len) (hev.trans heq)
  · refine ⟨hb2, fun v hv heq => ?_⟩
    let pad := List.replicate (K - G₂.inLen) false
    let x := false :: (v ++ pad)
    have hx_len : x.length = 1 + K := by simp [x, pad, hv]; omega
    have htake : x.tail.take G₂.inLen = v := by
      dsimp only [x]
      rw [List.tail_cons, List.take_append_of_le_length (by rw [hv])]
      exact List.take_of_length_le (by rw [hv])
    have hev := evalMulti_muxMultiCircuit G₁ G₂ hwf1 hwf2 h1K h2K hm hx_len
    simp only [lookup, List.getElem?_cons_zero, Option.getD_some, Bool.false_eq_true, ↓reduceIte,
      htake] at hev
    exact hb_avoid x (by simpa [muxMultiCircuit] using hx_len) (hev.trans heq)

/-- Branch 1 of `nwAllFieldCircuit n`: `8`-XOR NW generator over `explicitExpanderMat (4 * (n + 8))`. -/
def nwAllFieldMod2Branch (n : Nat) : MultiOutputCircuit :=
  nwXorCircuit 8 (explicitExpanderMat (4 * (n + 8)))

/-- Branch 2 of `nwAllFieldCircuit n`: masked `Mod_3` NW generator over `explicitExpanderMat4x (n + 8)`. -/
def nwAllFieldMod3Branch (n : Nat) : MultiOutputCircuit :=
  nwMod3MaskedCircuit 8 (explicitExpanderMat4x (n + 8))

/-- **Multi-Characteristic Stretching Generator Circuit (`nwAllFieldCircuit n`):**
maps `6 * (n + 8) + 1` input bits to `8 * (n + 8)` output bits by multiplexing
`nwXorCircuit 8 (explicitExpanderMat (4 * (n + 8)))` (`char F ≠ 2`) and
`nwMod3MaskedCircuit 8 (explicitExpanderMat4x (n + 8))` (`char F = 2`). -/
def nwAllFieldCircuit (n : Nat) : MultiOutputCircuit :=
  muxMultiCircuit (6 * (n + 8)) (nwAllFieldMod2Branch n) (nwAllFieldMod3Branch n)

/-- Dimension and gate count summary of `nwAllFieldCircuit n`. -/
theorem nwAllFieldCircuit_size (n : Nat) :
    (nwAllFieldCircuit n).inLen = 6 * (n + 8) + 1 ∧
    (nwAllFieldCircuit n).outputs.length = 8 * (n + 8) ∧
    (nwAllFieldCircuit n).gates.length =
      (nwAllFieldMod2Branch n).gates.length + (nwAllFieldMod3Branch n).gates.length + 1 +
        7 * (8 * (n + 8)) := by
  have hm2 : (nwAllFieldMod2Branch n).outputs.length = 8 * (n + 8) := by
    dsimp only [nwAllFieldMod2Branch]
    have h := (nwXorCircuit_size 8 (explicitExpanderMat (4 * (n + 8)))).2.1
    rw [h]; ring
  refine ⟨by simp [nwAllFieldCircuit, muxMultiCircuit]; omega, ?_, ?_⟩
  · simp [nwAllFieldCircuit, muxMultiCircuit, hm2]
  · simp [nwAllFieldCircuit, muxMultiCircuit, hm2]; omega

/-- `nwAllFieldCircuit n` is always pure (`IsPure`). -/
theorem nwAllFieldCircuit_pure (n : Nat) : (nwAllFieldCircuit n).IsPure :=
  muxMultiCircuit_pure _ _ _ (nwXorCircuit_pure _ _) (nwMod3MaskedCircuit_pure _ _)

/-- `nwAllFieldCircuit n` is always well-formed (`WellFormed`). -/
theorem nwAllFieldCircuit_wf (n : Nat) : (nwAllFieldCircuit n).WellFormed := by
  refine muxMultiCircuit_wf (6 * (n + 8)) (nwAllFieldMod2Branch n) (nwAllFieldMod3Branch n)
    ?_ ?_ ?_ ?_ ?_
  · exact nwXorCircuit_wf 8 _ (explicitExpanderMat_exactRowWeight (4 * (n + 8)) (by omega))
  · exact nwMod3MaskedCircuit_wf 8 _ (explicitExpanderMat4x_exactRowWeight (n + 8) (by omega))
  · rw [nwAllFieldMod2Branch, (nwXorCircuit_size 8 _).1]; omega
  · rw [nwAllFieldMod3Branch, (nwMod3MaskedCircuit_size 8 _).1]; omega
  · have h1 := (nwXorCircuit_size 8 (explicitExpanderMat (4 * (n + 8)))).2.1
    have h2 := (nwMod3MaskedCircuit_size 8 (explicitExpanderMat4x (n + 8))).2.1
    rw [nwAllFieldMod2Branch, nwAllFieldMod3Branch, h1, h2]

/-- **Multi-Characteristic Proof-Complexity Generator Family (`nwAllFieldGen : PCGen`):**
unifies linear `𝔽₂` parity-expander hardness (`char F ≠ 2`) and masked `Mod_3` expander hardness
(`char F = 2`, hence all fields `[Field F]`) in a single linear-size `6 * (n + 8) + 1 → 8 * (n + 8)`
circuit family. -/
def nwAllFieldGen : PCGen where
  circ := nwAllFieldCircuit
  stretch := fun n => by
    have hs := nwAllFieldCircuit_size n
    show (nwAllFieldCircuit n).inLen < (nwAllFieldCircuit n).outputs.length
    rw [hs.1, hs.2.1]; omega

/-- Linear upper bound on `nwAllFieldGen.tauSize n` (`≤ 2000 * (n + 8)`). -/
theorem nwAllFieldGen_tauSize_le (n : Nat) :
    nwAllFieldGen.tauSize n ≤ 2000 * (n + 8) := by
  unfold PCGen.tauSize
  have hs := nwAllFieldCircuit_size n
  have hg1 : (nwAllFieldMod2Branch n).gates.length = 8 * (n + 8) * 57 := by
    have h := (nwXorCircuit_size 8 (explicitExpanderMat (4 * (n + 8)))).2.2
    have hxor : (xorCircuit 8).gates.length = 57 := by decide
    rw [nwAllFieldMod2Branch, h, hxor]; ring
  have hg2 : (nwAllFieldMod3Branch n).gates.length = 4 * (n + 8) * 321 := by
    have h := (nwMod3MaskedCircuit_size 8 (explicitExpanderMat4x (n + 8))).2.2
    rw [nwAllFieldMod3Branch, h]
  change (nwAllFieldCircuit n).inLen + (nwAllFieldCircuit n).gates.length +
    (nwAllFieldCircuit n).outputs.length ≤ 2000 * (n + 8)
  rw [hs.1, hs.2.1, hs.2.2, hg1, hg2]
  omega

/-- `nwAllFieldGen` has linear (hence polynomial) circuit size (`PCGen.PolySize`). -/
theorem nwAllFieldGen_polySize : nwAllFieldGen.PolySize := by
  refine ⟨2000, 1, fun n => ?_⟩
  have hs := nwAllFieldCircuit_size n
  have htau := nwAllFieldGen_tauSize_le n
  dsimp only [PCGen.tauSize, nwAllFieldGen] at htau
  change (nwAllFieldCircuit n).gates.length ≤ 2000 * ((nwAllFieldCircuit n).outputs.length + 1) ^ 1
  rw [hs.2.1, Nat.pow_one]
  omega

/-- Any non-image `b` of `nwAllFieldGen.circ n` avoids both its `Mod_2` and `Mod_3` branches. -/
theorem nwAllFieldGen_avoid_both (n : Nat) {b : Word}
    (hav : IsAvoidSolution (nwAllFieldGen.circ n) b) :
    IsAvoidSolution (nwAllFieldMod2Branch n) b ∧ IsAvoidSolution (nwAllFieldMod3Branch n) b := by
  refine isAvoidSolution_muxMultiCircuit (nwAllFieldMod2Branch n) (nwAllFieldMod3Branch n)
    (nwXorCircuit_wf 8 _ (explicitExpanderMat_exactRowWeight (4 * (n + 8)) (by omega)))
    (nwMod3MaskedCircuit_wf 8 _ (explicitExpanderMat4x_exactRowWeight (n + 8) (by omega)))
    ?_ ?_ ?_ hav
  · rw [nwAllFieldMod2Branch, (nwXorCircuit_size 8 _).1]; omega
  · rw [nwAllFieldMod3Branch, (nwMod3MaskedCircuit_size 8 _).1]; omega
  · have h1 := (nwXorCircuit_size 8 (explicitExpanderMat (4 * (n + 8)))).2.1
    have h2 := (nwMod3MaskedCircuit_size 8 (explicitExpanderMat4x (n + 8))).2.1
    rw [nwAllFieldMod2Branch, nwAllFieldMod3Branch, h1, h2]

/-! ## Section 4: Canonical `nwEval`, `nwTauCNF`, Stretching Existence, & `PCGen` Bridges -/

/-- Canonical Nisan–Wigderson circuit evaluation for base circuit `C` over `matrixSetSystem A`. -/
def nwEval {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) (C : OracleCircuit.Circuit)
    (z : Fin n → Bool) : Word :=
  evalMulti (nwCircuit ℓ (matrixSetSystem A) C) (finVecToWord z)

/-- Exact correspondence between `nwEval` and the combinatorial `nwGen` map. -/
theorem nwEval_eq_nwGen {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) (C : OracleCircuit.Circuit)
    (hout : C.output < C.gates.length) (z : Fin n → Bool) :
    nwEval ℓ A C z =
      finVecToWord (nwGen (matrixSetSystem A) (fun v : Fin ℓ → Bool => evalPure C (finVecToWord v)) z) :=
  nwCircuit_eval ℓ (matrixSetSystem A) C hout z

/-- Canonical CNF refutation formula `τ(NW_{A, C})_b` over `nwTauVars ℓ (matrixSetSystem A) C`. -/
def nwTauCNF {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) (C : OracleCircuit.Circuit) (b : Word) :
    CNF (nwTauVars ℓ (matrixSetSystem A) C) :=
  tauCNF (nwCircuit ℓ (matrixSetSystem A) C) b

/-- Propositional tautology form of `τ(NW_{A, C})_b`. -/
def nwTauFormula {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) (C : OracleCircuit.Circuit) (b : Word) :
    FregeFormula (nwTauVars ℓ (matrixSetSystem A) C) :=
  tauFormula (nwCircuit ℓ (matrixSetSystem A) C) b

/-- `nwTauCNF` has bounded clause width `≤ 3`. -/
theorem nwTauCNF_width_le {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) (C : OracleCircuit.Circuit)
    (b : Word) : ∀ c ∈ nwTauCNF ℓ A C b, c.length ≤ 3 :=
  tauCNF_width_le (nwCircuit ℓ (matrixSetSystem A) C) b

/-- Linear clause count bound `(nwTauCNF ℓ A C b).length ≤ 3 * m * C.gates.length + 2 * m`. -/
theorem nwTauCNF_length_le {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) (C : OracleCircuit.Circuit)
    (b : Word) : (nwTauCNF ℓ A C b).length ≤ 3 * (m * C.gates.length) + 2 * m := by
  have h := tauCNF_length_le (nwCircuit ℓ (matrixSetSystem A) C) b
  have hs := nwGen_circuit_size_poly ℓ (matrixSetSystem A) C
  calc (nwTauCNF ℓ A C b).length
      ≤ 3 * (nwCircuit ℓ (matrixSetSystem A) C).gates.length +
          2 * (nwCircuit ℓ (matrixSetSystem A) C).outputs.length := h
    _ = 3 * (m * C.gates.length) + 2 * m := by rw [hs.2.1, hs.2.2]

/-- `nwTauCNF` is unsatisfiable iff `b` avoids `nwCircuit ℓ (matrixSetSystem A) C`. -/
theorem nwTauCNF_unsat_iff_avoid {m n : Nat} (ℓ : Nat) (A : F2Matrix m n)
    (C : OracleCircuit.Circuit) {b : Word} (hb : b.length = m) :
    (nwTauCNF ℓ A C b).Unsatisfiable ↔
      IsAvoidSolution (nwCircuit ℓ (matrixSetSystem A) C) b :=
  tauCNF_unsat_iff_avoid (nwCircuit ℓ (matrixSetSystem A) C)
    (by rw [(nwGen_circuit_size_poly ℓ (matrixSetSystem A) C).2.1]; exact hb)

/-- `nwTauFormula` is a tautology iff no `Fin n → Bool` seed maps to `b`. -/
theorem nwTauFormula_tautology_iff_not_in_range {m n : Nat} (ℓ : Nat) (A : F2Matrix m n)
    (C : OracleCircuit.Circuit) {b : Word} (hb : b.length = m) :
    FregeTautology (nwTauFormula ℓ A C b) ↔ ∀ x : Word, x.length = n →
      evalMulti (nwCircuit ℓ (matrixSetSystem A) C) x ≠ b :=
  tauFormula_tautology_iff_not_in_range (nwCircuit ℓ (matrixSetSystem A) C)
    (by rw [(nwGen_circuit_size_poly ℓ (matrixSetSystem A) C).2.1]; exact hb)

/-- Every strictly stretching `NW` matrix (`n < m`) admits an explicit range-avoidance witness `b`,
an unsatisfiable `nwTauCNF`, and a tautological `nwTauFormula`. -/
theorem nwEval_exists_non_image {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) (C : OracleCircuit.Circuit)
    (hStretch : n < m) :
    ∃ b : Word, b.length = m ∧
      (∀ z : Fin n → Bool, nwEval ℓ A C z ≠ b) ∧
      (nwTauCNF ℓ A C b).Unsatisfiable ∧
      FregeTautology (nwTauFormula ℓ A C b) := by
  have hs : IsStretchingGenerator (nwCircuit ℓ (matrixSetSystem A) C) := by
    have hp := nwGen_circuit_size_poly ℓ (matrixSetSystem A) C
    show (nwCircuit ℓ (matrixSetSystem A) C).inLen < (nwCircuit ℓ (matrixSetSystem A) C).outputs.length
    rw [hp.1, hp.2.1]; exact hStretch
  obtain ⟨b, hb_len, hnot, htaut⟩ := exists_non_image_tau_tautology _ hs
  have hbm : b.length = m := by rw [hb_len, (nwGen_circuit_size_poly ℓ (matrixSetSystem A) C).2.1]
  refine ⟨b, hbm, fun z => hnot (finVecToWord z) (finVecToWord_length z), ?_, htaut⟩
  exact (tauFormula_tautology_iff_unsat (nwCircuit ℓ (matrixSetSystem A) C) b).mp htaut

/-- **Linear Parity ABRW Generator Family (`abrwLinearPCGen`):** alias of `explicitABSRWGen`. -/
abbrev abrwLinearPCGen : PCGen := explicitABSRWGen

/-- **Canonical `7`-Immune Nonlinear Degree-`2` `XOR-AND` `NW` Generator Family (`abrwXorAnd62PCGen`):**
maps `n + 8` seed bits to `2 * (n + 8)` outputs via `nwCircuit 8 (explicitNWSetSystem (n + 8)) (xorAndCircuit 6)`. -/
def abrwXorAnd62PCGen : PCGen :=
  dWPHPGen (fun n => nwCircuit 8 (explicitNWSetSystem (n + 8)) (xorAndCircuit 6))
    (fun n => by show 0 < n + 8; omega)
    (fun n => by
      have hs := nwGen_circuit_size_poly 8 (explicitNWSetSystem (n + 8)) (xorAndCircuit 6)
      rw [hs.1, hs.2.1])

/-- Input length of `abrwXorAnd62PCGen.circ n` is `n + 8`. -/
@[simp] theorem abrwXorAnd62PCGen_inLen (n : Nat) :
    (abrwXorAnd62PCGen.circ n).inLen = n + 8 := by
  simp [abrwXorAnd62PCGen, dWPHPGen, nwCircuit]

/-- Output length of `abrwXorAnd62PCGen.circ n` is `2 * (n + 8)`. -/
@[simp] theorem abrwXorAnd62PCGen_outputs_length (n : Nat) :
    (abrwXorAnd62PCGen.circ n).outputs.length = 2 * (n + 8) := by
  simp [abrwXorAnd62PCGen, dWPHPGen, nwCircuit]

/-- Every member of `abrwXorAnd62PCGen` is well-formed (`WellFormed`). -/
theorem abrwXorAnd62PCGen_wf (n : Nat) : (abrwXorAnd62PCGen.circ n).WellFormed := by
  dsimp only [abrwXorAnd62PCGen, dWPHPGen, explicitNWSetSystem]
  refine nwCircuit_wf 8 (matrixSetSystem (explicitExpanderMat (n + 8))) (xorAndCircuit 6)
    (xorAndCircuit_wf 6) (by decide) fun j => ?_
  rw [matrixSetSystem_card, explicitExpanderMat_exactRowWeight (n + 8) (by omega)]

/-- Every member of `abrwXorAnd62PCGen` is oracle-free (`IsPure`). -/
theorem abrwXorAnd62PCGen_pure (n : Nat) : (abrwXorAnd62PCGen.circ n).IsPure :=
  nwCircuit_pure 8 _ (xorAndCircuit 6) (xorAndCircuit_pure 6)

/-- Gate count of `abrwXorAnd62PCGen.circ n` is `102 * (n + 8)`. -/
theorem abrwXorAnd62PCGen_gates_length (n : Nat) :
    (abrwXorAnd62PCGen.circ n).gates.length = 102 * (n + 8) := by
  have hs := (nwGen_circuit_size_poly 8 (explicitNWSetSystem (n + 8)) (xorAndCircuit 6)).2.2
  have hg : (xorAndCircuit 6).gates.length = 51 := by decide
  change (nwCircuit 8 (explicitNWSetSystem (n + 8)) (xorAndCircuit 6)).gates.length = 102 * (n + 8)
  rw [hs, hg]; ring

/-- Linear `τ`-size bound `abrwXorAnd62PCGen.tauSize n ≤ 105 * (n + 8)`. -/
theorem abrwXorAnd62PCGen_tauSize_le (n : Nat) :
    abrwXorAnd62PCGen.tauSize n ≤ 105 * (n + 8) := by
  unfold PCGen.tauSize
  rw [abrwXorAnd62PCGen_inLen, abrwXorAnd62PCGen_outputs_length, abrwXorAnd62PCGen_gates_length]
  omega

/-- `abrwXorAnd62PCGen` has linear (hence polynomial) circuit size (`PCGen.PolySize`). -/
theorem abrwXorAnd62PCGen_polySize : abrwXorAnd62PCGen.PolySize := by
  refine ⟨51, 1, fun n => ?_⟩
  rw [abrwXorAnd62PCGen_gates_length, abrwXorAnd62PCGen_outputs_length, Nat.pow_one]
  omega

/-- **Pairwise-Distinct Quadratic `XOR-AND` Generator Family (`abrwNonlinearQuadPCGen`):**
alias of `nonlinearABSRWGen`. -/
abbrev abrwNonlinearQuadPCGen : PCGen := nonlinearABSRWGen

end PNP.ExpanderNWGeneratorTauCore



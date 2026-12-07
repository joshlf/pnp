/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlonBoppanaSunflowerApproxCore
import PNP.LovaszThetaSDPInterpolation
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Tardos (1988) Explicit Monotone Lovász-Theta Function & Exponential Monotone Circuit Lower Bound

This module formalizes Éva Tardos's (1988) explicit monotone Boolean graph functions built from the
Lovász `ϑ(Ḡ)` semidefinite relaxation, interfacing directly with `PNP.LovaszThetaSDPInterpolation`
(`lovaszThetaMSDP`, `MonotoneSDPCircuit`, `IsRatSOSPSD`, `prodMomentMat`) and
`PNP.AlonBoppanaSunflowerApproxCore` (`alon_boppana_clique_coloring_monotone_lb`):

1. **Lovász `ϑ(Ḡ)` Rational SDP Relaxation & Exact Real Supremum:**
   - Defines `IsLovaszThetaMat n z M`, trace objective `thetaTrace n M`, rational feasibility
     `lovaszThetaFeasible n z τ`, and the generalized threshold monotone SDP circuit
     `lovaszThetaMSDPQ n τ` (`size ≤ 3 n² + 4 n + 4`), proving exact equivalence with
     `PNP.LovaszThetaSDPInterpolation.lovaszThetaMSDP n k` at integer thresholds.
   - Defines the real-valued Lovász invariant `lovaszThetaVal n z : ℝ` as the supremum of
     `thetaTrace n M` over rational PSD witnesses `IsLovaszThetaMat n z M`, proves monotonicity
     under edge addition (`lovaszThetaVal_mono`) and boundedness `0 ≤ lovaszThetaVal n z ≤ n`, and
     establishes the exact **Lovász Sandwich Theorem (`lovasz_theta_sandwich`)**:
     `ω(G) ≤ ϑ(Ḡ) ≤ χ(G)` for every graph assignment `z : Assignment (n * n)`.

2. **Tardos's Exact Monotone Threshold Functions (`tardosFn` and `tardosRealFn`):**
   - Defines `tardosFn n k z : Bool` (testing `lovaszThetaFeasible n z (k - 1/2)`) and
     `tardosRealFn n k z : Bool` (testing `k - 1/2 ≤ lovaszThetaVal n z`), proves strict
     monotonicity in edges (`tardosFn_monotone`, `tardosRealFn_monotone`), and proves exact
     Clique–Coloring separation (`tardosFn_separates_clique_coloring`,
     `tardosRealFn_separates_clique_coloring`).

3. **Tardos's (1988) Monotone Perturbed-Approximation Construction (`tardosApproxFn`):**
   - Formalizes Tardos's key insight for turning any (potentially non-monotone) additive
     `1 / (8 (n² + 1))`-approximation `θApprox : Assignment (n * n) → ℚ` of `ϑ(Ḡ)` into a
     **strictly monotone** Boolean function `tardosApproxFn n k θApprox` by adding
     `edgeCount n z / (4 (n² + 1))` before thresholding at `k - 1/2`.
   - Proves unconditionally that for every `θApprox` satisfying `IsLovaszThetaApprox n θApprox`,
     `tardosApproxFn n k θApprox` is monotone (`tardosApproxFn_monotone`) and separates `k`-cliques
     from `(k - 1)`-colorable graphs (`tardosApproxFn_separates_clique_coloring`).

4. **Exponential Monotone Circuit Lower Bounds (`2^{Ω((n / log² n)^{1/6})}`):**
   - Deduces directly from `PNP.AlonBoppanaSunflowerApproxCore.alon_boppana_any_monotone_separator_lb`
     that `tardosFn n (t² + 1)`, `tardosRealFn n (t² + 1)`, and every `tardosApproxFn n (t² + 1) θApprox`
     (with `IsLovaszThetaApprox n θApprox`) require monotone circuit size `≥ 2 ^ t` for all
     `t ≥ 2` and `n ≥ abVertexThreshold t = 512 * t^6 * (Nat.log 2 t + 2)^2`, beating every
     polynomial size bound (`tardosFn_not_in_monotone_poly`).

## Literature References

- **Éva Tardos (1988):** *The Gap Between Monotone and Non-Monotone Circuit Complexity Is
  Exponential*, *Combinatorica* 8(1):141–142, 1988, `doi:10.1007/BF02122563`.
- **László Lovász (1979):** *On the Shannon capacity of a graph*, *IEEE Transactions on Information
  Theory* 25(1):1–7, 1979.
- **Martin Grötschel, László Lovász, & Alexander Schrijver (1981):** *The ellipsoid method and its
  consequences in combinatorial optimization*, *Combinatorica* 1(2):169–197, 1981.
- **Noga Alon & Ravi B. Boppana (1987):** *The Monotone Circuit Complexity of Boolean Functions*,
  *Combinatorica* 7(1):1–22, 1987, `doi:10.1007/BF02579196`.
-/

namespace PNP.TardosLovaszThetaMonotoneFunction

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.ChvatalGomoryRankCore (InUnitCube)
open PNP.LSAndLSPlusDAGProofCore (qSum)
open PNP.LSPlusProtectionAndPHPLowerBound (IsRatSOSPSD prodMomentMat prodMomentMat_symm
  prodMomentMat_psd quadForm bilinForm)
open PNP.LovaszThetaSDPInterpolation
open PNP.AlonBoppanaSunflowerApproxCore

section LocalQSumHelpers

/-! ## Local Rational Sum Helpers -/

private theorem qSum_nil_t {α : Type} (f : α → ℚ) : qSum [] f = 0 := rfl

private theorem qSum_cons_t {α : Type} (x : α) (xs : List α) (f : α → ℚ) :
    qSum (x :: xs) f = f x + qSum xs f := rfl

private theorem qSum_congr_t {α : Type} {xs : List α} {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x = g x) : qSum xs f = qSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [qSum_cons_t, qSum_cons_t, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem qSum_zero_t {α : Type} {xs : List α} {f : α → ℚ}
    (h : ∀ x ∈ xs, f x = 0) : qSum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [qSum_cons_t, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
        zero_add]

private theorem qSum_le_t {α : Type} {xs : List α} {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x ≤ g x) : qSum xs f ≤ qSum xs g := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
      rw [qSum_cons_t, qSum_cons_t]
      exact add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem qSum_swap_t {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℚ) :
    qSum xs (fun x => qSum ys (fun y => f x y)) =
    qSum ys (fun y => qSum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
      rw [qSum_nil_t]
      exact (qSum_zero_t (fun _ _ => rfl)).symm
  | cons x xs ih =>
      rw [qSum_cons_t, ih]
      have hadd : ∀ (zs : List β) (g₁ g₂ : β → ℚ),
          qSum zs (fun z => g₁ z + g₂ z) = qSum zs g₁ + qSum zs g₂ := by
        intro zs g₁ g₂
        induction zs with
        | nil => simp [qSum_nil_t]
        | cons z zs ihz => rw [qSum_cons_t, qSum_cons_t, qSum_cons_t, ihz]; ring
      rw [← hadd]
      exact qSum_congr_t fun y _ => (qSum_cons_t x xs (fun a => f a y)).symm

private theorem qSum_ite_eq_nodup_t {α : Type} [DecidableEq α] (target : α) (val : ℚ) :
    ∀ {xs : List α}, xs.Nodup → target ∈ xs →
      qSum xs (fun x => if x = target then val else 0) = val := by
  intro xs hnd hmem
  induction xs with
  | nil => cases hmem
  | cons a xs ih =>
      rw [List.nodup_cons] at hnd
      rw [qSum_cons_t]
      by_cases ha : a = target
      · subst ha
        simp only [↓reduceIte]
        rw [qSum_zero_t (fun y hy => by
          have hne : y ≠ a := fun h => hnd.1 (h ▸ hy)
          simp [hne]), add_zero]
      · simp only [ha, ↓reduceIte, zero_add]
        have hmem' : target ∈ xs := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact False.elim (ha rfl)
          · exact h
        exact ih hnd.2 hmem'

private theorem qSum_eq_saRatSum_t {α : Type} (xs : List α) (f : α → ℚ) :
    qSum xs f = PNP.SheraliAdamsCore.ratSum xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [qSum_cons_t, ih]; rfl

private theorem qSum_finRange_succ_t {m : Nat} (f : Fin (m + 1) → ℚ) :
    qSum (List.finRange (m + 1)) f = f 0 + qSum (List.finRange m) (fun i => f i.succ) := by
  rw [List.finRange_succ, qSum_cons_t]
  congr 1
  have hmap : ∀ (xs : List (Fin m)), qSum (xs.map Fin.succ) f = qSum xs (fun i => f i.succ) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, qSum_cons_t, qSum_cons_t, ih]
  exact hmap (List.finRange m)

private theorem qSum_finRange_const_t (m : Nat) (c : ℚ) :
    qSum (List.finRange m) (fun _ => c) = (m : ℚ) * c := by
  induction m with
  | zero => simp [qSum_nil_t]
  | succ m ih =>
      rw [qSum_finRange_succ_t, ih]
      push_cast
      ring

private theorem qSum_finRange_eq_sum_t {m : Nat} (f : Fin m → ℚ) :
    qSum (List.finRange m) f = ∑ i : Fin m, f i := by
  have hlist : ∀ (xs : List (Fin m)), qSum xs f = (xs.map f).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [qSum_cons_t, List.map_cons, List.sum_cons, ih]
  rw [hlist, ← Fin.sum_univ_def]

private theorem qSum_single_entry_t {m : Nat} (M : Fin m → Fin m → ℚ) (a₀ b₀ : Fin m) (s : ℚ) :
    qSum (List.finRange m) (fun a => qSum (List.finRange m)
      (fun b => (if a = a₀ ∧ b = b₀ then s else 0) * M a b)) = s * M a₀ b₀ := by
  have h1 : qSum (List.finRange m) (fun a => qSum (List.finRange m)
      (fun b => (if a = a₀ ∧ b = b₀ then s else 0) * M a b)) =
      qSum (List.finRange m) (fun a => if a = a₀ then s * M a₀ b₀ else 0) := by
    refine qSum_congr_t fun a _ => ?_
    by_cases ha : a = a₀
    · subst ha
      simp only [true_and, ↓reduceIte]
      have h2 : qSum (List.finRange m) (fun b => (if b = b₀ then s else 0) * M a b) =
          qSum (List.finRange m) (fun b => if b = b₀ then s * M a b₀ else 0) :=
        qSum_congr_t fun b _ => by by_cases hb : b = b₀ <;> simp [hb]
      rw [h2, qSum_ite_eq_nodup_t b₀ _ (List.nodup_finRange m) (List.mem_finRange b₀)]
    · simp only [ha, false_and, ↓reduceIte, zero_mul]
      exact qSum_zero_t (fun _ _ => rfl)
  rw [h1, qSum_ite_eq_nodup_t a₀ _ (List.nodup_finRange m) (List.mem_finRange a₀)]

private theorem qSum_ite_mul_finRange_t {n : Nat} (i : Fin n) (c : ℚ) (f : Fin n → ℚ) :
    qSum (List.finRange n) (fun k => (if k = i then c else 0) * f k) = c * f i := by
  have h : qSum (List.finRange n) (fun k => (if k = i then c else 0) * f k) =
      qSum (List.finRange n) (fun k => if k = i then c * f i else 0) :=
    qSum_congr_t fun k _ => by by_cases hk : k = i <;> simp [hk]
  rw [h, qSum_ite_eq_nodup_t i _ (List.nodup_finRange n) (List.mem_finRange i)]

private theorem boolToRat_mono_t {b₁ b₂ : Bool} (h : b₁ = true → b₂ = true) :
    boolToRat b₁ ≤ boolToRat b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all [boolToRat]

end LocalQSumHelpers

section LovaszThetaRelaxation

/-! ## Section 1: Lovász `ϑ(Ḡ)` Rational SDP Relaxation & Lovász Sandwich Theorem -/

/-- **Lovász `ϑ(Ḡ)` Feasible Matrix Predicate (`IsLovaszThetaMat n z M`):**
An `(n + 1) × (n + 1)` symmetric rational PSD matrix `M` (`IsRatSOSPSD M`) satisfying the standard
Lovász–Schrijver `ϑ(Ḡ)` linear matrix constraints on graph edge assignment `z : Assignment (n * n)`:
1. `M 0 0 = 1`;
2. `∀ u, M 0 u.succ = M u.succ u.succ`;
3. `∀ u v, 0 ≤ M u.succ v.succ`;
4. `∀ u v, u ≠ v → M u.succ v.succ ≤ boolToRat (z (edgeVar n u v))`. -/
def IsLovaszThetaMat (n : Nat) (z : Assignment (n * n))
    (M : Fin (n + 1) → Fin (n + 1) → ℚ) : Prop :=
  (∀ a b : Fin (n + 1), M a b = M b a) ∧
  IsRatSOSPSD M ∧
  M 0 0 = 1 ∧
  (∀ u : Fin n, M 0 u.succ = M u.succ u.succ) ∧
  (∀ u v : Fin n, 0 ≤ M u.succ v.succ) ∧
  (∀ u v : Fin n, u ≠ v → M u.succ v.succ ≤ boolToRat (z (edgeVar n u v)))

/-- Diagonal trace objective `∑_{u : Fin n} M_{u+1, u+1}` of a Lovász `ϑ(Ḡ)` matrix witness. -/
def thetaTrace (n : Nat) (M : Fin (n + 1) → Fin (n + 1) → ℚ) : ℚ :=
  qSum (List.finRange n) (fun u => M u.succ u.succ)

/-- Rational SDP feasibility predicate `lovaszThetaFeasible n z τ`: there exists a valid Lovász
`ϑ(Ḡ)` matrix witness `M` on graph `z` achieving trace at least `τ`. -/
def lovaszThetaFeasible (n : Nat) (z : Assignment (n * n)) (τ : ℚ) : Prop :=
  ∃ M : Fin (n + 1) → Fin (n + 1) → ℚ, IsLovaszThetaMat n z M ∧ τ ≤ thetaTrace n M

private def mkThetaSDP {m nZ : Nat} (mCoeff : Fin m → Fin m → ℚ) (rhs : ℚ) :
    MonotoneSDPConstraint m nZ where
  mCoeff := mCoeff
  zCoeff := fun _ => 0
  zCoeff_nonneg := fun _ => le_refl 0
  rhs := rhs

private def entryThetaSDP {m nZ : Nat} (a b : Fin m) (s rhs : ℚ) :
    MonotoneSDPConstraint m nZ :=
  mkThetaSDP (fun i j => if i = a ∧ j = b then s else 0) rhs

private def diffEntryThetaSDP {m nZ : Nat} (a₁ b₁ a₂ b₂ : Fin m) (rhs : ℚ) :
    MonotoneSDPConstraint m nZ :=
  mkThetaSDP
    (fun p q => (if p = a₁ ∧ q = b₁ then (1 : ℚ) else 0) +
      (if p = a₂ ∧ q = b₂ then (-1 : ℚ) else 0)) rhs

private theorem mkThetaSDP_holds_iff {m nZ : Nat} (mCoeff : Fin m → Fin m → ℚ) (rhs : ℚ)
    (M : Fin m → Fin m → ℚ) (z : Assignment nZ) :
    (mkThetaSDP (nZ := nZ) mCoeff rhs).Holds M z ↔
      rhs ≤ qSum (List.finRange m) (fun a => qSum (List.finRange m) (fun b => mCoeff a b * M a b)) := by
  dsimp only [MonotoneSDPConstraint.Holds, mkThetaSDP]
  rw [qSum_zero_t (fun _ _ => zero_mul _), add_zero]

private theorem entryThetaSDP_holds_iff {m nZ : Nat} (a b : Fin m) (s rhs : ℚ)
    (M : Fin m → Fin m → ℚ) (z : Assignment nZ) :
    (entryThetaSDP (nZ := nZ) a b s rhs).Holds M z ↔ rhs ≤ s * M a b := by
  dsimp only [entryThetaSDP]
  rw [mkThetaSDP_holds_iff, qSum_single_entry_t]

private theorem diffEntryThetaSDP_holds_iff {m nZ : Nat} (a₁ b₁ a₂ b₂ : Fin m) (rhs : ℚ)
    (M : Fin m → Fin m → ℚ) (z : Assignment nZ) :
    (diffEntryThetaSDP (nZ := nZ) a₁ b₁ a₂ b₂ rhs).Holds M z ↔
      rhs ≤ M a₁ b₁ - M a₂ b₂ := by
  dsimp only [diffEntryThetaSDP]
  rw [mkThetaSDP_holds_iff]
  have hadd : ∀ {α : Type} (xs : List α) (f g : α → ℚ),
      qSum xs (fun x => f x + g x) = qSum xs f + qSum xs g := by
    intro α xs f g
    induction xs with
    | nil => simp [qSum_nil_t]
    | cons x xs ih => rw [qSum_cons_t, qSum_cons_t, qSum_cons_t, ih]; ring
  have hsplit : qSum (List.finRange m) (fun a => qSum (List.finRange m) (fun b =>
        ((if a = a₁ ∧ b = b₁ then (1 : ℚ) else 0) +
         (if a = a₂ ∧ b = b₂ then (-1 : ℚ) else 0)) * M a b)) = M a₁ b₁ - M a₂ b₂ := by
    have h1 : ∀ a : Fin m, qSum (List.finRange m) (fun b =>
          ((if a = a₁ ∧ b = b₁ then (1 : ℚ) else 0) +
           (if a = a₂ ∧ b = b₂ then (-1 : ℚ) else 0)) * M a b) =
        qSum (List.finRange m) (fun b => (if a = a₁ ∧ b = b₁ then (1 : ℚ) else 0) * M a b) +
        qSum (List.finRange m) (fun b => (if a = a₂ ∧ b = b₂ then (-1 : ℚ) else 0) * M a b) := fun a => by
      rw [← hadd]; exact qSum_congr_t fun b _ => add_mul _ _ _
    rw [qSum_congr_t (fun a _ => h1 a), hadd, qSum_single_entry_t, qSum_single_entry_t]
    ring
  rw [hsplit]

private theorem trace_constraint_sum {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → ℚ) :
    qSum (List.finRange (n + 1)) (fun a => qSum (List.finRange (n + 1))
      (fun b => (if a = b ∧ a ≠ 0 then (1 : ℚ) else 0) * M a b)) = thetaTrace n M := by
  dsimp only [thetaTrace]
  rw [qSum_finRange_succ_t]
  have h0 : qSum (List.finRange (n + 1)) (fun b =>
      (if (0 : Fin (n + 1)) = b ∧ (0 : Fin (n + 1)) ≠ 0 then (1 : ℚ) else 0) * M 0 b) = 0 :=
    qSum_zero_t fun _ _ => by simp
  rw [h0, zero_add]
  refine qSum_congr_t fun u _ => ?_
  have h1 : qSum (List.finRange (n + 1)) (fun b =>
      (if u.succ = b ∧ u.succ ≠ 0 then (1 : ℚ) else 0) * M u.succ b) =
      qSum (List.finRange (n + 1)) (fun b => if b = u.succ then M u.succ u.succ else 0) :=
    qSum_congr_t fun b _ => by
      by_cases hb : b = u.succ
      · subst hb; simp [Fin.succ_ne_zero]
      · have hne : u.succ ≠ b := fun h => hb h.symm
        simp [hb, hne]
  rw [h1, qSum_ite_eq_nodup_t u.succ _ (List.nodup_finRange _) (List.mem_finRange _)]

/-- Generalized rational-threshold `O(n²)` Lovász `ϑ` monotone SDP circuit `lovaszThetaMSDPQ n τ`
extending `PNP.LovaszThetaSDPInterpolation.lovaszThetaMSDP n k` to arbitrary `τ : ℚ`. -/
def lovaszThetaMSDPQ (n : Nat) (τ : ℚ) : MonotoneSDPCircuit (n * n) where
  matDim := n + 1
  constraints :=
    [entryThetaSDP 0 0 1 1, entryThetaSDP 0 0 (-1) (-1)] ++
    (List.finRange n).flatMap (fun u =>
      [diffEntryThetaSDP 0 u.succ u.succ u.succ 0,
       diffEntryThetaSDP u.succ u.succ 0 u.succ 0]) ++
    ((List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v => entryThetaSDP u.succ v.succ 1 0) ++
    ((List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v =>
        if u = v then mkThetaSDP (fun _ _ => 0) 0
        else ⟨fun a b => if a = u.succ ∧ b = v.succ then -1 else 0,
              fun e => if e = edgeVar n u v then 1 else 0,
              fun e => by split_ifs <;> norm_num, 0⟩) ++
    [mkThetaSDP (fun a b => if a = b ∧ a ≠ 0 then 1 else 0) τ]

/-- Explicit quadratic size bound `(lovaszThetaMSDPQ n τ).size ≤ 3 * n * n + 4 * n + 4`. -/
theorem lovaszThetaMSDPQ_size_le (n : Nat) (τ : ℚ) :
    (lovaszThetaMSDPQ n τ).size ≤ 3 * n * n + 4 * n + 4 := by
  have hflat : ∀ {α β : Type} (xs : List α) (f : α → List β) (c : Nat),
      (∀ x ∈ xs, (f x).length = c) → (xs.flatMap f).length = xs.length * c := by
    intro α β xs f c hc
    induction xs with
    | nil => simp
    | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, hc x List.mem_cons_self,
          ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)), List.length_cons]
        ring
  dsimp only [lovaszThetaMSDPQ, MonotoneSDPCircuit.size]
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hflat (List.finRange n) _ 2 (fun _ _ => by simp),
    hflat (List.finRange n) _ n (fun _ _ => by simp),
    hflat (List.finRange n) _ n (fun _ _ => by simp)]
  simp only [List.length_finRange]
  have h : (n + 1) * (n + 1) + (2 + n * 2 + n * n + n * n + 1) = 3 * n * n + 4 * n + 4 := by ring
  omega

/-- Exact equivalence between `lovaszThetaMSDPQ n τ` acceptance and `lovaszThetaFeasible n z τ`. -/
theorem lovaszThetaMSDPQ_accepts_iff (n : Nat) (τ : ℚ) (z : Assignment (n * n)) :
    (lovaszThetaMSDPQ n τ).Accepts z ↔ lovaszThetaFeasible n z τ := by
  dsimp only [MonotoneSDPCircuit.Accepts, lovaszThetaMSDPQ]
  constructor
  · rintro ⟨M, hsym, hpsd, hM⟩
    have h00 : M 0 0 = 1 := by
      have h1 := (entryThetaSDP_holds_iff (nZ := n * n) 0 0 1 1 M z).mp
        (hM _ (by simp))
      have h2 := (entryThetaSDP_holds_iff (nZ := n * n) 0 0 (-1) (-1) M z).mp
        (hM _ (by simp))
      linarith
    have hdiag : ∀ u : Fin n, M 0 u.succ = M u.succ u.succ := fun u => by
      have h1 := (diffEntryThetaSDP_holds_iff (nZ := n * n) 0 u.succ u.succ u.succ 0 M z).mp
        (hM _ (by simp only [List.mem_append, List.mem_flatMap, List.mem_cons,
          List.mem_finRange, true_and]; left; left; left; right; exact ⟨u, Or.inl rfl⟩))
      have h2 := (diffEntryThetaSDP_holds_iff (nZ := n * n) u.succ u.succ 0 u.succ 0 M z).mp
        (hM _ (by simp only [List.mem_append, List.mem_flatMap, List.mem_cons,
          List.mem_finRange, true_and]; left; left; left; right; exact ⟨u, Or.inr (Or.inl rfl)⟩))
      linarith
    have hnn : ∀ u v : Fin n, 0 ≤ M u.succ v.succ := fun u v => by
      have h := (entryThetaSDP_holds_iff (nZ := n * n) u.succ v.succ 1 0 M z).mp
        (hM _ (by simp only [List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and]; left; left; right; exact ⟨u, v, rfl⟩))
      linarith
    have hedge : ∀ u v : Fin n, u ≠ v → M u.succ v.succ ≤ boolToRat (z (edgeVar n u v)) := by
      intro u v huv
      have hcon := hM (if u = v then mkThetaSDP (fun _ _ => 0) 0
          else ⟨fun a b => if a = u.succ ∧ b = v.succ then -1 else 0,
                fun e => if e = edgeVar n u v then 1 else 0,
                fun e => by split_ifs <;> norm_num, 0⟩)
        (by simp only [List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_finRange, true_and]; left; right; exact ⟨u, v, rfl⟩)
      simp only [huv, ↓reduceIte, MonotoneSDPConstraint.Holds] at hcon
      rw [qSum_single_entry_t, qSum_ite_mul_finRange_t, one_mul] at hcon
      linarith
    have htr : τ ≤ thetaTrace n M := by
      have h := (mkThetaSDP_holds_iff _ _ M z).mp
        (hM (mkThetaSDP (fun a b => if a = b ∧ a ≠ 0 then 1 else 0) τ)
          (by simp))
      rwa [trace_constraint_sum] at h
    exact ⟨M, ⟨hsym, hpsd, h00, hdiag, hnn, hedge⟩, htr⟩
  · rintro ⟨M, ⟨hsym, hpsd, h00, hdiag, hnn, hedge⟩, htr⟩
    refine ⟨M, hsym, hpsd, fun con hmem => ?_⟩
    simp only [List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_finRange, true_and] at hmem
    rcases hmem with ((((rfl | rfl) | ⟨u, (rfl | rfl)⟩) | ⟨u, v, rfl⟩) | ⟨u, v, rfl⟩) | rfl
    · rw [entryThetaSDP_holds_iff, h00]; norm_num
    · rw [entryThetaSDP_holds_iff, h00]; norm_num
    · rw [diffEntryThetaSDP_holds_iff, hdiag u]; linarith
    · rw [diffEntryThetaSDP_holds_iff, hdiag u]; linarith
    · rw [entryThetaSDP_holds_iff]; linarith [hnn u v]
    · by_cases huv : u = v
      · simp only [huv, ↓reduceIte]
        rw [mkThetaSDP_holds_iff]
        rw [qSum_zero_t (fun _ _ => qSum_zero_t (fun _ _ => zero_mul _))]
      · simp only [huv, ↓reduceIte, MonotoneSDPConstraint.Holds]
        rw [qSum_single_entry_t, qSum_ite_mul_finRange_t, one_mul]
        linarith [hedge u v huv]
    · rw [mkThetaSDP_holds_iff, trace_constraint_sum]
      exact htr

/-- Exact bridge to `PNP.LovaszThetaSDPInterpolation.lovaszThetaMSDP`: at integer threshold `k`,
`lovaszThetaMSDP n k` accepts `z` if and only if `lovaszThetaFeasible n z (k : ℚ)`. -/
theorem lovaszThetaMSDP_accepts_iff (n k : Nat) (z : Assignment (n * n)) :
    (lovaszThetaMSDP n k).Accepts z ↔ lovaszThetaFeasible n z (k : ℚ) := by
  have heq : lovaszThetaMSDP n k = lovaszThetaMSDPQ n (k : ℚ) := rfl
  rw [heq]
  exact lovaszThetaMSDPQ_accepts_iff n (k : ℚ) z

/-- Trivial zero-trace witness: `prodMomentMat (fun _ => 0)` satisfies `IsLovaszThetaMat n z` for
every graph `z`, with `thetaTrace = 0`. -/
theorem isLovaszThetaMat_zero (n : Nat) (z : Assignment (n * n)) :
    IsLovaszThetaMat n z (prodMomentMat (fun _ : Fin n => (0 : ℚ))) ∧
    thetaTrace n (prodMomentMat (fun _ : Fin n => (0 : ℚ))) = 0 := by
  have hcube : InUnitCube (fun _ : Fin n => (0 : ℚ)) := fun _ => ⟨le_refl 0, by norm_num⟩
  refine ⟨⟨prodMomentMat_symm _, prodMomentMat_psd hcube, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [prodMomentMat]
  · intro u; simp [prodMomentMat]
  · intro u v; dsimp only [prodMomentMat]; simp only [Fin.cases_succ]; split_ifs <;> norm_num
  · intro u v huv
    dsimp only [prodMomentMat]; simp only [Fin.cases_succ, huv, ↓reduceIte, mul_zero]
    cases z (edgeVar n u v) <;> norm_num [boolToRat]
  · dsimp only [thetaTrace]
    exact qSum_zero_t fun u _ => by simp [prodMomentMat]

/-- Monotonicity of Lovász `ϑ(Ḡ)` matrix feasibility under edge addition (`z₁ ≤ z₂`). -/
theorem isLovaszThetaMat_mono {n : Nat} {z₁ z₂ : Assignment (n * n)}
    (hle : ∀ e : Fin (n * n), z₁ e = true → z₂ e = true)
    {M : Fin (n + 1) → Fin (n + 1) → ℚ} (hM : IsLovaszThetaMat n z₁ M) :
    IsLovaszThetaMat n z₂ M := by
  obtain ⟨hsym, hpsd, h00, hdiag, hnn, hedge⟩ := hM
  refine ⟨hsym, hpsd, h00, hdiag, hnn, fun u v huv =>
    le_trans (hedge u v huv) (boolToRat_mono_t (hle (edgeVar n u v)))⟩

/-- Monotonicity of `lovaszThetaFeasible n z τ` under edge addition (`z₁ ≤ z₂`). -/
theorem lovaszThetaFeasible_mono_edges {n : Nat} {z₁ z₂ : Assignment (n * n)} {τ : ℚ}
    (hle : ∀ e : Fin (n * n), z₁ e = true → z₂ e = true)
    (h1 : lovaszThetaFeasible n z₁ τ) : lovaszThetaFeasible n z₂ τ := by
  obtain ⟨M, hM, htr⟩ := h1
  exact ⟨M, isLovaszThetaMat_mono hle hM, htr⟩

/-- Antitonicity of `lovaszThetaFeasible n z τ` in the threshold `τ`. -/
theorem lovaszThetaFeasible_antitone_threshold {n : Nat} {z : Assignment (n * n)} {τ₁ τ₂ : ℚ}
    (hτ : τ₁ ≤ τ₂) (h2 : lovaszThetaFeasible n z τ₂) : lovaszThetaFeasible n z τ₁ := by
  obtain ⟨M, hM, htr⟩ := h2
  exact ⟨M, hM, le_trans hτ htr⟩

/-- **Clique Lower Bound (`lovaszThetaFeasible_of_hasClique`):**
Every graph `z` containing a `k`-clique admits a valid Lovász `ϑ(Ḡ)` witness with trace `k`. -/
theorem lovaszThetaFeasible_of_hasClique {n k : Nat} {z : Assignment (n * n)}
    (hclq : hasClique n k z) : lovaszThetaFeasible n z (k : ℚ) := by
  obtain ⟨S, hcard, hS⟩ := hclq
  let x : Fin n → ℚ := fun u => if u ∈ S then 1 else 0
  have hcube : InUnitCube x := fun u => by dsimp only [x]; split_ifs <;> norm_num
  refine ⟨prodMomentMat x, ⟨prodMomentMat_symm x, prodMomentMat_psd hcube, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [prodMomentMat]
  · intro u; simp [prodMomentMat]
  · intro u v
    dsimp only [prodMomentMat]; simp only [Fin.cases_succ]
    by_cases huv : u = v
    · subst huv; simp [(hcube u).1]
    · simp only [huv, ↓reduceIte]; exact mul_nonneg (hcube u).1 (hcube v).1
  · intro u v huv
    dsimp only [prodMomentMat]; simp only [Fin.cases_succ, huv, ↓reduceIte]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · have he : z (edgeVar n u v) = true := hS u hu v hv huv
      simp [x, hu, hv, he, boolToRat]
    · simp [x, hu, hv]; cases z (edgeVar n u v) <;> norm_num [boolToRat]
    · simp [x, hu, hv]; cases z (edgeVar n u v) <;> norm_num [boolToRat]
    · simp [x, hu, hv]; cases z (edgeVar n u v) <;> norm_num [boolToRat]
  · dsimp only [thetaTrace]
    rw [qSum_finRange_eq_sum_t]
    have heq : (∑ u : Fin n, prodMomentMat x u.succ u.succ) =
        ∑ u : Fin n, if u ∈ S then (1 : ℚ) else 0 :=
      Finset.sum_congr rfl fun u _ => by simp [prodMomentMat, x]
    rw [heq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hcard]

/-- Core PSD coloring bound: if `col : Fin n → Fin s` assigns distinct colors to every pair of
distinct adjacent vertices in `z`, then every valid Lovász `ϑ(Ḡ)` matrix `M` has `thetaTrace n M ≤ s`. -/
theorem thetaTrace_le_of_offdiag_coloring {n s : Nat} {z : Assignment (n * n)}
    (col : Fin n → Fin s)
    (hvalid : ∀ u v : Fin n, u ≠ v → z (edgeVar n u v) = true → col u ≠ col v)
    {M : Fin (n + 1) → Fin (n + 1) → ℚ} (hM : IsLovaszThetaMat n z M) :
    thetaTrace n M ≤ (s : ℚ) := by
  obtain ⟨hsym, hpsd, h00, hdiag, hnn, hedge⟩ := hM
  have hsame_zero : ∀ u v : Fin n, u ≠ v → col u = col v → M u.succ v.succ = 0 := by
    intro u v huv hcol
    have hfalse : z (edgeVar n u v) = false := by
      cases h : z (edgeVar n u v) with
      | false => rfl
      | true => exact False.elim (hvalid u v huv h hcol)
    have hle := hedge u v huv
    rw [hfalse] at hle
    simp only [boolToRat, Bool.false_eq_true, ↓reduceIte] at hle
    linarith [hnn u v]
  have hcolor_le : ∀ c : Fin s,
      qSum (List.finRange n) (fun u => if col u = c then M u.succ u.succ else 0) ≤ 1 := by
    intro c
    let w : Fin n → ℚ := fun u => if col u = c then 1 else 0
    let vc : Fin (n + 1) → ℚ := Fin.cases (-1) w
    have hq := hpsd vc
    dsimp only [quadForm, bilinForm] at hq
    rw [← qSum_eq_saRatSum_t, qSum_finRange_succ_t] at hq
    have hrow0 : vc 0 * PNP.SheraliAdamsCore.ratSum (List.finRange (n + 1)) (fun j => M 0 j * vc j) =
        1 - qSum (List.finRange n) (fun u => if col u = c then M u.succ u.succ else 0) := by
      rw [← qSum_eq_saRatSum_t, qSum_finRange_succ_t]
      dsimp only [vc]; simp only [Fin.cases_zero, Fin.cases_succ, h00]
      have hs : qSum (List.finRange n) (fun j => M 0 j.succ * w j) =
          qSum (List.finRange n) (fun u => if col u = c then M u.succ u.succ else 0) :=
        qSum_congr_t fun u _ => by dsimp only [w]; rw [hdiag u]; split_ifs <;> ring
      rw [hs]; ring
    have hrows : qSum (List.finRange n) (fun i => vc i.succ *
          PNP.SheraliAdamsCore.ratSum (List.finRange (n + 1)) (fun j => M i.succ j * vc j)) = 0 := by
      refine qSum_zero_t fun u _ => ?_
      dsimp only [vc]; simp only [Fin.cases_succ]
      by_cases hcu : col u = c
      · have hwu : w u = 1 := by simp [w, hcu]
        rw [hwu, one_mul, ← qSum_eq_saRatSum_t, qSum_finRange_succ_t]
        simp only [Fin.cases_zero, Fin.cases_succ]
        have hcol_u : qSum (List.finRange n) (fun v => M u.succ v.succ * w v) = M u.succ u.succ := by
          have hc : qSum (List.finRange n) (fun v => M u.succ v.succ * w v) =
              qSum (List.finRange n) (fun v => if v = u then M u.succ u.succ else 0) := by
            refine qSum_congr_t fun v _ => ?_
            by_cases hvu : v = u
            · subst hvu; simp [w, hcu]
            · simp only [hvu, ↓reduceIte]
              by_cases hcv : col v = c
              · have hne : u ≠ v := fun h => hvu h.symm
                rw [hsame_zero u v hne (hcu.trans hcv.symm), zero_mul]
              · simp [w, hcv]
          rw [hc, qSum_ite_eq_nodup_t u _ (List.nodup_finRange _) (List.mem_finRange _)]
        rw [hcol_u, hsym u.succ 0, hdiag u]; ring
      · have hwu : w u = 0 := by simp [w, hcu]
        rw [hwu, zero_mul]
    rw [hrow0, hrows, add_zero] at hq
    linarith
  dsimp only [thetaTrace]
  have hpart : qSum (List.finRange n) (fun u => M u.succ u.succ) =
      qSum (List.finRange s) (fun c =>
        qSum (List.finRange n) (fun u => if col u = c then M u.succ u.succ else 0)) := by
    rw [qSum_swap_t]
    refine qSum_congr_t fun u _ => ?_
    have h1 : qSum (List.finRange s) (fun c => if col u = c then M u.succ u.succ else 0) =
        qSum (List.finRange s) (fun c => if c = col u then M u.succ u.succ else 0) :=
      qSum_congr_t fun c _ => by simp only [eq_comm]
    rw [h1, qSum_ite_eq_nodup_t (col u) _ (List.nodup_finRange _) (List.mem_finRange _)]
  rw [hpart]
  have hle := qSum_le_t (xs := List.finRange s) (fun c _ => hcolor_le c)
  rw [qSum_finRange_const_t, mul_one] at hle
  exact hle

/-- **Coloring Upper Bound (`thetaTrace_le_of_isColorable`):**
For every `s`-colorable graph `z`, every valid Lovász `ϑ(Ḡ)` matrix witness has trace at most `s`. -/
theorem thetaTrace_le_of_isColorable {n s : Nat} {z : Assignment (n * n)}
    (hcol : isColorable n s z) {M : Fin (n + 1) → Fin (n + 1) → ℚ}
    (hM : IsLovaszThetaMat n z M) : thetaTrace n M ≤ (s : ℚ) := by
  obtain ⟨col, hvalid⟩ := hcol
  exact thetaTrace_le_of_offdiag_coloring col (fun u v _ he => hvalid u v he) hM

/-- Universal upper bound `thetaTrace n M ≤ n` for every valid Lovász `ϑ(Ḡ)` matrix witness on
any graph `z` (taking `col = id : Fin n → Fin n`). -/
theorem thetaTrace_le_n {n : Nat} {z : Assignment (n * n)}
    {M : Fin (n + 1) → Fin (n + 1) → ℚ} (hM : IsLovaszThetaMat n z M) :
    thetaTrace n M ≤ (n : ℚ) :=
  thetaTrace_le_of_offdiag_coloring id (fun _ _ huv _ => huv) hM

/-- Set of real trace values achieved by valid rational Lovász `ϑ(Ḡ)` witnesses on graph `z`. -/
def lovaszThetaSet (n : Nat) (z : Assignment (n * n)) : Set ℝ :=
  { r : ℝ | ∃ M : Fin (n + 1) → Fin (n + 1) → ℚ, IsLovaszThetaMat n z M ∧ r = (thetaTrace n M : ℝ) }

/-- `lovaszThetaSet n z` is always nonempty (containing `0`). -/
theorem lovaszThetaSet_nonempty (n : Nat) (z : Assignment (n * n)) :
    (lovaszThetaSet n z).Nonempty := by
  obtain ⟨hM, htr⟩ := isLovaszThetaMat_zero n z
  exact ⟨0, prodMomentMat (fun _ : Fin n => (0 : ℚ)), hM, by rw [htr]; simp⟩

/-- `lovaszThetaSet n z` is bounded above by `n : ℝ`. -/
theorem lovaszThetaSet_bddAbove (n : Nat) (z : Assignment (n * n)) :
    BddAbove (lovaszThetaSet n z) := by
  refine ⟨(n : ℝ), fun r hr => ?_⟩
  obtain ⟨M, hM, rfl⟩ := hr
  exact_mod_cast thetaTrace_le_n hM

/-- **Real-Valued Lovász `ϑ(Ḡ)` Invariant (`lovaszThetaVal n z : ℝ`):**
Defined as `sSup (lovaszThetaSet n z)` over all rational PSD witnesses `IsLovaszThetaMat n z M`. -/
noncomputable def lovaszThetaVal (n : Nat) (z : Assignment (n * n)) : ℝ :=
  sSup (lovaszThetaSet n z)

/-- Nonnegativity `0 ≤ lovaszThetaVal n z`. -/
theorem lovaszThetaVal_nonneg (n : Nat) (z : Assignment (n * n)) :
    0 ≤ lovaszThetaVal n z := by
  obtain ⟨hM, htr⟩ := isLovaszThetaMat_zero n z
  exact le_csSup (lovaszThetaSet_bddAbove n z)
    ⟨prodMomentMat (fun _ : Fin n => (0 : ℚ)), hM, by rw [htr]; simp⟩

/-- Universal upper bound `lovaszThetaVal n z ≤ n`. -/
theorem lovaszThetaVal_le_n (n : Nat) (z : Assignment (n * n)) :
    lovaszThetaVal n z ≤ (n : ℝ) :=
  csSup_le (lovaszThetaSet_nonempty n z) fun _ ⟨_, hM, hr⟩ => by
    rw [hr]; exact_mod_cast thetaTrace_le_n hM

/-- Every feasible threshold `τ : ℚ` gives `(τ : ℝ) ≤ lovaszThetaVal n z`. -/
theorem lovaszThetaVal_ge_of_feasible {n : Nat} {z : Assignment (n * n)} {τ : ℚ}
    (h : lovaszThetaFeasible n z τ) : (τ : ℝ) ≤ lovaszThetaVal n z := by
  obtain ⟨M, hM, htr⟩ := h
  have hmem : (thetaTrace n M : ℝ) ∈ lovaszThetaSet n z := ⟨M, hM, rfl⟩
  have hle : (τ : ℝ) ≤ (thetaTrace n M : ℝ) := by exact_mod_cast htr
  exact le_trans hle (le_csSup (lovaszThetaSet_bddAbove n z) hmem)

/-- **Monotonicity of `lovaszThetaVal` Under Edge Addition (`lovaszThetaVal_mono`):**
Adding edges to `z` can only expand the feasible PSD cone and hence never decreases `ϑ(Ḡ)`. -/
theorem lovaszThetaVal_mono {n : Nat} {z₁ z₂ : Assignment (n * n)}
    (hle : ∀ e : Fin (n * n), z₁ e = true → z₂ e = true) :
    lovaszThetaVal n z₁ ≤ lovaszThetaVal n z₂ := by
  refine csSup_le (lovaszThetaSet_nonempty n z₁) fun r ⟨M, hM, hr⟩ => ?_
  exact le_csSup (lovaszThetaSet_bddAbove n z₂) ⟨M, isLovaszThetaMat_mono hle hM, hr⟩

/-- **Lovász Sandwich Theorem (`lovasz_theta_sandwich`):**
For every graph assignment `z : Assignment (n * n)`:
1. If `z` contains a `k`-clique, then `(k : ℝ) ≤ lovaszThetaVal n z`;
2. If `z` is `s`-colorable, then `lovaszThetaVal n z ≤ (s : ℝ)`. -/
theorem lovasz_theta_sandwich {n : Nat} (z : Assignment (n * n)) :
    (∀ k : Nat, hasClique n k z → (k : ℝ) ≤ lovaszThetaVal n z) ∧
    (∀ s : Nat, isColorable n s z → lovaszThetaVal n z ≤ (s : ℝ)) := by
  refine ⟨fun k hclq => lovaszThetaVal_ge_of_feasible (lovaszThetaFeasible_of_hasClique hclq),
    fun s hcol => csSup_le (lovaszThetaSet_nonempty n z) fun _ ⟨_, hM, hr⟩ => ?_⟩
  rw [hr]
  exact_mod_cast thetaTrace_le_of_isColorable hcol hM

end LovaszThetaRelaxation

section TardosExactThresholdFunctions

/-! ## Section 2: Tardos's Explicit Monotone Lovász-Theta Threshold Functions -/

/-- **Tardos's Explicit Monotone Function (`tardosFn n k`):**
Tests whether graph `z` admits a rational Lovász `ϑ(Ḡ)` PSD witness of trace at least `k - 1/2`
(equivalently, `(lovaszThetaMSDPQ n ((k : ℚ) - 1 / 2)).Accepts z`). -/
noncomputable def tardosFn (n k : Nat) (z : Assignment (n * n)) : Bool :=
  @decide (lovaszThetaFeasible n z ((k : ℚ) - 1 / 2)) (Classical.propDecidable _)

/-- Characterization `tardosFn n k z = true ↔ lovaszThetaFeasible n z (k - 1/2)`. -/
theorem tardosFn_eq_true_iff (n k : Nat) (z : Assignment (n * n)) :
    tardosFn n k z = true ↔ lovaszThetaFeasible n z ((k : ℚ) - 1 / 2) := by
  unfold tardosFn
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

/-- Equivalence with the `O(n²)` monotone SDP circuit `lovaszThetaMSDPQ n (k - 1/2)`. -/
theorem tardosFn_eq_true_iff_msdp (n k : Nat) (z : Assignment (n * n)) :
    tardosFn n k z = true ↔ (lovaszThetaMSDPQ n ((k : ℚ) - 1 / 2)).Accepts z := by
  rw [tardosFn_eq_true_iff, lovaszThetaMSDPQ_accepts_iff]

/-- **Monotonicity of `tardosFn n k` (`tardosFn_monotone`):**
Adding edges preserves `tardosFn n k z = true`. -/
theorem tardosFn_monotone (n k : Nat) {z₁ z₂ : Assignment (n * n)}
    (hle : ∀ e : Fin (n * n), z₁ e = true → z₂ e = true)
    (h1 : tardosFn n k z₁ = true) : tardosFn n k z₂ = true :=
  (tardosFn_eq_true_iff n k z₂).mpr
    (lovaszThetaFeasible_mono_edges hle ((tardosFn_eq_true_iff n k z₁).mp h1))

/-- **Exact Clique–Coloring Sandwich for `tardosFn` (`tardosFn_separates_clique_coloring`):**
For every `1 ≤ k`:
1. If `z` contains a `k`-clique (`ω(z) ≥ k`), then `tardosFn n k z = true`;
2. If `z` is `(k - 1)`-colorable (`χ(z) ≤ k - 1`), then `tardosFn n k z = false`. -/
theorem tardosFn_separates_clique_coloring {n k : Nat} (hk : 1 ≤ k) :
    SeparatesCliqueSColoringFn n k (k - 1) (tardosFn n k) := by
  refine ⟨fun z hclq => ?_, fun z hcol => ?_⟩
  · apply (tardosFn_eq_true_iff n k z).mpr
    exact lovaszThetaFeasible_antitone_threshold (by linarith)
      (lovaszThetaFeasible_of_hasClique hclq)
  · cases h : tardosFn n k z with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨M, hM, htr⟩ := (tardosFn_eq_true_iff n k z).mp h
        have hle := thetaTrace_le_of_isColorable hcol hM
        have hk_cast : ((k - 1 : Nat) : ℚ) + 1 = (k : ℚ) := by
          exact_mod_cast Nat.sub_add_cancel hk
        linarith

/-- Real-supremum threshold companion `tardosRealFn n k`: tests whether `(k : ℝ) - 1/2 ≤ ϑ(Ḡ)`. -/
noncomputable def tardosRealFn (n k : Nat) (z : Assignment (n * n)) : Bool :=
  @decide ((k : ℝ) - 1 / 2 ≤ lovaszThetaVal n z) (Classical.propDecidable _)

/-- Characterization `tardosRealFn n k z = true ↔ (k : ℝ) - 1/2 ≤ lovaszThetaVal n z`. -/
theorem tardosRealFn_eq_true_iff (n k : Nat) (z : Assignment (n * n)) :
    tardosRealFn n k z = true ↔ (k : ℝ) - 1 / 2 ≤ lovaszThetaVal n z := by
  unfold tardosRealFn
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

/-- Monotonicity of `tardosRealFn n k` under edge addition. -/
theorem tardosRealFn_monotone (n k : Nat) {z₁ z₂ : Assignment (n * n)}
    (hle : ∀ e : Fin (n * n), z₁ e = true → z₂ e = true)
    (h1 : tardosRealFn n k z₁ = true) : tardosRealFn n k z₂ = true :=
  (tardosRealFn_eq_true_iff n k z₂).mpr
    (le_trans ((tardosRealFn_eq_true_iff n k z₁).mp h1) (lovaszThetaVal_mono hle))

/-- Exact Clique–Coloring separation for `tardosRealFn n k` (`1 ≤ k`). -/
theorem tardosRealFn_separates_clique_coloring {n k : Nat} (hk : 1 ≤ k) :
    SeparatesCliqueSColoringFn n k (k - 1) (tardosRealFn n k) := by
  refine ⟨fun z hclq => ?_, fun z hcol => ?_⟩
  · apply (tardosRealFn_eq_true_iff n k z).mpr
    have hge := (lovasz_theta_sandwich z).1 k hclq
    linarith
  · cases h : tardosRealFn n k z with
    | false => rfl
    | true =>
        exfalso
        have hge := (tardosRealFn_eq_true_iff n k z).mp h
        have hle := (lovasz_theta_sandwich z).2 (k - 1) hcol
        have hk_cast : ((k - 1 : Nat) : ℝ) + 1 = (k : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hk
        linarith

end TardosExactThresholdFunctions

section TardosMonotoneRounding

/-! ## Section 3: Tardos's (1988) Monotone Perturbed-Approximation Construction -/

/-- Number of active edges `|{ e : Fin (n * n) | z e = true }|` in graph assignment `z`. -/
def edgeCount (n : Nat) (z : Assignment (n * n)) : Nat :=
  (Finset.univ.filter (fun e : Fin (n * n) => z e = true)).card

/-- Upper bound `edgeCount n z ≤ n * n`. -/
theorem edgeCount_le (n : Nat) (z : Assignment (n * n)) :
    edgeCount n z ≤ n * n := by
  calc edgeCount n z ≤ (Finset.univ : Finset (Fin (n * n))).card := Finset.card_filter_le _ _
    _ = n * n := by simp [Fintype.card_fin]

/-- Strict monotonicity of `edgeCount` under strict edge addition: if `z₁ ≤ z₂` and `z₁ ≠ z₂`,
then `edgeCount n z₁ + 1 ≤ edgeCount n z₂`. -/
theorem edgeCount_strict_mono {n : Nat} {z₁ z₂ : Assignment (n * n)}
    (hle : ∀ e : Fin (n * n), z₁ e = true → z₂ e = true) (hne : z₁ ≠ z₂) :
    edgeCount n z₁ + 1 ≤ edgeCount n z₂ := by
  let S₁ := Finset.univ.filter (fun e : Fin (n * n) => z₁ e = true)
  let S₂ := Finset.univ.filter (fun e : Fin (n * n) => z₂ e = true)
  have hsub : S₁ ⊆ S₂ := fun e he => by
    rw [Finset.mem_filter] at he ⊢
    exact ⟨Finset.mem_univ _, hle e he.2⟩
  have hdiff : ∃ e : Fin (n * n), z₁ e ≠ z₂ e := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨e₀, he₀⟩ := hdiff
  have hz1F : z₁ e₀ = false := by
    cases h1 : z₁ e₀ with
    | false => rfl
    | true => exact False.elim (he₀ (by rw [h1, hle e₀ h1]))
  have hz2T : z₂ e₀ = true := by
    cases h2 : z₂ e₀ with
    | true => rfl
    | false => exact False.elim (he₀ (by rw [hz1F, h2]))
  have hssub : S₁ ⊂ S₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
    have hmem2 : e₀ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2T⟩
    rw [← heq] at hmem2
    have h1 := (Finset.mem_filter.mp hmem2).2
    rw [hz1F] at h1; cases h1⟩
  exact Finset.card_lt_card hssub

/-- Grid denominator `tardosGridDenom n = 4 * (n * n + 1)` used in Tardos's monotone edge-count
perturbation `θ̃(z) + edgeCount(z) / (4 (n² + 1))`. -/
def tardosGridDenom (n : Nat) : Nat :=
  4 * (n * n + 1)

/-- Precision specification for an additive Lovász `ϑ(Ḡ)` approximation oracle `θApprox`:
approximates `lovaszThetaVal n z` within additive error `≤ 1 / (8 * (n² + 1))`. -/
def IsLovaszThetaApprox (n : Nat) (θApprox : Assignment (n * n) → ℚ) : Prop :=
  ∀ z : Assignment (n * n),
    |(θApprox z : ℝ) - lovaszThetaVal n z| ≤ 1 / (2 * (tardosGridDenom n : ℝ))

/-- **Tardos's Monotone Perturbed-Approximation Function (`tardosApproxFn n k θApprox`):**
Given any rational-valued approximation `θApprox` of `ϑ(Ḡ)`, adds the edge-count tie-breaker
`edgeCount n z / (4 * (n² + 1))` and thresholds at `k - 1/2`. -/
def tardosApproxFn (n k : Nat) (θApprox : Assignment (n * n) → ℚ)
    (z : Assignment (n * n)) : Bool :=
  decide (((k : ℚ) - 1 / 2) ≤ θApprox z + (edgeCount n z : ℚ) / (tardosGridDenom n : ℚ))

/-- **Tardos's Monotone-Rounding Theorem (`tardosApproxFn_monotone`):**
Whenever `θApprox` approximates `ϑ(Ḡ)` within `± 1 / (8 (n² + 1))`, the perturbed threshold
function `tardosApproxFn n k θApprox` is **strictly monotone** in edges, even if `θApprox` itself
is non-monotone. -/
theorem tardosApproxFn_monotone {n k : Nat} {θApprox : Assignment (n * n) → ℚ}
    (happrox : IsLovaszThetaApprox n θApprox)
    {z₁ z₂ : Assignment (n * n)} (hle : ∀ e : Fin (n * n), z₁ e = true → z₂ e = true)
    (h1 : tardosApproxFn n k θApprox z₁ = true) :
    tardosApproxFn n k θApprox z₂ = true := by
  by_cases heq : z₁ = z₂
  · rwa [← heq]
  · unfold tardosApproxFn at h1 ⊢
    rw [decide_eq_true_eq] at h1 ⊢
    have hD_pos : (0 : ℝ) < (tardosGridDenom n : ℝ) := by
      dsimp only [tardosGridDenom]; positivity
    have h1R : ((k : ℝ) - 1 / 2) ≤ (θApprox z₁ : ℝ) + (edgeCount n z₁ : ℝ) / (tardosGridDenom n : ℝ) := by
      have h1' : (((k : ℚ) - 1 / 2 : ℚ) : ℝ) ≤
          ((θApprox z₁ + (edgeCount n z₁ : ℚ) / (tardosGridDenom n : ℚ) : ℚ) : ℝ) :=
        Rat.cast_le.mpr h1
      simpa using h1'
    have ha1 := abs_le.mp (happrox z₁)
    have ha2 := abs_le.mp (happrox z₂)
    have hθ_mono : lovaszThetaVal n z₁ ≤ lovaszThetaVal n z₂ := lovaszThetaVal_mono hle
    have hedge : (edgeCount n z₁ : ℝ) + 1 ≤ (edgeCount n z₂ : ℝ) := by
      exact_mod_cast edgeCount_strict_mono hle heq
    have hdiv_step : (edgeCount n z₁ : ℝ) / (tardosGridDenom n : ℝ) +
        1 / (tardosGridDenom n : ℝ) ≤ (edgeCount n z₂ : ℝ) / (tardosGridDenom n : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hedge (le_of_lt hD_pos)
    have h2ε : 1 / (2 * (tardosGridDenom n : ℝ)) + 1 / (2 * (tardosGridDenom n : ℝ)) =
        1 / (tardosGridDenom n : ℝ) := by
      field_simp; ring
    have h2R : ((k : ℝ) - 1 / 2) ≤ (θApprox z₂ : ℝ) + (edgeCount n z₂ : ℝ) / (tardosGridDenom n : ℝ) := by
      linarith [ha1.2, ha2.1, hθ_mono, hdiv_step, h2ε]
    have h2' : (((k : ℚ) - 1 / 2 : ℚ) : ℝ) ≤
        ((θApprox z₂ + (edgeCount n z₂ : ℚ) / (tardosGridDenom n : ℚ) : ℚ) : ℝ) := by
      simpa using h2R
    exact Rat.cast_le.mp h2'

/-- **Tardos's Rounded-Approximation Sandwich (`tardosApproxFn_separates_clique_coloring`):**
For every `1 ≤ k` and every `θApprox` satisfying `IsLovaszThetaApprox n θApprox`,
`tardosApproxFn n k θApprox` accepts every graph with a `k`-clique and rejects every
`(k - 1)`-colorable graph. -/
theorem tardosApproxFn_separates_clique_coloring {n k : Nat} (hk : 1 ≤ k)
    {θApprox : Assignment (n * n) → ℚ} (happrox : IsLovaszThetaApprox n θApprox) :
    SeparatesCliqueSColoringFn n k (k - 1) (tardosApproxFn n k θApprox) := by
  have hD_ge4 : (4 : ℝ) ≤ (tardosGridDenom n : ℝ) := by
    dsimp only [tardosGridDenom]
    have h1 : 4 ≤ 4 * (n * n + 1) := by omega
    exact_mod_cast h1
  have hD_pos : (0 : ℝ) < (tardosGridDenom n : ℝ) := by linarith
  have hε_le : 1 / (2 * (tardosGridDenom n : ℝ)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨fun z hclq => ?_, fun z hcol => ?_⟩
  · unfold tardosApproxFn
    rw [decide_eq_true_eq]
    have ha := (abs_le.mp (happrox z)).1
    have hge := (lovasz_theta_sandwich z).1 k hclq
    have hec_nn : (0 : ℝ) ≤ (edgeCount n z : ℝ) / (tardosGridDenom n : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hD_pos)
    have hR : ((k : ℝ) - 1 / 2) ≤ (θApprox z : ℝ) + (edgeCount n z : ℝ) / (tardosGridDenom n : ℝ) := by
      linarith
    have hR' : (((k : ℚ) - 1 / 2 : ℚ) : ℝ) ≤
        ((θApprox z + (edgeCount n z : ℚ) / (tardosGridDenom n : ℚ) : ℚ) : ℝ) := by
      simpa using hR
    exact Rat.cast_le.mp hR'
  · unfold tardosApproxFn
    rw [decide_eq_false_iff_not]
    intro hleQ
    have hleR : ((k : ℝ) - 1 / 2) ≤ (θApprox z : ℝ) + (edgeCount n z : ℝ) / (tardosGridDenom n : ℝ) := by
      have h' : (((k : ℚ) - 1 / 2 : ℚ) : ℝ) ≤
          ((θApprox z + (edgeCount n z : ℚ) / (tardosGridDenom n : ℚ) : ℚ) : ℝ) :=
        Rat.cast_le.mpr hleQ
      simpa using h'
    have ha := (abs_le.mp (happrox z)).2
    have hθ_le := (lovasz_theta_sandwich z).2 (k - 1) hcol
    have hec_le : (edgeCount n z : ℝ) / (tardosGridDenom n : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hD_pos (by norm_num)]
      have h1 : 4 * edgeCount n z ≤ tardosGridDenom n := by
        dsimp only [tardosGridDenom]
        have := edgeCount_le n z
        omega
      have h1R : 4 * (edgeCount n z : ℝ) ≤ (tardosGridDenom n : ℝ) := by exact_mod_cast h1
      linarith
    have hk_cast : ((k - 1 : Nat) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hk
    linarith

end TardosMonotoneRounding

section TardosMonotoneLowerBounds

/-! ## Section 4: Exponential Monotone Circuit Lower Bounds for Tardos's Functions -/

/-- **Exponential Monotone Circuit Lower Bound for `tardosFn` (`tardosFn_monotone_circuit_exp_lb`):**
For every `t ≥ 2` and `n ≥ abVertexThreshold t = 512 * t^6 * (Nat.log 2 t + 2)^2`, every
`MonotoneCircuit (n * n)` computing `tardosFn n (t^2 + 1)` requires exponential size
`2 ^ t ≤ C.size` (`2^{Ω((n / log² n)^{1/6})}`). -/
theorem tardosFn_monotone_circuit_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n)
    {C : MonotoneCircuit (n * n)} (hC : ∀ z, C.eval z = tardosFn n (t ^ 2 + 1) z) :
    2 ^ t ≤ C.size := by
  have hsep : SeparatesCliqueSColoringFn n (t ^ 2 + 1) (t ^ 2) (tardosFn n (t ^ 2 + 1)) := by
    have h := tardosFn_separates_clique_coloring (n := n) (k := t ^ 2 + 1) (by omega)
    rwa [Nat.add_sub_cancel] at h
  exact alon_boppana_any_monotone_separator_lb ht hn (Nat.le_refl _) hsep hC

/-- **Exponential Monotone Circuit Lower Bound for `tardosRealFn` (`tardosRealFn_monotone_circuit_exp_lb`):**
Every `MonotoneCircuit (n * n)` computing `tardosRealFn n (t^2 + 1)` at `n ≥ abVertexThreshold t`
requires size `2 ^ t ≤ C.size`. -/
theorem tardosRealFn_monotone_circuit_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n)
    {C : MonotoneCircuit (n * n)} (hC : ∀ z, C.eval z = tardosRealFn n (t ^ 2 + 1) z) :
    2 ^ t ≤ C.size := by
  have hsep : SeparatesCliqueSColoringFn n (t ^ 2 + 1) (t ^ 2) (tardosRealFn n (t ^ 2 + 1)) := by
    have h := tardosRealFn_separates_clique_coloring (n := n) (k := t ^ 2 + 1) (by omega)
    rwa [Nat.add_sub_cancel] at h
  exact alon_boppana_any_monotone_separator_lb ht hn (Nat.le_refl _) hsep hC

/-- **Exponential Monotone Circuit Lower Bound for `tardosApproxFn` (`tardosApproxFn_monotone_circuit_exp_lb`):**
For ANY additive `1 / (8 (n² + 1))`-approximation `θApprox` of `ϑ(Ḡ)`, every
`MonotoneCircuit (n * n)` computing Tardos's monotone rounded function
`tardosApproxFn n (t^2 + 1) θApprox` at `n ≥ abVertexThreshold t` requires size `2 ^ t ≤ C.size`. -/
theorem tardosApproxFn_monotone_circuit_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n)
    {θApprox : Assignment (n * n) → ℚ} (happrox : IsLovaszThetaApprox n θApprox)
    {C : MonotoneCircuit (n * n)}
    (hC : ∀ z, C.eval z = tardosApproxFn n (t ^ 2 + 1) θApprox z) :
    2 ^ t ≤ C.size := by
  have hsep : SeparatesCliqueSColoringFn n (t ^ 2 + 1) (t ^ 2)
      (tardosApproxFn n (t ^ 2 + 1) θApprox) := by
    have h := tardosApproxFn_separates_clique_coloring (n := n) (k := t ^ 2 + 1) (by omega) happrox
    rwa [Nat.add_sub_cancel] at h
  exact alon_boppana_any_monotone_separator_lb ht hn (Nat.le_refl _) hsep hC

/-- **Superpolynomial Monotone Lower Bound for `tardosFn` (`tardosFn_not_in_monotone_poly`):**
For every polynomial bound `A * (n * n + 2) ^ d`, there exists `t ≥ 2` such that at
`n = abVertexThreshold t`, every `MonotoneCircuit (n * n)` computing `tardosFn n (t^2 + 1)` has
size strictly exceeding `A * (n * n + 2) ^ d`. -/
theorem tardosFn_not_in_monotone_poly (A d : Nat) :
    ∃ t : Nat, 2 ≤ t ∧
      let n := abVertexThreshold t
      ∀ C : MonotoneCircuit (n * n),
        (∀ z, C.eval z = tardosFn n (t ^ 2 + 1) z) →
        A * (n * n + 2) ^ d < C.size := by
  obtain ⟨t, ht, hlb⟩ := alon_boppana_superpoly_clique_coloring_lb A d
  refine ⟨t, ht, fun C hC => hlb C ?_⟩
  have hsep : SeparatesCliqueSColoringFn (abVertexThreshold t) (t ^ 2 + 1) (t ^ 2)
      (tardosFn (abVertexThreshold t) (t ^ 2 + 1)) := by
    have h := tardosFn_separates_clique_coloring (n := abVertexThreshold t) (k := t ^ 2 + 1) (by omega)
    rwa [Nat.add_sub_cancel] at h
  refine ⟨fun S hS => ?_, fun col => ?_⟩
  · rw [hC]; exact hsep.1 _ (hasClique_cliqueAssign hS)
  · rw [hC]; exact hsep.2 _ (isColorable_coloringAssign col)

end TardosMonotoneLowerBounds

end PNP.TardosLovaszThetaMonotoneFunction

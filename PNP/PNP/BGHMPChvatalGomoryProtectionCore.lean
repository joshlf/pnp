/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ChvatalGomoryRankBounds
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact Chvátal–Gomory Rank, Rank = Minimum Cutting-Planes Depth, & `1/q`-Grid Protection

This module adds three pieces of rank-theoretic infrastructure on top of the Chvátal–Gomory
(`CG`) closure of `PNP.ChvatalGomoryRankCore` and the half-integral protection lemma and
Prover–Adversary game of `PNP.ChvatalGomoryRankBounds`. They follow the rank framework of
Buresh-Oppenheim, Galesi, Hoory, Magen, and Pitassi (*Rank bounds and integrality gaps for
cutting planes procedures*, Theory of Computing 2 (2006), 65–90; FOCS 2003).

1. **The exact Chvátal–Gomory rank as a number (`cgRank`, `cnfCGRank`).**
   For a polyhedral system `P ⊆ [0, 1]^n` with empty integer hull, `cgRank P` is the least `r`
   such that the `r`-th closure `P^{(r)}` contains a syntactic contradiction. Existence comes
   from the `n`-round completeness theorem `unsat_polySystem_hasCGRefutation`, so
   `cgRank P ≤ n` (`cgRank_le_dim`). The predicate `CGRankAtLeast k P` is exactly
   `k ≤ cgRank P` (`cgRankAtLeast_iff_le_cgRank`), and every surviving point of
   `CGPolytope m P` or Prover win of length `m` gives `m < cgRank P`.
2. **Rank equals minimum Cutting-Planes division depth.**
   For an unsatisfiable CNF, `cnfCGRank cnf ≤ cpDivisionDepth π` for every Cutting Planes
   refutation `π` (`cnfCGRank_le_cpDivisionDepth`), and some refutation attains it
   (`exists_cpProof_depth_eq_cnfCGRank`). So the rank is the minimum division depth over all
   refutations, and every rank lower bound is a depth lower bound for Cutting Planes.
3. **`1/q`-grid protection lemma (`grid_protection_step`).**
   This generalizes the half-integral protection lemma from the grid `{0, 1/2, 1}` to the grid
   `{0, 1/q, …, 1}`. Let `x ∈ [0, 1]^n` have every coordinate in `(1/q)ℤ`. Suppose every point
   obtained from `x` by rounding at most `q - 1` of its fractional coordinates to `0` or `1`
   lies in `P^{(r)}`. Then `x ∈ P^{(r+1)}`.
   The reason is that for any integer normal `c`, the value `c · x` lies in `(1/q)ℤ`, so its
   fractional part is at most `(q - 1)/q`, while rounding one fractional coordinate with
   `c_i ≠ 0` in the decreasing direction lowers `c · x` by at least `1/q`.
   The grid game `GridProverWin` packages this lemma with convex averaging. For `q = 2` it
   contains the half-integral game `ProverWin` (`proverWin_implies_gridProverWin_two`).

## Literature

- Joshua Buresh-Oppenheim, Nicola Galesi, Shlomo Hoory, Avner Magen, and Toniann Pitassi
  (2006), *Rank bounds and integrality gaps for cutting planes procedures*, Theory of
  Computing 2(1), 65–90 (`doi:10.4086/toc.2006.v002a004`); preliminary version in FOCS 2003,
  318–327 (`doi:10.1109/sfcs.2003.1238206`).
- Vašek Chvátal, William Cook, and Mark Hartmann (1989), *On cutting-plane proofs in
  combinatorial optimization*, Linear Algebra and its Applications 114/115, 455–499.
- Alexander Bockmayr, Friedrich Eisenbrand, Mark Hartmann, and Andreas S. Schulz (1999),
  *On the Chvátal rank of polytopes in the 0/1 cube*, Discrete Applied Mathematics 98, 21–27.

## Scope

The grid lemma is stated in the protection-set form used throughout this development: it
needs every rounding of at most `q - 1` fractional coordinates, in both directions. It is a
sufficient condition for survival, not a characterization of `P^{(r+1)}`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BGHMPChvatalGomoryProtectionCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ChvatalGomoryRankCore
open PNP.ChvatalGomoryRankBounds

/-! ## Section 1: Bridging `ratSum` to `Finset` Sums -/

/-- `ratSum l f` is the ordinary list sum of `l.map f`. -/
theorem ratSum_eq_map_sum {α : Type*} (l : List α) (f : α → ℚ) :
    ratSum l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ratSum_cons, ih]

/-- Over `List.finRange n`, `ratSum` agrees with the `Finset.univ` sum. -/
theorem ratSum_finRange_eq_sum {n : Nat} (f : Fin n → ℚ) :
    ratSum (List.finRange n) f = ∑ i, f i := by
  rw [ratSum_eq_map_sum, Fin.sum_univ_def]

/-- The rational dot product `dotQ c x` as a `Finset.univ` sum. -/
theorem dotQ_eq_sum {n : Nat} (c : Fin n → Int) (x : Fin n → ℚ) :
    dotQ c x = ∑ i, (c i : ℚ) * x i :=
  ratSum_finRange_eq_sum _

/-! ## Section 2: The Exact Chvátal–Gomory Rank -/

/-- A polyhedral system has empty integer hull when no Boolean assignment satisfies it. -/
def EmptyIntHull {n : Nat} (P : PolySystem n) : Prop :=
  ∀ a : Assignment n, ¬ IntSol P a

/-- A system with empty integer hull has a Chvátal–Gomory refutation (in at most `n` rounds). -/
theorem exists_hasCGRefutation {n : Nat} {P : PolySystem n} (h : EmptyIntHull P) :
    ∃ r : Nat, HasCGRefutation r P :=
  ⟨n, unsat_polySystem_hasCGRefutation P h⟩

open Classical in
/-- The exact Chvátal–Gomory rank of a system with empty integer hull: the least number of
closure rounds after which a syntactic contradiction is derivable. -/
noncomputable def cgRank {n : Nat} (P : PolySystem n) (h : EmptyIntHull P) : Nat :=
  Nat.find (exists_hasCGRefutation h)

open Classical in
/-- The system is refuted after exactly `cgRank P h` rounds. -/
theorem cgRank_spec {n : Nat} {P : PolySystem n} (h : EmptyIntHull P) :
    HasCGRefutation (cgRank P h) P :=
  Nat.find_spec (exists_hasCGRefutation h)

open Classical in
/-- Any refutation after `r` rounds bounds the rank by `r`. -/
theorem cgRank_le_of_hasCGRefutation {n : Nat} {P : PolySystem n} (h : EmptyIntHull P)
    {r : Nat} (hr : HasCGRefutation r P) : cgRank P h ≤ r :=
  Nat.find_min' (exists_hasCGRefutation h) hr

open Classical in
/-- No refutation exists below the rank. -/
theorem not_hasCGRefutation_of_lt_cgRank {n : Nat} {P : PolySystem n} (h : EmptyIntHull P)
    {r : Nat} (hr : r < cgRank P h) : ¬ HasCGRefutation r P :=
  Nat.find_min (exists_hasCGRefutation h) hr

/-- The rank of a system over `n` variables is at most `n`. -/
theorem cgRank_le_dim {n : Nat} {P : PolySystem n} (h : EmptyIntHull P) : cgRank P h ≤ n :=
  cgRank_le_of_hasCGRefutation h (unsat_polySystem_hasCGRefutation P h)

/-- The lower-bound predicate `CGRankAtLeast k P` says exactly `k ≤ cgRank P h`. -/
theorem cgRankAtLeast_iff_le_cgRank {n : Nat} {P : PolySystem n} (h : EmptyIntHull P)
    {k : Nat} : CGRankAtLeast k P ↔ k ≤ cgRank P h := by
  constructor
  · intro hk
    by_contra hlt
    exact hk _ (Nat.lt_of_not_le hlt) (cgRank_spec h)
  · intro hk r hr
    exact not_hasCGRefutation_of_lt_cgRank h (Nat.lt_of_lt_of_le hr hk)

/-- A point surviving `m` closure rounds forces `m < cgRank P h`. -/
theorem lt_cgRank_of_cgPolytope {n : Nat} {P : PolySystem n} (h : EmptyIntHull P)
    {m : Nat} {x : Fin n → ℚ} (hx : CGPolytope m P x) : m < cgRank P h :=
  (cgRankAtLeast_iff_le_cgRank h).mp (cgPolytope_nonempty_cgRankAtLeast ⟨x, hx⟩)

/-- A Prover win of length `m` in the half-integral game forces `m < cgRank P h`. -/
theorem lt_cgRank_of_proverWin {n : Nat} {P : PolySystem n} (h : EmptyIntHull P)
    {m : Nat} {x : Fin n → ℚ} (hw : ProverWin P x m) : m < cgRank P h :=
  lt_cgRank_of_cgPolytope h (proverWin_implies_cgPolytope hw)

/-- The polyhedral translation of an unsatisfiable CNF has empty integer hull. -/
theorem emptyIntHull_of_unsat {n : Nat} {cnf : CNF n} (h : cnf.Unsatisfiable) :
    EmptyIntHull (cnfToPolySystem cnf) := by
  intro a ha
  have hev := (cnfToPolySystem_intSol_iff cnf a).mp ha
  rw [h a] at hev
  exact Bool.false_ne_true hev

/-- The exact Chvátal–Gomory rank of an unsatisfiable CNF (of its standard polytope). -/
noncomputable def cnfCGRank {n : Nat} (cnf : CNF n) (h : cnf.Unsatisfiable) : Nat :=
  cgRank (cnfToPolySystem cnf) (emptyIntHull_of_unsat h)

/-- Every Cutting Planes refutation has division depth at least the rank. -/
theorem cnfCGRank_le_cpDivisionDepth {n : Nat} {cnf : CNF n} (h : cnf.Unsatisfiable)
    (π : CPProof cnf) : cnfCGRank cnf h ≤ cpDivisionDepth π :=
  cgRank_le_of_hasCGRefutation _
    ((cpProof_divisionDepth_le_iff_hasCGRefutation cnf _).mp ⟨π, le_refl _⟩)

/-- Some Cutting Planes refutation has division depth exactly equal to the rank. -/
theorem exists_cpProof_depth_eq_cnfCGRank {n : Nat} {cnf : CNF n} (h : cnf.Unsatisfiable) :
    ∃ π : CPProof cnf, cpDivisionDepth π = cnfCGRank cnf h := by
  obtain ⟨π, hπ⟩ := (cpProof_divisionDepth_le_iff_hasCGRefutation cnf _).mpr
    (cgRank_spec (emptyIntHull_of_unsat h))
  exact ⟨π, le_antisymm hπ (cnfCGRank_le_cpDivisionDepth h π)⟩

/-- **Rank = minimum depth.** The rank of an unsatisfiable CNF is a lower bound on the division
depth of every Cutting Planes refutation and is attained by some refutation. -/
theorem cnfCGRank_eq_min_depth {n : Nat} {cnf : CNF n} (h : cnf.Unsatisfiable) :
    (∀ π : CPProof cnf, cnfCGRank cnf h ≤ cpDivisionDepth π) ∧
      ∃ π : CPProof cnf, cpDivisionDepth π = cnfCGRank cnf h :=
  ⟨cnfCGRank_le_cpDivisionDepth h, exists_cpProof_depth_eq_cnfCGRank h⟩

/-- The rank of an unsatisfiable CNF over `n` variables is at most `n`. -/
theorem cnfCGRank_le_numVars {n : Nat} {cnf : CNF n} (h : cnf.Unsatisfiable) :
    cnfCGRank cnf h ≤ n :=
  cgRank_le_dim _

/-- A point of `CGPolytope m` for an unsatisfiable CNF forces `m < cnfCGRank`. -/
theorem lt_cnfCGRank_of_cgPolytope {n : Nat} {cnf : CNF n} (h : cnf.Unsatisfiable)
    {m : Nat} {x : Fin n → ℚ} (hx : CGPolytope m (cnfToPolySystem cnf) x) :
    m < cnfCGRank cnf h :=
  lt_cgRank_of_cgPolytope _ hx

/-! ## Section 3: The `1/q`-Grid Protection Lemma -/

/-- `x` lies on the `1/q` grid of `[0, 1]^n`: each coordinate is `k / q` for some `k ≤ q`. -/
def OnGrid {n : Nat} (q : Nat) (x : Fin n → ℚ) : Prop :=
  ∀ i : Fin n, ∃ k : Nat, k ≤ q ∧ x i = (k : ℚ) / (q : ℚ)

/-- Coordinates where `y` differs from `x`. -/
def changedCoords {n : Nat} (x y : Fin n → ℚ) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (y i ≠ x i))

/-- `y` is obtained from `x` by rounding at most `t` fractional coordinates of `x` to `0` or
`1`, leaving every other coordinate unchanged. -/
def IsRounding {n : Nat} (t : Nat) (x y : Fin n → ℚ) : Prop :=
  (∀ i : Fin n, y i = x i ∨ ((0 < x i ∧ x i < 1) ∧ (y i = 0 ∨ y i = 1))) ∧
    (changedCoords x y).length ≤ t

/-- A grid point lies in the unit cube. -/
theorem onGrid_inUnitCube {n q : Nat} (hq : 0 < q) {x : Fin n → ℚ} (hx : OnGrid q x) :
    InUnitCube x := by
  intro i
  obtain ⟨k, hk, hxi⟩ := hx i
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq
  rw [hxi]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hqpos]
  exact_mod_cast hk

/-- Every point is a rounding of itself (zero coordinates changed). -/
theorem isRounding_self {n : Nat} (t : Nat) (x : Fin n → ℚ) : IsRounding t x x :=
  ⟨fun _ => Or.inl rfl, by simp [changedCoords]⟩

/-- A half-integral point lies on the `1/2` grid. -/
theorem halfIntegral_onGrid_two {n : Nat} {x : Fin n → ℚ} (hx : HalfIntegral x) :
    OnGrid 2 x := by
  intro i
  rcases hx i with h | h | h
  · exact ⟨0, by norm_num, by rw [h]; norm_num⟩
  · exact ⟨1, by norm_num, by rw [h]; norm_num⟩
  · exact ⟨2, le_refl 2, by rw [h]; norm_num⟩

/-- A fractional coordinate of a grid point is at least `1/q` away from both `0` and `1`. -/
private theorem grid_frac_bounds {n q : Nat} (hq : 0 < q) {x : Fin n → ℚ} (hx : OnGrid q x)
    {i : Fin n} (h0 : 0 < x i) (h1 : x i < 1) :
    1 / (q : ℚ) ≤ x i ∧ 1 / (q : ℚ) ≤ 1 - x i := by
  obtain ⟨k, _, hxi⟩ := hx i
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq
  rw [hxi] at h0 h1 ⊢
  have hk0 : 1 ≤ k := by
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk
    simp at h0
  have hkq : k + 1 ≤ q := by
    by_contra hkq
    have hqk : (q : ℚ) ≤ k := by exact_mod_cast (show q ≤ k by omega)
    rw [div_lt_one hqpos] at h1
    linarith
  have hk0q : (1 : ℚ) ≤ k := by exact_mod_cast hk0
  have hkqq : (k : ℚ) + 1 ≤ q := by exact_mod_cast hkq
  constructor
  · rw [div_le_div_iff_of_pos_right hqpos]
    exact hk0q
  · have hrw : 1 - (k : ℚ) / q = ((q : ℚ) - k) / q := by field_simp
    rw [hrw, div_le_div_iff_of_pos_right hqpos]
    linarith

/-- On the `1/q` grid, `q · (c · x)` is an integer. -/
private theorem grid_dot_mul_int {n q : Nat} (hq : 0 < q) {x : Fin n → ℚ} (hx : OnGrid q x)
    (c : Fin n → Int) : ∃ N : Int, (q : ℚ) * dotQ c x = N := by
  choose k _ hxk using hx
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hq)
  refine ⟨∑ i, c i * (k i : Int), ?_⟩
  rw [dotQ_eq_sum, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hxk i]
  push_cast
  field_simp

/-- If `q · s` is an integer, the fractional part of `s` is at most `(q - 1)/q`. -/
private theorem sub_floor_le_of_mul_int {q : Nat} (hq : 0 < q) {s : ℚ} {N : Int}
    (hN : (q : ℚ) * s = N) : s - ⌊s⌋ ≤ ((q : ℚ) - 1) / q := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq
  have hlt : s - ⌊s⌋ < 1 := by
    have hf := Int.fract_lt_one s
    rw [Int.fract] at hf
    exact hf
  have hM : ((N - (q : Int) * ⌊s⌋ : Int) : ℚ) = (q : ℚ) * (s - ⌊s⌋) := by
    push_cast
    rw [← hN]
    ring
  have hMlt : N - (q : Int) * ⌊s⌋ < (q : Int) := by
    have hlt' : ((N - (q : Int) * ⌊s⌋ : Int) : ℚ) < ((q : Int) : ℚ) := by
      rw [hM]
      push_cast
      nlinarith
    exact_mod_cast hlt'
  have hMle : ((N - (q : Int) * ⌊s⌋ : Int) : ℚ) ≤ (q : ℚ) - 1 := by
    have hle : N - (q : Int) * ⌊s⌋ ≤ (q : Int) - 1 := by omega
    have hcast : ((N - (q : Int) * ⌊s⌋ : Int) : ℚ) ≤ (((q : Int) - 1 : Int) : ℚ) :=
      by exact_mod_cast hle
    simpa using hcast
  rw [hM] at hMle
  rw [le_div_iff₀ hqpos]
  linarith [mul_comm (s - ⌊s⌋) (q : ℚ)]

/-- **Grid protection (combinatorial core).** A point on the `1/q` grid is `CG`-protected by
the set of its roundings of at most `q - 1` fractional coordinates. -/
theorem grid_cgProtected {n q : Nat} (hq : 0 < q) {x : Fin n → ℚ} (hx : OnGrid q x) :
    CGProtected (IsRounding (q - 1) x) x := by
  classical
  intro c
  have hcube := onGrid_inUnitCube hq hx
  let F : List (Fin n) :=
    (List.finRange n).filter (fun i => decide (c i ≠ 0 ∧ 0 < x i ∧ x i < 1))
  let T : List (Fin n) := F.take (q - 1)
  let y : Fin n → ℚ := fun i => if i ∈ T then (if 0 < c i then 0 else 1) else x i
  have hF : ∀ i, i ∈ F ↔ (c i ≠ 0 ∧ 0 < x i ∧ x i < 1) := by
    intro i
    simp [F]
  have hTF : ∀ i, i ∈ T → i ∈ F := fun i hi => List.mem_of_mem_take hi
  have hFnd : F.Nodup := (List.nodup_finRange n).filter _
  have hTnd : T.Nodup := hFnd.sublist (List.take_sublist _ _)
  have hTlen : T.length ≤ q - 1 := by
    simp only [T, List.length_take]
    exact min_le_left _ _
  -- `y` is a legal rounding.
  have hround : IsRounding (q - 1) x y := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i ∈ T
      · right
        obtain ⟨_, h0, h1⟩ := (hF i).mp (hTF i hi)
        refine ⟨⟨h0, h1⟩, ?_⟩
        simp only [y, hi, ↓reduceIte]
        split_ifs <;> simp
      · left
        simp [y, hi]
    · have hsub : changedCoords x y ⊆ T := by
        intro i hi
        simp only [changedCoords, List.mem_filter, decide_eq_true_eq] at hi
        by_contra hiT
        exact hi.2 (by simp [y, hiT])
      have hnd : (changedCoords x y).Nodup := (List.nodup_finRange n).filter _
      exact le_trans (hnd.subperm hsub).length_le hTlen
  -- Per-coordinate decrease `d i = c_i x_i - c_i y_i`.
  let d : Fin n → ℚ := fun i => (c i : ℚ) * x i - (c i : ℚ) * y i
  have hd_nonneg : ∀ i, 0 ≤ d i := by
    intro i
    by_cases hi : i ∈ T
    · obtain ⟨_, h0, h1⟩ := (hF i).mp (hTF i hi)
      simp only [d, y, hi, ↓reduceIte]
      by_cases hc : 0 < c i
      · simp only [hc, ↓reduceIte, mul_zero, sub_zero]
        have hcq : (0 : ℚ) < c i := by exact_mod_cast hc
        positivity
      · simp only [hc, ↓reduceIte, mul_one]
        have hcq : (c i : ℚ) ≤ 0 := by exact_mod_cast (Int.not_lt.mp hc)
        nlinarith
    · simp [d, y, hi]
  have hd_ge : ∀ i, i ∈ T → 1 / (q : ℚ) ≤ d i := by
    intro i hi
    obtain ⟨hc0, h0, h1⟩ := (hF i).mp (hTF i hi)
    obtain ⟨hb0, hb1⟩ := grid_frac_bounds hq hx h0 h1
    simp only [d, y, hi, ↓reduceIte]
    by_cases hc : 0 < c i
    · simp only [hc, ↓reduceIte, mul_zero, sub_zero]
      have hc1 : (1 : ℚ) ≤ c i := by exact_mod_cast hc
      nlinarith
    · simp only [hc, ↓reduceIte, mul_one]
      have hcneg : c i ≤ -1 := by omega
      have hc1 : (c i : ℚ) ≤ -1 := by exact_mod_cast hcneg
      nlinarith
  have hdot_y : dotQ c y = dotQ c x - ∑ i, d i := by
    rw [dotQ_eq_sum, dotQ_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [d]
    ring
  have hsum_nonneg : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => hd_nonneg i
  refine ⟨y, hround, ?_⟩
  by_cases hFlen : F.length ≤ q - 1
  · -- All relevant fractional coordinates were rounded: `c · y` is an integer.
    have hTeq : T = F := List.take_of_length_le hFlen
    have hint : ∀ i, ∃ g : Int, (c i : ℚ) * y i = g := by
      intro i
      by_cases hi : i ∈ T
      · simp only [y, hi, ↓reduceIte]
        by_cases hc : 0 < c i
        · exact ⟨0, by simp [hc]⟩
        · exact ⟨c i, by simp [hc]⟩
      · have hnot : ¬ (c i ≠ 0 ∧ 0 < x i ∧ x i < 1) := by
          rw [hTeq] at hi
          exact fun h => hi ((hF i).mpr h)
        simp only [y, hi, ↓reduceIte]
        by_cases hc : c i = 0
        · exact ⟨0, by simp [hc]⟩
        · have hx01 : x i = 0 ∨ x i = 1 := by
            by_cases h0 : 0 < x i
            · right
              have h1 : ¬ x i < 1 := fun h1 => hnot ⟨hc, h0, h1⟩
              exact le_antisymm (hcube i).2 (not_lt.mp h1)
            · left
              exact le_antisymm (not_lt.mp h0) (hcube i).1
          rcases hx01 with h | h
          · exact ⟨0, by simp [h]⟩
          · exact ⟨c i, by simp [h]⟩
    choose g hg using hint
    refine ⟨∑ i, g i, ?_, ?_⟩
    · rw [dotQ_eq_sum, Int.cast_sum]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => hg i)
    · have heq : dotQ c y = ((∑ i, g i : Int) : ℚ) := by
        rw [dotQ_eq_sum, Int.cast_sum]
        exact Finset.sum_congr rfl fun i _ => hg i
      rw [← heq, hdot_y]
      linarith
  · -- Exactly `q - 1` coordinates were rounded, lowering `c · x` past its floor.
    have hTlen_eq : T.length = q - 1 := by
      simp only [T, List.length_take]
      omega
    have hsum_ge : ((q : ℚ) - 1) / q ≤ ∑ i, d i := by
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          (if i ∈ T.toFinset then 1 / (q : ℚ) else 0) ≤ d i := by
        intro i _
        by_cases hi : i ∈ T
        · have hi' : i ∈ T.toFinset := List.mem_toFinset.mpr hi
          simp only [hi', ↓reduceIte]
          exact hd_ge i hi
        · have hi' : i ∉ T.toFinset := fun h => hi (List.mem_toFinset.mp h)
          simp only [hi', ↓reduceIte]
          exact hd_nonneg i
      have hsum := Finset.sum_le_sum hle
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        List.toFinset_card_of_nodup hTnd, hTlen_eq, nsmul_eq_mul] at hsum
      have hq1 : ((q - 1 : Nat) : ℚ) = (q : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hq1] at hsum
      have hrw : ((q : ℚ) - 1) / q = ((q : ℚ) - 1) * (1 / q) := by ring
      rw [hrw]
      exact hsum
    obtain ⟨N, hN⟩ := grid_dot_mul_int hq hx c
    have hfr := sub_floor_le_of_mul_int hq hN
    refine ⟨⌊dotQ c x⌋, ?_, Int.floor_le _⟩
    rw [hdot_y]
    linarith

/-- **`1/q`-grid protection lemma.** If `x` lies on the `1/q` grid and every rounding of at most
`q - 1` fractional coordinates of `x` lies in `CGPolytope r P`, then `x ∈ CGPolytope (r + 1) P`.
For `q = 2` this is the half-integral protection lemma. -/
theorem grid_protection_step {n q r : Nat} (hq : 0 < q) {P : PolySystem n} {x : Fin n → ℚ}
    (hx : OnGrid q x) (hS : ∀ y : Fin n → ℚ, IsRounding (q - 1) x y → CGPolytope r P y) :
    CGPolytope (r + 1) P x :=
  cg_protection_step (onGrid_inUnitCube hq hx) hS (grid_cgProtected hq hx)

/-! ## Section 4: The Grid Prover–Adversary Game -/

/-- Grid version of the Prover–Adversary rank game. The Prover may replace the current point by
a uniform average of points (convex averaging), and an Adversary move on a `1/q`-grid point
requires the Prover to keep winning from every rounding of at most `q - 1` fractional
coordinates. A win of length `m` certifies survival of `m` closure rounds. -/
inductive GridProverWin {n : Nat} (P : PolySystem n) (q : Nat) : (Fin n → ℚ) → Nat → Prop where
  | base {x : Fin n → ℚ} : FracSol P x → GridProverWin P q x 0
  | proverMove {x : Fin n → ℚ} {m : Nat} (Y : List (Fin n → ℚ)) (hY : Y ≠ [])
      (havg : ∀ i : Fin n, ratSum Y (fun y => y i) = (Y.length : ℚ) * x i)
      (hwin : ∀ y ∈ Y, GridProverWin P q y m) :
      GridProverWin P q x m
  | advMove {x : Fin n → ℚ} {m : Nat} (hgrid : OnGrid q x)
      (hround : ∀ y : Fin n → ℚ, IsRounding (q - 1) x y → GridProverWin P q y m) :
      GridProverWin P q x (m + 1)

/-- A grid Prover win of length `m` certifies `x ∈ CGPolytope m P`. -/
theorem gridProverWin_implies_cgPolytope {n q : Nat} (hq : 0 < q) {P : PolySystem n}
    {x : Fin n → ℚ} {m : Nat} (h : GridProverWin P q x m) : CGPolytope m P x := by
  induction h with
  | base hfrac => exact (cgPolytope_zero_iff_fracSol P _).mpr hfrac
  | proverMove Y hY havg _ ih => exact cgPolytope_convex_avg hY havg ih
  | advMove hgrid _ ih => exact grid_protection_step hq hgrid ih

/-- A grid Prover win of length `m` forces `m < cgRank P h`. -/
theorem lt_cgRank_of_gridProverWin {n q : Nat} (hq : 0 < q) {P : PolySystem n}
    (h : EmptyIntHull P) {x : Fin n → ℚ} {m : Nat} (hw : GridProverWin P q x m) :
    m < cgRank P h :=
  lt_cgRank_of_cgPolytope h (gridProverWin_implies_cgPolytope hq hw)

/-- A rounding of at most one coordinate of a half-integral point is either the point itself or
a flip of one `1/2` coordinate to `0` or `1`. -/
theorem isRounding_one_of_halfIntegral {n : Nat} {x y : Fin n → ℚ} (hx : HalfIntegral x)
    (hy : IsRounding 1 x y) :
    y = x ∨ ∃ i : Fin n, x i = (1 : ℚ) / 2 ∧
      (y = updatePoint x i 0 ∨ y = updatePoint x i 1) := by
  classical
  obtain ⟨hcoord, hlen⟩ := hy
  have hmem : ∀ j, y j ≠ x j → j ∈ changedCoords x y := by
    intro j hj
    simp [changedCoords, hj]
  rcases hL : changedCoords x y with _ | ⟨i, _ | ⟨j, l⟩⟩
  · left
    funext j
    by_contra hj
    have := hmem j hj
    rw [hL] at this
    cases this
  · right
    have hothers : ∀ j, j ≠ i → y j = x j := by
      intro j hji
      by_contra hj
      have := hmem j hj
      rw [hL] at this
      exact hji (List.mem_singleton.mp this)
    have hi_changed : y i ≠ x i := by
      have : i ∈ changedCoords x y := by rw [hL]; exact List.mem_singleton_self i
      simp only [changedCoords, List.mem_filter, decide_eq_true_eq] at this
      exact this.2
    rcases hcoord i with h | ⟨⟨h0, h1⟩, hyi⟩
    · exact absurd h hi_changed
    · have hhalf : x i = (1 : ℚ) / 2 := by
        rcases hx i with h' | h' | h'
        · rw [h'] at h0; exact absurd h0 (lt_irrefl 0)
        · exact h'
        · rw [h'] at h1; exact absurd h1 (lt_irrefl 1)
      refine ⟨i, hhalf, ?_⟩
      rcases hyi with hyi | hyi
      · left
        funext j
        by_cases hji : j = i
        · subst hji; rw [updatePoint_self, hyi]
        · rw [updatePoint_ne x hji, hothers j hji]
      · right
        funext j
        by_cases hji : j = i
        · subst hji; rw [updatePoint_self, hyi]
        · rw [updatePoint_ne x hji, hothers j hji]
  · rw [hL] at hlen
    simp at hlen

/-- For `q = 2` the grid game contains the half-integral game `ProverWin`: every half-integral
Prover win is a grid Prover win of the same length. -/
theorem proverWin_implies_gridProverWin_two {n : Nat} {P : PolySystem n} {x : Fin n → ℚ}
    {m : Nat} (h : ProverWin P x m) : GridProverWin P 2 x m := by
  induction h with
  | base hfrac => exact .base hfrac
  | proverMove Y hY havg _ ih => exact .proverMove Y hY havg ih
  | advMove hx_half _ _ _ ih_stay ih_step0 ih_step1 =>
      refine .advMove (halfIntegral_onGrid_two hx_half) fun y hy => ?_
      rcases isRounding_one_of_halfIntegral hx_half hy with rfl | ⟨i, hi, rfl | rfl⟩
      · exact ih_stay
      · exact ih_step0 i hi
      · exact ih_step1 i hi

end PNP.BGHMPChvatalGomoryProtectionCore

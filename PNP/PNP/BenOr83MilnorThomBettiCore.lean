/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import PNP.BenOr83AlgebraicCompTreeCore

/-!
# Milnor–Thom Connected-Component Bounds and Hyperplane Arrangements (Ben-Or 1983)

This module establishes the geometric and semi-algebraic connected-component bounds underlying
Michael Ben-Or, *Lower bounds for algebraic computation trees*, *Proceedings of the Fifteenth
Annual ACM Symposium on Theory of Computing (STOC '83)*, pp. 80–86 (1983),
`doi:10.1145/800061.808735`.

## Main contents

1. **Unconditional 1D Polynomial Root & Sign-Cell Component Bound (`componentBound_signCell1D`):**
   - Uses `Polynomial.card_roots'` and the Intermediate Value Theorem to prove with zero
     additional hypotheses that a 1D semi-algebraic sign cell defined by `m` real univariate
     polynomials of degree `≤ d` has at most `m * d + 1` path-connected components.
2. **Unconditional Affine Convexity & Linear Decision Tree Bound (`d = 1`):**
   - Proves that every multivariate polynomial of `totalDegree ≤ 1` evaluates affinely on `ℝ^n`,
     so every degree-`≤ 1` sign cell is convex and hence has at most `1` path-connected component.
   - Yields the unconditional linear algebraic decision tree bound
     `ComponentBound T.acceptSet (3 ^ T.depth)` (and `2 ^ T.depth` for binary linear decision
     trees), establishing `h ≥ log₃(#β₀(W))` with zero topological assumptions.
3. **Unconditional Zaslavsky / Buck Linear Hyperplane Arrangement Theorem
   (`componentBound_hyperplaneArrangement`):**
   - Proves by explicit coordinate-elimination induction on `(m, d)` that `m` affine hyperplanes
     in `ℝ^d` partition their complement into at most `∑_{i=0}^d C(m, i) ≤ 2^m` path-connected
     open chambers.
4. **Unconditional Strict-Inequality Doubling & Ben-Or's `3^{n + 2h}` / `3^{n + 3h}` Counting
   Chain (`MilnorThomRealBound`):**
   - Proves unconditionally that any semi-algebraic sign cell `{f_i = 0, g_j > 0}` in `ℝ^N` is
     the coordinate projection of the pure real algebraic variety
     `{f_i(x) = 0, t_j^2 * g_j(x) - 1 = 0}` in `ℝ^{N + r}` (`region_eq_proj_doublingVariety`).
   - Packages the general multivariable Oleinik–Petrovskii–Thom–Milnor bound
     `#β₀({f_i = 0, g_j > 0}) ≤ d * (2 * d - 1) ^ (N + r - 1)` as `MilnorThomRealBound d`,
     instantiates `milnorThomRealBound_one : MilnorThomRealBound 1` unconditionally, and proves
     the full Ben-Or reduction chain yielding `ComponentBound T.acceptSet (3 ^ (n + 2 * h))` for
     division-free `ACT`s and `ComponentBound T.acceptSet (3 ^ (n + 3 * h))` for general
     well-defined `ACT`s (and identically for `T.acceptSetᶜ`).

## Scope note on `MilnorThomRealBound` for `d ≥ 2`

Proving the multivariable Oleinik–Petrovskii–Thom–Milnor Betti-number bound for arbitrary
degree-`d ≥ 2` real algebraic sets in `ℝ^N` relies on smooth Morse theory / algebraic-topology
machinery not currently present in Mathlib. Accordingly, `MilnorThomRealBound d` is kept as an
explicit Prop-valued interface parameter for `d ≥ 2`, while `d = 1` (linear hyperplane arrangements
and linear decision trees), the 1D degree-`d` bound, and every step of Ben-Or's algebraic
reduction (quadratic slack-variable lifting, cleared-denominator division encoding,
strict-inequality doubling, projection, and the `3^h · 3^{n + h} = 3^{n + 2h}` counting chain)
are proved unconditionally.
-/

set_option linter.unusedSectionVars false

namespace PNP.BenOr83MilnorThomBettiCore

open PNP.BenOr83AlgebraicCompTreeCore

/-! ## Section 1: Unconditional 1D Real Polynomial Root and Sign-Cell Bounds -/

section UnivariateBounds

/-- The real solution set `{x ∈ ℝ | ∀ p ∈ eqs, p(x) = 0 ∧ ∀ q ∈ pos, q(x) > 0}` of a 1D
polynomial sign cell. -/
def signCell1DRegion (eqs pos : List (Polynomial ℝ)) : Set ℝ :=
  {x | (∀ p ∈ eqs, p.eval x = 0) ∧ (∀ q ∈ pos, 0 < q.eval x)}

/-- A nonzero univariate real polynomial `p` vanishes on at most `p.natDegree` points of any
finite subset `S : Finset ℝ`. -/
theorem root_finset_card_le {p : Polynomial ℝ} (hp : p ≠ 0) {S : Finset ℝ}
    (hS : ∀ x ∈ S, p.eval x = 0) : S.card ≤ p.natDegree := by
  have hsub : S ⊆ p.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hS x hx))
  calc
    S.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- Finite union of all real roots of a list of univariate real polynomials. -/
noncomputable def listRoots (ps : List (Polynomial ℝ)) : Finset ℝ :=
  ps.foldr (fun q acc => q.roots.toFinset ∪ acc) ∅

/-- Every root of any nonzero polynomial `q ∈ ps` belongs to `listRoots ps`. -/
theorem mem_listRoots_of_eval_eq_zero {ps : List (Polynomial ℝ)} {q : Polynomial ℝ}
    (hq : q ∈ ps) (hq0 : q ≠ 0) {x : ℝ} (hx : q.eval x = 0) : x ∈ listRoots ps := by
  induction ps with
  | nil => simp at hq
  | cons p rest ih =>
    simp only [listRoots, List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hq with rfl | hmem
    · left
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr hx)
    · right
      exact ih hmem

/-- Cardinality bound on `listRoots`: if every polynomial in `ps` has `natDegree ≤ d`, then
`(listRoots ps).card ≤ ps.length * d`. -/
theorem card_listRoots_le {ps : List (Polynomial ℝ)} {d : ℕ}
    (hdeg : ∀ q ∈ ps, q.natDegree ≤ d) : (listRoots ps).card ≤ ps.length * d := by
  induction ps with
  | nil => simp [listRoots]
  | cons p rest ih =>
    simp only [listRoots, List.foldr_cons, List.length_cons]
    have hp : p.roots.toFinset.card ≤ d :=
      le_trans (Multiset.toFinset_card_le p.roots)
        (le_trans (Polynomial.card_roots' p) (hdeg p List.mem_cons_self))
    have hrest : (listRoots rest).card ≤ rest.length * d :=
      ih fun q hq => hdeg q (List.mem_cons_of_mem _ hq)
    calc
      (p.roots.toFinset ∪ listRoots rest).card
          ≤ p.roots.toFinset.card + (listRoots rest).card := Finset.card_union_le _ _
      _ ≤ d + rest.length * d := Nat.add_le_add hp hrest
      _ = (rest.length + 1) * d := by ring

/-- **Unconditional 1D Semi-Algebraic Connected-Component Bound:** a 1D sign cell defined by
`m = eqs.length + pos.length` real polynomials of degree `≤ d` has at most `m * d + 1`
path-connected components. -/
theorem componentBound_signCell1D (eqs pos : List (Polynomial ℝ)) (d : ℕ)
    (heqDeg : ∀ p ∈ eqs, p.natDegree ≤ d) (hposDeg : ∀ q ∈ pos, q.natDegree ≤ d) :
    ComponentBound (signCell1DRegion eqs pos) ((eqs.length + pos.length) * d + 1) := by
  classical
  intro S ⟨hmem, hsep⟩
  by_cases hEqNz : ∃ p ∈ eqs, p ≠ 0
  · obtain ⟨p, hpMem, hpNz⟩ := hEqNz
    have hcard : S.card ≤ p.natDegree :=
      root_finset_card_le hpNz fun x hx => (hmem x hx).1 p hpMem
    have hpDeg : p.natDegree ≤ d := heqDeg p hpMem
    have hlen : 1 ≤ eqs.length := List.length_pos_of_mem hpMem
    have hdle : d ≤ (eqs.length + pos.length) * d :=
      Nat.le_mul_of_pos_left d (by omega)
    omega
  · push Not at hEqNz
    by_cases hPosZ : ∃ q ∈ pos, q = 0
    · obtain ⟨q, hqMem, hqZ⟩ := hPosZ
      have hSempty : S = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hpos := (hmem x hx).2 q hqMem
        rw [hqZ, Polynomial.eval_zero] at hpos
        exact lt_irrefl 0 hpos
      simp [hSempty]
    · push Not at hPosZ
      by_cases hScard : S.card ≤ 1
      · omega
      · let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
        have heMem : ∀ i : Fin S.card, e i ∈ S := fun i =>
          Finset.orderEmbOfFin_mem S rfl i
        have hrootBetween : ∀ i : Fin (S.card - 1),
            ∃ r ∈ listRoots pos,
              e ⟨i.val, by omega⟩ < r ∧ r < e ⟨i.val + 1, by omega⟩ := by
          intro i
          set a : ℝ := e ⟨i.val, by omega⟩
          set b : ℝ := e ⟨i.val + 1, by omega⟩
          have hab : a < b := e.strictMono (show (⟨i.val, by omega⟩ : Fin S.card) <
            ⟨i.val + 1, by omega⟩ from Nat.lt_succ_self i.val)
          by_contra hno
          push Not at hno
          have hIccSub : Set.Icc a b ⊆ signCell1DRegion eqs pos := by
            intro t ⟨hat, htb⟩
            refine ⟨fun p hp => ?_, fun q hq => ?_⟩
            · rw [hEqNz p hp, Polynomial.eval_zero]
            · have haPos : 0 < q.eval a := (hmem a (heMem _)).2 q hq
              have hbPos : 0 < q.eval b := (hmem b (heMem _)).2 q hq
              by_contra hle
              have hqt : q.eval t ≤ 0 := not_lt.mp hle
              have h0mem : (0 : ℝ) ∈ Set.Icc (q.eval t) (q.eval a) := ⟨hqt, le_of_lt haPos⟩
              obtain ⟨r, ⟨har, hrt⟩, hqr⟩ :=
                intermediate_value_Icc' hat q.continuous.continuousOn h0mem
              have hra : a < r := by
                rcases eq_or_lt_of_le har with rfl | hlt
                · linarith
                · exact hlt
              have hrb : r < b := by
                have hrle : r ≤ b := le_trans hrt htb
                rcases eq_or_lt_of_le hrle with rfl | hlt
                · linarith
                · exact hlt
              have hrMem : r ∈ listRoots pos :=
                mem_listRoots_of_eval_eq_zero hq (hPosZ q hq) hqr
              exact not_lt.mpr (hno r hrMem hra) hrb
          have hjoinIcc : JoinedIn (Set.Icc a b) a b :=
            (convex_Icc a b).isPathConnected ⟨a, Set.left_mem_Icc.mpr (le_of_lt hab)⟩
              |>.joinedIn a (Set.left_mem_Icc.mpr (le_of_lt hab))
                b (Set.right_mem_Icc.mpr (le_of_lt hab))
          exact hsep a (heMem _) b (heMem _) (ne_of_lt hab) (hjoinIcc.mono hIccSub)
        choose f hfMem hflt hfgt using hrootBetween
        have hfinj : Function.Injective f := by
          intro i j hEq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hij | hji
          · have hstep : e ⟨i.val + 1, by omega⟩ ≤ e ⟨j.val, by omega⟩ :=
              e.monotone (show (⟨i.val + 1, by omega⟩ : Fin S.card) ≤ ⟨j.val, by omega⟩ from hij)
            have : f i < f j := lt_trans (lt_of_lt_of_le (hfgt i) hstep) (hflt j)
            rw [hEq] at this
            exact lt_irrefl _ this
          · have hstep : e ⟨j.val + 1, by omega⟩ ≤ e ⟨i.val, by omega⟩ :=
              e.monotone (show (⟨j.val + 1, by omega⟩ : Fin S.card) ≤ ⟨i.val, by omega⟩ from hji)
            have : f j < f i := lt_trans (lt_of_lt_of_le (hfgt j) hstep) (hflt i)
            rw [hEq] at this
            exact lt_irrefl _ this
        have hcardLe : S.card - 1 ≤ (listRoots pos).card := by
          have hsub : Finset.univ.image f ⊆ listRoots pos := by
            intro r hr
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
            exact hfMem i
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at h1
          exact h1
        have hrootsLe : (listRoots pos).card ≤ pos.length * d := card_listRoots_le hposDeg
        have hposLe : pos.length * d ≤ (eqs.length + pos.length) * d :=
          Nat.mul_le_mul_right d (Nat.le_add_left _ _)
        omega

end UnivariateBounds

/-! ## Section 2: Unconditional Affine Convexity and Linear Decision Tree Bounds (`d = 1`) -/

section LinearConvexity

/-- Helper: if a monomial `s : Fin n →₀ ℕ` has total degree `≤ 1`, then evaluating it at an
affine combination `a • x + b • y` (`a + b = 1`) is affine. -/
private theorem monomial_eval_affine_of_sum_le_one {n : ℕ} (s : Fin n →₀ ℕ)
    (hs : s.sum (fun _ e => e) ≤ 1) (x y : Fin n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    (∏ i ∈ s.support, (a • x + b • y) i ^ s i) =
      a * (∏ i ∈ s.support, x i ^ s i) + b * (∏ i ∈ s.support, y i ^ s i) := by
  by_cases h0 : s = 0
  · subst h0
    simp [hab]
  · have hne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr h0
    obtain ⟨k, hk⟩ := hne
    have hsk_pos : 1 ≤ s k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
    have hsum_eq : ∑ i ∈ s.support, s i ≤ 1 := hs
    have hsupp_eq : s.support = {k} := by
      ext j
      simp only [Finset.mem_singleton]
      constructor
      · intro hj
        by_contra hjk
        have hsj_pos : 1 ≤ s j :=
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
        have h2 : s k + s j ≤ ∑ i ∈ s.support, s i := by
          have hpair : ({k, j} : Finset (Fin n)) ⊆ s.support := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption
          have hle : ∑ i ∈ ({k, j} : Finset (Fin n)), s i ≤ ∑ i ∈ s.support, s i :=
            Finset.sum_le_sum_of_subset hpair
          rw [Finset.sum_pair (Ne.symm hjk)] at hle
          exact hle
        omega
      · rintro rfl
        exact hk
    have hsk_eq : s k = 1 := by
      rw [hsupp_eq, Finset.sum_singleton] at hsum_eq
      omega
    rw [hsupp_eq, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton, hsk_eq]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Every multivariate real polynomial of `totalDegree ≤ 1` evaluates affinely on `ℝ^n`. -/
theorem eval_affine_of_totalDegree_le_one {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ 1) (x y : Fin n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    MvPolynomial.eval (a • x + b • y) p =
      a * MvPolynomial.eval x p + b * MvPolynomial.eval y p := by
  simp only [MvPolynomial.eval_eq']
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hsle : s.sum (fun _ e => e) ≤ 1 :=
    le_trans (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hs) hp
  have hprod : (∏ i : Fin n, (a • x + b • y) i ^ s i) =
      a * (∏ i : Fin n, x i ^ s i) + b * (∏ i : Fin n, y i ^ s i) := by
    have h1 : ∀ z : Fin n → ℝ, (∏ i : Fin n, z i ^ s i) = ∏ i ∈ s.support, z i ^ s i := by
      intro z
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      have : s i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [this]
    rw [h1 (a • x + b • y), h1 x, h1 y]
    exact monomial_eval_affine_of_sum_le_one s hsle x y hab
  rw [hprod]
  ring

/-- Every degree-`≤ 1` real semi-algebraic sign cell is convex in `ℝ^n`. -/
theorem convex_region_of_maxDegree_le_one {n : ℕ} (c : SignCell ℝ n) (hc : c.maxDegree ≤ 1) :
    Convex ℝ c.region := by
  rw [SignCell.maxDegree_le_iff] at hc
  intro x hx y hy a b ha hb hab
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · rw [eval_affine_of_totalDegree_le_one p (hc.1 p hp) x y hab, hx.1 p hp, hy.1 p hp]
    ring
  · rw [eval_affine_of_totalDegree_le_one q (hc.2 q hq) x y hab]
    have hqx : 0 < MvPolynomial.eval x q := hx.2 q hq
    have hqy : 0 < MvPolynomial.eval y q := hy.2 q hq
    rcases eq_or_lt_of_le ha with rfl | haPos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith
    · nlinarith

/-- **Unconditional Linear Sign-Cell Component Bound (`d = 1`):** any degree-`≤ 1` sign cell in
`ℝ^n` has at most `1` path-connected component. -/
theorem componentBound_signCell_linear {n : ℕ} (c : SignCell ℝ n) (hc : c.maxDegree ≤ 1) :
    ComponentBound c.region 1 :=
  componentBound_of_convex (convex_region_of_maxDegree_le_one c hc)

/-- **Unconditional Linear Algebraic Decision Tree Component Bound:** a linear `ADT` of depth `h`
accepts a set with at most `3 ^ h` path-connected components. -/
theorem linearADT_componentBound {n : ℕ} (T : ADT ℝ n) (hlin : T.IsLinear) :
    ComponentBound T.acceptSet (3 ^ T.depth) := by
  have h1 : ComponentBound T.acceptSet (3 ^ T.depth * 1) := by
    apply T.componentBound_acceptSet
    intro c hc
    simp only [ADT.yesCells, List.mem_map, List.mem_filter] at hc
    obtain ⟨cb, ⟨hcb, _⟩, rfl⟩ := hc
    have hdeg := (T.leafCells_bounds cb hcb).2
    exact componentBound_signCell_linear cb.1 (le_trans hdeg hlin)
  simpa using h1

/-- **Unconditional Linear `ADT` Complement Component Bound:** a linear `ADT` of depth `h` also
rejects a set `T.acceptSetᶜ` with at most `3 ^ h` path-connected components. -/
theorem linearADT_compl_componentBound {n : ℕ} (T : ADT ℝ n) (hlin : T.IsLinear) :
    ComponentBound T.acceptSetᶜ (3 ^ T.depth) := by
  rw [← T.acceptSet_negate, ← T.depth_negate]
  apply linearADT_componentBound T.negate
  unfold ADT.IsLinear at hlin ⊢
  rwa [T.maxDegree_negate]

/-- Every binary linear sign cell (`≤ 0` and `> 0` affine constraints) is convex in `ℝ^n`. -/
theorem convex_binRegion_of_linear {n : ℕ} (c : BinSignCell ℝ n)
    (hnp : ∀ p ∈ c.nonpos, p.totalDegree ≤ 1) (hpos : ∀ q ∈ c.pos, q.totalDegree ≤ 1) :
    Convex ℝ c.region := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · rw [eval_affine_of_totalDegree_le_one p (hnp p hp) x y hab]
    have hpx := hx.1 p hp
    have hpy := hy.1 p hp
    nlinarith
  · rw [eval_affine_of_totalDegree_le_one q (hpos q hq) x y hab]
    have hqx := hx.2 q hq
    have hqy := hy.2 q hq
    rcases eq_or_lt_of_le ha with rfl | haPos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith
    · nlinarith

/-- **Unconditional Binary Linear Decision Tree Component Bound:** a binary linear `BinADT` of
depth `h` accepts a set with at most `2 ^ h` path-connected components. -/
theorem linearBinADT_componentBound {n : ℕ} (T : BinADT ℝ n) (hlin : T.toADT.IsLinear) :
    ComponentBound T.acceptSet (2 ^ T.depth) := by
  have hleafSpec : ∀ (x : Fin n → ℝ),
      (∃ cb ∈ T.leafCells, x ∈ cb.1.region ∧ cb.2 = T.eval x) ∧
      (∀ cb ∈ T.leafCells, x ∈ cb.1.region → T.eval x = cb.2) := by
    clear hlin
    induction T with
    | leaf ans =>
      intro x
      refine ⟨⟨(⟨[], []⟩, ans), by simp [BinADT.leafCells], by simp [BinSignCell.region], rfl⟩,
        ?_⟩
      intro cb hcb _
      simp only [BinADT.leafCells, List.mem_singleton] at hcb
      subst hcb
      rfl
    | branch p le gt ih1 ih2 =>
      intro x
      constructor
      · simp only [BinADT.eval]
        split_ifs with hle
        · obtain ⟨cb, hcb, hx, hv⟩ := (ih1 x).1
          refine ⟨(⟨p :: cb.1.nonpos, cb.1.pos⟩, cb.2),
            List.mem_append_left _ (List.mem_map.mpr ⟨cb, hcb, rfl⟩), ?_, hv⟩
          refine ⟨fun q hq => ?_, hx.2⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hle
          · exact hx.1 q hq'
        · have hgt : 0 < MvPolynomial.eval x p := lt_of_not_ge hle
          obtain ⟨cb, hcb, hx, hv⟩ := (ih2 x).1
          refine ⟨(⟨cb.1.nonpos, p :: cb.1.pos⟩, cb.2),
            List.mem_append_right _ (List.mem_map.mpr ⟨cb, hcb, rfl⟩), ?_, hv⟩
          refine ⟨hx.1, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hgt
          · exact hx.2 q hq'
      · intro cb hcb hx
        simp only [BinADT.leafCells, List.mem_append, List.mem_map] at hcb
        rcases hcb with ⟨⟨c, b⟩, hmem, rfl⟩ | ⟨⟨c, b⟩, hmem, rfl⟩
        · have hle : MvPolynomial.eval x p ≤ 0 := hx.1 p List.mem_cons_self
          have hxc : x ∈ c.region := ⟨fun q hq => hx.1 q (List.mem_cons_of_mem _ hq), hx.2⟩
          simp [BinADT.eval, hle, (ih1 x).2 (c, b) hmem hxc]
        · have hgt : 0 < MvPolynomial.eval x p := hx.2 p List.mem_cons_self
          have hle : ¬ MvPolynomial.eval x p ≤ 0 := not_le.mpr hgt
          have hxc : x ∈ c.region := ⟨hx.1, fun q hq => hx.2 q (List.mem_cons_of_mem _ hq)⟩
          simp [BinADT.eval, hle, (ih2 x).2 (c, b) hmem hxc]
  have hleafDeg : ∀ cb ∈ T.leafCells,
      (∀ p ∈ cb.1.nonpos, p.totalDegree ≤ 1) ∧ (∀ q ∈ cb.1.pos, q.totalDegree ≤ 1) := by
    clear hleafSpec
    induction T with
    | leaf ans =>
      intro cb hcb
      simp only [BinADT.leafCells, List.mem_singleton] at hcb
      subst hcb
      simp
    | branch p le gt ih1 ih2 =>
      unfold ADT.IsLinear at hlin
      simp only [BinADT.toADT, ADT.maxDegree, max_le_iff] at hlin
      have hpDeg : p.totalDegree ≤ 1 := hlin.1
      have hleLin : le.toADT.IsLinear := hlin.2.1
      have hgtLin : gt.toADT.IsLinear := hlin.2.2.2
      intro cb hcb
      simp only [BinADT.leafCells, List.mem_append, List.mem_map] at hcb
      rcases hcb with ⟨⟨c, b⟩, hmem, rfl⟩ | ⟨⟨c, b⟩, hmem, rfl⟩
      · obtain ⟨hnp, hpos⟩ := ih1 hleLin _ hmem
        refine ⟨fun q hq => ?_, hpos⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hpDeg
        · exact hnp q hq'
      · obtain ⟨hnp, hpos⟩ := ih2 hgtLin _ hmem
        refine ⟨hnp, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hpDeg
        · exact hpos q hq'
  let yesCells := (T.leafCells.filter fun cb => cb.2).map fun cb => cb.1.region
  have hcov : T.acceptSet ⊆ ⋃ R ∈ yesCells, R := by
    intro x hx
    obtain ⟨cb, hcb, hxR, hv⟩ := (hleafSpec x).1
    exact Set.mem_iUnion₂.mpr ⟨cb.1.region,
      List.mem_map.mpr ⟨cb, List.mem_filter.mpr ⟨hcb, by rw [hv, hx]⟩, rfl⟩, hxR⟩
  have hsub : ∀ R ∈ yesCells, R ⊆ T.acceptSet := by
    intro R hR x hx
    obtain ⟨cb, hcbF, rfl⟩ := List.mem_map.mp hR
    obtain ⟨hcb, htrue⟩ := List.mem_filter.mp hcbF
    show T.eval x = true
    rw [(hleafSpec x).2 cb hcb hx, htrue]
  have hB : ∀ R ∈ yesCells, ComponentBound R 1 := by
    intro R hR
    obtain ⟨cb, hcbF, rfl⟩ := List.mem_map.mp hR
    obtain ⟨hcb, _⟩ := List.mem_filter.mp hcbF
    obtain ⟨hnp, hpos⟩ := hleafDeg cb hcb
    exact componentBound_of_convex (convex_binRegion_of_linear cb.1 hnp hpos)
  have hbound := componentBound_list_iUnion hcov hsub hB
  have hlen : yesCells.length ≤ 2 ^ T.depth := by
    calc
      yesCells.length = (T.leafCells.filter fun cb => cb.2).length := List.length_map _
      _ ≤ T.leafCells.length := List.length_filter_le _ _
      _ ≤ 2 ^ T.depth := T.leafCells_length_le
  exact componentBound_mono_bound (by simpa using hlen) hbound

end LinearConvexity

/-! ## Section 3: Unconditional Zaslavsky / Buck Linear Hyperplane Arrangement Theorem -/

section HyperplaneArrangements

/-- An affine linear functional `x ↦ const + ∑ i, coeff i * x i` on `ℝ^d`. -/
structure AffineForm (d : ℕ) where
  -- Linear coefficients.
  coeff : Fin d → ℝ
  -- Constant offset.
  const : ℝ

/-- Evaluate an affine linear functional on `x : Fin d → ℝ`. -/
def AffineForm.eval {d : ℕ} (L : AffineForm d) (x : Fin d → ℝ) : ℝ :=
  L.const + ∑ i : Fin d, L.coeff i * x i

/-- `AffineForm.eval` preserves affine combinations `a • x + b • y` with `a + b = 1`. -/
theorem AffineForm.eval_affine {d : ℕ} (L : AffineForm d) (x y : Fin d → ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    L.eval (a • x + b • y) = a * L.eval x + b * L.eval y := by
  simp only [AffineForm.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum :
      (∑ i : Fin d, L.coeff i * (a * x i + b * y i)) =
        a * (∑ i : Fin d, L.coeff i * x i) + b * (∑ i : Fin d, L.coeff i * y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  have hconst : L.const = a * L.const + b * L.const := by
    calc
      L.const = (a + b) * L.const := by rw [hab, one_mul]
      _ = a * L.const + b * L.const := by ring
  linarith

/-- The Buck / Zaslavsky hyperplane-arrangement region count `∑_{i=0}^d C(m, i)`. -/
def arrCount (m d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (d + 1), Nat.choose m i

/-- Zero hyperplanes leave `1` region in any dimension `d`. -/
theorem arrCount_zero_left (d : ℕ) : arrCount 0 d = 1 := by
  unfold arrCount
  rw [Finset.sum_range_succ']
  simp

/-- Any number `m` of hyperplanes leave at most `1` region in dimension `0`. -/
theorem arrCount_zero_right (m : ℕ) : arrCount m 0 = 1 := by
  simp [arrCount]

/-- Pascal recurrence for the hyperplane-arrangement bound:
`arrCount (m + 1) (d + 1) = arrCount m (d + 1) + arrCount m d`. -/
theorem arrCount_succ_succ (m d : ℕ) :
    arrCount (m + 1) (d + 1) = arrCount m (d + 1) + arrCount m d := by
  unfold arrCount
  rw [Finset.sum_range_succ' (f := fun i => Nat.choose (m + 1) i)]
  rw [Finset.sum_range_succ' (f := fun i => Nat.choose m i)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Finset.sum_add_distrib,
    Nat.succ_eq_add_one]
  omega

/-- The hyperplane-arrangement count is bounded above by `2 ^ m`. -/
theorem arrCount_le_two_pow (m d : ℕ) : arrCount m d ≤ 2 ^ m := by
  unfold arrCount
  rw [← Nat.sum_range_choose m]
  by_cases h : d + 1 ≤ m + 1
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono h)
  · have hle : m + 1 ≤ d + 1 := by omega
    have heq : ∑ i ∈ Finset.range (d + 1), Nat.choose m i =
        ∑ i ∈ Finset.range (m + 1), Nat.choose m i := by
      symm
      apply Finset.sum_subset (Finset.range_mono hle)
      intro i _ hi
      have hgt : m < i := by
        simp only [Finset.mem_range] at hi
        omega
      exact Nat.choose_eq_zero_of_lt hgt
    rw [heq]

/-- The complement `ℝ^d \ ⋃_j {L_j(x) = 0}` of an arrangement of `m` affine hyperplanes. -/
def arrangementComplement {d m : ℕ} (H : Fin m → AffineForm d) : Set (Fin d → ℝ) :=
  {x | ∀ j : Fin m, (H j).eval x ≠ 0}

/-- The open sign chamber of an arrangement `H` indexed by a sign vector `σ : Fin m → Bool`
(`true` = strictly positive, `false` = strictly negative). -/
def signChamber {d m : ℕ} (H : Fin m → AffineForm d) (σ : Fin m → Bool) : Set (Fin d → ℝ) :=
  {x | ∀ j : Fin m, if σ j then 0 < (H j).eval x else (H j).eval x < 0}

/-- Every open sign chamber of an affine hyperplane arrangement is convex in `ℝ^d`. -/
theorem convex_signChamber {d m : ℕ} (H : Fin m → AffineForm d) (σ : Fin m → Bool) :
    Convex ℝ (signChamber H σ) := by
  intro x hx y hy a b ha hb hab j
  have hev := (H j).eval_affine x y hab
  have hxj := hx j
  have hyj := hy j
  cases hσ : σ j
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxj hyj ⊢
    rw [hev]
    rcases eq_or_lt_of_le ha with rfl | haPos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith
    · nlinarith
  · simp only [hσ, ↓reduceIte] at hxj hyj ⊢
    rw [hev]
    rcases eq_or_lt_of_le ha with rfl | haPos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith
    · nlinarith

/-- Explicit affine embedding `ℝ^d → {x ∈ ℝ^{d+1} | L(x) = 0}` solving `L(x) = 0` for the
pivot coordinate `k` with `L.coeff k ≠ 0`. -/
noncomputable def embedHyperplane {d : ℕ} (L : AffineForm (d + 1)) (k : Fin (d + 1))
    (u : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  k.insertNth (-(L.const + ∑ i : Fin d, L.coeff (k.succAbove i) * u i) / L.coeff k) u

/-- `embedHyperplane` lands inside `{x | L.eval x = 0}`. -/
theorem eval_embedHyperplane {d : ℕ} (L : AffineForm (d + 1)) (k : Fin (d + 1))
    (hk : L.coeff k ≠ 0) (u : Fin d → ℝ) :
    L.eval (embedHyperplane L k u) = 0 := by
  unfold AffineForm.eval embedHyperplane
  rw [Fin.sum_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hmul : L.coeff k * (-(L.const + ∑ i : Fin d, L.coeff (k.succAbove i) * u i) / L.coeff k) =
      -(L.const + ∑ i : Fin d, L.coeff (k.succAbove i) * u i) :=
    mul_div_cancel₀ _ hk
  linarith

/-- Every point `x` on the hyperplane `{L.eval x = 0}` is the image of `u = x ∘ k.succAbove`
under `embedHyperplane L k`. -/
theorem embedHyperplane_surj {d : ℕ} (L : AffineForm (d + 1)) (k : Fin (d + 1))
    (hk : L.coeff k ≠ 0) {x : Fin (d + 1) → ℝ} (hx : L.eval x = 0) :
    embedHyperplane L k (fun i => x (k.succAbove i)) = x := by
  unfold AffineForm.eval at hx
  rw [Fin.sum_univ_succAbove _ k] at hx
  have hxk : x k = -(L.const + ∑ i : Fin d, L.coeff (k.succAbove i) * x (k.succAbove i)) /
      L.coeff k := by
    apply eq_div_of_mul_eq hk
    linarith
  ext j
  refine Fin.succAboveCases k ?_ ?_ j
  · simp [embedHyperplane, hxk]
  · intro i
    simp [embedHyperplane]

/-- Pullback of an affine functional `M` on `ℝ^{d+1}` along the hyperplane embedding `L = 0`. -/
noncomputable def restrictAffineForm {d : ℕ} (L : AffineForm (d + 1)) (k : Fin (d + 1))
    (M : AffineForm (d + 1)) : AffineForm d where
  coeff := fun i => M.coeff (k.succAbove i) - (M.coeff k / L.coeff k) * L.coeff (k.succAbove i)
  const := M.const - (M.coeff k / L.coeff k) * L.const

/-- Evaluating `restrictAffineForm L k M` at `u : Fin d → ℝ` equals evaluating `M` at
`embedHyperplane L k u`. -/
theorem eval_restrictAffineForm {d : ℕ} (L : AffineForm (d + 1)) (k : Fin (d + 1))
    (hk : L.coeff k ≠ 0) (M : AffineForm (d + 1)) (u : Fin d → ℝ) :
    (restrictAffineForm L k M).eval u = M.eval (embedHyperplane L k u) := by
  unfold AffineForm.eval restrictAffineForm embedHyperplane
  rw [Fin.sum_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hsum :
      (∑ i : Fin d,
          (M.coeff (k.succAbove i) - (M.coeff k / L.coeff k) * L.coeff (k.succAbove i)) * u i) =
        (∑ i : Fin d, M.coeff (k.succAbove i) * u i) -
          (M.coeff k / L.coeff k) * (∑ i : Fin d, L.coeff (k.succAbove i) * u i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  field_simp [hk]
  ring

/-- Helper: counting sign extensions `Fin (m + 1) → Bool` by their prefix `Fin m → Bool`. -/
private theorem card_snoc_filter_le {m : ℕ} (P : (Fin (m + 1) → Bool) → Prop)
    [DecidablePred P] (Q R : (Fin m → Bool) → Prop) [DecidablePred Q] [DecidablePred R]
    (h1 : ∀ σ : Fin m → Bool, ∀ b : Bool, P (Fin.snoc σ b) → Q σ)
    (h2 : ∀ σ : Fin m → Bool, P (Fin.snoc σ true) → P (Fin.snoc σ false) → R σ) :
    (Finset.univ.filter P).card ≤
      (Finset.univ.filter Q).card + (Finset.univ.filter R).card := by
  classical
  let e : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun τ => (fun i => τ i.castSucc, τ (Fin.last m))
      left_inv := fun ⟨σ, b⟩ => by
        ext i
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun τ => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j
          simp [Fin.snoc_castSucc] }
  let A : Finset ((Fin m → Bool) × Bool) :=
    Finset.univ.filter fun p => P (Fin.snoc p.1 p.2)
  have hcardA : (Finset.univ.filter P).card = A.card := by
    apply Finset.card_bij (fun τ _ => e.symm τ)
    · intro τ hτ
      have hP : P τ := (Finset.mem_filter.mp hτ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change P (e (e.symm τ))
      rw [e.apply_symm_apply]
      exact hP
    · intro τ₁ _ τ₂ _ hEq
      exact e.symm.injective hEq
    · intro p hp
      refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, ?_⟩
      exact e.symm_apply_apply p
  rw [hcardA]
  have hsum : A.card = ∑ σ : Fin m → Bool,
      ((if P (Fin.snoc σ true) then 1 else 0) + (if P (Fin.snoc σ false) then 1 else 0)) := by
    have hA_eq : A.card = ∑ p : (Fin m → Bool) × Bool, if P (Fin.snoc p.1 p.2) then 1 else 0 := by
      dsimp only [A]
      rw [Finset.card_filter]
    rw [hA_eq, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Fintype.sum_bool]
  have hQ : (Finset.univ.filter Q).card = ∑ σ : Fin m → Bool, if Q σ then 1 else 0 := by
    rw [Finset.card_filter]
  have hR : (Finset.univ.filter R).card = ∑ σ : Fin m → Bool, if R σ then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hsum, hQ, hR, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro σ _
  by_cases ht : P (Fin.snoc σ true) <;> by_cases hf : P (Fin.snoc σ false)
  · have hq : Q σ := h1 σ true ht
    have hr : R σ := h2 σ ht hf
    simp [ht, hf, hq, hr]
  · have hq : Q σ := h1 σ true ht
    simp [ht, hf, hq]
  · have hq : Q σ := h1 σ false hf
    simp [ht, hf, hq]
  · simp [ht, hf]

/-- **Zaslavsky / Buck Nonempty Chamber Bound (Unconditional):** `m` affine hyperplanes in `ℝ^d`
form at most `arrCount m d = ∑_{i=0}^d C(m, i)` nonempty open sign chambers. -/
theorem nonempty_chambers_card_le :
    ∀ (m d : ℕ) (H : Fin m → AffineForm d),
      letI := Classical.decPred (fun σ : Fin m → Bool => (signChamber H σ).Nonempty)
      (Finset.univ.filter fun σ : Fin m → Bool => (signChamber H σ).Nonempty).card ≤
        arrCount m d
  | 0, d, _ => by
    classical
    rw [arrCount_zero_left]
    calc
      (Finset.univ.filter fun σ : Fin 0 → Bool => _).card
          ≤ (Finset.univ : Finset (Fin 0 → Bool)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
  | m + 1, 0, H => by
    classical
    rw [arrCount_zero_right]
    by_contra hgt
    have hlt : 1 < (Finset.univ.filter fun σ : Fin (m + 1) → Bool =>
        (signChamber H σ).Nonempty).card := Nat.lt_of_not_le hgt
    obtain ⟨σ₁, h₁, σ₂, h₂, hne⟩ := Finset.one_lt_card.mp hlt
    obtain ⟨x₁, hx₁⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨x₂, hx₂⟩ := (Finset.mem_filter.mp h₂).2
    have hxEq : x₁ = x₂ := Subsingleton.elim x₁ x₂
    subst hxEq
    apply hne
    funext j
    have h1j := hx₁ j
    have h2j := hx₂ j
    cases hσ1 : σ₁ j <;> cases hσ2 : σ₂ j <;>
      simp only [hσ1, hσ2, Bool.false_eq_true, ↓reduceIte] at h1j h2j
    · rfl
    · exact absurd h1j (not_lt.mpr (le_of_lt h2j))
    · exact absurd h2j (not_lt.mpr (le_of_lt h1j))
    · rfl
  | m + 1, d + 1, H => by
    classical
    let H₀ : Fin m → AffineForm (d + 1) := fun i => H i.castSucc
    let L : AffineForm (d + 1) := H (Fin.last m)
    have hSplit : ∀ σ : Fin m → Bool,
        (signChamber H (Fin.snoc σ true)).Nonempty →
        (signChamber H (Fin.snoc σ false)).Nonempty →
        ∃ z ∈ signChamber H₀ σ, L.eval z = 0 := by
      intro σ ⟨p, hp⟩ ⟨q, hq⟩
      have hp0 : p ∈ signChamber H₀ σ := fun i => by
        simpa [H₀, Fin.snoc_castSucc] using hp i.castSucc
      have hq0 : q ∈ signChamber H₀ σ := fun i => by
        simpa [H₀, Fin.snoc_castSucc] using hq i.castSucc
      have hpL : 0 < L.eval p := by
        simpa [L, Fin.snoc_last] using hp (Fin.last m)
      have hqL : L.eval q < 0 := by
        simpa [L, Fin.snoc_last] using hq (Fin.last m)
      have hden : 0 < L.eval p - L.eval q := by linarith
      set t : ℝ := L.eval p / (L.eval p - L.eval q)
      have ht0 : 0 ≤ t := div_nonneg (le_of_lt hpL) (le_of_lt hden)
      have h1mt0 : 0 ≤ 1 - t := by
        have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
        linarith
      refine ⟨(1 - t) • p + t • q,
        convex_signChamber H₀ σ hp0 hq0 h1mt0 ht0 (by ring), ?_⟩
      rw [L.eval_affine p q (by ring)]
      dsimp only [t]
      field_simp [ne_of_gt hden]
      ring
    by_cases hconst : ∀ k : Fin (d + 1), L.coeff k = 0
    · have hNoSplit : ∀ σ : Fin m → Bool,
          (signChamber H (Fin.snoc σ true)).Nonempty →
          (signChamber H (Fin.snoc σ false)).Nonempty → False := by
        intro σ ⟨p, hp⟩ ⟨q, hq⟩
        have hpL : 0 < L.eval p := by simpa [L, Fin.snoc_last] using hp (Fin.last m)
        have hqL : L.eval q < 0 := by simpa [L, Fin.snoc_last] using hq (Fin.last m)
        have hEq : L.eval p = L.eval q := by
          simp [AffineForm.eval, hconst]
        linarith
      have hle := card_snoc_filter_le
        (fun τ => (signChamber H τ).Nonempty)
        (fun σ => (signChamber H₀ σ).Nonempty)
        (fun _ => False)
        (fun σ b ⟨x, hx⟩ => ⟨x, fun i => by simpa [H₀, Fin.snoc_castSucc] using hx i.castSucc⟩)
        (fun σ ht hf => hNoSplit σ ht hf)
      have hih := nonempty_chambers_card_le m (d + 1) H₀
      rw [arrCount_succ_succ]
      simp only [Finset.filter_false, Finset.card_empty, add_zero] at hle
      omega
    · push Not at hconst
      obtain ⟨k, hk⟩ := hconst
      let H' : Fin m → AffineForm d := fun i => restrictAffineForm L k (H₀ i)
      have hle := card_snoc_filter_le
        (fun τ => (signChamber H τ).Nonempty)
        (fun σ => (signChamber H₀ σ).Nonempty)
        (fun σ => (signChamber H' σ).Nonempty)
        (fun σ b ⟨x, hx⟩ => ⟨x, fun i => by simpa [H₀, Fin.snoc_castSucc] using hx i.castSucc⟩)
        (fun σ ht hf => by
          obtain ⟨z, hz0, hzL⟩ := hSplit σ ht hf
          refine ⟨fun i => z (k.succAbove i), fun i => ?_⟩
          have hrest := eval_restrictAffineForm L k hk (H₀ i) (fun j => z (k.succAbove j))
          rw [embedHyperplane_surj L k hk hzL] at hrest
          simpa [H', hrest] using hz0 i)
      have hih1 := nonempty_chambers_card_le m (d + 1) H₀
      have hih2 := nonempty_chambers_card_le m d H'
      rw [arrCount_succ_succ]
      omega

/-- **Unconditional Zaslavsky / Buck Hyperplane Arrangement Bound:** the complement of `m` affine
hyperplanes in `ℝ^d` has at most `arrCount m d = ∑_{i=0}^d C(m, i)` path-connected components. -/
theorem componentBound_hyperplaneArrangement {d m : ℕ} (H : Fin m → AffineForm d) :
    ComponentBound (arrangementComplement H) (arrCount m d) := by
  classical
  let I : Finset (Fin m → Bool) :=
    Finset.univ.filter fun σ => (signChamber H σ).Nonempty
  have hcov : arrangementComplement H ⊆ ⋃ σ ∈ I, signChamber H σ := by
    intro x hx
    let σ : Fin m → Bool := fun j => decide (0 < (H j).eval x)
    have hxσ : x ∈ signChamber H σ := by
      intro j
      by_cases hpos : 0 < (H j).eval x
      · simp [σ, hpos]
      · have hneg : (H j).eval x < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hx j)
        simp [σ, hpos, hneg]
    exact Set.mem_iUnion₂.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxσ⟩⟩, hxσ⟩
  have hsub : ∀ σ ∈ I, signChamber H σ ⊆ arrangementComplement H := by
    intro σ _ x hx j
    have hxj := hx j
    cases hσ : σ j
    · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxj
      exact ne_of_lt hxj
    · simp only [hσ, ↓reduceIte] at hxj
      exact ne_of_gt hxj
  have hB : ∀ σ ∈ I, ComponentBound (signChamber H σ) 1 :=
    fun σ _ => componentBound_of_convex (convex_signChamber H σ)
  have hbound := componentBound_biUnion hcov hsub hB
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hbound
  exact componentBound_mono_bound (nonempty_chambers_card_le m d H) hbound

/-- **Hyperplane Arrangement `2 ^ m` Corollary:** the complement of `m` affine hyperplanes in
`ℝ^d` has at most `2 ^ m` path-connected components. -/
theorem componentBound_hyperplaneArrangement_two_pow {d m : ℕ} (H : Fin m → AffineForm d) :
    ComponentBound (arrangementComplement H) (2 ^ m) :=
  componentBound_mono_bound (arrCount_le_two_pow m d) (componentBound_hyperplaneArrangement H)

end HyperplaneArrangements

/-! ## Section 4: Strict-Inequality Doubling and Milnor–Thom Reduction Algebra -/

section MilnorThomReduction

/-- Strict-inequality doubling equations: lifts `c.eqs` to `N + r` variables (`r = c.pos.length`)
and replaces each strict inequality `q_j(x) > 0` by `t_j^2 * q_j(x) - 1 = 0`. -/
noncomputable def doublingEqs {N : ℕ} (c : SignCell ℝ N) :
    List (MvPolynomial (Fin (N + c.pos.length)) ℝ) :=
  let r := c.pos.length
  let liftEqs := c.eqs.map (MvPolynomial.rename (Fin.castAdd r))
  let posEqs := (List.finRange r).map fun j =>
    (MvPolynomial.X (Fin.natAdd N j)) ^ 2 *
      (MvPolynomial.rename (Fin.castAdd r) (c.pos[j.val])) - 1
  liftEqs ++ posEqs

/-- The real algebraic variety `{y ∈ ℝ^{N+r} | ∀ p ∈ doublingEqs c, p(y) = 0}` obtained by
Ben-Or's strict-inequality doubling. -/
def doublingVariety {N : ℕ} (c : SignCell ℝ N) : Set (Fin (N + c.pos.length) → ℝ) :=
  {y | ∀ p ∈ doublingEqs c, MvPolynomial.eval y p = 0}

/-- **Unconditional Strict-Inequality Doubling Equivalence:** any real semi-algebraic sign cell
`{f_i = 0, g_j > 0}` in `ℝ^N` is the exact coordinate projection of the pure real algebraic
variety `{f_i(x) = 0, t_j^2 * g_j(x) - 1 = 0}` in `ℝ^{N + r}`. -/
theorem region_eq_proj_doublingVariety {N : ℕ} (c : SignCell ℝ N) :
    c.region = projLE (Nat.le_add_right N c.pos.length) '' doublingVariety c := by
  ext x
  simp only [Set.mem_image]
  constructor
  · intro ⟨hEq, hPos⟩
    let r := c.pos.length
    let y : Fin (N + r) → ℝ := fun k =>
      if hk : k.val < N then x ⟨k.val, hk⟩
      else (Real.sqrt (MvPolynomial.eval x (c.pos[k.val - N]'(by omega))))⁻¹
    have hproj : projLE (Nat.le_add_right N r) y = x := by
      ext i
      simp [projLE, y, i.isLt]
    have hrename : ∀ p : MvPolynomial (Fin N) ℝ,
        MvPolynomial.eval y (MvPolynomial.rename (Fin.castAdd r) p) = MvPolynomial.eval x p := by
      intro p
      rw [MvPolynomial.eval_rename]
      have hfn : y ∘ Fin.castAdd r = x := by
        funext i
        simp [Function.comp, y, i.isLt]
      rw [hfn]
    refine ⟨y, ?_, hproj⟩
    intro p hp
    simp only [doublingEqs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨j, -, rfl⟩
    · rw [hrename q, hEq q hq]
    · simp only [map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X]
      rw [hrename (c.pos[j.val])]
      have hgj : 0 < MvPolynomial.eval x (c.pos[j.val]) :=
        hPos _ (List.getElem_mem j.isLt)
      have hyj : y (Fin.natAdd N j) = (Real.sqrt (MvPolynomial.eval x (c.pos[j.val])))⁻¹ := by
        simp only [y, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right N j.val), ↓reduceDIte,
          Nat.add_sub_cancel_left]
      rw [hyj, inv_pow, Real.sq_sqrt (le_of_lt hgj), inv_mul_cancel₀ (ne_of_gt hgj), sub_self]
  · rintro ⟨y, hy, rfl⟩
    let r := c.pos.length
    have hrename : ∀ p : MvPolynomial (Fin N) ℝ,
        MvPolynomial.eval y (MvPolynomial.rename (Fin.castAdd r) p) =
          MvPolynomial.eval (projLE (Nat.le_add_right N r) y) p := by
      intro p
      rw [MvPolynomial.eval_rename]
      rfl
    refine ⟨fun p hp => ?_, fun q hq => ?_⟩
    · have hp' : MvPolynomial.rename (Fin.castAdd r) p ∈ doublingEqs c :=
        List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have h0 := hy _ hp'
      rwa [hrename p] at h0
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
      let j : Fin r := ⟨idx, hidx⟩
      have hq' : (MvPolynomial.X (Fin.natAdd N j)) ^ 2 *
          (MvPolynomial.rename (Fin.castAdd r) (c.pos[j.val])) - 1 ∈ doublingEqs c :=
        List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      have h0 := hy _ hq'
      simp only [map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X, hrename,
        sub_eq_zero] at h0
      have hsq : 0 ≤ (y (Fin.natAdd N j)) ^ 2 := sq_nonneg _
      have hposProd : 0 < (y (Fin.natAdd N j)) ^ 2 *
          MvPolynomial.eval (projLE (Nat.le_add_right N r) y) (c.pos[j.val]) := by
        rw [h0]
        norm_num
      nlinarith

/-- Component bounds transfer unconditionally from the pure real algebraic doubling variety to the
original semi-algebraic sign cell. -/
theorem componentBound_of_doublingVariety {N B : ℕ} (c : SignCell ℝ N)
    (hB : ComponentBound (doublingVariety c) B) : ComponentBound c.region B := by
  rw [region_eq_proj_doublingVariety c]
  exact componentBound_image_continuous (continuous_projLE (Nat.le_add_right N c.pos.length)) hB

/-- **Oleinik–Petrovskii–Thom–Milnor Interface (`MilnorThomRealBound d`):**
Every degree-`≤ d` real semi-algebraic sign cell `{f_i = 0, g_j > 0}` in `ℝ^N` with `r` strict
inequalities has at most `d * (2 * d - 1) ^ (N + r - 1)` path-connected components (Ben-Or 1983,
Theorem 2). Instantiated unconditionally at `d = 1` below; passed as an explicit hypothesis for
`d ≥ 2`. -/
structure MilnorThomRealBound (d : ℕ) : Prop where
  -- Component upper bound for every degree-`≤ d` real sign cell.
  bound : ∀ {N : ℕ} (c : SignCell ℝ N),
    c.maxDegree ≤ d →
    ComponentBound c.region (d * (2 * d - 1) ^ (N + c.pos.length - 1))

/-- **Unconditional `d = 1` Instantiation of `MilnorThomRealBound`:** for `d = 1`,
`1 * (2 * 1 - 1) ^ (N + r - 1) = 1`, proved unconditionally by affine convexity. -/
theorem milnorThomRealBound_one : MilnorThomRealBound 1 where
  bound := by
    intro N c hc
    simpa using componentBound_signCell_linear c hc

/-- Helper arithmetic bound for `d = 2`: `2 * 3 ^ (k - 1) ≤ 3 ^ m` whenever `1 ≤ k` and `k ≤ m`.
-/
private theorem two_mul_three_pow_pred_le {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    2 * 3 ^ (k - 1) ≤ 3 ^ m := by
  calc
    2 * 3 ^ (k - 1) ≤ 3 * 3 ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
    _ = 3 ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk, Nat.pow_add, Nat.pow_one]
      ring
    _ ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hkm

/-- **Ben-Or (1983) Division-Free `ACT` Connected-Component Bound (`3^h · 3^{n+h} = 3^{n+2h}`):**
Under `MilnorThomRealBound 2`, any division-free algebraic computation tree of depth `h` on `ℝ^n`
(`n ≥ 1`) accepts a set with at most `3 ^ (n + 2 * h)` path-connected components. -/
theorem act_divFree_componentBound (hMT : MilnorThomRealBound 2) {n : ℕ} (hn : 1 ≤ n)
    (T : ACT ℝ n) (hdf : T.IsDivFree) :
    ComponentBound T.acceptSet (3 ^ (n + 2 * T.depth)) := by
  have hbound : ComponentBound T.acceptSet (3 ^ T.depth * 3 ^ (n + T.depth)) := by
    apply T.componentBound_acceptSet (ACT.wellDefined_of_isDivFree hdf)
    intro L hL
    have hLmem : L ∈ T.liftLeaves := (List.mem_filter.mp hL).1
    obtain ⟨hdeg, hbud, _, hdiv0⟩ := T.liftLeaves_bounds L hLmem
    have hdivEq : L.divCount = 0 := hdiv0 hdf
    have hsumLe : L.totalVars + L.cell.pos.length ≤ n + T.depth := by omega
    have hpos1 : 1 ≤ L.totalVars + L.cell.pos.length := by
      have := L.hle
      omega
    have hcell := hMT.bound L.cell hdeg
    exact componentBound_mono_bound (two_mul_three_pow_pred_le hpos1 hsumLe) hcell
  have hpow : 3 ^ T.depth * 3 ^ (n + T.depth) = 3 ^ (n + 2 * T.depth) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rwa [hpow] at hbound

/-- **Ben-Or Division-Free `ACT` Complement Bound:** under `MilnorThomRealBound 2`, the complement
`T.acceptSetᶜ` also has at most `3 ^ (n + 2 * T.depth)` path-connected components. -/
theorem act_divFree_compl_componentBound (hMT : MilnorThomRealBound 2) {n : ℕ} (hn : 1 ≤ n)
    (T : ACT ℝ n) (hdf : T.IsDivFree) :
    ComponentBound T.acceptSetᶜ (3 ^ (n + 2 * T.depth)) := by
  rw [← T.acceptSet_negate, ← T.depth_negate]
  exact act_divFree_componentBound hMT hn T.negate (ACT.isDivFree_negate hdf)

/-- **Ben-Or (1983) General `ACT` Connected-Component Bound (with `+`, `-`, `*`, `/`):**
Under `MilnorThomRealBound 2`, any well-defined algebraic computation tree of depth `h` on `ℝ^n`
(`n ≥ 1`) accepts a set with at most `3 ^ (n + 3 * h)` path-connected components. -/
theorem act_general_componentBound (hMT : MilnorThomRealBound 2) {n : ℕ} (hn : 1 ≤ n)
    (T : ACT ℝ n) (hwd : T.WellDefined) :
    ComponentBound T.acceptSet (3 ^ (n + 3 * T.depth)) := by
  have hbound : ComponentBound T.acceptSet (3 ^ T.depth * 3 ^ (n + 2 * T.depth)) := by
    apply T.componentBound_acceptSet hwd
    intro L hL
    have hLmem : L ∈ T.liftLeaves := (List.mem_filter.mp hL).1
    obtain ⟨hdeg, hbud, hdivLe, _⟩ := T.liftLeaves_bounds L hLmem
    have hsumLe : L.totalVars + L.cell.pos.length ≤ n + 2 * T.depth := by omega
    have hpos1 : 1 ≤ L.totalVars + L.cell.pos.length := by
      have := L.hle
      omega
    have hcell := hMT.bound L.cell hdeg
    exact componentBound_mono_bound (two_mul_three_pow_pred_le hpos1 hsumLe) hcell
  have hpow : 3 ^ T.depth * 3 ^ (n + 2 * T.depth) = 3 ^ (n + 3 * T.depth) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rwa [hpow] at hbound

/-- **Ben-Or General `ACT` Complement Bound:** under `MilnorThomRealBound 2`, the complement
`T.acceptSetᶜ` also has at most `3 ^ (n + 3 * T.depth)` path-connected components. -/
theorem act_general_compl_componentBound (hMT : MilnorThomRealBound 2) {n : ℕ} (hn : 1 ≤ n)
    (T : ACT ℝ n) (hwd : T.WellDefined) :
    ComponentBound T.acceptSetᶜ (3 ^ (n + 3 * T.depth)) := by
  rw [← T.acceptSet_negate, ← T.depth_negate]
  exact act_general_componentBound hMT hn T.negate (ACT.wellDefined_negate hwd)

/-- **General Degree-`d` Algebraic Decision Tree Component Bound (Ben-Or 1983, Theorem 1):**
Under `MilnorThomRealBound d` (`d ≥ 1`), any degree-`≤ d` `ADT` of depth `h` on `ℝ^n` accepts a
set with at most `3 ^ h * (d * (2 * d - 1) ^ (n + h - 1))` path-connected components. -/
theorem adt_degree_d_componentBound {d : ℕ} (hd : 1 ≤ d) (hMT : MilnorThomRealBound d)
    {n : ℕ} (T : ADT ℝ n) (hdeg : T.maxDegree ≤ d) :
    ComponentBound T.acceptSet (3 ^ T.depth * (d * (2 * d - 1) ^ (n + T.depth - 1))) := by
  apply T.componentBound_acceptSet
  intro c hc
  simp only [ADT.yesCells, List.mem_map, List.mem_filter] at hc
  obtain ⟨cb, ⟨hcb, _⟩, rfl⟩ := hc
  obtain ⟨hnum, hcdeg⟩ := T.leafCells_bounds cb hcb
  have hposLe : cb.1.pos.length ≤ T.depth := by
    unfold SignCell.numConstraints at hnum
    omega
  have hexp : n + cb.1.pos.length - 1 ≤ n + T.depth - 1 := by omega
  have hbase : 1 ≤ 2 * d - 1 := by omega
  have hmono : d * (2 * d - 1) ^ (n + cb.1.pos.length - 1) ≤
      d * (2 * d - 1) ^ (n + T.depth - 1) :=
    Nat.mul_le_mul_left d (Nat.pow_le_pow_right hbase hexp)
  exact componentBound_mono_bound hmono (hMT.bound cb.1 (le_trans hcdeg hdeg))

end MilnorThomReduction

end PNP.BenOr83MilnorThomBettiCore

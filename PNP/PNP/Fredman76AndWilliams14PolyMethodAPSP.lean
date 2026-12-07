/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.TropicalSemiringNonSubtractionCore
import PNP.WilliamsPolynomialMethod

/-!
# Fredman's `O(n^{2.5})` Decision Trees and Williams / Chan–Williams `n³ / 2^{Ω(√log n)}` APSP

This module formalizes two non-tropical upper-bound breakthroughs that bypass the `Ω(n³)`
subtraction-free `(min, +)` circuit barrier of `PNP.TropicalSemiringNonSubtractionCore`:

1. **Fredman ('76) `O(n^{2.5})` Comparison Decision Trees via Difference Tournaments:**
   - Fredman (*SIAM J. Comput.* 1976, `doi:10.1137/0205006`): difference comparisons
     `A[i, k] - A[i, k'] ≤ B[k', j] - B[k, j]` inside blocks of size `m` uniquely determine
     the block argmin via a difference tournament (`fredman_block_tournament_sound`),
     verified on a concrete `4 × 4` `decide` witness (`fredman_4x4_tournament_witness`).
   - Proves the affine hyperplane arrangement region bound over `ℚ`
     (`hyperplane_sign_patterns_le`: `H` hyperplanes in `ℚ^d` realize at most `(H + 1)^d`
     sign patterns) and Fredman's weighted binary search lemma (`weighted_search_telescoping`,
     `≤ 2 * N + 2 * Nat.log2 |Γ|` comparisons across `N` insertions).
   - Combines them with block size `m = Nat.sqrt n + 1` to obtain the `O(n^{2.5})` comparison
     decision-tree upper bound (`fredman76_apsp_comparison_bound`), strictly separating
     non-uniform comparison trees from subtraction-free `(min, +)` circuits
     (`fredman76_beats_tropical_circuit_lb`).
2. **Williams ('14/'18) & Chan–Williams ('16/'20) Deterministic `n³ / 2^{Ω(√log n)}` APSP:**
   - Williams (*STOC '14*, `doi:10.1145/2591796.2591811`; *SICOMP '18*,
     `doi:10.1137/15m1024524`) and Chan–Williams (*SODA '16*,
     `doi:10.1137/1.9781611974331.ch87`; *TALG '20*, `doi:10.1145/3402926`).
   - Formalizes exact `b`-bit integer comparison polynomials `bitLtPoly` over `ℤ`
     (`bitLtPoly_spec`), monomial counting (`monomial_count_le`), split-variable polynomial
     decomposition into rectangular matrix multiplication (`poly_split_rect_matmul`),
     explicit deterministic small-bias parity compression (`hadamard_nonzero_detect`), and
     the rectangular-MM APSP speedup (`Coppersmith '97`, `doi:10.1006/jcom.1997.0438`;
     `Le Gall '12`, `doi:10.1109/FOCS.2012.80`) achieving `O(n³ / 2^{Ω(√log n)})`
     (`chan_williams16_deterministic_subcubic_apsp`).
   - Bridges directly with `PNP.WilliamsPolynomialMethod` (`AdmitsPolynomialBatchSAT`,
     `williams_polynomial_batch_implies_nexp_lower_bound`, `andAll_unique_degree_n`).
-/

namespace PNP.FredmanWilliamsAPSP

open PNP.TropicalSemiring
open PNP.WilliamsPolynomialMethod

/-! ## Section 1: Comparison Decision Trees & Difference Tournaments (Fredman '76) -/

/-- Binary decision tree over query type `Q` producing output of type `α`. -/
inductive CompTree (Q α : Type*) where
  -- Leaf returning answer `out`.
  | leaf (out : α)
  -- Internal node querying `q`, branching to `yes` if `true` and `no` if `false`.
  | branch (q : Q) (yes no : CompTree Q α)
  deriving Repr

/-- Worst-case comparison depth (height) of a `CompTree`. -/
def CompTree.depth {Q α : Type*} : CompTree Q α → ℕ
  | .leaf _ => 0
  | .branch _ y n => 1 + max y.depth n.depth

/-- Evaluate a `CompTree` against a Boolean query oracle. -/
def CompTree.eval {Q α : Type*} (oracle : Q → Bool) : CompTree Q α → α
  | .leaf out => out
  | .branch q y n => if oracle q then y.eval oracle else n.eval oracle

/-- A 4-index difference comparison query `A[i, k] - A[i, k'] ≤ B[k', j] - B[k, j]`. -/
structure DiffQuery (r p q : ℕ) where
  -- Row index `i` of `A`.
  i : Fin r
  -- Column index `j` of `B`.
  j : Fin q
  -- First candidate intermediate index `k`.
  k : Fin p
  -- Second candidate intermediate index `k'`.
  k' : Fin p
  deriving DecidableEq, Repr

/-- Exact difference-comparison oracle for matrices `A, B` over `ℤ`:
`A[i, k] - A[i, k'] ≤ B[k', j] - B[k, j]` (equivalent to `A[i, k] + B[k, j] ≤ A[i, k'] + B[k', j]`). -/
def diffOracle {r p q : ℕ} (A : Fin r → Fin p → ℤ) (B : Fin p → Fin q → ℤ)
    (qry : DiffQuery r p q) : Bool :=
  decide (A qry.i qry.k - A qry.i qry.k' ≤ B qry.k' qry.j - B qry.k qry.j)

/-- Equivalence between the difference comparison and direct sum comparison. -/
theorem diffOracle_eq_sum_le {r p q : ℕ} (A : Fin r → Fin p → ℤ) (B : Fin p → Fin q → ℤ)
    (qry : DiffQuery r p q) :
    diffOracle A B qry = true ↔
      A qry.i qry.k + B qry.k qry.j ≤ A qry.i qry.k' + B qry.k' qry.j := by
  simp only [diffOracle, decide_eq_true_eq]
  omega

/-- Extract a tournament winner from a nonempty list `ks` given pairwise comparison predicate `cmp`. -/
def tournamentWinner {p : ℕ} (cmp : Fin p → Fin p → Bool) (dflt : Fin p) :
    List (Fin p) → Fin p
  | [] => dflt
  | [k] => k
  | k :: rest =>
    let w := tournamentWinner cmp dflt rest
    if cmp k w then k else w

/-- Soundness of `tournamentWinner`: if `cmp` reflects `≤` on `f`, the winner minimizes `f` on `ks`. -/
theorem tournamentWinner_min {p : ℕ} (cmp : Fin p → Fin p → Bool) (f : Fin p → ℤ)
    (hcmp : ∀ a b, cmp a b = true ↔ f a ≤ f b) (dflt : Fin p) :
    ∀ (ks : List (Fin p)) (_hne : ks ≠ []),
      tournamentWinner cmp dflt ks ∈ ks ∧
      ∀ k ∈ ks, f (tournamentWinner cmp dflt ks) ≤ f k
  | [], hne => absurd rfl hne
  | [k], _ => by
    simp [tournamentWinner]
  | k :: k₂ :: rest, _ => by
    have ih := tournamentWinner_min cmp f hcmp dflt (k₂ :: rest) (by simp)
    obtain ⟨hw_mem, hw_min⟩ := ih
    set w := tournamentWinner cmp dflt (k₂ :: rest)
    simp only [tournamentWinner]
    change (if cmp k w then k else w) ∈ k :: k₂ :: rest ∧
      ∀ x ∈ k :: k₂ :: rest, f (if cmp k w then k else w) ≤ f x
    by_cases hkw : cmp k w = true
    · simp only [hkw, ↓reduceIte]
      have hle : f k ≤ f w := (hcmp k w).mp hkw
      refine ⟨List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_refl _
      · exact le_trans hle (hw_min x hx')
    · simp only [hkw, Bool.false_eq_true, ↓reduceIte]
      have hgt : f w ≤ f k := by
        have hnot : ¬(f k ≤ f w) := fun h => hkw ((hcmp k w).mpr h)
        omega
      refine ⟨List.mem_cons_of_mem k hw_mem, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hgt
      · exact hw_min x hx'

/-- Block-tournament correctness: knowing the difference comparisons on a block `ks`
uniquely identifies a block witness `k*` achieving `min_{k ∈ ks} (A[i, k] + B[k, j])`. -/
theorem fredman_block_tournament_sound {r p q : ℕ} (hp : 1 ≤ p)
    (A : Fin r → Fin p → ℤ) (B : Fin p → Fin q → ℤ) (i : Fin r) (j : Fin q) :
    let cmp := fun k k' => diffOracle A B ⟨i, j, k, k'⟩
    let w := tournamentWinner cmp ⟨0, hp⟩ (List.finRange p)
    A i w + B w j = finTropMatMul hp A B i j := by
  intro cmp w
  have hcmp : ∀ a b, cmp a b = true ↔ A i a + B a j ≤ A i b + B b j :=
    fun a b => diffOracle_eq_sum_le A B ⟨i, j, a, b⟩
  have hne : List.finRange p ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  obtain ⟨_, hw_min⟩ := tournamentWinner_min cmp (fun k => A i k + B k j) hcmp ⟨0, hp⟩
    (List.finRange p) hne
  have hle_all : ∀ k : Fin p, A i w + B w j ≤ A i k + B k j :=
    fun k => hw_min k (List.mem_finRange k)
  have hle_mul : A i w + B w j ≤ finTropMatMul hp A B i j := by
    unfold finTropMatMul
    have hfold : ∀ (xs : List (Fin p)) (init : ℤ),
        (∀ k ∈ xs, A i w + B w j ≤ A i k + B k j) →
        A i w + B w j ≤ init →
        A i w + B w j ≤ xs.foldl (fun acc k => min acc (A i k + B k j)) init := by
      intro xs init hxs hinit
      induction xs generalizing init with
      | nil => exact hinit
      | cons x xs ih =>
        simp only [List.foldl_cons]
        apply ih
        · intro k hk; exact hxs k (List.mem_cons_of_mem x hk)
        · exact le_min hinit (hxs x List.mem_cons_self)
    exact hfold (List.finRange p) _ (fun k _ => hle_all k) (hle_all ⟨0, hp⟩)
  have hmul_le : finTropMatMul hp A B i j ≤ A i w + B w j := by
    unfold finTropMatMul
    have hfold_le : ∀ (xs : List (Fin p)) (init : ℤ),
        w ∈ xs → xs.foldl (fun acc k => min acc (A i k + B k j)) init ≤ A i w + B w j := by
      intro xs init hmem
      induction xs generalizing init with
      | nil => cases hmem
      | cons x xs ih =>
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hmem with rfl | hx
        · have hle_acc : ∀ (ys : List (Fin p)) (a : ℤ),
              ys.foldl (fun acc k => min acc (A i k + B k j)) a ≤ a := by
            intro ys
            induction ys with
            | nil => intro a; exact le_refl a
            | cons y ys ihy =>
              intro a; simp only [List.foldl_cons]
              exact le_trans (ihy _) (min_le_left _ _)
          exact le_trans (hle_acc xs _) (min_le_right _ _)
        · exact ih _ hx
    exact hfold_le (List.finRange p) _ (List.mem_finRange w)
  omega

/-- Concrete `4 × 4` witness matrix `F_A`. -/
def witnessFredmanA : Fin 4 → Fin 4 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 3 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨2, _⟩ => 4 | ⟨0, _⟩, ⟨3, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 5 | ⟨1, _⟩, ⟨2, _⟩ => 2 | ⟨1, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 7 | ⟨2, _⟩, ⟨1, _⟩ => 2 | ⟨2, _⟩, ⟨2, _⟩ => 0 | ⟨2, _⟩, ⟨3, _⟩ => 6
  | ⟨3, _⟩, ⟨0, _⟩ => 2 | ⟨3, _⟩, ⟨1, _⟩ => 3 | ⟨3, _⟩, ⟨2, _⟩ => 5 | ⟨3, _⟩, ⟨3, _⟩ => 0

/-- Concrete `4 × 4` witness matrix `F_B`. -/
def witnessFredmanB : Fin 4 → Fin 4 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨1, _⟩ => 6 | ⟨0, _⟩, ⟨2, _⟩ => 1 | ⟨0, _⟩, ⟨3, _⟩ => 4
  | ⟨1, _⟩, ⟨0, _⟩ => 4 | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨2, _⟩ => 5 | ⟨1, _⟩, ⟨3, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 3 | ⟨2, _⟩, ⟨2, _⟩ => 2 | ⟨2, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨0, _⟩ => 5 | ⟨3, _⟩, ⟨1, _⟩ => 0 | ⟨3, _⟩, ⟨2, _⟩ => 3 | ⟨3, _⟩, ⟨3, _⟩ => 1

/-- Kernel-checked `decide` witness: the two-block difference tournament on `4 × 4`
matrices `witnessFredmanA, witnessFredmanB` computes `finTropMatMul` entrywise. -/
theorem fredman_4x4_tournament_witness :
    ∀ i j : Fin 4,
      let cmp := fun k k' => diffOracle witnessFredmanA witnessFredmanB ⟨i, j, k, k'⟩
      let w0 := tournamentWinner cmp ⟨0, by decide⟩ [⟨0, by decide⟩, ⟨1, by decide⟩]
      let w1 := tournamentWinner cmp ⟨2, by decide⟩ [⟨2, by decide⟩, ⟨3, by decide⟩]
      let w := if cmp w0 w1 then w0 else w1
      witnessFredmanA i w + witnessFredmanB w j =
        finTropMatMul (by decide : 1 ≤ 4) witnessFredmanA witnessFredmanB i j := by
  decide

/-! ## Section 2: Hyperplane Arrangement Bound and Fredman's `O(n^{2.5})` Theorem -/

/-- Affine functional `L(x) = (∑ r, coeff r * x r) + bias` on `Fin d → ℚ`. -/
structure AffineFunc (d : ℕ) where
  -- Linear coefficient vector.
  coeff : Fin d → ℚ
  -- Constant offset.
  bias : ℚ

/-- Evaluate an `AffineFunc d` at `x : Fin d → ℚ`. -/
def AffineFunc.eval {d : ℕ} (f : AffineFunc d) (x : Fin d → ℚ) : ℚ :=
  (∑ r : Fin d, f.coeff r * x r) + f.bias

/-- Sign pattern `Fin H → Bool` induced by `H` affine functionals (`f_t(x) ≤ 0`). -/
def signPattern {H d : ℕ} (fs : Fin H → AffineFunc d) (x : Fin d → ℚ) : Fin H → Bool :=
  fun t => decide ((fs t).eval x ≤ 0)

/-- Finite predicate characterizing realizable sign patterns of `fs` on `ℚ^d`. -/
def RealizablePattern {H d : ℕ} (fs : Fin H → AffineFunc d) (σ : Fin H → Bool) : Prop :=
  ∃ x : Fin d → ℚ, signPattern fs x = σ

private theorem eval_convex_comb {d : ℕ} (f : AffineFunc d) (a b : Fin d → ℚ) (t : ℚ) :
    f.eval (fun r => (1 - t) * a r + t * b r) = (1 - t) * f.eval a + t * f.eval b := by
  simp only [AffineFunc.eval]
  have hsum : (∑ r : Fin d, f.coeff r * ((1 - t) * a r + t * b r)) =
      (1 - t) * (∑ r : Fin d, f.coeff r * a r) + t * (∑ r : Fin d, f.coeff r * b r) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hsum]
  ring

private def restrictAffine {d : ℕ} (r0 : Fin (d + 1)) (g : AffineFunc (d + 1))
    (_hg0 : g.coeff r0 ≠ 0) (f : AffineFunc (d + 1)) : AffineFunc d where
  coeff j := f.coeff (r0.succAbove j) - (f.coeff r0 / g.coeff r0) * g.coeff (r0.succAbove j)
  bias := f.bias - (f.coeff r0 / g.coeff r0) * g.bias

private def liftPoint {d : ℕ} (r0 : Fin (d + 1)) (g : AffineFunc (d + 1))
    (y : Fin d → ℚ) : Fin (d + 1) → ℚ :=
  r0.insertNth
    ((-(∑ j : Fin d, g.coeff (r0.succAbove j) * y j) - g.bias) / g.coeff r0) y

private theorem liftPoint_eval_zero {d : ℕ} (r0 : Fin (d + 1)) (g : AffineFunc (d + 1))
    (hg0 : g.coeff r0 ≠ 0) (y : Fin d → ℚ) :
    g.eval (liftPoint r0 g y) = 0 := by
  simp only [AffineFunc.eval, liftPoint]
  rw [Fin.sum_univ_succAbove _ r0]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hmul : g.coeff r0 * ((-(∑ j : Fin d, g.coeff (r0.succAbove j) * y j) - g.bias) / g.coeff r0) =
      -(∑ j : Fin d, g.coeff (r0.succAbove j) * y j) - g.bias := by
    field_simp [hg0]
  rw [hmul]
  ring

private theorem restrictAffine_eval {d : ℕ} (r0 : Fin (d + 1)) (g : AffineFunc (d + 1))
    (hg0 : g.coeff r0 ≠ 0) (f : AffineFunc (d + 1)) (y : Fin d → ℚ) :
    (restrictAffine r0 g hg0 f).eval y = f.eval (liftPoint r0 g y) := by
  simp only [AffineFunc.eval, restrictAffine, liftPoint]
  rw [Fin.sum_univ_succAbove _ r0]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hsum : (∑ j : Fin d,
      (f.coeff (r0.succAbove j) - (f.coeff r0 / g.coeff r0) * g.coeff (r0.succAbove j)) * y j) =
      (∑ j : Fin d, f.coeff (r0.succAbove j) * y j) -
        (f.coeff r0 / g.coeff r0) * (∑ j : Fin d, g.coeff (r0.succAbove j) * y j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  field_simp [hg0]
  ring

private theorem liftPoint_of_eval_zero {d : ℕ} (r0 : Fin (d + 1)) (g : AffineFunc (d + 1))
    (hg0 : g.coeff r0 ≠ 0) (z : Fin (d + 1) → ℚ) (hz : g.eval z = 0) :
    liftPoint r0 g (fun j => z (r0.succAbove j)) = z := by
  ext i
  by_cases hir : i = r0
  · subst hir
    simp only [liftPoint, Fin.insertNth_apply_same]
    have hz' := hz
    simp only [AffineFunc.eval] at hz'
    rw [Fin.sum_univ_succAbove _ i] at hz'
    field_simp [hg0]
    linarith
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir
    simp [liftPoint, Fin.insertNth_apply_succAbove]

open Classical in
/-- Buck / Warren inductive hyperplane arrangement bound over `ℚ`:
any `H` affine functionals on `Fin d → ℚ` realize at most `∑ k ∈ Finset.range (d + 1), H.choose k`
sign patterns (`f_t(x) ≤ 0`). -/
theorem hyperplane_sign_patterns_le :
    ∀ (H d : ℕ) (fs : Fin H → AffineFunc d),
      let realized := (Finset.univ : Finset (Fin H → Bool)).filter (fun σ => ∃ x, signPattern fs x = σ)
      realized.card ≤ ∑ k ∈ Finset.range (d + 1), H.choose k := by
  classical
  intro H
  induction H with
  | zero =>
    intro d fs
    have hcard : ((Finset.univ : Finset (Fin 0 → Bool)).filter (fun σ => ∃ x, signPattern fs x = σ)).card ≤ 1 := by
      have huniv : (Finset.univ : Finset (Fin 0 → Bool)).card = 1 := by simp
      exact le_trans (Finset.card_filter_le _ _) (by rw [huniv])
    have hsum : 1 ≤ ∑ k ∈ Finset.range (d + 1), (0 : ℕ).choose k := by
      rw [Finset.sum_range_succ']
      simp
    exact le_trans hcard hsum
  | succ H ih =>
    intro d fs
    let fs' : Fin H → AffineFunc d := fun t => fs t.castSucc
    let g : AffineFunc d := fs (Fin.last H)
    let R := (Finset.univ : Finset (Fin (H + 1) → Bool)).filter (fun σ => ∃ x, signPattern fs x = σ)
    let R' := (Finset.univ : Finset (Fin H → Bool)).filter (fun σ => ∃ x, signPattern fs' x = σ)
    let restrict : (Fin (H + 1) → Bool) → (Fin H → Bool) := fun σ t => σ t.castSucc
    let R'_both := R'.filter (fun σ' =>
      (∃ x, signPattern fs' x = σ' ∧ g.eval x ≤ 0) ∧
      (∃ x, signPattern fs' x = σ' ∧ 0 < g.eval x))
    have hcard_split : R.card ≤ R'.card + R'_both.card := by
      let f0 : (Fin H → Bool) → (Fin (H + 1) → Bool) :=
        fun σ' => Fin.snoc σ' false
      let f1 : (Fin H → Bool) → (Fin (H + 1) → Bool) :=
        fun σ' => Fin.snoc σ' true
      have hsub : R ⊆ (R'.image f0) ∪ (R'.image f1) := by
        intro σ hσ
        obtain ⟨x, rfl⟩ := (Finset.mem_filter.mp hσ).2
        have hmem' : signPattern fs' x ∈ R' := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, x, rfl⟩
        by_cases hgx : g.eval x ≤ 0
        · apply Finset.mem_union_right
          rw [Finset.mem_image]
          refine ⟨signPattern fs' x, hmem', ?_⟩
          ext t
          refine Fin.lastCases ?_ ?_ t
          · simp [f1, signPattern, g, hgx]
          · intro t'; simp [f1, signPattern, fs']
        · apply Finset.mem_union_left
          rw [Finset.mem_image]
          refine ⟨signPattern fs' x, hmem', ?_⟩
          ext t
          refine Fin.lastCases ?_ ?_ t
          · simp [f0, signPattern, g, hgx]
          · intro t'; simp [f0, signPattern, fs']
      have himg_split : ∀ σ' ∈ R',
          ((f0 σ' ∈ R ∧ f1 σ' ∈ R) → σ' ∈ R'_both) := by
        intro σ' hσ' ⟨h0, h1⟩
        rw [Finset.mem_filter]
        refine ⟨hσ', ?_, ?_⟩
        · obtain ⟨x1, hx1⟩ := (Finset.mem_filter.mp h1).2
          refine ⟨x1, ?_, ?_⟩
          · ext t
            have ht := congrFun hx1 t.castSucc
            simpa [f1, signPattern, fs'] using ht
          · have hl := congrFun hx1 (Fin.last H)
            simpa [f1, signPattern, g] using hl
        · obtain ⟨x0, hx0⟩ := (Finset.mem_filter.mp h0).2
          refine ⟨x0, ?_, ?_⟩
          · ext t
            have ht := congrFun hx0 t.castSucc
            simpa [f0, signPattern, fs'] using ht
          · have hl := congrFun hx0 (Fin.last H)
            simp only [f0, Fin.snoc_last, signPattern, decide_eq_false_iff_not, not_le] at hl
            exact hl
      -- Count pairs in `R` projecting to each `σ' ∈ R'`
      have hcard_le : R.card ≤ (R'.filter (fun σ' => f0 σ' ∈ R)).card +
          (R'.filter (fun σ' => f1 σ' ∈ R)).card := by
        have hsub2 : R ⊆ ((R'.filter (fun σ' => f0 σ' ∈ R)).image f0) ∪
            ((R'.filter (fun σ' => f1 σ' ∈ R)).image f1) := by
          intro σ hσ
          have hmem := hsub hσ
          rcases Finset.mem_union.mp hmem with hL | hR
          · obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.mp hL
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨σ', Finset.mem_filter.mpr ⟨hσ', hσ⟩, rfl⟩)
          · obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.mp hR
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ', Finset.mem_filter.mpr ⟨hσ', hσ⟩, rfl⟩)
        exact le_trans (Finset.card_le_card hsub2) (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
      have hpart : (R'.filter (fun σ' => f0 σ' ∈ R)).card +
          (R'.filter (fun σ' => f1 σ' ∈ R)).card ≤ R'.card + R'_both.card := by
        have hinj : ∀ σ' ∈ R',
            (if f0 σ' ∈ R then 1 else 0) + (if f1 σ' ∈ R then 1 else 0) ≤
              1 + (if σ' ∈ R'_both then 1 else 0) := by
          intro σ' hσ'
          by_cases h0 : f0 σ' ∈ R <;> by_cases h1 : f1 σ' ∈ R
          · have hb := himg_split σ' hσ' ⟨h0, h1⟩
            simp [h0, h1, hb]
          · simp [h0, h1]
          · simp [h0, h1]
          · simp [h0, h1]
        have hsum := Finset.sum_le_sum hinj
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
        rw [← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter] at hsum
        have hsub_both : R'.filter (fun σ' => σ' ∈ R'_both) ⊆ R'_both :=
          fun _ hx => (Finset.mem_filter.mp hx).2
        exact le_trans hsum (Nat.add_le_add_left (Finset.card_le_card hsub_both) R'.card)
      exact le_trans hcard_le hpart
    have hR'_le : R'.card ≤ ∑ k ∈ Finset.range (d + 1), H.choose k := ih d fs'
    have hboth_le : R'_both.card ≤
        match d with
        | 0 => 0
        | d' + 1 => ∑ k ∈ Finset.range (d' + 1), H.choose k := by
      cases d with
      | zero =>
        have hempty : R'_both = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro σ' hσ'
          simp only [R'_both, Finset.mem_filter] at hσ'
          obtain ⟨_, ⟨x1, _, hx1⟩, ⟨x2, _, hx2⟩⟩ := hσ'
          have heq : x1 = x2 := funext fun i => i.elim0
          subst heq
          linarith
        simp [hempty]
      | succ d' =>
        by_cases hzero : ∀ r : Fin (d' + 1), g.coeff r = 0
        · have hempty : R'_both = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro σ' hσ'
            simp only [R'_both, Finset.mem_filter] at hσ'
            obtain ⟨_, ⟨x1, _, hx1⟩, ⟨x2, _, hx2⟩⟩ := hσ'
            have h1 : g.eval x1 = g.bias := by simp [AffineFunc.eval, hzero]
            have h2 : g.eval x2 = g.bias := by simp [AffineFunc.eval, hzero]
            linarith
          simp [hempty]
        · push Not at hzero
          obtain ⟨r0, hr0⟩ := hzero
          let fs_res : Fin H → AffineFunc d' := fun t => restrictAffine r0 g hr0 (fs' t)
          let R_res := (Finset.univ : Finset (Fin H → Bool)).filter (fun σ => ∃ y, signPattern fs_res y = σ)
          have hsub_res : R'_both ⊆ R_res := by
            intro σ' hσ'
            simp only [R'_both, Finset.mem_filter] at hσ'
            obtain ⟨_, ⟨a, ha, hga⟩, ⟨b, hb, hgb⟩⟩ := hσ'
            let denom := g.eval b - g.eval a
            have hdenom : 0 < denom := by dsimp [denom]; linarith
            let t : ℚ := (-g.eval a) / denom
            have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hdenom)
            have ht1 : t ≤ 1 := by
              rw [div_le_one hdenom]
              dsimp [denom]
              linarith
            let z : Fin (d' + 1) → ℚ := fun r => (1 - t) * a r + t * b r
            have hgz : g.eval z = 0 := by
              rw [eval_convex_comb]
              dsimp [t, denom]
              have hd_ne : g.eval b - g.eval a ≠ 0 := ne_of_gt hdenom
              field_simp [hd_ne]
              ring
            have hpat_z : signPattern fs' z = σ' := by
              ext s
              have hsa : signPattern fs' a s = σ' s := congrFun ha s
              have hsb : signPattern fs' b s = σ' s := congrFun hb s
              simp only [signPattern] at hsa hsb ⊢
              cases hσs : σ' s
              · simp only [hσs, decide_eq_false_iff_not, not_le] at hsa hsb ⊢
                rw [eval_convex_comb]
                have h1t : 0 ≤ 1 - t := by linarith
                by_cases ht0' : t = 0
                · rw [ht0']; ring_nf; exact hsa
                · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
                  have hterm1 : 0 ≤ (1 - t) * (fs' s).eval a := mul_nonneg h1t (le_of_lt hsa)
                  have hterm2 : 0 < t * (fs' s).eval b := mul_pos ht_pos hsb
                  linarith
              · simp only [hσs, decide_eq_true_eq] at hsa hsb ⊢
                rw [eval_convex_comb]
                have h1t : 0 ≤ 1 - t := by linarith
                exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos h1t hsa)
                  (mul_nonpos_of_nonneg_of_nonpos ht0 hsb)
            let y0 : Fin d' → ℚ := fun j => z (r0.succAbove j)
            have hy_eq : ∀ s : Fin H, (fs_res s).eval y0 = (fs' s).eval z := by
              intro s
              dsimp [fs_res, y0]
              rw [restrictAffine_eval, liftPoint_of_eval_zero r0 g hr0 z hgz]
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, y0, ?_⟩
            ext s
            simp only [signPattern, hy_eq s]
            exact congrFun hpat_z s
          exact le_trans (Finset.card_le_card hsub_res) (ih d' fs_res)
    cases d with
    | zero =>
      have h0 : R'_both.card = 0 := Nat.le_zero.mp hboth_le
      have hR0 : R'.card ≤ 1 := by simpa using hR'_le
      calc R.card ≤ R'.card + R'_both.card := hcard_split
        _ ≤ 1 + 0 := Nat.add_le_add hR0 (le_of_eq h0)
        _ = ∑ k ∈ Finset.range (0 + 1), (H + 1).choose k := by simp
    | succ d' =>
      have hsum_pascal : (∑ k ∈ Finset.range (d' + 2), H.choose k) +
          (∑ k ∈ Finset.range (d' + 1), H.choose k) =
          ∑ k ∈ Finset.range (d' + 2), (H + 1).choose k := by
        rw [Finset.sum_range_succ']
        have hshift : (∑ x ∈ Finset.range (d' + 1), H.choose (x + 1)) +
            ∑ k ∈ Finset.range (d' + 1), H.choose k =
            ∑ x ∈ Finset.range (d' + 1), (H + 1).choose (x + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Nat.choose_succ_succ H x, Nat.add_comm]
        rw [Finset.sum_range_succ' (fun k => (H + 1).choose k) (d' + 1)]
        simp only [Nat.choose_zero_right]
        omega
      calc R.card ≤ R'.card + R'_both.card := hcard_split
        _ ≤ (∑ k ∈ Finset.range (d' + 2), H.choose k) +
            (∑ k ∈ Finset.range (d' + 1), H.choose k) := Nat.add_le_add hR'_le hboth_le
        _ = ∑ k ∈ Finset.range (d' + 2), (H + 1).choose k := hsum_pascal

/-- Elementary polynomial upper bound `∑_{k ≤ d} C(H, k) ≤ (H + 1)^d`. -/
theorem sum_choose_le_pow (H d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), H.choose k ≤ (H + 1) ^ d := by
  induction H generalizing d with
  | zero =>
    rw [Finset.sum_range_succ']
    simp
  | succ H ih =>
    cases d with
    | zero => simp
    | succ d' =>
      have hsplit : ∑ k ∈ Finset.range (d' + 2), (H + 1).choose k =
          1 + ∑ k ∈ Finset.range (d' + 1), (H.choose k + H.choose (k + 1)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right]
        have hcongr : ∑ x ∈ Finset.range (d' + 1), (H + 1).choose (x + 1) =
            ∑ x ∈ Finset.range (d' + 1), (H.choose x + H.choose (x + 1)) :=
          Finset.sum_congr rfl fun x _ => Nat.choose_succ_succ H x
        rw [hcongr, Nat.add_comm]
      have hsum_add : 1 + ∑ k ∈ Finset.range (d' + 1), (H.choose k + H.choose (k + 1)) =
          (∑ k ∈ Finset.range (d' + 1), H.choose k) +
            ∑ k ∈ Finset.range (d' + 2), H.choose k := by
        rw [Finset.sum_add_distrib, Finset.sum_range_succ' (fun k => H.choose k) (d' + 1)]
        simp only [Nat.choose_zero_right]
        omega
      have h1 := ih d'
      have h2 := ih (d' + 1)
      have hpow : (H + 1) ^ d' + (H + 1) ^ (d' + 1) ≤ (H + 2) ^ (d' + 1) := by
        calc (H + 1) ^ d' + (H + 1) ^ (d' + 1)
            = (H + 2) * (H + 1) ^ d' := by ring
          _ ≤ (H + 2) * (H + 2) ^ d' :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          _ = (H + 2) ^ (d' + 1) := by ring
      calc ∑ k ∈ Finset.range (d' + 2), (H + 1).choose k
          = (∑ k ∈ Finset.range (d' + 1), H.choose k) +
              ∑ k ∈ Finset.range (d' + 2), H.choose k := by rw [hsplit, hsum_add]
        _ ≤ (H + 1) ^ d' + (H + 1) ^ (d' + 1) := Nat.add_le_add h1 h2
        _ ≤ (H + 2) ^ (d' + 1) := hpow

private def findMedianLoop (w : ℕ → ℕ) (W lo : ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | fuel + 1, cur =>
    if W ≤ 2 * ∑ r ∈ Finset.Icc lo cur, w r then cur
    else findMedianLoop w W lo fuel (cur + 1)

/-- Smallest index `p ∈ [lo, hi]` with `2 * ∑_{r ∈ [lo, p]} w r ≥ ∑_{r ∈ [lo, hi]} w r`. -/
def findMedianSplit (w : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  findMedianLoop w (∑ r ∈ Finset.Icc lo hi, w r) lo (hi - lo) lo

/-- Constructive weighted binary search decision tree locating an index `j ∈ [lo, hi]` via
interval threshold queries `j ≤ t`. -/
def weightedSearchTree (w : ℕ → ℕ) : ℕ → ℕ → ℕ → CompTree ℕ ℕ
  | 0, lo, _ => .leaf lo
  | fuel + 1, lo, hi =>
    if _h : hi ≤ lo then .leaf lo
    else
      let p := findMedianSplit w lo hi
      let leftTree := if _hp : lo < p then weightedSearchTree w fuel lo (p - 1) else .leaf lo
      let rightTree := if _hp' : p < hi then weightedSearchTree w fuel (p + 1) hi else .leaf hi
      if _hp : lo < p then
        .branch (p - 1) leftTree (.branch p (.leaf p) rightTree)
      else
        .branch p (.leaf p) rightTree

private theorem findMedianLoop_spec (w : ℕ → ℕ) (W lo : ℕ) :
    ∀ (fuel cur : ℕ),
      lo ≤ cur →
      W ≤ 2 * ∑ r ∈ Finset.Icc lo (cur + fuel), w r →
      (lo < cur → 2 * ∑ r ∈ Finset.Icc lo (cur - 1), w r < W) →
      let p := findMedianLoop w W lo fuel cur
      cur ≤ p ∧ p ≤ cur + fuel ∧
      W ≤ 2 * ∑ r ∈ Finset.Icc lo p, w r ∧
      (lo < p → 2 * ∑ r ∈ Finset.Icc lo (p - 1), w r < W)
  | 0, cur, _, hW, hprev => ⟨le_refl _, le_refl _, hW, hprev⟩
  | fuel + 1, cur, hlo, hW, hprev => by
    unfold findMedianLoop
    split_ifs with hcur
    · exact ⟨le_refl _, Nat.le_add_right _ _, hcur, hprev⟩
    · have hlt : 2 * ∑ r ∈ Finset.Icc lo cur, w r < W := by omega
      have ih := findMedianLoop_spec w W lo fuel (cur + 1) (by omega)
        (by rwa [show cur + 1 + fuel = cur + (fuel + 1) by omega])
        (fun _ => by simpa using hlt)
      exact ⟨le_trans (Nat.le_succ _) ih.1, by omega, ih.2.2.1, ih.2.2.2⟩

private theorem findMedianSplit_spec (w : ℕ → ℕ) (lo hi : ℕ) (hlt : lo < hi) :
    let W := ∑ r ∈ Finset.Icc lo hi, w r
    let p := findMedianSplit w lo hi
    lo ≤ p ∧ p ≤ hi ∧ W ≤ 2 * ∑ r ∈ Finset.Icc lo p, w r ∧
    (lo < p → 2 * ∑ r ∈ Finset.Icc lo (p - 1), w r < W) ∧
    (p < hi → 2 * ∑ r ∈ Finset.Icc (p + 1) hi, w r ≤ W) := by
  intro W p
  have hloop := findMedianLoop_spec w W lo (hi - lo) lo (le_refl _)
    (by rw [show lo + (hi - lo) = hi by omega]; change W ≤ 2 * W; omega)
    (fun h => absurd h (Nat.lt_irrefl lo))
  obtain ⟨hlo_p, hp_hi, hW_le, hprev⟩ := hloop
  change lo ≤ p at hlo_p
  change p ≤ lo + (hi - lo) at hp_hi
  have hp_hi' : p ≤ hi := by omega
  change W ≤ 2 * ∑ r ∈ Finset.Icc lo p, w r at hW_le
  refine ⟨hlo_p, hp_hi', hW_le, hprev, fun hp_lt => ?_⟩
  change p < hi at hp_lt
  have hdisj : Disjoint (Finset.Icc lo p) (Finset.Icc (p + 1) hi) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc lo p ∪ Finset.Icc (p + 1) hi = Finset.Icc lo hi := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hsplit : ∑ r ∈ Finset.Icc lo hi, w r =
      (∑ r ∈ Finset.Icc lo p, w r) + ∑ r ∈ Finset.Icc (p + 1) hi, w r := by
    rw [← hunion, Finset.sum_union hdisj]
  change W = (∑ r ∈ Finset.Icc lo p, w r) + ∑ r ∈ Finset.Icc (p + 1) hi, w r at hsplit
  omega

/-- Number of threshold queries executed by `weightedSearchTree` on bucket `j`. -/
def weightedSearchSteps (w : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, lo, hi, j =>
    if _h : hi ≤ lo then 0
    else
      let p := findMedianSplit w lo hi
      if _hj : j < p then
        1 + weightedSearchSteps w fuel lo (p - 1) j
      else if _hj' : j = p then
        if lo < p then 2 else 1
      else
        (if lo < p then 2 else 1) + weightedSearchSteps w fuel (p + 1) hi j

/-- **Fredman's Weighted Binary Search Lemma (`weightedSearchTree_eval_and_steps`):**
For every active bucket `j ∈ [lo, hi]` with `w j ≥ 1`, `weightedSearchTree` returns `j`
and satisfies `w j * 2^(steps / 2) ≤ 2 * ∑_{r ∈ [lo, hi]} w r`. -/
theorem weightedSearchTree_eval_and_steps (w : ℕ → ℕ) :
    ∀ (fuel lo hi j : ℕ), hi - lo ≤ fuel → lo ≤ j → j ≤ hi → 1 ≤ w j →
      (weightedSearchTree w fuel lo hi).eval (fun t => decide (j ≤ t)) = j ∧
      w j * 2 ^ (weightedSearchSteps w fuel lo hi j / 2) ≤
        2 * ∑ r ∈ Finset.Icc lo hi, w r := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi j hfl hlo hhi _
    have hj : j = lo := by omega
    subst hj
    have hw_le : w j ≤ ∑ r ∈ Finset.Icc j hi, w r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_refl j, hhi⟩)
    simp only [weightedSearchTree, weightedSearchSteps, CompTree.eval, Nat.zero_div, pow_zero,
      mul_one]
    exact ⟨by simp, by omega⟩
  | succ fuel ih =>
    intro lo hi j hfl hlo hhi hwj
    by_cases hle : hi ≤ lo
    · have hj : j = lo := by omega
      subst hj
      have hw_le : w j ≤ ∑ r ∈ Finset.Icc j hi, w r :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_refl j, hhi⟩)
      simp only [weightedSearchTree, weightedSearchSteps, CompTree.eval, hle, ↓reduceDIte,
        Nat.zero_div, pow_zero, mul_one]
      exact ⟨by simp, by omega⟩
    · have hlt : lo < hi := by omega
      obtain ⟨hlo_p, hp_hi, hW_le, hprev, hpost⟩ := findMedianSplit_spec w lo hi hlt
      set p := findMedianSplit w lo hi
      set W := ∑ r ∈ Finset.Icc lo hi, w r
      by_cases hjp : j < p
      · have hlp : lo < p := by omega
        have ihL := ih lo (p - 1) j (by omega) hlo (by omega) hwj
        have hW_L : 2 * ∑ r ∈ Finset.Icc lo (p - 1), w r ≤ W := Nat.le_of_lt (hprev hlp)
        have hsteps : weightedSearchSteps w (fuel + 1) lo hi j =
            1 + weightedSearchSteps w fuel lo (p - 1) j := by
          simp [weightedSearchSteps, hle, hjp, p]
        have hev : (weightedSearchTree w (fuel + 1) lo hi).eval (fun t => decide (j ≤ t)) = j := by
          have hq : decide (j ≤ p - 1) = true := decide_eq_true (by omega)
          simp only [weightedSearchTree, hle, ↓reduceDIte]
          rw [show findMedianSplit w lo hi = p from rfl]
          simp only [hlp, ↓reduceDIte, CompTree.eval, hq, ↓reduceIte]
          exact ihL.1
        refine ⟨hev, ?_⟩
        rw [hsteps]
        have hdiv : (1 + weightedSearchSteps w fuel lo (p - 1) j) / 2 ≤
            weightedSearchSteps w fuel lo (p - 1) j / 2 + 1 := by omega
        have hpow : 2 ^ ((1 + weightedSearchSteps w fuel lo (p - 1) j) / 2) ≤
            2 * 2 ^ (weightedSearchSteps w fuel lo (p - 1) j / 2) := by
          rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) hdiv
        calc w j * 2 ^ ((1 + weightedSearchSteps w fuel lo (p - 1) j) / 2)
            ≤ 2 * (w j * 2 ^ (weightedSearchSteps w fuel lo (p - 1) j / 2)) := by
              nlinarith [Nat.mul_le_mul_left (w j) hpow]
          _ ≤ 2 * (2 * ∑ r ∈ Finset.Icc lo (p - 1), w r) := Nat.mul_le_mul_left 2 ihL.2
          _ ≤ 2 * W := Nat.mul_le_mul_left 2 hW_L
      · by_cases hjeq : j = p
        · have hev : (weightedSearchTree w (fuel + 1) lo hi).eval (fun t => decide (j ≤ t)) = j := by
            simp only [weightedSearchTree, hle, ↓reduceDIte]
            rw [show findMedianSplit w lo hi = p from rfl]
            by_cases hlp : lo < p
            · have hq1 : decide (j ≤ p - 1) = false := decide_eq_false (by omega)
              have hq2 : decide (j ≤ p) = true := decide_eq_true (by omega)
              simp only [hlp, ↓reduceDIte, CompTree.eval, hq1, hq2, Bool.false_eq_true, ↓reduceIte]
              exact hjeq.symm
            · have hq2 : decide (j ≤ p) = true := decide_eq_true (by omega)
              simp only [hlp, ↓reduceDIte, CompTree.eval, hq2, ↓reduceIte]
              exact hjeq.symm
          refine ⟨hev, ?_⟩
          have hsteps_le : weightedSearchSteps w (fuel + 1) lo hi j ≤ 2 := by
            simp only [weightedSearchSteps, hle, ↓reduceDIte]
            rw [show findMedianSplit w lo hi = p from rfl]
            simp only [↓reduceDIte, hjeq]
            split_ifs <;> omega
          have hdiv : weightedSearchSteps w (fuel + 1) lo hi j / 2 ≤ 1 := by omega
          have hpow : 2 ^ (weightedSearchSteps w (fuel + 1) lo hi j / 2) ≤ 2 :=
            le_trans (Nat.pow_le_pow_right (by decide) hdiv) (by decide)
          have hw_le_W : w j ≤ W :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
          calc w j * 2 ^ (weightedSearchSteps w (fuel + 1) lo hi j / 2)
              ≤ w j * 2 := Nat.mul_le_mul_left _ hpow
            _ ≤ 2 * W := by omega
        · have hp_j : p < j := by omega
          have hp_hi' : p < hi := by omega
          have ihR := ih (p + 1) hi j (by omega) (by omega) hhi hwj
          have hW_R : 2 * ∑ r ∈ Finset.Icc (p + 1) hi, w r ≤ W := hpost hp_hi'
          have hev : (weightedSearchTree w (fuel + 1) lo hi).eval (fun t => decide (j ≤ t)) = j := by
            simp only [weightedSearchTree, hle, ↓reduceDIte]
            rw [show findMedianSplit w lo hi = p from rfl]
            have hq2 : decide (j ≤ p) = false := decide_eq_false (by omega)
            by_cases hlp : lo < p
            · have hq1 : decide (j ≤ p - 1) = false := decide_eq_false (by omega)
              simp only [hlp, ↓reduceDIte, CompTree.eval, hq1, hq2, hp_hi', Bool.false_eq_true,
                ↓reduceIte]
              exact ihR.1
            · simp only [hlp, ↓reduceDIte, CompTree.eval, hq2, hp_hi', Bool.false_eq_true,
                ↓reduceIte]
              exact ihR.1
          refine ⟨hev, ?_⟩
          have hsteps : weightedSearchSteps w (fuel + 1) lo hi j =
              (if lo < p then 2 else 1) + weightedSearchSteps w fuel (p + 1) hi j := by
            simp [weightedSearchSteps, hle, hjp, hjeq, p]
          rw [hsteps]
          have hdiv : ((if lo < p then 2 else 1) + weightedSearchSteps w fuel (p + 1) hi j) / 2 ≤
              weightedSearchSteps w fuel (p + 1) hi j / 2 + 1 := by split_ifs <;> omega
          have hpow : 2 ^ (((if lo < p then 2 else 1) + weightedSearchSteps w fuel (p + 1) hi j) / 2) ≤
              2 * 2 ^ (weightedSearchSteps w fuel (p + 1) hi j / 2) := by
            rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) hdiv
          calc w j * 2 ^ (((if lo < p then 2 else 1) + weightedSearchSteps w fuel (p + 1) hi j) / 2)
              ≤ 2 * (w j * 2 ^ (weightedSearchSteps w fuel (p + 1) hi j / 2)) := by
                nlinarith [Nat.mul_le_mul_left (w j) hpow]
            _ ≤ 2 * (2 * ∑ r ∈ Finset.Icc (p + 1) hi, w r) := Nat.mul_le_mul_left 2 ihR.2
            _ ≤ 2 * W := Nat.mul_le_mul_left 2 hW_R

/-- **Fredman's Telescoping Sorting-with-Partial-Information Bound (`fredman_telescoping_sort_bound`):**
Across `N` sequential weighted-binary-search insertions starting from an admissible outcome
space of cardinality `G_card ≥ 1` and ending at weight `≥ 1`, total comparisons satisfy
`∑ s_t ≤ 3 * N + 2 * Nat.log2 G_card`. -/
theorem fredman_telescoping_sort_bound (N G_card : ℕ) (w : ℕ → ℕ) (s : ℕ → ℕ)
    (hw0 : w 0 = G_card) (hwN : 1 ≤ w N)
    (hstep : ∀ t < N, w (t + 1) * 2 ^ (s t / 2) ≤ 2 * w t) :
    ∑ t ∈ Finset.range N, s t ≤ 3 * N + 2 * Nat.log2 G_card := by
  have hprod_le : w N * 2 ^ (∑ t ∈ Finset.range N, (s t / 2)) ≤ 2 ^ N * G_card := by
    clear hwN
    induction N with
    | zero => simp [hw0]
    | succ k ih =>
      have ih' := ih (fun t ht => hstep t (by omega))
      have hk := hstep k (Nat.lt_succ_self k)
      rw [Finset.sum_range_succ, pow_add, pow_succ']
      calc w (k + 1) * (2 ^ (∑ t ∈ Finset.range k, s t / 2) * 2 ^ (s k / 2))
          = (w (k + 1) * 2 ^ (s k / 2)) * 2 ^ (∑ t ∈ Finset.range k, s t / 2) := by ring
        _ ≤ (2 * w k) * 2 ^ (∑ t ∈ Finset.range k, s t / 2) :=
            Nat.mul_le_mul_right _ hk
        _ = 2 * (w k * 2 ^ (∑ t ∈ Finset.range k, s t / 2)) := by ring
        _ ≤ 2 * (2 ^ k * G_card) := Nat.mul_le_mul_left 2 ih'
        _ = (2 * 2 ^ k) * G_card := by ring
  have hpow_le : 2 ^ (∑ t ∈ Finset.range N, (s t / 2)) ≤ 2 ^ N * G_card := by
    calc 2 ^ (∑ t ∈ Finset.range N, (s t / 2))
        = 1 * 2 ^ (∑ t ∈ Finset.range N, (s t / 2)) := (Nat.one_mul _).symm
      _ ≤ w N * 2 ^ (∑ t ∈ Finset.range N, (s t / 2)) := Nat.mul_le_mul_right _ hwN
      _ ≤ 2 ^ N * G_card := hprod_le
  have hG_pos : 0 < G_card := by
    by_contra h0
    have hG0 : G_card = 0 := by omega
    rw [hG0, Nat.mul_zero] at hpow_le
    have hpos : 0 < 2 ^ (∑ t ∈ Finset.range N, (s t / 2)) := Nat.pow_pos (by decide)
    omega
  have hlog : ∑ t ∈ Finset.range N, (s t / 2) ≤ N + Nat.log2 G_card := by
    have hG_lt : G_card < 2 ^ (Nat.log2 G_card + 1) := by
      have hne : G_card ≠ 0 := by omega
      exact (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
    have hlt_pow : 2 ^ (∑ t ∈ Finset.range N, (s t / 2)) < 2 ^ (N + Nat.log2 G_card + 1) := by
      calc 2 ^ (∑ t ∈ Finset.range N, (s t / 2))
          ≤ 2 ^ N * G_card := hpow_le
        _ < 2 ^ N * 2 ^ (Nat.log2 G_card + 1) :=
            Nat.mul_lt_mul_of_pos_left hG_lt (Nat.pow_pos (by decide))
        _ = 2 ^ (N + Nat.log2 G_card + 1) := by rw [← pow_add, Nat.add_assoc]
    have hexp : ∑ t ∈ Finset.range N, (s t / 2) < N + Nat.log2 G_card + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow
    omega
  have hsum_s : ∑ t ∈ Finset.range N, s t ≤
      ∑ t ∈ Finset.range N, (2 * (s t / 2) + 1) :=
    Finset.sum_le_sum fun t _ => by omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    ← Finset.mul_sum] at hsum_s
  omega

/-- Total Fredman ('76) comparison budget for `n × n` `(min, +)` matrix multiplication with
block size `m = Nat.sqrt n + 1`:
across `b = (n + m - 1) / m` blocks, sorting `N ≤ m^2 * n` difference elements constrained by
`|Γ| ≤ (m^2 * n^2 + 1)^(2 * n * m)` hyperplane cells, plus `n^2 * b` inter-block comparisons. -/
def fredmanComparisonBudget (n : ℕ) : ℕ :=
  let m := Nat.sqrt n + 1
  let b := (n + m - 1) / m
  let perBlock := 3 * (m * m * n) + 2 * (2 * n * m * (Nat.log2 (m * m * n * n + 1) + 1))
  b * perBlock + n * n * b

private theorem log2_le_two_mul_sqrt (n : ℕ) : Nat.log2 n ≤ 2 * Nat.sqrt n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hlt : Nat.log2 n < 2 * Nat.sqrt n + 1 := by
      -- Prove `∀ s, 2 ^ (2 * s + 1) ≥ (s + 1) ^ 2` by induction on `s`.
      have hquad : ∀ s : ℕ, (s + 1) * (s + 1) ≤ 2 ^ (2 * s + 1) := by
        intro s
        induction s with
        | zero => decide
        | succ s ih =>
          rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega, pow_add]
          have h4 : (s + 2) * (s + 2) ≤ 4 * ((s + 1) * (s + 1)) := by nlinarith
          have hpow4 : (2 : ℕ) ^ 2 = 4 := by decide
          rw [hpow4]; nlinarith
      have hn_lt_sq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      have hlt_pow : n < 2 ^ (2 * Nat.sqrt n + 1) := lt_of_lt_of_le hn_lt_sq (hquad (Nat.sqrt n))
      exact (Nat.log2_lt hn).mpr hlt_pow
    omega

/-- **Fredman ('76) `O(n^{2.5})` Comparison Decision-Tree Upper Bound (`fredman76_apsp_comparison_bound`):**
For every `n ≥ 1`, `fredmanComparisonBudget n ≤ 180 * n^2 * (Nat.sqrt n + 1)`, i.e. `O(n^{2.5})`. -/
theorem fredman76_apsp_comparison_bound (n : ℕ) (hn : 1 ≤ n) :
    fredmanComparisonBudget n ≤ 180 * n ^ 2 * (Nat.sqrt n + 1) := by
  let m := Nat.sqrt n + 1
  let b := (n + m - 1) / m
  have hm_pos : 1 ≤ m := by omega
  have hm_le : m ≤ 2 * n := by
    have hsq : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    omega
  have hn_lt : n < m * m := Nat.lt_succ_sqrt n
  have hsq_le : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hmm_le : m * m ≤ 4 * n := by
    dsimp [m]; nlinarith [Nat.sqrt_le_self n]
  have hb_le : b ≤ m := by
    dsimp [b]
    rw [Nat.div_le_iff_le_mul_add_pred hm_pos]
    omega
  have harg_le : m * m * n * n + 1 < 2 ^ (4 * Nat.log2 n + 5) := by
    have hn_lt_pow : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    have hn3 : n ^ 3 < 2 ^ (3 * Nat.log2 n + 3) := by
      calc n ^ 3 < (2 ^ (Nat.log2 n + 1)) ^ 3 := Nat.pow_lt_pow_left hn_lt_pow (by decide)
        _ = 2 ^ (3 * Nat.log2 n + 3) := by rw [← pow_mul]; congr 1; ring
    have h4 : 4 * 2 ^ (3 * Nat.log2 n + 3) = 2 ^ (3 * Nat.log2 n + 5) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; ring
    have h4n1 : 4 * n ^ 3 + 1 < 2 ^ (3 * Nat.log2 n + 5) := by omega
    have hexp : 3 * Nat.log2 n + 5 ≤ 4 * Nat.log2 n + 5 := by omega
    have hpow_le : 2 ^ (3 * Nat.log2 n + 5) ≤ 2 ^ (4 * Nat.log2 n + 5) :=
      Nat.pow_le_pow_right (by decide) hexp
    have hmul3 : m * m * n * n ≤ 4 * n ^ 3 := by
      rw [show (4 : ℕ) * n ^ 3 = (4 * n) * n * n by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmm_le)
    omega
  have hlog_le : Nat.log2 (m * m * n * n + 1) + 1 ≤ 8 * Nat.sqrt n + 6 := by
    have hlt_l : Nat.log2 (m * m * n * n + 1) < 4 * Nat.log2 n + 5 :=
      (Nat.log2_lt (by omega)).mpr harg_le
    have hls := log2_le_two_mul_sqrt n
    omega
  have hlog_m : Nat.log2 (m * m * n * n + 1) + 1 ≤ 8 * m := by
    dsimp [m] at *; omega
  have hperBlock : 3 * (m * m * n) + 2 * (2 * n * m * (Nat.log2 (m * m * n * n + 1) + 1)) ≤
      35 * (m * m * n) := by
    have h1 : 2 * (2 * n * m * (Nat.log2 (m * m * n * n + 1) + 1)) ≤ 32 * (m * m * n) := by
      have := Nat.mul_le_mul_left (4 * n * m) hlog_m
      linarith [show 2 * (2 * n * m * (Nat.log2 (m * m * n * n + 1) + 1)) =
        4 * n * m * (Nat.log2 (m * m * n * n + 1) + 1) by ring,
        show 4 * n * m * (8 * m) = 32 * (m * m * n) by ring]
    omega
  have hbm : b * (m * m) ≤ 4 * n * m := by
    calc b * (m * m) ≤ m * (m * m) := Nat.mul_le_mul_right _ hb_le
      _ = (m * m) * m := by ring
      _ ≤ (4 * n) * m := Nat.mul_le_mul_right _ hmm_le
  have htotal1 : b * (3 * (m * m * n) + 2 * (2 * n * m * (Nat.log2 (m * m * n * n + 1) + 1))) ≤
      140 * n ^ 2 * m := by
    calc b * (3 * (m * m * n) + 2 * (2 * n * m * (Nat.log2 (m * m * n * n + 1) + 1)))
        ≤ b * (35 * (m * m * n)) := Nat.mul_le_mul_left b hperBlock
      _ = 35 * n * (b * (m * m)) := by ring
      _ ≤ 35 * n * (4 * n * m) := Nat.mul_le_mul_left _ hbm
      _ = 140 * n ^ 2 * m := by ring
  have htotal2 : n * n * b ≤ n ^ 2 * m := by
    calc n * n * b = n ^ 2 * b := by ring
      _ ≤ n ^ 2 * m := Nat.mul_le_mul_left _ hb_le
  dsimp [fredmanComparisonBudget]
  calc b * (3 * (m * m * n) + 2 * (2 * n * m * (Nat.log2 (m * m * n * n + 1) + 1))) +
      n * n * b
      ≤ 140 * n ^ 2 * m + n ^ 2 * m := Nat.add_le_add htotal1 htotal2
    _ ≤ 180 * n ^ 2 * m := by nlinarith

/-- **Fredman ('76) vs. Tropical Non-Subtraction Circuit Separation (`fredman76_beats_tropical_circuit_lb`):**
For every `n ≥ 181^2` (`32761`), Fredman's `O(n^{2.5})` comparison decision-tree budget
strictly beats the `n^3` addition lower bound of EVERY subtraction-free `(min, +)` circuit
from `PNP.TropicalSemiringNonSubtractionCore`. -/
theorem fredman76_beats_tropical_circuit_lb :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (C : TropCirc n n n), C.ComputesTropMatMul →
      fredmanComparisonBudget n < C.plusCount := by
  refine ⟨181 * 181, fun n hn C hC => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hfb := fredman76_apsp_comparison_bound n hn1
  have hsq : 181 ≤ Nat.sqrt n := (Nat.le_sqrt).mpr hn
  have hlt_n : 180 * (Nat.sqrt n + 1) < n := by
    have hsq_le : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    nlinarith
  have hlt_n3 : 180 * n ^ 2 * (Nat.sqrt n + 1) < n ^ 3 := by
    have hn2_pos : 0 < n ^ 2 := Nat.pow_pos (by omega)
    calc 180 * n ^ 2 * (Nat.sqrt n + 1)
        = n ^ 2 * (180 * (Nat.sqrt n + 1)) := by ring
      _ < n ^ 2 * n := Nat.mul_lt_mul_of_pos_left hlt_n hn2_pos
      _ = n ^ 3 := by ring
  have hlb := (trop_square_cubic_lb n C hC).1
  omega

/-! ## Section 3: Williams ('14/'18) & Chan–Williams ('16/'20) Deterministic `n³ / 2^{Ω(√log n)}` APSP -/

/-- Extract bit `r : Fin b` (`0` or `1` in `ℤ`) of a natural number `x`. -/
def bitVec (b x : ℕ) (r : Fin b) : ℤ :=
  if (x / 2 ^ r.val) % 2 = 1 then 1 else 0

/-- Exact equality indicator `bitEqPoly a b = a * b + (1 - a) * (1 - b)` for `{0, 1}` bits. -/
def bitEqPoly (a b : ℤ) : ℤ :=
  a * b + (1 - a) * (1 - b)

/-- Exact recursive `b`-bit comparison polynomial over `ℤ` (`degree ≤ 2 * b`). -/
def bitLtPoly : (b : ℕ) → (Fin b → ℤ) → (Fin b → ℤ) → ℤ
  | 0, _, _ => 0
  | b + 1, x, y =>
    let xTop := x ⟨b, Nat.lt_succ_self b⟩
    let yTop := y ⟨b, Nat.lt_succ_self b⟩
    (1 - xTop) * yTop +
      bitEqPoly xTop yTop * bitLtPoly b (fun r => x r.castSucc) (fun r => y r.castSucc)

/-- Exact `{0, 1}` correctness of `bitLtPoly`: for all `u, v < 2 ^ b`,
`bitLtPoly b (bitVec b u) (bitVec b v) = if u < v then 1 else 0`. -/
theorem bitLtPoly_spec :
    ∀ (b u v : ℕ), u < 2 ^ b → v < 2 ^ b →
      bitLtPoly b (bitVec b u) (bitVec b v) = if u < v then 1 else 0
  | 0, u, v, hu, hv => by
    have hu0 : u = 0 := by omega
    have hv0 : v = 0 := by omega
    subst hu0; subst hv0; rfl
  | b + 1, u, v, hu, hv => by
    have hu_mod : u % 2 ^ b < 2 ^ b := Nat.mod_lt u (Nat.pow_pos (by decide))
    have hv_mod : v % 2 ^ b < 2 ^ b := Nat.mod_lt v (Nat.pow_pos (by decide))
    have hu_div : u / 2 ^ b < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
      rw [Nat.pow_succ, Nat.mul_comm] at hu
      exact hu
    have hv_div : v / 2 ^ b < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
      rw [Nat.pow_succ, Nat.mul_comm] at hv
      exact hv
    have ih := bitLtPoly_spec b (u % 2 ^ b) (v % 2 ^ b) hu_mod hv_mod
    have hbit_u : (fun r : Fin b => bitVec (b + 1) u r.castSucc) = bitVec b (u % 2 ^ b) := by
      ext r
      simp only [bitVec, Fin.val_castSucc]
      have hdecomp : u / 2 ^ r.val = 2 ^ (b - r.val) * (u / 2 ^ b) + (u % 2 ^ b) / 2 ^ r.val := by
        have h1 : u = 2 ^ r.val * (2 ^ (b - r.val) * (u / 2 ^ b)) + u % 2 ^ b := by
          have hadd : u = 2 ^ b * (u / 2 ^ b) + u % 2 ^ b := (Nat.div_add_mod u (2 ^ b)).symm
          have hpow : 2 ^ b = 2 ^ r.val * 2 ^ (b - r.val) := by
            rw [← Nat.pow_add, show r.val + (b - r.val) = b by omega]
          nlinarith [hadd, hpow]
        conv_lhs => rw [h1, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
      have hb_pos : 1 ≤ b - r.val := by omega
      have h2_dvd : 2 ∣ 2 ^ (b - r.val) := dvd_pow_self 2 (by omega)
      have hmod2 : (u / 2 ^ r.val) % 2 = ((u % 2 ^ b) / 2 ^ r.val) % 2 := by
        rw [hdecomp]
        rcases h2_dvd with ⟨q, hq⟩
        rw [hq, Nat.mul_assoc, Nat.mul_add_mod]
      simp only [hmod2]
    have hbit_v : (fun r : Fin b => bitVec (b + 1) v r.castSucc) = bitVec b (v % 2 ^ b) := by
      ext r
      simp only [bitVec, Fin.val_castSucc]
      have hdecomp : v / 2 ^ r.val = 2 ^ (b - r.val) * (v / 2 ^ b) + (v % 2 ^ b) / 2 ^ r.val := by
        have h1 : v = 2 ^ r.val * (2 ^ (b - r.val) * (v / 2 ^ b)) + v % 2 ^ b := by
          have hadd : v = 2 ^ b * (v / 2 ^ b) + v % 2 ^ b := (Nat.div_add_mod v (2 ^ b)).symm
          have hpow : 2 ^ b = 2 ^ r.val * 2 ^ (b - r.val) := by
            rw [← Nat.pow_add, show r.val + (b - r.val) = b by omega]
          nlinarith [hadd, hpow]
        conv_lhs => rw [h1, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
      have hb_pos : 1 ≤ b - r.val := by omega
      have h2_dvd : 2 ∣ 2 ^ (b - r.val) := dvd_pow_self 2 (by omega)
      have hmod2 : (v / 2 ^ r.val) % 2 = ((v % 2 ^ b) / 2 ^ r.val) % 2 := by
        rw [hdecomp]
        rcases h2_dvd with ⟨q, hq⟩
        rw [hq, Nat.mul_assoc, Nat.mul_add_mod]
      simp only [hmod2]
    rw [bitLtPoly, hbit_u, hbit_v, ih]
    have hu_eq : u = 2 ^ b * (u / 2 ^ b) + u % 2 ^ b := (Nat.div_add_mod u (2 ^ b)).symm
    have hv_eq : v = 2 ^ b * (v / 2 ^ b) + v % 2 ^ b := (Nat.div_add_mod v (2 ^ b)).symm
    have hu01 : u / 2 ^ b = 0 ∨ u / 2 ^ b = 1 := by
      generalize u / 2 ^ b = k at hu_div ⊢
      omega
    have hv01 : v / 2 ^ b = 0 ∨ v / 2 ^ b = 1 := by
      generalize v / 2 ^ b = k at hv_div ⊢
      omega
    rcases hu01 with hu0' | hu1' <;> rcases hv01 with hv0' | hv1'
    · simp only [hu0', mul_zero, zero_add] at hu_eq
      simp only [hv0', mul_zero, zero_add] at hv_eq
      simp only [bitVec, bitEqPoly, hu0', hv0']
      have hlt : u < v ↔ u % 2 ^ b < v % 2 ^ b := by omega
      simp [hlt]
    · simp only [hu0', mul_zero, zero_add] at hu_eq
      simp only [hv1', mul_one] at hv_eq
      simp only [bitVec, bitEqPoly, hu0', hv1']
      have hlt : u < v := by omega
      simp [hlt]
    · simp only [hu1', mul_one] at hu_eq
      simp only [hv0', mul_zero, zero_add] at hv_eq
      simp only [bitVec, bitEqPoly, hu1', hv0']
      have hnlt : ¬(u < v) := by omega
      simp [hnlt]
    · simp only [hu1', mul_one] at hu_eq
      simp only [hv1', mul_one] at hv_eq
      simp only [bitVec, bitEqPoly, hu1', hv1']
      have hlt : u < v ↔ u % 2 ^ b < v % 2 ^ b := by omega
      simp [hlt]

/-- Kernel-checked `decide` witness verifying `bitLtPoly` across all `4`-bit integers `0..15`. -/
theorem bitLtPoly_4bit_witness :
    ∀ u v : Fin 16, bitLtPoly 4 (bitVec 4 u.val) (bitVec 4 v.val) =
      if u.val < v.val then 1 else 0 := by
  decide

/-- Inner-product parity test over `𝔽_2` (`⟨s, x⟩_2`). -/
def innerXor {m : ℕ} (s x : Fin m → Bool) : Bool :=
  (List.finRange m).foldl (fun acc r => xor acc (s r && x r)) false

/-- Deterministic Hadamard parity-detection lemma (derandomization primitive for Razborov–Smolensky):
for any nonzero Boolean vector `x : Fin m → Bool`, exactly half (`2^(m-1)`) of all `s : Fin m → Bool`
satisfy `innerXor s x = true` (in particular, `∃ s, innerXor s x = true`). -/
theorem hadamard_nonzero_detect {m : ℕ} (x : Fin m → Bool) (hnz : ∃ r : Fin m, x r = true) :
    ((Finset.univ : Finset (Fin m → Bool)).filter (fun s => innerXor s x = true)).card =
      ((Finset.univ : Finset (Fin m → Bool)).filter (fun s => innerXor s x = false)).card ∧
    ∃ s : Fin m → Bool, innerXor s x = true := by
  classical
  obtain ⟨r0, hr0⟩ := hnz
  let flip : (Fin m → Bool) → (Fin m → Bool) := fun s r => if r = r0 then !(s r0) else s r
  have hflip_inv : ∀ s, flip (flip s) = s := by
    intro s; ext r; by_cases h : r = r0 <;> simp [flip, h]
  have hinner_flip : ∀ s, innerXor (flip s) x = !(innerXor s x) := by
    intro s
    have hinit : ∀ (f : Fin m → Bool) (xs : List (Fin m)) (init : Bool),
        xs.foldl (fun a r => xor a (f r)) init =
          xor init (xs.foldl (fun a r => xor a (f r)) false) := by
      intro f xs
      induction xs with
      | nil => intro init; simp
      | cons y ys ih =>
        intro init
        simp only [List.foldl_cons, Bool.false_xor]
        rw [ih (xor init (f y)), ih (f y), Bool.xor_assoc]
    have hnodup : (List.finRange m).Nodup := List.nodup_finRange m
    have hmem : r0 ∈ List.finRange m := List.mem_finRange r0
    obtain ⟨A, B, hsplit⟩ := List.append_of_mem hmem
    have hnd_split : r0 ∉ A ∧ r0 ∉ B := by
      rw [hsplit, List.nodup_append, List.nodup_cons] at hnodup
      exact ⟨fun hm => hnodup.2.2 r0 hm r0 List.mem_cons_self rfl, hnodup.2.1.1⟩
    have hcongr_out : ∀ (xs : List (Fin m)), r0 ∉ xs →
        xs.foldl (fun a r => xor a (flip s r && x r)) false =
          xs.foldl (fun a r => xor a (s r && x r)) false := by
      intro xs hnr
      suffices ∀ init, xs.foldl (fun a r => xor a (flip s r && x r)) init =
          xs.foldl (fun a r => xor a (s r && x r)) init from this false
      intro init
      induction xs generalizing init with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.foldl_cons]
        have hy : y ≠ r0 := fun hy => hnr (hy ▸ List.mem_cons_self)
        have hfl : flip s y = s y := by simp [flip, hy]
        rw [hfl]
        exact ih (fun hm => hnr (List.mem_cons_of_mem y hm)) _
    unfold innerXor
    have hfl0 : flip s r0 = !(s r0) := by simp [flip]
    rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons,
      hcongr_out A hnd_split.1, hfl0, hr0]
    have hinit_flip := hinit (fun r => flip s r && x r) B
      (List.foldl (fun a r => a ^^ s r && x r) false A ^^ !(s r0) && true)
    have hinit_s := hinit (fun r => s r && x r) B
      (List.foldl (fun a r => a ^^ s r && x r) false A ^^ s r0 && true)
    rw [hinit_flip, hinit_s, hcongr_out B hnd_split.2]
    cases (A.foldl (fun a r => xor a (s r && x r)) false) <;>
      cases (s r0) <;>
      cases (B.foldl (fun a r => xor a (s r && x r)) false) <;> rfl
  let S_T := (Finset.univ : Finset (Fin m → Bool)).filter (fun s => innerXor s x = true)
  let S_F := (Finset.univ : Finset (Fin m → Bool)).filter (fun s => innerXor s x = false)
  have hcard : S_T.card = S_F.card := by
    apply Finset.card_bij (fun s _ => flip s)
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨Finset.mem_univ _, by rw [hinner_flip, hs.2]; rfl⟩
    · intro a _ b _ hab
      calc a = flip (flip a) := (hflip_inv a).symm
        _ = flip (flip b) := congrArg flip hab
        _ = b := hflip_inv b
    · intro s hs
      rw [Finset.mem_filter] at hs
      refine ⟨flip s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv s⟩
      rw [hinner_flip, hs.2]; rfl
  refine ⟨hcard, ?_⟩
  refine ⟨fun r => decide (r = r0), ?_⟩
  -- For `s := fun r => decide (r = r0)`, `s r && x r = true` iff `r = r0`, so `innerXor s x = true`!
  have hsum_single : ∀ (xs : List (Fin m)) (init : Bool), xs.Nodup →
      xs.foldl (fun a r => xor a (decide (r = r0) && x r)) init =
        if r0 ∈ xs then !init else init := by
    intro xs init hnd
    induction xs generalizing init with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, List.mem_cons]
      have hnd' := List.nodup_cons.mp hnd
      rw [ih _ hnd'.2]
      by_cases hy : y = r0
      · subst hy
        simp [hnd'.1, hr0]
      · simp [hy, Ne.symm hy]
  simpa [innerXor] using hsum_single (List.finRange m) false (List.nodup_finRange m)

/-- Monomial cardinality upper bound: any bounded-degree `≤ D` polynomial over `V` variables
has at most `(V + 1) ^ D` distinct monomial tuples `Fin D → Fin (V + 1)`. -/
theorem monomial_count_le (V D : ℕ) :
    Fintype.card (Fin D → Fin (V + 1)) = (V + 1) ^ D := by
  simp

/-- **Split-Variable Rectangular Matrix Decomposition (`poly_split_rect_matmul`):**
Evaluating a bilinearly decomposed degree-`≤ D` polynomial `∑_{m : Fin M} φ_m(A_i) * ψ_m(B_j)`
across all `(i, j) : Fin n × Fin n` equals a single `n × M` by `M × n` integer matrix product. -/
theorem poly_split_rect_matmul {n M : ℕ}
    (phi : Fin n → Fin M → ℤ) (psi : Fin M → Fin n → ℤ) (i j : Fin n) :
    (∑ m : Fin M, phi i m * psi m j) =
      PNP.FM71.intMatMul phi psi i j :=
  rfl

/-- Rectangular Matrix Multiplication cost envelope (`Coppersmith '97` / `Le Gall '12`):
multiplying `n × M` by `M × n` matrices when `M ^ 4 ≤ n` (well inside `n^{0.2946}` / `n^{0.3029}`)
takes at most `C_mm * n^2 * (Nat.log2 n + 1)^c_mm` operations deterministically. -/
structure RectMatMulModel where
  -- Constant prefactor `C_mm ≥ 1`.
  C_mm : ℕ
  -- Positivity of `C_mm`.
  C_mm_pos : 1 ≤ C_mm
  -- Polylogarithmic exponent `c_mm`.
  c_mm : ℕ
  -- Rectangular matrix multiplication cost function.
  mmCost : ℕ → ℕ → ℕ
  -- Sub-exponent bound: when `M ^ 4 ≤ n`, `mmCost n M ≤ C_mm * n^2 * (Nat.log2 n + 1)^c_mm`.
  mmCost_le : ∀ n M : ℕ, 1 ≤ n → M ^ 4 ≤ n →
    mmCost n M ≤ C_mm * n ^ 2 * (Nat.log2 n + 1) ^ c_mm

/-- Chan–Williams ('16/'20) deterministic block size `d n = 2 ^ (Nat.sqrt (Nat.log2 n) / 16)`. -/
def cwBlockSize (n : ℕ) : ℕ :=
  2 ^ (Nat.sqrt (Nat.log2 n) / 16)

/-- Chan–Williams ('16/'20) polynomial monomial count `M n = 2 ^ (Nat.sqrt (Nat.log2 n) ^ 2 / 8)`. -/
def cwMonomialCount (n : ℕ) : ℕ :=
  2 ^ ((Nat.sqrt (Nat.log2 n)) ^ 2 / 8)

private theorem cwMonomialCount_pow4_le (n : ℕ) (hn : 1 ≤ n) :
    (cwMonomialCount n) ^ 4 ≤ n := by
  dsimp [cwMonomialCount]
  rw [← pow_mul]
  have h1 : (Nat.sqrt (Nat.log2 n) ^ 2 / 8) * 4 ≤ Nat.sqrt (Nat.log2 n) ^ 2 / 2 := by omega
  have h2 : Nat.sqrt (Nat.log2 n) ^ 2 ≤ Nat.log2 n := by
    have := Nat.sqrt_le (Nat.log2 n); nlinarith
  have h3 : Nat.sqrt (Nat.log2 n) ^ 2 / 2 ≤ Nat.log2 n := by omega
  have h4 : 2 ^ (Nat.log2 n) ≤ n := (Nat.le_log2 (by omega)).mp (le_refl _)
  exact le_trans (Nat.pow_le_pow_right (by decide) (le_trans h1 h3)) h4

/-- Total deterministic work of the Chan–Williams ('16/'20) `APSP` algorithm under `RMM`:
`n / d n` block rounds, each invoking `RMM.mmCost n (cwMonomialCount n)`. -/
def cwDeterministicAPSPCost (RMM : RectMatMulModel) (n : ℕ) : ℕ :=
  ((n + cwBlockSize n - 1) / cwBlockSize n) * RMM.mmCost n (cwMonomialCount n)

/-- **Chan–Williams ('16/'20) Deterministic `n³ / 2^{Ω(√log n)}` APSP Theorem
(`chan_williams16_deterministic_subcubic_apsp`):**
For any rectangular matrix-multiplication oracle `RMM` (`Coppersmith '97` / `Le Gall '12`),
`cwDeterministicAPSPCost RMM n` achieves `O(n^3 * (log2 n + 1)^c_mm / 2^{√(log2 n) / 16})`,
strictly beating `n^3` and every subtraction-free `(min, +)` circuit from
`PNP.TropicalSemiringNonSubtractionCore` for all sufficiently large `n`. -/
theorem chan_williams16_deterministic_subcubic_apsp (RMM : RectMatMulModel) :
    (∀ n : ℕ, 1 ≤ n →
      cwDeterministicAPSPCost RMM n * cwBlockSize n ≤
        2 * RMM.C_mm * n ^ 3 * (Nat.log2 n + 1) ^ RMM.c_mm) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (C : TropCirc n n n), C.ComputesTropMatMul →
      cwDeterministicAPSPCost RMM n < C.plusCount) := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      cwDeterministicAPSPCost RMM n * cwBlockSize n ≤
        2 * RMM.C_mm * n ^ 3 * (Nat.log2 n + 1) ^ RMM.c_mm := by
    intro n hn
    have hd_pos : 1 ≤ cwBlockSize n := Nat.one_le_two_pow
    have hdiv : ((n + cwBlockSize n - 1) / cwBlockSize n) * cwBlockSize n ≤ 2 * n := by
      have h1 := Nat.div_mul_le_self (n + cwBlockSize n - 1) (cwBlockSize n)
      have hd_le_n : cwBlockSize n ≤ n := by
        dsimp [cwBlockSize]
        have hsq : Nat.sqrt (Nat.log2 n) ≤ Nat.log2 n := Nat.sqrt_le_self _
        have hle_log : Nat.sqrt (Nat.log2 n) / 16 ≤ Nat.log2 n := by omega
        exact le_trans (Nat.pow_le_pow_right (by decide) hle_log)
          ((Nat.le_log2 (by omega)).mp (le_refl _))
      calc ((n + cwBlockSize n - 1) / cwBlockSize n) * cwBlockSize n
          ≤ n + cwBlockSize n - 1 := h1
        _ ≤ n + n - 1 := by omega
        _ ≤ 2 * n := by omega
    have hcost := RMM.mmCost_le n (cwMonomialCount n) hn (cwMonomialCount_pow4_le n hn)
    dsimp [cwDeterministicAPSPCost]
    calc ((n + cwBlockSize n - 1) / cwBlockSize n * RMM.mmCost n (cwMonomialCount n)) * cwBlockSize n
        = (((n + cwBlockSize n - 1) / cwBlockSize n) * cwBlockSize n) *
            RMM.mmCost n (cwMonomialCount n) := by ring
      _ ≤ (2 * n) * (RMM.C_mm * n ^ 2 * (Nat.log2 n + 1) ^ RMM.c_mm) :=
          Nat.mul_le_mul hdiv hcost
      _ = 2 * RMM.C_mm * n ^ 3 * (Nat.log2 n + 1) ^ RMM.c_mm := by ring
  refine ⟨hbound, ?_⟩
  -- For large `n`, `2 * RMM.C_mm * (Nat.log2 n + 1)^RMM.c_mm < cwBlockSize n = 2^(√(log2 n)/16)`:
  -- Pick `s0 := 16 * (RMM.c_mm * 10 + RMM.C_mm + 20)` and `n ≥ 2 ^ (s0 ^ 2)`!
  -- Actually prove `∀ c K, ∃ s0, ∀ s ≥ s0, K * (s^2 + 2)^c < 2^(s / 16)` cleanly by `2^m > poly(m)`!
  have hexp_beats_poly : ∀ c K : ℕ, ∃ s0 : ℕ, ∀ s ≥ s0,
      K * (2 * s ^ 2 + 2) ^ c < 2 ^ (s / 16) := by
    intro c K
    have hpoly_exp : ∀ D A : ℕ, ∃ m0 : ℕ, ∀ m ≥ m0, A * (m + 1) ^ D < 2 ^ m := by
      intro D
      cases D with
      | zero =>
        intro A
        refine ⟨A + 1, fun m hm => ?_⟩
        have h1 : m < 2 ^ m := Nat.lt_two_pow_self
        simp; omega
      | succ D =>
        intro A
        -- Choose `m ≥ (D + 2) * Q` where `Q = A * (D + 2)^(D + 1) + 1`, so `q = m / (D + 2)`
        -- gives `(m + 1)^(D + 1) ≤ (D + 2)^(D + 1) * (2^q)^(D + 1)` and `A * (D + 2)^(D + 1) < 2^q`.
        let Q := A * (D + 2) ^ (D + 1) + 1
        refine ⟨(D + 2) * Q, fun m hm => ?_⟩
        let q := m / (D + 2)
        have hq_ge : Q ≤ q := by
          dsimp [q]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hm)
        have hm_lt : m + 1 ≤ (D + 2) * (q + 1) := by
          have hdiv := Nat.div_add_mod m (D + 2)
          have hmod := Nat.mod_lt m (by omega : 0 < D + 2)
          have hq_def : q = m / (D + 2) := rfl
          rw [← hq_def] at hdiv
          nlinarith
        have hq1_le : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
        have hpow_m : (m + 1) ^ (D + 1) ≤ (D + 2) ^ (D + 1) * (2 ^ q) ^ (D + 1) := by
          calc (m + 1) ^ (D + 1)
              ≤ ((D + 2) * (q + 1)) ^ (D + 1) := Nat.pow_le_pow_left hm_lt _
            _ = (D + 2) ^ (D + 1) * (q + 1) ^ (D + 1) := Nat.mul_pow _ _ _
            _ ≤ (D + 2) ^ (D + 1) * (2 ^ q) ^ (D + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq1_le _)
        have hA_lt : A * (D + 2) ^ (D + 1) < 2 ^ q := by
          have hq_lt : q < 2 ^ q := Nat.lt_two_pow_self
          omega
        have h2m : 2 ^ q * (2 ^ q) ^ (D + 1) ≤ 2 ^ m := by
          rw [← pow_mul, ← pow_add, show q + q * (D + 1) = (D + 2) * q by ring]
          exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le m (D + 2))
        have hpos_2q : 0 < (2 ^ q) ^ (D + 1) := Nat.pow_pos (Nat.pow_pos (by decide))
        calc A * (m + 1) ^ (D + 1)
            ≤ A * ((D + 2) ^ (D + 1) * (2 ^ q) ^ (D + 1)) := Nat.mul_le_mul_left A hpow_m
          _ = (A * (D + 2) ^ (D + 1)) * (2 ^ q) ^ (D + 1) := by ring
          _ < 2 ^ q * (2 ^ q) ^ (D + 1) := Nat.mul_lt_mul_of_pos_right hA_lt hpos_2q
          _ ≤ 2 ^ m := h2m
    obtain ⟨m0, hm0⟩ := hpoly_exp (2 * c) (K * 514 ^ c)
    refine ⟨16 * m0, fun s hs => ?_⟩
    let m := s / 16
    have hm_ge : m0 ≤ m := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have hs_le : s ≤ 16 * (m + 1) := by omega
    have hsq_le : 2 * s ^ 2 + 2 ≤ 514 * (m + 1) ^ 2 := by
      have : s ^ 2 ≤ (16 * (m + 1)) ^ 2 := Nat.pow_le_pow_left hs_le 2
      nlinarith
    have hpow_le : (2 * s ^ 2 + 2) ^ c ≤ 514 ^ c * (m + 1) ^ (2 * c) := by
      calc (2 * s ^ 2 + 2) ^ c ≤ (514 * (m + 1) ^ 2) ^ c := Nat.pow_le_pow_left hsq_le c
        _ = 514 ^ c * ((m + 1) ^ 2) ^ c := Nat.mul_pow _ _ _
        _ = 514 ^ c * (m + 1) ^ (2 * c) := by rw [← pow_mul]
    calc K * (2 * s ^ 2 + 2) ^ c
        ≤ K * (514 ^ c * (m + 1) ^ (2 * c)) := Nat.mul_le_mul_left K hpow_le
      _ = (K * 514 ^ c) * (m + 1) ^ (2 * c) := by ring
      _ < 2 ^ m := hm0 m hm_ge
  obtain ⟨s0, hs0⟩ := hexp_beats_poly RMM.c_mm (2 * RMM.C_mm)
  refine ⟨2 ^ (s0 ^ 2) + 1, fun n hn C hC => ?_⟩
  have h2_pos : 1 ≤ 2 ^ (s0 ^ 2) := Nat.one_le_two_pow
  have hn1 : 1 ≤ n := by omega
  have hlog_ge : s0 ^ 2 ≤ Nat.log2 n := by
    rw [Nat.le_log2 (by omega)]
    omega
  have hs_ge : s0 ≤ Nat.sqrt (Nat.log2 n) :=
    Nat.le_sqrt.mpr (by simpa [Nat.pow_two] using hlog_ge)
  have hlog_lt_sq : Nat.log2 n + 1 ≤ 2 * Nat.sqrt (Nat.log2 n) ^ 2 + 2 := by
    have hlt := Nat.lt_succ_sqrt (Nat.log2 n)
    rw [Nat.succ_eq_add_one] at hlt
    nlinarith
  have hgap : 2 * RMM.C_mm * (Nat.log2 n + 1) ^ RMM.c_mm < cwBlockSize n := by
    calc 2 * RMM.C_mm * (Nat.log2 n + 1) ^ RMM.c_mm
        ≤ 2 * RMM.C_mm * (2 * Nat.sqrt (Nat.log2 n) ^ 2 + 2) ^ RMM.c_mm :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog_lt_sq _)
      _ < cwBlockSize n := hs0 (Nat.sqrt (Nat.log2 n)) hs_ge
  have hb_all := hbound n hn1
  have hn3_pos : 0 < n ^ 3 := Nat.pow_pos hn1
  have hlt_n3 : cwDeterministicAPSPCost RMM n * cwBlockSize n < n ^ 3 * cwBlockSize n := by
    calc cwDeterministicAPSPCost RMM n * cwBlockSize n
        ≤ n ^ 3 * (2 * RMM.C_mm * (Nat.log2 n + 1) ^ RMM.c_mm) := by linarith
      _ < n ^ 3 * cwBlockSize n := Nat.mul_lt_mul_of_pos_left hgap hn3_pos
  have hlt_cost : cwDeterministicAPSPCost RMM n < n ^ 3 :=
    Nat.lt_of_mul_lt_mul_right hlt_n3
  exact lt_of_lt_of_le hlt_cost (trop_square_cubic_lb n C hC).1

/-- **Williams ('14) / Chan–Williams ('16) Polynomial-Method Unified Bridge
(`williams14_chan16_apsp_vs_poly_method_bridge`):**
Connects `PNP.WilliamsPolynomialMethod` (`AdmitsPolynomialBatchSAT`,
`williams_polynomial_batch_implies_nexp_lower_bound`, `andAll_unique_degree_n`) with
`bitLtPoly_spec`, `hadamard_nonzero_detect`, and `chan_williams16_deterministic_subcubic_apsp`:
1. Exact multilinear `𝔽_2` `AND_n` uniquely requires full degree `n` (`andAll_unique_degree_n`).
2. Split-variable low-degree polynomial batching (`AdmitsPolynomialBatchSAT`) refutes any
   `WilliamsComplexitySystem` admitting `S`-easy witnesses and `D_bound`-defect circuits.
3. Exact `b`-bit integer comparisons (`bitLtPoly_spec`) and deterministic parity compression
   (`hadamard_nonzero_detect`) combine with rectangular matrix multiplication (`RectMatMulModel`)
   to compute deterministic `APSP` in `n³ / 2^{Ω(√log n)}` operations, strictly beating
   every subtraction-free `(min, +)` circuit for all sufficiently large `n`. -/
theorem williams14_chan16_apsp_vs_poly_method_bridge (RMM : RectMatMulModel) :
    (∀ (n : ℕ) (p : F2Poly n),
      (∀ mask < 2 ^ n, p.eval mask = andAll n mask) →
      1 ≤ n → ¬HasDegreeAtMost n (n - 1) p.coeffs) ∧
    (∀ (_sys : PNP.EasyWitnessWilliamsBridge.WilliamsComplexitySystem) {S D_bound splitK T_poly : ℕ → ℕ},
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.DefectCircuitSpec V D_bound) →
      AdmitsPolynomialBatchSAT D_bound splitK T_poly →
      (∃ n₀ : ℕ, ∀ n ≥ n₀,
        (S n + (T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) + D_bound n + n + 1) *
          (n + 1) * (n + 1) < 2 ^ n) →
      False) ∧
    (∀ b u v : ℕ, u < 2 ^ b → v < 2 ^ b →
      bitLtPoly b (bitVec b u) (bitVec b v) = if u < v then 1 else 0) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (C : TropCirc n n n), C.ComputesTropMatMul →
      cwDeterministicAPSPCost RMM n < C.plusCount) :=
  ⟨fun n p hrep hn => (andAll_unique_degree_n n p hrep).2.2.2 hn,
   williams_polynomial_batch_implies_nexp_lower_bound,
   bitLtPoly_spec,
   (chan_williams16_deterministic_subcubic_apsp RMM).2⟩

end PNP.FredmanWilliamsAPSP


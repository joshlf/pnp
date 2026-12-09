/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PNP.Boppana97AC0AvgSensTheorem

/-!
# Criticality of Boolean Functions, Analytic Inequalities, and Fourier Tail Bounds (Rossman 2019)

This module develops the foundational criticality calculus of Benjamin Rossman, *Criticality of
Regular Formulas*, 34th Computational Complexity Conference (CCC 2019), LIPIcs Vol. 137,
pp. 1:1–1:28 (`doi:10.4230/LIPIcs.CCC.2019.1`), covering Sections 1, 2, and 3 (Theorem 14(3)–(4)
and Proposition 15) with all primary-text errata formally repaired and witnessed.

## Main Results

1. **Decision-Tree Size, Depth, Fourier Degree, and Criticality (`Section 1`, Definition 1 & §1.1):**
   - `dtreeLeafCount`, `dtreeNoDupPath`, `dtreePrune`, `dtDepth`, `dtSize`, `fourierDeg`, and
     `fourierDeg_le_dtDepth`.
   - `restrictProb`, `restrictExpect`, and `IsCritical f lam`:
     `1 ≤ lam ∧ ∀ p ∈ [0, 1], ∀ t : ℕ, Pr_{ρ ~ R_p}[t ≤ dtDepth (f|_ρ)] ≤ (p * lam) ^ t`.
   - Exact baseline bounds (§1.1(1)–(3)): every `n`-variable function (`1 ≤ n`) is `n`-critical,
     every depth-`k` function (`1 ≤ k`) satisfies `Pr[t ≤ dtDepth(f|_ρ)] ≤ 2^{t-1} p^t C(k, t)`
     and is `k`-critical, `PARITY_n` has criticality exactly `n`, and every `lam`-critical
     function satisfies `avgSens f ≤ lam`.
2. **Analytic Inequalities (`Section 2`, Lemmas 9–12):**
   - **Lemma 9** (`lemma9_neg_binom_hasSum`, `lemma9_neg_binom_partial_le`): exact negative-binomial
     series `∑' k, (1 - ε)^{k + s} C(k + s - 1, s - 1) = ((1 - ε) / ε)^s`.
   - **Lemma 10** (`lemma10_log_product_ineq`) and **Lemma 11** (`lemma11_prod_log_add_one`):
     weighted AM–GM product inequalities for `∏ (ln m_i + 1)`.
   - **Repaired Lemma 12** (`lemma12_convexity_subdist`): generalized to `t : I → ℝ≥0` (required
     when width-1 terms yield `ln 2 < 7/10 < 1`, witnessed in `log_two_lt_one_witness`) with an
     explicit upper bound `1 ≤ M` on `∑ exp(t i) * μ i` (and a counterexample showing the unguarded
     `∑ exp(t i) * μ i < 1` case fails).
3. **Fourier Degree Tail and Exponential Fourier `L₂` Tail (`Section 3`, Theorem 14(3)–(4)):**
   - Exact coordinate-factoring moment identity `restrictExpect_fourier_exp_moment` for
     `𝔼_{ρ ~ R_p}[∑_T c^{|T|} (f|_ρ)̂(T)²] = ∑_S f̂(S)² (1 + p(c - 1))^{|S|}`.
   - Sharp exponential Fourier tail `rossman19_theorem14_fourier_tail_sharp`:
     `W^{≥ k}[f] ≤ 2 (1 + 1 / (2 λ))^{-k}`, and repaired Linial–Mansour–Nisan bound
     `rossman19_theorem14_fourier_tail_lmn`: `W^{≥ k}[f] ≤ 2 exp(-k / (e λ)) ≤ 2e exp(-k / (e λ))`.
   - Exact refutation `rossman19_thm14_lmn_printed_bound_refutation` of the printed `-k / λ`
     exponent at `λ = 2, k = 10` (`1/15 > 2e · e^{-5}`).
4. **Sequential Restriction Coupling and Repaired Proposition 15 (`Section 3`):**
   - Compositional restriction refinement `refineRestr` with exact `R_{p * q}` marginal identities
     (`restrictExpect_refineRestr`, `restrictProb_refineRestr`).
   - Repaired Proposition 15 (`rossman19_prop15_repaired`) under the tail hypothesis
     `Pr_{R_q}[k ≤ dtDepth(f|_ρ)] ≤ (1 - ε)^k` via finite summation by parts and Lemma 9.
   - Exact refutations of both defects in the printed Proposition 15: point-mass counterexample
     `rossman19_prop15_point_mass_refutation` (`PARITY_{200}` at `q = 1/2, ε = 1/40`) and
     negative-binomial summation witness `rossman19_prop15_sum_error_witness` (`90 ≠ 10`).
-/

set_option autoImplicit false

namespace PNP.Rossman19CriticalityCore

open scoped BigOperators
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97AC0AvgSensTheorem

/-! ## Section 1: Decision-Tree Depth/Size, Fourier Degree, and Criticality (`Def. 1`, `§1.1`) -/

/-- Number of leaves of a binary decision tree `DTree n`. -/
def dtreeLeafCount {n : ℕ} : DTree n → ℕ
  | .leaf _ => 1
  | .branch _ lo hi => dtreeLeafCount lo + dtreeLeafCount hi

/-- Every decision tree has at least one leaf. -/
theorem one_le_dtreeLeafCount {n : ℕ} : ∀ t : DTree n, 1 ≤ dtreeLeafCount t
  | .leaf _ => Nat.le_refl 1
  | .branch _ lo _ => (one_le_dtreeLeafCount lo).trans (Nat.le_add_right _ _)

/-- Leaf count is bounded by `2 ^ depth`. -/
theorem dtreeLeafCount_le_two_pow_depth {n : ℕ} :
    ∀ t : DTree n, dtreeLeafCount t ≤ 2 ^ t.depth
  | .leaf _ => by simp [dtreeLeafCount, DTree.depth]
  | .branch _ lo hi => by
      simp only [dtreeLeafCount, DTree.depth]
      have h1 : dtreeLeafCount lo ≤ 2 ^ max lo.depth hi.depth :=
        (dtreeLeafCount_le_two_pow_depth lo).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_max_left _ _))
      have h2 : dtreeLeafCount hi ≤ 2 ^ max lo.depth hi.depth :=
        (dtreeLeafCount_le_two_pow_depth hi).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_max_right _ _))
      rw [Nat.add_comm 1, pow_succ]
      omega

/-- Restriction never increases decision-tree leaf count. -/
theorem dtreeLeafCount_restrict_le {n : ℕ} (ρ : Restriction n) :
    ∀ t : DTree n, dtreeLeafCount (t.restrict ρ) ≤ dtreeLeafCount t
  | .leaf _ => Nat.le_refl 1
  | .branch v lo hi => by
      simp only [DTree.restrict, dtreeLeafCount]
      cases ρ v with
      | none =>
          simp only [dtreeLeafCount]
          exact Nat.add_le_add (dtreeLeafCount_restrict_le ρ lo) (dtreeLeafCount_restrict_le ρ hi)
      | some b =>
          cases b
          · exact (dtreeLeafCount_restrict_le ρ lo).trans (Nat.le_add_right _ _)
          · exact (dtreeLeafCount_restrict_le ρ hi).trans (Nat.le_add_left _ _)

/-- Set of variable indices queried anywhere in a decision tree `DTree n`. -/
def dtreeVars {n : ℕ} : DTree n → Finset (Fin n)
  | .leaf _ => ∅
  | .branch v lo hi => insert v (dtreeVars lo ∪ dtreeVars hi)

/-- A decision tree has `dtreeNoDupPath` if no variable is queried twice on any root-to-leaf
branch (matching Definition 8 of Rossman 2019). -/
def dtreeNoDupPath {n : ℕ} : DTree n → Prop
  | .leaf _ => True
  | .branch v lo hi =>
      v ∉ dtreeVars lo ∧ v ∉ dtreeVars hi ∧ dtreeNoDupPath lo ∧ dtreeNoDupPath hi

/-- Restricting a `DTree n` by `ρ` removes every variable fixed by `ρ` from `dtreeVars`. -/
theorem dtreeVars_restrict_subset {n : ℕ} (ρ : Restriction n) :
    ∀ (t : DTree n) (w : Fin n), w ∈ dtreeVars (t.restrict ρ) → w ∈ dtreeVars t ∧ ρ w = none
  | .leaf _, _, hw => by simp [DTree.restrict, dtreeVars] at hw
  | .branch v lo hi, w, hw => by
      simp only [DTree.restrict] at hw
      cases hρ : ρ v with
      | none =>
          rw [hρ] at hw
          simp only [dtreeVars, Finset.mem_insert, Finset.mem_union] at hw ⊢
          rcases hw with rfl | hlo | hhi
          · exact ⟨Or.inl rfl, hρ⟩
          · obtain ⟨hm, hnone⟩ := dtreeVars_restrict_subset ρ lo w hlo
            exact ⟨Or.inr (Or.inl hm), hnone⟩
          · obtain ⟨hm, hnone⟩ := dtreeVars_restrict_subset ρ hi w hhi
            exact ⟨Or.inr (Or.inr hm), hnone⟩
      | some b =>
          rw [hρ] at hw
          cases b with
          | false =>
              obtain ⟨hm, hnone⟩ := dtreeVars_restrict_subset ρ lo w hw
              exact ⟨by simp [dtreeVars, hm], hnone⟩
          | true =>
              obtain ⟨hm, hnone⟩ := dtreeVars_restrict_subset ρ hi w hw
              exact ⟨by simp [dtreeVars, hm], hnone⟩

/-- Updating a restriction at a coordinate `v ∉ dtreeVars t` does not change `t.restrict`. -/
theorem dtree_restrict_update_of_notMem_vars {n : ℕ} (ρ : Restriction n) {v : Fin n}
    (o : Option Bool) : ∀ (t : DTree n), v ∉ dtreeVars t →
      t.restrict (Function.update ρ v o) = t.restrict ρ
  | .leaf _, _ => rfl
  | .branch w lo hi, hnot => by
      simp only [dtreeVars, Finset.mem_insert, Finset.mem_union, not_or] at hnot
      obtain ⟨hvw, hlo, hhi⟩ := hnot
      have hwne : w ≠ v := Ne.symm hvw
      simp only [DTree.restrict, Function.update_of_ne hwne]
      cases ρ w with
      | none =>
          rw [dtree_restrict_update_of_notMem_vars ρ o lo hlo,
            dtree_restrict_update_of_notMem_vars ρ o hi hhi]
      | some b =>
          cases b
          · exact dtree_restrict_update_of_notMem_vars ρ o lo hlo
          · exact dtree_restrict_update_of_notMem_vars ρ o hi hhi

/-- Prune duplicate variable queries along every root-to-leaf path, indexed by a size fuel `s`. -/
def dtreePruneAux {n : ℕ} : ℕ → DTree n → DTree n
  | 0, t => t
  | _ + 1, .leaf b => .leaf b
  | s + 1, .branch v lo hi =>
      let lo' := lo.restrict (fun i => if i = v then some false else none)
      let hi' := hi.restrict (fun i => if i = v then some true else none)
      .branch v (dtreePruneAux s lo') (dtreePruneAux s hi')

/-- Prune duplicate queries from a decision tree `t`. -/
def dtreePrune {n : ℕ} (t : DTree n) : DTree n :=
  dtreePruneAux t.size t

/-- Variables of `dtreePruneAux` form a subset of `dtreeVars t`. -/
private theorem dtreeVars_pruneAux_subset {n : ℕ} :
    ∀ (s : ℕ) (t : DTree n) (w : Fin n), w ∈ dtreeVars (dtreePruneAux s t) → w ∈ dtreeVars t
  | 0, _, _, hw => hw
  | _ + 1, .leaf _, _, hw => hw
  | s + 1, .branch v lo hi, w, hw => by
      simp only [dtreePruneAux, dtreeVars, Finset.mem_insert, Finset.mem_union] at hw ⊢
      rcases hw with rfl | hlo | hhi
      · exact Or.inl rfl
      · have hm := dtreeVars_pruneAux_subset s _ w hlo
        exact Or.inr (Or.inl (dtreeVars_restrict_subset _ lo w hm).1)
      · have hm := dtreeVars_pruneAux_subset s _ w hhi
        exact Or.inr (Or.inr (dtreeVars_restrict_subset _ hi w hm).1)

/-- `dtreePruneAux` produces a `dtreeNoDupPath` tree whenever `t.size ≤ s`. -/
private theorem dtreeNoDupPath_pruneAux {n : ℕ} :
    ∀ (s : ℕ) (t : DTree n), t.size ≤ s → dtreeNoDupPath (dtreePruneAux s t)
  | 0, .leaf _, hs => by simp [DTree.size] at hs
  | 0, .branch _ _ _, hs => by simp [DTree.size] at hs
  | _ + 1, .leaf _, _ => trivial
  | s + 1, .branch v lo hi, hs => by
      simp only [DTree.size] at hs
      let ρ0 : Restriction n := fun i => if i = v then some false else none
      let ρ1 : Restriction n := fun i => if i = v then some true else none
      have hs0 : (lo.restrict ρ0).size ≤ s := (DTree.size_restrict_le ρ0 lo).trans (by omega)
      have hs1 : (hi.restrict ρ1).size ≤ s := (DTree.size_restrict_le ρ1 hi).trans (by omega)
      refine ⟨?_, ?_, dtreeNoDupPath_pruneAux s _ hs0, dtreeNoDupPath_pruneAux s _ hs1⟩
      · intro hv
        have h := (dtreeVars_restrict_subset ρ0 lo v (dtreeVars_pruneAux_subset s _ v hv)).2
        simp [ρ0] at h
      · intro hv
        have h := (dtreeVars_restrict_subset ρ1 hi v (dtreeVars_pruneAux_subset s _ v hv)).2
        simp [ρ1] at h

/-- `dtreePruneAux` preserves semantics. -/
private theorem eval_dtreePruneAux {n : ℕ} :
    ∀ (s : ℕ) (t : DTree n) (x : Fin n → Bool), (dtreePruneAux s t).eval x = t.eval x
  | 0, _, _ => rfl
  | _ + 1, .leaf _, _ => rfl
  | s + 1, .branch v lo hi, x => by
      simp only [dtreePruneAux, DTree.eval]
      cases hxv : x v with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eval_dtreePruneAux s, DTree.eval_restrict]
          congr 1; funext i; by_cases hi' : i = v
          · subst hi'; simp [completeAssign, hxv]
          · simp [completeAssign, hi']
      | true =>
          simp only [↓reduceIte]
          rw [eval_dtreePruneAux s, DTree.eval_restrict]
          congr 1; funext i; by_cases hi' : i = v
          · subst hi'; simp [completeAssign, hxv]
          · simp [completeAssign, hi']

/-- `dtreePruneAux` never increases depth. -/
private theorem depth_dtreePruneAux_le {n : ℕ} :
    ∀ (s : ℕ) (t : DTree n), (dtreePruneAux s t).depth ≤ t.depth
  | 0, _ => Nat.le_refl _
  | _ + 1, .leaf _ => Nat.le_refl 0
  | s + 1, .branch v lo hi => by
      simp only [dtreePruneAux, DTree.depth]
      let ρ0 : Restriction n := fun i => if i = v then some false else none
      let ρ1 : Restriction n := fun i => if i = v then some true else none
      have h1 := (depth_dtreePruneAux_le s (lo.restrict ρ0)).trans (DTree.depth_restrict_le ρ0 lo)
      have h2 := (depth_dtreePruneAux_le s (hi.restrict ρ1)).trans (DTree.depth_restrict_le ρ1 hi)
      dsimp only [ρ0, ρ1] at h1 h2
      omega

/-- `dtreePruneAux` never increases leaf count. -/
private theorem leafCount_dtreePruneAux_le {n : ℕ} :
    ∀ (s : ℕ) (t : DTree n), dtreeLeafCount (dtreePruneAux s t) ≤ dtreeLeafCount t
  | 0, _ => Nat.le_refl _
  | _ + 1, .leaf _ => Nat.le_refl 1
  | s + 1, .branch v lo hi => by
      simp only [dtreePruneAux, dtreeLeafCount]
      let ρ0 : Restriction n := fun i => if i = v then some false else none
      let ρ1 : Restriction n := fun i => if i = v then some true else none
      exact Nat.add_le_add
        ((leafCount_dtreePruneAux_le s (lo.restrict ρ0)).trans (dtreeLeafCount_restrict_le ρ0 lo))
        ((leafCount_dtreePruneAux_le s (hi.restrict ρ1)).trans (dtreeLeafCount_restrict_le ρ1 hi))

/-- `dtreePrune t` satisfies `dtreeNoDupPath`, preserves `eval`, and never increases `depth`
or `dtreeLeafCount`. -/
theorem dtreePrune_spec {n : ℕ} (t : DTree n) :
    dtreeNoDupPath (dtreePrune t) ∧ (dtreePrune t).eval = t.eval ∧
      (dtreePrune t).depth ≤ t.depth ∧ dtreeLeafCount (dtreePrune t) ≤ dtreeLeafCount t :=
  ⟨dtreeNoDupPath_pruneAux t.size t (Nat.le_refl _),
   funext (eval_dtreePruneAux t.size t),
   depth_dtreePruneAux_le t.size t,
   leafCount_dtreePruneAux_le t.size t⟩

/-- Build a complete decision tree querying a list of coordinates in order and returning `f` at
the leaves. -/
def queryListTree {n : ℕ} : List (Fin n) → ((Fin n → Bool) → Bool) → DTree n
  | [], f => .leaf (f (fun _ => false))
  | v :: vs, f =>
      .branch v (queryListTree vs (fixCoord f v false)) (queryListTree vs (fixCoord f v true))

/-- Depth of `queryListTree vs f` equals `vs.length`. -/
theorem queryListTree_depth {n : ℕ} :
    ∀ (vs : List (Fin n)) (f : (Fin n → Bool) → Bool), (queryListTree vs f).depth = vs.length
  | [], _ => rfl
  | _ :: vs, _ => by simp [queryListTree, DTree.depth, queryListTree_depth vs]; omega

/-- Leaf count of `queryListTree vs f` equals `2 ^ vs.length`. -/
theorem queryListTree_leafCount {n : ℕ} :
    ∀ (vs : List (Fin n)) (f : (Fin n → Bool) → Bool),
      dtreeLeafCount (queryListTree vs f) = 2 ^ vs.length
  | [], _ => rfl
  | _ :: vs, _ => by
      simp [queryListTree, dtreeLeafCount, queryListTree_leafCount vs, pow_succ']
      omega

/-- If `f` depends only on coordinates in `vs`, then `queryListTree vs f` computes `f`. -/
theorem queryListTree_eval {n : ℕ} :
    ∀ (vs : List (Fin n)) (f : (Fin n → Bool) → Bool),
      (∀ x y : Fin n → Bool, (∀ v ∈ vs, x v = y v) → f x = f y) →
      ∀ x : Fin n → Bool, (queryListTree vs f).eval x = f x
  | [], f, hdep, x => hdep (fun _ => false) x (by simp)
  | v :: vs, f, hdep, x => by
      simp only [queryListTree, DTree.eval]
      cases hxv : x v with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [queryListTree_eval vs (fixCoord f v false)]
          · unfold fixCoord
            congr 1; funext j; by_cases hj : j = v
            · subst hj; simp [hxv]
            · simp [hj]
          · intro y z hyz
            apply hdep; intro w hw
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · simp
            · by_cases hwv : w = v
              · subst hwv; simp
              · simp [hwv, hyz w hw]
      | true =>
          simp only [↓reduceIte]
          rw [queryListTree_eval vs (fixCoord f v true)]
          · unfold fixCoord
            congr 1; funext j; by_cases hj : j = v
            · subst hj; simp [hxv]
            · simp [hj]
          · intro y z hyz
            apply hdep; intro w hw
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · simp
            · by_cases hwv : w = v
              · subst hwv; simp
              · simp [hwv, hyz w hw]

/-- Full decision tree computing any Boolean function `f : (Fin n → Bool) → Bool` at depth `n`
and leaf count `2 ^ n`. -/
def fullDTree {n : ℕ} (f : (Fin n → Bool) → Bool) : DTree n :=
  queryListTree (List.finRange n) f

/-- `fullDTree f` computes `f`. -/
theorem fullDTree_eval {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (fullDTree f).eval x = f x := by
  apply queryListTree_eval
  intro y z hyz
  congr 1; funext i
  exact hyz i (List.mem_finRange i)

/-- Depth of `fullDTree f` equals `n`. -/
theorem fullDTree_depth {n : ℕ} (f : (Fin n → Bool) → Bool) : (fullDTree f).depth = n := by
  simp [fullDTree, queryListTree_depth]

/-- Leaf count of `fullDTree f` equals `2 ^ n`. -/
theorem fullDTree_leafCount {n : ℕ} (f : (Fin n → Bool) → Bool) :
    dtreeLeafCount (fullDTree f) = 2 ^ n := by
  simp [fullDTree, queryListTree_leafCount]

/-- Existence witness for minimum decision-tree depth. -/
theorem exists_dtree_depth {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ d : ℕ, ∃ t : DTree n, t.eval = f ∧ t.depth ≤ d :=
  ⟨n, fullDTree f, funext (fullDTree_eval f), le_of_eq (fullDTree_depth f)⟩

/-- Existence witness for minimum decision-tree leaf count. -/
theorem exists_dtree_size {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ s : ℕ, ∃ t : DTree n, t.eval = f ∧ dtreeLeafCount t ≤ s :=
  ⟨2 ^ n, fullDTree f, funext (fullDTree_eval f), le_of_eq (fullDTree_leafCount f)⟩

/-- Minimum decision-tree depth `DTdepth(f)` of a Boolean function `f`. -/
noncomputable def dtDepth {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  by classical exact Nat.find (exists_dtree_depth f)

/-- Minimum decision-tree size (leaf count) `DTsize(f)` of a Boolean function `f`. -/
noncomputable def dtSize {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  by classical exact Nat.find (exists_dtree_size f)

/-- There exists a `dtreeNoDupPath` decision tree computing `f` with depth at most `dtDepth f`. -/
theorem exists_dtree_of_dtDepth {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ t : DTree n, dtreeNoDupPath t ∧ t.eval = f ∧ t.depth ≤ dtDepth f := by
  classical
  obtain ⟨t, ht, hd⟩ := Nat.find_spec (exists_dtree_depth f)
  obtain ⟨hnd, hev, hdep, _⟩ := dtreePrune_spec t
  exact ⟨dtreePrune t, hnd, hev.trans ht, hdep.trans hd⟩

/-- Every decision tree computing `f` has depth at least `dtDepth f`. -/
theorem dtDepth_le_of_eval {n : ℕ} {f : (Fin n → Bool) → Bool} {t : DTree n} (ht : t.eval = f) :
    dtDepth f ≤ t.depth := by
  classical
  exact Nat.find_min' (exists_dtree_depth f) ⟨t, ht, Nat.le_refl _⟩

/-- `dtDepth f ≤ n` for every `f : (Fin n → Bool) → Bool`. -/
theorem dtDepth_le_n {n : ℕ} (f : (Fin n → Bool) → Bool) : dtDepth f ≤ n := by
  have h := dtDepth_le_of_eval (funext (fullDTree_eval f))
  rwa [fullDTree_depth] at h

/-- There exists a `dtreeNoDupPath` decision tree computing `f` with leaf count at most
`dtSize f`. -/
theorem exists_dtree_of_dtSize {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ t : DTree n, dtreeNoDupPath t ∧ t.eval = f ∧ dtreeLeafCount t ≤ dtSize f := by
  classical
  obtain ⟨t, ht, hs⟩ := Nat.find_spec (exists_dtree_size f)
  obtain ⟨hnd, hev, _, hlc⟩ := dtreePrune_spec t
  exact ⟨dtreePrune t, hnd, hev.trans ht, hlc.trans hs⟩

/-- Every decision tree computing `f` has leaf count at least `dtSize f`. -/
theorem dtSize_le_of_eval {n : ℕ} {f : (Fin n → Bool) → Bool} {t : DTree n} (ht : t.eval = f) :
    dtSize f ≤ dtreeLeafCount t := by
  classical
  exact Nat.find_min' (exists_dtree_size f) ⟨t, ht, Nat.le_refl _⟩

/-- `1 ≤ dtSize f`. -/
theorem one_le_dtSize {n : ℕ} (f : (Fin n → Bool) → Bool) : 1 ≤ dtSize f := by
  obtain ⟨t, _, _, ht⟩ := exists_dtree_of_dtSize f
  exact (one_le_dtreeLeafCount t).trans ht

/-- `dtSize f ≤ 2 ^ n`. -/
theorem dtSize_le_two_pow_n {n : ℕ} (f : (Fin n → Bool) → Bool) : dtSize f ≤ 2 ^ n := by
  have h := dtSize_le_of_eval (funext (fullDTree_eval f))
  rwa [fullDTree_leafCount] at h

/-- `dtSize f ≤ 2 ^ dtDepth f`. -/
theorem dtSize_le_two_pow_dtDepth {n : ℕ} (f : (Fin n → Bool) → Bool) :
    dtSize f ≤ 2 ^ dtDepth f := by
  obtain ⟨t, _, ht, hd⟩ := exists_dtree_of_dtDepth f
  exact (dtSize_le_of_eval ht).trans
    ((dtreeLeafCount_le_two_pow_depth t).trans (Nat.pow_le_pow_right (by norm_num) hd))

/-- `dtDepth f = 0` iff `f` is constant. -/
theorem dtDepth_eq_zero_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    dtDepth f = 0 ↔ ∃ b : Bool, ∀ x, f x = b := by
  constructor
  · intro h0
    obtain ⟨t, _, ht, hd⟩ := exists_dtree_of_dtDepth f
    rw [h0] at hd
    cases t with
    | leaf b => exact ⟨b, fun x => by rw [← ht]; rfl⟩
    | branch _ _ _ => simp [DTree.depth] at hd
  · rintro ⟨b, hb⟩
    have hle : dtDepth f ≤ (DTree.leaf b : DTree n).depth :=
      dtDepth_le_of_eval (funext fun x => (hb x).symm)
    simpa [DTree.depth] using hle

/-- Pointwise agreement preserves `dtDepth`. -/
theorem dtDepth_congr {n : ℕ} {f g : (Fin n → Bool) → Bool} (h : ∀ x, f x = g x) :
    dtDepth f = dtDepth g := by
  have hfg : f = g := funext h; subst hfg; rfl

/-- Pointwise agreement preserves `dtSize`. -/
theorem dtSize_congr {n : ℕ} {f g : (Fin n → Bool) → Bool} (h : ∀ x, f x = g x) :
    dtSize f = dtSize g := by
  have hfg : f = g := funext h; subst hfg; rfl

/-- Negating a Boolean function preserves `dtDepth`. -/
theorem dtDepth_neg {n : ℕ} (f : (Fin n → Bool) → Bool) :
    dtDepth (fun x => !f x) = dtDepth f := by
  apply le_antisymm
  · obtain ⟨t, _, ht, hd⟩ := exists_dtree_of_dtDepth f
    have hneg : t.neg.eval = fun x => !f x := by funext x; rw [DTree.eval_neg, ht]
    exact (dtDepth_le_of_eval hneg).trans (by rw [DTree.depth_neg]; exact hd)
  · obtain ⟨t, _, ht, hd⟩ := exists_dtree_of_dtDepth (fun x => !f x)
    have hneg : t.neg.eval = f := by funext x; rw [DTree.eval_neg, ht, Bool.not_not]
    exact (dtDepth_le_of_eval hneg).trans (by rw [DTree.depth_neg]; exact hd)

/-- Live (unrestricted `*`) variable set `Stars(ρ)` of a restriction `ρ`. -/
def stars {n : ℕ} (ρ : Restriction n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => ρ i = none)

/-- Fixed variable domain `Dom(ρ)` of a restriction `ρ`. -/
def restrDom {n : ℕ} (ρ : Restriction n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => ρ i ≠ none)

/-- `dtDepth (restrictBool f ρ) ≤ (stars ρ).card`. -/
theorem dtDepth_restrictBool_le_stars {n : ℕ} (f : (Fin n → Bool) → Bool) (ρ : Restriction n) :
    dtDepth (restrictBool f ρ) ≤ (stars ρ).card := by
  let vs := (stars ρ).toList
  have heval : (queryListTree vs (restrictBool f ρ)).eval = restrictBool f ρ := by
    funext x
    apply queryListTree_eval
    intro y z hyz
    unfold restrictBool
    congr 1; funext i
    cases hρ : ρ i with
    | some b => simp [completeAssign, hρ]
    | none =>
        have hi : i ∈ vs := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩)
        simp [completeAssign, hρ, hyz i hi]
  have hle := dtDepth_le_of_eval heval
  rwa [queryListTree_depth, Finset.length_toList] at hle

/-- Fourier degree `deg(f)` of a Boolean function: maximum `|S|` with `f̂(S) ≠ 0` (0 if none). -/
noncomputable def fourierDeg {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => fourierCoeff (pm1 f) S ≠ 0)).sup Finset.card

/-- If `fourierCoeff (pm1 f) S ≠ 0`, then `S.card ≤ fourierDeg f`. -/
theorem card_le_fourierDeg {n : ℕ} {f : (Fin n → Bool) → Bool} {S : Finset (Fin n)}
    (hS : fourierCoeff (pm1 f) S ≠ 0) : S.card ≤ fourierDeg f :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- If `fourierDeg f < S.card`, then `fourierCoeff (pm1 f) S = 0`. -/
theorem fourierCoeff_eq_zero_of_gt_fourierDeg {n : ℕ} {f : (Fin n → Bool) → Bool}
    {S : Finset (Fin n)} (hgt : fourierDeg f < S.card) : fourierCoeff (pm1 f) S = 0 := by
  by_contra hne
  have := card_le_fourierDeg hne
  omega

/-- Helper: Fourier coefficient of `fixCoord` vs `f` when splitting on coordinate `v`. -/
private theorem fourierCoeff_split_coord {n : ℕ} (f : (Fin n → Bool) → Bool) (v : Fin n)
    (S : Finset (Fin n)) :
    fourierCoeff (pm1 f) S =
      if v ∈ S then
        (fourierCoeff (pm1 (fixCoord f v false)) (S.erase v) -
          fourierCoeff (pm1 (fixCoord f v true)) (S.erase v)) / 2
      else
        (fourierCoeff (pm1 (fixCoord f v false)) S +
          fourierCoeff (pm1 (fixCoord f v true)) S) / 2 := by
  have hhalf : ∀ (b : Bool) (T : Finset (Fin n)), v ∉ T →
      ∑ x : Fin n → Bool, pm1 (fixCoord f v b) x * fourierChar T x =
        2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = b),
          pm1 f x * fourierChar T x := by
    intro b T hvT
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin n → Bool => x v = b)
      (fun x => pm1 (fixCoord f v b) x * fourierChar T x)).symm
    rw [hsplit]
    have h1 :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = b),
            pm1 (fixCoord f v b) x * fourierChar T x =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = b),
            pm1 f x * fourierChar T x := by
      apply Finset.sum_congr rfl; intro x hx
      have hxv : x v = b := (Finset.mem_filter.mp hx).2
      have hupd : Function.update x v b = x := by
        funext i; by_cases hi : i = v
        · subst hi; simp [hxv]
        · simp [hi]
      simp [pm1, fixCoord, hupd]
    have h2 :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬x v = b),
            pm1 (fixCoord f v b) x * fourierChar T x =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = b),
            pm1 f x * fourierChar T x := by
      refine Finset.sum_bij (fun x _ => flipBit x v) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        cases b <;> cases hxv : x v <;> simp_all [flipBit]
      · intro x₁ _ x₂ _ heq
        have := congrArg (fun y => flipBit y v) heq; simpa using this
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨flipBit y v, ?_, flipBit_invol y v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipBit_self, hy]
        cases b <;> decide
      · intro x hx
        have hxv : x v = !b := by
          have := (Finset.mem_filter.mp hx).2
          cases b <;> cases h : x v <;> simp_all
        have hupd : Function.update x v b = flipBit x v := by
          funext i; by_cases hi : i = v
          · subst hi; simp [flipBit, hxv]
          · simp [flipBit, hi]
        have hchi : fourierChar T (flipBit x v) = fourierChar T x := by
          rw [fourierChar_flipBit, ite_eq_right hvT]
        simp [pm1, fixCoord, hupd, hchi]
    rw [h1, h2, two_mul]
  have hpart :
      ∑ x : Fin n → Bool, pm1 f x * fourierChar S x =
        (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = false),
            pm1 f x * fourierChar S x) +
        (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = true),
            pm1 f x * fourierChar S x) := by
    have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin n → Bool => x v = false) (fun x => pm1 f x * fourierChar S x)).symm
    rw [h]; congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x; simp
  split_ifs with hv
  · have hnv : v ∉ S.erase v := Finset.notMem_erase v S
    have hchi_eq : ∀ x : Fin n → Bool,
        fourierChar S x = boolSign (x v) * fourierChar (S.erase v) x := by
      intro x; unfold fourierChar; rw [← Finset.mul_prod_erase S _ hv]
    have h0 :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = false),
            pm1 f x * fourierChar S x =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = false),
            pm1 f x * fourierChar (S.erase v) x := by
      apply Finset.sum_congr rfl; intro x hx
      rw [hchi_eq, (Finset.mem_filter.mp hx).2]; simp [boolSign]
    have h1 :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = true),
            pm1 f x * fourierChar S x =
          -(∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x v = true),
            pm1 f x * fourierChar (S.erase v) x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro x hx
      rw [hchi_eq, (Finset.mem_filter.mp hx).2]; simp [boolSign]
    unfold fourierCoeff
    rw [hpart, h0, h1, hhalf false (S.erase v) hnv, hhalf true (S.erase v) hnv]
    ring
  · unfold fourierCoeff
    rw [hpart, hhalf false S hv, hhalf true S hv]
    ring

/-- Helper: structural induction on size fuel showing `fourierDeg t.eval ≤ t.depth`. -/
private theorem dtree_fourierDeg_le_depth_aux {n : ℕ} :
    ∀ (s : ℕ) (t : DTree n), t.size ≤ s → fourierDeg t.eval ≤ t.depth
  | 0, .leaf _, hs => by simp [DTree.size] at hs
  | 0, .branch _ _ _, hs => by simp [DTree.size] at hs
  | _ + 1, .leaf b, _ => by
      unfold fourierDeg
      apply Finset.sup_le
      intro S hS
      have hne := (Finset.mem_filter.mp hS).2
      by_cases hE : S = ∅
      · subst hE; simp [DTree.depth]
      · exfalso; apply hne
        unfold fourierCoeff
        have hpm : ∀ x, pm1 (DTree.leaf b : DTree n).eval x = boolSign b := fun _ => rfl
        simp_rw [hpm, ← Finset.mul_sum, sum_fourierChar, ite_eq_right hE, mul_zero]
  | s + 1, .branch v lo hi, hs => by
      simp only [DTree.size] at hs
      unfold fourierDeg
      apply Finset.sup_le
      intro S hS
      have hne := (Finset.mem_filter.mp hS).2
      let ρ0 : Restriction n := fun i => if i = v then some false else none
      let ρ1 : Restriction n := fun i => if i = v then some true else none
      have hlo : fixCoord (DTree.branch v lo hi).eval v false = (lo.restrict ρ0).eval := by
        funext x; simp only [fixCoord, DTree.eval, Function.update_self, Bool.false_eq_true,
          ↓reduceIte, DTree.eval_restrict]
        congr 1; funext i; by_cases hi' : i = v
        · subst hi'; simp [completeAssign, ρ0]
        · simp [completeAssign, ρ0, hi']
      have hhi : fixCoord (DTree.branch v lo hi).eval v true = (hi.restrict ρ1).eval := by
        funext x; simp only [fixCoord, DTree.eval, Function.update_self, ↓reduceIte,
          DTree.eval_restrict]
        congr 1; funext i; by_cases hi' : i = v
        · subst hi'; simp [completeAssign, ρ1]
        · simp [completeAssign, ρ1, hi']
      have hs0 : (lo.restrict ρ0).size ≤ s := (DTree.size_restrict_le ρ0 lo).trans (by omega)
      have hs1 : (hi.restrict ρ1).size ≤ s := (DTree.size_restrict_le ρ1 hi).trans (by omega)
      have ihlo : fourierDeg (fixCoord (DTree.branch v lo hi).eval v false) ≤ lo.depth := by
        rw [hlo]
        exact (dtree_fourierDeg_le_depth_aux s (lo.restrict ρ0) hs0).trans
          (DTree.depth_restrict_le ρ0 lo)
      have ihhi : fourierDeg (fixCoord (DTree.branch v lo hi).eval v true) ≤ hi.depth := by
        rw [hhi]
        exact (dtree_fourierDeg_le_depth_aux s (hi.restrict ρ1) hs1).trans
          (DTree.depth_restrict_le ρ1 hi)
      rw [fourierCoeff_split_coord _ v S] at hne
      simp only [DTree.depth]
      split_ifs at hne with hv
      · have hor : fourierCoeff (pm1 (fixCoord (DTree.branch v lo hi).eval v false)) (S.erase v) ≠ 0 ∨
            fourierCoeff (pm1 (fixCoord (DTree.branch v lo hi).eval v true)) (S.erase v) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hne (by rw [hall.1, hall.2]; ring)
        have hcard : S.card = (S.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
        rcases hor with h1 | h2
        · have := (card_le_fourierDeg h1).trans ihlo; omega
        · have := (card_le_fourierDeg h2).trans ihhi; omega
      · have hor : fourierCoeff (pm1 (fixCoord (DTree.branch v lo hi).eval v false)) S ≠ 0 ∨
            fourierCoeff (pm1 (fixCoord (DTree.branch v lo hi).eval v true)) S ≠ 0 := by
          by_contra hall; push Not at hall
          exact hne (by rw [hall.1, hall.2]; ring)
        rcases hor with h1 | h2
        · have := (card_le_fourierDeg h1).trans ihlo; omega
        · have := (card_le_fourierDeg h2).trans ihhi; omega

/-- Every decision tree `t` satisfies `fourierDeg t.eval ≤ t.depth`. -/
theorem dtree_fourierDeg_le_depth {n : ℕ} (t : DTree n) : fourierDeg t.eval ≤ t.depth :=
  dtree_fourierDeg_le_depth_aux t.size t (Nat.le_refl _)

/-- **Degree vs. Decision-Tree Depth:** `deg(f) ≤ DTdepth(f)` for every Boolean function `f`. -/
theorem fourierDeg_le_dtDepth {n : ℕ} (f : (Fin n → Bool) → Bool) :
    fourierDeg f ≤ dtDepth f := by
  obtain ⟨t, _, ht, hd⟩ := exists_dtree_of_dtDepth f
  have h := (dtree_fourierDeg_le_depth t).trans hd
  rwa [ht] at h

/-- Probability of an event `E` under an independent `p`-random restriction `ρ ~ R_p`. -/
noncomputable def restrictProb {n : ℕ} (p : ℝ) (E : Restriction n → Prop) : ℝ :=
  by classical exact ∑ ρ : Restriction n, if E ρ then restrictPMF p ρ else 0

/-- Expectation of a real-valued random variable `g` under `ρ ~ R_p`. -/
noncomputable def restrictExpect {n : ℕ} (p : ℝ) (g : Restriction n → ℝ) : ℝ :=
  ∑ ρ : Restriction n, restrictPMF p ρ * g ρ

/-- `restrictProb` is nonnegative for `p ∈ [0, 1]`. -/
theorem restrictProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Restriction n → Prop) : 0 ≤ restrictProb p E := by
  classical
  unfold restrictProb
  apply Finset.sum_nonneg; intro ρ _
  split_ifs
  · exact restrictPMF_nonneg hp0 hp1 ρ
  · exact le_refl 0

/-- `restrictProb` is at most `1` for `p ∈ [0, 1]`. -/
theorem restrictProb_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Restriction n → Prop) : restrictProb p E ≤ 1 := by
  classical
  unfold restrictProb
  calc
    ∑ ρ : Restriction n, (if E ρ then restrictPMF p ρ else 0)
        ≤ ∑ ρ : Restriction n, restrictPMF p ρ := by
          apply Finset.sum_le_sum; intro ρ _
          split_ifs
          · exact le_refl _
          · exact restrictPMF_nonneg hp0 hp1 ρ
    _ = 1 := restrictPMF_sum_eq_one p

/-- Monotonicity of `restrictProb` under pointwise implication. -/
theorem restrictProb_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : Restriction n → Prop} (h : ∀ ρ, E₁ ρ → E₂ ρ) :
    restrictProb p E₁ ≤ restrictProb p E₂ := by
  classical
  unfold restrictProb
  apply Finset.sum_le_sum; intro ρ _
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (h ρ h1) h2
  · exact restrictPMF_nonneg hp0 hp1 ρ
  · exact le_refl 0

/-- Complementary probability: `Pr[E] + Pr[¬ E] = 1`. -/
theorem restrictProb_add_not {n : ℕ} (p : ℝ) (E : Restriction n → Prop) :
    restrictProb p E + restrictProb p (fun ρ => ¬ E ρ) = 1 := by
  classical
  unfold restrictProb
  rw [← Finset.sum_add_distrib]
  trans ∑ ρ : Restriction n, restrictPMF p ρ
  · apply Finset.sum_congr rfl; intro ρ _
    by_cases h : E ρ <;> simp [h]
  · exact restrictPMF_sum_eq_one p

/-- Union bound for two events under `R_p`. -/
theorem restrictProb_or_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ : Restriction n → Prop) :
    restrictProb p (fun ρ => E₁ ρ ∨ E₂ ρ) ≤ restrictProb p E₁ + restrictProb p E₂ := by
  classical
  unfold restrictProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro ρ _
  have hnn := restrictPMF_nonneg hp0 hp1 ρ
  by_cases h1 : E₁ ρ <;> by_cases h2 : E₂ ρ
  · simp [h1, h2]; linarith
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Finite union bound over a `Finset` of events under `R_p`. -/
theorem restrictProb_exists_le_sum {n : ℕ} {ι : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset ι) (E : ι → Restriction n → Prop) :
    restrictProb p (fun ρ => ∃ i ∈ s, E i ρ) ≤ ∑ i ∈ s, restrictProb p (E i) := by
  classical
  unfold restrictProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro ρ _
  by_cases hex : ∃ i ∈ s, E i ρ
  · rw [ite_eq_left hex]
    obtain ⟨i₀, hi₀, hE⟩ := hex
    calc
      restrictPMF p ρ = (if E i₀ ρ then restrictPMF p ρ else 0) := by simp [hE]
      _ ≤ ∑ i ∈ s, (if E i ρ then restrictPMF p ρ else 0) := by
            apply Finset.single_le_sum (fun i _ => ?_) hi₀
            split_ifs
            · exact restrictPMF_nonneg hp0 hp1 ρ
            · exact le_refl 0
  · rw [ite_eq_right hex]
    apply Finset.sum_nonneg; intro i _
    split_ifs
    · exact restrictPMF_nonneg hp0 hp1 ρ
    · exact le_refl 0

/-- Markov's inequality under `R_p` for a nonnegative random variable `g`. -/
theorem restrictProb_markov {n : ℕ} {p a : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < a)
    {g : Restriction n → ℝ} (hg : ∀ ρ, 0 ≤ g ρ) :
    restrictProb p (fun ρ => a ≤ g ρ) ≤ restrictExpect p g / a := by
  classical
  rw [le_div_iff₀ ha]
  unfold restrictProb restrictExpect
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro ρ _
  have hnn := restrictPMF_nonneg hp0 hp1 ρ
  split_ifs with h
  · nlinarith
  · rw [zero_mul]; exact mul_nonneg hnn (hg ρ)

/-- **Definition 1 (Rossman 2019):** A Boolean function `f : (Fin n → Bool) → Bool` is
`lam`-critical if `1 ≤ lam` and `Pr_{ρ ~ R_p}[t ≤ dtDepth (f|_ρ)] ≤ (p * lam)^t` for all
`p ∈ [0, 1]` and all `t : ℕ`. -/
def IsCritical {n : ℕ} (f : (Fin n → Bool) → Bool) (lam : ℝ) : Prop :=
  1 ≤ lam ∧ ∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ t : ℕ,
    restrictProb p (fun ρ => t ≤ dtDepth (restrictBool f ρ)) ≤ (p * lam) ^ t

/-- Monotonicity of criticality in `lam`. -/
theorem IsCritical.mono {n : ℕ} {f : (Fin n → Bool) → Bool} {lam₁ lam₂ : ℝ}
    (hf : IsCritical f lam₁) (hle : lam₁ ≤ lam₂) : IsCritical f lam₂ := by
  refine ⟨hf.1.trans hle, fun p hp0 hp1 t => (hf.2 p hp0 hp1 t).trans ?_⟩
  exact pow_le_pow_left₀ (by nlinarith [hf.1]) (by nlinarith) t

/-- Criticality is preserved under Boolean negation. -/
theorem IsCritical.neg {n : ℕ} {f : (Fin n → Bool) → Bool} {lam : ℝ}
    (hf : IsCritical f lam) : IsCritical (fun x => !f x) lam := by
  refine ⟨hf.1, fun p hp0 hp1 t => ?_⟩
  have heq : ∀ ρ : Restriction n,
      dtDepth (restrictBool (fun x => !f x) ρ) = dtDepth (restrictBool f ρ) := fun ρ =>
    dtDepth_neg (restrictBool f ρ)
  have hprob : restrictProb p (fun ρ => t ≤ dtDepth (restrictBool (fun x => !f x) ρ)) =
      restrictProb p (fun ρ => t ≤ dtDepth (restrictBool f ρ)) := by
    classical
    unfold restrictProb
    apply Finset.sum_congr rfl; intro ρ _
    by_cases h : t ≤ dtDepth (restrictBool f ρ) <;> simp [heq ρ, h]
  rw [hprob]
  exact hf.2 p hp0 hp1 t

/-- Criticality is preserved under pointwise function equality. -/
theorem IsCritical.congr {n : ℕ} {f g : (Fin n → Bool) → Bool} {lam : ℝ}
    (hf : IsCritical f lam) (h : ∀ x, f x = g x) : IsCritical g lam := by
  have hfg : f = g := funext h; rwa [← hfg]

/-- Binomial probability mass `Pr[Bin(n, p) = k] = C(n, k) p^k (1 - p)^{n - k}`. -/
noncomputable def binPMF (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Binomial upper tail `Pr[Bin(n, p) ≥ τ]` for real threshold `τ`. -/
noncomputable def binTailGe (n : ℕ) (p : ℝ) (τ : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => τ ≤ (k : ℝ)), binPMF n p k

/-- `binPMF n p k` is nonnegative for `p ∈ [0, 1]`. -/
theorem binPMF_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ binPMF n p k := by
  unfold binPMF
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

/-- Total probability mass of `Bin(n, p)` equals `1`. -/
theorem sum_binPMF_eq_one (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binPMF n p k = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl; intro k _
  unfold binPMF; ring

/-- Exact law of `|Stars(R_p)|`: `Pr[|Stars(R_p)| = k] = binPMF n p k`. -/
theorem restrictProb_stars_eq (n : ℕ) (p : ℝ) (k : ℕ) :
    restrictProb p (fun ρ : Restriction n => (stars ρ).card = k) = binPMF n p k := by
  classical
  have hgroup :
      restrictProb p (fun ρ : Restriction n => (stars ρ).card = k) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S), restrictPMF p ρ := by
    unfold restrictProb
    have hfilt :
        (∑ ρ : Restriction n, if (stars ρ).card = k then restrictPMF p ρ else 0) =
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => (stars ρ).card = k), restrictPMF p ρ := by
      rw [Finset.sum_filter]
    have hcongr :
        (∑ ρ : Restriction n, @ite ℝ ((fun ρ => (stars ρ).card = k) ρ)
            (Classical.propDecidable _) (restrictPMF p ρ) 0) =
          ∑ ρ : Restriction n, if (stars ρ).card = k then restrictPMF p ρ else 0 := by
      apply Finset.sum_congr rfl; intro ρ _
      by_cases h : (stars ρ).card = k <;> simp [h]
    rw [hcongr, hfilt]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun ρ : Restriction n =>
      (stars ρ).card = k)) (t := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k))
      (g := fun ρ : Restriction n => stars ρ) (f := fun ρ => restrictPMF p ρ)
      (fun ρ hρ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢; exact hρ)
    rw [← hfib]
    apply Finset.sum_congr rfl; intro S hS
    have hSk : S.card = k := (Finset.mem_filter.mp hS).2
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hSk, h⟩⟩
  rw [hgroup]
  have hfiber : ∀ S : Finset (Fin n),
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S), restrictPMF p ρ =
        p ^ S.card * (1 - p) ^ (n - S.card) := by
    intro S
    have hrew :
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S), restrictPMF p ρ =
          ∑ ρ : Restriction n,
            ∏ i : Fin n, if (i ∈ S ↔ ρ i = none) then coordPMF p (ρ i) else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro ρ _
      have hiff : stars ρ = S ↔ ∀ i : Fin n, (i ∈ S ↔ ρ i = none) := by
        constructor
        · intro h i; rw [← h]; simp [stars]
        · intro h; ext i; simp [stars, (h i).symm]
      by_cases hs : stars ρ = S
      · rw [ite_eq_left hs]
        have hall := hiff.mp hs
        unfold restrictPMF
        exact Finset.prod_congr rfl (fun i _ => by rw [ite_eq_left (hall i)])
      · rw [ite_eq_right hs]
        have hnot : ¬ ∀ i : Fin n, (i ∈ S ↔ ρ i = none) := fun hall => hs (hiff.mpr hall)
        have hex : ∃ i : Fin n, ¬ (i ∈ S ↔ ρ i = none) := Classical.not_forall.mp hnot
        obtain ⟨i, hi⟩ := hex
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [ite_eq_right hi]
    rw [hrew, ← Fintype.prod_sum (fun (i : Fin n) (o : Option Bool) =>
      if (i ∈ S ↔ o = none) then coordPMF p o else 0)]
    have hterm : ∀ i : Fin n,
        ∑ o : Option Bool, (if (i ∈ S ↔ o = none) then coordPMF p o else 0) =
          if i ∈ S then p else 1 - p := by
      intro i
      rw [Fintype.sum_option, Fintype.sum_bool]
      by_cases hi : i ∈ S
      · simp [hi, coordPMF]
      · simp [hi, coordPMF]
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by
      congr 1; ext i; simp
    have h2 : (Finset.univ.filter (fun i : Fin n => i ∉ S)).card = n - S.card := by
      have hcompl : Finset.univ.filter (fun i : Fin n => i ∉ S) = Sᶜ := by ext i; simp
      rw [hcompl, Finset.card_compl, Fintype.card_fin]
    rw [h1, h2]
  have hsum_eq :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => stars ρ = S), restrictPMF p ρ =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          p ^ k * (1 - p) ^ (n - k) := by
    apply Finset.sum_congr rfl; intro S hS
    have hk : S.card = k := (Finset.mem_filter.mp hS).2
    rw [hfiber S, hk]
  rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k)).card =
        Nat.choose n k := by
    have hps : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hps, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]; unfold binPMF; ring

/-- Exact upper-tail law of `|Stars(R_p)|`: `Pr[τ ≤ |Stars(R_p)|] = binTailGe n p τ`. -/
theorem restrictProb_stars_ge (n : ℕ) (p : ℝ) (τ : ℝ) :
    restrictProb p (fun ρ : Restriction n => τ ≤ ((stars ρ).card : ℝ)) = binTailGe n p τ := by
  classical
  unfold binTailGe
  have hsum :
      restrictProb p (fun ρ : Restriction n => τ ≤ ((stars ρ).card : ℝ)) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => τ ≤ (k : ℝ)),
          restrictProb p (fun ρ : Restriction n => (stars ρ).card = k) := by
    unfold restrictProb
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ρ _
    have hlt : (stars ρ).card < n + 1 :=
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))
    by_cases hτ : τ ≤ ((stars ρ).card : ℝ)
    · rw [ite_eq_left hτ, Finset.sum_eq_single (stars ρ).card]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hτ⟩) hnot
    · rw [ite_eq_right hτ]
      symm
      apply Finset.sum_eq_zero; intro k hk
      have hne : (stars ρ).card ≠ k := by
        intro heq; rw [heq] at hτ; exact hτ (Finset.mem_filter.mp hk).2
      simp [hne]
  rw [hsum]
  exact Finset.sum_congr rfl (fun k _ => restrictProb_stars_eq n p k)

/-- Binomial tail upper bound `Pr[Bin(n, p) ≥ t] ≤ C(n, t) * p^t` for `p ∈ [0, 1]`. -/
theorem binTailGe_nat_le_choose_mul_pow (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    binTailGe n p (t : ℝ) ≤ (Nat.choose n t : ℝ) * p ^ t := by
  classical
  rw [← restrictProb_stars_ge n p (t : ℝ)]
  have hsub : ∀ ρ : Restriction n,
      (t : ℝ) ≤ ((stars ρ).card : ℝ) →
        ∃ T ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)), T ⊆ stars ρ := by
    intro ρ hle
    have hnat : t ≤ (stars ρ).card := by exact_mod_cast hle
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hnat
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, hTsub⟩
  have h1 := restrictProb_mono hp0 hp1 hsub
  have h2 := restrictProb_exists_le_sum hp0 hp1
    (Finset.powersetCard t (Finset.univ : Finset (Fin n))) (fun T ρ => T ⊆ stars ρ)
  have hTprob : ∀ T : Finset (Fin n),
      restrictProb p (fun ρ : Restriction n => T ⊆ stars ρ) = p ^ T.card := by
    intro T
    have hrew :
        restrictProb p (fun ρ : Restriction n => T ⊆ stars ρ) =
          ∑ ρ : Restriction n,
            ∏ i : Fin n, if (i ∈ T → ρ i = none) then coordPMF p (ρ i) else 0 := by
      unfold restrictProb
      apply Finset.sum_congr rfl; intro ρ _
      have hiff : T ⊆ stars ρ ↔ ∀ i : Fin n, i ∈ T → ρ i = none := by
        simp [Finset.subset_iff, stars]
      by_cases hs : T ⊆ stars ρ
      · rw [ite_eq_left hs]
        unfold restrictPMF
        exact Finset.prod_congr rfl (fun i _ => by rw [ite_eq_left (hiff.mp hs i)])
      · rw [ite_eq_right hs]
        have hnot : ¬ ∀ i : Fin n, i ∈ T → ρ i = none := fun hall => hs (hiff.mpr hall)
        push Not at hnot
        obtain ⟨i, hiT, hine⟩ := hnot
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [ite_eq_right (fun h => hine (h hiT))]
    rw [hrew, ← Fintype.prod_sum (fun (i : Fin n) (o : Option Bool) =>
      if (i ∈ T → o = none) then coordPMF p o else 0)]
    have hterm : ∀ i : Fin n,
        ∑ o : Option Bool, (if (i ∈ T → o = none) then coordPMF p o else 0) =
          if i ∈ T then p else 1 := by
      intro i
      by_cases hi : i ∈ T
      · rw [ite_eq_left hi, Fintype.sum_option, Fintype.sum_bool]; simp [hi, coordPMF]
      · rw [ite_eq_right hi]; simpa [hi] using sum_coordPMF p
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hcard : (Finset.univ.filter (fun i : Fin n => i ∈ T)).card = T.card := by
      congr 1; ext i; simp
    rw [hcard]
  calc
    restrictProb p (fun ρ : Restriction n => (t : ℝ) ≤ ((stars ρ).card : ℝ))
        ≤ ∑ T ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
            restrictProb p (fun ρ : Restriction n => T ⊆ stars ρ) := h1.trans h2
    _ = ∑ T ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)), p ^ t := by
          apply Finset.sum_congr rfl; intro T hT
          rw [hTprob T, (Finset.mem_powersetCard.mp hT).2]
    _ = (Nat.choose n t : ℝ) * p ^ t := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]

/-- Elementary inequality `C(n, t) ≤ n ^ t`. -/
theorem choose_le_pow (n t : ℕ) : Nat.choose n t ≤ n ^ t := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
      cases n with
      | zero => simp
      | succ n =>
          have h1 : (t + 1) * Nat.choose (n + 1) (t + 1) = (n + 1) * Nat.choose n t := by
            have := Nat.add_one_mul_choose_eq n t
            linarith
          have h2 : Nat.choose n t ≤ (n + 1) ^ t :=
            (ih n).trans (Nat.pow_le_pow_left (Nat.le_succ n) t)
          have h3 : (t + 1) * Nat.choose (n + 1) (t + 1) ≤ (n + 1) * (n + 1) ^ t := by
            rw [h1]; exact Nat.mul_le_mul_left (n + 1) h2
          have h4 : Nat.choose (n + 1) (t + 1) ≤ (t + 1) * Nat.choose (n + 1) (t + 1) :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
          exact h4.trans (h3.trans (by rw [pow_succ']))

/-- **§1.1(1) (Rossman 2019):** Every Boolean function on `n ≥ 1` variables is `n`-critical. -/
theorem isCritical_of_n_vars {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool) :
    IsCritical f (n : ℝ) := by
  refine ⟨by exact_mod_cast hn, fun p hp0 hp1 t => ?_⟩
  calc
    restrictProb p (fun ρ => t ≤ dtDepth (restrictBool f ρ))
        ≤ restrictProb p (fun ρ => (t : ℝ) ≤ ((stars ρ).card : ℝ)) := by
          apply restrictProb_mono hp0 hp1
          intro ρ hle
          exact_mod_cast hle.trans (dtDepth_restrictBool_le_stars f ρ)
    _ = binTailGe n p (t : ℝ) := restrictProb_stars_ge n p (t : ℝ)
    _ ≤ (Nat.choose n t : ℝ) * p ^ t := binTailGe_nat_le_choose_mul_pow n hp0 hp1 t
    _ ≤ ((n : ℝ) ^ t) * p ^ t := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp0 t)
          exact_mod_cast choose_le_pow n t
    _ = (p * (n : ℝ)) ^ t := by rw [mul_pow, mul_comm]

/-- Helper: splitting `restrictProb p E` along one coordinate `v`. -/
private theorem restrictProb_split_coord {n : ℕ} (p : ℝ) (v : Fin n) (E : Restriction n → Prop) :
    restrictProb p E =
      p * restrictProb p (fun ρ => E (Function.update ρ v none)) +
      ((1 - p) / 2) * restrictProb p (fun ρ => E (Function.update ρ v (some false))) +
      ((1 - p) / 2) * restrictProb p (fun ρ => E (Function.update ρ v (some true))) := by
  classical
  have hsingle : ∀ o : Option Bool,
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => ρ v = o),
          (if E ρ then restrictPMF p ρ else 0) =
        coordPMF p o * restrictProb p (fun ρ => E (Function.update ρ v o)) := by
    intro o
    unfold restrictProb
    dsimp only
    rw [Finset.mul_sum]
    have hprod_upd : ∀ ρ : Restriction n,
        coordPMF p o * restrictPMF p ρ =
          coordPMF p (ρ v) * restrictPMF p (Function.update ρ v o) := by
      intro ρ
      unfold restrictPMF
      rw [← Finset.mul_prod_erase Finset.univ (fun i => coordPMF p (ρ i)) (Finset.mem_univ v),
        ← Finset.mul_prod_erase Finset.univ (fun i => coordPMF p (Function.update ρ v o i))
          (Finset.mem_univ v)]
      have hrest :
          ∏ i ∈ Finset.univ.erase v, coordPMF p (Function.update ρ v o i) =
            ∏ i ∈ Finset.univ.erase v, coordPMF p (ρ i) :=
        Finset.prod_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
      rw [Function.update_self, hrest]; ring
    have hrewrite :
        ∑ ρ : Restriction n, coordPMF p o * (if E (Function.update ρ v o) then restrictPMF p ρ else 0) =
          ∑ ρ : Restriction n,
            coordPMF p (ρ v) *
              (if E (Function.update ρ v o) then restrictPMF p (Function.update ρ v o) else 0) := by
      apply Finset.sum_congr rfl; intro ρ _
      split_ifs
      · exact hprod_upd ρ
      · ring
    rw [hrewrite]
    let e : Restriction n ≃ Option Bool × {ρ : Restriction n // ρ v = o} :=
      { toFun := fun ρ => (ρ v, ⟨Function.update ρ v o, Function.update_self v o ρ⟩)
        invFun := fun q => Function.update q.2.1 v q.1
        left_inv := fun ρ => by
          funext i; by_cases hi : i = v
          · subst hi; simp
          · simp [hi]
        right_inv := fun ⟨o', ⟨ρ, hρ⟩⟩ => by
          apply Prod.ext
          · simp
          · apply Subtype.ext
            funext i; by_cases hi : i = v
            · subst hi; simp [hρ]
            · simp [hi] }
    symm
    rw [Fintype.sum_equiv e
      (fun ρ => coordPMF p (ρ v) *
        (if E (Function.update ρ v o) then restrictPMF p (Function.update ρ v o) else 0))
      (fun q => coordPMF p q.1 * (if E q.2.1 then restrictPMF p q.2.1 else 0))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hsum1 :
        ∑ o' : Option Bool, ∑ r : {ρ : Restriction n // ρ v = o},
            coordPMF p o' * (if E r.1 then restrictPMF p r.1 else 0) =
          (∑ o' : Option Bool, coordPMF p o') *
            ∑ r : {ρ : Restriction n // ρ v = o}, (if E r.1 then restrictPMF p r.1 else 0) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro o' _
      rw [← Finset.mul_sum]
    rw [hsum1, sum_coordPMF, one_mul]
    exact (Finset.sum_subtype (Finset.univ.filter (fun ρ : Restriction n => ρ v = o))
      (p := fun ρ : Restriction n => ρ v = o) (fun ρ => by simp)
      (fun ρ => if E ρ then restrictPMF p ρ else 0)).symm
  have hpart :
      restrictProb p E =
        (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => ρ v = none),
            (if E ρ then restrictPMF p ρ else 0)) +
        (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => ρ v = some false),
            (if E ρ then restrictPMF p ρ else 0)) +
        (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => ρ v = some true),
            (if E ρ then restrictPMF p ρ else 0)) := by
    unfold restrictProb
    have hfib := (Finset.sum_fiberwise (Finset.univ : Finset (Restriction n))
      (fun ρ => ρ v) (fun ρ => if E ρ then restrictPMF p ρ else 0)).symm
    rw [hfib, Fintype.sum_option, Fintype.sum_bool]
    ring
  rw [hpart, hsingle none, hsingle (some false), hsingle (some true)]
  rfl

/-- **§1.1(2) Folklore Bound (Rossman 2019):**
For every `dtreeNoDupPath` decision tree `T` of depth at most `k`, every `p ∈ [0, 1]`, and every
`t ≥ 1`, `Pr_{ρ ~ R_p}[t ≤ (T.restrict ρ).depth] ≤ 2^{t - 1} * p^t * C(k, t)`. -/
theorem dtree_restrict_depth_tail_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (k : ℕ) (T : DTree n), dtreeNoDupPath T → T.depth ≤ k → ∀ t : ℕ, 1 ≤ t →
      restrictProb p (fun ρ => t ≤ (T.restrict ρ).depth) ≤
        (2 : ℝ) ^ (t - 1) * p ^ t * (Nat.choose k t : ℝ)
  | _, .leaf b, _, _, t, ht => by
      have h0 : restrictProb p (fun ρ : Restriction n =>
          t ≤ ((DTree.leaf b : DTree n).restrict ρ).depth) = 0 := by
        classical
        unfold restrictProb
        apply Finset.sum_eq_zero; intro ρ _
        have : ¬ (t ≤ 0) := by omega
        simp [DTree.restrict, DTree.depth, this]
      rw [h0]; positivity
  | 0, .branch _ _ _, _, hdep, _, _ => by simp [DTree.depth] at hdep
  | k + 1, .branch v lo hi, hnd, hdep, t, ht => by
      obtain ⟨hvlo, hvhi, hndlo, hndhi⟩ := hnd
      simp only [DTree.depth] at hdep
      have hlo_dep : lo.depth ≤ k := by omega
      have hhi_dep : hi.depth ≤ k := by omega
      rw [restrictProb_split_coord p v]
      have hlo_upd : ∀ o : Option Bool, ∀ ρ : Restriction n,
          lo.restrict (Function.update ρ v o) = lo.restrict ρ := fun o ρ =>
        dtree_restrict_update_of_notMem_vars ρ o lo hvlo
      have hhi_upd : ∀ o : Option Bool, ∀ ρ : Restriction n,
          hi.restrict (Function.update ρ v o) = hi.restrict ρ := fun o ρ =>
        dtree_restrict_update_of_notMem_vars ρ o hi hvhi
      have hfalse :
          restrictProb p (fun ρ =>
              t ≤ ((DTree.branch v lo hi).restrict (Function.update ρ v (some false))).depth) =
            restrictProb p (fun ρ => t ≤ (lo.restrict ρ).depth) := by
        simp [DTree.restrict, hlo_upd]
      have htrue :
          restrictProb p (fun ρ =>
              t ≤ ((DTree.branch v lo hi).restrict (Function.update ρ v (some true))).depth) =
            restrictProb p (fun ρ => t ≤ (hi.restrict ρ).depth) := by
        simp [DTree.restrict, hhi_upd]
      rw [hfalse, htrue]
      have ih_lo_t := dtree_restrict_depth_tail_le hp0 hp1 k lo hndlo hlo_dep t ht
      have ih_hi_t := dtree_restrict_depth_tail_le hp0 hp1 k hi hndhi hhi_dep t ht
      have hnone :
          p * restrictProb p (fun ρ =>
              t ≤ ((DTree.branch v lo hi).restrict (Function.update ρ v none)).depth) ≤
            (2 : ℝ) ^ (t - 1) * p ^ t * (Nat.choose k (t - 1) : ℝ) := by
        by_cases ht1 : t = 1
        · subst ht1
          have h1 := restrictProb_le_one hp0 hp1 (fun ρ =>
            1 ≤ ((DTree.branch v lo hi).restrict (Function.update ρ v none)).depth)
          simpa using mul_le_mul_of_nonneg_left h1 hp0
        · have ht2 : 1 ≤ t - 1 := by omega
          have hsub : ∀ ρ : Restriction n,
              t ≤ ((DTree.branch v lo hi).restrict (Function.update ρ v none)).depth →
                t - 1 ≤ (lo.restrict ρ).depth ∨ t - 1 ≤ (hi.restrict ρ).depth := by
            intro ρ h
            simp only [DTree.restrict, Function.update_self, hlo_upd, hhi_upd, DTree.depth] at h
            omega
          have h1 := (restrictProb_mono hp0 hp1 hsub).trans (restrictProb_or_le hp0 hp1 _ _)
          have ih_lo := dtree_restrict_depth_tail_le hp0 hp1 k lo hndlo hlo_dep (t - 1) ht2
          have ih_hi := dtree_restrict_depth_tail_le hp0 hp1 k hi hndhi hhi_dep (t - 1) ht2
          have hsum :
              restrictProb p (fun ρ =>
                  t ≤ ((DTree.branch v lo hi).restrict (Function.update ρ v none)).depth) ≤
                2 * ((2 : ℝ) ^ (t - 1 - 1) * p ^ (t - 1) * (Nat.choose k (t - 1) : ℝ)) := by
            linarith
          have hpow2 : (2 : ℝ) * (2 : ℝ) ^ (t - 1 - 1) = (2 : ℝ) ^ (t - 1) := by
            rw [← pow_succ']; congr 1; omega
          have hpowp : p * p ^ (t - 1) = p ^ t := by
            rw [← pow_succ']; congr 1; omega
          calc
            p * restrictProb p (fun ρ =>
                t ≤ ((DTree.branch v lo hi).restrict (Function.update ρ v none)).depth)
                ≤ p * (2 * ((2 : ℝ) ^ (t - 1 - 1) * p ^ (t - 1) * (Nat.choose k (t - 1) : ℝ))) :=
                  mul_le_mul_of_nonneg_left hsum hp0
            _ = ((2 : ℝ) * (2 : ℝ) ^ (t - 1 - 1)) * (p * p ^ (t - 1)) * (Nat.choose k (t - 1) : ℝ) := by
                  ring
            _ = (2 : ℝ) ^ (t - 1) * p ^ t * (Nat.choose k (t - 1) : ℝ) := by rw [hpow2, hpowp]
      have hpascal : (Nat.choose (k + 1) t : ℝ) =
          (Nat.choose k (t - 1) : ℝ) + (Nat.choose k t : ℝ) := by
        cases t with
        | zero => omega
        | succ t' => simp [Nat.choose_succ_succ]
      have h1p : 0 ≤ (1 - p) / 2 := by linarith
      have h1p1 : 1 - p ≤ 1 := by linarith
      have hnn : 0 ≤ (2 : ℝ) ^ (t - 1) * p ^ t * (Nat.choose k t : ℝ) := by positivity
      calc
        p * restrictProb p (fun ρ =>
              t ≤ ((DTree.branch v lo hi).restrict (Function.update ρ v none)).depth) +
            (1 - p) / 2 * restrictProb p (fun ρ => t ≤ (lo.restrict ρ).depth) +
            (1 - p) / 2 * restrictProb p (fun ρ => t ≤ (hi.restrict ρ).depth)
            ≤ (2 : ℝ) ^ (t - 1) * p ^ t * (Nat.choose k (t - 1) : ℝ) +
              (1 - p) / 2 * ((2 : ℝ) ^ (t - 1) * p ^ t * (Nat.choose k t : ℝ)) +
              (1 - p) / 2 * ((2 : ℝ) ^ (t - 1) * p ^ t * (Nat.choose k t : ℝ)) := by
                nlinarith
        _ = (2 : ℝ) ^ (t - 1) * p ^ t * (Nat.choose k (t - 1) : ℝ) +
            (1 - p) * ((2 : ℝ) ^ (t - 1) * p ^ t * (Nat.choose k t : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (t - 1) * p ^ t * (Nat.choose k (t - 1) : ℝ) +
            1 * ((2 : ℝ) ^ (t - 1) * p ^ t * (Nat.choose k t : ℝ)) := by nlinarith
        _ = (2 : ℝ) ^ (t - 1) * p ^ t * (Nat.choose (k + 1) t : ℝ) := by rw [hpascal]; ring

/-- Elementary bound `2^{t - 1} * C(k, t) ≤ k ^ t` for `1 ≤ t`. -/
theorem two_pow_pred_mul_choose_le_pow (k : ℕ) :
    ∀ t : ℕ, 1 ≤ t → 2 ^ (t - 1) * Nat.choose k t ≤ k ^ t := by
  intro t ht
  have hfact : 2 ^ (t - 1) ≤ Nat.factorial t := by
    cases t with
    | zero => omega
    | succ t' =>
        simp only [Nat.add_sub_cancel]
        induction t' with
        | zero => simp
        | succ m ih =>
            rw [pow_succ', Nat.factorial_succ]
            exact Nat.mul_le_mul (by omega) (ih (Nat.succ_pos m))
  have hmul : Nat.factorial t * Nat.choose k t ≤ k ^ t := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow k t
  exact (Nat.mul_le_mul_right _ hfact).trans hmul

/-- **§1.1(2) Function-Level Tail Bound:**
For any Boolean function `f` with `dtDepth f ≤ k`, `p ∈ [0, 1]`, and `t ≥ 1`,
`Pr_{ρ ~ R_p}[t ≤ dtDepth (f|_ρ)] ≤ 2^{t - 1} * p^t * C(k, t)`. -/
theorem dtDepth_restrict_tail_bound {n k : ℕ} {f : (Fin n → Bool) → Bool} (hk : dtDepth f ≤ k)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    restrictProb p (fun ρ => t ≤ dtDepth (restrictBool f ρ)) ≤
      (2 : ℝ) ^ (t - 1) * p ^ t * (Nat.choose k t : ℝ) := by
  obtain ⟨T, hnd, hev, hdep⟩ := exists_dtree_of_dtDepth f
  have hmono : ∀ ρ : Restriction n,
      t ≤ dtDepth (restrictBool f ρ) → t ≤ (T.restrict ρ).depth := by
    intro ρ hle
    have hTev : (T.restrict ρ).eval = restrictBool f ρ := by
      funext y; rw [DTree.eval_restrict, hev]; rfl
    exact hle.trans (dtDepth_le_of_eval hTev)
  exact (restrictProb_mono hp0 hp1 hmono).trans
    (dtree_restrict_depth_tail_le hp0 hp1 k T hnd (hdep.trans hk) t ht)

/-- **§1.1(2) (Rossman 2019):** Every Boolean function with `dtDepth f ≤ k` (`1 ≤ k`) is
`k`-critical. -/
theorem isCritical_of_dtDepth {n k : ℕ} (hk1 : 1 ≤ k) {f : (Fin n → Bool) → Bool}
    (hk : dtDepth f ≤ k) : IsCritical f (k : ℝ) := by
  refine ⟨by exact_mod_cast hk1, fun p hp0 hp1 t => ?_⟩
  cases t with
  | zero => simpa using restrictProb_le_one hp0 hp1 _
  | succ t' =>
      have h1 := dtDepth_restrict_tail_bound hk hp0 hp1 (Nat.succ_pos t')
      have h2 : (2 : ℝ) ^ t' * (Nat.choose k (t' + 1) : ℝ) ≤ (k : ℝ) ^ (t' + 1) := by
        exact_mod_cast two_pow_pred_mul_choose_le_pow k (t' + 1) (Nat.succ_pos t')
      calc
        restrictProb p (fun ρ => t' + 1 ≤ dtDepth (restrictBool f ρ))
            ≤ (2 : ℝ) ^ t' * p ^ (t' + 1) * (Nat.choose k (t' + 1) : ℝ) := h1
        _ = ((2 : ℝ) ^ t' * (Nat.choose k (t' + 1) : ℝ)) * p ^ (t' + 1) := by ring
        _ ≤ (k : ℝ) ^ (t' + 1) * p ^ (t' + 1) :=
              mul_le_mul_of_nonneg_right h2 (pow_nonneg hp0 _)
        _ = (p * (k : ℝ)) ^ (t' + 1) := by rw [mul_pow, mul_comm]

/-- Decision-tree depth of `parityVec n` under a restriction `ρ` equals `|Stars(ρ)|`. -/
theorem dtDepth_restrictBool_parityVec {n : ℕ} (ρ : Restriction n) :
    dtDepth (restrictBool (@parityVec n) ρ) = (stars ρ).card := by
  apply le_antisymm (dtDepth_restrictBool_le_stars _ ρ)
  obtain ⟨T, _, hev, hdep⟩ := exists_dtree_of_dtDepth (restrictBool (@parityVec n) ρ)
  have havg_le :
      avgSens (restrictBool (@parityVec n) ρ) ≤ (dtDepth (restrictBool (@parityVec n) ρ) : ℝ) := by
    have h := (avgSens_le_depth T).trans (Nat.cast_le.mpr hdep)
    rwa [hev] at h
  have havg_eq : avgSens (restrictBool (@parityVec n) ρ) = ((stars ρ).card : ℝ) := by
    rw [avgSens_eq_sum_inf]
    have hinf : ∀ i : Fin n, coordInf (restrictBool (@parityVec n) ρ) i =
        if i ∈ stars ρ then (1 : ℝ) else 0 := by
      intro i
      unfold coordInf restrictBool
      by_cases hi : i ∈ stars ρ
      · rw [ite_eq_left hi]
        have hρi : ρ i = none := (Finset.mem_filter.mp hi).2
        have hall : ∀ x : Fin n → Bool,
            parityVec (completeAssign ρ (flipBit x i)) ≠ parityVec (completeAssign ρ x) := by
          intro x
          have hcomp : completeAssign ρ (flipBit x i) = flipBit (completeAssign ρ x) i := by
            funext j; by_cases hj : j = i
            · subst hj; simp [completeAssign, hρi, flipBit]
            · simp [completeAssign, flipBit, hj]
          rw [hcomp, parityVec_flipBit]
          cases parityVec (completeAssign ρ x) <;> decide
        have hfilt : Finset.univ.filter (fun x : Fin n → Bool =>
            parityVec (completeAssign ρ (flipBit x i)) ≠ parityVec (completeAssign ρ x)) =
            Finset.univ := by ext x; simp [hall x]
        rw [hfilt, Finset.card_univ, card_boolFun]
        push_cast; rw [← mul_pow]; norm_num
      · rw [ite_eq_right hi]
        have hρi : ρ i ≠ none := by intro h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hρi
        have hall : ∀ x : Fin n → Bool,
            completeAssign ρ (flipBit x i) = completeAssign ρ x := by
          intro x; funext j; by_cases hj : j = i
          · subst hj; simp [completeAssign, hb]
          · simp [completeAssign, flipBit, hj]
        simp [hall]
    simp_rw [hinf, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ stars ρ) = stars ρ := by ext i; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [havg_eq] at havg_le
  exact_mod_cast havg_le

/-- **§1.1(3) (Rossman 2019):** `PARITY_n` (`1 ≤ n`) is `lam`-critical if and only if `n ≤ lam`. -/
theorem parityVec_criticality_exact {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    IsCritical (@parityVec n) lam ↔ (n : ℝ) ≤ lam := by
  constructor
  · intro hcrit
    have hbound : ∀ p : ℝ, 0 < p → p ≤ 1 → (n : ℝ) * (1 - p) ^ (n - 1) ≤ lam := by
      intro p hp0 hp1
      have h1 :
          binPMF n p 1 ≤ restrictProb p (fun ρ => 1 ≤ dtDepth (restrictBool (@parityVec n) ρ)) := by
        rw [← restrictProb_stars_eq n p 1]
        apply restrictProb_mono (le_of_lt hp0) hp1
        intro ρ hcard
        rw [dtDepth_restrictBool_parityVec, hcard]
      have h2 := h1.trans (hcrit.2 p (le_of_lt hp0) hp1 1)
      have hpmf : binPMF n p 1 = p * ((n : ℝ) * (1 - p) ^ (n - 1)) := by
        unfold binPMF; simp [Nat.choose_one_right]; ring
      rw [hpmf, pow_one] at h2
      exact le_of_mul_le_mul_left h2 hp0
    by_contra hlt
    push Not at hlt
    let δ : ℝ := (n : ℝ) - lam
    have hδ : 0 < δ := by linarith
    let p : ℝ := min 1 (δ / (2 * (n : ℝ) ^ 2))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hp0 : 0 < p := lt_min (by norm_num) (div_pos hδ (by positivity))
    have hp1 : p ≤ 1 := min_le_left _ _
    have hp_le : p ≤ δ / (2 * (n : ℝ) ^ 2) := min_le_right _ _
    have hbern : 1 - ((n - 1 : ℕ) : ℝ) * p ≤ (1 - p) ^ (n - 1) := by
      have := one_add_mul_le_pow (a := -p) (by linarith : (-2 : ℝ) ≤ -p) (n - 1)
      have hsub : (1 : ℝ) + -p = 1 - p := by ring
      rw [hsub] at this
      linarith
    have hnp : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p ≤ δ / 2 := by
      have hnm : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have h1 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p ≤ (n : ℝ) ^ 2 * p := by
        have := mul_le_mul_of_nonneg_left hnm (le_of_lt hn_pos)
        nlinarith
      have h2 : (n : ℝ) ^ 2 * p ≤ δ / 2 := by
        have hsq : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
        have := (le_div_iff₀ hsq).mp hp_le
        linarith
      exact h1.trans h2
    have hlam := hbound p hp0 hp1
    have hlb : (n : ℝ) - δ / 2 ≤ (n : ℝ) * (1 - p) ^ (n - 1) := by nlinarith
    linarith
  · intro hle
    exact (isCritical_of_n_vars hn (@parityVec n)).mono hle

/-- **Average Sensitivity vs. Criticality:** Every `lam`-critical Boolean function satisfies
`avgSens f ≤ lam` (tight for `PARITY_n`, where `avgSens = n = lam`). -/
theorem avgSens_le_criticality {n : ℕ} {f : (Fin n → Bool) → Bool} {lam : ℝ}
    (hf : IsCritical f lam) : avgSens f ≤ lam := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) hf.1
  have hfor : ∀ p : ℝ, 0 < p → p * lam < 1 → avgSens f ≤ lam / (1 - p * lam) := by
    intro p hp0 hplam
    have hp1 : p ≤ 1 := by nlinarith [hf.1]
    have h1 : p * avgSens f = restrictExpect p (fun ρ => avgSens (restrictBool f ρ)) :=
      (avgSens_random_restriction p f).symm
    have h2 : restrictExpect p (fun ρ => avgSens (restrictBool f ρ)) ≤
        restrictExpect p (fun ρ => (dtDepth (restrictBool f ρ) : ℝ)) := by
      unfold restrictExpect
      apply Finset.sum_le_sum; intro ρ _
      apply mul_le_mul_of_nonneg_left _ (restrictPMF_nonneg (le_of_lt hp0) hp1 ρ)
      obtain ⟨T, _, hev, hdep⟩ := exists_dtree_of_dtDepth (restrictBool f ρ)
      show avgSens (restrictBool f ρ) ≤ (dtDepth (restrictBool f ρ) : ℝ)
      have h := (avgSens_le_depth T).trans (Nat.cast_le.mpr hdep)
      rwa [hev] at h
    have htail :
        restrictExpect p (fun ρ => (dtDepth (restrictBool f ρ) : ℝ)) =
          ∑ t ∈ Finset.Icc 1 n, restrictProb p (fun ρ => t ≤ dtDepth (restrictBool f ρ)) := by
      classical
      unfold restrictExpect restrictProb
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ρ _
      have hcard :
          ∑ t ∈ Finset.Icc 1 n, (if t ≤ dtDepth (restrictBool f ρ) then restrictPMF p ρ else 0) =
            restrictPMF p ρ * (dtDepth (restrictBool f ρ) : ℝ) := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.Icc 1 n).filter (fun t => t ≤ dtDepth (restrictBool f ρ)) =
            Finset.Icc 1 (dtDepth (restrictBool f ρ)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_Icc]
          have hle := dtDepth_le_n (restrictBool f ρ)
          omega
        rw [hfilt, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
      rw [← hcard]
      apply Finset.sum_congr rfl; intro t _
      by_cases hle : t ≤ dtDepth (restrictBool f ρ) <;> simp [hle]
    have hgeom :
        ∑ t ∈ Finset.Icc 1 n, restrictProb p (fun ρ => t ≤ dtDepth (restrictBool f ρ)) ≤
          p * lam / (1 - p * lam) := by
      have hsub :
          ∑ t ∈ Finset.Icc 1 n, restrictProb p (fun ρ => t ≤ dtDepth (restrictBool f ρ)) ≤
            ∑ t ∈ Finset.Icc 1 n, (p * lam) ^ t :=
        Finset.sum_le_sum (fun t _ => hf.2 p (le_of_lt hp0) hp1 t)
      have hsum_geom :
          ∑ t ∈ Finset.Icc 1 n, (p * lam) ^ t ≤ p * lam / (1 - p * lam) := by
        have h1m : 0 < 1 - p * lam := by linarith
        rw [le_div_iff₀ h1m]
        have hshift :
            ∑ t ∈ Finset.Icc 1 n, (p * lam) ^ t =
              (p * lam) * ∑ k ∈ Finset.range n, (p * lam) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega
          · intro t₁ ht₁ t₂ ht₂ h; simp only [Finset.mem_Icc] at ht₁ ht₂; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro t ht; simp only [Finset.mem_Icc] at ht
            rw [← pow_succ']; congr 1; omega
        rw [hshift, mul_assoc, geom_sum_mul_neg]
        have hpow_nn : 0 ≤ (p * lam) ^ n := pow_nonneg (by positivity) n
        have hpl_nn : 0 ≤ p * lam := by positivity
        nlinarith [mul_nonneg hpl_nn hpow_nn]
      exact hsub.trans hsum_geom
    have hcomb : p * avgSens f ≤ p * (lam / (1 - p * lam)) := by
      have : p * avgSens f ≤ p * lam / (1 - p * lam) := by linarith
      simpa [mul_div_assoc] using this
    exact le_of_mul_le_mul_left hcomb hp0
  by_contra hgt
  push Not at hgt
  let δ : ℝ := avgSens f - lam
  have hδ : 0 < δ := by linarith
  let q : ℝ := min (1 / 2) (δ / (2 * (lam + δ)))
  have hq0 : 0 < q := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hq1 : q ≤ 1 / 2 := min_le_left _ _
  have hq2 : q ≤ δ / (2 * (lam + δ)) := min_le_right _ _
  let p : ℝ := q / lam
  have hp0 : 0 < p := div_pos hq0 hlam_pos
  have hplam : p * lam = q := div_mul_cancel₀ q (ne_of_gt hlam_pos)
  have hle := hfor p hp0 (by linarith)
  rw [hplam] at hle
  have h1q : 0 < 1 - q := by linarith
  have hmul := (le_div_iff₀ h1q).mp hle
  have hqbound : q * (lam + δ) ≤ δ / 2 := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (lam + δ))).mp hq2
    linarith
  nlinarith

/-! ## Section 2: Analytic Inequalities (`Lemmas 9–12` and Nonnegative-Exponent Repair) -/

/-- **Lemma 9 (Rossman 2019, Exact Series):** For every integer `s ≥ 1` and `ε ∈ (0, 1]`,
`∑' k : ℕ, (1 - ε)^{k + s} * C(k + s - 1, s - 1) = ((1 - ε) / ε) ^ s`. -/
theorem lemma9_neg_binom_hasSum {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    HasSum (fun k : ℕ => (1 - ε) ^ (k + s) * (Nat.choose (k + s - 1) (s - 1) : ℝ))
      (((1 - ε) / ε) ^ s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  clear hs
  induction m with
  | zero =>
      simp only [zero_add, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one]
      have hgeom : HasSum (fun k : ℕ => (1 - ε) ^ k) (1 - (1 - ε))⁻¹ :=
        hasSum_geometric_of_lt_one (by linarith) (by linarith)
      have hmul := hgeom.mul_left (1 - ε)
      have hval : (1 - ε) * (1 - (1 - ε))⁻¹ = (1 - ε) / ε := by
        have hne : ε ≠ 0 := ne_of_gt hε0
        field_simp [hne]; ring
      rw [hval] at hmul
      simpa [pow_succ'] using hmul
  | succ m ih =>
      have hgeom1 : HasSum (fun j : ℕ => (1 - ε) ^ (j + 1)) ((1 - ε) / ε) := by
        have hg := (hasSum_geometric_of_lt_one
          (by linarith : 0 ≤ 1 - ε) (by linarith : 1 - ε < 1)).mul_left (1 - ε)
        have hval : (1 - ε) * (1 - (1 - ε))⁻¹ = (1 - ε) / ε := by
          have hne : ε ≠ 0 := ne_of_gt hε0
          field_simp [hne]; ring
        rw [hval] at hg
        simpa [pow_succ'] using hg
      have h1nn : ∀ k : ℕ, 0 ≤ (1 - ε) ^ (k + (m + 1)) * (Nat.choose (k + m) m : ℝ) := fun k => by
        have : 0 ≤ 1 - ε := by linarith
        positivity
      have h2nn : ∀ j : ℕ, 0 ≤ (1 - ε) ^ (j + 1) := fun j => by
        have : 0 ≤ 1 - ε := by linarith
        positivity
      have h1nn' : ∀ k : ℕ, 0 ≤ (1 - ε) ^ (k + (m + 1)) *
          (Nat.choose (k + (m + 1) - 1) ((m + 1) - 1) : ℝ) := fun k => by
        simpa [Nat.add_sub_cancel] using h1nn k
      have hsumm : Summable (fun ab : ℕ × ℕ =>
          ((1 - ε) ^ (ab.1 + (m + 1)) * (Nat.choose (ab.1 + (m + 1) - 1) ((m + 1) - 1) : ℝ)) *
            (1 - ε) ^ (ab.2 + 1)) := by
        apply summable_of_sum_le (c := ((1 - ε) / ε) ^ (m + 1) * ((1 - ε) / ε))
        · intro ab; exact mul_nonneg (h1nn' ab.1) (h2nn ab.2)
        · intro F
          let F₁ := F.image Prod.fst
          let F₂ := F.image Prod.snd
          have hsub : F ⊆ F₁ ×ˢ F₂ := fun ab hab =>
            Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hab, Finset.mem_image_of_mem _ hab⟩
          have hle1 : ∑ ab ∈ F,
              ((1 - ε) ^ (ab.1 + (m + 1)) * (Nat.choose (ab.1 + (m + 1) - 1) ((m + 1) - 1) : ℝ)) *
                (1 - ε) ^ (ab.2 + 1) ≤
              ∑ ab ∈ F₁ ×ˢ F₂,
                ((1 - ε) ^ (ab.1 + (m + 1)) * (Nat.choose (ab.1 + (m + 1) - 1) ((m + 1) - 1) : ℝ)) *
                  (1 - ε) ^ (ab.2 + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ab _ _ => mul_nonneg (h1nn' ab.1) (h2nn ab.2))
          have hprod_sum :
              ∑ ab ∈ F₁ ×ˢ F₂,
                ((1 - ε) ^ (ab.1 + (m + 1)) * (Nat.choose (ab.1 + (m + 1) - 1) ((m + 1) - 1) : ℝ)) *
                  (1 - ε) ^ (ab.2 + 1) =
                (∑ k ∈ F₁, (1 - ε) ^ (k + (m + 1)) *
                    (Nat.choose (k + (m + 1) - 1) ((m + 1) - 1) : ℝ)) *
                  (∑ j ∈ F₂, (1 - ε) ^ (j + 1)) := by
            rw [Finset.sum_product, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.mul_sum]
          rw [hprod_sum] at hle1
          have hb1 : ∑ k ∈ F₁,
              (1 - ε) ^ (k + (m + 1)) * (Nat.choose (k + (m + 1) - 1) ((m + 1) - 1) : ℝ) ≤
                ((1 - ε) / ε) ^ (m + 1) :=
            sum_le_hasSum F₁ (fun k _ => h1nn' k) ih
          have hb2 : ∑ j ∈ F₂, (1 - ε) ^ (j + 1) ≤ (1 - ε) / ε :=
            sum_le_hasSum F₂ (fun j _ => h2nn j) hgeom1
          exact hle1.trans (mul_le_mul hb1 hb2 (Finset.sum_nonneg (fun j _ => h2nn j))
            (pow_nonneg (div_nonneg (by linarith) (le_of_lt hε0)) _))
      have hprod := ih.mul hgeom1 hsumm
      have htarget : ((1 - ε) / ε) ^ (m + 1) * ((1 - ε) / ε) = ((1 - ε) / ε) ^ (m + 2) := by
        ring
      rw [htarget] at hprod
      have hsum_anti : ∀ k : ℕ,
          ∑ ab ∈ Finset.antidiagonal k,
              ((1 - ε) ^ (ab.1 + (m + 1)) * (Nat.choose (ab.1 + (m + 1) - 1) ((m + 1) - 1) : ℝ)) *
                (1 - ε) ^ (ab.2 + 1) =
            (1 - ε) ^ (k + (m + 2)) * (Nat.choose (k + (m + 2) - 1) ((m + 2) - 1) : ℝ) := by
        intro k
        have hterm : ∀ ab ∈ Finset.antidiagonal k,
            ((1 - ε) ^ (ab.1 + (m + 1)) * (Nat.choose (ab.1 + (m + 1) - 1) ((m + 1) - 1) : ℝ)) *
              (1 - ε) ^ (ab.2 + 1) =
            (1 - ε) ^ (k + (m + 2)) * (Nat.choose (ab.1 + m) m : ℝ) := by
          intro ab hab
          have hab' : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
          have hexp : (ab.1 + (m + 1)) + (ab.2 + 1) = k + (m + 2) := by omega
          have hsub1 : ab.1 + (m + 1) - 1 = ab.1 + m := by omega
          have hsub2 : (m + 1) - 1 = m := by omega
          rw [hsub1, hsub2]
          calc
            (1 - ε) ^ (ab.1 + (m + 1)) * (Nat.choose (ab.1 + m) m : ℝ) * (1 - ε) ^ (ab.2 + 1)
                = ((1 - ε) ^ (ab.1 + (m + 1)) * (1 - ε) ^ (ab.2 + 1)) *
                    (Nat.choose (ab.1 + m) m : ℝ) := by ring
            _ = (1 - ε) ^ (k + (m + 2)) * (Nat.choose (ab.1 + m) m : ℝ) := by
                  rw [← pow_add, hexp]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        congr 1
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => (Nat.choose (i + m) m : ℝ))]
        have hstick :
            ∑ i ∈ Finset.range (k + 1), Nat.choose (i + m) m = Nat.choose (k + m + 1) (m + 1) := by
          clear hterm
          induction k with
          | zero => simp
          | succ k ihk =>
              rw [Finset.sum_range_succ, ihk]
              have h1 : k + 1 + m = k + m + 1 := by omega
              rw [h1, Nat.choose_succ_succ (k + m + 1) m]
              simp only [Nat.succ_eq_add_one]
              omega
        have hsub1 : k + (m + 2) - 1 = k + m + 1 := by omega
        have hsub2 : (m + 2) - 1 = m + 1 := by omega
        rw [hsub1, hsub2]
        exact_mod_cast hstick
      have hs_eq :
          HasSum (fun k : ℕ => ∑ ab ∈ Finset.antidiagonal k,
            ((1 - ε) ^ (ab.1 + (m + 1)) * (Nat.choose (ab.1 + (m + 1) - 1) ((m + 1) - 1) : ℝ)) *
              (1 - ε) ^ (ab.2 + 1)) (((1 - ε) / ε) ^ (m + 2)) := by
        let e : (Σ k : ℕ, {ab : ℕ × ℕ // ab ∈ Finset.antidiagonal k}) ≃ ℕ × ℕ :=
          { toFun := fun x => x.2.1
            invFun := fun ab => ⟨ab.1 + ab.2, ⟨ab, Finset.mem_antidiagonal.mpr rfl⟩⟩
            left_inv := fun ⟨k, ⟨ab, hab⟩⟩ => by
              have hk : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
              subst hk; rfl
            right_inv := fun _ => rfl }
        have hsig := e.hasSum_iff.mpr hprod
        have hfib := hsig.sigma (fun _ => hasSum_fintype _)
        convert hfib using 1
        funext k
        exact (Finset.sum_coe_sort (Finset.antidiagonal k) (fun ab =>
          (1 - ε) ^ (ab.1 + (m + 1)) * (Nat.choose (ab.1 + (m + 1) - 1) ((m + 1) - 1) : ℝ) *
            (1 - ε) ^ (ab.2 + 1))).symm
      convert hs_eq using 1
      funext k; exact (hsum_anti k).symm

/-- **Lemma 9 (Finite Partial Sum Bound):** For every `s ≥ 1`, `N : ℕ`, and `ε ∈ (0, 1]`,
`∑ t ∈ Finset.Icc s N, (1 - ε)^t * C(t - 1, s - 1) ≤ ((1 - ε) / ε)^s`. -/
theorem lemma9_neg_binom_partial_le {s : ℕ} (hs : 1 ≤ s) (N : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∑ t ∈ Finset.Icc s N, (1 - ε) ^ t * (Nat.choose (t - 1) (s - 1) : ℝ) ≤
      ((1 - ε) / ε) ^ s := by
  have hhas := lemma9_neg_binom_hasSum hs hε0 hε1
  have hshift :
      ∑ t ∈ Finset.Icc s N, (1 - ε) ^ t * (Nat.choose (t - 1) (s - 1) : ℝ) =
        ∑ k ∈ Finset.range (N + 1 - s),
          (1 - ε) ^ (k + s) * (Nat.choose (k + s - 1) (s - 1) : ℝ) := by
    refine Finset.sum_bij (fun t _ => t - s) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ h; simp only [Finset.mem_Icc] at ht₁ ht₂; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨k + s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; simp only [Finset.mem_Icc] at ht
      have heq : t - s + s = t := Nat.sub_add_cancel ht.1
      rw [heq]
  rw [hshift]
  exact sum_le_hasSum (Finset.range (N + 1 - s)) (fun k _ => by
    have : 0 ≤ 1 - ε := by linarith
    positivity) hhas

/-- **Lemma 10 (Rossman 2019):** For all real `a, b, c ≥ 0` (with `0 < c`),
`(a / c + 1) ^ c * (b + 1) ≤ ((a + b) / (c + 1) + 1) ^ (c + 1)`. -/
theorem lemma10_log_product_ineq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    (a / c + 1) ^ c * (b + 1) ≤ ((a + b) / (c + 1) + 1) ^ (c + 1) := by
  have hc1 : 0 < c + 1 := by linarith
  have hw1 : 0 ≤ c / (c + 1) := by positivity
  have hw2 : 0 ≤ 1 / (c + 1) := by positivity
  have hwsum : c / (c + 1) + 1 / (c + 1) = 1 := by field_simp [ne_of_gt hc1]
  have hx : 0 ≤ a / c + 1 := by positivity
  have hy : 0 ≤ b + 1 := by linarith
  have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hx hy hwsum
  have hrhs : c / (c + 1) * (a / c + 1) + 1 / (c + 1) * (b + 1) = (a + b) / (c + 1) + 1 := by
    field_simp [ne_of_gt hc, ne_of_gt hc1]; ring
  rw [hrhs] at ham
  have hpow := Real.rpow_le_rpow (by positivity) ham (le_of_lt hc1)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx, ← Real.rpow_mul hy] at hpow
  have he1 : c / (c + 1) * (c + 1) = c := div_mul_cancel₀ c (ne_of_gt hc1)
  have he2 : 1 / (c + 1) * (c + 1) = 1 := div_mul_cancel₀ 1 (ne_of_gt hc1)
  rw [he1, he2, Real.rpow_one] at hpow
  exact hpow

/-- **Lemma 11 (Rossman 2019):** For all `d ≥ 1` and `m : Fin d → ℕ` with `1 ≤ m i`,
`∏ i, (ln (m i) + 1) ≤ ((1 / d) * ln (∏ i, m i) + 1) ^ d`. -/
theorem lemma11_prod_log_add_one {d : ℕ} (hd : 1 ≤ d) (m : Fin d → ℕ) (hm : ∀ i, 1 ≤ m i) :
    ∏ i : Fin d, (Real.log (m i : ℝ) + 1) ≤
      ((1 / (d : ℝ)) * Real.log (∏ i : Fin d, (m i : ℝ)) + 1) ^ d := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hw : ∀ _i : Fin d, 0 ≤ (1 : ℝ) / (d : ℝ) := fun _ => by positivity
  have hwsum : ∑ _i : Fin d, (1 : ℝ) / (d : ℝ) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hdpos]
  have hpos : ∀ i : Fin d, 0 ≤ Real.log (m i : ℝ) + 1 := fun i => by
    have h1 : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm i
    linarith [Real.log_nonneg h1]
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin d => (1 : ℝ) / (d : ℝ)) (fun i => Real.log (m i : ℝ) + 1)
    (fun i _ => hw i) hwsum (fun i _ => hpos i)
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hpos i) _) ham d
  have hlhs : (∏ i : Fin d, (Real.log (m i : ℝ) + 1) ^ ((1 : ℝ) / (d : ℝ))) ^ d =
      ∏ i : Fin d, (Real.log (m i : ℝ) + 1) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl; intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos i), one_div_mul_cancel (ne_of_gt hdpos),
      Real.rpow_one]
  have hrhs : ∑ i : Fin d, (1 : ℝ) / (d : ℝ) * (Real.log (m i : ℝ) + 1) =
      (1 / (d : ℝ)) * Real.log (∏ i : Fin d, (m i : ℝ)) + 1 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hlog : Real.log (∏ i : Fin d, (m i : ℝ)) = ∑ i : Fin d, Real.log (m i : ℝ) := by
      rw [Real.log_prod]
      intro i _
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hm i))
    rw [hlog]
    simp [Finset.sum_const, nsmul_eq_mul, mul_add, ne_of_gt hdpos]
  rw [hlhs, hrhs] at hpow
  exact hpow

/-- **Repaired Lemma 12 (Rossman 2019, generalized to `t : I → ℝ≥0` and upper bound `1 ≤ M`):**
For any finite set `I`, sub-distribution `μ : I → ℝ` (`0 ≤ μ i`, `∑ μ i ≤ 1`), nonnegative
weights `t : I → ℝ` (`0 ≤ t i`), `1 ≤ s`, and `1 ≤ M` with `∑ i ∈ I, exp (t i) * μ i ≤ M`,
`∑ i ∈ I, (t i / s) ^ s * μ i ≤ ((1 / s) * ln M + 1) ^ s`. -/
theorem lemma12_convexity_subdist {ι : Type*} (I : Finset ι) {μ t : ι → ℝ} {s M : ℝ}
    (hμ0 : ∀ i ∈ I, 0 ≤ μ i) (hμ1 : ∑ i ∈ I, μ i ≤ 1)
    (ht0 : ∀ i ∈ I, 0 ≤ t i) (hs : 1 ≤ s) (hM1 : 1 ≤ M)
    (hsumM : ∑ i ∈ I, Real.exp (t i) * μ i ≤ M) :
    ∑ i ∈ I, (t i / s) ^ s * μ i ≤ ((1 / s) * Real.log M + 1) ^ s := by
  have hspos : 0 < s := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have ha1 : 1 ≤ (1 / s) * Real.log M + 1 := by
    have : 0 ≤ (1 / s) * Real.log M := by positivity
    linarith
  let lam : ℝ := ∑ i ∈ I, μ i
  have hlam0 : 0 ≤ lam := Finset.sum_nonneg hμ0
  by_cases hlam_eq : lam = 0
  · have hzero : ∀ i ∈ I, μ i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hμ0).mp hlam_eq
    have hlhs : ∑ i ∈ I, (t i / s) ^ s * μ i = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hzero i hi, mul_zero])
    rw [hlhs]
    exact Real.rpow_nonneg (by linarith) s
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_eq)
    let ν : ι → ℝ := fun i => μ i / lam
    have hν0 : ∀ i ∈ I, 0 ≤ ν i := fun i hi => div_nonneg (hμ0 i hi) (le_of_lt hlam_pos)
    have hνsum : ∑ i ∈ I, ν i = 1 := by
      simp only [ν, ← Finset.sum_div]
      exact div_self (ne_of_gt hlam_pos)
    let u0 : ℝ := ∑ i ∈ I, Real.exp (t i) * ν i
    have hu0_ge1 : 1 ≤ u0 := by
      calc
        (1 : ℝ) = ∑ i ∈ I, 1 * ν i := by simp [hνsum]
        _ ≤ ∑ i ∈ I, Real.exp (t i) * ν i :=
              Finset.sum_le_sum (fun i hi =>
                mul_le_mul_of_nonneg_right (Real.one_le_exp (ht0 i hi)) (hν0 i hi))
    have hu0_pos : 0 < u0 := by linarith
    let b : ℝ := (1 / s) * Real.log u0 + 1
    have hb1 : 1 ≤ b := by
      have : 0 ≤ (1 / s) * Real.log u0 := mul_nonneg (by positivity) (Real.log_nonneg hu0_ge1)
      linarith
    have hbpos : 0 < b := by linarith
    have hjensen : ∑ i ∈ I, ((1 / s) * t i + 1) ^ s * ν i ≤ b ^ s := by
      have hpt : ∀ i ∈ I, ((1 / s) * t i + 1) ^ s ≤
          b ^ s * (1 + (Real.exp (t i) / u0 - 1) / b) := by
        intro i hi
        let r : ℝ := Real.exp (t i) / u0
        have hrpos : 0 < r := div_pos (Real.exp_pos _) hu0_pos
        have hratio_eq : ((1 / s) * t i + 1) / b = 1 + Real.log r / (s * b) := by
          have hlogr : Real.log r = t i - Real.log u0 := by
            rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hu0_pos), Real.log_exp]
          rw [hlogr]
          have hsb : s * b = Real.log u0 + s := by
            simp only [b]; field_simp [ne_of_gt hspos]
          field_simp [ne_of_gt hspos, ne_of_gt hbpos]
          linarith
        have hexp_le : (((1 / s) * t i + 1) / b) ^ s ≤ r ^ (1 / b) := by
          rw [hratio_eq]
          have h1 : 1 + Real.log r / (s * b) ≤ Real.exp (Real.log r / (s * b)) := by
            linarith [Real.add_one_le_exp (Real.log r / (s * b))]
          have hbase_nn : 0 ≤ 1 + Real.log r / (s * b) := by
            rw [← hratio_eq]; have := ht0 i hi; positivity
          have h2 := Real.rpow_le_rpow hbase_nn h1 (le_of_lt hspos)
          rw [← Real.exp_mul] at h2
          have hexp_eq : Real.log r / (s * b) * s = Real.log r * (1 / b) := by
            field_simp [ne_of_gt hspos, ne_of_gt hbpos]
          rw [hexp_eq, ← Real.rpow_def_of_pos hrpos] at h2
          exact h2
        have ham : r ^ (1 / b) ≤ 1 + (r - 1) / b := by
          have hw1 : 0 ≤ 1 / b := by positivity
          have hw2 : 0 ≤ 1 - 1 / b := by
            have : 1 / b ≤ 1 := (div_le_one hbpos).mpr hb1
            linarith
          have hwsum : 1 / b + (1 - 1 / b) = 1 := by ring
          have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (le_of_lt hrpos)
            (by norm_num : (0 : ℝ) ≤ 1) hwsum
          rw [Real.one_rpow, mul_one] at hgm
          have hrhs_eq : 1 / b * r + (1 - 1 / b) * 1 = 1 + (r - 1) / b := by ring
          rwa [hrhs_eq] at hgm
        have hcomb := hexp_le.trans ham
        rw [Real.div_rpow (by have := ht0 i hi; positivity) (le_of_lt hbpos),
          div_le_iff₀ (Real.rpow_pos_of_pos hbpos s)] at hcomb
        linarith
      calc
        ∑ i ∈ I, ((1 / s) * t i + 1) ^ s * ν i
            ≤ ∑ i ∈ I, (b ^ s * (1 + (Real.exp (t i) / u0 - 1) / b)) * ν i :=
              Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hpt i hi) (hν0 i hi))
        _ = b ^ s * ∑ i ∈ I, (1 + (Real.exp (t i) / u0 - 1) / b) * ν i := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ = b ^ s * 1 := by
              congr 1
              have hsplit :
                  ∑ i ∈ I, (1 + (Real.exp (t i) / u0 - 1) / b) * ν i =
                    (∑ i ∈ I, ν i) +
                    ((∑ i ∈ I, Real.exp (t i) * ν i) / u0 - ∑ i ∈ I, ν i) / b := by
                have h1 : ∀ i ∈ I, (1 + (Real.exp (t i) / u0 - 1) / b) * ν i =
                    ν i + (Real.exp (t i) * ν i / u0 - ν i) / b := by intro i _; ring
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
                congr 1
                rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div]
              rw [hsplit, hνsum]
              change 1 + (u0 / u0 - 1) / b = 1
              rw [div_self (ne_of_gt hu0_pos)]; ring
        _ = b ^ s := mul_one _
    have hu0_le : u0 ≤ M / lam := by
      simp only [u0, ν]
      have hrew :
          ∑ i ∈ I, Real.exp (t i) * (μ i / lam) = (∑ i ∈ I, Real.exp (t i) * μ i) / lam := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hsumM (le_of_lt hlam_pos)
    let a : ℝ := (1 / s) * Real.log M + 1
    have hapos : 0 < a := by linarith
    have hb_le : b ≤ a - (1 / s) * Real.log lam := by
      have hlog_le : Real.log u0 ≤ Real.log (M / lam) := Real.log_le_log hu0_pos hu0_le
      rw [Real.log_div (by linarith) (ne_of_gt hlam_pos)] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / s)
      simp only [b, a]; linarith
    have hlam_step : lam * (a - (1 / s) * Real.log lam) ^ s ≤ a ^ s := by
      have hneg : 0 ≤ -(Real.log lam) := neg_nonneg.mpr (Real.log_nonpos (le_of_lt hlam_pos) hμ1)
      have ha_sub_nn : 0 ≤ a - (1 / s) * Real.log lam := by
        have : 0 ≤ (1 / s) * (-Real.log lam) := mul_nonneg (by positivity) hneg
        linarith
      have h1 : (a - (1 / s) * Real.log lam) / a = 1 + (-Real.log lam) / (s * a) := by
        field_simp [ne_of_gt hspos, ne_of_gt hapos]; ring
      have h2 : ((a - (1 / s) * Real.log lam) / a) ^ s ≤ lam ^ (-(1 / a)) := by
        rw [h1]
        have he : 1 + (-Real.log lam) / (s * a) ≤ Real.exp ((-Real.log lam) / (s * a)) := by
          linarith [Real.add_one_le_exp ((-Real.log lam) / (s * a))]
        have hp := Real.rpow_le_rpow (by rw [← h1]; exact div_nonneg ha_sub_nn (le_of_lt hapos))
          he (le_of_lt hspos)
        rw [← Real.exp_mul] at hp
        have hexp : (-Real.log lam) / (s * a) * s = Real.log lam * (-(1 / a)) := by
          field_simp [ne_of_gt hspos, ne_of_gt hapos]
        rw [hexp, ← Real.rpow_def_of_pos hlam_pos] at hp
        exact hp
      have h3 : lam * ((a - (1 / s) * Real.log lam) / a) ^ s ≤ 1 := by
        calc
          lam * ((a - (1 / s) * Real.log lam) / a) ^ s
              ≤ lam * lam ^ (-(1 / a)) := mul_le_mul_of_nonneg_left h2 (le_of_lt hlam_pos)
          _ = lam ^ (1 : ℝ) * lam ^ (-(1 / a)) := by rw [Real.rpow_one]
          _ = lam ^ (1 - 1 / a) := by rw [← Real.rpow_add hlam_pos]; ring_nf
          _ ≤ 1 := Real.rpow_le_one (le_of_lt hlam_pos) hμ1 (by
                have : 1 / a ≤ 1 := (div_le_one hapos).mpr ha1
                linarith)
      rw [Real.div_rpow ha_sub_nn (le_of_lt hapos)] at h3
      have h3' : lam * (a - (1 / s) * Real.log lam) ^ s / a ^ s ≤ 1 := by
        simpa [mul_div_assoc] using h3
      rwa [div_le_one (Real.rpow_pos_of_pos hapos s)] at h3'
    calc
      ∑ i ∈ I, (t i / s) ^ s * μ i
          = lam * ∑ i ∈ I, (t i / s) ^ s * ν i := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
              simp only [ν]; field_simp [ne_of_gt hlam_pos]
      _ ≤ lam * ∑ i ∈ I, ((1 / s) * t i + 1) ^ s * ν i := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hlam_pos)
              apply Finset.sum_le_sum; intro i hi
              apply mul_le_mul_of_nonneg_right _ (hν0 i hi)
              apply Real.rpow_le_rpow (div_nonneg (ht0 i hi) (le_of_lt hspos)) _ (le_of_lt hspos)
              linarith [show t i / s = (1 / s) * t i by ring]
      _ ≤ lam * b ^ s := mul_le_mul_of_nonneg_left hjensen (le_of_lt hlam_pos)
      _ ≤ lam * (a - (1 / s) * Real.log lam) ^ s := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hlam_pos)
              exact Real.rpow_le_rpow (by linarith) hb_le (le_of_lt hspos)
      _ ≤ a ^ s := hlam_step

/-- **Width-1 Logarithm Witness (`ln 2 < 7/10 < 1`):**
Explains why Rossman's printed hypothesis `t : I → ℝ≥1` in Lemma 12 is violated by Lemma 17 on
width-1 DNF terms (`t = |V_ℓ| * ln 2 = ln 2 < 1`), motivating the generalization to `t : I → ℝ≥0`. -/
theorem log_two_lt_one_witness : Real.log 2 < 7 / 10 ∧ Real.log 2 < 1 := by
  have h1 : Real.log 2 < 7 / 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2718281828 : ℝ) / 1000000000 < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have hpow : (2 : ℝ) ^ 10 < (Real.exp (7 / 10)) ^ 10 := by
      rw [← Real.exp_nat_mul]
      have h7 : ((10 : ℕ) : ℝ) * (7 / 10) = 7 := by norm_num
      rw [h7, show Real.exp 7 = (Real.exp 1) ^ 7 by rw [← Real.exp_nat_mul]; norm_num]
      have hnum : (2 : ℝ) ^ 10 < ((2718281828 : ℝ) / 1000000000) ^ 7 := by norm_num
      exact lt_of_lt_of_le hnum (pow_le_pow_left₀ (by norm_num) (le_of_lt he) 7)
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hge 10
    linarith
  exact ⟨h1, by linarith⟩

/-- **Lemma 12 Unguarded Counterexample:**
Without the `1 ≤ M` guard (i.e., when `∑ exp(t i) μ i < 1`), the literal printed right-hand side
`((1/s) ln(∑ exp(t i) μ i) + 1)^s` can be strictly negative while the left-hand side is positive
(witnessed at `I = {0}`, `s = 1`, `t(0) = 1`, `μ(0) = e^{-5}`). -/
theorem lemma12_unguarded_counterexample :
    let μ : Fin 1 → ℝ := fun _ => Real.exp (-5)
    let t : Fin 1 → ℝ := fun _ => 1
    (∀ i, 0 ≤ μ i) ∧ (∑ i : Fin 1, μ i ≤ 1) ∧ (∀ i, 1 ≤ t i) ∧
      ((1 / 1) * Real.log (∑ i : Fin 1, Real.exp (t i) * μ i) + 1) ^ (1 : ℝ) <
        ∑ i : Fin 1, (t i / 1) ^ (1 : ℝ) * μ i := by
  refine ⟨fun _ => le_of_lt (Real.exp_pos _), ?_, fun _ => le_refl 1, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, div_one,
      Real.rpow_one, one_mul]
    rw [← Real.exp_add, show (1 : ℝ) + -5 = -4 by norm_num, Real.log_exp]
    linarith [Real.exp_pos (-5)]

/-! ## Section 3: Fourier Degree Tail and Exponential Fourier `L₂` Tail (`Theorem 14(3)–(4)`) -/

/-- **Theorem 14(3) (Rossman 2019):** Every `lam`-critical Boolean function `f` satisfies the
Fourier-degree tail bound `Pr_{ρ ~ R_p}[t ≤ fourierDeg (f|_ρ)] ≤ (p * lam)^t`. -/
theorem rossman19_theorem14_deg_tail {n : ℕ} {f : (Fin n → Bool) → Bool} {lam : ℝ}
    (hcrit : IsCritical f lam) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    restrictProb p (fun ρ => t ≤ fourierDeg (restrictBool f ρ)) ≤ (p * lam) ^ t := by
  exact (restrictProb_mono hp0 hp1 (fun ρ h => h.trans (fourierDeg_le_dtDepth _))).trans
    (hcrit.2 p hp0 hp1 t)

/-- Product of fixed-coordinate signs `∏_{i ∈ S, ρ i = some b} boolSign b` induced by `ρ` on `S`. -/
def restrSign {n : ℕ} (ρ : Restriction n) (S : Finset (Fin n)) : ℝ :=
  ∏ i ∈ S, match ρ i with
    | none => (1 : ℝ)
    | some b => boolSign b

/-- Factoring a parity character `χ_S(completeAssign ρ x)` into fixed signs times live stars. -/
theorem fourierChar_completeAssign {n : ℕ} (ρ : Restriction n) (S : Finset (Fin n))
    (x : Fin n → Bool) :
    fourierChar S (completeAssign ρ x) = restrSign ρ S * fourierChar (S ∩ stars ρ) x := by
  unfold fourierChar restrSign
  have hinter :
      ∏ i ∈ S ∩ stars ρ, boolSign (x i) =
        ∏ i ∈ S, match ρ i with | none => boolSign (x i) | some _ => (1 : ℝ) := by
    have hfilt : S ∩ stars ρ = S.filter (fun i => ρ i = none) := by
      ext i; simp [stars]
    rw [hfilt, Finset.prod_filter]
    apply Finset.prod_congr rfl; intro i _
    cases hρ : ρ i <;> simp
  rw [hinter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  cases hρ : ρ i with
  | none => simp [completeAssign, hρ]
  | some b => simp [completeAssign, hρ]

/-- Exact Fourier coefficients of `restrictBool f ρ` in terms of the Fourier spectrum of `f`. -/
theorem fourierCoeff_restrictBool {n : ℕ} (f : (Fin n → Bool) → Bool) (ρ : Restriction n)
    (T : Finset (Fin n)) :
    fourierCoeff (pm1 (restrictBool f ρ)) T =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ∩ stars ρ = T),
        fourierCoeff (pm1 f) S * restrSign ρ S := by
  change (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, pm1 (restrictBool f ρ) x * fourierChar T x = _
  have hexp : ∀ x : Fin n → Bool,
      pm1 (restrictBool f ρ) x * fourierChar T x =
        ∑ S : Finset (Fin n),
          (fourierCoeff (pm1 f) S * restrSign ρ S) *
            (fourierChar (S ∩ stars ρ) x * fourierChar T x) := by
    intro x
    have hinv : pm1 (restrictBool f ρ) x =
        ∑ S : Finset (Fin n), fourierCoeff (pm1 f) S * fourierChar S (completeAssign ρ x) := by
      simpa [pm1, restrictBool] using fourier_inversion (pm1 f) (completeAssign ρ x)
    rw [hinv, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro S _
    rw [fourierChar_completeAssign]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ S : Finset (Fin n),
      (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
          (fourierCoeff (pm1 f) S * restrSign ρ S) *
            (fourierChar (S ∩ stars ρ) x * fourierChar T x) =
        if S ∩ stars ρ = T then fourierCoeff (pm1 f) S * restrSign ρ S else 0 := by
    intro S
    rw [← Finset.mul_sum]
    have hring :
        (2 : ℝ)⁻¹ ^ n * ((fourierCoeff (pm1 f) S * restrSign ρ S) *
            ∑ x : Fin n → Bool, fourierChar (S ∩ stars ρ) x * fourierChar T x) =
          (fourierCoeff (pm1 f) S * restrSign ρ S) *
            ((2 : ℝ)⁻¹ ^ n *
              ∑ x : Fin n → Bool, fourierChar (S ∩ stars ρ) x * fourierChar T x) := by ring
    rw [hring, fourierChar_orthog]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_filter]

/- Helper: coordinate-wise weight factor for the Fourier exponential moment identity. -/
private noncomputable def fourierMomentCoordWeight {n : ℕ} (p c : ℝ) (S₁ S₂ : Finset (Fin n))
    (i : Fin n) (o : Option Bool) : ℝ :=
  match o with
  | none =>
      if (i ∈ S₁ ↔ i ∈ S₂) then (if i ∈ S₁ then p * c else p) else 0
  | some b =>
      ((1 - p) / 2) * (if i ∈ S₁ then boolSign b else 1) * (if i ∈ S₂ then boolSign b else 1)

/-- **Exact Fourier Exponential-Moment Identity under Random Restrictions:**
For every Boolean function `f : (Fin n → Bool) → Bool` and all real parameters `p, c : ℝ`,
`𝔼_{ρ ~ R_p}[∑_T c^{|T|} (f|_ρ)̂(T)²] = ∑_S f̂(S)² (1 + p (c - 1))^{|S|}`. -/
theorem restrictExpect_fourier_exp_moment {n : ℕ} (f : (Fin n → Bool) → Bool) (p c : ℝ) :
    restrictExpect p (fun ρ =>
        ∑ T : Finset (Fin n), c ^ T.card * (fourierCoeff (pm1 (restrictBool f ρ)) T) ^ 2) =
      ∑ S : Finset (Fin n), (fourierCoeff (pm1 f) S) ^ 2 * (1 + p * (c - 1)) ^ S.card := by
  have hinner : ∀ ρ : Restriction n,
      ∑ T : Finset (Fin n), c ^ T.card * (fourierCoeff (pm1 (restrictBool f ρ)) T) ^ 2 =
        ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
          fourierCoeff (pm1 f) S₁ * fourierCoeff (pm1 f) S₂ *
            (if S₁ ∩ stars ρ = S₂ ∩ stars ρ then
              c ^ (S₁ ∩ stars ρ).card * restrSign ρ S₁ * restrSign ρ S₂
            else 0) := by
    intro ρ
    have hsq : ∀ T : Finset (Fin n),
        c ^ T.card * (fourierCoeff (pm1 (restrictBool f ρ)) T) ^ 2 =
          ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
            if S₁ ∩ stars ρ = T ∧ S₂ ∩ stars ρ = T then
              c ^ T.card * (fourierCoeff (pm1 f) S₁ * restrSign ρ S₁) *
                (fourierCoeff (pm1 f) S₂ * restrSign ρ S₂)
            else 0 := by
      intro T
      rw [fourierCoeff_restrictBool, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro S₁ _
      by_cases h1 : S₁ ∩ stars ρ = T
      · simp only [h1, ↓reduceIte, true_and]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro S₂ _
        by_cases h2 : S₂ ∩ stars ρ = T
        · simp [h2]; ring
        · simp [h2]
      · simp only [h1, ↓reduceIte, false_and]
        simp
    simp_rw [hsq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S₂ _
    by_cases h12 : S₁ ∩ stars ρ = S₂ ∩ stars ρ
    · rw [ite_eq_left h12, Finset.sum_eq_single (S₁ ∩ stars ρ)]
      · simp [h12]; ring
      · intro T _ hT; simp [Ne.symm hT]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right h12, mul_zero]
      apply Finset.sum_eq_zero; intro T _
      have hne : ¬ (S₁ ∩ stars ρ = T ∧ S₂ ∩ stars ρ = T) := by
        rintro ⟨h1, h2⟩; exact h12 (h1.trans h2.symm)
      simp [hne]
  have hfactor : ∀ (S₁ S₂ : Finset (Fin n)) (ρ : Restriction n),
      restrictPMF p ρ *
          (if S₁ ∩ stars ρ = S₂ ∩ stars ρ then
            c ^ (S₁ ∩ stars ρ).card * restrSign ρ S₁ * restrSign ρ S₂
          else 0) =
        ∏ i : Fin n, fourierMomentCoordWeight p c S₁ S₂ i (ρ i) := by
    intro S₁ S₂ ρ
    by_cases h12 : S₁ ∩ stars ρ = S₂ ∩ stars ρ
    · rw [ite_eq_left h12]
      have hiff : ∀ i : Fin n, ρ i = none → (i ∈ S₁ ↔ i ∈ S₂) := by
        intro i hρ
        have hi : i ∈ stars ρ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hρ⟩
        have hmem := Finset.ext_iff.mp h12 i
        simpa [Finset.mem_inter, hi] using hmem
      have hpow : c ^ (S₁ ∩ stars ρ).card =
          ∏ i : Fin n, if ρ i = none ∧ i ∈ S₁ then c else 1 := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2; ext i; simp [stars, and_comm]
      have hsign : ∀ S : Finset (Fin n),
          restrSign ρ S =
            ∏ i : Fin n, if i ∈ S then
              (match ρ i with | none => (1 : ℝ) | some b => boolSign b) else 1 := by
        intro S
        unfold restrSign
        rw [← Finset.prod_filter]
        have hf : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
        rw [hf]
      rw [hpow, hsign S₁, hsign S₂]
      unfold restrictPMF
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      cases hρ : ρ i with
      | none =>
          have hi12 : i ∈ S₁ ↔ i ∈ S₂ := hiff i hρ
          unfold fourierMomentCoordWeight
          simp only [hi12, ↓reduceIte, true_and, coordPMF]
          by_cases h1 : i ∈ S₁ <;> simp
      | some b =>
          unfold fourierMomentCoordWeight
          simp only [reduceCtorEq, false_and, ↓reduceIte, coordPMF]
          ring
    · rw [ite_eq_right h12, mul_zero]
      have hex : ∃ i : Fin n, ρ i = none ∧ ¬ (i ∈ S₁ ↔ i ∈ S₂) := by
        by_contra hall; push Not at hall
        apply h12; ext i
        simp only [Finset.mem_inter, stars, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, hρ⟩; exact ⟨(hall i hρ).mp h1, hρ⟩
        · rintro ⟨h2, hρ⟩; exact ⟨(hall i hρ).mpr h2, hρ⟩
      obtain ⟨i, hρ, hne⟩ := hex
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      unfold fourierMomentCoordWeight
      simp [hρ, hne]
  have hsum_pair : ∀ S₁ S₂ : Finset (Fin n),
      ∑ ρ : Restriction n,
          restrictPMF p ρ *
            (if S₁ ∩ stars ρ = S₂ ∩ stars ρ then
              c ^ (S₁ ∩ stars ρ).card * restrSign ρ S₁ * restrSign ρ S₂
            else 0) =
        if S₁ = S₂ then (1 + p * (c - 1)) ^ S₁.card else 0 := by
    intro S₁ S₂
    simp_rw [hfactor S₁ S₂]
    rw [← Fintype.prod_sum (fourierMomentCoordWeight p c S₁ S₂)]
    have hcoord : ∀ i : Fin n,
        ∑ o : Option Bool, fourierMomentCoordWeight p c S₁ S₂ i o =
          if (i ∈ S₁ ↔ i ∈ S₂) then (if i ∈ S₁ then 1 + p * (c - 1) else 1) else 0 := by
      intro i
      rw [Fintype.sum_option, Fintype.sum_bool]
      unfold fourierMomentCoordWeight
      by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
      · simp [h1, h2, boolSign]; ring
      · simp [h1, h2, boolSign]
      · simp [h1, h2, boolSign]
      · simp [h1, h2]
    simp_rw [hcoord]
    by_cases h12 : S₁ = S₂
    · subst h12
      simp only [iff_self, ↓reduceIte, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
      have hcard : (Finset.univ.filter (fun i : Fin n => i ∈ S₁)).card = S₁.card := by
        congr 1; ext i; simp
      rw [hcard]
    · rw [ite_eq_right h12]
      have hex : ∃ i : Fin n, ¬ (i ∈ S₁ ↔ i ∈ S₂) := by
        by_contra hall; push Not at hall
        exact h12 (Finset.ext hall)
      obtain ⟨i, hi⟩ := hex
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
  unfold restrictExpect
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S₁ _
  rw [Finset.sum_comm]
  have hS₂ :
      ∑ S₂ : Finset (Fin n), ∑ ρ : Restriction n,
          restrictPMF p ρ *
            (fourierCoeff (pm1 f) S₁ * fourierCoeff (pm1 f) S₂ *
              (if S₁ ∩ stars ρ = S₂ ∩ stars ρ then
                c ^ (S₁ ∩ stars ρ).card * restrSign ρ S₁ * restrSign ρ S₂
              else 0)) =
        ∑ S₂ : Finset (Fin n),
          (fourierCoeff (pm1 f) S₁ * fourierCoeff (pm1 f) S₂) *
            (if S₁ = S₂ then (1 + p * (c - 1)) ^ S₁.card else 0) := by
    apply Finset.sum_congr rfl; intro S₂ _
    have hpull :
        ∑ ρ : Restriction n,
            restrictPMF p ρ *
              (fourierCoeff (pm1 f) S₁ * fourierCoeff (pm1 f) S₂ *
                (if S₁ ∩ stars ρ = S₂ ∩ stars ρ then
                  c ^ (S₁ ∩ stars ρ).card * restrSign ρ S₁ * restrSign ρ S₂
                else 0)) =
          (fourierCoeff (pm1 f) S₁ * fourierCoeff (pm1 f) S₂) *
            ∑ ρ : Restriction n, restrictPMF p ρ *
              (if S₁ ∩ stars ρ = S₂ ∩ stars ρ then
                c ^ (S₁ ∩ stars ρ).card * restrSign ρ S₁ * restrSign ρ S₂
              else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ρ _; ring
    rw [hpull, hsum_pair S₁ S₂]
  rw [hS₂, Finset.sum_eq_single S₁]
  · simp [sq]
  · intro S₂ _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd (Finset.mem_univ S₁) hnot

/-- For `1 ≤ c`, the Fourier exponential moment is bounded by `c ^ (fourierDeg g)`. -/
theorem fourier_exp_moment_le_pow_deg {n : ℕ} (g : (Fin n → Bool) → Bool) {c : ℝ} (hc : 1 ≤ c) :
    ∑ T : Finset (Fin n), c ^ T.card * (fourierCoeff (pm1 g) T) ^ 2 ≤ c ^ (fourierDeg g) := by
  have hparseval : ∑ T : Finset (Fin n), (fourierCoeff (pm1 g) T) ^ 2 = 1 := by
    rw [← parseval_identity]
    have hsq : ∀ x : Fin n → Bool, (pm1 g x) ^ 2 = 1 := by
      intro x; unfold pm1 boolSign; cases g x <;> norm_num
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, card_boolFun, nsmul_eq_mul, mul_one]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  calc
    ∑ T : Finset (Fin n), c ^ T.card * (fourierCoeff (pm1 g) T) ^ 2
        ≤ ∑ T : Finset (Fin n), c ^ (fourierDeg g) * (fourierCoeff (pm1 g) T) ^ 2 := by
          apply Finset.sum_le_sum; intro T _
          by_cases hT : T.card ≤ fourierDeg g
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hT) (sq_nonneg _)
          · have hzero := fourierCoeff_eq_zero_of_gt_fourierDeg (Nat.lt_of_not_ge hT)
            simp [hzero]
    _ = c ^ (fourierDeg g) * ∑ T : Finset (Fin n), (fourierCoeff (pm1 g) T) ^ 2 := by
          rw [← Finset.mul_sum]
    _ = c ^ (fourierDeg g) := by rw [hparseval, mul_one]

/-- Fourier degree of any Boolean function on `n` variables is at most `n`. -/
theorem fourierDeg_le_n {n : ℕ} (g : (Fin n → Bool) → Bool) : fourierDeg g ≤ n := by
  unfold fourierDeg
  apply Finset.sup_le; intro S _
  exact (Finset.card_le_univ S).trans (by simp)

/-- Exact finite summation-by-parts identity for powers `c ^ d` when `d ≤ n`. -/
private theorem pow_eq_one_add_sum_filter (c : ℝ) {d n : ℕ} (hd : d ≤ n) :
    c ^ d = 1 + (c - 1) * ∑ t ∈ Finset.range n, if t + 1 ≤ d then c ^ t else 0 := by
  have hfilt :
      ∑ t ∈ Finset.range n, (if t + 1 ≤ d then c ^ t else 0) =
        ∑ t ∈ Finset.range d, c ^ t := by
    rw [← Finset.sum_filter]
    congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]
  clear hd n hfilt
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, ← ih]
      ring

/-- Geometric partial sum bound `∑ t < n, (1/2)^t ≤ 2`. -/
private theorem sum_half_pow_le_two (n : ℕ) :
    ∑ t ∈ Finset.range n, ((1 : ℝ) / 2) ^ t ≤ 2 := by
  have heq : ∑ t ∈ Finset.range n, ((1 : ℝ) / 2) ^ t = 2 - 2 * ((1 : ℝ) / 2) ^ n := by
    induction n with
    | zero => norm_num
    | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [heq]
  have hnn : 0 ≤ 2 * ((1 : ℝ) / 2) ^ n := by positivity
  linarith

/-- Under the Fourier-degree tail bound `(p * lam)^t`, the exponential moment of `fourierDeg`
at `c = 1 / (2 * p * lam)` is at most `2` for every `p ∈ (0, 1 / (2 * lam)]`. -/
theorem restrictExpect_pow_fourierDeg_le_two {n : ℕ} {f : (Fin n → Bool) → Bool} {lam : ℝ}
    (hlam : 1 ≤ lam)
    (hdeg : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ t : ℕ,
      restrictProb p (fun ρ => t ≤ fourierDeg (restrictBool f ρ)) ≤ (p * lam) ^ t)
    {p : ℝ} (hp0 : 0 < p) (hp_le : p ≤ 1 / (2 * lam)) :
    restrictExpect p (fun ρ => (1 / (2 * p * lam)) ^ fourierDeg (restrictBool f ρ)) ≤ 2 := by
  have hplam_pos : 0 < p * lam := mul_pos hp0 (by linarith)
  have h2plam_le : 2 * p * lam ≤ 1 := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * lam)).mp hp_le
    linarith
  have hp1 : p ≤ 1 := hp_le.trans (by
    rw [div_le_one (by linarith : (0 : ℝ) < 2 * lam)]; linarith)
  let c : ℝ := 1 / (2 * p * lam)
  have hc1 : 1 ≤ c := by
    dsimp only [c]; rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * p * lam)]; linarith
  have hc0 : 0 ≤ c := by linarith
  have hrew :
      restrictExpect p (fun ρ => c ^ fourierDeg (restrictBool f ρ)) =
        1 + (c - 1) * ∑ t ∈ Finset.range n,
          c ^ t * restrictProb p (fun ρ => t + 1 ≤ fourierDeg (restrictBool f ρ)) := by
    unfold restrictExpect
    have hexp : ∀ ρ : Restriction n,
        restrictPMF p ρ * c ^ fourierDeg (restrictBool f ρ) =
          restrictPMF p ρ + (c - 1) * ∑ t ∈ Finset.range n,
            c ^ t * (if t + 1 ≤ fourierDeg (restrictBool f ρ) then restrictPMF p ρ else 0) := by
      intro ρ
      rw [pow_eq_one_add_sum_filter c (fourierDeg_le_n (restrictBool f ρ))]
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (restrictPMF p ρ) (c - 1), mul_assoc,
        Finset.mul_sum]
      congr 2
      apply Finset.sum_congr rfl; intro t _
      split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, restrictPMF_sum_eq_one, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    rw [← Finset.mul_sum]
    unfold restrictProb
    congr 1
    apply Finset.sum_congr rfl; intro ρ _
    by_cases h : t + 1 ≤ fourierDeg (restrictBool f ρ) <;> simp [h]
  rw [hrew]
  have hsum_le :
      ∑ t ∈ Finset.range n,
          c ^ t * restrictProb p (fun ρ => t + 1 ≤ fourierDeg (restrictBool f ρ)) ≤
        (p * lam) * ∑ t ∈ Finset.range n, ((1 : ℝ) / 2) ^ t := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro t _
    have ht := hdeg p (le_of_lt hp0) hp1 (t + 1)
    have hmul := mul_le_mul_of_nonneg_left ht (pow_nonneg hc0 t)
    have hsim : c ^ t * (p * lam) ^ (t + 1) = (p * lam) * ((1 : ℝ) / 2) ^ t := by
      rw [pow_succ', ← mul_assoc, mul_comm (c ^ t) (p * lam), mul_assoc, ← mul_pow]
      have hcp : c * (p * lam) = 1 / 2 := by
        dsimp only [c]; field_simp [ne_of_gt hplam_pos]
      rw [hcp]
    linarith
  have hc_sub : (c - 1) * (p * lam) ≤ 1 / 2 := by
    have hcp : (c - 1) * (p * lam) = 1 / 2 - p * lam := by
      dsimp only [c]; field_simp [ne_of_gt hplam_pos]
    linarith
  calc
    1 + (c - 1) * ∑ t ∈ Finset.range n,
          c ^ t * restrictProb p (fun ρ => t + 1 ≤ fourierDeg (restrictBool f ρ))
        ≤ 1 + (c - 1) * ((p * lam) * ∑ t ∈ Finset.range n, ((1 : ℝ) / 2) ^ t) := by
          gcongr
    _ = 1 + ((c - 1) * (p * lam)) * ∑ t ∈ Finset.range n, ((1 : ℝ) / 2) ^ t := by ring
    _ ≤ 1 + (1 / 2) * 2 := by
          have hnn : 0 ≤ (c - 1) * (p * lam) := mul_nonneg (by linarith) (le_of_lt hplam_pos)
          have hsnn : 0 ≤ ∑ t ∈ Finset.range n, ((1 : ℝ) / 2) ^ t :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          have h1 := mul_le_mul hc_sub (sum_half_pow_le_two n) hsnn (by norm_num)
          linarith
    _ = 2 := by norm_num

/-- Elementary Lipschitz bound for powers: for `1 ≤ x` and `0 ≤ p ≤ x`,
`x ^ k - (x - p) ^ k ≤ p * k * x ^ k`. -/
private theorem pow_sub_le_mul_pow {x p : ℝ} (hx : 1 ≤ x) (hp0 : 0 ≤ p) (hpx : p ≤ x) (k : ℕ) :
    x ^ k - (x - p) ^ k ≤ p * (k : ℝ) * x ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
      have hx0 : 0 ≤ x := by linarith
      have hxp0 : 0 ≤ x - p := by linarith
      have h1 : x ^ (m + 1) - (x - p) ^ (m + 1) =
          p * x ^ m + (x - p) * (x ^ m - (x - p) ^ m) := by
        rw [pow_succ', pow_succ']; ring
      have h2 : p * x ^ m ≤ p * x ^ (m + 1) := by
        rw [pow_succ']
        have hxm : 0 ≤ x ^ m := pow_nonneg hx0 m
        exact mul_le_mul_of_nonneg_left (by nlinarith : x ^ m ≤ x * x ^ m) hp0
      have h3 : (x - p) * (x ^ m - (x - p) ^ m) ≤ x * (p * (m : ℝ) * x ^ m) := by
        have hdiff_nn : 0 ≤ x ^ m - (x - p) ^ m := by
          have := pow_le_pow_left₀ hxp0 (by linarith : x - p ≤ x) m; linarith
        exact mul_le_mul (by linarith) ih hdiff_nn hx0
      have h4 : x * (p * (m : ℝ) * x ^ m) = p * (m : ℝ) * x ^ (m + 1) := by
        rw [pow_succ']; ring
      rw [h1, Nat.cast_add, Nat.cast_one]
      linarith

/-- **Sharp Exponential Fourier Tail Bound (`Theorem 14(3) ⇒ (4)` Strengthened):**
If `1 ≤ lam` and `Pr_{R_p}[t ≤ fourierDeg(f|_ρ)] ≤ (p * lam)^t` for all `p ∈ [0, 1]` and `t`,
then `fourierTailWeightGe f k ≤ 2 * (1 + 1 / (2 * lam))⁻¹ ^ k` for all `k : ℕ`. -/
theorem rossman19_theorem14_fourier_tail_sharp_of_deg_tail {n : ℕ} {f : (Fin n → Bool) → Bool}
    {lam : ℝ} (hlam : 1 ≤ lam)
    (hdeg : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ t : ℕ,
      restrictProb p (fun ρ => t ≤ fourierDeg (restrictBool f ρ)) ≤ (p * lam) ^ t)
    (k : ℕ) :
    fourierTailWeightGe f k ≤ 2 * (1 + 1 / (2 * lam))⁻¹ ^ k := by
  let b : ℝ := 1 / (2 * lam)
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hpoint : ∀ p : ℝ, 0 < p → p ≤ b →
      fourierTailWeightGe f k * (1 + b - p) ^ k ≤ 2 := by
    intro p hp0 hpb
    have hp1 : p ≤ 1 := hpb.trans (by
      dsimp only [b]; rw [div_le_one (by linarith : (0 : ℝ) < 2 * lam)]; linarith)
    let c : ℝ := 1 / (2 * p * lam)
    have h2plam_le : 2 * p * lam ≤ 1 := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * lam)).mp hpb
      linarith
    have hc1 : 1 ≤ c := by
      dsimp only [c]; rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p * lam)]; linarith
    have hbase : 1 + p * (c - 1) = 1 + b - p := by
      dsimp only [b, c]; field_simp [ne_of_gt hp0, (by linarith : lam ≠ 0)]; ring
    have h1le : 1 ≤ 1 + b - p := by linarith
    have htail_le :
        fourierTailWeightGe f k * (1 + b - p) ^ k ≤
          ∑ S : Finset (Fin n), (fourierCoeff (pm1 f) S) ^ 2 * (1 + p * (c - 1)) ^ S.card := by
      rw [hbase, fourierTailWeightGe, Finset.sum_mul]
      calc
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ≤ S.card),
            (fourierCoeff (pm1 f) S) ^ 2 * (1 + b - p) ^ k
            ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => k ≤ S.card),
                (fourierCoeff (pm1 f) S) ^ 2 * (1 + b - p) ^ S.card := by
              apply Finset.sum_le_sum; intro S hS
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ h1le (Finset.mem_filter.mp hS).2) (sq_nonneg _)
        _ ≤ ∑ S : Finset (Fin n), (fourierCoeff (pm1 f) S) ^ 2 * (1 + b - p) ^ S.card := by
              apply Finset.sum_le_univ_sum_of_nonneg
              intro S; exact mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _)
    have hexp_le :
        restrictExpect p (fun ρ =>
            ∑ T : Finset (Fin n), c ^ T.card * (fourierCoeff (pm1 (restrictBool f ρ)) T) ^ 2) ≤
          restrictExpect p (fun ρ => c ^ fourierDeg (restrictBool f ρ)) := by
      unfold restrictExpect
      apply Finset.sum_le_sum; intro ρ _
      exact mul_le_mul_of_nonneg_left
        (fourier_exp_moment_le_pow_deg (restrictBool f ρ) hc1)
        (restrictPMF_nonneg (le_of_lt hp0) hp1 ρ)
    calc
      fourierTailWeightGe f k * (1 + b - p) ^ k
          ≤ ∑ S : Finset (Fin n), (fourierCoeff (pm1 f) S) ^ 2 * (1 + p * (c - 1)) ^ S.card :=
            htail_le
      _ = restrictExpect p (fun ρ =>
            ∑ T : Finset (Fin n), c ^ T.card * (fourierCoeff (pm1 (restrictBool f ρ)) T) ^ 2) :=
            (restrictExpect_fourier_exp_moment f p c).symm
      _ ≤ restrictExpect p (fun ρ => c ^ fourierDeg (restrictBool f ρ)) := hexp_le
      _ ≤ 2 := restrictExpect_pow_fourierDeg_le_two hlam hdeg hp0 hpb
  have hlim : fourierTailWeightGe f k * (1 + b) ^ k ≤ 2 := by
    by_contra hgt
    push Not at hgt
    let a : ℝ := fourierTailWeightGe f k
    let x : ℝ := 1 + b
    have hx1 : 1 ≤ x := by dsimp only [x]; linarith
    have hx_pos : 0 < x := by linarith
    have ha_nn : 0 ≤ a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have ha_pos : 0 < a := by
      by_contra hle; push Not at hle
      have ha0 : a = 0 := le_antisymm hle ha_nn
      change 2 < a * x ^ k at hgt
      rw [ha0] at hgt; norm_num at hgt
    let δ : ℝ := a * x ^ k - 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    let D : ℝ := 2 * a * ((k : ℝ) + 1) * x ^ k
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    let p : ℝ := min b (δ / D)
    have hp_pos : 0 < p := lt_min hb_pos (div_pos hδ_pos hD_pos)
    have hpb : p ≤ b := min_le_left _ _
    have hpδ : p ≤ δ / D := min_le_right _ _
    have hpx : p ≤ x := hpb.trans (by dsimp only [x]; linarith)
    have hbound := hpoint p hp_pos hpb
    have hdiff := pow_sub_le_mul_pow hx1 (le_of_lt hp_pos) hpx k
    have hmul : a * (x ^ k - (x - p) ^ k) ≤ δ / 2 := by
      calc
        a * (x ^ k - (x - p) ^ k) ≤ a * (p * (k : ℝ) * x ^ k) :=
          mul_le_mul_of_nonneg_left hdiff (le_of_lt ha_pos)
        _ ≤ a * (p * ((k : ℝ) + 1) * x ^ k) := by
          have hk : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
          gcongr
        _ = p * (D / 2) := by dsimp only [D]; ring
        _ ≤ (δ / D) * (D / 2) := by gcongr
        _ = δ / 2 := by field_simp [ne_of_gt hD_pos]
    have hax : a * (x - p) ^ k ≤ 2 := by simpa [a, x] using hbound
    dsimp only [δ] at hmul
    linarith
  have hpos : 0 < (1 + b) ^ k := pow_pos (by linarith) k
  rw [inv_pow]
  calc
    fourierTailWeightGe f k = (fourierTailWeightGe f k * (1 + b) ^ k) * ((1 + b) ^ k)⁻¹ := by
      field_simp [ne_of_gt hpos]
    _ ≤ 2 * ((1 + b) ^ k)⁻¹ := mul_le_mul_of_nonneg_right hlim (by positivity)

/-- **Sharp Exponential Fourier Tail for Critical Functions:**
Every `lam`-critical function satisfies `W^{≥ k}[f] ≤ 2 (1 + 1 / (2 λ))^{-k}`. -/
theorem rossman19_theorem14_fourier_tail_sharp {n : ℕ} {f : (Fin n → Bool) → Bool} {lam : ℝ}
    (hcrit : IsCritical f lam) (k : ℕ) :
    fourierTailWeightGe f k ≤ 2 * (1 + 1 / (2 * lam))⁻¹ ^ k :=
  rossman19_theorem14_fourier_tail_sharp_of_deg_tail hcrit.1
    (fun _ hp0 hp1 t => rossman19_theorem14_deg_tail hcrit hp0 hp1 t) k

/-- Elementary comparison `(1 + 1 / (2 λ))⁻¹ ≤ exp (-1 / (e λ))` for all `1 ≤ λ`. -/
theorem inv_one_add_half_le_exp_neg_div_e {lam : ℝ} (hlam : 1 ≤ lam) :
    (1 + 1 / (2 * lam))⁻¹ ≤ Real.exp (-(1 / (Real.exp 1 * lam))) := by
  let z : ℝ := 1 / lam
  have hz0 : 0 < z := by dsimp only [z]; positivity
  have hz1 : z ≤ 1 := by dsimp only [z]; rw [div_le_one (by linarith)]; exact hlam
  have he : (27 : ℝ) / 10 < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  let y : ℝ := z / (3 * Real.exp 1)
  have hy_lt : y < 10 * z / 81 := by
    dsimp only [y]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1y_ge : 1 - 10 * z / 81 ≤ 1 - y := by linarith
  have h1y_pos : 0 ≤ 1 - 10 * z / 81 := by linarith
  have hlin : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hcube : (1 - 10 * z / 81) ^ 3 ≤ Real.exp (-(z / Real.exp 1)) := by
    have h1 := pow_le_pow_left₀ h1y_pos (h1y_ge.trans hlin) 3
    rw [← Real.exp_nat_mul] at h1
    have h3y : ((3 : ℕ) : ℝ) * -y = -(z / Real.exp 1) := by
      dsimp only [y]; field_simp [ne_of_gt (Real.exp_pos 1)]; ring
    rwa [h3y] at h1
  have hpoly : 1 ≤ (1 + z / 2) * (1 - 10 * z / 81) ^ 3 := by
    have hid :
        (2 + z) * (81 - 10 * z) ^ 3 - 2 * 81 ^ 3 =
          z * (10851 + (1 - z) * (126930 - 21300 * z) + 1000 * z ^ 2 * (1 - z)) := by ring
    have hnn : 0 ≤ (2 + z) * (81 - 10 * z) ^ 3 - 2 * 81 ^ 3 := by
      rw [hid]
      have h1 : 0 ≤ (1 - z) * (126930 - 21300 * z) := by nlinarith
      have h2 : 0 ≤ 1000 * z ^ 2 * (1 - z) := by nlinarith [sq_nonneg z]
      nlinarith
    have hdiv : (1 + z / 2) * (1 - 10 * z / 81) ^ 3 - 1 =
        ((2 + z) * (81 - 10 * z) ^ 3 - 2 * 81 ^ 3) / (2 * 81 ^ 3) := by ring
    have hge : 0 ≤ (1 + z / 2) * (1 - 10 * z / 81) ^ 3 - 1 := by
      rw [hdiv]; exact div_nonneg hnn (by norm_num)
    linarith
  have hprod : 1 ≤ (1 + z / 2) * Real.exp (-(z / Real.exp 1)) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hcube (by linarith))
  have hbase_eq : 1 + 1 / (2 * lam) = 1 + z / 2 := by
    dsimp only [z]; field_simp [(by linarith : lam ≠ 0)]
  have hexp_eq : -(1 / (Real.exp 1 * lam)) = -(z / Real.exp 1) := by
    dsimp only [z]; field_simp [ne_of_gt (Real.exp_pos 1), (by linarith : lam ≠ 0)]
  rw [hbase_eq, hexp_eq]
  have hpos : 0 < 1 + z / 2 := by linarith
  calc
    (1 + z / 2)⁻¹ = (1 + z / 2)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (1 + z / 2)⁻¹ * ((1 + z / 2) * Real.exp (-(z / Real.exp 1))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = Real.exp (-(z / Real.exp 1)) := by field_simp [ne_of_gt hpos]

/-- **Repaired Theorem 14(4) (Linial–Mansour–Nisan Fourier Tail from Degree Tail):**
Under `Pr_{R_p}[t ≤ fourierDeg(f|_ρ)] ≤ (p * lam)^t`, proves BOTH
`W^{≥ k}[f] ≤ 2 * exp (-k / (e * lam))` and `W^{≥ k}[f] ≤ 2 * e * exp (-k / (e * lam))`. -/
theorem rossman19_theorem14_fourier_tail_lmn_of_deg_tail {n : ℕ} {f : (Fin n → Bool) → Bool}
    {lam : ℝ} (hlam : 1 ≤ lam)
    (hdeg : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ t : ℕ,
      restrictProb p (fun ρ => t ≤ fourierDeg (restrictBool f ρ)) ≤ (p * lam) ^ t)
    (k : ℕ) :
    fourierTailWeightGe f k ≤ 2 * Real.exp (-(k : ℝ) / (Real.exp 1 * lam)) ∧
      fourierTailWeightGe f k ≤ 2 * Real.exp 1 * Real.exp (-(k : ℝ) / (Real.exp 1 * lam)) := by
  have hsharp := rossman19_theorem14_fourier_tail_sharp_of_deg_tail hlam hdeg k
  have hstep := inv_one_add_half_le_exp_neg_div_e hlam
  have hpow : (1 + 1 / (2 * lam))⁻¹ ^ k ≤ Real.exp (-(k : ℝ) / (Real.exp 1 * lam)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hstep k
    rw [← Real.exp_nat_mul] at h1
    have harg : (k : ℝ) * -(1 / (Real.exp 1 * lam)) = -(k : ℝ) / (Real.exp 1 * lam) := by ring
    rwa [harg] at h1
  have hb1 : fourierTailWeightGe f k ≤ 2 * Real.exp (-(k : ℝ) / (Real.exp 1 * lam)) :=
    hsharp.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hb2 : fourierTailWeightGe f k ≤
      2 * Real.exp 1 * Real.exp (-(k : ℝ) / (Real.exp 1 * lam)) := by
    have hexp_pos : 0 ≤ Real.exp (-(k : ℝ) / (Real.exp 1 * lam)) := le_of_lt (Real.exp_pos _)
    nlinarith
  exact ⟨hb1, hb2⟩

/-- **Repaired Theorem 14(4) (Rossman 2019, for `lam`-Critical Boolean Functions):**
Every `lam`-critical Boolean function satisfies `W^{≥ k}[f] ≤ 2 * exp(-k / (e * lam))` and
`W^{≥ k}[f] ≤ 2 * e * exp(-k / (e * lam))`. -/
theorem rossman19_theorem14_fourier_tail_lmn {n : ℕ} {f : (Fin n → Bool) → Bool} {lam : ℝ}
    (hcrit : IsCritical f lam) (k : ℕ) :
    fourierTailWeightGe f k ≤ 2 * Real.exp (-(k : ℝ) / (Real.exp 1 * lam)) ∧
      fourierTailWeightGe f k ≤ 2 * Real.exp 1 * Real.exp (-(k : ℝ) / (Real.exp 1 * lam)) :=
  rossman19_theorem14_fourier_tail_lmn_of_deg_tail hcrit.1
    (fun _ hp0 hp1 t => rossman19_theorem14_deg_tail hcrit hp0 hp1 t) k

/-- **Refutation of the Printed `-k / λ` Exponent in Rossman (2019) Theorem 14(4):**
At `λ = 2` and `k = 10`, the `[-1, 1]`-bounded real function
`g(x) = (1 / √15) χ_{[10]}(x)` concentrates Fourier weight `w = 1 / 15` at degree `10`, satisfies
the binomial degree-tail bound `w · Pr[Bin(10, p) ≥ t] ≤ (2 p)^t` for ALL `p ∈ [0, 1]` and ALL
`t ≥ 1`, yet strictly violates Rossman's printed bound `2e · e^{-10 / 2} = 2 / e^4 < 1 / 15`. -/
theorem rossman19_thm14_lmn_printed_bound_refutation :
    let g : (Fin 10 → Bool) → ℝ := fun x => (1 / Real.sqrt 15) * fourierChar Finset.univ x
    (∀ x, |g x| ≤ 1) ∧
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 10) => 10 ≤ S.card), (fourierCoeff g S) ^ 2 =
      (1 : ℝ) / 15) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ t : ℕ, 1 ≤ t →
      ((1 : ℝ) / 15) * binTailGe 10 p (t : ℝ) ≤ (p * 2) ^ t) ∧
    2 * Real.exp 1 * Real.exp (-(10 : ℝ) / 2) < (1 : ℝ) / 15 := by
  dsimp only
  have hsq15_pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hsq15_ge : 1 ≤ Real.sqrt 15 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have hchi : |fourierChar (Finset.univ : Finset (Fin 10)) x| = 1 := by
      unfold fourierChar
      rw [Finset.abs_prod]
      have h1 : ∀ i : Fin 10, |boolSign (x i)| = 1 := by
        intro i; unfold boolSign; cases x i <;> norm_num
      simp [h1]
    rw [abs_mul, hchi, mul_one, abs_of_pos (div_pos one_pos hsq15_pos)]
    exact div_le_one_of_le₀ hsq15_ge (le_of_lt hsq15_pos)
  · have hfilt : Finset.univ.filter (fun S : Finset (Fin 10) => 10 ≤ S.card) = {Finset.univ} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hcard
        exact Finset.eq_univ_of_card S (le_antisymm
          ((Finset.card_le_univ S).trans (by simp)) hcard)
      · intro hS; subst hS; simp
    rw [hfilt, Finset.sum_singleton]
    have hcoeff :
        fourierCoeff (fun x : Fin 10 → Bool => (1 / Real.sqrt 15) * fourierChar Finset.univ x)
          Finset.univ = 1 / Real.sqrt 15 := by
      unfold fourierCoeff
      have hpull :
          ∑ x : Fin 10 → Bool,
              ((1 / Real.sqrt 15) * fourierChar Finset.univ x) * fourierChar Finset.univ x =
            (1 / Real.sqrt 15) *
              ∑ x : Fin 10 → Bool, fourierChar Finset.univ x * fourierChar Finset.univ x := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      rw [hpull]
      have hring :
          (2 : ℝ)⁻¹ ^ 10 * ((1 / Real.sqrt 15) *
              ∑ x : Fin 10 → Bool, fourierChar Finset.univ x * fourierChar Finset.univ x) =
            (1 / Real.sqrt 15) * ((2 : ℝ)⁻¹ ^ 10 *
              ∑ x : Fin 10 → Bool, fourierChar Finset.univ x * fourierChar Finset.univ x) := by ring
      rw [hring, fourierChar_orthog]
      simp
    rw [hcoeff, one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  · intro p hp0 hp1 t ht
    by_cases ht10 : t ≤ 10
    · have htail := binTailGe_nat_le_choose_mul_pow 10 hp0 hp1 t
      have hch_all : ∀ m : Fin 10, Nat.choose 10 (m.val + 1) ≤ 15 * 2 ^ (m.val + 1) := by decide
      have hch : Nat.choose 10 t ≤ 15 * 2 ^ t := by
        have := hch_all ⟨t - 1, by omega⟩
        have ht1 : t - 1 + 1 = t := by omega
        simpa [ht1] using this
      have hchR : (Nat.choose 10 t : ℝ) ≤ 15 * (2 : ℝ) ^ t := by exact_mod_cast hch
      calc
        ((1 : ℝ) / 15) * binTailGe 10 p (t : ℝ)
            ≤ ((1 : ℝ) / 15) * ((Nat.choose 10 t : ℝ) * p ^ t) :=
              mul_le_mul_of_nonneg_left htail (by norm_num)
        _ ≤ ((1 : ℝ) / 15) * ((15 * (2 : ℝ) ^ t) * p ^ t) := by
              gcongr
        _ = (p * 2) ^ t := by rw [mul_pow]; ring
    · have hzero : binTailGe 10 p (t : ℝ) = 0 := by
        unfold binTailGe
        apply Finset.sum_eq_zero; intro k hk
        have h1 : k < 11 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        have h2 : (t : ℝ) ≤ (k : ℝ) := (Finset.mem_filter.mp hk).2
        have h3 : t ≤ k := by exact_mod_cast h2
        omega
      rw [hzero, mul_zero]
      positivity
  · have he : (5 : ℝ) / 2 < Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have he4 : (625 : ℝ) / 16 < (Real.exp 1) ^ 4 := by
      have h1 : ((5 : ℝ) / 2) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      norm_num at h1 ⊢; exact h1
    have hprod : Real.exp 1 * Real.exp (-(10 : ℝ) / 2) = ((Real.exp 1) ^ 4)⁻¹ := by
      rw [← Real.exp_add, show (1 : ℝ) + -(10 : ℝ) / 2 = -((4 : ℕ) * (1 : ℝ)) by norm_num,
        Real.exp_neg, Real.exp_nat_mul]
    rw [mul_assoc, hprod]
    have hpos : 0 < (Real.exp 1) ^ 4 := by positivity
    rw [show 2 * ((Real.exp 1) ^ 4)⁻¹ = 2 / (Real.exp 1) ^ 4 by rw [div_eq_mul_inv],
      div_lt_div_iff₀ hpos (by norm_num)]
    linarith

/-! ## Section 4: Sequential Restriction Coupling and Repaired Proposition 15 -/

/-- Compositional refinement of a restriction `ρ` by a follow-up restriction `δ`:
coordinates already fixed by `ρ` stay fixed; coordinates left as `*` by `ρ` receive `δ`. -/
def refineRestr {n : ℕ} (ρ δ : Restriction n) : Restriction n :=
  fun i => match ρ i with
    | some b => some b
    | none => δ i

/-- Partial order on restrictions: `τ` extends `ρ` (`ρ ⊆ τ`) when every bit fixed by `ρ`
is fixed to the same bit by `τ`. -/
def restrExtends {n : ℕ} (ρ τ : Restriction n) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, ρ i = some b → τ i = some b

/-- `refineRestr ρ δ` always extends `ρ`. -/
theorem restrExtends_refineRestr {n : ℕ} (ρ δ : Restriction n) :
    restrExtends ρ (refineRestr ρ δ) := by
  intro i b hρ
  simp [refineRestr, hρ]

/-- Completing `refineRestr ρ δ` with `x` equals completing `ρ` with `completeAssign δ x`. -/
theorem completeAssign_refineRestr {n : ℕ} (ρ δ : Restriction n) (x : Fin n → Bool) :
    completeAssign (refineRestr ρ δ) x = completeAssign ρ (completeAssign δ x) := by
  funext i
  cases hρ : ρ i <;> simp [completeAssign, refineRestr, hρ]

/-- Sequential Boolean restriction equals restriction by `refineRestr ρ δ`. -/
theorem restrictBool_refineRestr {n : ℕ} (f : (Fin n → Bool) → Bool) (ρ δ : Restriction n) :
    restrictBool (restrictBool f ρ) δ = restrictBool f (refineRestr ρ δ) := by
  funext x
  simp [restrictBool, completeAssign_refineRestr]

/-- Exact fiber sum of `refineRestr` under independent `R_p` and `R_q` equals `restrictPMF (p * q)`. -/
theorem restrictPMF_refineRestr_fiber {n : ℕ} (p q : ℝ) (τ : Restriction n) :
    ∑ ρ : Restriction n, ∑ δ : Restriction n,
        (if refineRestr ρ δ = τ then restrictPMF p ρ * restrictPMF q δ else 0) =
      restrictPMF (p * q) τ := by
  let e : Restriction n × Restriction n ≃ (Fin n → Option Bool × Option Bool) :=
    { toFun := fun p' i => (p'.1 i, p'.2 i)
      invFun := fun g => (fun i => (g i).1, fun i => (g i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hpair :
      ∑ ρ : Restriction n, ∑ δ : Restriction n,
          (if refineRestr ρ δ = τ then restrictPMF p ρ * restrictPMF q δ else 0) =
        ∑ g : Fin n → Option Bool × Option Bool,
          ∏ i : Fin n,
            if (match (g i).1 with | some b => some b | none => (g i).2) = τ i then
              coordPMF p (g i).1 * coordPMF q (g i).2
            else 0 := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ ?_
    intro ⟨ρ, δ⟩
    change (if refineRestr ρ δ = τ then restrictPMF p ρ * restrictPMF q δ else 0) =
      ∏ i : Fin n,
        if (match ρ i with | some b => some b | none => δ i) = τ i then
          coordPMF p (ρ i) * coordPMF q (δ i)
        else 0
    by_cases h : refineRestr ρ δ = τ
    · rw [ite_eq_left h]
      unfold restrictPMF
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      have hi : (match ρ i with | some b => some b | none => δ i) = τ i := by
        simpa [refineRestr] using congrFun h i
      rw [ite_eq_left hi]
    · rw [ite_eq_right h]
      have hex : ∃ i : Fin n, (match ρ i with | some b => some b | none => δ i) ≠ τ i := by
        by_contra hall; push Not at hall
        exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [ite_eq_right hi]
  rw [hpair, ← Fintype.prod_sum (fun (i : Fin n) (oo : Option Bool × Option Bool) =>
    if (match oo.1 with | some b => some b | none => oo.2) = τ i then
      coordPMF p oo.1 * coordPMF q oo.2
    else 0)]
  unfold restrictPMF
  apply Finset.prod_congr rfl; intro i _
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp_rw [Fintype.sum_option, Fintype.sum_bool]
  cases hτ : τ i with
  | none => simp [coordPMF]
  | some b => cases b <;> simp [coordPMF] <;> ring

/-- **Expectation Composition Law (`R_p ∘ R_q = R_{p * q}`):**
Taking expectation over independent `ρ ~ R_p` and `δ ~ R_q` of `g (refineRestr ρ δ)` equals
`restrictExpect (p * q) g`. -/
theorem restrictExpect_refineRestr {n : ℕ} (p q : ℝ) (g : Restriction n → ℝ) :
    ∑ ρ : Restriction n, restrictPMF p ρ *
        (∑ δ : Restriction n, restrictPMF q δ * g (refineRestr ρ δ)) =
      restrictExpect (p * q) g := by
  have h1 :
      ∑ ρ : Restriction n, restrictPMF p ρ *
          (∑ δ : Restriction n, restrictPMF q δ * g (refineRestr ρ δ)) =
        ∑ τ : Restriction n,
          (∑ ρ : Restriction n, ∑ δ : Restriction n,
            if refineRestr ρ δ = τ then restrictPMF p ρ * restrictPMF q δ else 0) * g τ := by
    symm
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ρ _
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro δ _
    rw [Finset.sum_eq_single (refineRestr ρ δ)]
    · simp; ring
    · intro τ _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [h1]
  unfold restrictExpect
  apply Finset.sum_congr rfl; intro τ _
  rw [restrictPMF_refineRestr_fiber p q τ]

/-- **Probability Composition Law (`R_p ∘ R_q = R_{p * q}`):**
`Pr_{τ ~ R_{p * q}}[E τ] = ∑ ρ, restrictPMF p ρ * Pr_{δ ~ R_q}[E (refineRestr ρ δ)]`. -/
theorem restrictProb_refineRestr {n : ℕ} (p q : ℝ) (E : Restriction n → Prop) :
    restrictProb (p * q) E =
      ∑ ρ : Restriction n, restrictPMF p ρ *
        restrictProb q (fun δ => E (refineRestr ρ δ)) := by
  classical
  have h := restrictExpect_refineRestr p q (fun τ : Restriction n => if E τ then (1 : ℝ) else 0)
  have hlhs :
      restrictExpect (p * q) (fun τ => if E τ then (1 : ℝ) else 0) = restrictProb (p * q) E := by
    unfold restrictExpect restrictProb
    apply Finset.sum_congr rfl; intro τ _
    by_cases hE : E τ <;> simp [hE]
  have hrhs :
      ∀ ρ : Restriction n,
        ∑ δ : Restriction n, restrictPMF q δ * (if E (refineRestr ρ δ) then (1 : ℝ) else 0) =
          restrictProb q (fun δ => E (refineRestr ρ δ)) := by
    intro ρ
    unfold restrictProb
    apply Finset.sum_congr rfl; intro δ _
    by_cases hE : E (refineRestr ρ δ) <;> simp [hE]
  simp_rw [hrhs] at h
  rw [← hlhs, h]

/-- Exact finite summation-by-parts identity against binomial coefficients `C(k, t)` (`1 ≤ t`). -/
private theorem sum_diff_mul_choose (A : ℕ → ℝ) (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ k ∈ Finset.range (n + 1), (A k - A (k + 1)) * (Nat.choose k t : ℝ) =
      (∑ j ∈ Finset.range n, A (j + 1) * (Nat.choose j (t - 1) : ℝ)) -
        A (n + 1) * (Nat.choose n t : ℝ) := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  simp only [Nat.add_sub_cancel]
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hpascal : (Nat.choose (m + 1) (t' + 1) : ℝ) =
          (Nat.choose m t' : ℝ) + (Nat.choose m (t' + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ m t'
      rw [hpascal]
      ring

/-- **Repaired Proposition 15 (Rossman 2019, Tail Hypothesis):**
If `q, ε ∈ (0, 1]` and `Pr_{ρ ~ R_q}[k ≤ dtDepth (f|_ρ)] ≤ (1 - ε)^k` for all `k : ℕ`, then
`f` is `(2 / (ε * q))`-critical. (Replacing Rossman's printed point-mass hypothesis `= k` with
the tail hypothesis `≥ k` repairs both the `PARITY_{200}` counterexample and the negative-binomial
summation error via finite summation by parts and Lemma 9.) -/
theorem rossman19_prop15_repaired {n : ℕ} {f : (Fin n → Bool) → Bool} {q ε : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (htail : ∀ k : ℕ, restrictProb q (fun ρ => k ≤ dtDepth (restrictBool f ρ)) ≤ (1 - ε) ^ k) :
    IsCritical f (2 / (ε * q)) := by
  have hεq_pos : 0 < ε * q := mul_pos hε0 hq0
  have hεq_le : ε * q ≤ 1 :=
    (mul_le_mul_of_nonneg_right hε1 (le_of_lt hq0)).trans (by linarith)
  refine ⟨by rw [le_div_iff₀ hεq_pos]; linarith, fun p hp0 hp1 t => ?_⟩
  cases t with
  | zero =>
      simpa using restrictProb_le_one hp0 hp1 _
  | succ t' =>
      let t : ℕ := t' + 1
      by_cases hge : 1 ≤ p * (2 / (ε * q))
      · exact (restrictProb_le_one hp0 hp1 _).trans (one_le_pow₀ hge)
      · push Not at hge
        have hp_lt_q : p < q := by
          have h1 : p * 2 < ε * q := by
            rw [← mul_div_assoc] at hge
            have := (div_lt_one hεq_pos).mp hge
            linarith
          nlinarith
        let r : ℝ := p / q
        have hr0 : 0 ≤ r := div_nonneg hp0 (le_of_lt hq0)
        have hr1 : r ≤ 1 := (div_le_one hq0).mpr (le_of_lt hp_lt_q)
        have hqr : q * r = p := mul_div_cancel₀ p (ne_of_gt hq0)
        rw [← hqr, restrictProb_refineRestr q r]
        by_cases hε_eq : ε = 1
        · subst hε_eq
          have hzero :
              ∑ ρ : Restriction n, restrictPMF q ρ *
                  restrictProb r (fun δ => t ≤ dtDepth (restrictBool f (refineRestr ρ δ))) = 0 := by
            apply Finset.sum_eq_zero; intro ρ _
            by_cases hd : dtDepth (restrictBool f ρ) = 0
            · have hprob0 :
                  restrictProb r (fun δ => t ≤ dtDepth (restrictBool f (refineRestr ρ δ))) = 0 := by
                classical
                unfold restrictProb
                apply Finset.sum_eq_zero; intro δ _
                have hle : dtDepth (restrictBool f (refineRestr ρ δ)) ≤ 0 := by
                  rw [← restrictBool_refineRestr, ← hd]
                  obtain ⟨T, _, hev, hdep⟩ := exists_dtree_of_dtDepth (restrictBool f ρ)
                  have hTev : (T.restrict δ).eval = restrictBool (restrictBool f ρ) δ := by
                    funext y; rw [DTree.eval_restrict, hev]; rfl
                  exact (dtDepth_le_of_eval hTev).trans ((DTree.depth_restrict_le δ T).trans hdep)
                have hnot : ¬ (t ≤ dtDepth (restrictBool f (refineRestr ρ δ))) := by omega
                simp [hnot]
              rw [hprob0, mul_zero]
            · have hpmf0 : restrictPMF q ρ = 0 := by
                have h1 : 1 ≤ dtDepth (restrictBool f ρ) := by omega
                have hle1 : restrictPMF q ρ ≤
                    restrictProb q (fun ρ' => 1 ≤ dtDepth (restrictBool f ρ')) := by
                  unfold restrictProb
                  have hle' : restrictPMF q ρ ≤
                      ∑ ρ' : Restriction n,
                        (if 1 ≤ dtDepth (restrictBool f ρ') then restrictPMF q ρ' else 0) := by
                    calc
                      restrictPMF q ρ =
                          (if 1 ≤ dtDepth (restrictBool f ρ) then restrictPMF q ρ else 0) := by
                            simp [h1]
                      _ ≤ ∑ ρ' : Restriction n,
                            (if 1 ≤ dtDepth (restrictBool f ρ') then restrictPMF q ρ' else 0) := by
                            apply Finset.single_le_sum (fun ρ' _ => ?_) (Finset.mem_univ ρ)
                            split_ifs
                            · exact restrictPMF_nonneg (le_of_lt hq0) hq1 ρ'
                            · exact le_refl 0
                  refine hle'.trans (le_of_eq (Finset.sum_congr rfl (fun ρ' _ => ?_)))
                  by_cases h' : 1 ≤ dtDepth (restrictBool f ρ') <;> simp [h']
                have ht1 := htail 1
                simp only [sub_self, pow_one] at ht1
                exact le_antisymm (hle1.trans ht1) (restrictPMF_nonneg (le_of_lt hq0) hq1 ρ)
              rw [hpmf0, zero_mul]
          rw [hzero]
          positivity
        · have hε_lt : ε < 1 := lt_of_le_of_ne hε1 hε_eq
          have h1ε_nn : 0 ≤ 1 - ε := by linarith
          have hstep1 :
              ∑ ρ : Restriction n, restrictPMF q ρ *
                  restrictProb r (fun δ => t ≤ dtDepth (restrictBool f (refineRestr ρ δ))) ≤
                (2 : ℝ) ^ (t - 1) * r ^ t *
                  ∑ k ∈ Finset.range (n + 1),
                    restrictProb q (fun ρ => dtDepth (restrictBool f ρ) = k) *
                      (Nat.choose k t : ℝ) := by
            have hpt : ∀ ρ : Restriction n,
                restrictPMF q ρ *
                    restrictProb r (fun δ => t ≤ dtDepth (restrictBool f (refineRestr ρ δ))) ≤
                  restrictPMF q ρ *
                    ((2 : ℝ) ^ (t - 1) * r ^ t *
                      (Nat.choose (dtDepth (restrictBool f ρ)) t : ℝ)) := by
              intro ρ
              apply mul_le_mul_of_nonneg_left _ (restrictPMF_nonneg (le_of_lt hq0) hq1 ρ)
              have heq :
                  restrictProb r (fun δ => t ≤ dtDepth (restrictBool f (refineRestr ρ δ))) =
                    restrictProb r (fun δ => t ≤ dtDepth (restrictBool (restrictBool f ρ) δ)) := by
                simp_rw [restrictBool_refineRestr]
              rw [heq]
              exact dtDepth_restrict_tail_bound (le_refl _) hr0 hr1 (Nat.succ_pos t')
            have hgroup :
                ∑ ρ : Restriction n,
                    restrictPMF q ρ * (Nat.choose (dtDepth (restrictBool f ρ)) t : ℝ) =
                  ∑ k ∈ Finset.range (n + 1),
                    restrictProb q (fun ρ => dtDepth (restrictBool f ρ) = k) *
                      (Nat.choose k t : ℝ) := by
              classical
              unfold restrictProb
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro ρ _
              have hlt : dtDepth (restrictBool f ρ) < n + 1 :=
                Nat.lt_succ_of_le (dtDepth_le_n _)
              rw [Finset.sum_eq_single (dtDepth (restrictBool f ρ))]
              · simp
              · intro k _ hne; simp [Ne.symm hne]
              · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
            calc
              ∑ ρ : Restriction n, restrictPMF q ρ *
                    restrictProb r (fun δ => t ≤ dtDepth (restrictBool f (refineRestr ρ δ)))
                  ≤ ∑ ρ : Restriction n, restrictPMF q ρ *
                      ((2 : ℝ) ^ (t - 1) * r ^ t *
                        (Nat.choose (dtDepth (restrictBool f ρ)) t : ℝ)) :=
                    Finset.sum_le_sum (fun ρ _ => hpt ρ)
              _ = (2 : ℝ) ^ (t - 1) * r ^ t *
                    ∑ ρ : Restriction n,
                      restrictPMF q ρ * (Nat.choose (dtDepth (restrictBool f ρ)) t : ℝ) := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ _; ring
              _ = (2 : ℝ) ^ (t - 1) * r ^ t *
                    ∑ k ∈ Finset.range (n + 1),
                      restrictProb q (fun ρ => dtDepth (restrictBool f ρ) = k) *
                        (Nat.choose k t : ℝ) := by rw [hgroup]
          let A : ℕ → ℝ := fun k => restrictProb q (fun ρ => k ≤ dtDepth (restrictBool f ρ))
          have hdiff : ∀ k : ℕ,
              restrictProb q (fun ρ => dtDepth (restrictBool f ρ) = k) = A k - A (k + 1) := by
            intro k
            classical
            dsimp only [A]
            unfold restrictProb
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro ρ _
            by_cases h1 : dtDepth (restrictBool f ρ) = k
            · simp [h1]
            · by_cases h2 : k ≤ dtDepth (restrictBool f ρ)
              · have h3 : k + 1 ≤ dtDepth (restrictBool f ρ) := by omega
                simp [h1, h2, h3]
              · have h3 : ¬ (k + 1 ≤ dtDepth (restrictBool f ρ)) := by omega
                simp [h1, h2, h3]
          have hAn1 : A (n + 1) = 0 := by
            classical
            dsimp only [A]; unfold restrictProb
            apply Finset.sum_eq_zero; intro ρ _
            have hle : dtDepth (restrictBool f ρ) ≤ n := dtDepth_le_n _
            have hnot : ¬ (n + 1 ≤ dtDepth (restrictBool f ρ)) := by omega
            simp [hnot]
          have hparts :
              ∑ k ∈ Finset.range (n + 1),
                  restrictProb q (fun ρ => dtDepth (restrictBool f ρ) = k) *
                    (Nat.choose k t : ℝ) =
                ∑ j ∈ Finset.range n, A (j + 1) * (Nat.choose j (t - 1) : ℝ) := by
            simp_rw [hdiff]
            rw [sum_diff_mul_choose A n (Nat.succ_pos t'), hAn1, zero_mul, sub_zero]
          have hsum_nb :
              ∑ j ∈ Finset.range n, A (j + 1) * (Nat.choose j (t - 1) : ℝ) ≤
                ((1 - ε) / ε) ^ t := by
            calc
              ∑ j ∈ Finset.range n, A (j + 1) * (Nat.choose j (t - 1) : ℝ)
                  ≤ ∑ j ∈ Finset.range n, (1 - ε) ^ (j + 1) * (Nat.choose j (t - 1) : ℝ) := by
                    apply Finset.sum_le_sum; intro j _
                    exact mul_le_mul_of_nonneg_right (htail (j + 1)) (Nat.cast_nonneg _)
              _ ≤ ∑ m ∈ Finset.Icc t n,
                    (1 - ε) ^ m * (Nat.choose (m - 1) (t - 1) : ℝ) := by
                    have hshift :
                        ∑ j ∈ Finset.range n, (1 - ε) ^ (j + 1) * (Nat.choose j (t - 1) : ℝ) =
                          ∑ j ∈ (Finset.range n).filter (fun j => t - 1 ≤ j),
                            (1 - ε) ^ (j + 1) * (Nat.choose j (t - 1) : ℝ) := by
                      rw [Finset.sum_filter]
                      apply Finset.sum_congr rfl; intro j _
                      by_cases hj : t - 1 ≤ j
                      · simp [hj]
                      · have hlt : j < t - 1 := Nat.lt_of_not_ge hj
                        simp [hj, Nat.choose_eq_zero_of_lt hlt]
                    rw [hshift]
                    have hbij :
                        ∑ j ∈ (Finset.range n).filter (fun j => t - 1 ≤ j),
                            (1 - ε) ^ (j + 1) * (Nat.choose j (t - 1) : ℝ) =
                          ∑ m ∈ Finset.Icc t n,
                            (1 - ε) ^ m * (Nat.choose (m - 1) (t - 1) : ℝ) := by
                      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
                      · intro j hj
                        have hj1 := Finset.mem_filter.mp hj
                        have hjn := Finset.mem_range.mp hj1.1
                        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                      · intro j₁ _ j₂ _ heq; omega
                      · intro m hm
                        have hm1 := Finset.mem_Icc.mp hm
                        refine ⟨m - 1, ?_, by omega⟩
                        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
                      · intro j _; simp
                    rw [hbij]
              _ ≤ ((1 - ε) / ε) ^ t :=
                    lemma9_neg_binom_partial_le (Nat.succ_pos t') n hε0 hε1
          have hfinal :
              (2 : ℝ) ^ (t - 1) * r ^ t * ((1 - ε) / ε) ^ t ≤ (p * (2 / (ε * q))) ^ t := by
            have h1 : (2 : ℝ) ^ (t - 1) ≤ (2 : ℝ) ^ t :=
              pow_le_pow_right₀ (by norm_num) (Nat.sub_le t 1)
            have h2 : ((1 - ε) / ε) ^ t ≤ (1 / ε) ^ t :=
              pow_le_pow_left₀ (div_nonneg h1ε_nn (le_of_lt hε0))
                (div_le_div_of_nonneg_right (by linarith) (le_of_lt hε0)) t
            have h3 : (2 : ℝ) ^ t * r ^ t * (1 / ε) ^ t = (p * (2 / (ε * q))) ^ t := by
              rw [← mul_pow, ← mul_pow]
              congr 1; dsimp only [r]; field_simp [ne_of_gt hε0, ne_of_gt hq0]
            have hprod := mul_le_mul (mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 t)) h2
              (pow_nonneg (div_nonneg h1ε_nn (le_of_lt hε0)) t) (by positivity)
            linarith
          calc
            ∑ ρ : Restriction n, restrictPMF q ρ *
                  restrictProb r (fun δ => t ≤ dtDepth (restrictBool f (refineRestr ρ δ)))
                ≤ (2 : ℝ) ^ (t - 1) * r ^ t *
                    ∑ j ∈ Finset.range n, A (j + 1) * (Nat.choose j (t - 1) : ℝ) := by
                  rwa [← hparts]
            _ ≤ (2 : ℝ) ^ (t - 1) * r ^ t * ((1 - ε) / ε) ^ t :=
                  mul_le_mul_of_nonneg_left hsum_nb (by positivity)
            _ ≤ (p * (2 / (ε * q))) ^ t := hfinal
            _ = (q * r * (2 / (ε * q))) ^ (t' + 1) := by rw [hqr]

/-- Wallis central-binomial bound `(C(2m, m) : ℝ)^2 * (2m + 1) ≤ (2^(2m))^2`. -/
private theorem central_choose_sq_mul_le (m : ℕ) :
    (Nat.choose (2 * m) m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) ≤ ((2 : ℝ) ^ (2 * m)) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
      have hrec : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
          (2 * (2 * k + 1)) * Nat.choose (2 * k) k := by
        have h1 := Nat.add_one_mul_choose_eq (2 * k + 1) k
        have h2 := Nat.add_one_mul_choose_eq (2 * k) k
        have h3 : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
          have := Nat.choose_symm (by omega : k ≤ 2 * k + 1)
          have hsub : 2 * k + 1 - k = k + 1 := by omega
          rw [hsub] at this; exact this
        have h4 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [h4]
        nlinarith [Nat.choose_succ_succ (2 * k + 1) k]
      have hrecR :
          ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
            (2 * (2 * (k : ℝ) + 1)) * (Nat.choose (2 * k) k : ℝ) := by
        exact_mod_cast hrec
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hrat :
          (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
            (2 * (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) * (Nat.choose (2 * k) k : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hk1), mul_comm]
        exact hrecR
      have hstep :
          (2 * (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) ^ 2 * (2 * ((k : ℝ) + 1) + 1) ≤
            16 * (2 * (k : ℝ) + 1) := by
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hk1 2)]
        have hident :
            16 * (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 -
              (2 * (2 * (k : ℝ) + 1)) ^ 2 * (2 * ((k : ℝ) + 1) + 1) =
              4 * (2 * (k : ℝ) + 1) := by ring
        nlinarith
      rw [hrat, mul_pow, mul_assoc, mul_comm ((Nat.choose (2 * k) k : ℝ) ^ 2), ← mul_assoc]
      push_cast
      calc
        (2 * (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) ^ 2 * (2 * ((k : ℝ) + 1) + 1) *
            (Nat.choose (2 * k) k : ℝ) ^ 2
            ≤ 16 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
        _ = 16 * ((Nat.choose (2 * k) k : ℝ) ^ 2 * (2 * (k : ℝ) + 1)) := by ring
        _ ≤ 16 * ((2 : ℝ) ^ (2 * k)) ^ 2 := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ((2 : ℝ) ^ (2 * (k + 1))) ^ 2 := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring

/-- **Refutation of Rossman (2019) Proposition 15 under the Printed Point-Mass Hypothesis:**
For `PARITY_{200}` at `q = 1 / 2` and `ε = 1 / 40`, every single point mass satisfies
`Pr_{ρ ~ R_{1/2}}[dtDepth (PARITY_{200}|_ρ) = k] ≤ (1 - 1 / 40)^k` for all `k : ℕ`, yet
`PARITY_{200}` has exact criticality `200 > 160 = 2 / (ε * q)`, so it is NOT `2 / (ε * q)`-critical. -/
theorem rossman19_prop15_point_mass_refutation :
    (∀ k : ℕ, restrictProb (1 / 2) (fun ρ : Restriction 200 =>
        dtDepth (restrictBool (@parityVec 200) ρ) = k) ≤ (1 - (1 : ℝ) / 40) ^ k) ∧
      ¬ IsCritical (@parityVec 200) (2 / (((1 : ℝ) / 40) * (1 / 2))) := by
  constructor
  · intro k
    have heq :
        restrictProb (1 / 2) (fun ρ : Restriction 200 =>
            dtDepth (restrictBool (@parityVec 200) ρ) = k) = binPMF 200 (1 / 2) k := by
      simp_rw [dtDepth_restrictBool_parityVec]
      exact restrictProb_stars_eq 200 (1 / 2) k
    rw [heq]
    have hmid : binPMF 200 (1 / 2) 100 ≤ (1 : ℝ) / 14 := by
      unfold binPMF
      have hpow : ((1 : ℝ) / 2) ^ 100 * (1 - 1 / 2) ^ (200 - 100) = ((2 : ℝ) ^ 200)⁻¹ := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show 200 - 100 = 100 by norm_num,
          ← pow_add, show 100 + 100 = 200 by norm_num, one_div, inv_pow]
      rw [mul_assoc, hpow]
      have hw := central_choose_sq_mul_le 100
      have h196 : (Nat.choose 200 100 : ℝ) ^ 2 * 196 ≤ ((2 : ℝ) ^ 200) ^ 2 := by
        have h200 : 2 * 100 = 200 := by norm_num
        have h201 : (2 : ℝ) * ((100 : ℕ) : ℝ) + 1 = 201 := by norm_num
        rw [h200, h201] at hw
        have hsq_nn : 0 ≤ (Nat.choose 200 100 : ℝ) ^ 2 := sq_nonneg _
        nlinarith
      have hsq : ((Nat.choose 200 100 : ℝ) * 14) ^ 2 ≤ ((2 : ℝ) ^ 200) ^ 2 := by
        linarith [show ((Nat.choose 200 100 : ℝ) * 14) ^ 2 =
          (Nat.choose 200 100 : ℝ) ^ 2 * 196 by ring]
      have hlin : (Nat.choose 200 100 : ℝ) * 14 ≤ (2 : ℝ) ^ 200 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose 200 100),
          pow_pos (by norm_num : (0 : ℝ) < 2) 200]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ 200 := by positivity
      rw [show (Nat.choose 200 100 : ℝ) * ((2 : ℝ) ^ 200)⁻¹ =
        (Nat.choose 200 100 : ℝ) / (2 : ℝ) ^ 200 by rw [div_eq_mul_inv],
        div_le_div_iff₀ hpos (by norm_num)]
      linarith
    have h14_le : (1 : ℝ) / 14 ≤ (1 - (1 : ℝ) / 40) ^ 101 := by norm_num
    have hchoose_le : ∀ j : ℕ, Nat.choose 200 j ≤ Nat.choose 200 100 := by
      intro j
      exact Nat.choose_le_middle j 200
    have hle101 : ∀ j : ℕ, j ≤ 101 → binPMF 200 (1 / 2) j ≤ (1 - (1 : ℝ) / 40) ^ j := by
      intro j hj
      have hpmf_le : binPMF 200 (1 / 2) j ≤ binPMF 200 (1 / 2) 100 := by
        unfold binPMF
        have h1 : ((1 : ℝ) / 2) ^ j * (1 - 1 / 2) ^ (200 - j) = ((2 : ℝ) ^ 200)⁻¹ := by
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
            show j + (200 - j) = 200 by omega, one_div, inv_pow]
        have h2 : ((1 : ℝ) / 2) ^ 100 * (1 - 1 / 2) ^ (200 - 100) = ((2 : ℝ) ^ 200)⁻¹ := by
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show 200 - 100 = 100 by norm_num,
            ← pow_add, show 100 + 100 = 200 by norm_num, one_div, inv_pow]
        rw [mul_assoc, h1, mul_assoc, h2]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hchoose_le j) (by positivity)
      have hpow_dec : (1 - (1 : ℝ) / 40) ^ 101 ≤ (1 - (1 : ℝ) / 40) ^ j :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      exact hpmf_le.trans (hmid.trans (h14_le.trans hpow_dec))
    by_cases hk101 : k ≤ 101
    · exact hle101 k hk101
    · by_cases hk200 : k ≤ 200
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 101 ≤ k)
        clear heq hk101
        induction d with
        | zero => exact hle101 101 (le_refl 101)
        | succ m ih =>
            have hle_m : 101 + m ≤ 200 := by omega
            have hih := ih hle_m
            have hratio :
                binPMF 200 (1 / 2) (101 + (m + 1)) ≤
                  (1 - (1 : ℝ) / 40) * binPMF 200 (1 / 2) (101 + m) := by
              unfold binPMF
              have hstep :
                  ((101 + m + 1) : ℕ) * Nat.choose 200 (101 + m + 1) =
                    (200 - (101 + m)) * Nat.choose 200 (101 + m) := by
                have := Nat.choose_succ_right_eq 200 (101 + m)
                linarith
              have hstepR :
                  ((101 : ℝ) + (m : ℝ) + 1) * (Nat.choose 200 (101 + m + 1) : ℝ) =
                    (200 - ((101 : ℝ) + (m : ℝ))) * (Nat.choose 200 (101 + m) : ℝ) := by
                have h1 : (((101 + m + 1 : ℕ) : ℝ)) * (Nat.choose 200 (101 + m + 1) : ℝ) =
                    (((200 - (101 + m) : ℕ) : ℝ)) * (Nat.choose 200 (101 + m) : ℝ) := by
                  exact_mod_cast hstep
                rw [Nat.cast_sub (by omega : 101 + m ≤ 200)] at h1
                push_cast at h1
                exact h1
              have hrat :
                  (Nat.choose 200 (101 + m + 1) : ℝ) ≤
                    (1 - (1 : ℝ) / 40) * (Nat.choose 200 (101 + m) : ℝ) := by
                have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                have hden : (0 : ℝ) < ((101 : ℝ) + (m : ℝ) + 1) := by linarith
                have hnum : (200 - ((101 : ℝ) + (m : ℝ))) ≤
                    (1 - (1 : ℝ) / 40) * ((101 : ℝ) + (m : ℝ) + 1) := by
                  linarith
                have hmul := mul_le_mul_of_nonneg_right hnum
                  (Nat.cast_nonneg (α := ℝ) (Nat.choose 200 (101 + m)))
                rw [← hstepR] at hmul
                have hre :
                    ((1 - (1 : ℝ) / 40) * ((101 : ℝ) + (m : ℝ) + 1)) *
                        (Nat.choose 200 (101 + m) : ℝ) =
                      ((101 : ℝ) + (m : ℝ) + 1) *
                        ((1 - (1 : ℝ) / 40) * (Nat.choose 200 (101 + m) : ℝ)) := by ring
                rw [hre] at hmul
                exact le_of_mul_le_mul_left hmul hden
              have hp1 :
                  ((1 : ℝ) / 2) ^ (101 + (m + 1)) * (1 - 1 / 2) ^ (200 - (101 + (m + 1))) =
                    ((2 : ℝ) ^ 200)⁻¹ := by
                rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
                  show 101 + (m + 1) + (200 - (101 + (m + 1))) = 200 by omega, one_div, inv_pow]
              have hp2 :
                  ((1 : ℝ) / 2) ^ (101 + m) * (1 - 1 / 2) ^ (200 - (101 + m)) =
                    ((2 : ℝ) ^ 200)⁻¹ := by
                rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
                  show 101 + m + (200 - (101 + m)) = 200 by omega, one_div, inv_pow]
              rw [mul_assoc, hp1, mul_assoc, hp2, show 101 + (m + 1) = 101 + m + 1 by omega]
              have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ 200)⁻¹ := by positivity
              calc
                (Nat.choose 200 (101 + m + 1) : ℝ) * ((2 : ℝ) ^ 200)⁻¹
                    ≤ ((1 - (1 : ℝ) / 40) * (Nat.choose 200 (101 + m) : ℝ)) *
                        ((2 : ℝ) ^ 200)⁻¹ := mul_le_mul_of_nonneg_right hrat hinv_nn
                _ = (1 - (1 : ℝ) / 40) * ((Nat.choose 200 (101 + m) : ℝ) * ((2 : ℝ) ^ 200)⁻¹) := by
                      ring
            calc
              binPMF 200 (1 / 2) (101 + (m + 1))
                  ≤ (1 - (1 : ℝ) / 40) * binPMF 200 (1 / 2) (101 + m) := hratio
              _ ≤ (1 - (1 : ℝ) / 40) * (1 - (1 : ℝ) / 40) ^ (101 + m) :=
                    mul_le_mul_of_nonneg_left hih (by norm_num)
              _ = (1 - (1 : ℝ) / 40) ^ (101 + (m + 1)) := by
                    rw [show 101 + (m + 1) = (101 + m) + 1 by omega, pow_succ']
      · have hzero : binPMF 200 (1 / 2) k = 0 := by
          unfold binPMF
          rw [Nat.choose_eq_zero_of_lt (by omega : 200 < k)]
          simp
        rw [hzero]
        positivity
  · intro hcrit
    have hge := (parityVec_criticality_exact (n := 200) (by norm_num) _).mp hcrit
    norm_num at hge

/-- **Negative-Binomial Summation Error Witness in Rossman (2019) Proposition 15:**
At `t = 1` and `ε = 1 / 10`, the exact infinite sum `∑' k, (1 - ε)^{k + 1} C(k + 1, 1)` equals
`90`, whereas Rossman's printed evaluation `(1 - ε)^{t - 1} / ε^t` equals `10 ≠ 90`. -/
theorem rossman19_prop15_sum_error_witness :
    HasSum (fun k : ℕ => (1 - (1 : ℝ) / 10) ^ (k + 1) * (Nat.choose (k + 1) 1 : ℝ)) 90 ∧
      (1 - (1 : ℝ) / 10) ^ 0 / ((1 : ℝ) / 10) ^ 1 = 10 ∧ (90 : ℝ) ≠ 10 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have h2 := lemma9_neg_binom_hasSum (s := 2) (by norm_num) (ε := (1 : ℝ) / 10)
    (by norm_num) (by norm_num)
  have hmul := h2.mul_left ((10 : ℝ) / 9)
  have hval : ((10 : ℝ) / 9) * ((1 - (1 : ℝ) / 10) / ((1 : ℝ) / 10)) ^ 2 = 90 := by norm_num
  rw [hval] at hmul
  convert hmul using 1
  funext k
  have hsub1 : k + 2 - 1 = k + 1 := by omega
  have hsub2 : 2 - 1 = 1 := by omega
  rw [hsub1, hsub2, show k + 2 = (k + 1) + 1 by omega, pow_succ]
  ring

end PNP.Rossman19CriticalityCore

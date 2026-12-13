/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.DETT09SmallBiasSandwichCore

/-!
# Read-Once CNF Partitions, `GL_n(𝔽₂)` Symmetrization, & Krawtchouk Decay (`BN13` §§2–5, App. A)

Foundational machinery for Louay Bazzi and Mohammad Nahas (*Small-Bias Sets Can Fool Read-Once
CNFs*, ECCC TR13-034, `https://eccc.weizmann.ac.il/report/2013/034/`, and *Theory of Computing
Systems* 60:324–345, `https://doi.org/10.1007/s00224-016-9680-6`):

1. **`c`-Regular `m`-Partitions & Read-Once CNFs (`§2.1`):**
   - `RegPartition m c`, clause-satisfaction weight `piWeight π x` (`W_π(x)`), monotone read-once
     CNF `monotoneROCNF π` compiled directly to `GMRTV12PseudorandomRestrictCore.ROCNF (m * c)`,
     exact fiber count `card_piWeight_eq` (`C(m, w) * (2^c - 1)^w`), induced distribution
     `inducedWeightDist`, and binomial clause-weight distribution `binDist m c`.
2. **Bias, `(d, π)`-Wise Independence, & `GL_n(𝔽₂)` Symmetrization (`§2.2`, `Lemma 3.1`, App. A):**
   - Exact equivalence between `BN13` bias and `GMRTV12PseudorandomRestrictCore.IsEpsBiased`,
     statistical and Fourier `(d, π)`-wise independence (`IsDPiWiseIndep`), and `π`-symmetry
     (`IsPiSymmetric`).
   - Explicit block-permutation matrix subgroup of `GL_{m*c}(𝔽₂)` (`blockPermMat`), proving
     weight preservation, weight-fiber transitivity (`W_π(x) = W_π(y)`, fixing the printed
     App. A typo `[BN13-E4]`), transpose-inverse bias preservation, and `bn13_lemma3_1_symmetrization`.
3. **Krawtchouk Polynomials & Reduction Bounds (`§§4–5`, `Lemmas 4.1, 4.4, 5.1, 5.2`, `Cors 4.3, 5.3`):**
   - Character-sum and explicit degree-`t` polynomial representations of `K_t^{(m,c)}(w)`,
     exact `IsPiSymmetric` bias formula (`bn13_cor4_3`), polynomial basis spanning property,
     decay bound `bn13_lemma5_1` (with `(13)`), `d`-th moment Markov tail `bn13_lemma5_2`,
     and bias bound `bn13_cor5_3`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BN13KrawtchoukSymmetrizationCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.GMRTV12PseudorandomRestrictCore
open PNP.DETT09SmallBiasSandwichCore

/-! ## Section 1: `c`-Regular `m`-Partitions, Monotone Read-Once CNFs, & Weight Fibers -/

section PartitionsAndROCNF

/-- A `c`-regular `m`-partition `π` of `Fin (m * c)`: `m` pairwise disjoint variable sets of
exact size `c` covering all `m * c` variables. -/
structure RegPartition (m c : Nat) where
  -- Variable subset assigned to each clause index `j : Fin m`.
  clauses : Fin m → Finset (Fin (m * c))
  -- Every clause has exact width `c`.
  card_eq : ∀ j : Fin m, (clauses j).card = c
  -- Distinct clauses are variable-disjoint.
  disjoint : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (clauses j₁) (clauses j₂)
  -- Every variable belongs to some clause.
  cover : ∀ i : Fin (m * c), ∃ j : Fin m, i ∈ clauses j

/-- Canonical `c`-regular `m`-partition `finProdFinEquiv` mapping `(j, k)` to `Fin (m * c)`. -/
def canonPartition (m c : Nat) : RegPartition m c where
  clauses j := Finset.univ.image (fun k : Fin c => finProdFinEquiv (j, k))
  card_eq j := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h =>
      congrArg Prod.snd (finProdFinEquiv.injective h))]
    simp
  disjoint j₁ j₂ hne := by
    rw [Finset.disjoint_left]
    rintro i h₁ h₂
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨k₂, _, hEq⟩ := Finset.mem_image.mp h₂
    exact hne (congrArg Prod.fst (finProdFinEquiv.injective hEq)).symm
  cover i := by
    obtain ⟨⟨j, k⟩, hjk⟩ := finProdFinEquiv.bijective.2 i
    exact ⟨j, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hjk⟩⟩

/-- Unique clause index containing variable `i : Fin (m * c)`. -/
noncomputable def RegPartition.clauseOf {m c : Nat} (π : RegPartition m c)
    (i : Fin (m * c)) : Fin m :=
  Classical.choose (π.cover i)

/-- Membership of `i` in `π.clauses (π.clauseOf i)`. -/
theorem RegPartition.mem_clauseOf {m c : Nat} (π : RegPartition m c) (i : Fin (m * c)) :
    i ∈ π.clauses (π.clauseOf i) :=
  Classical.choose_spec (π.cover i)

/-- Uniqueness of clause membership in a `RegPartition`. -/
theorem RegPartition.clauseOf_eq_of_mem {m c : Nat} (π : RegPartition m c)
    {i : Fin (m * c)} {j : Fin m} (hij : i ∈ π.clauses j) : π.clauseOf i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (π.disjoint _ _ hne) (π.mem_clauseOf i) hij

/-- Local coordinate equivalence `Fin c ≃ π.clauses j` for each clause `j`. -/
noncomputable def RegPartition.clauseCoordEquiv {m c : Nat} (π : RegPartition m c)
    (j : Fin m) : Fin c ≃ π.clauses j :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, π.card_eq j])).symm

private theorem RegPartition.clauseCoordEquiv_symm_eq {m c : Nat} (π : RegPartition m c)
    {j₁ j₂ : Fin m} (hj : j₁ = j₂) (k : Fin c)
    (hmem : (π.clauseCoordEquiv j₂ k).1 ∈ π.clauses j₁) :
    (π.clauseCoordEquiv j₁).symm ⟨(π.clauseCoordEquiv j₂ k).1, hmem⟩ = k := by
  subst hj; simp

/-- Global coordinate bijection `(Fin m × Fin c) ≃ Fin (m * c)` induced by `π`. -/
noncomputable def RegPartition.blockEquiv {m c : Nat} (π : RegPartition m c) :
    (Fin m × Fin c) ≃ Fin (m * c) where
  toFun p := (π.clauseCoordEquiv p.1 p.2).1
  invFun i :=
    let j := π.clauseOf i
    (j, (π.clauseCoordEquiv j).symm ⟨i, π.mem_clauseOf i⟩)
  left_inv p := by
    rcases p with ⟨j, k⟩
    have hmem : (π.clauseCoordEquiv j k).1 ∈ π.clauses j := (π.clauseCoordEquiv j k).2
    have hcl : π.clauseOf (π.clauseCoordEquiv j k).1 = j := π.clauseOf_eq_of_mem hmem
    exact Prod.ext hcl (π.clauseCoordEquiv_symm_eq hcl k _)
  right_inv i := by simp

/-- `π.blockEquiv (j, k) ∈ π.clauses j`. -/
theorem RegPartition.blockEquiv_mem {m c : Nat} (π : RegPartition m c) (j : Fin m) (k : Fin c) :
    π.blockEquiv (j, k) ∈ π.clauses j :=
  (π.clauseCoordEquiv j k).2

/-- Splitting equivalence `(Fin (m * c) → Bool) ≃ (Fin m → Fin c → Bool)` induced by `π`. -/
noncomputable def RegPartition.bitsEquiv {m c : Nat} (π : RegPartition m c) :
    (Fin (m * c) → Bool) ≃ (Fin m → Fin c → Bool) where
  toFun x j k := x (π.blockEquiv (j, k))
  invFun xs i := xs (π.blockEquiv.symm i).1 (π.blockEquiv.symm i).2
  left_inv x := funext fun i => by simp
  right_inv xs := funext fun j => funext fun k => by simp

/-- Monotone read-once clause `⋁_{i ∈ π.clauses j} x_i` as a `GMRTV12` `ROClause`. -/
def RegPartition.toROClause {m c : Nat} (π : RegPartition m c) (j : Fin m) : ROClause (m * c) where
  lits := ((π.clauses j).sort (· ≤ ·)).map (fun i => Literal.mk i false)
  vars_nodup := by
    rw [List.map_map]
    have hcomp : (Literal.var ∘ fun i : Fin (m * c) => Literal.mk i false) = id := rfl
    rw [hcomp, List.map_id]
    exact (π.clauses j).sort_nodup (· ≤ ·)

/-- Variable set of `π.toROClause j` equals `π.clauses j`. -/
theorem RegPartition.toROClause_vars {m c : Nat} (π : RegPartition m c) (j : Fin m) :
    (π.toROClause j).vars = π.clauses j := by
  ext i
  simp [ROClause.vars, RegPartition.toROClause]

/-- Width of `π.toROClause j` equals `c`. -/
theorem RegPartition.toROClause_width {m c : Nat} (π : RegPartition m c) (j : Fin m) :
    (π.toROClause j).width = c := by
  rw [← ROClause.card_vars, π.toROClause_vars, π.card_eq]

/-- Clause `π.toROClause j` evaluates to `true` iff some variable in `π.clauses j` is `true`. -/
theorem RegPartition.toROClause_eval_iff {m c : Nat} (π : RegPartition m c) (j : Fin m)
    (x : Fin (m * c) → Bool) :
    (π.toROClause j).eval x = true ↔ ∃ i ∈ π.clauses j, x i = true := by
  unfold ROClause.eval RegPartition.toROClause
  simp only [List.any_map, List.any_eq_true, Finset.mem_sort, Function.comp_apply, Literal.eval,
    Bool.false_eq_true, ↓reduceIte]

/-- Monotone read-once CNF `F_π = ⋀_j ⋁_{i ∈ π(j)} x_i` as a `GMRTV12` `ROCNF`. -/
def RegPartition.toROCNF {m c : Nat} (π : RegPartition m c) : ROCNF (m * c) where
  clauses := (List.finRange m).map π.toROClause
  disjoint_clauses := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun hne => ?_) (List.nodup_finRange m)
    rw [π.toROClause_vars, π.toROClause_vars]
    exact π.disjoint _ _ hne

/-- `π.toROCNF` has `m` clauses, each of width `c`. -/
theorem RegPartition.toROCNF_specs {m c : Nat} (π : RegPartition m c) :
    π.toROCNF.clauses.length = m ∧ ∀ cl ∈ π.toROCNF.clauses, cl.width = c := by
  refine ⟨by simp [RegPartition.toROCNF], fun cl hcl => ?_⟩
  simp only [RegPartition.toROCNF, List.mem_map, List.mem_finRange, true_and] at hcl
  obtain ⟨j, rfl⟩ := hcl
  exact π.toROClause_width j

/-- `π`-weight `W_π(x)`: number of clauses `j ∈ Fin m` satisfied by `x : Fin (m * c) → Bool`. -/
def piWeight {m c : Nat} (π : RegPartition m c) (x : Fin (m * c) → Bool) : Nat :=
  (Finset.univ.filter (fun j : Fin m => ∃ i ∈ π.clauses j, x i = true)).card

/-- `piWeight π x ≤ m`. -/
theorem piWeight_le {m c : Nat} (π : RegPartition m c) (x : Fin (m * c) → Bool) :
    piWeight π x ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)

/-- `F_π(x) = true ↔ W_π(x) = m`. -/
theorem RegPartition.toROCNF_eval_iff_piWeight {m c : Nat} (π : RegPartition m c)
    (x : Fin (m * c) → Bool) :
    π.toROCNF.eval x = true ↔ piWeight π x = m := by
  unfold ROCNF.eval RegPartition.toROCNF piWeight
  simp only [List.all_map, List.all_eq_true, List.mem_finRange, true_imp_iff,
    Function.comp_apply, π.toROClause_eval_iff]
  constructor
  · intro hall
    have huniv : Finset.univ.filter (fun j : Fin m => ∃ i ∈ π.clauses j, x i = true) =
        Finset.univ := by
      ext j; simp [hall j]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro hcard j
    have huniv : Finset.univ.filter (fun j' : Fin m => ∃ i ∈ π.clauses j', x i = true) =
        Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have hj := huniv ▸ Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2

/-- Exact uniform acceptance probability of `π.toROCNF`: `(1 - 2^{-c})^m`. -/
theorem RegPartition.toROCNF_expect_unif {m c : Nat} (π : RegPartition m c) :
    probEvent (unifDist (Fin (m * c) → Bool)) π.toROCNF.eval =
      (1 - (1 : ℚ) / (2 : ℚ) ^ c) ^ m := by
  rw [rocnf_expect_unif]
  have hmap : π.toROCNF.clauses.map (fun cl => 1 - (1 : ℚ) / (2 : ℚ) ^ cl.width) =
      List.replicate m (1 - (1 : ℚ) / (2 : ℚ) ^ c) := by
    unfold RegPartition.toROCNF
    rw [List.map_map]
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp [RegPartition.toROClause_width]
  rw [hmap, List.prod_replicate]

/-- Block-indicator characterization of `piWeight` via `π.bitsEquiv`. -/
theorem piWeight_bitsEquiv {m c : Nat} (π : RegPartition m c) (x : Fin (m * c) → Bool) :
    piWeight π x =
      (Finset.univ.filter (fun j : Fin m => π.bitsEquiv x j ≠ fun _ => false)).card := by
  unfold piWeight
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hxi⟩ h0
    let k := (π.clauseCoordEquiv j).symm ⟨i, hi⟩
    have hbk : π.blockEquiv (j, k) = i := by
      change (π.clauseCoordEquiv j ((π.clauseCoordEquiv j).symm ⟨i, hi⟩)).1 = i
      simp
    have hval := congrFun h0 k
    dsimp [RegPartition.bitsEquiv] at hval
    rw [hbk, hxi] at hval
    cases hval
  · intro hne
    have hex : ∃ k : Fin c, π.bitsEquiv x j k = true := by
      by_contra h
      push Not at h
      exact hne (funext fun k => Bool.eq_false_iff.mpr (h k))
    obtain ⟨k, hk⟩ := hex
    exact ⟨π.blockEquiv (j, k), π.blockEquiv_mem j k, hk⟩

/-- Exact cardinality of the `π`-weight fiber `{x : W_π(x) = w}`: `C(m, w) * (2^c - 1)^w`. -/
theorem card_piWeight_eq {m c : Nat} (π : RegPartition m c) (w : Nat) :
    (Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeight π x = w)).card =
      Nat.choose m w * (2 ^ c - 1) ^ w := by
  classical
  have hbij1 :
      (Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeight π x = w)).card =
      (Finset.univ.filter (fun xs : Fin m → Fin c → Bool =>
        (Finset.univ.filter (fun j : Fin m => xs j ≠ fun _ => false)).card = w)).card := by
    refine Finset.card_bij (fun x _ => π.bitsEquiv x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [← piWeight_bitsEquiv π x]; exact hx.2⟩
    · intro x₁ _ x₂ _ h
      exact π.bitsEquiv.injective h
    · intro xs hxs
      rw [Finset.mem_filter] at hxs
      refine ⟨π.bitsEquiv.symm xs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        π.bitsEquiv.apply_symm_apply xs⟩
      rw [piWeight_bitsEquiv, π.bitsEquiv.apply_symm_apply]
      exact hxs.2
  rw [hbij1]
  let fib (S : Finset (Fin m)) : Finset (Fin m → Fin c → Bool) :=
    Finset.univ.filter (fun xs : Fin m → Fin c → Bool =>
      Finset.univ.filter (fun j : Fin m => xs j ≠ fun _ => false) = S)
  have hpart :
      Finset.univ.filter (fun xs : Fin m → Fin c → Bool =>
        (Finset.univ.filter (fun j : Fin m => xs j ≠ fun _ => false)).card = w) =
      (Finset.univ.powersetCard w).biUnion fib := by
    ext xs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, fib]
    exact ⟨fun hcard => ⟨_, hcard, rfl⟩, fun ⟨_, hcard, hEq⟩ => hEq ▸ hcard⟩
  rw [hpart, Finset.card_biUnion]
  · have hfib_card : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
        (fib S).card = (2 ^ c - 1) ^ w := by
      intro S hS
      have hSw : S.card = w := (Finset.mem_powersetCard.mp hS).2
      let nzType := {u : Fin c → Bool // u ≠ fun _ => false}
      let eFib : {xs : Fin m → Fin c → Bool // xs ∈ fib S} ≃ (S → nzType) :=
        { toFun := fun ⟨xs, hxs⟩ j =>
            ⟨xs j.1, by
              have hf : Finset.univ.filter (fun j' : Fin m => xs j' ≠ fun _ => false) = S :=
                (Finset.mem_filter.mp hxs).2
              have hm : j.1 ∈ Finset.univ.filter (fun j' : Fin m => xs j' ≠ fun _ => false) := by
                rw [hf]; exact j.2
              exact (Finset.mem_filter.mp hm).2⟩
          invFun := fun g =>
            ⟨fun j => if h : j ∈ S then (g ⟨j, h⟩).1 else fun _ => false, by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h : j ∈ S
              · simp [h, (g ⟨j, h⟩).2]
              · simp [h]⟩
          left_inv := fun ⟨xs, hxs⟩ => by
            apply Subtype.ext; funext j
            have hf : Finset.univ.filter (fun j' : Fin m => xs j' ≠ fun _ => false) = S :=
              (Finset.mem_filter.mp hxs).2
            by_cases h : j ∈ S
            · simp [h]
            · have hnot : j ∉ Finset.univ.filter (fun j' : Fin m => xs j' ≠ fun _ => false) := by
                rw [hf]; exact h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
              simp [h, hnot]
          right_inv := fun g => by funext j; apply Subtype.ext; simp [j.2] }
      have hcard_nz : Fintype.card nzType = 2 ^ c - 1 := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter (fun u : Fin c → Bool => u ≠ fun _ => false)) =
            Finset.univ.erase (fun _ : Fin c => false) := by
          ext u; simp
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      calc (fib S).card = Fintype.card {xs : Fin m → Fin c → Bool // xs ∈ fib S} :=
            (Fintype.card_coe (fib S)).symm
        _ = Fintype.card (S → nzType) := Fintype.card_congr eFib
        _ = (Fintype.card nzType) ^ S.card := by rw [Fintype.card_fun, Fintype.card_coe]
        _ = (2 ^ c - 1) ^ w := by rw [hcard_nz, hSw]
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_fin, smul_eq_mul]
  · intro S₁ _ S₂ _ hne
    change Disjoint (fib S₁) (fib S₂)
    rw [Finset.disjoint_left]
    intro xs h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

/-- Weight index in `Fin (m + 1)` associated with `piWeight π x`. -/
def piWeightFin {m c : Nat} (π : RegPartition m c) (x : Fin (m * c) → Bool) : Fin (m + 1) :=
  ⟨piWeight π x, Nat.lt_succ_of_le (piWeight_le π x)⟩

/-- Induced weight distribution `μ̄` on `Fin (m + 1)` (`§2.2.4`). -/
noncomputable def inducedWeightDist {m c : Nat} (π : RegPartition m c)
    (μ : QDist (Fin (m * c) → Bool)) : QDist (Fin (m + 1)) :=
  mapDist (piWeightFin π) μ

/-- Binomial clause-weight distribution `bin_{m,c}` on `Fin (m + 1)` (`§2.2.5`). -/
def binDist (m c : Nat) : QDist (Fin (m + 1)) where
  p w := ((Nat.choose m w.1 * (2 ^ c - 1) ^ w.1 : Nat) : ℚ) / (2 : ℚ) ^ (m * c)
  nonneg w := div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := by
    have hsum : (∑ w : Fin (m + 1), ((Nat.choose m w.1 * (2 ^ c - 1) ^ w.1 : Nat) : ℚ)) =
        (2 : ℚ) ^ (m * c) := by
      have hnat : (∑ w ∈ Finset.range (m + 1),
          (2 ^ c - 1) ^ w * 1 ^ (m - w) * Nat.choose m w) =
          ((2 ^ c - 1) + 1) ^ m := (add_pow (2 ^ c - 1) 1 m).symm
      have h2c : (2 ^ c - 1) + 1 = 2 ^ c := Nat.sub_add_cancel (Nat.one_le_pow c 2 (by decide))
      rw [h2c, ← pow_mul, mul_comm c m] at hnat
      have hfin : (∑ w : Fin (m + 1), Nat.choose m w.1 * (2 ^ c - 1) ^ w.1) = 2 ^ (m * c) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => Nat.choose m k * (2 ^ c - 1) ^ k) (m + 1), ← hnat]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp [mul_comm]
      have hq : ((∑ w : Fin (m + 1), Nat.choose m w.1 * (2 ^ c - 1) ^ w.1 : Nat) : ℚ) =
          ((2 ^ (m * c) : Nat) : ℚ) := by exact_mod_cast hfin
      push_cast at hq ⊢
      exact hq
    rw [← Finset.sum_div, hsum, div_self (by positivity)]

/-- `binDist m c` equals the weight distribution induced by `unifDist (Fin (m * c) → Bool)`. -/
theorem inducedWeightDist_unif {m c : Nat} (π : RegPartition m c) :
    inducedWeightDist π (unifDist (Fin (m * c) → Bool)) = binDist m c := by
  ext w
  unfold inducedWeightDist mapDist unifDist binDist
  dsimp only
  have hcard : (Fintype.card (Fin (m * c) → Bool) : ℚ) = (2 : ℚ) ^ (m * c) := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hcard]
  have hsum :
      (∑ a : Fin (m * c) → Bool, if piWeightFin π a = w then ((2 : ℚ) ^ (m * c))⁻¹ else 0) =
      ((Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeight π x = w.1)).card : ℚ) /
        (2 : ℚ) ^ (m * c) := by
    have hfilt : (Finset.univ.filter (fun a : Fin (m * c) → Bool => piWeightFin π a = w)) =
        Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeight π x = w.1) := by
      ext x; simp [piWeightFin, Fin.ext_iff]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum, card_piWeight_eq π w.1]

end PartitionsAndROCNF

/-! ## Section 2: Bias, `(d, π)`-Wise Independence, & `GL_n(𝔽₂)` Symmetrization (`Lemma 3.1`) -/

section BiasAndSymmetrization

/-- Support subset `vecSupp z := {i | z i = true}` corresponding to `z : Fin n → Bool`. -/
def vecSupp {n : Nat} (z : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => z i = true)

/-- Bijection `(Fin n → Bool) ≃ Finset (Fin n)` via `vecSupp`. -/
def vecSuppEquiv (n : Nat) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := vecSupp
  invFun S i := decide (i ∈ S)
  left_inv z := funext fun i => by cases h : z i <;> simp [vecSupp, h]
  right_inv S := by ext i; simp [vecSupp]

/-- `vecSupp z = ∅ ↔ z = 0`. -/
theorem vecSupp_eq_empty_iff {n : Nat} (z : Fin n → Bool) :
    vecSupp z = ∅ ↔ z = fun _ => false := by
  constructor
  · intro h; funext i
    have hi : i ∉ vecSupp z := h ▸ Finset.notMem_empty i
    simp [vecSupp] at hi; exact hi
  · intro h; ext i; simp [vecSupp, h]

/-- `BN13` bias at vector `z : Fin n → Bool`: `𝔼_μ[χ_{supp(z)}]`. -/
def biasAt {n : Nat} (μ : QDist (Fin n → Bool)) (z : Fin n → Bool) : ℚ :=
  expect μ (chi (vecSupp z))

/-- Global bias `bias(μ) := sup_{z ≠ 0} |biasAt μ z|` (equal to `0` when `n = 0`). -/
def bias {n : Nat} (μ : QDist (Fin n → Bool)) : ℚ :=
  Finset.univ.sup' (⟨fun _ => false, Finset.mem_univ _⟩)
    (fun z => if z = fun _ => false then 0 else |biasAt μ z|)

/-- Exact equivalence between `bias μ ≤ δ` (`0 ≤ δ`) and `GMRTV12.IsEpsBiased μ δ`. -/
theorem bias_le_iff_isEpsBiased {n : Nat} (μ : QDist (Fin n → Bool)) {δ : ℚ} (hδ : 0 ≤ δ) :
    bias μ ≤ δ ↔ IsEpsBiased μ δ := by
  unfold bias IsEpsBiased biasAt
  have hsup_le :
      (Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩
        (fun z : Fin n → Bool => if z = fun _ => false then (0 : ℚ) else |expect μ (chi (vecSupp z))|)) ≤ δ ↔
      ∀ z : Fin n → Bool, (if z = fun _ => false then (0 : ℚ) else |expect μ (chi (vecSupp z))|) ≤ δ :=
    ⟨fun h z => (Finset.le_sup' _ (Finset.mem_univ z)).trans h,
     fun h => Finset.sup'_le _ _ fun z _ => h z⟩
  rw [hsup_le]
  constructor
  · intro h S hS
    let z := (vecSuppEquiv n).symm S
    have hzSupp : vecSupp z = S := (vecSuppEquiv n).apply_symm_apply S
    have hz : z ≠ fun _ => false := fun h0 => by
      have hsub := hzSupp
      have hvec : vecSupp z = ∅ := by
        rw [h0]
        exact (vecSupp_eq_empty_iff _).mpr rfl
      rw [hvec] at hsub
      exact hS hsub.symm
    have h1 := h z
    simp only [hz, ↓reduceIte] at h1
    rwa [hzSupp] at h1
  · intro h z
    by_cases hz : z = fun _ => false
    · simp [hz, hδ]
    · simp only [hz, ↓reduceIte]
      exact h (vecSupp z) (fun h0 => hz ((vecSupp_eq_empty_iff z).mp h0))

/-- `IsEpsBiased μ (bias μ)` holds unconditionally. -/
theorem isEpsBiased_bias {n : Nat} (μ : QDist (Fin n → Bool)) : IsEpsBiased μ (bias μ) := by
  have h0 : 0 ≤ bias μ := by
    unfold bias
    have hle := Finset.le_sup' (fun z : Fin n → Bool =>
      if z = fun _ => false then (0 : ℚ) else |biasAt μ z|) (Finset.mem_univ (fun _ => false))
    simpa using hle
  exact (bias_le_iff_isEpsBiased μ h0).mp le_rfl

/-- `bias μ` is nonnegative. -/
theorem bias_nonneg {n : Nat} (μ : QDist (Fin n → Bool)) : 0 ≤ bias μ := by
  unfold bias
  have hle := Finset.le_sup' (fun z : Fin n → Bool =>
    if z = fun _ => false then (0 : ℚ) else |biasAt μ z|) (Finset.mem_univ (fun _ => false))
  simpa using hle

/-- `bias μ ≤ 1` for every distribution `μ`. -/
theorem bias_le_one {n : Nat} (μ : QDist (Fin n → Bool)) : bias μ ≤ 1 := by
  rw [bias_le_iff_isEpsBiased μ zero_le_one]
  intro S _
  exact abs_expect_chi_le_one μ S

/-- Number of clauses of `π` intersecting a variable set `S : Finset (Fin (m * c))`. -/
def clauseSpan {m c : Nat} (π : RegPartition m c) (S : Finset (Fin (m * c))) : Nat :=
  (Finset.univ.filter (fun j : Fin m => (S ∩ π.clauses j).Nonempty)).card

/-- `clauseSpan π (vecSupp z) = piWeight π z`. -/
theorem clauseSpan_vecSupp {m c : Nat} (π : RegPartition m c) (z : Fin (m * c) → Bool) :
    clauseSpan π (vecSupp z) = piWeight π z := by
  unfold clauseSpan piWeight vecSupp
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter]
  exact ⟨fun ⟨i, hzi, hij⟩ => ⟨i, hij, hzi⟩,
    fun ⟨i, hij, hzi⟩ => ⟨i, hzi, hij⟩⟩

/-- `(d, π)`-wise independence (`§2.2.2`): for every set `S` of variables spanning `≤ d`
clauses, the marginal of `μ` on `S` is exact uniform `unifDist (S → Bool)`. -/
def IsDPiWiseIndep {m c : Nat} (π : RegPartition m c) (μ : QDist (Fin (m * c) → Bool))
    (d : Nat) : Prop :=
  ∀ S : Finset (Fin (m * c)), clauseSpan π S ≤ d →
    mapDist (fun x : Fin (m * c) → Bool => fun i : S => x i.1) μ = unifDist (S → Bool)

-- Local helper: `mapDist proj unif = unif` on subset `S`.
private theorem mapDist_proj_unif {n : Nat} (S : Finset (Fin n)) :
    mapDist (fun x : Fin n → Bool => fun i : S => x i.1) (unifDist (Fin n → Bool)) =
      unifDist (S → Bool) := by
  let proj : (Fin n → Bool) → (S → Bool) := fun x i => x i.1
  let e : (Fin n → Bool) ≃ (S → Bool) × ({j : Fin n // j ∉ S} → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun j => x j.1)
      invFun := fun p i => if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun x => funext fun i => by by_cases h : i ∈ S <;> simp [h]
      right_inv := fun p => Prod.ext (funext fun i => by simp [i.2]) (funext fun j => by simp [j.2]) }
  refine mapDist_unif_of_regular proj (Fintype.card ({j : Fin n // j ∉ S} → Bool)) fun u => ?_
  refine Finset.card_bij (fun x _ => (e x).2) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    apply e.injective; ext1
    · change proj x₁ = proj x₂; rw [hx₁, hx₂]
    · exact h
  · intro v _
    refine ⟨e.symm (u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · funext i; dsimp [proj, e]; simp [i.2]
    · funext j; dsimp [e]; simp [j.2]

/-- **Fourier Equivalence of `(d, π)`-Wise Independence (`§2.2.2`):**
`IsDPiWiseIndep π μ d` iff `biasAt μ z = 0` for every nonzero `z` with `piWeight π z ≤ d`. -/
theorem isDPiWiseIndep_iff_biasAt_eq_zero {m c : Nat} (π : RegPartition m c)
    (μ : QDist (Fin (m * c) → Bool)) (d : Nat) :
    IsDPiWiseIndep π μ d ↔
      ∀ z : Fin (m * c) → Bool, z ≠ (fun _ => false) → piWeight π z ≤ d → biasAt μ z = 0 := by
  constructor
  · intro hD z hz hw
    let S := vecSupp z
    have hS : clauseSpan π S ≤ d := by simpa [S, clauseSpan_vecSupp] using hw
    have hproj := hD S hS
    let proj : (Fin (m * c) → Bool) → (S → Bool) := fun x i => x i.1
    let chiS : (S → Bool) → ℚ := fun u => ∏ i : S, boolSign (u i)
    have hfac : ∀ x : Fin (m * c) → Bool, chi S x = chiS (proj x) := fun x => by
      unfold chi chiS proj; rw [← Finset.prod_coe_sort S]
    have h1 : expect μ (chi S) = expect (mapDist proj μ) chiS := by
      rw [expect_mapDist]; exact Finset.sum_congr rfl fun x _ => by rw [hfac x]
    have h2 : expect (unifDist (Fin (m * c) → Bool)) (chi S) =
        expect (mapDist proj (unifDist (Fin (m * c) → Bool))) chiS := by
      rw [expect_mapDist]; exact Finset.sum_congr rfl fun x _ => by rw [hfac x]
    unfold biasAt
    rw [h1, hproj, ← mapDist_proj_unif S, ← h2, expect_unif_chi]
    have hSne : S ≠ ∅ := fun h0 => hz ((vecSupp_eq_empty_iff z).mp h0)
    simp [hSne]
  · intro hzero S hS
    have hqext : ∀ {α : Type} [Fintype α] [DecidableEq α] {P Q : QDist α},
        (∀ g : α → ℚ, expect P g = expect Q g) → P = Q := by
      intro α _ _ P Q h
      ext x
      have hx := h (fun y => if y = x then 1 else 0)
      have hp : expect P (fun y => if y = x then 1 else 0) = P.p x := by
        unfold expect
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hne; simp [hne]
        · intro hx'; exact absurd (Finset.mem_univ x) hx'
      have hq : expect Q (fun y => if y = x then 1 else 0) = Q.p x := by
        unfold expect
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hne; simp [hne]
        · intro hx'; exact absurd (Finset.mem_univ x) hx'
      exact hp.symm.trans (hx.trans hq)
    apply hqext; intro g
    let proj : (Fin (m * c) → Bool) → (S → Bool) := fun x i => x i.1
    let gLift : (Fin (m * c) → Bool) → ℚ := fun x => g (proj x)
    have hdep : DependsOnlyOn S gLift := fun x y hxy => by
      dsimp only [gLift, proj]; congr 1; funext i; exact hxy i.1 i.2
    have hL : expect (mapDist proj μ) g = expect μ gLift := expect_mapDist _ _ _
    have hR : expect (unifDist (S → Bool)) g = expect (unifDist (Fin (m * c) → Bool)) gLift := by
      rw [← mapDist_proj_unif S, expect_mapDist]
    rw [hL, hR]
    have hexp_inv : ∀ P : QDist (Fin (m * c) → Bool),
        expect P gLift = ∑ T : Finset (Fin (m * c)), fourierCoeff gLift T * expect P (chi T) := by
      intro P
      have hfun : gLift = fun x => ∑ T : Finset (Fin (m * c)), fourierCoeff gLift T * chi T x :=
        funext fun x => fourier_inversion gLift x
      conv_lhs => rw [hfun]
      unfold expect
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp_inv μ, hexp_inv (unifDist (Fin (m * c) → Bool))]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : T ⊆ S
    · by_cases hTe : T = ∅
      · subst hTe
        have hchi0 : chi (∅ : Finset (Fin (m * c))) = fun _ => 1 := funext chi_empty
        have hexp_one : ∀ P : QDist (Fin (m * c) → Bool), expect P (fun _ => 1) = 1 := fun P => by
          simp [expect, P.sum_one]
        rw [hchi0, hexp_one, hexp_one]
      · have hspan : clauseSpan π T ≤ clauseSpan π S := by
          unfold clauseSpan
          refine Finset.card_le_card fun j hj => ?_
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨i, hi⟩ := hj.2
          exact ⟨i, Finset.mem_inter.mpr ⟨hT (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hi).2⟩⟩
        let z := (vecSuppEquiv (m * c)).symm T
        have hzSupp : vecSupp z = T := (vecSuppEquiv (m * c)).apply_symm_apply T
        have hzne : z ≠ (fun _ => false) := fun h0 =>
          hTe (by rw [← hzSupp, (vecSupp_eq_empty_iff z).mpr h0])
        have hw : piWeight π z ≤ d := by
          rw [← clauseSpan_vecSupp, hzSupp]; exact hspan.trans hS
        have hμ0 : expect μ (chi T) = 0 := by
          simpa [biasAt, hzSupp] using hzero z hzne hw
        rw [hμ0, expect_unif_chi]; simp [hTe]
    · rw [fourierCoeff_eq_zero_of_not_subset hdep hT, zero_mul, zero_mul]

/-- A distribution `μ` on `{0, 1}^{m*c}` is **`π`-symmetric** (`§2.2.3`) if `μ(x)` depends only
on the clause-satisfaction weight `W_π(x)`. -/
def IsPiSymmetric {m c : Nat} (π : RegPartition m c) (μ : QDist (Fin (m * c) → Bool)) : Prop :=
  ∀ x y : Fin (m * c) → Bool, piWeight π x = piWeight π y → μ.p x = μ.p y

/-- Relation between `inducedWeightDist π μ` and point mass of a `π`-symmetric distribution:
`μ̄(w) = C(m, w) * (2^c - 1)^w * μ(x)` whenever `W_π(x) = w`. -/
theorem inducedWeightDist_apply_of_isPiSymmetric {m c : Nat} (π : RegPartition m c)
    {μ : QDist (Fin (m * c) → Bool)} (hSym : IsPiSymmetric π μ)
    {x : Fin (m * c) → Bool} {w : Fin (m + 1)} (hw : piWeight π x = w.1) :
    (inducedWeightDist π μ).p w =
      ((Nat.choose m w.1 * (2 ^ c - 1) ^ w.1 : Nat) : ℚ) * μ.p x := by
  unfold inducedWeightDist mapDist
  dsimp only
  have hfilt : (Finset.univ.filter (fun y : Fin (m * c) → Bool => piWeightFin π y = w)) =
      Finset.univ.filter (fun y : Fin (m * c) → Bool => piWeight π y = w.1) := by
    ext y; simp [piWeightFin, Fin.ext_iff]
  have hsum :
      (∑ y : Fin (m * c) → Bool, if piWeightFin π y = w then μ.p y else 0) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin (m * c) → Bool => piWeight π y = w.1), μ.p x := by
    rw [← Finset.sum_filter, hfilt]
    refine Finset.sum_congr rfl fun y hy => ?_
    exact hSym y x ((Finset.mem_filter.mp hy).2.trans hw.symm)
  rw [hsum, Finset.sum_const, card_piWeight_eq π w.1, nsmul_eq_mul]

/-- A distribution satisfies `μ(F_π = 1) = 0` iff `μ̄(m) = 0`. -/
theorem probEvent_toROCNF_eq_inducedWeightDist_last {m c : Nat} (π : RegPartition m c)
    (μ : QDist (Fin (m * c) → Bool)) :
    probEvent μ π.toROCNF.eval = (inducedWeightDist π μ).p ⟨m, Nat.lt_succ_self m⟩ := by
  unfold probEvent inducedWeightDist mapDist
  dsimp only
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : π.toROCNF.eval x = true
  · have hw : piWeight π x = m := (π.toROCNF_eval_iff_piWeight x).mp h
    have hfin : piWeightFin π x = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hw
    simp [h, hfin]
  · have hne : piWeight π x ≠ m := fun hw => h ((π.toROCNF_eval_iff_piWeight x).mpr hw)
    have hfin : piWeightFin π x ≠ ⟨m, Nat.lt_succ_self m⟩ := fun hEq =>
      hne (congrArg Fin.val hEq)
    simp [h, hfin]

/-- Exact reconstruction of a `π`-symmetric distribution `μ` from an arbitrary weight
distribution `γ : QDist (Fin (m + 1))` when `c ≥ 1` (`μ(x) = γ(w) / (C(m, w) (2^c - 1)^w)`). -/
noncomputable def liftWeightDist {m c : Nat} (hc : 1 ≤ c) (π : RegPartition m c)
    (γ : QDist (Fin (m + 1))) : QDist (Fin (m * c) → Bool) where
  p x := γ.p (piWeightFin π x) /
    ((Nat.choose m (piWeight π x) * (2 ^ c - 1) ^ (piWeight π x) : Nat) : ℚ)
  nonneg x := div_nonneg (γ.nonneg _) (Nat.cast_nonneg _)
  sum_one := by
    have h2c : 1 ≤ 2 ^ c - 1 := by
      have : 2 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc
      omega
    have hpart := Finset.sum_fiberwise_of_maps_to (g := piWeightFin π)
      (s := (Finset.univ : Finset (Fin (m * c) → Bool)))
      (t := (Finset.univ : Finset (Fin (m + 1)))) (fun _ _ => Finset.mem_univ _)
      (fun x => γ.p (piWeightFin π x) /
        ((Nat.choose m (piWeight π x) * (2 ^ c - 1) ^ (piWeight π x) : Nat) : ℚ))
    rw [← hpart]
    have hterm : ∀ w : Fin (m + 1),
        (∑ x ∈ Finset.univ.filter (fun x => piWeightFin π x = w),
          γ.p (piWeightFin π x) /
            ((Nat.choose m (piWeight π x) * (2 ^ c - 1) ^ (piWeight π x) : Nat) : ℚ)) =
        γ.p w := by
      intro w
      have hcon : ∀ x ∈ Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeightFin π x = w),
          γ.p (piWeightFin π x) /
            ((Nat.choose m (piWeight π x) * (2 ^ c - 1) ^ (piWeight π x) : Nat) : ℚ) =
          γ.p w / ((Nat.choose m w.1 * (2 ^ c - 1) ^ w.1 : Nat) : ℚ) := by
        intro x hx
        have hxw : piWeightFin π x = w := (Finset.mem_filter.mp hx).2
        have hval : piWeight π x = w.1 := congrArg Fin.val hxw
        rw [hxw, hval]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeightFin π x = w)).card =
          Nat.choose m w.1 * (2 ^ c - 1) ^ w.1 := by
        have hEq : Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeightFin π x = w) =
            Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeight π x = w.1) := by
          ext x; simp [piWeightFin, Fin.ext_iff]
        rw [hEq, card_piWeight_eq]
      rw [hfilt]
      have hpos : 0 < Nat.choose m w.1 * (2 ^ c - 1) ^ w.1 :=
        Nat.mul_pos (Nat.choose_pos (Nat.le_of_lt_succ w.isLt)) (Nat.pow_pos h2c)
      have hne : ((Nat.choose m w.1 * (2 ^ c - 1) ^ w.1 : Nat) : ℚ) ≠ 0 := by
        exact_mod_cast hpos.ne'
      field_simp [hne]
    rw [Finset.sum_congr rfl (fun w _ => hterm w), γ.sum_one]

/-- `liftWeightDist` is `π`-symmetric and induces `γ` verbatim. -/
theorem liftWeightDist_spec {m c : Nat} (hc : 1 ≤ c) (π : RegPartition m c)
    (γ : QDist (Fin (m + 1))) :
    IsPiSymmetric π (liftWeightDist hc π γ) ∧
    inducedWeightDist π (liftWeightDist hc π γ) = γ := by
  have hSym : IsPiSymmetric π (liftWeightDist hc π γ) := by
    intro x y hxy
    have hfin : piWeightFin π x = piWeightFin π y := Fin.ext hxy
    simp [liftWeightDist, hxy, hfin]
  refine ⟨hSym, ?_⟩
  ext w
  have h2c : 1 ≤ 2 ^ c - 1 := by
    have : 2 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    omega
  have hpos : 0 < Nat.choose m w.1 * (2 ^ c - 1) ^ w.1 :=
    Nat.mul_pos (Nat.choose_pos (Nat.le_of_lt_succ w.isLt)) (Nat.pow_pos h2c)
  have hex : ∃ x : Fin (m * c) → Bool, piWeight π x = w.1 := by
    have hcard : 0 < (Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeight π x = w.1)).card := by
      rw [card_piWeight_eq]; exact hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  obtain ⟨x, hx⟩ := hex
  rw [inducedWeightDist_apply_of_isPiSymmetric π hSym hx]
  have hfin : piWeightFin π x = w := Fin.ext hx
  simp only [liftWeightDist, hx, hfin]
  have hne : ((Nat.choose m w.1 * (2 ^ c - 1) ^ w.1 : Nat) : ℚ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  field_simp [hne]

/-! ### `GL_n(𝔽₂)` Block-Permutation Symmetrization (`Appendix A`, `Lemma 3.1`, `[BN13-E4]`) -/

/-- `ZMod 2` bit conversion `Bool → ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- `Bool` recovery `ZMod 2 → Bool`. -/
def zmod2ToBool (z : ZMod 2) : Bool := decide (z = 1)

private theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

private theorem boolToZMod2_zmod2ToBool (z : ZMod 2) : boolToZMod2 (zmod2ToBool z) = z := by
  fin_cases z <;> rfl

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

-- Explicit involution matrix `invMat_u` over `ZMod 2` (`c × c`) sending `e₀` to `u'` when `u' 0 = 1`.
private def invUnitMat {c : Nat} (u' : Fin c → ZMod 2) :
    Matrix (Fin c) (Fin c) (ZMod 2) :=
  Matrix.of fun i j => if j.1 = 0 then u' i else if i = j then 1 else 0

private theorem invUnitMat_sq {c : Nat} (hc : 0 < c) (u' : Fin c → ZMod 2) (hu0 : u' ⟨0, hc⟩ = 1) :
    invUnitMat u' * invUnitMat u' = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj : j.1 = 0
  · have hj0 : j = ⟨0, hc⟩ := Fin.ext hj
    subst hj0
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hc⟩ : Fin c))]
    have h0 : invUnitMat u' i ⟨0, hc⟩ * invUnitMat u' ⟨0, hc⟩ ⟨0, hc⟩ = u' i := by
      simp [invUnitMat, hu0]
    have hrest : (∑ k ∈ Finset.univ.erase (⟨0, hc⟩ : Fin c),
        invUnitMat u' i k * invUnitMat u' k ⟨0, hc⟩) =
        if i = ⟨0, hc⟩ then 0 else u' i := by
      by_cases hi : i = ⟨0, hc⟩
      · subst hi
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkne : k.1 ≠ 0 := fun h0' => (Finset.mem_erase.mp hk).1 (Fin.ext h0')
        have hik : (⟨0, hc⟩ : Fin c) ≠ k := fun h => hkne (congrArg Fin.val h).symm
        simp [invUnitMat, hkne, hik]
      · have himem : i ∈ Finset.univ.erase (⟨0, hc⟩ : Fin c) :=
          Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single i]
        · have hine0 : i.1 ≠ 0 := fun h0' => hi (Fin.ext h0')
          simp [invUnitMat, hine0, hi]
        · intro k hk hki
          have hkne : k.1 ≠ 0 := fun h0' => (Finset.mem_erase.mp hk).1 (Fin.ext h0')
          simp only [invUnitMat, Matrix.of_apply, hkne, hi, ↓reduceIte, hki.symm, zero_mul]
        · intro hni; exact absurd himem hni
    rw [h0, hrest]
    by_cases hi : i = ⟨0, hc⟩
    · subst hi; simp [hu0]
    · simp only [hi, ↓reduceIte]
      rcases zmod2_eq_zero_or_one (u' i) with h | h <;> simp [h]
      decide
  · rw [Finset.sum_eq_single j]
    · by_cases hij : i = j <;> simp [invUnitMat, hj, hij]
    · intro k _ hkj
      by_cases hk0 : k.1 = 0
      · simp only [invUnitMat, Matrix.of_apply, hk0, hj, hkj, ↓reduceIte, mul_zero]
      · simp only [invUnitMat, Matrix.of_apply, hk0, hj, hkj, ↓reduceIte, mul_zero]
    · intro hnj; exact absurd (Finset.mem_univ j) hnj

/-- Invertible `c × c` matrix over `ZMod 2` (`GL_c(𝔽₂)` element represented with explicit inverse). -/
structure GLMat (c : Nat) where
  -- Forward matrix.
  val : Matrix (Fin c) (Fin c) (ZMod 2)
  -- Explicit inverse matrix.
  inv : Matrix (Fin c) (Fin c) (ZMod 2)
  -- Left-inverse law.
  inv_mul : inv * val = 1
  -- Right-inverse law.
  mul_inv : val * inv = 1

noncomputable instance instFintypeGLMat (c : Nat) : Fintype (GLMat c) :=
  letI := Classical.decEq (Matrix (Fin c) (Fin c) (ZMod 2))
  Fintype.ofEquiv
    { p : Matrix (Fin c) (Fin c) (ZMod 2) × Matrix (Fin c) (Fin c) (ZMod 2) //
        p.2 * p.1 = 1 ∧ p.1 * p.2 = 1 }
    { toFun := fun ⟨⟨A, B⟩, h1, h2⟩ => ⟨A, B, h1, h2⟩
      invFun := fun M => ⟨⟨M.val, M.inv⟩, M.inv_mul, M.mul_inv⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Identity element of `GLMat c`. -/
def GLMat.one (c : Nat) : GLMat c where
  val := 1
  inv := 1
  inv_mul := mul_one 1
  mul_inv := mul_one 1

noncomputable instance (c : Nat) : Nonempty (GLMat c) := ⟨GLMat.one c⟩

/-- Composition of two `GLMat c` elements. -/
def GLMat.mul {c : Nat} (A B : GLMat c) : GLMat c where
  val := A.val * B.val
  inv := B.inv * A.inv
  inv_mul := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A.inv A.val B.val, A.inv_mul,
    Matrix.one_mul, B.inv_mul]
  mul_inv := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc B.val B.inv A.inv, B.mul_inv,
    Matrix.one_mul, A.mul_inv]

/-- Extensionality for `GLMat c` from `.val`. -/
@[ext]
theorem GLMat.ext {c : Nat} {A B : GLMat c} (hv : A.val = B.val) : A = B := by
  have hi : A.inv = B.inv := calc
    A.inv = A.inv * 1 := (Matrix.mul_one _).symm
    _ = A.inv * (B.val * B.inv) := by rw [B.mul_inv]
    _ = (A.inv * A.val) * B.inv := by rw [← hv, Matrix.mul_assoc]
    _ = B.inv := by rw [A.inv_mul, Matrix.one_mul]
  cases A; cases B; simp_all

/-- Inverse of a `GLMat c` element. -/
def GLMat.symm {c : Nat} (A : GLMat c) : GLMat c where
  val := A.inv
  inv := A.val
  inv_mul := A.mul_inv
  mul_inv := A.inv_mul

-- Explicit `GLMat c` mapping `e₀` to any nonzero vector `u : Fin c → ZMod 2`.
private noncomputable def glFromE0 {c : Nat} (hc : 0 < c) (u : Fin c → ZMod 2)
    (hu : u ≠ 0) : GLMat c :=
  let hex : ∃ k : Fin c, u k = 1 := by
    by_contra h; push Not at h; apply hu; funext k
    have hk := h k
    rcases zmod2_eq_zero_or_one (u k) with hk' | hk'
    · exact hk'
    · exact absurd hk' hk
  let k₀ : Fin c := Classical.choose hex
  let hk₀ : u k₀ = 1 := Classical.choose_spec hex
  let sw := Equiv.swap (⟨0, hc⟩ : Fin c) k₀
  let P : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.of fun i j => if i = sw j then 1 else 0
  let u' : Fin c → ZMod 2 := fun i => u (sw i)
  let L := invUnitMat u'
  have hP_sq : P * P = 1 := by
    have hsw : ∀ x : Fin c, sw (sw x) = x := fun x => by
      dsimp [sw]
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (sw j)]
    · by_cases hij : i = j
      · subst hij
        simp only [P, Matrix.of_apply, hsw, ↓reduceIte, mul_one]
      · have hne : i ≠ sw (sw j) := fun h => hij (h.trans (hsw j))
        simp only [P, Matrix.of_apply, hsw, hij, hne, ↓reduceIte, mul_one]
    · intro k _ hkj
      simp only [P, Matrix.of_apply]
      have hkj' : ¬ (k = sw j) := hkj
      simp only [hkj', ↓reduceIte, mul_zero]
    · intro hnj; exact absurd (Finset.mem_univ _) hnj
  have hL_sq : L * L = 1 := invUnitMat_sq hc u' (by simpa [u', sw] using hk₀)
  { val := P * L
    inv := L * P
    inv_mul := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc P P L, hP_sq, Matrix.one_mul, hL_sq]
    mul_inv := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc L L P, hL_sq, Matrix.one_mul, hP_sq] }

private theorem glFromE0_mulVec_e0 {c : Nat} (hc : 0 < c) (u : Fin c → ZMod 2) (hu : u ≠ 0) :
    (glFromE0 hc u hu).val.mulVec (fun k => if k.1 = 0 then 1 else 0) = u := by
  let hex : ∃ k : Fin c, u k = 1 := by
    by_contra h; push Not at h; apply hu; funext k
    have hk := h k
    rcases zmod2_eq_zero_or_one (u k) with hk' | hk'
    · exact hk'
    · exact absurd hk' hk
  let k₀ : Fin c := Classical.choose hex
  let sw := Equiv.swap (⟨0, hc⟩ : Fin c) k₀
  let u' : Fin c → ZMod 2 := fun i => u (sw i)
  have hLe0 : (invUnitMat u').mulVec (fun k => if k.1 = 0 then 1 else 0) = u' := by
    ext i; rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨0, hc⟩]
    · simp [invUnitMat]
    · intro k _ hkne
      have hk0 : k.1 ≠ 0 := fun h0 => hkne (Fin.ext h0)
      simp [hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext i
  change ((Matrix.of fun i j => if i = sw j then (1 : ZMod 2) else 0) * invUnitMat u').mulVec
    (fun k => if k.1 = 0 then 1 else 0) i = u i
  rw [← Matrix.mulVec_mulVec, hLe0, Matrix.mulVec, dotProduct]
  have hsw : ∀ x : Fin c, sw (sw x) = x := fun x => by
    dsimp [sw]
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  rw [Finset.sum_eq_single (sw i)]
  · simp [u', hsw]
  · intro k _ hki
    have hne : i ≠ sw k := fun h => hki (by rw [h, hsw])
    simp only [Matrix.of_apply, hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For any two nonzero `u, v : Fin c → ZMod 2`, there exists `M : GLMat c` with `M.val *ᵥ u = v`. -/
theorem exists_glMat_mulVec {c : Nat} (hc : 0 < c) (u v : Fin c → ZMod 2)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ M : GLMat c, M.val.mulVec u = v := by
  let Mu := glFromE0 hc u hu
  let Mv := glFromE0 hc v hv
  let M := GLMat.mul Mv Mu.symm
  refine ⟨M, ?_⟩
  rw [show M.val = Mv.val * Mu.inv from rfl, ← Matrix.mulVec_mulVec]
  have he0u : Mu.inv.mulVec u = fun k => if k.1 = 0 then 1 else 0 := by
    calc Mu.inv.mulVec u
        = Mu.inv.mulVec (Mu.val.mulVec (fun k => if k.1 = 0 then 1 else 0)) := by
            rw [glFromE0_mulVec_e0]
      _ = (Mu.inv * Mu.val).mulVec (fun k => if k.1 = 0 then 1 else 0) := by
            rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin c) (Fin c) (ZMod 2)).mulVec (fun k => if k.1 = 0 then 1 else 0) := by
            rw [Mu.inv_mul]
      _ = fun k => if k.1 = 0 then 1 else 0 := Matrix.one_mulVec _
  rw [he0u, glFromE0_mulVec_e0]

/-- `π`-block permutation matrix group element in `GL_{m*c}(𝔽₂)` (`Appendix A`):
a pair `(σ, M)` of block permutation `σ ∈ S_m` and blockwise invertibles `M : Fin m → GLMat c`. -/
structure BlockSymElem (m c : Nat) where
  -- Block permutation on clause indices `Fin m`.
  perm : Equiv.Perm (Fin m)
  -- Local invertible `c × c` linear transformation on each clause block.
  blocks : Fin m → GLMat c

noncomputable instance (m c : Nat) : Fintype (BlockSymElem m c) :=
  Fintype.ofEquiv (Equiv.Perm (Fin m) × (Fin m → GLMat c))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.perm, g.blocks)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

noncomputable instance (m c : Nat) : Nonempty (BlockSymElem m c) :=
  ⟨⟨Equiv.refl _, fun _ => GLMat.one c⟩⟩

/-- Matrix representation `T : Matrix (Fin (m * c)) (Fin (m * c)) (ZMod 2)` of a
`BlockSymElem` with respect to `π`. -/
noncomputable def blockPermMat {m c : Nat} (π : RegPartition m c) (g : BlockSymElem m c) :
    Matrix (Fin (m * c)) (Fin (m * c)) (ZMod 2) :=
  Matrix.of fun i₁ i₂ =>
    let p₁ := π.blockEquiv.symm i₁
    let p₂ := π.blockEquiv.symm i₂
    if g.perm p₂.1 = p₁.1 then (g.blocks p₂.1).val p₁.2 p₂.2 else 0

/-- Extensionality for `BlockSymElem m c`. -/
@[ext]
theorem BlockSymElem.ext {m c : Nat} {g₁ g₂ : BlockSymElem m c}
    (hp : g₁.perm = g₂.perm) (hb : g₁.blocks = g₂.blocks) : g₁ = g₂ := by
  cases g₁; cases g₂; simp_all

/-- Group multiplication on `BlockSymElem m c`. -/
def BlockSymElem.mul {m c : Nat} (g₁ g₂ : BlockSymElem m c) : BlockSymElem m c where
  perm := g₁.perm * g₂.perm
  blocks j := GLMat.mul (g₁.blocks (g₂.perm j)) (g₂.blocks j)

/-- Inverse element in `BlockSymElem m c`. -/
def BlockSymElem.inv {m c : Nat} (g : BlockSymElem m c) : BlockSymElem m c where
  perm := g.perm.symm
  blocks j := (g.blocks (g.perm.symm j)).symm

/-- Identity element in `BlockSymElem m c`. -/
def BlockSymElem.one (m c : Nat) : BlockSymElem m c where
  perm := 1
  blocks _ := GLMat.one c

/-- Associativity of block-permutation multiplication. -/
theorem BlockSymElem.mul_assoc {m c : Nat} (g₁ g₂ g₃ : BlockSymElem m c) :
    (g₁.mul g₂).mul g₃ = g₁.mul (g₂.mul g₃) := by
  ext j
  · simp [BlockSymElem.mul, mul_assoc]
  · simp [BlockSymElem.mul, GLMat.mul, Matrix.mul_assoc]

/-- Right-identity law for `BlockSymElem.mul`. -/
theorem BlockSymElem.mul_one {m c : Nat} (g : BlockSymElem m c) :
    g.mul (BlockSymElem.one m c) = g := by
  ext j
  · simp [BlockSymElem.mul, BlockSymElem.one]
  · simp [BlockSymElem.mul, BlockSymElem.one, GLMat.mul, GLMat.one]

/-- Left-identity law for `BlockSymElem.mul`. -/
theorem BlockSymElem.one_mul {m c : Nat} (g : BlockSymElem m c) :
    (BlockSymElem.one m c).mul g = g := by
  ext j
  · simp [BlockSymElem.mul, BlockSymElem.one]
  · simp [BlockSymElem.mul, BlockSymElem.one, GLMat.mul, GLMat.one]

/-- Right-inverse law for `BlockSymElem.mul`. -/
theorem BlockSymElem.mul_inv_self {m c : Nat} (g : BlockSymElem m c) :
    g.mul g.inv = BlockSymElem.one m c := by
  ext j
  · simp [BlockSymElem.mul, BlockSymElem.inv, BlockSymElem.one]
  · simp [BlockSymElem.mul, BlockSymElem.inv, BlockSymElem.one, GLMat.mul, GLMat.symm,
      GLMat.one, (g.blocks (g.perm.symm j)).mul_inv]

/-- Left-inverse law for `BlockSymElem.mul`. -/
theorem BlockSymElem.inv_mul_self {m c : Nat} (g : BlockSymElem m c) :
    g.inv.mul g = BlockSymElem.one m c := by
  ext j
  · simp [BlockSymElem.mul, BlockSymElem.inv, BlockSymElem.one]
  · simp [BlockSymElem.mul, BlockSymElem.inv, BlockSymElem.one, GLMat.mul, GLMat.symm,
      GLMat.one, (g.blocks j).inv_mul]

/-- Matrix multiplication matches `BlockSymElem.mul`. -/
theorem blockPermMat_mul {m c : Nat} (π : RegPartition m c) (g₁ g₂ : BlockSymElem m c) :
    blockPermMat π (g₁.mul g₂) = blockPermMat π g₁ * blockPermMat π g₂ := by
  ext i₁ i₂
  rw [Matrix.mul_apply]
  let p₁ := π.blockEquiv.symm i₁
  let p₂ := π.blockEquiv.symm i₂
  have hsum := Fintype.sum_equiv π.blockEquiv
    (fun q => blockPermMat π g₁ i₁ (π.blockEquiv q) * blockPermMat π g₂ (π.blockEquiv q) i₂)
    (fun k => blockPermMat π g₁ i₁ k * blockPermMat π g₂ k i₂) (fun _ => rfl)
  rw [← hsum, Fintype.sum_prod_type]
  have hcol : ∀ j : Fin m,
      (∑ k : Fin c, blockPermMat π g₁ i₁ (π.blockEquiv (j, k)) *
        blockPermMat π g₂ (π.blockEquiv (j, k)) i₂) =
      if g₂.perm p₂.1 = j ∧ g₁.perm j = p₁.1 then
        ((g₁.blocks j).val * (g₂.blocks p₂.1).val) p₁.2 p₂.2
      else 0 := by
    intro j
    by_cases h2 : g₂.perm p₂.1 = j
    · by_cases h1 : g₁.perm j = p₁.1
      · simp only [h2, h1, and_self, ↓reduceIte, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1' : g₁.perm j = (π.blockEquiv.symm i₁).1 := h1
        have h2' : g₂.perm (π.blockEquiv.symm i₂).1 = j := h2
        simp only [blockPermMat, Matrix.of_apply, Equiv.symm_apply_apply, h1', h2', ↓reduceIte]
        rfl
      · have hne : ¬ (g₂.perm p₂.1 = j ∧ g₁.perm j = p₁.1) := fun h => h1 h.2
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have h1' : g₁.perm j ≠ (π.blockEquiv.symm i₁).1 := h1
        simp only [blockPermMat, Matrix.of_apply, Equiv.symm_apply_apply, h1', ↓reduceIte, zero_mul]
    · have hne : ¬ (g₂.perm p₂.1 = j ∧ g₁.perm j = p₁.1) := fun h => h2 h.1
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h2' : g₂.perm (π.blockEquiv.symm i₂).1 ≠ j := h2
      simp only [blockPermMat, Matrix.of_apply, Equiv.symm_apply_apply, h2', ↓reduceIte, mul_zero]
  simp_rw [hcol]
  rw [Finset.sum_eq_single (g₂.perm p₂.1)]
  · by_cases h1 : g₁.perm (g₂.perm p₂.1) = p₁.1
    · have h1' : (g₁.mul g₂).perm (π.blockEquiv.symm i₂).1 = (π.blockEquiv.symm i₁).1 := h1
      simp only [h1, h1', and_self, ↓reduceIte, blockPermMat, Matrix.of_apply]
      rfl
    · have hne : (g₁.mul g₂).perm (π.blockEquiv.symm i₂).1 ≠ (π.blockEquiv.symm i₁).1 := h1
      simp only [h1, and_false, ↓reduceIte, blockPermMat, Matrix.of_apply, hne]
  · intro j _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact matrix-inversion identity `blockPermMat π g.inv * blockPermMat π g = 1`. -/
theorem blockPermMat_inv_mul {m c : Nat} (π : RegPartition m c) (g : BlockSymElem m c) :
    blockPermMat π g.inv * blockPermMat π g = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  let p₁ := π.blockEquiv.symm i₁
  let p₂ := π.blockEquiv.symm i₂
  have hsum := Fintype.sum_equiv π.blockEquiv
    (fun q => blockPermMat π g.inv i₁ (π.blockEquiv q) * blockPermMat π g (π.blockEquiv q) i₂)
    (fun k => blockPermMat π g.inv i₁ k * blockPermMat π g k i₂) (fun _ => rfl)
  rw [← hsum, Fintype.sum_prod_type]
  have hj : ∀ j : Fin m,
      (∑ k : Fin c, blockPermMat π g.inv i₁ (π.blockEquiv (j, k)) *
        blockPermMat π g (π.blockEquiv (j, k)) i₂) =
      if j = g.perm p₂.1 ∧ j = g.perm p₁.1 then
        if p₁.2 = p₂.2 then 1 else 0
      else 0 := by
    intro j
    by_cases h1 : g.perm p₂.1 = j
    · by_cases h2 : g.perm.symm j = p₁.1
      · have hp1 : j = g.perm p₁.1 := by rw [← h2, Equiv.apply_symm_apply]
        simp only [h1, hp1, and_self, ↓reduceIte]
        have hterm : ∀ k : Fin c,
            blockPermMat π g.inv i₁ (π.blockEquiv (j, k)) *
              blockPermMat π g (π.blockEquiv (j, k)) i₂ =
            (g.blocks p₂.1).inv p₁.2 k * (g.blocks p₂.1).val k p₂.2 := by
          intro k
          have h2' : g.perm.symm j = (π.blockEquiv.symm i₁).1 := h2
          have h1' : g.perm (π.blockEquiv.symm i₂).1 = j := h1
          have hblkp1 : (π.blockEquiv.symm i₁).1 = (π.blockEquiv.symm i₂).1 := by
            rw [← h2', ← h1', Equiv.symm_apply_apply]
          simp only [blockPermMat, Matrix.of_apply, Equiv.symm_apply_apply, BlockSymElem.inv,
            GLMat.symm, h2', h1', ↓reduceIte, hblkp1]
          rfl
        have hj' : j = g.perm p₁.1 := hp1
        subst hj'
        rw [Finset.sum_congr rfl fun k _ => hterm k]
        have hmul := congrArg (fun M : Matrix (Fin c) (Fin c) (ZMod 2) => M p₁.2 p₂.2)
          (g.blocks p₂.1).inv_mul
        simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
      · have hne : ¬ (j = g.perm p₂.1 ∧ j = g.perm p₁.1) := fun h => h2 (by rw [h.2]; simp)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have h2' : g.perm.symm j ≠ (π.blockEquiv.symm i₁).1 := h2
        simp only [blockPermMat, Matrix.of_apply, Equiv.symm_apply_apply, BlockSymElem.inv, h2',
          ↓reduceIte, zero_mul]
    · have hne : ¬ (j = g.perm p₂.1 ∧ j = g.perm p₁.1) := fun h => h1 h.1.symm
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1' : g.perm (π.blockEquiv.symm i₂).1 ≠ j := h1
      simp only [blockPermMat, Matrix.of_apply, Equiv.symm_apply_apply, h1', ↓reduceIte, mul_zero]
  simp_rw [hj]
  by_cases hp12 : p₁.1 = p₂.1
  · rw [Finset.sum_eq_single (g.perm p₂.1)]
    · simp only [hp12, and_self, ↓reduceIte]
      by_cases hk : p₁.2 = p₂.2
      · have hi : i₁ = i₂ := π.blockEquiv.symm.injective (Prod.ext hp12 hk)
        simp [hk, hi]
      · have hi : i₁ ≠ i₂ := fun h => hk (congrArg Prod.snd (congrArg π.blockEquiv.symm h))
        simp [hk, hi]
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hsum0 : (∑ j : Fin m, if j = g.perm p₂.1 ∧ j = g.perm p₁.1 then
        if p₁.2 = p₂.2 then (1 : ZMod 2) else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : ¬ (j = g.perm p₂.1 ∧ j = g.perm p₁.1) := fun ⟨ha, hb⟩ =>
        hp12 (g.perm.injective (hb.symm.trans ha))
      simp [hne]
    have hi : i₁ ≠ i₂ := fun h => hp12 (congrArg Prod.fst (congrArg π.blockEquiv.symm h))
    simp [hsum0, hi]

/-- Right-inverse identity `blockPermMat π g * blockPermMat π g.inv = 1`. -/
theorem blockPermMat_mul_inv {m c : Nat} (π : RegPartition m c) (g : BlockSymElem m c) :
    blockPermMat π g * blockPermMat π g.inv = 1 := by
  have h := blockPermMat_inv_mul π g.inv
  have heq : blockPermMat π g.inv.inv = blockPermMat π g := by
    ext i₁ i₂
    simp [blockPermMat, BlockSymElem.inv, GLMat.symm]
  rwa [heq] at h

/-- `blockPermMat π g` satisfies the exact Appendix A block-permutation condition (`0 < c`):
each block `π(j₁)` receives contributions from a unique block `π(j₂)`. -/
theorem blockPermMat_isBlockPerm {m c : Nat} (hc : 0 < c) (π : RegPartition m c)
    (g : BlockSymElem m c) (j₁ : Fin m) :
    ∃! j₂ : Fin m, ∀ j₃ : Fin m, j₃ ≠ j₂ →
      ∀ i₁ ∈ π.clauses j₁, ∀ i₃ ∈ π.clauses j₃, blockPermMat π g i₁ i₃ = 0 := by
  refine ⟨g.perm.symm j₁, fun j₃ hne i₁ hi₁ i₃ hi₃ => ?_, fun j₂' hj₂' => ?_⟩
  · have hcl1 : (π.blockEquiv.symm i₁).1 = j₁ := by
      have hmem : π.blockEquiv (π.blockEquiv.symm i₁) ∈ π.clauses (π.blockEquiv.symm i₁).1 :=
        π.blockEquiv_mem _ _
      simp only [Equiv.apply_symm_apply] at hmem
      exact (π.clauseOf_eq_of_mem hmem).symm.trans (π.clauseOf_eq_of_mem hi₁)
    have hcl3 : (π.blockEquiv.symm i₃).1 = j₃ := by
      have hmem : π.blockEquiv (π.blockEquiv.symm i₃) ∈ π.clauses (π.blockEquiv.symm i₃).1 :=
        π.blockEquiv_mem _ _
      simp only [Equiv.apply_symm_apply] at hmem
      exact (π.clauseOf_eq_of_mem hmem).symm.trans (π.clauseOf_eq_of_mem hi₃)
    simp only [blockPermMat, Matrix.of_apply, hcl1, hcl3]
    have hperm_ne : g.perm j₃ ≠ j₁ := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
    simp only [hperm_ne, ↓reduceIte]
  · by_contra hne
    let j₂ := g.perm.symm j₁
    have hneq : j₂ ≠ j₂' := fun h => hne h.symm
    let M := g.blocks j₂
    have hex : ∃ a b : Fin c, M.val a b ≠ 0 := by
      by_contra h0; push Not at h0
      have hM0 : M.val = 0 := Matrix.ext fun a b => h0 a b
      have h1 : (1 : Matrix (Fin c) (Fin c) (ZMod 2)) ⟨0, hc⟩ ⟨0, hc⟩ = 0 := by
        have := congrArg (fun X : Matrix (Fin c) (Fin c) (ZMod 2) => X ⟨0, hc⟩ ⟨0, hc⟩) M.inv_mul
        rw [hM0, Matrix.mul_zero] at this
        exact this.symm
      simp at h1
    obtain ⟨a, b, hab⟩ := hex
    let i₁ := π.blockEquiv (j₁, a)
    let i₂ := π.blockEquiv (j₂, b)
    have hzero := hj₂' j₂ hneq i₁ (π.blockEquiv_mem j₁ a) i₂ (π.blockEquiv_mem j₂ b)
    have hperm : g.perm j₂ = j₁ := Equiv.apply_symm_apply _ _
    simp only [blockPermMat, Matrix.of_apply, i₁, i₂, Equiv.symm_apply_apply, hperm, ↓reduceIte] at hzero
    exact hab hzero

/-- Action of `g : BlockSymElem m c` on `Fin (m * c) → Bool` via `blockPermMat π g`. -/
noncomputable def blockAction {m c : Nat} (π : RegPartition m c) (g : BlockSymElem m c) :
    (Fin (m * c) → Bool) ≃ (Fin (m * c) → Bool) where
  toFun x i := zmod2ToBool ((blockPermMat π g).mulVec (fun k => boolToZMod2 (x k)) i)
  invFun x i := zmod2ToBool ((blockPermMat π g.inv).mulVec (fun k => boolToZMod2 (x k)) i)
  left_inv x := funext fun i => by
    simp_rw [boolToZMod2_zmod2ToBool, Matrix.mulVec_mulVec, blockPermMat_inv_mul,
      Matrix.one_mulVec, zmod2ToBool_boolToZMod2]
  right_inv x := funext fun i => by
    simp_rw [boolToZMod2_zmod2ToBool, Matrix.mulVec_mulVec, blockPermMat_mul_inv,
      Matrix.one_mulVec, zmod2ToBool_boolToZMod2]

/-- Composition law `blockAction π (g₁.mul g₂) x = blockAction π g₁ (blockAction π g₂ x)`. -/
theorem blockAction_mul {m c : Nat} (π : RegPartition m c) (g₁ g₂ : BlockSymElem m c)
    (x : Fin (m * c) → Bool) :
    blockAction π (g₁.mul g₂) x = blockAction π g₁ (blockAction π g₂ x) := by
  funext i
  dsimp only [blockAction, Equiv.coe_fn_mk]
  simp_rw [boolToZMod2_zmod2ToBool, Matrix.mulVec_mulVec, blockPermMat_mul]

/-- Local block formula for `blockAction π g x` on block `g.perm j`. -/
theorem blockAction_bitsEquiv {m c : Nat} (π : RegPartition m c) (g : BlockSymElem m c)
    (x : Fin (m * c) → Bool) (j : Fin m) (k : Fin c) :
    boolToZMod2 (π.bitsEquiv (blockAction π g x) (g.perm j) k) =
      (g.blocks j).val.mulVec (fun k' => boolToZMod2 (π.bitsEquiv x j k')) k := by
  dsimp only [RegPartition.bitsEquiv, blockAction, Equiv.coe_fn_mk]
  rw [boolToZMod2_zmod2ToBool, Matrix.mulVec, dotProduct]
  have hsum := Fintype.sum_equiv π.blockEquiv
    (fun q => blockPermMat π g (π.blockEquiv (g.perm j, k)) (π.blockEquiv q) *
      boolToZMod2 (x (π.blockEquiv q)))
    (fun i' => blockPermMat π g (π.blockEquiv (g.perm j, k)) i' * boolToZMod2 (x i'))
    (fun _ => rfl)
  rw [← hsum, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k' _ => ?_
    simp [blockPermMat, Equiv.symm_apply_apply]
  · intro j' _ hjne
    refine Finset.sum_eq_zero fun k' _ => ?_
    have hne : g.perm j' ≠ g.perm j := fun h => hjne (g.perm.injective h)
    simp [blockPermMat, Equiv.symm_apply_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Appendix A (i):** `blockAction π g` preserves `π`-weight: `W_π(T x) = W_π(x)`. -/
theorem piWeight_blockAction {m c : Nat} (π : RegPartition m c) (g : BlockSymElem m c)
    (x : Fin (m * c) → Bool) :
    piWeight π (blockAction π g x) = piWeight π x := by
  rw [piWeight_bitsEquiv, piWeight_bitsEquiv]
  refine Finset.card_bij (fun j' _ => g.perm.symm j') ?_ (fun _ _ _ _ h => g.perm.symm.injective h) ?_
  · intro j' hj'
    rw [Finset.mem_filter] at hj' ⊢
    refine ⟨Finset.mem_univ _, fun h0 => hj'.2 (funext fun k => ?_)⟩
    have hmul : boolToZMod2 (π.bitsEquiv (blockAction π g x) (g.perm (g.perm.symm j')) k) = 0 := by
      rw [blockAction_bitsEquiv]
      have hvec : (fun k' => boolToZMod2 (π.bitsEquiv x (g.perm.symm j') k')) = 0 :=
        funext fun k' => by simp [congrFun h0 k', boolToZMod2]
      rw [hvec, Matrix.mulVec_zero, Pi.zero_apply]
    rw [Equiv.apply_symm_apply] at hmul
    cases h : π.bitsEquiv (blockAction π g x) j' k
    · rfl
    · simp [h, boolToZMod2] at hmul
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨g.perm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hj.2 (funext fun k' => ?_)⟩,
      Equiv.symm_apply_apply _ _⟩
    have hzero : (g.blocks j).val.mulVec (fun k'' => boolToZMod2 (π.bitsEquiv x j k'')) = 0 :=
      funext fun k => by
        rw [← blockAction_bitsEquiv π g x j k, congrFun h0 k]
        rfl
    have hrec : (fun k'' => boolToZMod2 (π.bitsEquiv x j k'')) k' = 0 := by
      have hinv := congrArg (fun v => (g.blocks j).inv.mulVec v k') hzero
      rw [Matrix.mulVec_mulVec, (g.blocks j).inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    cases h : π.bitsEquiv x j k'
    · rfl
    · simp [h, boolToZMod2] at hrec

-- Build permutation `σ : Equiv.Perm (Fin m)` mapping `Sx` to `Sy` when `Sx.card = Sy.card`.
private noncomputable def permOfCardEq {m : Nat} (Sx Sy : Finset (Fin m))
    (hcard : Sx.card = Sy.card) : Equiv.Perm (Fin m) :=
  let eIn : Sx ≃ Sy := Fintype.equivOfCardEq (by simp [hcard])
  let eOut : ↥(Sxᶜ) ≃ ↥(Syᶜ) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcard])
  { toFun := fun j =>
      if h : j ∈ Sx then (eIn ⟨j, h⟩).1 else (eOut ⟨j, Finset.mem_compl.mpr h⟩).1
    invFun := fun j =>
      if h : j ∈ Sy then (eIn.symm ⟨j, h⟩).1 else (eOut.symm ⟨j, Finset.mem_compl.mpr h⟩).1
    left_inv := fun j => by
      by_cases h : j ∈ Sx
      · simp [h, (eIn ⟨j, h⟩).2]
      · have hnot : (eOut ⟨j, Finset.mem_compl.mpr h⟩).1 ∉ Sy :=
          Finset.mem_compl.mp (eOut ⟨j, Finset.mem_compl.mpr h⟩).2
        simp [h, hnot]
    right_inv := fun j => by
      by_cases h : j ∈ Sy
      · simp [h, (eIn.symm ⟨j, h⟩).2]
      · have hnot : (eOut.symm ⟨j, Finset.mem_compl.mpr h⟩).1 ∉ Sx :=
          Finset.mem_compl.mp (eOut.symm ⟨j, Finset.mem_compl.mpr h⟩).2
        simp [h, hnot] }

private theorem permOfCardEq_mem_iff {m : Nat} (Sx Sy : Finset (Fin m))
    (hcard : Sx.card = Sy.card) (j : Fin m) :
    j ∈ Sx ↔ permOfCardEq Sx Sy hcard j ∈ Sy := by
  let eIn : Sx ≃ Sy := Fintype.equivOfCardEq (by simp [hcard])
  let eOut : ↥(Sxᶜ) ≃ ↥(Syᶜ) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcard])
  change j ∈ Sx ↔ (if h : j ∈ Sx then (eIn ⟨j, h⟩).1 else (eOut ⟨j, Finset.mem_compl.mpr h⟩).1) ∈ Sy
  split_ifs with h
  · exact ⟨fun _ => (eIn ⟨j, h⟩).2, fun _ => h⟩
  · have hnot : (eOut ⟨j, Finset.mem_compl.mpr h⟩).1 ∉ Sy :=
      Finset.mem_compl.mp (eOut ⟨j, Finset.mem_compl.mpr h⟩).2
    exact ⟨fun hj => absurd hj h, fun hj => absurd hj hnot⟩

/-- **Appendix A (ii) (`[BN13-E4]` Fixed `W_π(x) = W_π(y)`):**
For `0 < c`, whenever `W_π(x) = W_π(y)`, there exists `g : BlockSymElem m c` with
`blockAction π g x = y`. -/
theorem blockAction_transitive {m c : Nat} (hc : 0 < c) (π : RegPartition m c)
    {x y : Fin (m * c) → Bool} (hw : piWeight π x = piWeight π y) :
    ∃ g : BlockSymElem m c, blockAction π g x = y := by
  classical
  let Sx := Finset.univ.filter (fun j : Fin m => π.bitsEquiv x j ≠ fun _ => false)
  let Sy := Finset.univ.filter (fun j : Fin m => π.bitsEquiv y j ≠ fun _ => false)
  have hcard : Sx.card = Sy.card := by
    simpa [Sx, Sy, piWeight_bitsEquiv] using hw
  let σ := permOfCardEq Sx Sy hcard
  have hmem_iff : ∀ j : Fin m, j ∈ Sx ↔ σ j ∈ Sy := permOfCardEq_mem_iff Sx Sy hcard
  have hM : ∀ j : Fin m, ∃ M : GLMat c,
      M.val.mulVec (fun k => boolToZMod2 (π.bitsEquiv x j k)) =
        (fun k => boolToZMod2 (π.bitsEquiv y (σ j) k)) := by
    intro j
    by_cases hj : j ∈ Sx
    · have hσ : σ j ∈ Sy := (hmem_iff j).mp hj
      have hxnz : (fun k => boolToZMod2 (π.bitsEquiv x j k)) ≠ 0 := by
        intro h0
        apply (Finset.mem_filter.mp hj).2
        funext k
        have hk := congrFun h0 k
        cases h : π.bitsEquiv x j k <;> simp_all [boolToZMod2]
      have hynz : (fun k => boolToZMod2 (π.bitsEquiv y (σ j) k)) ≠ 0 := by
        intro h0
        apply (Finset.mem_filter.mp hσ).2
        funext k
        have hk := congrFun h0 k
        cases h : π.bitsEquiv y (σ j) k <;> simp_all [boolToZMod2]
      exact exists_glMat_mulVec hc _ _ hxnz hynz
    · have hσ : σ j ∉ Sy := fun hs => hj ((hmem_iff j).mpr hs)
      have hx0 : π.bitsEquiv x j = fun _ => false := by
        by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hy0 : π.bitsEquiv y (σ j) = fun _ => false := by
        by_contra hne; exact hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      refine ⟨GLMat.one c, ?_⟩
      have hu0 : (fun k : Fin c => boolToZMod2 (π.bitsEquiv x j k)) = 0 := by
        funext k; simp [hx0, boolToZMod2]
      have hv0 : (fun k : Fin c => boolToZMod2 (π.bitsEquiv y (σ j) k)) = 0 := by
        funext k; simp [hy0, boolToZMod2]
      rw [hu0, hv0]
      exact Matrix.mulVec_zero _
  let g : BlockSymElem m c := ⟨σ, fun j => Classical.choose (hM j)⟩
  refine ⟨g, ?_⟩
  apply π.bitsEquiv.injective
  funext j' k
  have hact := blockAction_bitsEquiv π g x (σ.symm j') k
  have hspec := congrFun (Classical.choose_spec (hM (σ.symm j'))) k
  have hperm : g.perm (σ.symm j') = j' := Equiv.apply_symm_apply σ j'
  change boolToZMod2 (π.bitsEquiv (blockAction π g x) (g.perm (σ.symm j')) k) = _ at hact
  rw [hperm] at hact
  change (Classical.choose (hM (σ.symm j'))).val.mulVec
    (fun k' => boolToZMod2 (π.bitsEquiv x (σ.symm j') k')) k =
    boolToZMod2 (π.bitsEquiv y (σ (σ.symm j')) k) at hspec
  have hrhs : boolToZMod2 (π.bitsEquiv y (σ (σ.symm j')) k) = boolToZMod2 (π.bitsEquiv y j' k) := by
    rw [Equiv.apply_symm_apply σ j']
  have hbz : boolToZMod2 (π.bitsEquiv (blockAction π g x) j' k) =
      boolToZMod2 (π.bitsEquiv y j' k) := hact.trans (hspec.trans hrhs)
  have hz := congrArg zmod2ToBool hbz
  rwa [zmod2ToBool_boolToZMod2, zmod2ToBool_boolToZMod2] at hz

-- Character `chi (vecSupp z) x` equals `boolSign (zmod2ToBool (dotProduct z x))`.
private theorem chi_vecSupp_eq_boolSign_dot {n : Nat} (z x : Fin n → Bool) :
    chi (vecSupp z) x =
      boolSign (zmod2ToBool (dotProduct (fun i => boolToZMod2 (z i)) (fun i => boolToZMod2 (x i)))) := by
  have hprod_to_sum : ∀ (S : Finset (Fin n)) (u : Fin n → Bool),
      (∏ i ∈ S, boolSign (u i)) =
        boolSign (zmod2ToBool (∑ i ∈ S, boolToZMod2 (u i))) := by
    intro S u
    classical
    induction S using Finset.induction_on with
    | empty => simp [boolSign, zmod2ToBool]
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
        generalize (∑ i ∈ s, boolToZMod2 (u i)) = acc
        rcases zmod2_eq_zero_or_one acc with rfl | rfl <;>
          cases u a <;> simp [boolSign, zmod2ToBool, boolToZMod2]
  unfold chi vecSupp
  rw [hprod_to_sum]
  congr 2
  rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => z i = true)
    (fun i => boolToZMod2 (z i) * boolToZMod2 (x i))]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬ z i = true),
      boolToZMod2 (z i) * boolToZMod2 (x i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hzf : z i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
    simp [hzf, boolToZMod2]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hzt : z i = true := (Finset.mem_filter.mp hi).2
  simp [hzt, boolToZMod2]

/-- **Appendix A (iii):** `bias(μ_T) = bias(μ)` for every `T = blockPermMat π g`. -/
theorem bias_mapDist_blockAction_le {m c : Nat} (π : RegPartition m c) (g : BlockSymElem m c)
    (μ : QDist (Fin (m * c) → Bool)) :
    bias (mapDist (blockAction π g) μ) ≤ bias μ := by
  rw [bias_le_iff_isEpsBiased _ (bias_nonneg μ)]
  intro S hS
  let z := (vecSuppEquiv (m * c)).symm S
  have hzSupp : vecSupp z = S := (vecSuppEquiv (m * c)).apply_symm_apply S
  have hzne : z ≠ fun _ => false := fun h0 => hS (by rw [← hzSupp, (vecSupp_eq_empty_iff z).mpr h0])
  rw [← hzSupp, expect_mapDist]
  let T := blockPermMat π g
  let z' : Fin (m * c) → Bool := fun i => zmod2ToBool (T.transpose.mulVec (fun j => boolToZMod2 (z j)) i)
  have hchi : (fun x : Fin (m * c) → Bool => chi (vecSupp z) (blockAction π g x)) =
      chi (vecSupp z') := by
    funext x
    rw [chi_vecSupp_eq_boolSign_dot, chi_vecSupp_eq_boolSign_dot]
    congr 2
    have hvec : (fun i => boolToZMod2 (blockAction π g x i)) =
        T.mulVec (fun k => boolToZMod2 (x k)) := by
      funext i; dsimp [blockAction]; rw [boolToZMod2_zmod2ToBool]
    have hzvec : (fun i => boolToZMod2 (z' i)) = T.transpose.mulVec (fun j => boolToZMod2 (z j)) := by
      funext i; dsimp [z']; rw [boolToZMod2_zmod2ToBool]
    have hdot : dotProduct (fun i => boolToZMod2 (z i))
        (T.mulVec (fun k => boolToZMod2 (x k))) =
        dotProduct (T.transpose.mulVec (fun j => boolToZMod2 (z j)))
          (fun i => boolToZMod2 (x i)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hvec, hzvec, hdot]
  rw [hchi]
  have hz'ne : z' ≠ fun _ => false := by
    intro h0
    have hmul : T.transpose.mulVec (fun j => boolToZMod2 (z j)) = 0 := by
      funext i; have hi := congrFun h0 i; dsimp [z'] at hi
      rw [← boolToZMod2_zmod2ToBool (T.transpose.mulVec (fun j => boolToZMod2 (z j)) i), hi]
      rfl
    have hinvT : (blockPermMat π g.inv).transpose * T.transpose = 1 := by
      rw [← Matrix.transpose_mul, blockPermMat_mul_inv]
      simp [T]
    have hz0 : (fun j => boolToZMod2 (z j)) = 0 := by
      calc (fun j => boolToZMod2 (z j))
          = (1 : Matrix (Fin (m * c)) (Fin (m * c)) (ZMod 2)).mulVec (fun j => boolToZMod2 (z j)) :=
            (Matrix.one_mulVec _).symm
        _ = ((blockPermMat π g.inv).transpose * T.transpose).mulVec (fun j => boolToZMod2 (z j)) := by
            rw [hinvT]
        _ = (blockPermMat π g.inv).transpose.mulVec (T.transpose.mulVec (fun j => boolToZMod2 (z j))) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    apply hzne; funext i
    have hi := congrFun hz0 i
    cases h : z i <;> simp_all [boolToZMod2]
  have hSne : vecSupp z' ≠ ∅ := fun h0 => hz'ne ((vecSupp_eq_empty_iff z').mp h0)
  exact isEpsBiased_bias μ (vecSupp z') hSne

private theorem mapDist_equiv_apply {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (μ : QDist α) (b : β) :
    (mapDist e μ).p b = μ.p (e.symm b) := by
  unfold mapDist
  dsimp only
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ hne
    have hne' : e a ≠ b := fun h => hne (by rw [← h, e.symm_apply_apply])
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem expect_mixDist {α β : Type} [Fintype α] [Fintype β]
    (ν : QDist α) (f : α → QDist β) (g : β → ℚ) :
    expect (mixDist ν f) g = ∑ a : α, ν.p a * expect (f a) g := by
  unfold expect mixDist
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- Averaged `π`-symmetrization `μ^* := 𝔼_{T ∈ G}[μ_T]` (`Appendix A`, `Lemma 3.1`). -/
noncomputable def symmetrizeDist {m c : Nat} (π : RegPartition m c)
    (μ : QDist (Fin (m * c) → Bool)) : QDist (Fin (m * c) → Bool) :=
  mixDist (unifDist (BlockSymElem m c)) (fun g => mapDist (blockAction π g) μ)

/-- **`BN13` Appendix A `Lemma 3.1` (`GL_n(𝔽₂)` Symmetrization):**
For `0 < c`, if `μ(F_π = 1) = 0`, then `μ^* = symmetrizeDist π μ` satisfies:
1. `IsPiSymmetric π μ^*`,
2. `probEvent μ^* F_π = 0`, and
3. `bias μ^* ≤ bias μ`. -/
theorem bn13_lemma3_1_symmetrization {m c : Nat} (hc : 0 < c) (π : RegPartition m c)
    {μ : QDist (Fin (m * c) → Bool)} (hnonhit : probEvent μ π.toROCNF.eval = 0) :
    let μstar := symmetrizeDist π μ
    IsPiSymmetric π μstar ∧ probEvent μstar π.toROCNF.eval = 0 ∧ bias μstar ≤ bias μ := by
  intro μstar
  have hSym : IsPiSymmetric π μstar := by
    intro x y hxy
    obtain ⟨g₀, hg₀⟩ := blockAction_transitive hc π hxy
    let shiftG : BlockSymElem m c ≃ BlockSymElem m c :=
      { toFun := fun g => g₀.mul g
        invFun := fun g => g₀.inv.mul g
        left_inv := fun g => by
          dsimp only
          rw [← BlockSymElem.mul_assoc, BlockSymElem.inv_mul_self, BlockSymElem.one_mul]
        right_inv := fun g => by
          dsimp only
          rw [← BlockSymElem.mul_assoc, BlockSymElem.mul_inv_self, BlockSymElem.one_mul] }
    unfold μstar symmetrizeDist mixDist unifDist
    dsimp only
    conv_rhs =>
      rw [← Fintype.sum_equiv shiftG
        (fun g => ((Fintype.card (BlockSymElem m c) : ℚ)⁻¹) *
          (mapDist (blockAction π (g₀.mul g)) μ).p y)
        (fun g => ((Fintype.card (BlockSymElem m c) : ℚ)⁻¹) *
          (mapDist (blockAction π g) μ).p y)
        (fun g => rfl)]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    rw [mapDist_equiv_apply, mapDist_equiv_apply]
    have hsymm : (blockAction π (g₀.mul g)).symm y = (blockAction π g).symm x := by
      apply (blockAction π (g₀.mul g)).injective
      rw [Equiv.apply_symm_apply, blockAction_mul, Equiv.apply_symm_apply, hg₀]
    rw [hsymm]
  have hZero : probEvent μstar π.toROCNF.eval = 0 := by
    have hprob_eq_exp : ∀ P : QDist (Fin (m * c) → Bool),
        probEvent P π.toROCNF.eval =
          expect P (fun x => if π.toROCNF.eval x = true then (1 : ℚ) else 0) := by
      intro P; unfold probEvent expect; dsimp only
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hprob_eq_exp μstar]
    unfold μstar symmetrizeDist
    rw [expect_mixDist]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [← hprob_eq_exp (mapDist (blockAction π g) μ)]
    have hprob : probEvent (mapDist (blockAction π g) μ) π.toROCNF.eval =
        probEvent μ π.toROCNF.eval := by
      rw [hprob_eq_exp, hprob_eq_exp, expect_mapDist]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      have hiff : π.toROCNF.eval (blockAction π g x) = true ↔ π.toROCNF.eval x = true := by
        rw [π.toROCNF_eval_iff_piWeight, π.toROCNF_eval_iff_piWeight, piWeight_blockAction]
      by_cases hx : π.toROCNF.eval x = true
      · have hx' : π.toROCNF.eval (blockAction π g x) = true := hiff.mpr hx
        simp [hx, hx']
      · have hx' : π.toROCNF.eval (blockAction π g x) ≠ true := fun h => hx (hiff.mp h)
        simp [hx, hx']
    rw [hprob, hnonhit, mul_zero]
  have hBias : bias μstar ≤ bias μ := by
    rw [bias_le_iff_isEpsBiased _ (bias_nonneg μ)]
    intro S hS
    unfold μstar symmetrizeDist
    rw [expect_mixDist]
    calc |∑ g : BlockSymElem m c, (unifDist (BlockSymElem m c)).p g *
            expect (mapDist (blockAction π g) μ) (chi S)|
        ≤ ∑ g : BlockSymElem m c, |(unifDist (BlockSymElem m c)).p g *
            expect (mapDist (blockAction π g) μ) (chi S)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ g : BlockSymElem m c, (unifDist (BlockSymElem m c)).p g * bias μ := by
          refine Finset.sum_le_sum fun g _ => ?_
          rw [abs_mul, abs_of_nonneg ((unifDist (BlockSymElem m c)).nonneg g)]
          refine mul_le_mul_of_nonneg_left ?_ ((unifDist (BlockSymElem m c)).nonneg g)
          exact (bias_le_iff_isEpsBiased _ (bias_nonneg μ)).mp (bias_mapDist_blockAction_le π g μ) S hS
      _ = bias μ := by
          rw [← Finset.sum_mul, (unifDist (BlockSymElem m c)).sum_one, one_mul]
  exact ⟨hSym, hZero, hBias⟩

end BiasAndSymmetrization

/-! ## Section 3: Krawtchouk Polynomials, Basis Span, & Decay Reduction (`BN13` §§4–5) -/

section KrawtchoukAndReduction

/-- Character sum `S_t(w) = ∑_{a=0}^w (-1)^a C(t, a) C(m - t, w - a) (2^c - 1)^{w - a}` (`Eq (9)`). -/
def krawtchoukSum (m c t w : Nat) : ℚ :=
  ∑ a ∈ Finset.range (w + 1),
    ((-1 : ℚ) ^ a) *
      ((Nat.choose t a * Nat.choose (m - t) (w - a) * (2 ^ c - 1) ^ (w - a) : Nat) : ℚ)

/-- Normalized Krawtchouk value `K_t^{(m,c)}(w) := S_t(w) / (C(m, w) (2^c - 1)^w)` (`Def 4.2`). -/
def krawtchouk (m c t w : Nat) : ℚ :=
  krawtchoukSum m c t w / ((Nat.choose m w * (2 ^ c - 1) ^ w : Nat) : ℚ)

-- Canonical weight-`w` vector `0^{mc}` flipped to `1` at bit `0` of the first `w` clauses (`0 < c`).
private noncomputable def canonWeightVec {m c : Nat} (π : RegPartition m c)
    (w : Nat) : Fin (m * c) → Bool :=
  fun i =>
    let p := π.blockEquiv.symm i
    decide (p.1.1 < w ∧ p.2.1 = 0)

private theorem piWeight_canonWeightVec {m c : Nat} (hc : 0 < c) (π : RegPartition m c)
    {w : Nat} (hw : w ≤ m) :
    piWeight π (canonWeightVec π w) = w := by
  rw [piWeight_bitsEquiv]
  have hfilt : Finset.univ.filter
      (fun j : Fin m => π.bitsEquiv (canonWeightVec π w) j ≠ fun _ => false) =
      Finset.univ.filter (fun j : Fin m => j.1 < w) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    constructor
    · intro hne
      by_contra hlt
      apply hne
      funext k
      simp [RegPartition.bitsEquiv, canonWeightVec, hlt]
    · intro hlt h0
      have hk := congrFun h0 ⟨0, hc⟩
      simp [RegPartition.bitsEquiv, canonWeightVec, hlt] at hk
  rw [hfilt]
  conv_rhs => rw [← Finset.card_fin w]
  refine Finset.card_bij
    (fun (j : Fin m) hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin w)) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin w → Nat) h)
  · intro k _
    refine ⟨⟨k.1, Nat.lt_of_lt_of_le k.isLt hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, ?_⟩
    exact Fin.ext rfl

-- Factor `chi (vecSupp z) x` across blocks `π.bitsEquiv`.
private theorem chi_vecSupp_eq_prod_blocks {m c : Nat} (π : RegPartition m c)
    (z x : Fin (m * c) → Bool) :
    chi (vecSupp z) x =
      ∏ j : Fin m, ∏ k : Fin c,
        if π.bitsEquiv z j k = true then boolSign (π.bitsEquiv x j k) else 1 := by
  unfold chi
  have h1 : (∏ i ∈ vecSupp z, boolSign (x i)) =
      ∏ i : Fin (m * c), if z i = true then boolSign (x i) else 1 := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => z i = true)
      (fun i => if z i = true then boolSign (x i) else 1)]
    have hnot : (∏ i ∈ Finset.univ.filter (fun i => ¬ z i = true),
        if z i = true then boolSign (x i) else 1) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hnf : z i ≠ true := (Finset.mem_filter.mp hi).2
        simp [hnf]
    rw [hnot, mul_one]
    change (∏ i ∈ vecSupp z, boolSign (x i)) =
      ∏ i ∈ vecSupp z, if z i = true then boolSign (x i) else 1
    exact Finset.prod_congr rfl fun i hi => by
      have hz : z i = true := (Finset.mem_filter.mp hi).2
      simp [hz]
  rw [h1]
  have h2 := Fintype.prod_equiv π.blockEquiv
    (fun q => if z (π.blockEquiv q) = true then boolSign (x (π.blockEquiv q)) else 1)
    (fun i => if z i = true then boolSign (x i) else 1) (fun _ => rfl)
  rw [← h2, Fintype.prod_prod_type]
  rfl

-- Local block character sum over all `u : Fin c → Bool` vanishes iff `zBlock ≠ 0`.
private theorem sum_block_chi_univ {c : Nat} (zb : Fin c → Bool) :
    (∑ u : Fin c → Bool, ∏ k : Fin c, if zb k = true then boolSign (u k) else 1) =
      if zb = fun _ => false then (2 : ℚ) ^ c else 0 := by
  have hprod := Fintype.prod_sum
    (fun (k : Fin c) (b : Bool) => if zb k = true then boolSign b else 1)
  have hsum_pi :
      (∑ u : Fin c → Bool, ∏ k : Fin c, if zb k = true then boolSign (u k) else 1) =
      ∏ k : Fin c, ∑ b : Bool, (if zb k = true then boolSign b else 1) := hprod.symm
  rw [hsum_pi]
  by_cases hz : zb = fun _ => false
  · simp only [hz, ↓reduceIte]
    have h2 : (∑ _b : Bool, (1 : ℚ)) = 2 := by norm_num
    simp [h2]
  · simp only [hz, ↓reduceIte]
    have hex : ∃ k : Fin c, zb k = true := by
      by_contra h
      push Not at h
      exact hz (funext fun k => Bool.eq_false_iff.mpr (h k))
    obtain ⟨k₀, hk₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    simp [hk₀, boolSign]

-- Local block character sum over nonzero `u : Fin c → Bool`.
private theorem sum_block_chi_nonzero {c : Nat} (zb : Fin c → Bool) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin c → Bool => u ≠ fun _ => false),
      ∏ k : Fin c, if zb k = true then boolSign (u k) else 1) =
      if zb = fun _ => false then ((2 ^ c - 1 : Nat) : ℚ) else -1 := by
  have huniv :
      (∑ u : Fin c → Bool, ∏ k : Fin c, if zb k = true then boolSign (u k) else 1) =
      (∏ k : Fin c, if zb k = true then boolSign false else 1) +
        (∑ u ∈ Finset.univ.filter (fun u : Fin c → Bool => u ≠ fun _ => false),
          ∏ k : Fin c, if zb k = true then boolSign (u k) else 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin c => false))]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp [Finset.mem_erase, ne_comm]
  have hzeroTerm : (∏ k : Fin c, if zb k = true then boolSign false else (1 : ℚ)) = 1 :=
    Finset.prod_eq_one fun k _ => by split_ifs <;> simp [boolSign]
  rw [hzeroTerm, sum_block_chi_univ] at huniv
  by_cases hz : zb = fun _ => false
  · simp only [hz, ↓reduceIte] at huniv ⊢
    have hpow : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
    have hcast : ((2 ^ c - 1 : Nat) : ℚ) = (2 : ℚ) ^ c - 1 := by
      rw [Nat.cast_sub hpow]; push_cast; rfl
    linarith
  · simp only [hz, ↓reduceIte] at huniv ⊢
    linarith

/-- **`BN13` Lemma 4.1 (`Krawtchouk Character Sum`):**
For any `z : Fin (m * c) → Bool` of `π`-weight `t = W_π(z)` and any `w`, the character sum
`S_z(w) = ∑_{x : W_π(x) = w} χ_z(x)` depends only on `t` and equals `krawtchoukSum m c t w`. -/
theorem bn13_lemma4_1 {m c : Nat} (π : RegPartition m c) (z : Fin (m * c) → Bool) (w : Nat) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeight π x = w),
      chi (vecSupp z) x) =
      krawtchoukSum m c (piWeight π z) w := by
  classical
  let zb := π.bitsEquiv z
  let Az := Finset.univ.filter (fun j : Fin m => zb j ≠ fun _ => false)
  have ht : piWeight π z = Az.card := by simpa [zb, Az] using piWeight_bitsEquiv π z
  have hbij1 :
      (∑ x ∈ Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeight π x = w),
        chi (vecSupp z) x) =
      ∑ xs ∈ Finset.univ.filter (fun xs : Fin m → Fin c → Bool =>
          (Finset.univ.filter (fun j : Fin m => xs j ≠ fun _ => false)).card = w),
        ∏ j : Fin m, ∏ k : Fin c, if zb j k = true then boolSign (xs j k) else 1 := by
    refine Finset.sum_bij (fun x _ => π.bitsEquiv x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [← piWeight_bitsEquiv π x]; exact hx.2⟩
    · intro x₁ _ x₂ _ h; exact π.bitsEquiv.injective h
    · intro xs hxs
      rw [Finset.mem_filter] at hxs
      refine ⟨π.bitsEquiv.symm xs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        π.bitsEquiv.apply_symm_apply xs⟩
      rw [piWeight_bitsEquiv, π.bitsEquiv.apply_symm_apply]; exact hxs.2
    · intro x _
      rw [chi_vecSupp_eq_prod_blocks π z x]
  rw [hbij1]
  let fib (S : Finset (Fin m)) : Finset (Fin m → Fin c → Bool) :=
    Finset.univ.filter (fun xs : Fin m → Fin c → Bool =>
      Finset.univ.filter (fun j : Fin m => xs j ≠ fun _ => false) = S)
  have hpart :
      Finset.univ.filter (fun xs : Fin m → Fin c → Bool =>
        (Finset.univ.filter (fun j : Fin m => xs j ≠ fun _ => false)).card = w) =
      (Finset.univ.powersetCard w).biUnion fib := by
    ext xs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, fib]
    exact ⟨fun hcard => ⟨_, hcard, rfl⟩, fun ⟨_, hcard, hEq⟩ => hEq ▸ hcard⟩
  rw [hpart, Finset.sum_biUnion]
  swap
  · intro S₁ _ S₂ _ hne
    change Disjoint (fib S₁) (fib S₂)
    rw [Finset.disjoint_left]
    intro xs h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hfib_sum : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
      (∑ xs ∈ fib S, ∏ j : Fin m, ∏ k : Fin c,
        if zb j k = true then boolSign (xs j k) else 1) =
      ((-1 : ℚ) ^ (Az ∩ S).card) * (((2 ^ c - 1 : Nat) : ℚ) ^ (w - (Az ∩ S).card)) := by
    intro S hS
    have hSw : S.card = w := (Finset.mem_powersetCard.mp hS).2
    let nzType := {u : Fin c → Bool // u ≠ fun _ => false}
    let eFib : {xs : Fin m → Fin c → Bool // xs ∈ fib S} ≃ (S → nzType) :=
      { toFun := fun ⟨xs, hxs⟩ j =>
          ⟨xs j.1, by
            have hf : Finset.univ.filter (fun j' : Fin m => xs j' ≠ fun _ => false) = S :=
              (Finset.mem_filter.mp hxs).2
            have hm : j.1 ∈ Finset.univ.filter (fun j' : Fin m => xs j' ≠ fun _ => false) := by
              rw [hf]; exact j.2
            exact (Finset.mem_filter.mp hm).2⟩
        invFun := fun g =>
          ⟨fun j => if h : j ∈ S then (g ⟨j, h⟩).1 else fun _ => false, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h : j ∈ S
            · simp [h, (g ⟨j, h⟩).2]
            · simp [h]⟩
        left_inv := fun ⟨xs, hxs⟩ => by
          apply Subtype.ext; funext j
          have hf : Finset.univ.filter (fun j' : Fin m => xs j' ≠ fun _ => false) = S :=
            (Finset.mem_filter.mp hxs).2
          by_cases h : j ∈ S
          · simp [h]
          · have hnot : j ∉ Finset.univ.filter (fun j' : Fin m => xs j' ≠ fun _ => false) := by
              rw [hf]; exact h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            simp [h, hnot]
        right_inv := fun g => by funext j; apply Subtype.ext; simp [j.2] }
    have hsum_e :
        (∑ xs ∈ fib S, ∏ j : Fin m, ∏ k : Fin c,
          if zb j k = true then boolSign (xs j k) else 1) =
        ∑ g : (S → nzType), ∏ j : S, ∏ k : Fin c,
          if zb j.1 k = true then boolSign ((g j).1 k) else 1 := by
      rw [← Finset.sum_coe_sort (fib S)]
      refine Fintype.sum_equiv eFib _ _ fun ⟨xs, hxs⟩ => ?_
      have hf : Finset.univ.filter (fun j' : Fin m => xs j' ≠ fun _ => false) = S :=
        (Finset.mem_filter.mp hxs).2
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => j ∈ S)]
      have hout : (∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j ∈ S), ∏ k : Fin c,
          if zb j k = true then boolSign (xs j k) else 1) = 1 := by
        refine Finset.prod_eq_one fun j hj => Finset.prod_eq_one fun k _ => ?_
        have hnot : j ∉ Finset.univ.filter (fun j' : Fin m => xs j' ≠ fun _ => false) := by
          rw [hf]; exact (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        simp [hnot, boolSign]
      rw [hout, mul_one]
      have hSfilt : Finset.univ.filter (fun j : Fin m => j ∈ S) = S := by ext j; simp
      rw [hSfilt, ← Finset.prod_coe_sort S]
      rfl
    rw [hsum_e]
    have hswap := (Fintype.prod_sum (fun (j : S) (u : nzType) =>
      ∏ k : Fin c, if zb j.1 k = true then boolSign (u.1 k) else 1)).symm
    rw [show (∑ g : (S → nzType), ∏ j : S, ∏ k : Fin c,
        if zb j.1 k = true then boolSign ((g j).1 k) else 1) =
        ∏ j : S, ∑ u : nzType, ∏ k : Fin c,
          if zb j.1 k = true then boolSign (u.1 k) else 1 from hswap]
    have hfac : ∀ j : S,
        (∑ u : nzType, ∏ k : Fin c, if zb j.1 k = true then boolSign (u.1 k) else 1) =
        if j.1 ∈ Az then -1 else ((2 ^ c - 1 : Nat) : ℚ) := by
      intro j
      have hnz : (∑ u : nzType, ∏ k : Fin c, if zb j.1 k = true then boolSign (u.1 k) else 1) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin c → Bool => u ≠ fun _ => false),
            ∏ k : Fin c, if zb j.1 k = true then boolSign (u k) else 1 := by
        refine Finset.sum_bij (fun u _ => u.1)
          (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hnz, sum_block_chi_nonzero (zb j.1)]
      by_cases hjAz : j.1 ∈ Az
      · have hne : zb j.1 ≠ fun _ => false := (Finset.mem_filter.mp hjAz).2
        simp [hjAz, hne]
      · have heq : zb j.1 = fun _ => false := by
          by_contra hne
          exact hjAz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [hjAz, heq]
    rw [Finset.prod_congr rfl fun j _ => hfac j]
    have hcoe : (∏ j : ↥S, if j.1 ∈ Az then (-1 : ℚ) else ((2 ^ c - 1 : Nat) : ℚ)) =
        ∏ j ∈ S, if j ∈ Az then (-1 : ℚ) else ((2 ^ c - 1 : Nat) : ℚ) :=
      Finset.prod_coe_sort S (fun j => if j ∈ Az then (-1 : ℚ) else ((2 ^ c - 1 : Nat) : ℚ))
    rw [hcoe]
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => j ∈ Az)]
    have hA : S.filter (fun j => j ∈ Az) = Az ∩ S := by ext j; simp [and_comm]
    have hB : S.filter (fun j => ¬ j ∈ Az) = S \ Az := by ext j; simp [Finset.mem_sdiff]
    have hp1 : (∏ j ∈ S.filter (fun j => j ∈ Az),
        if j ∈ Az then (-1 : ℚ) else ((2 ^ c - 1 : Nat) : ℚ)) =
        (-1 : ℚ) ^ (Az ∩ S).card := by
      have hc1 : (∏ j ∈ S.filter (fun j => j ∈ Az),
          if j ∈ Az then (-1 : ℚ) else ((2 ^ c - 1 : Nat) : ℚ)) =
          ∏ _j ∈ S.filter (fun j => j ∈ Az), (-1 : ℚ) :=
        Finset.prod_congr rfl fun j hj => by
          have hmem : j ∈ Az := (Finset.mem_filter.mp hj).2
          simp [hmem]
      rw [hc1, Finset.prod_const, hA]
    have hp2 : (∏ j ∈ S.filter (fun j => ¬ j ∈ Az),
        if j ∈ Az then (-1 : ℚ) else ((2 ^ c - 1 : Nat) : ℚ)) =
        ((2 ^ c - 1 : Nat) : ℚ) ^ (w - (Az ∩ S).card) := by
      have hc2 : (∏ j ∈ S.filter (fun j => ¬ j ∈ Az),
          if j ∈ Az then (-1 : ℚ) else ((2 ^ c - 1 : Nat) : ℚ)) =
          ∏ _j ∈ S.filter (fun j => ¬ j ∈ Az), ((2 ^ c - 1 : Nat) : ℚ) :=
        Finset.prod_congr rfl fun j hj => by
          have hnmem : j ∉ Az := (Finset.mem_filter.mp hj).2
          simp [hnmem]
      have hcardB : (S \ Az).card = w - (Az ∩ S).card := by
        have hsum := Finset.card_sdiff_add_card_inter S Az
        rw [hSw, Finset.inter_comm] at hsum
        omega
      rw [hc2, Finset.prod_const, hB, hcardB]
    rw [hp1, hp2]
  rw [Finset.sum_congr rfl hfib_sum]
  have hfib_a := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin m)).powersetCard w)
    (t := Finset.range (w + 1)) (g := fun S => (Az ∩ S).card)
    (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_card Finset.inter_subset_right).trans_eq
        (Finset.mem_powersetCard.mp hS).2)))
    (fun S => ((-1 : ℚ) ^ (Az ∩ S).card) * (((2 ^ c - 1 : Nat) : ℚ) ^ (w - (Az ∩ S).card)))
  rw [← hfib_a]
  unfold krawtchoukSum
  refine Finset.sum_congr rfl fun a ha => ?_
  have haw : a ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hcon : ∀ S ∈ (Finset.univ.powersetCard w).filter (fun S => (Az ∩ S).card = a),
      ((-1 : ℚ) ^ (Az ∩ S).card) * (((2 ^ c - 1 : Nat) : ℚ) ^ (w - (Az ∩ S).card)) =
      ((-1 : ℚ) ^ a) * (((2 ^ c - 1 : Nat) : ℚ) ^ (w - a)) := fun S hS => by
    rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
  let P_a := (Finset.univ : Finset (Fin m)).powersetCard w |>.filter (fun S => (Az ∩ S).card = a)
  have hP_card : P_a.card = Nat.choose Az.card a * Nat.choose (m - Az.card) (w - a) := by
    let target := Az.powersetCard a ×ˢ (Azᶜ).powersetCard (w - a)
    have hbij2 : P_a.card = target.card := by
      refine Finset.card_bij (fun S _ => (Az ∩ S, S \ Az)) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSw', hSa⟩ := Finset.mem_filter.mp hS
        have hSw : S.card = w := (Finset.mem_powersetCard.mp hSw').2
        have hcardB : (S \ Az).card = w - a := by
          have hsum := Finset.card_sdiff_add_card_inter S Az
          rw [hSw, Finset.inter_comm, hSa] at hsum
          omega
        exact Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hSa⟩,
           Finset.mem_powersetCard.mpr ⟨fun j hj =>
            Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2, hcardB⟩⟩
      · intro S₁ _ S₂ _ hEq
        have hA : Az ∩ S₁ = Az ∩ S₂ := congrArg Prod.fst hEq
        have hB : S₁ \ Az = S₂ \ Az := congrArg Prod.snd hEq
        calc S₁ = (Az ∩ S₁) ∪ (S₁ \ Az) := by ext j; by_cases hj : j ∈ Az <;> simp [hj]
          _ = (Az ∩ S₂) ∪ (S₂ \ Az) := by rw [hA, hB]
          _ = S₂ := by ext j; by_cases hj : j ∈ Az <;> simp [hj]
      · intro ⟨A, B⟩ hAB
        obtain ⟨hA', hB'⟩ := Finset.mem_product.mp hAB
        obtain ⟨hASub, hACard⟩ := Finset.mem_powersetCard.mp hA'
        obtain ⟨hBSub, hBCard⟩ := Finset.mem_powersetCard.mp hB'
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun j hjA hjB =>
          (Finset.mem_compl.mp (hBSub hjB)) (hASub hjA)
        have hcardU : (A ∪ B).card = w := by
          rw [Finset.card_union_of_disjoint hdisj, hACard, hBCard]; omega
        have hinter : Az ∩ (A ∪ B) = A := by
          ext j; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hjAz, hjA | hjB⟩
            · exact hjA
            · exact absurd hjAz (Finset.mem_compl.mp (hBSub hjB))
          · exact fun hjA => ⟨hASub hjA, Or.inl hjA⟩
        have hsdiff : (A ∪ B) \ Az = B := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hjA | hjB, hjAz⟩
            · exact absurd (hASub hjA) hjAz
            · exact hjB
          · exact fun hjB => ⟨Or.inr hjB, Finset.mem_compl.mp (hBSub hjB)⟩
        refine ⟨A ∪ B, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardU⟩, by rw [hinter, hACard]⟩,
          Prod.ext hinter hsdiff⟩
    rw [hbij2]
    change (Az.powersetCard a ×ˢ (Azᶜ).powersetCard (w - a)).card = _
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_compl, Fintype.card_fin]
  change (P_a.card : ℚ) * ((-1 : ℚ) ^ a * ((2 ^ c - 1 : Nat) : ℚ) ^ (w - a)) = _
  rw [hP_card, ← ht]
  push_cast
  ring

/-- **`BN13` Corollary 4.3 (`π`-Symmetric Bias via Krawtchouk Polynomials):**
If `1 ≤ c` and `μ` is `π`-symmetric, then for any `z : Fin (m * c) → Bool`, `biasAt μ z`
depends only on `t = W_π(z)` and equals `𝔼_{w ∼ μ̄}[K_t^{(m,c)}(w)]`. -/
theorem bn13_cor4_3 {m c : Nat} (hc : 1 ≤ c) (π : RegPartition m c)
    {μ : QDist (Fin (m * c) → Bool)} (hSym : IsPiSymmetric π μ) (z : Fin (m * c) → Bool) :
    biasAt μ z =
      expect (inducedWeightDist π μ) (fun w => krawtchouk m c (piWeight π z) w.1) := by
  have h2c : 1 ≤ 2 ^ c - 1 := by
    have : 2 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    omega
  unfold biasAt expect
  rw [← Finset.sum_fiberwise_of_maps_to (g := piWeightFin π)
    (s := (Finset.univ : Finset (Fin (m * c) → Bool)))
    (t := (Finset.univ : Finset (Fin (m + 1)))) (fun _ _ => Finset.mem_univ _)
    (fun x => μ.p x * chi (vecSupp z) x)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hfib : Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeightFin π x = w) =
      Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeight π x = w.1) := by
    ext x; simp [piWeightFin, Fin.ext_iff]
  rw [hfib]
  have hpos : 0 < Nat.choose m w.1 * (2 ^ c - 1) ^ w.1 :=
    Nat.mul_pos (Nat.choose_pos (Nat.le_of_lt_succ w.isLt)) (Nat.pow_pos h2c)
  have hex : ∃ x : Fin (m * c) → Bool, piWeight π x = w.1 := by
    have hcpos : 0 < (Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeight π x = w.1)).card := by
      rw [card_piWeight_eq]; exact hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcpos
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  obtain ⟨x₀, hx₀⟩ := hex
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeight π x = w.1),
      μ.p x * chi (vecSupp z) x = μ.p x₀ * chi (vecSupp z) x := fun x hx => by
    rw [hSym x x₀ ((Finset.mem_filter.mp hx).2.trans hx₀.symm)]
  rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, bn13_lemma4_1 π z w.1]
  have hind := inducedWeightDist_apply_of_isPiSymmetric π hSym hx₀
  have hne : ((Nat.choose m w.1 * (2 ^ c - 1) ^ w.1 : Nat) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [hind]
  unfold krawtchouk
  field_simp [hne]

/-- **Uniform Orthogonality `(11)`:** for `1 ≤ c` and `1 ≤ t ≤ m`,
`𝔼_{w ∼ bin_{m,c}}[K_t^{(m,c)}(w)] = 0`. -/
theorem expect_binDist_krawtchouk_eq_zero {m c t : Nat} (hc : 1 ≤ c) (ht1 : 1 ≤ t) (htm : t ≤ m) :
    expect (binDist m c) (fun w => krawtchouk m c t w.1) = 0 := by
  let π := canonPartition m c
  let z := canonWeightVec π t
  have hw : piWeight π z = t := piWeight_canonWeightVec hc π htm
  have hSym : IsPiSymmetric π (unifDist (Fin (m * c) → Bool)) := fun _ _ _ => rfl
  have hcor := bn13_cor4_3 hc π hSym z
  rw [inducedWeightDist_unif, hw] at hcor
  rw [← hcor]
  have hzne : vecSupp z ≠ ∅ := fun h0 => by
    have h0' : z = fun _ => false := (vecSupp_eq_empty_iff z).mp h0
    have hw0 : piWeight π z = 0 := by
      rw [h0', piWeight]
      simp
    omega
  unfold biasAt
  rw [expect_unif_chi]
  simp [hzne]

private theorem chi_vecSupp_comm {n : Nat} (z x : Fin n → Bool) :
    chi (vecSupp z) x = chi (vecSupp x) z := by
  rw [chi_vecSupp_eq_boolSign_dot, chi_vecSupp_eq_boolSign_dot, dotProduct_comm]

/-- **Krawtchouk Symmetry `(12)` (`§4.2`):**
`K_t^{(m,c)}(w) = K_w^{(m,c)}(t)` for `1 ≤ c` and `t, w ≤ m`. -/
theorem krawtchouk_symm {m c t w : Nat} (hc : 1 ≤ c) (ht : t ≤ m) (hw : w ≤ m) :
    krawtchouk m c t w = krawtchouk m c w t := by
  let π := canonPartition m c
  let S₁ := Finset.univ.filter (fun z : Fin (m * c) → Bool => piWeight π z = t)
  let S₂ := Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeight π x = w)
  have hL : (∑ z ∈ S₁, ∑ x ∈ S₂, chi (vecSupp z) x) =
      ((Nat.choose m t * (2 ^ c - 1) ^ t : Nat) : ℚ) * krawtchoukSum m c t w := by
    have hterm : ∀ z ∈ S₁, (∑ x ∈ S₂, chi (vecSupp z) x) = krawtchoukSum m c t w := fun z hz => by
      have hzw : piWeight π z = t := (Finset.mem_filter.mp hz).2
      simpa [S₂, hzw] using bn13_lemma4_1 π z w
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_piWeight_eq]
  have hR : (∑ x ∈ S₂, ∑ z ∈ S₁, chi (vecSupp x) z) =
      ((Nat.choose m w * (2 ^ c - 1) ^ w : Nat) : ℚ) * krawtchoukSum m c w t := by
    have hterm : ∀ x ∈ S₂, (∑ z ∈ S₁, chi (vecSupp x) z) = krawtchoukSum m c w t := fun x hx => by
      have hxw : piWeight π x = w := (Finset.mem_filter.mp hx).2
      simpa [S₁, hxw] using bn13_lemma4_1 π x t
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_piWeight_eq]
  have hswap : (∑ z ∈ S₁, ∑ x ∈ S₂, chi (vecSupp z) x) =
      ∑ x ∈ S₂, ∑ z ∈ S₁, chi (vecSupp x) z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => chi_vecSupp_comm z x
  have h2c : 1 ≤ 2 ^ c - 1 := by
    have : 2 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    omega
  have hpos₁ : 0 < Nat.choose m t * (2 ^ c - 1) ^ t := Nat.mul_pos (Nat.choose_pos ht) (Nat.pow_pos h2c)
  have hpos₂ : 0 < Nat.choose m w * (2 ^ c - 1) ^ w := Nat.mul_pos (Nat.choose_pos hw) (Nat.pow_pos h2c)
  have hne₁ : ((Nat.choose m t * (2 ^ c - 1) ^ t : Nat) : ℚ) ≠ 0 := by exact_mod_cast hpos₁.ne'
  have hne₂ : ((Nat.choose m w * (2 ^ c - 1) ^ w : Nat) : ℚ) ≠ 0 := by exact_mod_cast hpos₂.ne'
  have heq : ((Nat.choose m t * (2 ^ c - 1) ^ t : Nat) : ℚ) * krawtchoukSum m c t w =
      ((Nat.choose m w * (2 ^ c - 1) ^ w : Nat) : ℚ) * krawtchoukSum m c w t :=
    hL.symm.trans (hswap.trans hR)
  unfold krawtchouk
  field_simp [hne₁, hne₂]
  linarith

/-- Falling-binomial polynomial `k !⁻¹ • ∏_{i < k} (p - C i) ∈ ℚ[X]`. -/
noncomputable def binomPoly (k : Nat) (p : Polynomial ℚ) : Polynomial ℚ :=
  ((Nat.factorial k : ℚ)⁻¹) • ∏ i ∈ Finset.range k, (p - Polynomial.C (i : ℚ))

private theorem binomPoly_eval_nat (k n : Nat) (p : Polynomial ℚ) (x : ℚ)
    (hx : Polynomial.eval x p = (n : ℚ)) :
    Polynomial.eval x (binomPoly k p) = (Nat.choose n k : ℚ) := by
  unfold binomPoly
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, hx]
  have hprod : (∏ i ∈ Finset.range k, ((n : ℚ) - (i : ℚ))) = (Nat.descFactorial n k : ℚ) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
        by_cases hk : k ≤ n
        · have hsub : ((n - k : Nat) : ℚ) = (n : ℚ) - (k : ℚ) := by rw [Nat.cast_sub hk]
          rw [Nat.cast_mul, hsub, mul_comm]
        · have hlt : n < k := Nat.lt_of_not_ge hk
          have hdesc : Nat.descFactorial n k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
          simp [hdesc]
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hfac : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hfac]

private theorem binomPoly_natDegree_and_coeff (k : Nat) {p : Polynomial ℚ}
    (hp : p.natDegree ≤ 1) :
    (binomPoly k p).natDegree ≤ k ∧
      (binomPoly k p).coeff k = ((Nat.factorial k : ℚ)⁻¹) * (p.coeff 1) ^ k := by
  have hprod : ∀ m : Nat,
      (∏ i ∈ Finset.range m, (p - Polynomial.C (i : ℚ))).natDegree ≤ m ∧
      (∏ i ∈ Finset.range m, (p - Polynomial.C (i : ℚ))).coeff m = (p.coeff 1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.prod_range_succ]
        have hlin : (p - Polynomial.C (m : ℚ)).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le hp (by simp))
        have hdeg : ((∏ i ∈ Finset.range m, (p - Polynomial.C (i : ℚ))) *
            (p - Polynomial.C (m : ℚ))).natDegree ≤ m + 1 :=
          (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih.1 hlin)
        have hcoeff : ((∏ i ∈ Finset.range m, (p - Polynomial.C (i : ℚ))) *
            (p - Polynomial.C (m : ℚ))).coeff (m + 1) = (p.coeff 1) ^ (m + 1) := by
          rw [Polynomial.coeff_mul]
          have honly : ∀ q ∈ Finset.antidiagonal (m + 1), q ≠ (m, 1) →
              (∏ i ∈ Finset.range m, (p - Polynomial.C (i : ℚ))).coeff q.1 *
                (p - Polynomial.C (m : ℚ)).coeff q.2 = 0 := by
            rintro ⟨a, b⟩ hab hne
            have hsum : a + b = m + 1 := Finset.mem_antidiagonal.mp hab
            have hne' : a ≠ m ∨ b ≠ 1 := by
              by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
            by_cases ha : m < a
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 ha), zero_mul]
            · have ha' : a ≤ m := Nat.le_of_not_lt ha
              have hb : 1 < b := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hlin hb), mul_zero]
          rw [Finset.sum_eq_single (m, 1)]
          · have hp1 : (p - Polynomial.C (m : ℚ)).coeff 1 = p.coeff 1 := by
              simp [Polynomial.coeff_C]
            rw [ih.2, hp1, pow_succ]
          · exact honly
          · intro hmem
            have hm' : (m, 1) ∈ Finset.antidiagonal (m + 1) := Finset.mem_antidiagonal.mpr rfl
            exact absurd hm' hmem
        exact ⟨hdeg, hcoeff⟩
  unfold binomPoly
  obtain ⟨hd, hc⟩ := hprod k
  exact ⟨(Polynomial.natDegree_smul_le _ _).trans hd, by rw [Polynomial.coeff_smul, smul_eq_mul, hc]⟩

/-- Explicit degree-`t` polynomial representation `krawtchoukPoly m c t ∈ ℚ[X]` (`Lemma 4.4`). -/
noncomputable def krawtchoukPoly (m c t : Nat) : Polynomial ℚ :=
  (((Nat.choose m t * (2 ^ c - 1) ^ t : Nat) : ℚ)⁻¹) •
    ∑ a ∈ Finset.range (t + 1),
      ((-1 : ℚ) ^ a) •
        (binomPoly a Polynomial.X * binomPoly (t - a) (Polynomial.C (m : ℚ) - Polynomial.X) *
          Polynomial.C (((2 ^ c - 1 : Nat) : ℚ) ^ (t - a)))

/-- `krawtchoukPoly m c t` evaluates to `krawtchouk m c t w` at every integer `w ≤ m`. -/
theorem krawtchoukPoly_eval {m c t w : Nat} (hc : 1 ≤ c) (ht : t ≤ m) (hw : w ≤ m) :
    Polynomial.eval (w : ℚ) (krawtchoukPoly m c t) = krawtchouk m c t w := by
  rw [krawtchouk_symm hc ht hw]
  unfold krawtchoukPoly krawtchouk krawtchoukSum
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_finsetSum]
  have hsum : (∑ a ∈ Finset.range (t + 1),
      Polynomial.eval (w : ℚ) (((-1 : ℚ) ^ a) •
        (binomPoly a Polynomial.X * binomPoly (t - a) (Polynomial.C (m : ℚ) - Polynomial.X) *
          Polynomial.C (((2 ^ c - 1 : Nat) : ℚ) ^ (t - a))))) =
      ∑ a ∈ Finset.range (t + 1), (-1 : ℚ) ^ a *
        ((Nat.choose w a * Nat.choose (m - w) (t - a) * (2 ^ c - 1) ^ (t - a) : Nat) : ℚ) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, binomPoly_eval_nat a w _ _ (by simp),
      binomPoly_eval_nat (t - a) (m - w) _ _ (by simp [Nat.cast_sub hw])]
    push_cast
    ring
  rw [hsum, div_eq_inv_mul]

/-- **`BN13` Lemma 4.4 (`natDegree` of `krawtchoukPoly`):**
For `1 ≤ c` and `t ≤ m`, `(krawtchoukPoly m c t).natDegree = t`. -/
theorem bn13_lemma4_4_natDegree {m c t : Nat} (hc : 1 ≤ c) (ht : t ≤ m) :
    (krawtchoukPoly m c t).natDegree = t := by
  have hx : (Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by simp
  have hmx : (Polynomial.C (m : ℚ) - Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hterm_deg : ∀ a ∈ Finset.range (t + 1),
      (((-1 : ℚ) ^ a) • (binomPoly a Polynomial.X *
        binomPoly (t - a) (Polynomial.C (m : ℚ) - Polynomial.X) *
        Polynomial.C (((2 ^ c - 1 : Nat) : ℚ) ^ (t - a)))).natDegree ≤ t := by
    intro a ha
    have hat : a ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h1 := (binomPoly_natDegree_and_coeff a hx).1
    have h2 := (binomPoly_natDegree_and_coeff (t - a) hmx).1
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp only [Polynomial.natDegree_C, add_zero]
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  have hsum_deg : (∑ a ∈ Finset.range (t + 1),
      ((-1 : ℚ) ^ a) • (binomPoly a Polynomial.X *
        binomPoly (t - a) (Polynomial.C (m : ℚ) - Polynomial.X) *
        Polynomial.C (((2 ^ c - 1 : Nat) : ℚ) ^ (t - a)))).natDegree ≤ t :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ hterm_deg
  have hle : (krawtchoukPoly m c t).natDegree ≤ t := by
    unfold krawtchoukPoly
    exact (Polynomial.natDegree_smul_le _ _).trans hsum_deg
  have hcoeff_term : ∀ a ∈ Finset.range (t + 1),
      ((binomPoly a Polynomial.X *
        binomPoly (t - a) (Polynomial.C (m : ℚ) - Polynomial.X)).coeff t) =
      ((Nat.factorial a : ℚ)⁻¹) * ((Nat.factorial (t - a) : ℚ)⁻¹) * (-1 : ℚ) ^ (t - a) := by
    intro a ha
    have hat : a ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    obtain ⟨d1, c1⟩ := binomPoly_natDegree_and_coeff a hx
    obtain ⟨d2, c2⟩ := binomPoly_natDegree_and_coeff (t - a) hmx
    rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (a, t - a)]
    · have hp1 : (Polynomial.X : Polynomial ℚ).coeff 1 = 1 := by simp
      have hp2 : (Polynomial.C (m : ℚ) - Polynomial.X).coeff 1 = -1 := by simp
      rw [c1, c2, hp1, hp2, one_pow]
      ring
    · rintro ⟨u, v⟩ huv hne
      have hsum := Finset.mem_antidiagonal.mp huv
      have hne' : u ≠ a ∨ v ≠ t - a := by
        by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
      by_cases hu : a < u
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt d1 hu), zero_mul]
      · have hu' : u ≤ a := Nat.le_of_not_lt hu
        have hv : t - a < v := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt d2 hv), mul_zero]
    · intro hmem
      have hmem' : (a, t - a) ∈ Finset.antidiagonal t := Finset.mem_antidiagonal.mpr (by omega)
      exact absurd hmem' hmem
  have hcoeff : (krawtchoukPoly m c t).coeff t =
      ((-1 : ℚ) ^ t * ((Nat.choose m t * (2 ^ c - 1) ^ t * Nat.factorial t : Nat) : ℚ)⁻¹) *
        (2 : ℚ) ^ (c * t) := by
    unfold krawtchoukPoly
    rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.finsetSum_coeff]
    have hsum_c : (∑ a ∈ Finset.range (t + 1),
        (((-1 : ℚ) ^ a) • (binomPoly a Polynomial.X *
          binomPoly (t - a) (Polynomial.C (m : ℚ) - Polynomial.X) *
          Polynomial.C (((2 ^ c - 1 : Nat) : ℚ) ^ (t - a)))).coeff t) =
        ((-1 : ℚ) ^ t * (Nat.factorial t : ℚ)⁻¹) * (2 : ℚ) ^ (c * t) := by
      have hterm_c : ∀ a ∈ Finset.range (t + 1),
          (((-1 : ℚ) ^ a) • (binomPoly a Polynomial.X *
            binomPoly (t - a) (Polynomial.C (m : ℚ) - Polynomial.X) *
            Polynomial.C (((2 ^ c - 1 : Nat) : ℚ) ^ (t - a)))).coeff t =
          ((-1 : ℚ) ^ t * (Nat.factorial t : ℚ)⁻¹) *
            ((Nat.choose t a : ℚ) * ((2 ^ c - 1 : Nat) : ℚ) ^ (t - a)) := by
        intro a ha
        have hat : a ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_mul_C, hcoeff_term a ha]
        have hch := Nat.choose_mul_factorial_mul_factorial hat
        have hqch : (Nat.choose t a : ℚ) * (Nat.factorial a : ℚ) * (Nat.factorial (t - a) : ℚ) =
            (Nat.factorial t : ℚ) := by exact_mod_cast hch
        have hfa : (Nat.factorial a : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
        have hfta : (Nat.factorial (t - a) : ℚ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (t - a)
        have hft : (Nat.factorial t : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
        have hch_ne : (Nat.choose t a : ℚ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos hat).ne'
        have hpow : (-1 : ℚ) ^ a * (-1 : ℚ) ^ (t - a) = (-1 : ℚ) ^ t := by
          rw [← pow_add]; congr 1; omega
        calc (-1 : ℚ) ^ a * ((Nat.factorial a : ℚ)⁻¹ * (Nat.factorial (t - a) : ℚ)⁻¹ *
              (-1 : ℚ) ^ (t - a) * ((2 ^ c - 1 : Nat) : ℚ) ^ (t - a))
            = ((-1 : ℚ) ^ a * (-1 : ℚ) ^ (t - a)) * ((Nat.factorial a : ℚ)⁻¹ *
                (Nat.factorial (t - a) : ℚ)⁻¹) * ((2 ^ c - 1 : Nat) : ℚ) ^ (t - a) := by ring
          _ = ((-1 : ℚ) ^ t * (Nat.factorial t : ℚ)⁻¹) *
                ((Nat.choose t a : ℚ) * ((2 ^ c - 1 : Nat) : ℚ) ^ (t - a)) := by
              rw [hpow, ← hqch]
              field_simp [hfa, hfta, hft, hch_ne]
      rw [Finset.sum_congr rfl hterm_c, ← Finset.mul_sum]
      have hbin : (∑ a ∈ Finset.range (t + 1),
          (Nat.choose t a : ℚ) * ((2 ^ c - 1 : Nat) : ℚ) ^ (t - a)) = (2 : ℚ) ^ (c * t) := by
        have h1 : (∑ a ∈ Finset.range (t + 1),
            (1 : ℚ) ^ a * ((2 ^ c - 1 : Nat) : ℚ) ^ (t - a) * (Nat.choose t a : ℚ)) =
            (1 + ((2 ^ c - 1 : Nat) : ℚ)) ^ t := (add_pow 1 ((2 ^ c - 1 : Nat) : ℚ) t).symm
        have hpow1 : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
        have h2c : 1 + ((2 ^ c - 1 : Nat) : ℚ) = (2 : ℚ) ^ c := by
          rw [Nat.cast_sub hpow1]; push_cast; ring
        rw [h2c, ← pow_mul] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hbin]
    rw [hsum_c]
    push_cast
    ring
  have h2c : 1 ≤ 2 ^ c - 1 := by
    have : 2 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    omega
  have hpos : 0 < Nat.choose m t * (2 ^ c - 1) ^ t * Nat.factorial t :=
    Nat.mul_pos (Nat.mul_pos (Nat.choose_pos ht) (Nat.pow_pos h2c)) (Nat.factorial_pos t)
  have hne : (krawtchoukPoly m c t).coeff t ≠ 0 := by
    rw [hcoeff]
    have hinv : ((Nat.choose m t * (2 ^ c - 1) ^ t * Nat.factorial t : Nat) : ℚ)⁻¹ ≠ 0 :=
      inv_ne_zero (by exact_mod_cast hpos.ne')
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero t (by norm_num)) hinv) (by positivity)
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

/-- Every polynomial `g : Polynomial ℚ` of `natDegree ≤ d` (`d ≤ m`, `1 ≤ c`) is a linear
combination of `krawtchoukPoly m c 0, ..., krawtchoukPoly m c d` (`Lemma 4.4` basis span). -/
theorem poly_eq_sum_krawtchoukPoly {m c d : Nat} (hc : 1 ≤ c) (hd : d ≤ m)
    (g : Polynomial ℚ) (hg : g.natDegree ≤ d) :
    ∃ α : Fin (d + 1) → ℚ,
      g = ∑ t : Fin (d + 1), α t • krawtchoukPoly m c t.1 := by
  induction d generalizing g with
  | zero =>
      have hdeg0 : g.natDegree = 0 := Nat.eq_zero_of_le_zero hg
      obtain ⟨r, hr⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
      have hk0 : krawtchoukPoly m c 0 = 1 := by
        simp [krawtchoukPoly, binomPoly]
      refine ⟨fun _ => r, ?_⟩
      simp [hk0, ← hr, Algebra.smul_def]
  | succ d ih =>
      let Pk := krawtchoukPoly m c (d + 1)
      have hPk_deg : Pk.natDegree = d + 1 := bn13_lemma4_4_natDegree hc hd
      have hPk_ne : Pk.coeff (d + 1) ≠ 0 := by
        rw [← hPk_deg]
        intro h0
        have hzero : Pk = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
        rw [hzero, Polynomial.natDegree_zero] at hPk_deg
        exact absurd hPk_deg.symm (Nat.succ_ne_zero d)
      let lam := g.coeff (d + 1) / Pk.coeff (d + 1)
      let g' := g - lam • Pk
      have hg'_deg : g'.natDegree ≤ d := by
        have hle : g'.natDegree ≤ d + 1 :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le hg ((Polynomial.natDegree_smul_le _ _).trans hPk_deg.le))
        have hc0 : g'.coeff (d + 1) = 0 := by
          simp only [g', lam, Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
          field_simp [hPk_ne]
          ring
        by_contra hgt
        have heq : g'.natDegree = d + 1 := by omega
        have hnz : g'.coeff g'.natDegree ≠ 0 := by
          intro h0
          have hg0 : g' = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
          rw [hg0, Polynomial.natDegree_zero] at heq
          exact absurd heq.symm (Nat.succ_ne_zero d)
        rw [heq] at hnz
        exact hnz hc0
      obtain ⟨α₀, hα₀⟩ := ih (Nat.le_of_succ_le hd) g' hg'_deg
      let α : Fin (d + 2) → ℚ := fun i =>
        if h : i.1 ≤ d then α₀ ⟨i.1, Nat.lt_succ_of_le h⟩ else lam
      refine ⟨α, ?_⟩
      rw [Fin.sum_univ_castSucc]
      have hfront : (∑ i : Fin d.succ, α (Fin.castSucc i) •
          krawtchoukPoly m c (Fin.castSucc i).1) = g' := by
        rw [hα₀]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (Fin.castSucc i).1 ≤ d := Nat.le_of_lt_succ i.isLt
        dsimp only [α]
        split_ifs with hlt
        · simp
        · exact absurd hi hlt
      have hlast : α (Fin.last d.succ) • krawtchoukPoly m c (Fin.last d.succ).1 = lam • Pk := by
        have hnot : ¬ (Fin.last d.succ).1 ≤ d := by simp
        simp [α, hnot, Pk]
      rw [hfront, hlast]
      simp [g', Pk]

/-- Pointwise bound `|K_t^{(m,c)}(w)| ≤ 1` (`§4.2`, `§5`). -/
theorem krawtchouk_abs_le_one {m c t w : Nat} (hc : 1 ≤ c) (ht : t ≤ m) (hw : w ≤ m) :
    |krawtchouk m c t w| ≤ 1 := by
  let π := canonPartition m c
  have h2c : 1 ≤ 2 ^ c - 1 := by
    have : 2 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    omega
  have hpos : 0 < Nat.choose m w * (2 ^ c - 1) ^ w :=
    Nat.mul_pos (Nat.choose_pos hw) (Nat.pow_pos h2c)
  let S := Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeight π x = w)
  have hS : S.card = Nat.choose m w * (2 ^ c - 1) ^ w := card_piWeight_eq π w
  let z := canonWeightVec π t
  have hz : piWeight π z = t := piWeight_canonWeightVec hc π ht
  have hlem := bn13_lemma4_1 π z w
  rw [hz] at hlem
  unfold krawtchouk
  rw [← hlem, ← hS, abs_div]
  have hcard_pos : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
  rw [abs_of_nonneg hcard_pos, div_le_one (by exact_mod_cast (hS.symm ▸ hpos))]
  have hchi1 : ∀ x : Fin (m * c) → Bool, |chi (vecSupp z) x| = 1 := fun x => by
    unfold chi
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    cases x i <;> decide
  calc |∑ x ∈ S, chi (vecSupp z) x|
      ≤ ∑ x ∈ S, |chi (vecSupp z) x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _x ∈ S, (1 : ℚ) := Finset.sum_congr rfl fun x _ => hchi1 x
    _ = (S.card : ℚ) := by simp

-- Helper: `(4 : ℝ) ^ (-y) ≤ 1 - y` for `0 ≤ y ≤ 1 / 2` via convexity of `exp`.
private theorem four_rpow_neg_le_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    (4 : ℝ) ^ (-y) ≤ 1 - y := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) := by norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by rw [h4, Real.log_pow]; norm_num
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hexp : (-y) * Real.log 4 = (1 - 2 * y) * 0 + (2 * y) * (-Real.log 2) := by
    rw [hlog4]; ring
  rw [mul_comm (Real.log 4) (-y), hexp]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (by linarith : (0 : ℝ) ≤ 1 - 2 * y) (by linarith : (0 : ℝ) ≤ 2 * y)
    (by ring : (1 - 2 * y) + 2 * y = 1)
  simp only [smul_eq_mul, Real.exp_zero, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  linarith

-- Helper `(13)`: `(m choose v : ℝ) ≥ ((m : ℝ)^v / v!) * 4^(-(m₀^2 / m))` for `1 ≤ m₀`, `2 * m₀ ≤ m`, `v ≤ m₀`.
private theorem binom_lower_bound_13 {m m₀ v : Nat} (hm0 : 1 ≤ m₀) (hm : 2 * m₀ ≤ m) (hv : v ≤ m₀) :
    ((m : ℝ) ^ v / (Nat.factorial v : ℝ)) * (4 : ℝ) ^ (-((m₀ : ℝ) ^ 2 / (m : ℝ))) ≤
      (Nat.choose m v : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hvm : v ≤ m := by omega
  have hdesc_ge : (m - v) ^ v ≤ Nat.descFactorial m v := by
    have hprod : Nat.descFactorial m v = ∏ i ∈ Finset.range v, (m - i) :=
      Nat.descFactorial_eq_prod_range m v
    rw [hprod]
    have hle : (m - v) ^ v = ∏ _i ∈ Finset.range v, (m - v) := by simp
    rw [hle]
    exact Finset.prod_le_prod fun i hi =>
      Nat.sub_le_sub_left (Nat.le_of_lt (Finset.mem_range.mp hi)) m
  have hdesc_r : (((m - v : Nat) : ℝ) ^ v) ≤ (Nat.factorial v : ℝ) * (Nat.choose m v : ℝ) := by
    have hnat : (m - v) ^ v ≤ Nat.factorial v * Nat.choose m v := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact hdesc_ge
    exact_mod_cast hnat
  have hsub : ((m - v : Nat) : ℝ) = (m : ℝ) * (1 - (v : ℝ) / (m : ℝ)) := by
    rw [Nat.cast_sub hvm]
    field_simp [hm_pos.ne']
  have hbase : (4 : ℝ) ^ (-((v : ℝ) / (m : ℝ))) ≤ 1 - (v : ℝ) / (m : ℝ) := by
    refine four_rpow_neg_le_one_sub (div_nonneg (Nat.cast_nonneg _) hm_pos.le) ?_
    rw [div_le_iff₀ hm_pos]
    have h2v : (2 * v : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * v ≤ m)
    linarith
  have hpow : (4 : ℝ) ^ (-((m₀ : ℝ) ^ 2 / (m : ℝ))) ≤ (1 - (v : ℝ) / (m : ℝ)) ^ v := by
    have h1 : (4 : ℝ) ^ (-((m₀ : ℝ) ^ 2 / (m : ℝ))) ≤ (4 : ℝ) ^ (-((v : ℝ) ^ 2 / (m : ℝ))) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [neg_le_neg_iff, div_le_div_iff_of_pos_right hm_pos]
      have hvm_r : (v : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hv
      nlinarith
    have h2 : (4 : ℝ) ^ (-((v : ℝ) ^ 2 / (m : ℝ))) = ((4 : ℝ) ^ (-((v : ℝ) / (m : ℝ)))) ^ v := by
      rw [← Real.rpow_natCast ((4 : ℝ) ^ (-((v : ℝ) / (m : ℝ)))) v, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h3 : ((4 : ℝ) ^ (-((v : ℝ) / (m : ℝ)))) ^ v ≤ (1 - (v : ℝ) / (m : ℝ)) ^ v :=
      pow_le_pow_left₀ (by positivity) hbase v
    exact h1.trans (h2 ▸ h3)
  have hfact_pos : (0 : ℝ) < (Nat.factorial v : ℝ) := by exact_mod_cast Nat.factorial_pos v
  rw [div_mul_eq_mul_div, div_le_iff₀ hfact_pos, mul_comm ((m : ℝ) ^ v)]
  calc (4 : ℝ) ^ (-((m₀ : ℝ) ^ 2 / (m : ℝ))) * (m : ℝ) ^ v
      ≤ (1 - (v : ℝ) / (m : ℝ)) ^ v * (m : ℝ) ^ v := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = ((m : ℝ) * (1 - (v : ℝ) / (m : ℝ))) ^ v := by rw [← mul_pow]; ring_nf
    _ = ((m - v : Nat) : ℝ) ^ v := by rw [← hsub]
    _ ≤ (Nat.factorial v : ℝ) * (Nat.choose m v : ℝ) := hdesc_r
    _ = (Nat.choose m v : ℝ) * (Nat.factorial v : ℝ) := by ring

/-- **`BN13` Lemma 5.1 (`Krawtchouk Exponential Decay near Mean Weight`):**
Assume `1 ≤ c`, `2 ^ c ≤ m`, `1 ≤ m₀`, `2 * m₀ ≤ m`, `1 ≤ t ≤ m`, and `m - m₀ ≤ w ≤ m`.
Then `|K_t^{(m,c)}(w)| ≤ 4^{m₀² / m} · (2 m₀ / (2^c - 1))^t`. -/
theorem bn13_lemma5_1 {m c m₀ t w : Nat} (hc : 1 ≤ c) (hm2c : 2 ^ c ≤ m)
    (hm0 : 1 ≤ m₀) (hm0_half : 2 * m₀ ≤ m) (ht1 : 1 ≤ t) (htm : t ≤ m)
    (hwlo : m - m₀ ≤ w) (hwhi : w ≤ m) :
    |(krawtchouk m c t w : ℝ)| ≤
      (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) *
        ((2 * (m₀ : ℝ)) / ((2 : ℝ) ^ c - 1)) ^ t := by
  let _ := ht1
  let v := m - w
  have hv_le : v ≤ m₀ := by omega
  have hw_eq : w = m - v := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm0
  have h2c_ge : 2 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc
  have h2cm1_pos : (0 : ℝ) < (2 : ℝ) ^ c - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast h2c_ge
    linarith
  have h4exp : (1 : ℝ) ≤ (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hterm_b : ∀ a ∈ Finset.range (w + 1),
      ((Nat.choose t a * Nat.choose (m - t) (w - a) * (2 ^ c - 1) ^ (w - a) : Nat) : ℝ) /
        ((Nat.choose m w * (2 ^ c - 1) ^ w : Nat) : ℝ) ≤
      (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) *
        ((Nat.choose t a : ℝ) * ((m₀ : ℝ) / ((2 : ℝ) ^ c - 1)) ^ t) := by
    intro a ha
    have haw : a ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases hzero : t < a ∨ m - t < w - a
    · have hc0 : Nat.choose t a * Nat.choose (m - t) (w - a) = 0 := by
        rcases hzero with h1 | h2
        · simp [Nat.choose_eq_zero_of_lt h1]
        · simp [Nat.choose_eq_zero_of_lt h2]
      have hnum0 : (Nat.choose t a * Nat.choose (m - t) (w - a) * (2 ^ c - 1) ^ (w - a) : Nat) = 0 := by
        rw [hc0]; simp
      rw [hnum0, Nat.cast_zero, zero_div]
      positivity
    · push Not at hzero
      obtain ⟨hat, hmt⟩ := hzero
      let k := v + a - t
      have hk_eq : w - a = (m - t) - k := by omega
      have hka_v : k + (t - a) = v := by omega
      have hk_le_v : k ≤ v := by omega
      have hch_sym : Nat.choose (m - t) (w - a) = Nat.choose (m - t) k := by
        rw [hk_eq, Nat.choose_symm (by omega)]
      have hch_mw : Nat.choose m w = Nat.choose m v := by
        rw [hw_eq, Nat.choose_symm (by omega)]
      have hch_upper : (Nat.choose (m - t) k : ℝ) ≤ (m : ℝ) ^ k / (Nat.factorial k : ℝ) := by
        have h1 : Nat.choose (m - t) k ≤ Nat.choose m k := Nat.choose_le_choose k (Nat.sub_le m t)
        have h2 : Nat.factorial k * Nat.choose m k ≤ m ^ k := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow m k
        have h3 : (Nat.factorial k : ℝ) * (Nat.choose (m - t) k : ℝ) ≤ (m : ℝ) ^ k := by
          exact_mod_cast (Nat.mul_le_mul_left (Nat.factorial k) h1).trans h2
        have hfk : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
        exact (le_div_iff₀ hfk).mpr (by linarith)
      have hch_lower := binom_lower_bound_13 hm0 hm0_half hv_le
      have hch_pos : 0 < Nat.choose m v := Nat.choose_pos (by omega)
      have h2cm1_nat : 1 ≤ 2 ^ c - 1 := by omega
      have hpow_nat : 0 < (2 ^ c - 1) ^ w := Nat.pow_pos h2cm1_nat
      have h2cm1_cast : ((2 ^ c - 1 : Nat) : ℝ) = (2 : ℝ) ^ c - 1 := by
        have h2c1 : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
        rw [Nat.cast_sub h2c1]; push_cast; rfl
      have hdesc_v : (Nat.factorial v : ℝ) / (Nat.factorial k : ℝ) ≤ (m₀ : ℝ) ^ (t - a) := by
        have hv_desc : Nat.factorial v = Nat.factorial k * ∏ i ∈ Finset.range (t - a), (v - i) := by
          have h1 := Nat.descFactorial_eq_factorial_mul_choose v (t - a)
          have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : t - a ≤ v)
          have hk' : v - (t - a) = k := by omega
          rw [hk'] at h2
          calc Nat.factorial v = Nat.choose v (t - a) * Nat.factorial (t - a) * Nat.factorial k := h2.symm
            _ = Nat.factorial k * (Nat.factorial (t - a) * Nat.choose v (t - a)) := by ring
            _ = Nat.factorial k * Nat.descFactorial v (t - a) := by rw [← h1]
            _ = Nat.factorial k * ∏ i ∈ Finset.range (t - a), (v - i) := by
                rw [Nat.descFactorial_eq_prod_range]
        have hprod_le : ∏ i ∈ Finset.range (t - a), (v - i) ≤ m₀ ^ (t - a) := by
          have hpow' : m₀ ^ (t - a) = ∏ _i ∈ Finset.range (t - a), m₀ := by simp
          rw [hpow']
          exact Finset.prod_le_prod fun i _ => (Nat.sub_le v i).trans hv_le
        have hnat : Nat.factorial v ≤ Nat.factorial k * m₀ ^ (t - a) := by
          rw [hv_desc]; exact Nat.mul_le_mul_left _ hprod_le
        have hr : (Nat.factorial v : ℝ) ≤ (Nat.factorial k : ℝ) * (m₀ : ℝ) ^ (t - a) := by
          exact_mod_cast hnat
        have hfk : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
        exact (div_le_iff₀ hfk).mpr (by linarith)
      have hpow_2c : ((2 ^ c - 1 : Nat) : ℝ) ^ (w - a) / ((2 ^ c - 1 : Nat) : ℝ) ^ w =
          1 / ((2 : ℝ) ^ c - 1) ^ a := by
        have hwa : w = (w - a) + a := by omega
        conv_lhs => rhs; rw [hwa, pow_add]
        rw [h2cm1_cast]
        field_simp [h2cm1_pos.ne']
      have hm_pow : (m : ℝ) ^ k / (m : ℝ) ^ v = 1 / (m : ℝ) ^ (t - a) := by
        conv_lhs => rhs; rw [← hka_v, pow_add]
        field_simp [hm_pos.ne']
      have hbase_le : ((m₀ : ℝ) / (m : ℝ)) ^ (t - a) * (1 / ((2 : ℝ) ^ c - 1) ^ a) ≤
          ((m₀ : ℝ) / ((2 : ℝ) ^ c - 1)) ^ t := by
        have h1 : (m₀ : ℝ) ^ (t - a) ≤ (m₀ : ℝ) ^ t := by
          exact pow_le_pow_right₀ (by exact_mod_cast hm0) (Nat.sub_le t a)
        have h2 : (1 / (m : ℝ)) ^ (t - a) ≤ (1 / ((2 : ℝ) ^ c - 1)) ^ (t - a) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          refine one_div_le_one_div_of_le h2cm1_pos ?_
          have hm2c_r : ((2 ^ c : Nat) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2c
          push_cast at hm2c_r
          linarith
        calc ((m₀ : ℝ) / (m : ℝ)) ^ (t - a) * (1 / ((2 : ℝ) ^ c - 1) ^ a)
            = (m₀ : ℝ) ^ (t - a) * (1 / (m : ℝ)) ^ (t - a) * (1 / ((2 : ℝ) ^ c - 1)) ^ a := by
                ring
          _ ≤ (m₀ : ℝ) ^ t * ((1 / ((2 : ℝ) ^ c - 1)) ^ (t - a) * (1 / ((2 : ℝ) ^ c - 1)) ^ a) := by
                have ha1 := mul_le_mul h1 h2 (by positivity) (by positivity)
                calc (m₀ : ℝ) ^ (t - a) * (1 / (m : ℝ)) ^ (t - a) * (1 / ((2 : ℝ) ^ c - 1)) ^ a
                    ≤ (m₀ : ℝ) ^ t * (1 / ((2 : ℝ) ^ c - 1)) ^ (t - a) * (1 / ((2 : ℝ) ^ c - 1)) ^ a :=
                        mul_le_mul_of_nonneg_right ha1 (by positivity)
                  _ = _ := by ring
          _ = ((m₀ : ℝ) / ((2 : ℝ) ^ c - 1)) ^ t := by
                rw [← pow_add, Nat.sub_add_cancel hat]
                ring
      have h4_inv : ((4 : ℝ) ^ (-((m₀ : ℝ) ^ 2 / (m : ℝ))))⁻¹ =
          (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), inv_inv]
      have hden_pos : (0 : ℝ) < (Nat.choose m v : ℝ) * ((2 ^ c - 1 : Nat) : ℝ) ^ w := by
        have : (0 : ℝ) < ((2 ^ c - 1 : Nat) : ℝ) ^ w := by
          rw [h2cm1_cast]; exact pow_pos h2cm1_pos w
        exact mul_pos (by exact_mod_cast hch_pos) this
      have hrhs_lb : ((m : ℝ) ^ v / (Nat.factorial v : ℝ)) * (4 : ℝ) ^ (-((m₀ : ℝ) ^ 2 / (m : ℝ))) *
          ((2 ^ c - 1 : Nat) : ℝ) ^ w ≤ (Nat.choose m v : ℝ) * ((2 ^ c - 1 : Nat) : ℝ) ^ w :=
        mul_le_mul_of_nonneg_right hch_lower (by positivity)
      have hmain : ((Nat.choose (m - t) k : ℝ) * ((2 ^ c - 1 : Nat) : ℝ) ^ (w - a)) /
          ((Nat.choose m v : ℝ) * ((2 ^ c - 1 : Nat) : ℝ) ^ w) ≤
          (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) * ((m₀ : ℝ) / ((2 : ℝ) ^ c - 1)) ^ t := by
        calc ((Nat.choose (m - t) k : ℝ) * ((2 ^ c - 1 : Nat) : ℝ) ^ (w - a)) /
              ((Nat.choose m v : ℝ) * ((2 ^ c - 1 : Nat) : ℝ) ^ w)
            ≤ (((m : ℝ) ^ k / (Nat.factorial k : ℝ)) * ((2 ^ c - 1 : Nat) : ℝ) ^ (w - a)) /
                ((Nat.choose m v : ℝ) * ((2 ^ c - 1 : Nat) : ℝ) ^ w) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hch_upper (by positivity))
                  (by positivity)
          _ ≤ (((m : ℝ) ^ k / (Nat.factorial k : ℝ)) * ((2 ^ c - 1 : Nat) : ℝ) ^ (w - a)) /
                (((m : ℝ) ^ v / (Nat.factorial v : ℝ)) * (4 : ℝ) ^ (-((m₀ : ℝ) ^ 2 / (m : ℝ))) *
                  ((2 ^ c - 1 : Nat) : ℝ) ^ w) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hrhs_lb
          _ = (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) *
                (((Nat.factorial v : ℝ) / (Nat.factorial k : ℝ)) * ((m : ℝ) ^ k / (m : ℝ) ^ v) *
                  (((2 ^ c - 1 : Nat) : ℝ) ^ (w - a) / ((2 ^ c - 1 : Nat) : ℝ) ^ w)) := by
                rw [← h4_inv]
                have h4pos : (4 : ℝ) ^ (-((m₀ : ℝ) ^ 2 / (m : ℝ))) ≠ 0 := by positivity
                have hfk : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
                have hfv : (Nat.factorial v : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero v
                have hm_v : (m : ℝ) ^ v ≠ 0 := pow_ne_zero v hm_pos.ne'
                have h2c_w : ((2 ^ c - 1 : Nat) : ℝ) ^ w ≠ 0 := by
                  rw [h2cm1_cast]; exact pow_ne_zero w h2cm1_pos.ne'
                field_simp [h4pos, hfk, hfv, hm_v, h2c_w]
          _ ≤ (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) *
                (((m₀ : ℝ) ^ (t - a) * (1 / (m : ℝ) ^ (t - a))) * (1 / ((2 : ℝ) ^ c - 1) ^ a)) := by
                rw [hm_pow, hpow_2c]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul_of_nonneg_right hdesc_v (by positivity)
          _ ≤ (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) * ((m₀ : ℝ) / ((2 : ℝ) ^ c - 1)) ^ t := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc (m₀ : ℝ) ^ (t - a) * (1 / (m : ℝ) ^ (t - a)) * (1 / ((2 : ℝ) ^ c - 1) ^ a)
                    = ((m₀ : ℝ) / (m : ℝ)) ^ (t - a) * (1 / ((2 : ℝ) ^ c - 1) ^ a) := by ring
                  _ ≤ ((m₀ : ℝ) / ((2 : ℝ) ^ c - 1)) ^ t := hbase_le
      push_cast
      rw [hch_sym, hch_mw]
      calc ((Nat.choose t a : ℝ) * (Nat.choose (m - t) k : ℝ) *
              ((2 ^ c - 1 : Nat) : ℝ) ^ (w - a)) /
            ((Nat.choose m v : ℝ) * ((2 ^ c - 1 : Nat) : ℝ) ^ w)
          = (Nat.choose t a : ℝ) * (((Nat.choose (m - t) k : ℝ) *
              ((2 ^ c - 1 : Nat) : ℝ) ^ (w - a)) /
              ((Nat.choose m v : ℝ) * ((2 ^ c - 1 : Nat) : ℝ) ^ w)) := by ring
        _ ≤ (Nat.choose t a : ℝ) * ((4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) *
              ((m₀ : ℝ) / ((2 : ℝ) ^ c - 1)) ^ t) :=
            mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)
        _ = (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) *
              ((Nat.choose t a : ℝ) * ((m₀ : ℝ) / ((2 : ℝ) ^ c - 1)) ^ t) := by ring
  unfold krawtchouk krawtchoukSum
  push_cast
  have hden_pos : (0 : ℝ) < (Nat.choose m w : ℝ) * ((2 ^ c - 1 : Nat) : ℝ) ^ w := by
    have h1 : 0 < Nat.choose m w := Nat.choose_pos hwhi
    have h2 : 0 < (2 ^ c - 1) ^ w := Nat.pow_pos (by omega)
    have h12 : (0 : ℝ) < ((Nat.choose m w * (2 ^ c - 1) ^ w : Nat) : ℝ) := by
      exact_mod_cast Nat.mul_pos h1 h2
    push_cast at h12
    exact h12
  rw [abs_div, abs_of_nonneg hden_pos.le]
  calc |∑ a ∈ Finset.range (w + 1), (-1 : ℝ) ^ a *
          ((Nat.choose t a : ℝ) * (Nat.choose (m - t) (w - a) : ℝ) *
            ((2 ^ c - 1 : Nat) : ℝ) ^ (w - a))| /
        ((Nat.choose m w : ℝ) * ((2 ^ c - 1 : Nat) : ℝ) ^ w)
      ≤ (∑ a ∈ Finset.range (w + 1), |(-1 : ℝ) ^ a *
          ((Nat.choose t a : ℝ) * (Nat.choose (m - t) (w - a) : ℝ) *
            ((2 ^ c - 1 : Nat) : ℝ) ^ (w - a))|) /
        ((Nat.choose m w : ℝ) * ((2 ^ c - 1 : Nat) : ℝ) ^ w) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hden_pos.le
    _ = ∑ a ∈ Finset.range (w + 1),
          ((Nat.choose t a : ℝ) * (Nat.choose (m - t) (w - a) : ℝ) *
            ((2 ^ c - 1 : Nat) : ℝ) ^ (w - a)) /
          ((Nat.choose m w : ℝ) * ((2 ^ c - 1 : Nat) : ℝ) ^ w) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity)]
    _ ≤ ∑ a ∈ Finset.range (w + 1), (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) *
          ((Nat.choose t a : ℝ) * ((m₀ : ℝ) / ((2 : ℝ) ^ c - 1)) ^ t) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have htb := hterm_b a ha
        push_cast at htb
        exact htb
    _ = (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) * ((m₀ : ℝ) / ((2 : ℝ) ^ c - 1)) ^ t *
          ∑ a ∈ Finset.range (w + 1), (Nat.choose t a : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) * ((m₀ : ℝ) / ((2 : ℝ) ^ c - 1)) ^ t *
          ∑ a ∈ Finset.range (t + 1), (Nat.choose t a : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hwt : w ≤ t
        · exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ hwt)) (fun _ _ _ => Nat.cast_nonneg _)
        · have htw : t ≤ w := Nat.le_of_not_ge hwt
          rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ htw))]
          intro a ha hna
          have ha_gt : t < a := by
            simp only [Finset.mem_range] at ha hna; omega
          simp [Nat.choose_eq_zero_of_lt ha_gt]
    _ = (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) * ((2 * (m₀ : ℝ)) / ((2 : ℝ) ^ c - 1)) ^ t := by
        have hbin : ∑ a ∈ Finset.range (t + 1), (Nat.choose t a : ℝ) = (2 : ℝ) ^ t := by
          exact_mod_cast Nat.sum_range_choose t
        rw [hbin]
        ring

private theorem expect_all_false_of_isDPiWiseIndep {m c d : Nat} (π : RegPartition m c)
    {μ : QDist (Fin (m * c) → Bool)} (hInd : IsDPiWiseIndep π μ d)
    (S : Finset (Fin (m * c))) (hspan : clauseSpan π S ≤ d) :
    expect μ (fun x => if ∀ i ∈ S, x i = false then (1 : ℚ) else 0) =
      (2 : ℚ)⁻¹ ^ S.card := by
  let gS : (S → Bool) → ℚ := fun u => if (∀ i : S, u i = false) then 1 else 0
  have hmarg := hInd S hspan
  have hlift : expect μ (fun x => if ∀ i ∈ S, x i = false then (1 : ℚ) else 0) =
      expect (mapDist (fun x : Fin (m * c) → Bool => fun i : S => x i.1) μ) gS := by
    rw [expect_mapDist]
    unfold expect
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have htriv : (∀ i ∈ S, x i = false) ↔ (∀ i : S, x i.1 = false) :=
      ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
    dsimp only [gS]
    split_ifs with h1 h2 h2'
    · rfl
    · exact absurd (htriv.mp h1) h2
    · exact absurd (htriv.mpr h2') h1
    · rfl
  rw [hlift, hmarg]
  unfold expect unifDist
  rw [Finset.sum_eq_single (fun _ : S => false)]
  · dsimp only
    have hite1 : gS (fun _ : S => false) = 1 := by
      dsimp only [gS]
      split_ifs with h
      · rfl
      · exact absurd (fun _ => rfl) h
    have hcard : Fintype.card (S → Bool) = 2 ^ S.card := by simp
    rw [hite1, mul_one, hcard]
    push_cast
    rw [inv_pow]
  · intro u _ hu
    have h0 : gS u = 0 := by
      dsimp only [gS]
      split_ifs with h
      · exact absurd (funext h) hu
      · rfl
    rw [h0, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **`BN13` Lemma 5.2 (`d`-th Moment Weight-Tail Bound, `ℚ`-Form):**
Assume `1 ≤ c`, `2 ^ c ≤ m`, `1 ≤ d`, `1 ≤ m₀`, and `IsDPiWiseIndep π μ d`.
Then `μ(W_π(x) < m - m₀) ≤ d · (m d / (2^c m₀))^d`. -/
theorem bn13_lemma5_2_rat {m c d m₀ : Nat} (hc : 1 ≤ c) (hm2c : 2 ^ c ≤ m)
    (hd : 1 ≤ d) (hm0 : 1 ≤ m₀) (π : RegPartition m c) {μ : QDist (Fin (m * c) → Bool)}
    (hInd : IsDPiWiseIndep π μ d) :
    probEvent μ (fun x => decide (piWeight π x < m - m₀)) ≤
      (d : ℚ) * (((m * d : Nat) : ℚ) / ((2 ^ c * m₀ : Nat) : ℚ)) ^ d := by
  let _ := hc
  let failInd (j : Fin m) (x : Fin (m * c) → Bool) : ℚ :=
    if (∀ i ∈ π.clauses j, x i = false) then 1 else 0
  let Z (x : Fin (m * c) → Bool) : ℚ := ∑ j : Fin m, failInd j x
  have hZ_eq : ∀ x : Fin (m * c) → Bool, Z x = ((m - piWeight π x : Nat) : ℚ) := by
    intro x
    let sat := Finset.univ.filter (fun j : Fin m => ∃ i ∈ π.clauses j, x i = true)
    have hunsat : Finset.univ.filter (fun j : Fin m => ∀ i ∈ π.clauses j, x i = false) = satᶜ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, sat]
      constructor
      · rintro hall ⟨i, hi, hxt⟩; have := hall i hi; rw [this] at hxt; cases hxt
      · intro hnex i hi
        by_contra hxt
        have htrue : x i = true := by cases h : x i <;> simp_all
        exact hnex ⟨i, hi, htrue⟩
    have hsum : Z x = ((satᶜ.card : Nat) : ℚ) := by
      unfold Z
      rw [← hunsat]
      have hite : (∑ j : Fin m, failInd j x) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => ∀ i ∈ π.clauses j, x i = false), (1 : ℚ) := by
        rw [Finset.sum_filter]
      rw [hite, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, Finset.card_compl, Fintype.card_fin]
    rfl
  have hmarkov : ((m₀ : ℚ) ^ d) * probEvent μ (fun x => decide (piWeight π x < m - m₀)) ≤
      expect μ (fun x => Z x ^ d) := by
    unfold probEvent expect
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hlt : piWeight π x < m - m₀
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte, mul_comm ((m₀ : ℚ) ^ d) (μ.p x)]
      refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg x)
      rw [hZ_eq]
      refine pow_le_pow_left₀ (by exact_mod_cast Nat.zero_le m₀) ?_ d
      exact_mod_cast (by omega : m₀ ≤ m - piWeight π x)
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte, mul_zero]
      exact mul_nonneg (μ.nonneg x) (pow_nonneg (by rw [hZ_eq]; exact Nat.cast_nonneg _) d)
  have hZ_pow : ∀ x : Fin (m * c) → Bool,
      Z x ^ d = ∑ f : Fin d → Fin m, ∏ r : Fin d, failInd (f r) x := by
    intro x
    unfold Z
    have hprod := Fintype.prod_sum (fun (_ : Fin d) (j : Fin m) => failInd j x)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
    exact hprod
  have hexp_Z : expect μ (fun x => Z x ^ d) =
      ∑ f : Fin d → Fin m, (2 : ℚ)⁻¹ ^ (c * ((Finset.univ : Finset (Fin d)).image f).card) := by
    simp_rw [hZ_pow]
    unfold expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    let img := (Finset.univ : Finset (Fin d)).image f
    let S := img.biUnion π.clauses
    have hprod_ind : ∀ x : Fin (m * c) → Bool,
        (∏ r : Fin d, failInd (f r) x) = if (∀ i ∈ S, x i = false) then 1 else 0 := by
      intro x
      split_ifs with hall
      · refine Finset.prod_eq_one fun r _ => ?_
        have hr : ∀ i ∈ π.clauses (f r), x i = false := fun i hi =>
          hall i (Finset.mem_biUnion.mpr ⟨f r, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩, hi⟩)
        dsimp only [failInd]
        split_ifs
        rfl
      · push Not at hall
        obtain ⟨i, hiS, hne⟩ := hall
        obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hiS
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        have hnot : ¬ (∀ i' ∈ π.clauses (f r), x i' = false) := fun h => hne (h i hij)
        dsimp only [failInd]
        split_ifs
        rfl
    simp_rw [hprod_ind]
    have hspan : clauseSpan π S ≤ d := by
      have hsub : Finset.univ.filter (fun j : Fin m => (S ∩ π.clauses j).Nonempty) ⊆ img := by
        intro j hj
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
        obtain ⟨hiS, hij⟩ := Finset.mem_inter.mp hi
        obtain ⟨j', hj', hij'⟩ := Finset.mem_biUnion.mp hiS
        have heq : j = j' := by
          by_contra hne
          exact Finset.disjoint_left.mp (π.disjoint j j' hne) hij hij'
        exact heq ▸ hj'
      calc clauseSpan π S ≤ img.card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
        _ = d := Finset.card_fin d
    have hS_card : S.card = c * img.card := by
      rw [Finset.card_biUnion]
      · simp only [π.card_eq, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro j₁ _ j₂ _ hne; exact π.disjoint j₁ j₂ hne
    change expect μ (fun x => if ∀ i ∈ S, x i = false then (1 : ℚ) else 0) =
      (2 : ℚ)⁻¹ ^ (c * img.card)
    rw [expect_all_false_of_isDPiWiseIndep π hInd S hspan, hS_card]
  have hsum_bd :
      (∑ f : Fin d → Fin m, (2 : ℚ)⁻¹ ^ (c * ((Finset.univ : Finset (Fin d)).image f).card)) ≤
      (d : ℚ) * (((m * d : Nat) : ℚ) / (2 : ℚ) ^ c) ^ d := by
    have hmap : ∀ f ∈ (Finset.univ : Finset (Fin d → Fin m)),
        ((Finset.univ : Finset (Fin d)).image f).card ∈ Finset.Icc 1 d := by
      intro f _
      rw [Finset.mem_Icc]
      have hdpos : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      exact ⟨Finset.card_pos.mpr (hdpos.image f),
        Finset.card_image_le.trans_eq (Finset.card_fin d)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    have hterm_t : ∀ t ∈ Finset.Icc 1 d,
        (∑ _f ∈ Finset.univ.filter (fun f : Fin d → Fin m =>
            ((Finset.univ : Finset (Fin d)).image f).card = t),
          (2 : ℚ)⁻¹ ^ (c * ((Finset.univ : Finset (Fin d)).image _f).card)) ≤
        (((m * d : Nat) : ℚ) / (2 : ℚ) ^ c) ^ d := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      let fibT := Finset.univ.filter (fun f : Fin d → Fin m =>
        ((Finset.univ : Finset (Fin d)).image f).card = t)
      have hcard_f : fibT.card ≤ Nat.choose m t * t ^ d := by
        have hsub : fibT ⊆ ((Finset.univ : Finset (Fin m)).powersetCard t).biUnion
            (fun T : Finset (Fin m) =>
              Finset.univ.filter (fun f : Fin d → Fin m => ∀ r : Fin d, f r ∈ T)) := by
          intro f hf
          rw [Finset.mem_filter] at hf
          refine Finset.mem_biUnion.mpr ⟨(Finset.univ : Finset (Fin d)).image f,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r =>
              Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩⟩
        refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
        have hTcard : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
            (Finset.univ.filter (fun f : Fin d → Fin m => ∀ r : Fin d, f r ∈ T)).card ≤ t ^ d := by
          intro T hT
          have hTc : T.card = t := (Finset.mem_powersetCard.mp hT).2
          let eT : {f : Fin d → Fin m // ∀ r : Fin d, f r ∈ T} ≃ (Fin d → T) :=
            { toFun := fun f r => ⟨f.1 r, f.2 r⟩
              invFun := fun g => ⟨fun r => (g r).1, fun r => (g r).2⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun _ => rfl }
          have hc1 : (Finset.univ.filter (fun f : Fin d → Fin m => ∀ r : Fin d, f r ∈ T)).card =
              Fintype.card {f : Fin d → Fin m // ∀ r : Fin d, f r ∈ T} := by
            rw [Fintype.card_subtype]
          rw [hc1, Fintype.card_congr eT, Fintype.card_fun, Fintype.card_coe, hTc, Fintype.card_fin]
        calc ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
              (Finset.univ.filter (fun f : Fin d → Fin m => ∀ r : Fin d, f r ∈ T)).card
            ≤ ∑ _T ∈ (Finset.univ : Finset (Fin m)).powersetCard t, t ^ d := Finset.sum_le_sum hTcard
          _ = Nat.choose m t * t ^ d := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
      have hcon : (∑ f ∈ fibT,
          (2 : ℚ)⁻¹ ^ (c * ((Finset.univ : Finset (Fin d)).image f).card)) =
          (fibT.card : ℚ) * (2 : ℚ)⁻¹ ^ (c * t) := by
        have ht1 : ∀ f ∈ fibT,
            (2 : ℚ)⁻¹ ^ (c * ((Finset.univ : Finset (Fin d)).image f).card) =
            (2 : ℚ)⁻¹ ^ (c * t) := fun f hf => by rw [(Finset.mem_filter.mp hf).2]
        rw [Finset.sum_congr rfl ht1, Finset.sum_const, nsmul_eq_mul]
      rw [hcon]
      have hch_m : Nat.choose m t ≤ m ^ t := by
        have h1 : Nat.factorial t * Nat.choose m t ≤ m ^ t := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow m t
        exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos t)).trans h1
      have hfib_le : (fibT.card : ℚ) ≤ (m : ℚ) ^ t * (d : ℚ) ^ d := by
        have hnat : fibT.card ≤ m ^ t * d ^ d :=
          hcard_f.trans (Nat.mul_le_mul hch_m (Nat.pow_le_pow_left ht.2 d))
        exact_mod_cast hnat
      have hm2c_q : (1 : ℚ) ≤ (m : ℚ) / (2 : ℚ) ^ c := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact_mod_cast hm2c
      have hpow_mono : ((m : ℚ) / (2 : ℚ) ^ c) ^ t ≤ ((m : ℚ) / (2 : ℚ) ^ c) ^ d :=
        pow_le_pow_right₀ hm2c_q ht.2
      calc (fibT.card : ℚ) * (2 : ℚ)⁻¹ ^ (c * t)
          ≤ ((m : ℚ) ^ t * (d : ℚ) ^ d) * (2 : ℚ)⁻¹ ^ (c * t) :=
            mul_le_mul_of_nonneg_right hfib_le (by positivity)
        _ = (d : ℚ) ^ d * ((m : ℚ) / (2 : ℚ) ^ c) ^ t := by
            rw [pow_mul, div_pow, inv_pow]; ring
        _ ≤ (d : ℚ) ^ d * ((m : ℚ) / (2 : ℚ) ^ c) ^ d :=
            mul_le_mul_of_nonneg_left hpow_mono (by positivity)
        _ = (((m * d : Nat) : ℚ) / (2 : ℚ) ^ c) ^ d := by
            push_cast; rw [← mul_pow]; ring_nf
    calc ∑ t ∈ Finset.Icc 1 d,
          ∑ f ∈ Finset.univ.filter (fun f : Fin d → Fin m =>
            ((Finset.univ : Finset (Fin d)).image f).card = t),
            (2 : ℚ)⁻¹ ^ (c * ((Finset.univ : Finset (Fin d)).image f).card)
        ≤ ∑ _t ∈ Finset.Icc 1 d, (((m * d : Nat) : ℚ) / (2 : ℚ) ^ c) ^ d :=
          Finset.sum_le_sum hterm_t
      _ = (d : ℚ) * (((m * d : Nat) : ℚ) / (2 : ℚ) ^ c) ^ d := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : ((d + 1 - 1 : Nat) : ℚ) = (d : ℚ) := by
            have h : d + 1 - 1 = d := by omega
            rw [h]
          rw [hcard]
  have hm0_pos : (0 : ℚ) < (m₀ : ℚ) ^ d := by
    have : (0 : ℚ) < (m₀ : ℚ) := by exact_mod_cast hm0
    exact pow_pos this d
  rw [← le_div_iff₀' hm0_pos] at hmarkov
  refine hmarkov.trans ?_
  rw [hexp_Z]
  have hdiv : (∑ f : Fin d → Fin m,
        (2 : ℚ)⁻¹ ^ (c * ((Finset.univ : Finset (Fin d)).image f).card)) / (m₀ : ℚ) ^ d ≤
      ((d : ℚ) * (((m * d : Nat) : ℚ) / (2 : ℚ) ^ c) ^ d) / (m₀ : ℚ) ^ d :=
    div_le_div_of_nonneg_right hsum_bd hm0_pos.le
  refine hdiv.trans_eq ?_
  push_cast
  rw [mul_div_assoc, ← div_pow, div_div]

/-- **`BN13` Lemma 5.2 (`ℝ`-Form):**
`probEvent μ (piWeight π x < m - m₀) ≤ d · (m d / (2^c m₀))^d`. -/
theorem bn13_lemma5_2 {m c d m₀ : Nat} (hc : 1 ≤ c) (hm2c : 2 ^ c ≤ m)
    (hd : 1 ≤ d) (hm0 : 1 ≤ m₀) (π : RegPartition m c) {μ : QDist (Fin (m * c) → Bool)}
    (hInd : IsDPiWiseIndep π μ d) :
    (probEvent μ (fun x => decide (piWeight π x < m - m₀)) : ℝ) ≤
      (d : ℝ) * (((m : ℝ) * (d : ℝ)) / ((2 : ℝ) ^ c * (m₀ : ℝ))) ^ d := by
  have hq := bn13_lemma5_2_rat hc hm2c hd hm0 π hInd
  have hr : ((probEvent μ (fun x => decide (piWeight π x < m - m₀)) : ℚ) : ℝ) ≤
      (((d : ℚ) * (((m * d : Nat) : ℚ) / ((2 ^ c * m₀ : Nat) : ℚ)) ^ d : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr
  exact hr

/-- **`BN13` Corollary 5.3 (`Bias of π-Symmetric (d, π)-Wise Independent Distributions`):**
Assume `1 ≤ c`, `2 ^ c ≤ m`, `1 ≤ d`, `IsPiSymmetric π μ`, and `IsDPiWiseIndep π μ d`.
Then `bias μ ≤ 2 · (8 √(d m) / (2^c - 1))^d`. -/
theorem bn13_cor5_3 {m c d : Nat} (hc : 1 ≤ c) (hm2c : 2 ^ c ≤ m) (hd : 1 ≤ d)
    (π : RegPartition m c) {μ : QDist (Fin (m * c) → Bool)}
    (hSym : IsPiSymmetric π μ) (hInd : IsDPiWiseIndep π μ d) :
    (bias μ : ℝ) ≤
      2 * ((8 * Real.sqrt ((d : ℝ) * (m : ℝ))) / ((2 : ℝ) ^ c - 1)) ^ d := by
  have h2cm1_pos : (0 : ℝ) < (2 : ℝ) ^ c - 1 := by
    have h2 : 2 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    have : (2 : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast h2
    linarith
  let base : ℝ := (8 * Real.sqrt ((d : ℝ) * (m : ℝ))) / ((2 : ℝ) ^ c - 1)
  by_cases hbase : 1 ≤ base
  · have hb1 : (bias μ : ℝ) ≤ 1 := by exact_mod_cast bias_le_one μ
    have hpow1 : (1 : ℝ) ≤ base ^ d := one_le_pow₀ hbase
    linarith
  · push Not at hbase
    have hm_nat : 0 < m := lt_of_lt_of_le (Nat.pow_pos (by decide)) hm2c
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_nat
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hm_ge2c1 : (2 : ℝ) ^ c - 1 ≤ (m : ℝ) := by
      have : ((2 ^ c : Nat) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2c
      push_cast at this; linarith
    have h8sqrt_lt_m : 8 * Real.sqrt ((d : ℝ) * (m : ℝ)) < (m : ℝ) := by
      have hlt : 8 * Real.sqrt ((d : ℝ) * (m : ℝ)) < (2 : ℝ) ^ c - 1 := by
        rwa [div_lt_one h2cm1_pos] at hbase
      linarith
    have h64dm : 64 * (d : ℝ) * (m : ℝ) < (m : ℝ) ^ 2 := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((d : ℝ) * (m : ℝ))]) h8sqrt_lt_m
      have hsq1 : (8 * Real.sqrt ((d : ℝ) * (m : ℝ))) ^ 2 = 64 * (d : ℝ) * (m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    have h64d_lt_m : 64 * d < m := by
      have : (64 : ℝ) * (d : ℝ) < (m : ℝ) := by nlinarith
      exact_mod_cast this
    let m₀ : Nat := Nat.floor (Real.sqrt ((d : ℝ) * (m : ℝ)))
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt ((d : ℝ) * (m : ℝ)) := by
      rw [Real.one_le_sqrt]
      have : 1 ≤ d * m := Nat.mul_pos hd hm_nat
      exact_mod_cast this
    have hm0_pos : 1 ≤ m₀ := by
      change 1 ≤ Nat.floor (Real.sqrt ((d : ℝ) * (m : ℝ)))
      exact Nat.le_floor (by simpa using h1_le_sqrt)
    have hm0_le_sqrt : (m₀ : ℝ) ≤ Real.sqrt ((d : ℝ) * (m : ℝ)) :=
      Nat.floor_le (by positivity)
    have hm0_half : 2 * m₀ ≤ m := by
      have hlt : (m₀ : ℝ) < (m : ℝ) / 8 := by linarith [hm0_le_sqrt, h8sqrt_lt_m]
      have hlt2 : 8 * m₀ < m := by
        have : (8 : ℝ) * (m₀ : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this
      omega
    have hhalf_sqrt_le_m0 : Real.sqrt ((d : ℝ) * (m : ℝ)) / 2 ≤ (m₀ : ℝ) := by
      have hlt : Real.sqrt ((d : ℝ) * (m : ℝ)) < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm0_r : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm0_pos
      linarith
    have hm0_sq_div : (m₀ : ℝ) ^ 2 / (m : ℝ) ≤ (d : ℝ) := by
      rw [div_le_iff₀ hm_pos]
      have hsq : (m₀ : ℝ) ^ 2 ≤ Real.sqrt ((d : ℝ) * (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hm0_le_sqrt 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      linarith
    have h4m0 : (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) ≤ (4 : ℝ) ^ d := by
      rw [← Real.rpow_natCast (4 : ℝ) d]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm0_sq_div
    have h2m0_base : (2 * (m₀ : ℝ)) / ((2 : ℝ) ^ c - 1) ≤ base / 4 := by
      calc (2 * (m₀ : ℝ)) / ((2 : ℝ) ^ c - 1)
          ≤ (2 * Real.sqrt ((d : ℝ) * (m : ℝ))) / ((2 : ℝ) ^ c - 1) := by
            exact div_le_div_of_nonneg_right (by linarith [hm0_le_sqrt]) h2cm1_pos.le
        _ = base / 4 := by unfold base; ring
    have hterm1 : ∀ {t : Nat}, d < t → t ≤ m →
        (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) *
          ((2 * (m₀ : ℝ)) / ((2 : ℝ) ^ c - 1)) ^ t ≤ base ^ d := by
      intro t hdt _
      have hbase4 : ((2 * (m₀ : ℝ)) / ((2 : ℝ) ^ c - 1)) ≤ 1 := by linarith [hbase, h2m0_base]
      have hpow_t : ((2 * (m₀ : ℝ)) / ((2 : ℝ) ^ c - 1)) ^ t ≤
          ((2 * (m₀ : ℝ)) / ((2 : ℝ) ^ c - 1)) ^ d :=
        pow_le_pow_of_le_one (by positivity) hbase4 hdt.le
      calc (4 : ℝ) ^ ((m₀ : ℝ) ^ 2 / (m : ℝ)) * ((2 * (m₀ : ℝ)) / ((2 : ℝ) ^ c - 1)) ^ t
          ≤ (4 : ℝ) ^ d * (base / 4) ^ d := by
            refine mul_le_mul h4m0 ?_ (by positivity) (by positivity)
            exact hpow_t.trans (pow_le_pow_left₀ (by positivity) h2m0_base d)
        _ = base ^ d := by rw [div_pow, mul_div_cancel₀ _ (by norm_num)]
    have htail : (probEvent μ (fun x => decide (piWeight π x < m - m₀)) : ℝ) ≤ base ^ d := by
      have hl52 := bn13_lemma5_2 hc hm2c hd hm0_pos π hInd
      have hbase_step : ((m : ℝ) * (d : ℝ)) / ((2 : ℝ) ^ c * (m₀ : ℝ)) ≤ base / 4 := by
        have hden : ((2 : ℝ) ^ c - 1) * (Real.sqrt ((d : ℝ) * (m : ℝ)) / 2) ≤
            (2 : ℝ) ^ c * (m₀ : ℝ) := by
          refine mul_le_mul (by linarith) hhalf_sqrt_le_m0 (by positivity) (by positivity)
        have hdiv : ((m : ℝ) * (d : ℝ)) / ((2 : ℝ) ^ c * (m₀ : ℝ)) ≤
            ((m : ℝ) * (d : ℝ)) / (((2 : ℝ) ^ c - 1) * (Real.sqrt ((d : ℝ) * (m : ℝ)) / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        refine hdiv.trans_eq ?_
        have hrt : (m : ℝ) * (d : ℝ) = Real.sqrt ((d : ℝ) * (m : ℝ)) * Real.sqrt ((d : ℝ) * (m : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]; ring
        have hsne : Real.sqrt ((d : ℝ) * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        unfold base
        rw [hrt]
        field_simp [h2cm1_pos.ne', hsne]
        ring
      have hd_le_2pow : (d : ℝ) ≤ (2 : ℝ) ^ d := by
        have : d ≤ 2 ^ d := Nat.lt_pow_self (by decide : 1 < 2) |>.le
        exact_mod_cast this
      have hbase_nn : 0 ≤ base := by positivity
      calc (probEvent μ (fun x => decide (piWeight π x < m - m₀)) : ℝ)
          ≤ (d : ℝ) * (((m : ℝ) * (d : ℝ)) / ((2 : ℝ) ^ c * (m₀ : ℝ))) ^ d := hl52
        _ ≤ (2 : ℝ) ^ d * (base / 4) ^ d :=
            mul_le_mul hd_le_2pow (pow_le_pow_left₀ (by positivity) hbase_step d)
              (by positivity) (by positivity)
        _ = (base / 2) ^ d := by rw [← mul_pow]; congr 1; ring
        _ ≤ base ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
    have hbias_bound : ∀ z : Fin (m * c) → Bool, z ≠ (fun _ => false) →
        (|biasAt μ z| : ℝ) ≤ 2 * base ^ d := by
      intro z hz
      let t := piWeight π z
      by_cases htd : t ≤ d
      · have h0 : biasAt μ z = 0 :=
          (isDPiWiseIndep_iff_biasAt_eq_zero π μ d).mp hInd z hz htd
        rw [h0, Rat.cast_zero, abs_zero]
        positivity
      · have hdt : d < t := Nat.lt_of_not_ge htd
        have htm : t ≤ m := piWeight_le π z
        have hcor := bn13_cor4_3 hc π hSym z
        have hexp_eq : (biasAt μ z : ℝ) =
            ∑ w : Fin (m + 1), ((inducedWeightDist π μ).p w : ℝ) * (krawtchouk m c t w.1 : ℝ) := by
          rw [hcor]
          unfold expect
          push_cast
          rfl
        rw [hexp_eq]
        have hsplit : (∑ w : Fin (m + 1), |((inducedWeightDist π μ).p w : ℝ)| *
            |(krawtchouk m c t w.1 : ℝ)|) =
            (∑ w : Fin (m + 1), if w.1 < m - m₀ then
              ((inducedWeightDist π μ).p w : ℝ) * |(krawtchouk m c t w.1 : ℝ)| else 0) +
            (∑ w : Fin (m + 1), if m - m₀ ≤ w.1 then
              ((inducedWeightDist π μ).p w : ℝ) * |(krawtchouk m c t w.1 : ℝ)| else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [abs_of_nonneg (by exact_mod_cast (inducedWeightDist π μ).nonneg w)]
          by_cases hlt : w.1 < m - m₀
          · have hn : ¬ (m - m₀ ≤ w.1) := by omega
            simp [hlt, hn]
          · have hn : m - m₀ ≤ w.1 := by omega
            simp [hlt, hn]
        have hpart1 : (∑ w : Fin (m + 1), if w.1 < m - m₀ then
            ((inducedWeightDist π μ).p w : ℝ) * |(krawtchouk m c t w.1 : ℝ)| else 0) ≤ base ^ d := by
          calc (∑ w : Fin (m + 1), if w.1 < m - m₀ then
                ((inducedWeightDist π μ).p w : ℝ) * |(krawtchouk m c t w.1 : ℝ)| else 0)
              ≤ ∑ w : Fin (m + 1), if w.1 < m - m₀ then
                  ((inducedWeightDist π μ).p w : ℝ) else 0 := by
                refine Finset.sum_le_sum fun w _ => ?_
                split_ifs
                · have hle1 : |(krawtchouk m c t w.1 : ℝ)| ≤ 1 := by
                    exact_mod_cast krawtchouk_abs_le_one hc htm (Nat.le_of_lt_succ w.isLt)
                  have hnn : (0 : ℝ) ≤ ((inducedWeightDist π μ).p w : ℝ) := by
                    exact_mod_cast (inducedWeightDist π μ).nonneg w
                  nlinarith
                · exact le_rfl
            _ = (probEvent μ (fun x => decide (piWeight π x < m - m₀)) : ℝ) := by
                have hprob_eq : probEvent μ (fun x => decide (piWeight π x < m - m₀)) =
                    ∑ w : Fin (m + 1), if w.1 < m - m₀ then (inducedWeightDist π μ).p w else 0 := by
                  unfold probEvent inducedWeightDist mapDist
                  dsimp only
                  rw [← Finset.sum_fiberwise_of_maps_to (g := piWeightFin π)
                    (s := (Finset.univ : Finset (Fin (m * c) → Bool)))
                    (t := (Finset.univ : Finset (Fin (m + 1)))) (fun _ _ => Finset.mem_univ _)]
                  refine Finset.sum_congr rfl fun w _ => ?_
                  by_cases hlt : w.1 < m - m₀
                  · simp only [hlt, ↓reduceIte]
                    have hs : (∑ x ∈ Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeightFin π x = w),
                        if decide (piWeight π x < m - m₀) = true then μ.p x else 0) =
                        ∑ x ∈ Finset.univ.filter (fun x : Fin (m * c) → Bool => piWeightFin π x = w),
                          μ.p x :=
                      Finset.sum_congr rfl fun x hx => by
                        have hxw : piWeightFin π x = w := (Finset.mem_filter.mp hx).2
                        have hx' : piWeight π x < m - m₀ := by
                          change (piWeightFin π x).1 < m - m₀
                          rw [hxw]; exact hlt
                        simp [hx']
                    rw [hs, Finset.sum_filter]
                  · simp only [hlt, ↓reduceIte]
                    refine Finset.sum_eq_zero fun x hx => ?_
                    have hxw : piWeightFin π x = w := (Finset.mem_filter.mp hx).2
                    have hnot : ¬ (piWeight π x < m - m₀) := by
                      change ¬ ((piWeightFin π x).1 < m - m₀)
                      rw [hxw]; exact hlt
                    simp [hnot]
                have hpush : ((∑ w : Fin (m + 1),
                    if w.1 < m - m₀ then (inducedWeightDist π μ).p w else 0 : ℚ) : ℝ) =
                    ∑ w : Fin (m + 1), if w.1 < m - m₀ then
                      ((inducedWeightDist π μ).p w : ℝ) else 0 := by
                  rw [Rat.cast_sum]
                  refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
                rw [← hpush]
                exact_mod_cast hprob_eq.symm
            _ ≤ base ^ d := htail
        have hpart2 : (∑ w : Fin (m + 1), if m - m₀ ≤ w.1 then
            ((inducedWeightDist π μ).p w : ℝ) * |(krawtchouk m c t w.1 : ℝ)| else 0) ≤ base ^ d := by
          calc (∑ w : Fin (m + 1), if m - m₀ ≤ w.1 then
                ((inducedWeightDist π μ).p w : ℝ) * |(krawtchouk m c t w.1 : ℝ)| else 0)
              ≤ ∑ w : Fin (m + 1), ((inducedWeightDist π μ).p w : ℝ) * base ^ d := by
                refine Finset.sum_le_sum fun w _ => ?_
                have hnn : (0 : ℝ) ≤ ((inducedWeightDist π μ).p w : ℝ) := by
                  exact_mod_cast (inducedWeightDist π μ).nonneg w
                split_ifs with hlo
                · refine mul_le_mul_of_nonneg_left ?_ hnn
                  exact (bn13_lemma5_1 hc hm2c hm0_pos hm0_half (by omega) htm hlo
                    (Nat.le_of_lt_succ w.isLt)).trans (hterm1 hdt htm)
                · exact mul_nonneg hnn (by positivity)
            _ = base ^ d := by
                rw [← Finset.sum_mul]
                have hsum1 : ∑ w : Fin (m + 1), ((inducedWeightDist π μ).p w : ℝ) = 1 := by
                  exact_mod_cast (inducedWeightDist π μ).sum_one
                rw [hsum1, one_mul]
        calc |(∑ w : Fin (m + 1), ((inducedWeightDist π μ).p w : ℝ) *
                (krawtchouk m c t w.1 : ℝ))|
            ≤ ∑ w : Fin (m + 1), |((inducedWeightDist π μ).p w : ℝ) *
                (krawtchouk m c t w.1 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ w : Fin (m + 1), |((inducedWeightDist π μ).p w : ℝ)| *
                |(krawtchouk m c t w.1 : ℝ)| := by
              refine Finset.sum_congr rfl fun w _ => abs_mul _ _
          _ ≤ base ^ d + base ^ d := by rw [hsplit]; linarith [hpart1, hpart2]
          _ = 2 * base ^ d := by ring
    unfold bias
    have hsup : ∀ z : Fin (m * c) → Bool,
        ((if z = fun _ => false then (0 : ℚ) else |biasAt μ z| : ℚ) : ℝ) ≤ 2 * base ^ d := by
      intro z
      by_cases hz : z = fun _ => false
      · simp only [hz, ↓reduceIte, Rat.cast_zero]; positivity
      · simp only [hz, ↓reduceIte]; rw [Rat.cast_abs]; exact hbias_bound z hz
    have hsup_q : ∃ z : Fin (m * c) → Bool,
        Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩
          (fun z => if z = fun _ => false then (0 : ℚ) else |biasAt μ z|) =
          if z = fun _ => false then (0 : ℚ) else |biasAt μ z| :=
      Finset.exists_mem_eq_sup' ⟨fun _ => false, Finset.mem_univ _⟩ _ |>.imp fun z ⟨_, hz⟩ => hz
    obtain ⟨zmax, hzmax⟩ := hsup_q
    rw [hzmax]
    exact hsup zmax

end KrawtchoukAndReduction

end PNP.BN13KrawtchoukSymmetrizationCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS22ClubbingAndBinomialCore
import PNP.ArithmeticFormulaCentroidBalancingCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kush–Saraf '22 Set-Multilinear Formula Lower Bounds: Bounded Depth (`Theorem 9`) & Unbounded Depth (`Theorem 12`)

This module formalizes the complete set-multilinear formula lower-bound tower of Deepanshu Kush and
Shubhangi Saraf (*Improved Low-Depth Set-Multilinear Circuit Lower Bounds*, *CCC '22*, LIPIcs
Vol. 234, pp. 38:1–38:17, `doi:10.4230/LIPIcs.CCC.2022.38`, preprint `arXiv:2205.00611`,
`doi:10.48550/arXiv.2205.00611`) over arbitrary fields `[Field F]`:

1. **Unconditional Bounded-Depth Concentration (`ks22_boundedDepth_relRank_ub`, `Lemma 10`):**
   Proves `(signProb d ...) ^ (12 * Δ) * |S| ^ (rootFloor |S| Δ) ≤ F₀.size ^ (12 * Δ)` across
   **all `Δ ≥ 1`** and **all `S` with `2 ≤ |S|`** using pure-`ℚ` root-free binomial–Minkowski
   aggregation (`rat_sum_pow_le_of_mul_pow`) and Type-1 / Type-2 recursion.
2. **Bounded-Depth Set-Multilinear Lower Bound (`ks22_nw_boundedDepth_formula_lb`, `Theorem 9`):**
   Under `48 * Δ ≤ rootFloor (2 * n') Δ` (`[P2-KS22-CATCH-1]`) and `2 * n' ≤ 4 ^ k`, proves
   `(2 * n') ^ (rootFloor (2 * n') Δ / (48 * Δ)) < F₀.size` for any well-formed `SetMultilinFormula`
   of product-depth `≤ Δ` computing `nwPolyGF2`, plus a tree-DAG `SetMultilinAlgCircuit` corollary.
3. **Saptharishi Centroid Product Lemma (`ks22_product_lemma`, `Lemma 13`):**
   Decomposes any well-formed `BinSetMultilinFormula` into `≤ F.leafSize` summands of disjoint
   products obeying `CentroidProductTerm`, alongside the general
   `ArithmeticFormulaCentroidBalancingCore.balanceFormula` bridge (`ks22_arithFormula_centroid_bridge`).
4. **Repaired Unbounded-Depth Concentration & Lower Bound (`ks22_claim15_first_quarter_concentration`,
   `ks22_unbounded_relRank_ub`, `ks22_nw_unbounded_setMultilin_formula_lb`, `Theorem 12`):**
   Replaces the false `3ℓ/4` claim (`[KS22-E4]`) with the first-quarter `⌊ℓ/4⌋` invariant and
   `(Nat.log 2 d) / 100` weight threshold (`256 ≤ Nat.log 2 d`), establishing
   `(2 * n') ^ (Nat.log 2 (2 * n') / 240) < F.size` for unbounded-depth `BinSetMultilinFormula`,
   n-ary `SetMultilinFormula`, and `AlgIsTreeDAG` `SetMultilinAlgCircuit`s, together with kernel
   counterexamples to all four literature errata (`[KS22-E1..E4]`).
-/

set_option autoImplicit false

namespace PNP.KS22SetMultilinearFormulaLBTheorem

open PNP.LSTSetMultilinearImbalancedCore
open PNP.KS22NWSetMultilinearCore
open PNP.KS22ClubbingAndBinomialCore
open PNP.ArithmeticFormulaCentroidBalancingCore

/-! ## Section 1: Bounded-Depth Relative-Rank Concentration (`Lemma 10`) -/

/-- Constant-to-sign word `natAbs` preservation for rewording `SetMultilinFormula`s. -/
theorem constWord_to_wordOfSign_natAbs (d k : Nat) (σ : Fin d → Bool) (i : Fin d) :
    (constWord d k i).natAbs = (wordOfSign k σ i).natAbs :=
  (constWord_natAbs d k i).trans (wordOfSign_natAbs k σ i).symm

/-- Relation between `signedWeight (wordOfSign k σ) B` and `signSum σ B`. -/
theorem signedWeight_wordOfSign {d k : Nat} (σ : Fin d → Bool) (B : Finset (Fin d)) :
    signedWeight (wordOfSign k σ) B = (k : Int) * signSum σ B := by
  unfold signedWeight signSum wordOfSign
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases σ i <;> simp

/-- Absolute-value relation `(signedWeight (wordOfSign k σ) B).natAbs = k * (signSum σ B).natAbs`. -/
theorem natAbs_signedWeight_wordOfSign {d k : Nat} (σ : Fin d → Bool) (B : Finset (Fin d)) :
    (signedWeight (wordOfSign k σ) B).natAbs = k * (signSum σ B).natAbs := by
  rw [signedWeight_wordOfSign, Int.natAbs_mul]
  rfl

-- Two-term pure-`ℚ` root-free Minkowski power aggregation.
private theorem rat_add_pow_le_of_mul_pow {p₁ p₂ c₁ c₂ A : ℚ} {m : Nat} (hm : 1 ≤ m)
    (hA : 0 ≤ A) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : p₁ ^ m * A ≤ c₁ ^ m) (h₂ : p₂ ^ m * A ≤ c₂ ^ m) :
    (p₁ + p₂) ^ m * A ≤ (c₁ + c₂) ^ m := by
  rw [add_pow p₁ p₂ m, add_pow c₁ c₂ m, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hm_split : j + (m - j) = m := Nat.add_sub_cancel' hj_le
  have hterm : p₁ ^ j * p₂ ^ (m - j) * A ≤ c₁ ^ j * c₂ ^ (m - j) := by
    refine le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (by positivity) ?_
    calc
      (p₁ ^ j * p₂ ^ (m - j) * A) ^ m
          = (p₁ ^ j) ^ m * (p₂ ^ (m - j)) ^ m * A ^ m := by rw [mul_pow, mul_pow]
      _ = (p₁ ^ m) ^ j * (p₂ ^ m) ^ (m - j) * (A ^ j * A ^ (m - j)) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j m, mul_comm (m - j) m]
          have hA_split : A ^ m = A ^ j * A ^ (m - j) := by
            conv_lhs => rw [← hm_split, pow_add]
          rw [hA_split]
      _ = (p₁ ^ m * A) ^ j * (p₂ ^ m * A) ^ (m - j) := by rw [mul_pow, mul_pow]; ring
      _ ≤ (c₁ ^ m) ^ j * (c₂ ^ m) ^ (m - j) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ j)
            (pow_le_pow_left₀ (by positivity) h₂ (m - j)) (by positivity) (by positivity)
      _ = (c₁ ^ j * c₂ ^ (m - j)) ^ m := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm m j, mul_comm m (m - j)]
  calc
    p₁ ^ j * p₂ ^ (m - j) * (Nat.choose m j : ℚ) * A
        = (p₁ ^ j * p₂ ^ (m - j) * A) * (Nat.choose m j : ℚ) := by ring
    _ ≤ (c₁ ^ j * c₂ ^ (m - j)) * (Nat.choose m j : ℚ) :=
        mul_le_mul_of_nonneg_right hterm (by positivity)

/-- Pure-`ℚ` root-free finite-list Hölder/Minkowski inequality:
if `p x ^ m * A ≤ c x ^ m` for every `x ∈ s` (`1 ≤ m`, `0 ≤ A`), then
`(s.map p).sum ^ m * A ≤ (s.map c).sum ^ m`. -/
theorem rat_sum_pow_le_of_mul_pow {ι : Type} (s : List ι) (p c : ι → ℚ) (A : ℚ) {m : Nat}
    (hm : 1 ≤ m) (hA : 0 ≤ A) (hp : ∀ x ∈ s, 0 ≤ p x) (hc : ∀ x ∈ s, 0 ≤ c x)
    (hbound : ∀ x ∈ s, p x ^ m * A ≤ c x ^ m) :
    (s.map p).sum ^ m * A ≤ (s.map c).sum ^ m := by
  induction s with
  | nil => simp [zero_pow (by omega : m ≠ 0)]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hsum_p : 0 ≤ (xs.map p).sum := List.sum_nonneg fun y hy => by
        rw [List.mem_map] at hy
        rcases hy with ⟨z, hz, rfl⟩
        exact hp z (List.mem_cons_of_mem x hz)
      have hsum_c : 0 ≤ (xs.map c).sum := List.sum_nonneg fun y hy => by
        rw [List.mem_map] at hy
        rcases hy with ⟨z, hz, rfl⟩
        exact hc z (List.mem_cons_of_mem x hz)
      exact rat_add_pow_le_of_mul_pow hm hA (hp x List.mem_cons_self) hsum_p
        (hc x List.mem_cons_self) hsum_c (hbound x List.mem_cons_self)
        (ih (fun z hz => hp z (List.mem_cons_of_mem x hz))
          (fun z hz => hc z (List.mem_cons_of_mem x hz))
          (fun z hz => hbound z (List.mem_cons_of_mem x hz)))

-- Relates the sum over a mapped `List` in `ℚ` to a `Fin l.length` indexed sum.
private theorem list_sum_map_eq_sum_fin_rat {α : Type} (l : List α) (f : α → ℚ) :
    (l.map f).sum = ∑ j : Fin l.length, f l[j] := by
  induction l with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
      congr 1

-- Union bound of `signProb` over a finite `List` of sub-events.
private theorem signProb_le_list_sum {α : Type} (xs : List α) {d : Nat}
    (E : α → (Fin d → Bool) → Prop) (P : (Fin d → Bool) → Prop)
    (hcov : ∀ σ, P σ → ∃ x ∈ xs, E x σ) :
    signProb d P ≤ (xs.map fun x => signProb d (E x)).sum := by
  have hfin : ∀ σ, P σ → ∃ j ∈ (Finset.univ : Finset (Fin xs.length)), E xs[j] σ := by
    intro σ hσ
    rcases hcov σ hσ with ⟨x, hx, hEx⟩
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, hEx⟩
  calc
    signProb d P ≤ ∑ j ∈ (Finset.univ : Finset (Fin xs.length)), signProb d (E xs[j]) :=
      signProb_le_sum_finset Finset.univ (fun j : Fin xs.length => E xs[j]) P hfin
    _ = (xs.map fun x => signProb d (E x)).sum :=
      (list_sum_map_eq_sum_fin_rat xs fun x => signProb d (E x)).symm

-- Sum-over-list subadditivity of `evalImbalancedRelRank`.
private theorem evalImbalancedRelRank_list_sum_le (F : Type) [Field F] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (fs : List (MvPolynomial (WordVar w) F)) :
    evalImbalancedRelRank F w S fs.sum ≤ (fs.map fun f => evalImbalancedRelRank F w S f).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (evalImbalancedRelRank_add_le F w S f fs.sum).trans (add_le_add le_rfl ih)

-- Product of a pairwise-disjoint list of `SetMultilinFormula`s is set-multilinear on `foldr`.
private theorem list_prod_isSetMultilinearOn (F : Type) [CommSemiring F] {d : Nat} {w : WordSig d} :
    ∀ (gs : List (SetMultilinFormula F w)),
      (∀ g ∈ gs, g.WellFormed) →
      gs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) →
      IsSetMultilinearOn w (gs.foldr (fun f acc => f.blockSet ∪ acc) ∅)
        (gs.map SetMultilinFormula.eval).prod
  | [], _, _ => by
      simpa [MvPolynomial.C_1] using isSetMultilinearOn_C (R := F) w (1 : F)
  | g :: gs, hWF, hpw => by
      have hpw' := List.pairwise_cons.mp hpw
      have hdisj : Disjoint g.blockSet (gs.foldr (fun f acc => f.blockSet ∪ acc) ∅) := by
        have hfold : ∀ (ls : List (SetMultilinFormula F w)),
            (∀ x ∈ ls, Disjoint g.blockSet x.blockSet) →
            Disjoint g.blockSet (ls.foldr (fun f acc => f.blockSet ∪ acc) ∅) := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons y ys ihy =>
              simp only [List.foldr_cons]
              exact Finset.disjoint_union_right.mpr
                ⟨hls y List.mem_cons_self, ihy fun z hz => hls z (List.mem_cons_of_mem y hz)⟩
        exact hfold gs hpw'.1
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      exact isSetMultilinearOn_mul hdisj
        (g.eval_isSetMultilinearOn (hWF g List.mem_cons_self))
        (list_prod_isSetMultilinearOn F gs (fun x hx => hWF x (List.mem_cons_of_mem g hx)) hpw'.2)

-- Relative-rank bounds across a list product: both single-factor domination and imbalance decay.
private theorem relRank_list_prod_bounds (F : Type) [Field F] {d : Nat} {w : WordSig d}
    (hw : IsNonzeroWord w) :
    ∀ (gs : List (SetMultilinFormula F w)),
      (∀ g ∈ gs, g.WellFormed) →
      gs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) →
      (∀ g₁ ∈ gs,
        evalImbalancedRelRank F w (gs.foldr (fun f acc => f.blockSet ∪ acc) ∅)
          (gs.map SetMultilinFormula.eval).prod ≤
        evalImbalancedRelRank F w g₁.blockSet g₁.eval) ∧
      evalImbalancedRelRank F w (gs.foldr (fun f acc => f.blockSet ∪ acc) ∅)
        (gs.map SetMultilinFormula.eval).prod ≤
          (1 / 2 : ℚ) ^ (gs.map fun g => (signedWeight w g.blockSet).natAbs).sum
  | [], _, _ => by
      refine ⟨fun _ hm => by simp at hm, ?_⟩
      simp only [List.foldr_nil, List.map_nil, List.prod_nil, List.sum_nil, pow_zero]
      exact evalImbalancedRelRank_le_one F hw ∅ 1
  | g :: gs, hWF, hpw => by
      have hpw' := List.pairwise_cons.mp hpw
      have hgWF := hWF g List.mem_cons_self
      have hgsWF : ∀ x ∈ gs, x.WellFormed := fun x hx => hWF x (List.mem_cons_of_mem g hx)
      have hih := relRank_list_prod_bounds F hw gs hgsWF hpw'.2
      have hdisj : Disjoint g.blockSet (gs.foldr (fun f acc => f.blockSet ∪ acc) ∅) := by
        have hfold : ∀ (ls : List (SetMultilinFormula F w)),
            (∀ x ∈ ls, Disjoint g.blockSet x.blockSet) →
            Disjoint g.blockSet (ls.foldr (fun f acc => f.blockSet ∪ acc) ∅) := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons y ys ihy =>
              simp only [List.foldr_cons]
              exact Finset.disjoint_union_right.mpr
                ⟨hls y List.mem_cons_self, ihy fun z hz => hls z (List.mem_cons_of_mem y hz)⟩
        exact hfold gs hpw'.1
      have hmul :
          evalImbalancedRelRank F w (g.blockSet ∪ gs.foldr (fun f acc => f.blockSet ∪ acc) ∅)
            (g.eval * (gs.map SetMultilinFormula.eval).prod) ≤
          evalImbalancedRelRank F w g.blockSet g.eval *
            evalImbalancedRelRank F w (gs.foldr (fun f acc => f.blockSet ∪ acc) ∅)
              (gs.map SetMultilinFormula.eval).prod :=
        evalImbalancedRelRank_mul_le F hdisj (g.eval_isSetMultilinearOn hgWF)
          (list_prod_isSetMultilinearOn F gs hgsWF hpw'.2)
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨fun g₁ hg₁ => ?_, ?_⟩
      · rcases List.mem_cons.mp hg₁ with rfl | hg₁'
        · exact hmul.trans (mul_le_of_le_one_right (evalImbalancedRelRank_nonneg F w _ _)
            (evalImbalancedRelRank_le_one F hw _ _))
        · refine hmul.trans (le_trans (mul_le_of_le_one_left (evalImbalancedRelRank_nonneg F w _ _)
            (evalImbalancedRelRank_le_one F hw _ _)) (hih.1 g₁ hg₁'))
      · have hg_imb : evalImbalancedRelRank F w g.blockSet g.eval ≤
            (1 / 2 : ℚ) ^ (signedWeight w g.blockSet).natAbs :=
          evalImbalancedRelRank_le_imbalance F hw g.blockSet g.eval
        calc
          evalImbalancedRelRank F w (g.blockSet ∪ gs.foldr (fun f acc => f.blockSet ∪ acc) ∅)
              (g.eval * (gs.map SetMultilinFormula.eval).prod)
              ≤ evalImbalancedRelRank F w g.blockSet g.eval *
                  evalImbalancedRelRank F w (gs.foldr (fun f acc => f.blockSet ∪ acc) ∅)
                    (gs.map SetMultilinFormula.eval).prod := hmul
          _ ≤ (1 / 2 : ℚ) ^ (signedWeight w g.blockSet).natAbs *
                (1 / 2 : ℚ) ^ (gs.map fun x => (signedWeight w x.blockSet).natAbs).sum :=
              mul_le_mul hg_imb hih.2 (evalImbalancedRelRank_nonneg F w _ _) (by positivity)
          _ = (1 / 2 : ℚ) ^ ((signedWeight w g.blockSet).natAbs +
                (gs.map fun x => (signedWeight w x.blockSet).natAbs).sum) := by
              rw [← pow_add]

/-- Relative rank of a `SetMultilinFormula F (constWord d k)` evaluated at sign assignment `σ`. -/
noncomputable def relrkAt (F : Type) [Field F] {d k : Nat}
    (G : SetMultilinFormula F (constWord d k)) (σ : Fin d → Bool) : ℚ :=
  evalImbalancedRelRank F (wordOfSign k σ) G.blockSet
    (G.reword (constWord_to_wordOfSign_natAbs d k σ)).eval

-- `relrkAt` is always nonnegative.
private theorem relrkAt_nonneg (F : Type) [Field F] {d k : Nat}
    (G : SetMultilinFormula F (constWord d k)) (σ : Fin d → Bool) :
    0 ≤ relrkAt F G σ :=
  evalImbalancedRelRank_nonneg F (wordOfSign k σ) _ _

-- Subadditivity of `relrkAt` over `unfoldLinear`.
private theorem relrkAt_le_unfoldLinear_sum (F : Type) [Field F] {d k : Nat}
    (F₀ : SetMultilinFormula F (constWord d k)) (hWF : F₀.WellFormed) (σ : Fin d → Bool) :
    relrkAt F F₀ σ ≤ (F₀.unfoldLinear.map fun p => relrkAt F p.2 σ).sum := by
  let h := constWord_to_wordOfSign_natAbs d k σ
  have hmap : ∀ (ls : List (F × SetMultilinFormula F (constWord d k))),
      rewordPoly h (ls.map fun p => p.1 • p.2.eval).sum =
        (ls.map fun p => p.1 • (p.2.reword h).eval).sum := by
    intro ls
    induction ls with
    | nil => simp [rewordPoly]
    | cons p ps ih =>
        have hsm : rewordPoly h (p.1 • p.2.eval) = p.1 • (p.2.reword h).eval := by
          rw [p.2.reword_eval h]
          unfold rewordPoly
          rw [map_smul]
        simp only [List.map_cons, List.sum_cons]
        change rewordPoly h (p.1 • p.2.eval + (ps.map fun q => q.1 • q.2.eval).sum) = _
        have hadd : rewordPoly h (p.1 • p.2.eval + (ps.map fun q => q.1 • q.2.eval).sum) =
            rewordPoly h (p.1 • p.2.eval) + rewordPoly h (ps.map fun q => q.1 • q.2.eval).sum := by
          unfold rewordPoly; exact map_add _ _ _
        rw [hadd, hsm, ih]
  have heval : (F₀.reword h).eval =
      (F₀.unfoldLinear.map fun p => p.1 • (p.2.reword h).eval).sum := by
    rw [F₀.reword_eval h, F₀.unfoldLinear_eval]
    exact hmap F₀.unfoldLinear
  have hsum_list : ∀ (ps : List (F × SetMultilinFormula F (constWord d k))),
      (∀ p ∈ ps, p.2.blockSet = F₀.blockSet) →
      (ps.map fun p =>
        evalImbalancedRelRank F (wordOfSign k σ) F₀.blockSet (p.1 • (p.2.reword h).eval)).sum ≤
        (ps.map fun p => relrkAt F p.2 σ).sum := by
    intro ps hps
    induction ps with
    | nil => simp
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        have hp_eq := hps p List.mem_cons_self
        have hle1 : evalImbalancedRelRank F (wordOfSign k σ) F₀.blockSet
              (p.1 • (p.2.reword h).eval) ≤ relrkAt F p.2 σ := by
          unfold relrkAt
          rw [← hp_eq]
          exact evalImbalancedRelRank_smul_le F (wordOfSign k σ) p.2.blockSet p.1 _
        exact add_le_add hle1 (ih fun q hq => hps q (List.mem_cons_of_mem p hq))
  unfold relrkAt at hsum_list ⊢
  rw [heval]
  refine (evalImbalancedRelRank_list_sum_le F (wordOfSign k σ) F₀.blockSet _).trans ?_
  rw [List.map_map]
  exact hsum_list F₀.unfoldLinear fun p hp =>
    (F₀.unfoldLinear_mem_spec hWF hp).2.1

-- Helper extracting `f.prodDepth < (.prod S fs).prodDepth` from list membership.
private theorem prodDepth_lt_prod_of_mem {R : Type} {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (fs : List (SetMultilinFormula R w))
    {f : SetMultilinFormula R w} (hf : f ∈ fs) :
    f.prodDepth < (SetMultilinFormula.prod S fs).prodDepth := by
  have hfold : ∀ (ls : List (SetMultilinFormula R w)), f ∈ ls →
      f.prodDepth ≤ ls.foldr (fun x m => max x.prodDepth m) 0 := by
    intro ls hls
    induction ls with
    | nil => nomatch hls
    | cons x xs ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hls with rfl | hxs
        · exact le_max_left _ _
        · exact le_trans (ih hxs) (le_max_right _ _)
  have h1 := hfold fs hf
  simp only [SetMultilinFormula.prodDepth]
  omega

-- Helper extracting `f.size ≤ (.prod S fs).size` from list membership.
private theorem size_le_prod_of_mem {R : Type} {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (fs : List (SetMultilinFormula R w))
    {f : SetMultilinFormula R w} (hf : f ∈ fs) :
    f.size ≤ (SetMultilinFormula.prod S fs).size := by
  have hsum : ∀ (ls : List (SetMultilinFormula R w)), f ∈ ls →
      f.size ≤ (ls.map SetMultilinFormula.size).sum := by
    intro ls hls
    induction ls with
    | nil => nomatch hls
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hls with rfl | hxs
        · omega
        · have := ih hxs; omega
  have h1 := hsum fs hf
  simp only [SetMultilinFormula.size]
  omega

-- Cardinality of disjoint foldr union equals sum of cardinalities.
private theorem card_foldr_union_eq_sum {α : Type} [DecidableEq α] :
    ∀ (ps : List (Finset α)), ps.Pairwise Disjoint →
      (ps.foldr (· ∪ ·) ∅).card = (ps.map Finset.card).sum
  | [], _ => by simp
  | A :: ps, hpw => by
      have hpw' := List.pairwise_cons.mp hpw
      have hdisj : Disjoint A (ps.foldr (· ∪ ·) ∅) := by
        have hfold : ∀ (ls : List (Finset α)), (∀ B ∈ ls, Disjoint A B) →
            Disjoint A (ls.foldr (· ∪ ·) ∅) := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons X xs ih =>
              simp only [List.foldr_cons]
              exact Finset.disjoint_union_right.mpr
                ⟨hls X List.mem_cons_self, ih fun Y hY => hls Y (List.mem_cons_of_mem X hY)⟩
        exact hfold ps hpw'.1
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [Finset.card_union_of_disjoint hdisj, card_foldr_union_eq_sum ps hpw'.2]

-- Pairwise disjointness across mapped `blockSet`s under `reword`.
private theorem pairwise_disjoint_map_reword {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) :
    ∀ (ls : List (SetMultilinFormula R w₁)),
      ls.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) →
      (ls.map (SetMultilinFormula.reword h)).Pairwise (fun a b => Disjoint a.blockSet b.blockSet)
  | [], _ => by simp
  | x :: xs, hpw => by
      have hpw' := List.pairwise_cons.mp hpw
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun y hy => ?_, pairwise_disjoint_map_reword h xs hpw'.2⟩
      rw [List.mem_map] at hy
      rcases hy with ⟨z, hz, rfl⟩
      rw [x.reword_blockSet, z.reword_blockSet]
      exact hpw'.1 z hz

-- Foldr union of `reword` equals original `foldr` union.
private theorem foldr_union_reword {R : Type} {d : Nat} {w₁ w₂ : WordSig d}
    (h : ∀ i, (w₁ i).natAbs = (w₂ i).natAbs) :
    ∀ (ls : List (SetMultilinFormula R w₁)),
      (ls.map (SetMultilinFormula.reword h)).foldr (fun f acc => f.blockSet ∪ acc) ∅ =
        ls.foldr (fun f acc => f.blockSet ∪ acc) ∅
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.foldr_cons]
      rw [x.reword_blockSet, foldr_union_reword h xs]

-- `(signSum σ B).natAbs = 1` when `B.card = 1`.
private theorem natAbs_signSum_card_eq_one {d : Nat} (σ : Fin d → Bool) {B : Finset (Fin d)}
    (hB : B.card = 1) : (signSum σ B).natAbs = 1 := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hB
  unfold signSum
  simp only [Finset.sum_singleton]
  cases σ i <;> decide

-- Core single-product `prodDepth ≤ 1` decay: `relrkAt F g σ ≤ (1/2)^(k * |S|)` everywhere.
private theorem relrkAt_prodDepth_one_le (F : Type) [Field F] {d k : Nat} (hk : 1 ≤ k)
    {S : Finset (Fin d)} {fs : List (SetMultilinFormula F (constWord d k))}
    (hgWF : (SetMultilinFormula.prod S fs).WellFormed)
    (hgpd : (SetMultilinFormula.prod S fs).prodDepth ≤ 1)
    (σ : Fin d → Bool) :
    relrkAt F (SetMultilinFormula.prod S fs) σ ≤ (1 / 2 : ℚ) ^ (k * S.card) := by
  have hnz := wordOfSign_isNonzero (d := d) hk σ
  simp only [SetMultilinFormula.WellFormed] at hgWF
  have hpd0 : ∀ f ∈ fs, f.prodDepth = 0 := fun f hf => by
    have hlt := prodDepth_lt_prod_of_mem S fs hf
    omega
  by_cases hbig : ∃ f ∈ fs, 2 ≤ f.blockSet.card
  · rcases hbig with ⟨f, hf, hcard⟩
    have hf0 : f.eval = 0 :=
      SetMultilinFormula.eval_eq_zero_of_prodDepth_zero (hgWF.1 f hf).1 (hpd0 f hf) hcard
    have hg0 : (SetMultilinFormula.prod S fs).eval = 0 := by
      simp only [SetMultilinFormula.eval]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨f, hf, hf0⟩)
    have hrew0 : ((SetMultilinFormula.prod S fs).reword
        (constWord_to_wordOfSign_natAbs d k σ)).eval = 0 := by
      rw [SetMultilinFormula.reword_eval, hg0]
      simp [rewordPoly]
    unfold relrkAt
    rw [hrew0, evalImbalancedRelRank_zero]
    positivity
  · have hcard1 : ∀ f ∈ fs, f.blockSet.card = 1 := fun f hf => by
      have hpos : 1 ≤ f.blockSet.card := Finset.card_pos.mpr (hgWF.1 f hf).2
      have hle1 : f.blockSet.card ≤ 1 := by
        by_contra hgt
        exact hbig ⟨f, hf, by omega⟩
      omega
    let h := constWord_to_wordOfSign_natAbs d k σ
    let gs := fs.map (SetMultilinFormula.reword h)
    have hgsWF : ∀ y ∈ gs, y.WellFormed := fun y hy => by
      rw [List.mem_map] at hy
      rcases hy with ⟨f, hf, rfl⟩
      exact f.reword_wellFormed h (hgWF.1 f hf).1
    have hpw_gs : gs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) :=
      pairwise_disjoint_map_reword h fs hgWF.2.1
    have hfold_eq : gs.foldr (fun f acc => f.blockSet ∪ acc) ∅ = S :=
      (foldr_union_reword h fs).trans hgWF.2.2
    have hrb := (relRank_list_prod_bounds F hnz gs hgsWF hpw_gs).2
    have hwt_sum : (gs.map fun g => (signedWeight (wordOfSign k σ) g.blockSet).natAbs).sum =
        k * S.card := by
      have h1 : (gs.map fun g => (signedWeight (wordOfSign k σ) g.blockSet).natAbs).sum =
          k * (fs.map fun f => f.blockSet.card).sum := by
        have hsum_gen : ∀ (ls : List (SetMultilinFormula F (constWord d k))),
            (∀ f ∈ ls, f.blockSet.card = 1) →
            (ls.map fun f => (signedWeight (wordOfSign k σ) (f.reword h).blockSet).natAbs).sum =
              k * (ls.map fun f => f.blockSet.card).sum := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons f ls ih =>
              simp only [List.map_cons, List.sum_cons, f.reword_blockSet]
              have hf1 := hls f List.mem_cons_self
              have ih' := ih fun x hx => hls x (List.mem_cons_of_mem f hx)
              rw [natAbs_signedWeight_wordOfSign, natAbs_signSum_card_eq_one σ hf1, hf1, ih']
              ring
        simpa [gs, List.map_map, Function.comp_def] using hsum_gen fs hcard1
      have hpw_bs : (fs.map SetMultilinFormula.blockSet).Pairwise Disjoint := by
        have hpw_gen : ∀ (ls : List (SetMultilinFormula F (constWord d k))),
            ls.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) →
            (ls.map SetMultilinFormula.blockSet).Pairwise Disjoint := by
          intro ls hpw
          induction ls with
          | nil => simp
          | cons f ls ih =>
              have hpw' := List.pairwise_cons.mp hpw
              simp only [List.map_cons, List.pairwise_cons]
              refine ⟨fun B hB => ?_, ih hpw'.2⟩
              rw [List.mem_map] at hB
              rcases hB with ⟨y, hy, rfl⟩
              exact hpw'.1 y hy
        exact hpw_gen fs hgWF.2.1
      have hsum_card : (fs.map fun f => f.blockSet.card).sum = S.card := by
        have hc := card_foldr_union_eq_sum (fs.map SetMultilinFormula.blockSet) hpw_bs
        rw [List.foldr_map, List.map_map] at hc
        change (fs.foldr (fun (f : SetMultilinFormula F (constWord d k)) acc =>
          f.blockSet ∪ acc) ∅).card = (fs.map fun f => f.blockSet.card).sum at hc
        rw [hgWF.2.2] at hc
        exact hc.symm
      rw [h1, hsum_card]
    have hev_eq : ((SetMultilinFormula.prod S fs).reword h).eval =
        (gs.map SetMultilinFormula.eval).prod := by
      simp [gs, SetMultilinFormula.reword, SetMultilinFormula.eval, List.map_map]
    have hrb' : evalImbalancedRelRank F (wordOfSign k σ) S
        (gs.map SetMultilinFormula.eval).prod ≤ (1 / 2 : ℚ) ^ (k * S.card) := by
      rwa [hfold_eq, hwt_sum] at hrb
    unfold relrkAt
    change evalImbalancedRelRank F (wordOfSign k σ) S
        ((SetMultilinFormula.prod S fs).reword h).eval ≤ (1 / 2 : ℚ) ^ (k * S.card)
    rw [hev_eq]
    exact hrb'

-- Product-node case of `Lemma 10` at `Δ = 1`.
private theorem lemma10_delta_one_step (F : Type) [Field F] {d k : Nat} (hk : 1 ≤ k)
    (hd4 : d ≤ 4 ^ k) (F₀ : SetMultilinFormula F (constWord d k)) (hWF : F₀.WellFormed)
    (hpd : F₀.prodDepth ≤ 1) (hS : 2 ≤ F₀.blockSet.card) :
    let r := rootFloor F₀.blockSet.card 1
    signProb d (fun σ =>
      (F₀.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r / 10)) < relrkAt F F₀ σ) ^ 12 *
      (F₀.blockSet.card : ℚ) ^ r ≤
    (F₀.size : ℚ) ^ 12 := by
  set S := F₀.blockSet
  have hr_eq : rootFloor S.card 1 = S.card := by
    apply le_antisymm (rootFloor_le_self S.card (by omega))
    exact (le_rootFloor_iff (by omega)).mpr (by simp)
  rw [hr_eq]
  have hS_le_d : S.card ≤ d := by
    simpa [Finset.card_fin] using Finset.card_le_univ S
  have hS_le_4k : S.card ≤ 4 ^ k := Nat.le_trans hS_le_d hd4
  have hpt : ∀ σ : Fin d → Bool,
      relrkAt F F₀ σ ≤ (F₀.size : ℚ) * (1 / 2 : ℚ) ^ (k * S.card) := by
    intro σ
    have hsum := relrkAt_le_unfoldLinear_sum F F₀ hWF σ
    have hterm : ∀ p ∈ F₀.unfoldLinear, relrkAt F p.2 σ ≤ (1 / 2 : ℚ) ^ (k * S.card) := by
      intro p hp
      have hspec := F₀.unfoldLinear_mem_spec hWF hp
      cases hg : p.2 with
      | const _ =>
          have hbe : p.2.blockSet = ∅ := by rw [hg]; rfl
          have : S.card = 0 := by rw [show S = p.2.blockSet from hspec.2.1.symm, hbe]; simp
          omega
      | var i a =>
          have hbe : p.2.blockSet = {i} := by rw [hg]; rfl
          have : S.card = 1 := by rw [show S = p.2.blockSet from hspec.2.1.symm, hbe]; simp
          omega
      | smul _ _ _ =>
          have hbad := hspec.2.2.2.2
          rw [hg] at hbad
          exact False.elim hbad
      | sum _ _ =>
          have hbad := hspec.2.2.2.2
          rw [hg] at hbad
          exact False.elim hbad
      | prod S' fs =>
          have hS'_eq : S' = S := by
            have hb : p.2.blockSet = S' := by rw [hg]; rfl
            exact hb.symm.trans hspec.2.1
          subst hS'_eq
          have hgWF' : (SetMultilinFormula.prod S fs).WellFormed := by rw [← hg]; exact hspec.1
          have hgpd' : (SetMultilinFormula.prod S fs).prodDepth ≤ 1 := by
            rw [← hg]; exact Nat.le_trans hspec.2.2.1 hpd
          exact relrkAt_prodDepth_one_le F hk hgWF' hgpd' σ
    have hmap_sum : (F₀.unfoldLinear.map fun p => relrkAt F p.2 σ).sum ≤
        (F₀.unfoldLinear.length : ℚ) * (1 / 2 : ℚ) ^ (k * S.card) := by
      have hlen : ∀ (ls : List (F × SetMultilinFormula F (constWord d k))),
          (∀ p ∈ ls, relrkAt F p.2 σ ≤ (1 / 2 : ℚ) ^ (k * S.card)) →
          (ls.map fun p => relrkAt F p.2 σ).sum ≤
            (ls.length : ℚ) * (1 / 2 : ℚ) ^ (k * S.card) := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have h1 := hls x List.mem_cons_self
            have h2 := ih fun y hy => hls y (List.mem_cons_of_mem x hy)
            linarith
      exact hlen F₀.unfoldLinear hterm
    have hlen_sz : F₀.unfoldLinear.length ≤ F₀.size := by
      have h1 : ∀ (ls : List (F × SetMultilinFormula F (constWord d k))),
          ls.length ≤ (ls.map fun p => p.2.size).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons x xs ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have := x.2.one_le_size
            omega
      exact Nat.le_trans (h1 F₀.unfoldLinear) F₀.unfoldLinear_size_sum_le
    refine hsum.trans (hmap_sum.trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_sz) (by positivity)
  by_cases hsm : (F₀.size : ℚ) * (1 / 2 : ℚ) ^ (k * S.card) ≤
      (1 / 2 : ℚ) ^ (k * (S.card / 10))
  · have hsz1 : (1 : ℚ) ≤ (F₀.size : ℚ) := by exact_mod_cast F₀.one_le_size
    have hrhs_le : (1 / 2 : ℚ) ^ (k * (S.card / 10)) ≤
        (F₀.size : ℚ) * (1 / 2 : ℚ) ^ (k * (S.card / 10)) :=
      le_mul_of_one_le_left (by positivity) hsz1
    have hprob0 : signProb d (fun σ =>
        (F₀.size : ℚ) * (1 / 2 : ℚ) ^ (k * (S.card / 10)) < relrkAt F F₀ σ) = 0 := by
      have hle0 : signProb d (fun σ =>
          (F₀.size : ℚ) * (1 / 2 : ℚ) ^ (k * (S.card / 10)) < relrkAt F F₀ σ) ≤ 0 := by
        calc
          signProb d _ ≤ signProb d (fun _ => False) :=
            signProb_mono fun σ hgt => by have := hpt σ; linarith
          _ = 0 := by unfold signProb; simp
      exact le_antisymm hle0 (signProb_nonneg d _)
    dsimp only
    rw [hprob0, zero_pow (by omega), zero_mul]
    exact pow_nonneg (Nat.cast_nonneg _) 12
  · have hgt : (1 / 2 : ℚ) ^ (k * (S.card / 10)) < (F₀.size : ℚ) * (1 / 2 : ℚ) ^ (k * S.card) :=
      lt_of_not_ge hsm
    have hsplit : k * S.card = k * (S.card / 10) + k * (S.card - S.card / 10) := by
      have hdiv : S.card / 10 ≤ S.card := Nat.div_le_self _ _
      rw [← Nat.mul_add, Nat.add_sub_cancel' hdiv]
    have hpow_lt : (2 : ℚ) ^ (k * (S.card - S.card / 10)) < (F₀.size : ℚ) := by
      have hp_tot : (0 : ℚ) < (2 : ℚ) ^ (k * S.card) := by positivity
      have hmul := mul_lt_mul_of_pos_right hgt hp_tot
      have h2eq : (2 : ℚ) ^ (k * S.card) =
          (2 : ℚ) ^ (k * (S.card / 10)) * (2 : ℚ) ^ (k * (S.card - S.card / 10)) := by
        rw [← pow_add, hsplit]
      have h1 : (1 / 2 : ℚ) ^ (k * S.card) * (2 : ℚ) ^ (k * S.card) = 1 := by
        rw [← mul_pow]; norm_num
      have h2 : (1 / 2 : ℚ) ^ (k * (S.card / 10)) * (2 : ℚ) ^ (k * S.card) =
          (2 : ℚ) ^ (k * (S.card - S.card / 10)) := by
        rw [h2eq, ← mul_assoc, ← mul_pow]; norm_num
      rw [h2, mul_assoc, h1, mul_one] at hmul
      exact hmul
    have hS_pow_le : S.card ^ S.card ≤ 2 ^ (2 * k * S.card) := by
      calc
        S.card ^ S.card ≤ (4 ^ k) ^ S.card := Nat.pow_le_pow_left hS_le_4k S.card
        _ = 4 ^ (k * S.card) := by rw [← pow_mul]
        _ = (2 ^ 2) ^ (k * S.card) := by norm_num
        _ = 2 ^ (2 * k * S.card) := by rw [← pow_mul]; ring_nf
    have hexp_le : 2 * k * S.card ≤ 12 * (k * (S.card - S.card / 10)) := by
      have hdiv : 10 * (S.card / 10) ≤ S.card := Nat.mul_div_le S.card 10
      have hdiff : S.card ≤ 6 * (S.card - S.card / 10) := by omega
      nlinarith [Nat.zero_le k]
    have hS_le_F12 : (S.card : ℚ) ^ S.card ≤ (F₀.size : ℚ) ^ 12 := by
      have hq1 : (S.card : ℚ) ^ S.card ≤ (2 : ℚ) ^ (2 * k * S.card) := by exact_mod_cast hS_pow_le
      have hq2 : (2 : ℚ) ^ (2 * k * S.card) ≤ (2 : ℚ) ^ (12 * (k * (S.card - S.card / 10))) :=
        pow_le_pow_right₀ (by norm_num) hexp_le
      have hq3 : (2 : ℚ) ^ (12 * (k * (S.card - S.card / 10))) ≤ (F₀.size : ℚ) ^ 12 := by
        rw [mul_comm 12 _, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (le_of_lt hpow_lt) 12
      exact le_trans hq1 (le_trans hq2 hq3)
    have hprob_le1 : signProb d (fun σ =>
        (F₀.size : ℚ) * (1 / 2 : ℚ) ^ (k * (S.card / 10)) < relrkAt F F₀ σ) ^ 12 ≤ 1 :=
      pow_le_one₀ (signProb_nonneg d _) (signProb_le_one d _)
    calc
      signProb d _ ^ 12 * (S.card : ℚ) ^ S.card
          ≤ 1 * (S.card : ℚ) ^ S.card :=
            mul_le_mul_of_nonneg_right hprob_le1 (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (S.card : ℚ) ^ S.card := one_mul _
      _ ≤ (F₀.size : ℚ) ^ 12 := hS_le_F12

/-- **Kush–Saraf '22 Unconditional Bounded-Depth Relative-Rank Concentration (`Lemma 10`):**
Over every field `[Field F]`, for any `1 ≤ k`, `d ≤ 4 ^ k`, any `1 ≤ Δ`, and any well-formed
`SetMultilinFormula` `F₀` with `F₀.prodDepth ≤ Δ` and `2 ≤ F₀.blockSet.card`, letting
`r = rootFloor F₀.blockSet.card Δ`:
`signProb d (fun σ => (F₀.size : ℚ) * (1/2) ^ (k * (r / 10)) < relrkAt F F₀ σ) ^ (12 * Δ) *
  |F₀.blockSet| ^ r ≤ F₀.size ^ (12 * Δ)`. -/
theorem ks22_boundedDepth_relRank_ub (F : Type) [Field F] {d k : Nat} (hk : 1 ≤ k)
    (hd4 : d ≤ 4 ^ k) :
    ∀ (Δ : Nat), 1 ≤ Δ → ∀ (F₀ : SetMultilinFormula F (constWord d k)),
      F₀.WellFormed → F₀.prodDepth ≤ Δ → 2 ≤ F₀.blockSet.card →
      let r := rootFloor F₀.blockSet.card Δ
      signProb d (fun σ =>
        (F₀.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r / 10)) < relrkAt F F₀ σ) ^ (12 * Δ) *
        (F₀.blockSet.card : ℚ) ^ r ≤
      (F₀.size : ℚ) ^ (12 * Δ) := by
  intro Δ
  induction Δ with
  | zero => intro hΔ; omega
  | succ Δ ih =>
      intro _ F₀ hWF hpd hS
      rcases eq_or_ne Δ 0 with rfl | hΔ0
      · simpa using lemma10_delta_one_step F hk hd4 F₀ hWF hpd hS
      have hΔ : 1 ≤ Δ := Nat.pos_of_ne_zero hΔ0
      set S := F₀.blockSet
      set r := rootFloor S.card (Δ + 1)
      let Bad : SetMultilinFormula F (constWord d k) → (Fin d → Bool) → Prop :=
        fun g σ => (g.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r / 10)) < relrkAt F g σ
      have hcover : ∀ σ, Bad F₀ σ → ∃ p ∈ F₀.unfoldLinear, Bad p.2 σ := by
        intro σ hσ
        by_contra hno
        push Not at hno
        have hsum_le : relrkAt F F₀ σ ≤
            (F₀.unfoldLinear.map fun p => (p.2.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r / 10))).sum := by
          refine (relrkAt_le_unfoldLinear_sum F F₀ hWF σ).trans ?_
          have hls : ∀ (ls : List (F × SetMultilinFormula F (constWord d k))),
              (∀ p ∈ ls, ¬ Bad p.2 σ) →
              (ls.map fun p => relrkAt F p.2 σ).sum ≤
                (ls.map fun p => (p.2.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r / 10))).sum := by
            intro ls hls
            induction ls with
            | nil => simp
            | cons p ps ihp =>
                simp only [List.map_cons, List.sum_cons]
                exact add_le_add (not_lt.mp (hls p List.mem_cons_self))
                  (ihp fun q hq => hls q (List.mem_cons_of_mem p hq))
          exact hls F₀.unfoldLinear hno
        have hmul_sum : (F₀.unfoldLinear.map fun p =>
              (p.2.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r / 10))).sum =
            ((F₀.unfoldLinear.map fun p => (p.2.size : ℚ)).sum) *
              (1 / 2 : ℚ) ^ (k * (r / 10)) := by
          induction F₀.unfoldLinear with
          | nil => simp
          | cons p ps ihp =>
              simp only [List.map_cons, List.sum_cons, ihp]
              ring
        have hsz_sum : (F₀.unfoldLinear.map fun p => (p.2.size : ℚ)).sum ≤ (F₀.size : ℚ) := by
          have hnat : (F₀.unfoldLinear.map fun p => p.2.size).sum ≤ F₀.size :=
            F₀.unfoldLinear_size_sum_le
          have hcast : (F₀.unfoldLinear.map fun p => (p.2.size : ℚ)).sum =
              (((F₀.unfoldLinear.map fun p => p.2.size).sum : Nat) : ℚ) := by
            clear hσ hno hsum_le hmul_sum hnat
            induction F₀.unfoldLinear with
            | nil => simp
            | cons p ps ihp => simp [ihp]
          rw [hcast]
          exact_mod_cast hnat
        have hbad : relrkAt F F₀ σ ≤ (F₀.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r / 10)) :=
          hsum_le.trans (hmul_sum ▸ mul_le_mul_of_nonneg_right hsz_sum (by positivity))
        exact not_lt_of_ge hbad hσ
      have hterm_bound : ∀ p ∈ F₀.unfoldLinear,
          signProb d (Bad p.2) ^ (12 * (Δ + 1)) * (S.card : ℚ) ^ r ≤ (p.2.size : ℚ) ^ (12 * (Δ + 1)) := by
        intro p hp
        have hspec := F₀.unfoldLinear_mem_spec hWF hp
        cases hg : p.2 with
        | const _ =>
            have hbe : p.2.blockSet = ∅ := by rw [hg]; rfl
            have : S.card = 0 := by rw [show S = p.2.blockSet from hspec.2.1.symm, hbe]; simp
            omega
        | var i _ =>
            have hbe : p.2.blockSet = {i} := by rw [hg]; rfl
            have : S.card = 1 := by rw [show S = p.2.blockSet from hspec.2.1.symm, hbe]; simp
            omega
        | smul _ _ _ =>
            have hbad := hspec.2.2.2.2
            rw [hg] at hbad
            exact False.elim hbad
        | sum _ _ =>
            have hbad := hspec.2.2.2.2
            rw [hg] at hbad
            exact False.elim hbad
        | prod S' fs =>
            have hS'_eq : S' = S := by
              have hb : p.2.blockSet = S' := by rw [hg]; rfl
              exact hb.symm.trans hspec.2.1
            subst hS'_eq
            have hgWF : (SetMultilinFormula.prod S fs).WellFormed := by rw [← hg]; exact hspec.1
            have hgpd : (SetMultilinFormula.prod S fs).prodDepth ≤ Δ + 1 := by
              rw [← hg]; exact Nat.le_trans hspec.2.2.1 hpd
            have hgWF' : (∀ f ∈ fs, f.WellFormed ∧ f.blockSet.Nonempty) ∧
                fs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) ∧
                fs.foldr (fun f acc => f.blockSet ∪ acc) ∅ = S := by
              simpa [SetMultilinFormula.WellFormed] using hgWF
            set g := SetMultilinFormula.prod S fs
            set T := rootCeil (S.card ^ Δ) (Δ + 1)
            by_cases htype1 : ∃ f₁ ∈ fs, T ≤ f₁.blockSet.card
            · obtain ⟨f₁, hf₁, hT_le⟩ := htype1
              have hf₁_WF : f₁.WellFormed := (hgWF'.1 f₁ hf₁).1
              have hf₁_pd : f₁.prodDepth ≤ Δ := by
                have hlt := prodDepth_lt_prod_of_mem S fs hf₁
                have hgp : (SetMultilinFormula.prod S fs).prodDepth ≤ Δ + 1 := hgpd
                omega
              have hT2 : 2 ≤ T := by
                refine le_of_not_gt fun hlt => ?_
                have hT1 : T ≤ 1 := by omega
                have hpow := Nat.le_trans (le_pow_rootCeil (n := S.card ^ Δ) (k := Δ + 1) (by omega))
                  (Nat.pow_le_pow_left hT1 (Δ + 1))
                rw [one_pow] at hpow
                have h2_pow : 2 ≤ 2 ^ Δ := Nat.le_self_pow (by omega) 2
                have h2p : 2 ≤ S.card ^ Δ := Nat.le_trans h2_pow (Nat.pow_le_pow_left hS Δ)
                omega
              have hf₁_S : 2 ≤ f₁.blockSet.card := Nat.le_trans hT2 hT_le
              have htr := lemma10_type1_threshold_transfer hΔ hT_le
              set r₁ := rootFloor f₁.blockSet.card Δ
              have hrel_dom : ∀ σ, relrkAt F g σ ≤ relrkAt F f₁ σ := by
                intro σ
                let h := constWord_to_wordOfSign_natAbs d k σ
                let gs := fs.map (SetMultilinFormula.reword h)
                have hgsWF : ∀ y ∈ gs, y.WellFormed := fun y hy => by
                  rw [List.mem_map] at hy
                  rcases hy with ⟨f, hf, rfl⟩
                  exact f.reword_wellFormed h (hgWF'.1 f hf).1
                have hpw_gs := pairwise_disjoint_map_reword h fs hgWF'.2.1
                have hfold_eq : gs.foldr (fun f acc => f.blockSet ∪ acc) ∅ = S :=
                  (foldr_union_reword h fs).trans hgWF'.2.2
                have hf₁_mem : f₁.reword h ∈ gs := List.mem_map.mpr ⟨f₁, hf₁, rfl⟩
                have hdom := (relRank_list_prod_bounds F (wordOfSign_isNonzero hk σ)
                  gs hgsWF hpw_gs).1 (f₁.reword h) hf₁_mem
                have hev_g : (g.reword h).eval = (gs.map SetMultilinFormula.eval).prod := by
                  simp [g, gs, SetMultilinFormula.reword, SetMultilinFormula.eval, List.map_map]
                have hdom' : evalImbalancedRelRank F (wordOfSign k σ) S
                    (gs.map SetMultilinFormula.eval).prod ≤
                    evalImbalancedRelRank F (wordOfSign k σ) f₁.blockSet (f₁.reword h).eval := by
                  rwa [hfold_eq, f₁.reword_blockSet h] at hdom
                unfold relrkAt
                change evalImbalancedRelRank F (wordOfSign k σ) g.blockSet (g.reword h).eval ≤
                  evalImbalancedRelRank F (wordOfSign k σ) f₁.blockSet (f₁.reword h).eval
                have hgb : g.blockSet = S := rfl
                rw [hgb, hev_g]
                exact hdom'
              have hsz_f₁ : f₁.size ≤ g.size := size_le_prod_of_mem S fs hf₁
              have hbad_sub : ∀ σ, Bad g σ →
                  (f₁.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r₁ / 10)) < relrkAt F f₁ σ := by
                intro σ hσ
                have hr_le : r ≤ r₁ := htr.1
                have hdiv_le : r / 10 ≤ r₁ / 10 := Nat.div_le_div_right hr_le
                have hpow_mono : (1 / 2 : ℚ) ^ (k * (r₁ / 10)) ≤ (1 / 2 : ℚ) ^ (k * (r / 10)) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left k hdiv_le)
                have hmul_le : (f₁.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r₁ / 10)) ≤
                    (g.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r / 10)) :=
                  mul_le_mul (by exact_mod_cast hsz_f₁) hpow_mono (by positivity) (by positivity)
                have hdom := hrel_dom σ
                linarith
              have hprob_mono : signProb d (Bad g) ≤ signProb d (fun σ =>
                  (f₁.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r₁ / 10)) < relrkAt F f₁ σ) :=
                signProb_mono hbad_sub
              have hih := ih hΔ f₁ hf₁_WF hf₁_pd hf₁_S
              have hpow_lift :
                  (signProb d (Bad g) ^ (12 * (Δ + 1)) * (S.card : ℚ) ^ r) ^ Δ ≤
                    ((g.size : ℚ) ^ (12 * (Δ + 1))) ^ Δ := by
                have hS_pow : ((S.card : ℚ) ^ r) ^ Δ ≤ ((f₁.blockSet.card : ℚ) ^ r₁) ^ (Δ + 1) := by
                  rw [← pow_mul, ← pow_mul]
                  exact_mod_cast htr.2
                have hp_pow : (signProb d (Bad g) ^ (12 * (Δ + 1))) ^ Δ ≤
                    (signProb d (fun σ =>
                      (f₁.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r₁ / 10)) < relrkAt F f₁ σ) ^
                        (12 * Δ)) ^ (Δ + 1) := by
                  rw [← pow_mul, ← pow_mul, show 12 * (Δ + 1) * Δ = 12 * Δ * (Δ + 1) by ring]
                  exact pow_le_pow_left₀ (signProb_nonneg d _) hprob_mono _
                have hf₁_lift : ((f₁.size : ℚ) ^ (12 * Δ)) ^ (Δ + 1) ≤
                    ((g.size : ℚ) ^ (12 * (Δ + 1))) ^ Δ := by
                  rw [← pow_mul, ← pow_mul, show 12 * Δ * (Δ + 1) = 12 * (Δ + 1) * Δ by ring]
                  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hsz_f₁) _
                calc
                  (signProb d (Bad g) ^ (12 * (Δ + 1)) * (S.card : ℚ) ^ r) ^ Δ
                      = (signProb d (Bad g) ^ (12 * (Δ + 1))) ^ Δ * ((S.card : ℚ) ^ r) ^ Δ := by
                          rw [mul_pow]
                  _ ≤ (signProb d (fun σ =>
                        (f₁.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r₁ / 10)) < relrkAt F f₁ σ) ^
                          (12 * Δ)) ^ (Δ + 1) *
                        ((f₁.blockSet.card : ℚ) ^ r₁) ^ (Δ + 1) :=
                      mul_le_mul hp_pow hS_pow
                        (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _)
                        (pow_nonneg (pow_nonneg (signProb_nonneg d _) _) _)
                  _ = (signProb d (fun σ =>
                        (f₁.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r₁ / 10)) < relrkAt F f₁ σ) ^
                          (12 * Δ) *
                        (f₁.blockSet.card : ℚ) ^ r₁) ^ (Δ + 1) := by rw [← mul_pow]
                  _ ≤ ((f₁.size : ℚ) ^ (12 * Δ)) ^ (Δ + 1) :=
                      pow_le_pow_left₀
                        (mul_nonneg (pow_nonneg (signProb_nonneg d _) _)
                          (pow_nonneg (Nat.cast_nonneg _) _))
                        hih (Δ + 1)
                  _ ≤ ((g.size : ℚ) ^ (12 * (Δ + 1))) ^ Δ := hf₁_lift
              have hres := le_of_pow_le_pow_left₀ (by omega : Δ ≠ 0)
                (pow_nonneg (Nat.cast_nonneg _) _)
                hpow_lift
              simpa [g, hg] using hres
            · push Not at htype1
              let ps := fs.map SetMultilinFormula.blockSet
              have hps : ∀ A ∈ ps, A.Nonempty ∧ A.card ≤ max 1 T := by
                intro A hA
                rw [List.mem_map] at hA
                rcases hA with ⟨f, hf, rfl⟩
                exact ⟨(hgWF'.1 f hf).2, le_trans (Nat.le_of_lt (htype1 f hf)) (le_max_right 1 T)⟩
              have hps_disj : ps.Pairwise Disjoint := by
                have hpw_gen : ∀ (ls : List (SetMultilinFormula F (constWord d k))),
                    ls.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) →
                    (ls.map SetMultilinFormula.blockSet).Pairwise Disjoint := by
                  intro ls hpw
                  induction ls with
                  | nil => simp
                  | cons f ls ihls =>
                      have hpw' := List.pairwise_cons.mp hpw
                      simp only [List.map_cons, List.pairwise_cons]
                      refine ⟨fun B hB => ?_, ihls hpw'.2⟩
                      rw [List.mem_map] at hB
                      rcases hB with ⟨y, hy, rfl⟩
                      exact hpw'.1 y hy
                exact hpw_gen fs hgWF'.2.1
              have hps_cov : ps.foldr (· ∪ ·) ∅ = S := by
                rw [List.foldr_map]
                exact hgWF'.2.2
              have hcl11 := ks22_claim11_clubbed_weight_concentration hΔ S hS ps hps hps_disj hps_cov
              have hprob_mono : signProb d (Bad g) ≤
                  signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ r / 10) := by
                refine signProb_mono fun σ hσ => ?_
                by_contra hlt
                have hge : r / 10 + 1 ≤ (ps.map fun A => (signSum σ A).natAbs).sum := by omega
                let h := constWord_to_wordOfSign_natAbs d k σ
                let gs := fs.map (SetMultilinFormula.reword h)
                have hgsWF : ∀ y ∈ gs, y.WellFormed := fun y hy => by
                  rw [List.mem_map] at hy
                  rcases hy with ⟨f, hf, rfl⟩
                  exact f.reword_wellFormed h (hgWF'.1 f hf).1
                have hpw_gs := pairwise_disjoint_map_reword h fs hgWF'.2.1
                have hfold_eq : gs.foldr (fun f acc => f.blockSet ∪ acc) ∅ = S :=
                  (foldr_union_reword h fs).trans hgWF'.2.2
                have hrb := (relRank_list_prod_bounds F (wordOfSign_isNonzero hk σ)
                  gs hgsWF hpw_gs).2
                have hwt_eq : (gs.map fun y => (signedWeight (wordOfSign k σ) y.blockSet).natAbs).sum =
                    k * (ps.map fun A => (signSum σ A).natAbs).sum := by
                  have hwt_gen : ∀ (ls : List (SetMultilinFormula F (constWord d k))),
                      (ls.map fun f => (signedWeight (wordOfSign k σ) (f.reword h).blockSet).natAbs).sum =
                        k * (ls.map fun f => (signSum σ f.blockSet).natAbs).sum := by
                    intro ls
                    induction ls with
                    | nil => simp
                    | cons f ls ihls =>
                        simp only [List.map_cons, List.sum_cons]
                        rw [SetMultilinFormula.reword_blockSet, natAbs_signedWeight_wordOfSign, ihls]
                        ring
                  simpa [gs, ps, List.map_map, Function.comp_def] using hwt_gen fs
                have hev_g : (g.reword h).eval = (gs.map SetMultilinFormula.eval).prod := by
                  simp [g, gs, SetMultilinFormula.reword, SetMultilinFormula.eval, List.map_map]
                have hrb' : evalImbalancedRelRank F (wordOfSign k σ) S
                    (gs.map SetMultilinFormula.eval).prod ≤
                    (1 / 2 : ℚ) ^ (k * (ps.map fun A => (signSum σ A).natAbs).sum) := by
                  rwa [hfold_eq, hwt_eq] at hrb
                have hrel_ub : relrkAt F g σ ≤
                    (1 / 2 : ℚ) ^ (k * (ps.map fun A => (signSum σ A).natAbs).sum) := by
                  unfold relrkAt
                  change evalImbalancedRelRank F (wordOfSign k σ) g.blockSet (g.reword h).eval ≤ _
                  have hgb : g.blockSet = S := rfl
                  rw [hgb, hev_g]
                  exact hrb'
                have hpow_le : (1 / 2 : ℚ) ^ (k * (ps.map fun A => (signSum σ A).natAbs).sum) ≤
                    (1 / 2 : ℚ) ^ (k * (r / 10)) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left k (by omega))
                have hsz1 : (1 : ℚ) ≤ (g.size : ℚ) := by exact_mod_cast g.one_le_size
                have hmul_le : (1 / 2 : ℚ) ^ (k * (r / 10)) ≤
                    (g.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r / 10)) :=
                  le_mul_of_one_le_left (by positivity) hsz1
                exact not_lt_of_ge (hrel_ub.trans (hpow_le.trans hmul_le)) hσ
              have hp_pow : signProb d (Bad g) ^ (12 * (Δ + 1)) ≤
                  signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ r / 10) ^ 12 := by
                have h1 := pow_le_pow_left₀ (signProb_nonneg d _) hprob_mono (12 * (Δ + 1))
                have h2 :
                    signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ r / 10) ^
                      (12 * (Δ + 1)) ≤
                    signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ r / 10) ^ 12 :=
                  pow_le_pow_of_le_one (signProb_nonneg d _) (signProb_le_one d _) (by omega)
                exact h1.trans h2
              have hsz1 : (1 : ℚ) ≤ (g.size : ℚ) ^ (12 * (Δ + 1)) :=
                one_le_pow₀ (by exact_mod_cast g.one_le_size)
              have hres : signProb d (Bad g) ^ (12 * (Δ + 1)) * (S.card : ℚ) ^ r ≤
                  (g.size : ℚ) ^ (12 * (Δ + 1)) :=
                le_trans (mul_le_mul_of_nonneg_right hp_pow (pow_nonneg (Nat.cast_nonneg _) _))
                  (le_trans hcl11 hsz1)
              simpa [g, hg] using hres
      have hprob_sum : signProb d (Bad F₀) ≤
          (F₀.unfoldLinear.map fun p => signProb d (Bad p.2)).sum :=
        signProb_le_list_sum F₀.unfoldLinear (fun p σ => Bad p.2 σ) (Bad F₀) hcover
      have hMink := rat_sum_pow_le_of_mul_pow F₀.unfoldLinear (fun p => signProb d (Bad p.2))
        (fun p => (p.2.size : ℚ)) ((S.card : ℚ) ^ r) (by omega : 1 ≤ 12 * (Δ + 1))
        (pow_nonneg (Nat.cast_nonneg _) _) (fun _ _ => signProb_nonneg d _)
        (fun _ _ => Nat.cast_nonneg _) hterm_bound
      have hcast : (F₀.unfoldLinear.map fun p => (p.2.size : ℚ)).sum =
          (((F₀.unfoldLinear.map fun p => p.2.size).sum : Nat) : ℚ) := by
        clear hpd hcover hterm_bound hprob_sum hMink
        induction F₀.unfoldLinear with
        | nil => simp
        | cons p ps ihp => simp [ihp]
      have hsz_sum : (F₀.unfoldLinear.map fun p => (p.2.size : ℚ)).sum ≤ (F₀.size : ℚ) := by
        rw [hcast]
        exact_mod_cast F₀.unfoldLinear_size_sum_le
      have hsum_nn : (0 : ℚ) ≤ (F₀.unfoldLinear.map fun p => (p.2.size : ℚ)).sum := by
        rw [hcast]
        exact Nat.cast_nonneg _
      calc
        signProb d (Bad F₀) ^ (12 * (Δ + 1)) * (S.card : ℚ) ^ r
            ≤ (F₀.unfoldLinear.map fun p => signProb d (Bad p.2)).sum ^ (12 * (Δ + 1)) *
                (S.card : ℚ) ^ r :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (signProb_nonneg d _) hprob_sum _) (pow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ (F₀.unfoldLinear.map fun p => (p.2.size : ℚ)).sum ^ (12 * (Δ + 1)) := hMink
        _ ≤ (F₀.size : ℚ) ^ (12 * (Δ + 1)) := pow_le_pow_left₀ hsum_nn hsz_sum _

/-! ## Section 2: Bounded-Depth Lower Bounds (`Theorem 9` & Tree-DAG Corollary) -/

-- Balanced sign assignment has equal number of positive and negative blocks (`n'`).
private theorem signSum_zero_iff_balanced {n' : Nat} (σ : Fin (2 * n') → Bool) :
    signSum σ Finset.univ = 0 ↔ (Finset.univ.filter fun i : Fin (2 * n') => σ i = true).card = n' := by
  have hsum_eq : signSum σ Finset.univ =
      ((Finset.univ.filter fun i : Fin (2 * n') => σ i = true).card : Int) -
        ((Finset.univ.filter fun i : Fin (2 * n') => σ i = false).card : Int) := by
    have hite : ∀ i : Fin (2 * n'), (if σ i then (1 : Int) else -1) =
        (if σ i = true then 1 else 0) - (if σ i = false then 1 else 0) := by
      intro i; cases σ i <;> simp
    unfold signSum
    simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_boole]
  have hpart : (Finset.univ.filter fun i : Fin (2 * n') => σ i = true).card +
      (Finset.univ.filter fun i : Fin (2 * n') => σ i = false).card = 2 * n' := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 * n') => σ i = true)
        (Finset.univ.filter fun i : Fin (2 * n') => σ i = false) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      simp [hi1] at hi2
    have hunion : (Finset.univ.filter fun i : Fin (2 * n') => σ i = true) ∪
        (Finset.univ.filter fun i : Fin (2 * n') => σ i = false) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases σ i <;> simp
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  rw [hsum_eq]
  omega

-- Balanced sign assignment has equal number of positive and negative blocks (`n'`).
private theorem posIndices_card_of_signSum_zero {n' k : Nat} {σ : Fin (2 * n') → Bool}
    (hk : 1 ≤ k) (hbal : signSum σ Finset.univ = 0) :
    (posIndices (wordOfSign k σ) Finset.univ).card = n' := by
  have hpos_set : posIndices (wordOfSign k σ) Finset.univ =
      Finset.univ.filter (fun i : Fin (2 * n') => σ i = true) := by
    ext i
    unfold posIndices wordOfSign
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    cases hσ : σ i
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false, not_lt]
      exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg k)
    · simp only [↓reduceIte, iff_true]
      exact Int.natCast_pos.mpr hk
  rw [hpos_set]
  exact (signSum_zero_iff_balanced σ).mp hbal

-- `2 * n' + 1 < (2 * n') ^ 2` for `1 ≤ n'`.
private theorem two_mul_add_one_lt_sq {n' : Nat} (hn : 1 ≤ n') : 2 * n' + 1 < (2 * n') ^ 2 := by
  nlinarith

-- Integer exponent margins for `Theorem 9`: `2 * (r / (48 * Δ)) < r / 10` and `24 * Δ + 12 * Δ * (r / (48 * Δ)) < r`.
private theorem theorem9_exp_margins {Δ r : Nat} (hΔ : 1 ≤ Δ) (hr : 48 * Δ ≤ r) :
    2 * (r / (48 * Δ)) < r / 10 ∧ 24 * Δ + 12 * Δ * (r / (48 * Δ)) < r := by
  set q := r / (48 * Δ)
  have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hmul : 48 * Δ * q ≤ r := Nat.mul_div_le r (48 * Δ)
  constructor
  · have hq1 : 48 * q ≤ r := by nlinarith
    omega
  · have h1 : 12 * Δ * q ≤ r / 4 := by
      have h4 : (12 * Δ * q) * 4 ≤ r := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h4
    have h2 : 24 * Δ ≤ r / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hr48 : 48 ≤ r := by nlinarith
    omega

/-- **Kush–Saraf '22 Bounded-Depth Set-Multilinear Formula Lower Bound (`Theorem 9`):**
Over every field `[Field F]`, for even degree `d = 2 * n'` (`2 * n' ≤ 4 ^ k`, `1 ≤ k`) and
product depth `Δ ≥ 1` satisfying `48 * Δ ≤ rootFloor (2 * n') Δ` (`[P2-KS22-CATCH-1]`), any
well-formed `SetMultilinFormula` of product-depth `≤ Δ` computing `nwPolyGF2` satisfies
`(2 * n') ^ (rootFloor (2 * n') Δ / (48 * Δ)) < F₀.size`. -/
theorem ks22_nw_boundedDepth_formula_lb (F : Type) [Field F] {n' k Δ : Nat}
    (hk : 1 ≤ k) (hd : 2 * n' ≤ 4 ^ k) (hΔ : 1 ≤ Δ)
    (hthresh : 48 * Δ ≤ rootFloor (2 * n') Δ)
    (F₀ : SetMultilinFormula F (constWord (2 * n') k))
    (hWF : F₀.WellFormed) (huni : F₀.blockSet = Finset.univ)
    (hpd : F₀.prodDepth ≤ Δ)
    (heval : F₀.eval = nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd) :
    (2 * n') ^ (rootFloor (2 * n') Δ / (48 * Δ)) < F₀.size := by
  set r := rootFloor (2 * n') Δ
  have hr48 : 48 ≤ r := by nlinarith
  have hn1 : 1 ≤ n' := by
    have hr_le := rootFloor_le_self (2 * n') hΔ
    omega
  have hS : 2 ≤ F₀.blockSet.card := by
    rw [huni, Finset.card_univ, Fintype.card_fin]
    omega
  by_contra hle
  have hsz_ub : F₀.size ≤ (2 * n') ^ (r / (48 * Δ)) := by omega
  have hconc := ks22_boundedDepth_relRank_ub F hk hd Δ hΔ F₀ hWF hpd hS
  rw [huni, Finset.card_univ, Fintype.card_fin] at hconc
  let Bad : (Fin (2 * n') → Bool) → Prop :=
    fun σ => (F₀.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r / 10)) < relrkAt F F₀ σ
  let Bal : (Fin (2 * n') → Bool) → Prop := fun σ => signSum σ Finset.univ = 0
  have hmarg := theorem9_exp_margins hΔ hthresh
  have hprob_lt : signProb (2 * n') Bad < signProb (2 * n') Bal := by
    have hbal_eq : signProb (2 * n') Bal =
        signProb (2 * n') (fun σ => (Finset.univ.filter fun i : Fin (2 * n') => σ i = true).card = n') :=
      signProb_congr signSum_zero_iff_balanced
    have hbal_ge : 1 / (2 * n' + 1 : ℚ) ≤ signProb (2 * n') Bal := by
      rw [hbal_eq]
      exact signProb_balanced_ge n'
    have hconc' : signProb (2 * n') Bad ^ (12 * Δ) * (2 * n' : ℚ) ^ r ≤ (F₀.size : ℚ) ^ (12 * Δ) := by
      simpa [r, Bad] using hconc
    have hlt_pow : signProb (2 * n') Bad ^ (12 * Δ) < (1 / (2 * n' + 1 : ℚ)) ^ (12 * Δ) := by
      have hsq : 2 * n' + 1 < (2 * n') ^ 2 := two_mul_add_one_lt_sq hn1
      have hF12 : (F₀.size : ℚ) ^ (12 * Δ) * (2 * n' + 1 : ℚ) ^ (12 * Δ) <
          (2 * n' : ℚ) ^ r := by
        have h1 : F₀.size ^ (12 * Δ) ≤ (2 * n') ^ (12 * Δ * (r / (48 * Δ))) := by
          calc
            F₀.size ^ (12 * Δ) ≤ ((2 * n') ^ (r / (48 * Δ))) ^ (12 * Δ) :=
              Nat.pow_le_pow_left hsz_ub _
            _ = (2 * n') ^ (12 * Δ * (r / (48 * Δ))) := by
                rw [← pow_mul, mul_comm (r / (48 * Δ)) (12 * Δ)]
        have h2 : (2 * n' + 1) ^ (12 * Δ) < ((2 * n') ^ 2) ^ (12 * Δ) :=
          Nat.pow_lt_pow_left hsq (by omega)
        have h2' : ((2 * n') ^ 2) ^ (12 * Δ) = (2 * n') ^ (24 * Δ) := by
          rw [← pow_mul, show 2 * (12 * Δ) = 24 * Δ by ring]
        have h3 : F₀.size ^ (12 * Δ) * (2 * n' + 1) ^ (12 * Δ) <
            (2 * n') ^ (12 * Δ * (r / (48 * Δ)) + 24 * Δ) := by
          rw [h2'] at h2
          calc
            F₀.size ^ (12 * Δ) * (2 * n' + 1) ^ (12 * Δ)
                < F₀.size ^ (12 * Δ) * (2 * n') ^ (24 * Δ) :=
                  Nat.mul_lt_mul_of_pos_left h2 (Nat.pow_pos F₀.one_le_size)
            _ ≤ (2 * n') ^ (12 * Δ * (r / (48 * Δ))) * (2 * n') ^ (24 * Δ) :=
                Nat.mul_le_mul_right _ h1
            _ = (2 * n') ^ (12 * Δ * (r / (48 * Δ)) + 24 * Δ) := by rw [← pow_add]
        have h4 : (2 * n') ^ (12 * Δ * (r / (48 * Δ)) + 24 * Δ) ≤ (2 * n') ^ r :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast Nat.lt_of_lt_of_le h3 h4
      have hpos_dn : (0 : ℚ) < (2 * n' : ℚ) ^ r := by positivity
      have hpos_2n1 : (0 : ℚ) < (2 * n' + 1 : ℚ) ^ (12 * Δ) := by positivity
      calc
        signProb (2 * n') Bad ^ (12 * Δ)
            ≤ (F₀.size : ℚ) ^ (12 * Δ) / (2 * n' : ℚ) ^ r := (le_div_iff₀ hpos_dn).mpr hconc'
        _ < 1 / (2 * n' + 1 : ℚ) ^ (12 * Δ) := by
            rw [div_lt_div_iff₀ hpos_dn hpos_2n1, one_mul]
            exact hF12
        _ = (1 / (2 * n' + 1 : ℚ)) ^ (12 * Δ) := by rw [div_pow, one_pow]
    have hbad_lt : signProb (2 * n') Bad < 1 / (2 * n' + 1 : ℚ) := by
      by_contra hge
      have hle' := pow_le_pow_left₀ (by positivity) (not_lt.mp hge) (12 * Δ)
      linarith
    exact lt_of_lt_of_le hbad_lt hbal_ge
  obtain ⟨σ, hnot_bad, hbal⟩ := exists_of_signProb_lt hprob_lt
  have hrel_ub : relrkAt F F₀ σ ≤ (F₀.size : ℚ) * (1 / 2 : ℚ) ^ (k * (r / 10)) :=
    not_lt.mp hnot_bad
  have hpos_bal := posIndices_card_of_signSum_zero hk hbal
  have hrel_eq : relrkAt F F₀ σ = 1 := by
    unfold relrkAt
    rw [huni, F₀.reword_eval, heval]
    have hrew : rewordPoly (constWord_to_wordOfSign_natAbs (2 * n') k σ)
          (nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd) =
        nwPolyGF2 F hk (wordOfSign_natAbs k σ) hd :=
      rewordPoly_nwPoly (constWord_natAbs (2 * n') k) (wordOfSign_natAbs k σ) hd
        (gf2QuadNatEquiv k hk)
    rw [hrew]
    exact nwPolyGF2_evalImbalancedRelRank_eq_one F hk (wordOfSign_natAbs k σ) hd hpos_bal
  rw [hrel_eq] at hrel_ub
  have h2k_le : (2 : ℚ) ^ (k * (r / 10)) ≤ (F₀.size : ℚ) := by
    rw [div_pow, one_pow, mul_one_div, one_le_div (by positivity)] at hrel_ub
    exact hrel_ub
  have hnat_lb : 2 ^ (k * (r / 10)) ≤ F₀.size := by exact_mod_cast h2k_le
  have hnat_ub : F₀.size ≤ 2 ^ (2 * k * (r / (48 * Δ))) := by
    calc
      F₀.size ≤ (2 * n') ^ (r / (48 * Δ)) := hsz_ub
      _ ≤ (4 ^ k) ^ (r / (48 * Δ)) := Nat.pow_le_pow_left hd _
      _ = 4 ^ (k * (r / (48 * Δ))) := by rw [← pow_mul]
      _ = (2 ^ 2) ^ (k * (r / (48 * Δ))) := by norm_num
      _ = 2 ^ (2 * k * (r / (48 * Δ))) := by rw [← pow_mul]; ring_nf
  have hpow_contra : 2 ^ (k * (r / 10)) ≤ 2 ^ (2 * k * (r / (48 * Δ))) :=
    Nat.le_trans hnat_lb hnat_ub
  have hexp_contra : k * (r / 10) ≤ 2 * k * (r / (48 * Δ)) := by
    by_contra hlt
    have h1 : 2 ^ (2 * k * (r / (48 * Δ))) < 2 ^ (k * (r / 10)) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hlt_exp : 2 * k * (r / (48 * Δ)) < k * (r / 10) := by
    rw [show 2 * k * (r / (48 * Δ)) = k * (2 * (r / (48 * Δ))) by ring]
    exact Nat.mul_lt_mul_of_pos_left hmarg.1 hk
  omega

/-- Tree-DAG `SetMultilinAlgCircuit` corollary of `Theorem 9`: any well-formed `AlgIsTreeDAG`
algebraic DAG circuit of product-depth `≤ Δ` computing `nwPolyGF2` satisfies the same bound
`(2 * n') ^ (rootFloor (2 * n') Δ / (48 * Δ)) < C.size`. -/
theorem ks22_nw_boundedDepth_treeDAG_circuit_lb (F : Type) [Field F] {n' k Δ : Nat}
    (hk : 1 ≤ k) (hd : 2 * n' ≤ 4 ^ k) (hΔ : 1 ≤ Δ)
    (hthresh : 48 * Δ ≤ rootFloor (2 * n') Δ)
    (C : SetMultilinAlgCircuit F (constWord (2 * n') k))
    (hWF : C.WellFormed) (hTree : AlgIsTreeDAG C)
    (huni : C.wireSet C.out = Finset.univ)
    (hpd : C.prodDepth ≤ Δ)
    (heval : C.eval = nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd) :
    (2 * n') ^ (rootFloor (2 * n') Δ / (48 * Δ)) < C.size := by
  have hunf := algUnfoldFormula_spec C hWF
  have hlb := ks22_nw_boundedDepth_formula_lb F hk hd hΔ hthresh (algUnfoldFormula C)
    hunf.1 (hunf.2.1.trans huni) (hunf.2.2.2.1.symm ▸ hpd) (hunf.2.2.1.trans heval)
  exact lt_of_lt_of_le hlb (hunf.2.2.2.2.2 hTree)

/-! ## Section 3: Saptharishi Centroid Product Lemma (`Lemma 13`) & Centroid Balancing Bridge -/

-- Explicit predicate asserting no `.zero` constructor appears inside a `BinSetMultilinFormula`.
private def binIsZeroFree {R : Type} {d : Nat} {w : WordSig d} :
    BinSetMultilinFormula R w → Bool
  | .zero _ => false
  | .const _ => true
  | .var _ _ => true
  | .smul _ f => binIsZeroFree f
  | .add a b => binIsZeroFree a && binIsZeroFree b
  | .mul a b => binIsZeroFree a && binIsZeroFree b

private def mkSmulPrune {R : Type} {d : Nat} {w : WordSig d} (c : R) :
    BinSetMultilinFormula R w → BinSetMultilinFormula R w
  | .zero S => .zero S
  | f => .smul c f

private def mkAddPrune {R : Type} {d : Nat} {w : WordSig d} :
    BinSetMultilinFormula R w → BinSetMultilinFormula R w → BinSetMultilinFormula R w
  | .zero _, b => b
  | a, .zero _ => a
  | a, b => .add a b

private def mkMulPrune {R : Type} {d : Nat} {w : WordSig d} (Sa Sb : Finset (Fin d)) :
    BinSetMultilinFormula R w → BinSetMultilinFormula R w → BinSetMultilinFormula R w
  | .zero _, _ => .zero (Sa ∪ Sb)
  | _, .zero _ => .zero (Sa ∪ Sb)
  | a, b => .mul a b

private theorem mkSmulPrune_zero {R : Type} {d : Nat} {w : WordSig d} (c : R) (S : Finset (Fin d)) :
    mkSmulPrune c (.zero S : BinSetMultilinFormula R w) = .zero S := rfl

private theorem mkSmulPrune_zf {R : Type} {d : Nat} {w : WordSig d} (c : R)
    {f : BinSetMultilinFormula R w} (hf : binIsZeroFree f = true) :
    mkSmulPrune c f = .smul c f := by
  cases f with
  | zero _ => simp [binIsZeroFree] at hf
  | const _ | var _ _ | smul _ _ | add _ _ | mul _ _ => rfl

private theorem mkAddPrune_zero_left {R : Type} {d : Nat} {w : WordSig d} (S : Finset (Fin d))
    (b : BinSetMultilinFormula R w) :
    mkAddPrune (.zero S) b = b := rfl

private theorem mkAddPrune_zero_right {R : Type} {d : Nat} {w : WordSig d}
    {a : BinSetMultilinFormula R w} (ha : binIsZeroFree a = true) (S : Finset (Fin d)) :
    mkAddPrune a (.zero S) = a := by
  cases a with
  | zero _ => simp [binIsZeroFree] at ha
  | const _ | var _ _ | smul _ _ | add _ _ | mul _ _ => rfl

private theorem mkAddPrune_zf {R : Type} {d : Nat} {w : WordSig d}
    {a b : BinSetMultilinFormula R w} (ha : binIsZeroFree a = true)
    (hb : binIsZeroFree b = true) :
    mkAddPrune a b = .add a b := by
  cases a with
  | zero _ => simp [binIsZeroFree] at ha
  | const _ | var _ _ | smul _ _ | add _ _ | mul _ _ =>
      cases b with
      | zero _ => simp [binIsZeroFree] at hb
      | const _ | var _ _ | smul _ _ | add _ _ | mul _ _ => rfl

private theorem mkMulPrune_zero_left {R : Type} {d : Nat} {w : WordSig d}
    (Sa Sb S : Finset (Fin d)) (b : BinSetMultilinFormula R w) :
    mkMulPrune Sa Sb (.zero S) b = .zero (Sa ∪ Sb) := rfl

private theorem mkMulPrune_zero_right {R : Type} {d : Nat} {w : WordSig d}
    (Sa Sb : Finset (Fin d)) {a : BinSetMultilinFormula R w} (ha : binIsZeroFree a = true)
    (S : Finset (Fin d)) :
    mkMulPrune Sa Sb a (.zero S) = .zero (Sa ∪ Sb) := by
  cases a with
  | zero _ => simp [binIsZeroFree] at ha
  | const _ | var _ _ | smul _ _ | add _ _ | mul _ _ => rfl

private theorem mkMulPrune_zf {R : Type} {d : Nat} {w : WordSig d}
    (Sa Sb : Finset (Fin d)) {a b : BinSetMultilinFormula R w} (ha : binIsZeroFree a = true)
    (hb : binIsZeroFree b = true) :
    mkMulPrune Sa Sb a b = .mul a b := by
  cases a with
  | zero _ => simp [binIsZeroFree] at ha
  | const _ | var _ _ | smul _ _ | add _ _ | mul _ _ =>
      cases b with
      | zero _ => simp [binIsZeroFree] at hb
      | const _ | var _ _ | smul _ _ | add _ _ | mul _ _ => rfl

-- Recursively eliminate internal `.zero` nodes without changing `blockSet`, `eval`, or increasing `leafSize`.
private def binPruneZero {R : Type} {d : Nat} {w : WordSig d} :
    BinSetMultilinFormula R w → BinSetMultilinFormula R w
  | .zero S => .zero S
  | .const c => .const c
  | .var i a => .var i a
  | .smul c f => mkSmulPrune c (binPruneZero f)
  | .add a b => mkAddPrune (binPruneZero a) (binPruneZero b)
  | .mul a b => mkMulPrune a.blockSet b.blockSet (binPruneZero a) (binPruneZero b)

private theorem binPruneZero_of_zeroFree {R : Type} {d : Nat} {w : WordSig d} :
    ∀ (F : BinSetMultilinFormula R w), binIsZeroFree F = true → binPruneZero F = F
  | .zero _, h => by simp [binIsZeroFree] at h
  | .const _, _ => rfl
  | .var _ _, _ => rfl
  | .smul c f, h => by
      simp only [binIsZeroFree] at h
      have hf := binPruneZero_of_zeroFree f h
      simp only [binPruneZero, hf]
      exact mkSmulPrune_zf c h
  | .add a b, h => by
      simp only [binIsZeroFree, Bool.and_eq_true] at h
      have ha := binPruneZero_of_zeroFree a h.1
      have hb := binPruneZero_of_zeroFree b h.2
      simp only [binPruneZero, ha, hb]
      exact mkAddPrune_zf h.1 h.2
  | .mul a b, h => by
      simp only [binIsZeroFree, Bool.and_eq_true] at h
      have ha := binPruneZero_of_zeroFree a h.1
      have hb := binPruneZero_of_zeroFree b h.2
      simp only [binPruneZero, ha, hb]
      exact mkMulPrune_zf a.blockSet b.blockSet h.1 h.2

private theorem binPruneZero_spec {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (F : BinSetMultilinFormula R w) (hWF : F.WellFormed) :
    (binPruneZero F).WellFormed ∧
    (binPruneZero F).blockSet = F.blockSet ∧
    (binPruneZero F).eval = F.eval ∧
    (binPruneZero F).leafSize ≤ F.leafSize ∧
    ((∃ S, binPruneZero F = .zero S) ∨ binIsZeroFree (binPruneZero F) = true) := by
  induction F with
  | zero S => exact ⟨trivial, rfl, rfl, le_rfl, Or.inl ⟨S, rfl⟩⟩
  | const _ => exact ⟨trivial, rfl, rfl, le_rfl, Or.inr rfl⟩
  | var _ _ => exact ⟨trivial, rfl, rfl, le_rfl, Or.inr rfl⟩
  | smul c f ih =>
      have h := ih hWF
      simp only [binPruneZero]
      rcases h.2.2.2.2 with ⟨S, h0⟩ | hzf
      · rw [h0, mkSmulPrune_zero]
        refine ⟨trivial, ?_, ?_, ?_, Or.inl ⟨S, rfl⟩⟩
        · have hb := h.2.1; rw [h0] at hb; exact hb
        · have hev := h.2.2.1; rw [h0] at hev
          simp [BinSetMultilinFormula.eval, ← hev]
        · simp [BinSetMultilinFormula.leafSize, f.one_le_leafSize_le_size.1]
      · rw [mkSmulPrune_zf c hzf]
        exact ⟨h.1, h.2.1, congrArg (c • ·) h.2.2.1, h.2.2.2.1, Or.inr hzf⟩
  | add a b iha ihb =>
      have ha := iha hWF.1
      have hb := ihb hWF.2.1
      simp only [binPruneZero]
      rcases ha.2.2.2.2 with ⟨Sa, ha0⟩ | hza
      · rw [ha0, mkAddPrune_zero_left]
        refine ⟨hb.1, hb.2.1.trans hWF.2.2.symm, ?_, ?_, hb.2.2.2.2⟩
        · have haev := ha.2.2.1; rw [ha0] at haev
          simp [BinSetMultilinFormula.eval, ← haev, hb.2.2.1]
        · simp only [BinSetMultilinFormula.leafSize]
          exact le_trans hb.2.2.2.1 (Nat.le_add_left _ _)
      · rcases hb.2.2.2.2 with ⟨Sb, hb0⟩ | hzb
        · rw [hb0, mkAddPrune_zero_right hza]
          refine ⟨ha.1, ha.2.1, ?_, ?_, Or.inr hza⟩
          · have hbev := hb.2.2.1; rw [hb0] at hbev
            simp [BinSetMultilinFormula.eval, ← hbev, ha.2.2.1]
          · simp only [BinSetMultilinFormula.leafSize]
            exact le_trans ha.2.2.2.1 (Nat.le_add_right _ _)
        · rw [mkAddPrune_zf hza hzb]
          exact ⟨⟨ha.1, hb.1, ha.2.1.trans (hWF.2.2.trans hb.2.1.symm)⟩, ha.2.1,
            congrArg₂ (· + ·) ha.2.2.1 hb.2.2.1, Nat.add_le_add ha.2.2.2.1 hb.2.2.2.1,
            Or.inr (by simp [binIsZeroFree, hza, hzb])⟩
  | mul a b iha ihb =>
      have ha := iha hWF.1
      have hb := ihb hWF.2.1
      simp only [binPruneZero]
      rcases ha.2.2.2.2 with ⟨Sa, ha0⟩ | hza
      · rw [ha0, mkMulPrune_zero_left]
        refine ⟨trivial, rfl, ?_, ?_, Or.inl ⟨a.blockSet ∪ b.blockSet, rfl⟩⟩
        · have haev := ha.2.2.1; rw [ha0] at haev
          simp [BinSetMultilinFormula.eval, ← haev]
        · simp only [BinSetMultilinFormula.leafSize]
          have := a.one_le_leafSize_le_size.1
          omega
      · rcases hb.2.2.2.2 with ⟨Sb, hb0⟩ | hzb
        · rw [hb0, mkMulPrune_zero_right a.blockSet b.blockSet hza]
          refine ⟨trivial, rfl, ?_, ?_, Or.inl ⟨a.blockSet ∪ b.blockSet, rfl⟩⟩
          · have hbev := hb.2.2.1; rw [hb0] at hbev
            simp [BinSetMultilinFormula.eval, ← hbev]
          · simp only [BinSetMultilinFormula.leafSize]
            have := b.one_le_leafSize_le_size.1
            omega
        · rw [mkMulPrune_zf a.blockSet b.blockSet hza hzb]
          refine ⟨⟨ha.1, hb.1, ?_, ?_, ?_⟩, ?_, congrArg₂ (· * ·) ha.2.2.1 hb.2.2.1,
            Nat.add_le_add ha.2.2.2.1 hb.2.2.2.1, Or.inr (by simp [binIsZeroFree, hza, hzb])⟩
          · rw [ha.2.1, hb.2.1]; exact hWF.2.2.1
          · rw [ha.2.1]; exact hWF.2.2.2.1
          · rw [hb.2.1]; exact hWF.2.2.2.2
          · simp only [BinSetMultilinFormula.blockSet]; rw [ha.2.1, hb.2.1]

-- One-hole syntactic context over `BinSetMultilinFormula`.
private inductive BinCtx (R : Type) {d : Nat} (w : WordSig d) where
  | hole
  | smul (c : R) (ctx : BinCtx R w)
  | addL (ctx : BinCtx R w) (b : BinSetMultilinFormula R w)
  | addR (a : BinSetMultilinFormula R w) (ctx : BinCtx R w)
  | mulL (ctx : BinCtx R w) (b : BinSetMultilinFormula R w)
  | mulR (a : BinSetMultilinFormula R w) (ctx : BinCtx R w)

namespace BinCtx

private def plug {R : Type} {d : Nat} {w : WordSig d} (u : BinSetMultilinFormula R w) :
    BinCtx R w → BinSetMultilinFormula R w
  | .hole => u
  | .smul c ctx => .smul c (ctx.plug u)
  | .addL ctx b => .add (ctx.plug u) b
  | .addR a ctx => .add a (ctx.plug u)
  | .mulL ctx b => .mul (ctx.plug u) b
  | .mulR a ctx => .mul a (ctx.plug u)

private def sideCoeff {R : Type} [One R] [Mul R] {d : Nat} {w : WordSig d} : BinCtx R w → R
  | .hole => 1
  | .smul c ctx => c * ctx.sideCoeff
  | .addL ctx _ => ctx.sideCoeff
  | .addR _ ctx => ctx.sideCoeff
  | .mulL ctx _ => ctx.sideCoeff
  | .mulR _ ctx => ctx.sideCoeff

private def sideFactors {R : Type} {d : Nat} {w : WordSig d} :
    BinCtx R w → List (BinSetMultilinFormula R w)
  | .hole => []
  | .smul _ ctx => ctx.sideFactors
  | .addL ctx _ => ctx.sideFactors
  | .addR _ ctx => ctx.sideFactors
  | .mulL ctx b => b :: ctx.sideFactors
  | .mulR a ctx => a :: ctx.sideFactors

private theorem plug_invariants {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (ctx : BinCtx R w) (C : BinSetMultilinFormula R w) (hWF : (ctx.plug C).WellFormed) :
    C.WellFormed ∧
    (ctx.plug (.zero C.blockSet)).WellFormed ∧
    (ctx.plug (.zero C.blockSet)).blockSet = (ctx.plug C).blockSet ∧
    (∀ P ∈ ctx.sideFactors, P.WellFormed ∧ P.blockSet.Nonempty) ∧
    ctx.sideFactors.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) ∧
    Disjoint C.blockSet (ctx.sideFactors.foldr (fun P acc => P.blockSet ∪ acc) ∅) ∧
    C.blockSet ∪ ctx.sideFactors.foldr (fun P acc => P.blockSet ∪ acc) ∅ = (ctx.plug C).blockSet ∧
    (ctx.plug C).eval =
      (ctx.plug (.zero C.blockSet)).eval +
        ctx.sideCoeff • ((ctx.sideFactors.map BinSetMultilinFormula.eval).prod * C.eval) := by
  induction ctx with
  | hole =>
      simp only [plug, sideFactors, sideCoeff, List.foldr_nil,
        List.map_nil, List.prod_nil, one_smul, one_mul, Finset.disjoint_empty_right,
        Finset.union_empty]
      exact ⟨hWF, trivial, rfl, fun _ h => by simp at h, by simp,
        trivial, trivial, by simp [BinSetMultilinFormula.eval]⟩
  | smul c ctx ih =>
      have h := ih hWF
      simp only [plug, sideFactors, sideCoeff, BinSetMultilinFormula.WellFormed,
        BinSetMultilinFormula.blockSet, BinSetMultilinFormula.eval] at h ⊢
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ?_⟩
      rw [h.2.2.2.2.2.2.2, smul_add, mul_smul]
  | addL ctx b ih =>
      have h := ih hWF.1
      simp only [plug, sideFactors, sideCoeff, BinSetMultilinFormula.WellFormed,
        BinSetMultilinFormula.blockSet, BinSetMultilinFormula.eval] at h hWF ⊢
      refine ⟨h.1, ⟨h.2.1, hWF.2.1, h.2.2.1.trans hWF.2.2⟩, h.2.2.1,
        h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ?_⟩
      rw [h.2.2.2.2.2.2.2]; ring
  | addR a ctx ih =>
      have h := ih hWF.2.1
      simp only [plug, sideFactors, sideCoeff, BinSetMultilinFormula.WellFormed,
        BinSetMultilinFormula.blockSet, BinSetMultilinFormula.eval] at h hWF ⊢
      refine ⟨h.1, ⟨hWF.1, h.2.1, hWF.2.2.trans h.2.2.1.symm⟩, trivial,
        h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1.trans hWF.2.2.symm, ?_⟩
      rw [h.2.2.2.2.2.2.2]; ring
  | mulL ctx b ih =>
      have h := ih hWF.1
      have hbWF := hWF.2.1
      have hdisj_all : Disjoint (ctx.plug C).blockSet b.blockSet := hWF.2.2.1
      have hb_ne := hWF.2.2.2.2
      have hdisj_Cb : Disjoint C.blockSet b.blockSet := by
        rw [← h.2.2.2.2.2.2.1] at hdisj_all
        exact (Finset.disjoint_union_left.mp hdisj_all).1
      have hdisj_b_fold : Disjoint b.blockSet
          (ctx.sideFactors.foldr (fun P acc => P.blockSet ∪ acc) ∅) := by
        rw [← h.2.2.2.2.2.2.1] at hdisj_all
        exact (Finset.disjoint_union_left.mp hdisj_all).2.symm
      have hpw_b : ∀ P ∈ ctx.sideFactors, Disjoint b.blockSet P.blockSet := by
        intro P hP
        have hsub_gen : ∀ (ls : List (BinSetMultilinFormula R w)) {P},
            P ∈ ls → P.blockSet ⊆ ls.foldr (fun Q acc => Q.blockSet ∪ acc) ∅ := by
          intro ls P hPls
          induction ls with
          | nil => nomatch hPls
          | cons Q Qs ihQs =>
              simp only [List.foldr_cons]
              rcases List.mem_cons.mp hPls with rfl | hPs
              · exact Finset.subset_union_left
              · exact Finset.Subset.trans (ihQs hPs) Finset.subset_union_right
        exact Disjoint.mono_right (hsub_gen ctx.sideFactors hP) hdisj_b_fold
      simp only [plug, sideFactors, sideCoeff, BinSetMultilinFormula.WellFormed,
        BinSetMultilinFormula.blockSet, BinSetMultilinFormula.eval, List.pairwise_cons,
        List.foldr_cons, List.map_cons, List.prod_cons] at h ⊢
      refine ⟨h.1, ⟨h.2.1, hbWF, by rw [h.2.2.1]; exact hdisj_all,
        by rw [h.2.2.1]; exact hWF.2.2.2.1, hb_ne⟩, by rw [h.2.2.1], ?_,
        ⟨hpw_b, h.2.2.2.2.1⟩, Finset.disjoint_union_right.mpr ⟨hdisj_Cb, h.2.2.2.2.2.1⟩, ?_, ?_⟩
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hP'
        · exact ⟨hbWF, hb_ne⟩
        · exact h.2.2.2.1 P hP'
      · rw [← h.2.2.2.2.2.2.1]
        ext x; simp only [Finset.mem_union]; tauto
      · rw [h.2.2.2.2.2.2.2, add_mul]
        congr 1
        simp only [Algebra.smul_def]
        ring
  | mulR a ctx ih =>
      have h := ih hWF.2.1
      have haWF := hWF.1
      have hdisj_all : Disjoint a.blockSet (ctx.plug C).blockSet := hWF.2.2.1
      have ha_ne := hWF.2.2.2.1
      have hdisj_Ca : Disjoint C.blockSet a.blockSet := by
        rw [← h.2.2.2.2.2.2.1] at hdisj_all
        exact (Finset.disjoint_union_right.mp hdisj_all).1.symm
      have hdisj_a_fold : Disjoint a.blockSet
          (ctx.sideFactors.foldr (fun P acc => P.blockSet ∪ acc) ∅) := by
        rw [← h.2.2.2.2.2.2.1] at hdisj_all
        exact (Finset.disjoint_union_right.mp hdisj_all).2
      have hpw_a : ∀ P ∈ ctx.sideFactors, Disjoint a.blockSet P.blockSet := by
        intro P hP
        have hsub_gen : ∀ (ls : List (BinSetMultilinFormula R w)) {P},
            P ∈ ls → P.blockSet ⊆ ls.foldr (fun Q acc => Q.blockSet ∪ acc) ∅ := by
          intro ls P hPls
          induction ls with
          | nil => nomatch hPls
          | cons Q Qs ihQs =>
              simp only [List.foldr_cons]
              rcases List.mem_cons.mp hPls with rfl | hPs
              · exact Finset.subset_union_left
              · exact Finset.Subset.trans (ihQs hPs) Finset.subset_union_right
        exact Disjoint.mono_right (hsub_gen ctx.sideFactors hP) hdisj_a_fold
      simp only [plug, sideFactors, sideCoeff, BinSetMultilinFormula.WellFormed,
        BinSetMultilinFormula.blockSet, BinSetMultilinFormula.eval, List.pairwise_cons,
        List.foldr_cons, List.map_cons, List.prod_cons] at h ⊢
      refine ⟨h.1, ⟨haWF, h.2.1, by rw [h.2.2.1]; exact hdisj_all,
        ha_ne, by rw [h.2.2.1]; exact hWF.2.2.2.2⟩, by rw [h.2.2.1], ?_,
        ⟨hpw_a, h.2.2.2.2.1⟩, Finset.disjoint_union_right.mpr ⟨hdisj_Ca, h.2.2.2.2.2.1⟩, ?_, ?_⟩
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hP'
        · exact ⟨haWF, ha_ne⟩
        · exact h.2.2.2.1 P hP'
      · rw [← h.2.2.2.2.2.2.1]
        ext x; simp only [Finset.mem_union]; tauto
      · rw [h.2.2.2.2.2.2.2, mul_add]
        congr 1
        simp only [Algebra.smul_def]
        ring

private theorem plug_leafSize_le {R : Type} {d : Nat} {w : WordSig d}
    (ctx : BinCtx R w) (C : BinSetMultilinFormula R w) :
    C.leafSize ≤ (ctx.plug C).leafSize := by
  induction ctx with
  | hole => rfl
  | smul _ _ ih => simpa [plug, BinSetMultilinFormula.leafSize] using ih
  | addL _ b ih => simp [plug, BinSetMultilinFormula.leafSize]; omega
  | addR a _ ih => simp [plug, BinSetMultilinFormula.leafSize]; omega
  | mulL _ b ih => simp [plug, BinSetMultilinFormula.leafSize]; omega
  | mulR a _ ih => simp [plug, BinSetMultilinFormula.leafSize]; omega

private theorem plug_pruneZero_drop {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (ctx : BinCtx R w) (C : BinSetMultilinFormula R w)
    (hWF : (ctx.plug C).WellFormed) (hzf : binIsZeroFree (ctx.plug C) = true) :
    (∃ S, binPruneZero (ctx.plug (.zero C.blockSet)) = .zero S) ∨
      (binIsZeroFree (binPruneZero (ctx.plug (.zero C.blockSet))) = true ∧
        (binPruneZero (ctx.plug (.zero C.blockSet))).leafSize + C.leafSize ≤
          (ctx.plug C).leafSize) := by
  induction ctx with
  | hole =>
      left
      exact ⟨C.blockSet, rfl⟩
  | smul c ctx ih =>
      simp only [plug, binIsZeroFree] at hWF hzf
      rcases ih hWF hzf with ⟨S, h0⟩ | ⟨hzf', hle⟩
      · left
        exact ⟨S, by simp [plug, binPruneZero, h0, mkSmulPrune_zero]⟩
      · right
        simp only [plug, binPruneZero, mkSmulPrune_zf c hzf', binIsZeroFree,
          BinSetMultilinFormula.leafSize]
        exact ⟨hzf', hle⟩
  | addL ctx b ih =>
      simp only [plug, BinSetMultilinFormula.WellFormed, binIsZeroFree, Bool.and_eq_true] at hWF hzf
      have hb_prune : binPruneZero b = b := binPruneZero_of_zeroFree b hzf.2
      rcases ih hWF.1 hzf.1 with ⟨S, h0⟩ | ⟨hzf', hle⟩
      · right
        have hC_le := plug_leafSize_le ctx C
        simp only [plug, binPruneZero, h0, hb_prune, mkAddPrune_zero_left]
        exact ⟨hzf.2, by simp only [BinSetMultilinFormula.leafSize]; omega⟩
      · right
        simp only [plug, binPruneZero, hb_prune, mkAddPrune_zf hzf' hzf.2, binIsZeroFree,
          Bool.and_eq_true, BinSetMultilinFormula.leafSize]
        exact ⟨⟨hzf', hzf.2⟩, by omega⟩
  | addR a ctx ih =>
      simp only [plug, BinSetMultilinFormula.WellFormed, binIsZeroFree, Bool.and_eq_true] at hWF hzf
      have ha_prune : binPruneZero a = a := binPruneZero_of_zeroFree a hzf.1
      rcases ih hWF.2.1 hzf.2 with ⟨S, h0⟩ | ⟨hzf', hle⟩
      · right
        have hC_le := plug_leafSize_le ctx C
        simp only [plug, binPruneZero, ha_prune, h0, mkAddPrune_zero_right hzf.1]
        exact ⟨hzf.1, by simp only [BinSetMultilinFormula.leafSize]; omega⟩
      · right
        simp only [plug, binPruneZero, ha_prune, mkAddPrune_zf hzf.1 hzf', binIsZeroFree,
          Bool.and_eq_true, BinSetMultilinFormula.leafSize]
        exact ⟨⟨hzf.1, hzf'⟩, by omega⟩
  | mulL ctx b ih =>
      simp only [plug, BinSetMultilinFormula.WellFormed, binIsZeroFree, Bool.and_eq_true] at hWF hzf
      have hb_prune : binPruneZero b = b := binPruneZero_of_zeroFree b hzf.2
      rcases ih hWF.1 hzf.1 with ⟨S, h0⟩ | ⟨hzf', hle⟩
      · left
        exact ⟨(ctx.plug (.zero C.blockSet)).blockSet ∪ b.blockSet,
          by simp [plug, binPruneZero, h0, mkMulPrune_zero_left]⟩
      · right
        simp only [plug, binPruneZero, hb_prune,
          mkMulPrune_zf (ctx.plug (.zero C.blockSet)).blockSet b.blockSet hzf' hzf.2,
          binIsZeroFree, Bool.and_eq_true, BinSetMultilinFormula.leafSize]
        exact ⟨⟨hzf', hzf.2⟩, by omega⟩
  | mulR a ctx ih =>
      simp only [plug, BinSetMultilinFormula.WellFormed, binIsZeroFree, Bool.and_eq_true] at hWF hzf
      have ha_prune : binPruneZero a = a := binPruneZero_of_zeroFree a hzf.1
      rcases ih hWF.2.1 hzf.2 with ⟨S, h0⟩ | ⟨hzf', hle⟩
      · left
        exact ⟨a.blockSet ∪ (ctx.plug (.zero C.blockSet)).blockSet,
          by simp [plug, binPruneZero, ha_prune, h0,
            mkMulPrune_zero_right a.blockSet (ctx.plug (.zero C.blockSet)).blockSet hzf.1]⟩
      · right
        simp only [plug, binPruneZero, ha_prune,
          mkMulPrune_zf a.blockSet (ctx.plug (.zero C.blockSet)).blockSet hzf.1 hzf',
          binIsZeroFree, Bool.and_eq_true, BinSetMultilinFormula.leafSize]
        exact ⟨⟨hzf.1, hzf'⟩, by omega⟩

private theorem leafSize_strict_lt_of_blockSet_lt {R : Type} [CommSemiring R] {d : Nat}
    {w : WordSig d} (ctx : BinCtx R w) (C : BinSetMultilinFormula R w)
    (hzf : binIsZeroFree (ctx.plug C) = true)
    (hlt : C.blockSet.card < (ctx.plug C).blockSet.card) :
    C.leafSize < (ctx.plug C).leafSize := by
  induction ctx with
  | hole => exact absurd hlt (lt_irrefl _)
  | smul _ ctx ih =>
      simp only [plug, BinSetMultilinFormula.blockSet, BinSetMultilinFormula.leafSize,
        binIsZeroFree] at hzf hlt ⊢
      exact ih hzf hlt
  | addL ctx b ih =>
      simp only [plug, BinSetMultilinFormula.blockSet, BinSetMultilinFormula.leafSize,
        binIsZeroFree, Bool.and_eq_true] at hzf hlt ⊢
      have := b.one_le_leafSize_le_size.1
      have := ih hzf.1 hlt
      omega
  | addR a ctx _ =>
      have hC_le := plug_leafSize_le ctx C
      simp only [plug, BinSetMultilinFormula.leafSize]
      have := a.one_le_leafSize_le_size.1
      omega
  | mulL ctx b _ =>
      have hC_le := plug_leafSize_le ctx C
      simp only [plug, BinSetMultilinFormula.leafSize]
      have := b.one_le_leafSize_le_size.1
      omega
  | mulR a ctx _ =>
      have hC_le := plug_leafSize_le ctx C
      simp only [plug, BinSetMultilinFormula.leafSize]
      have := a.one_le_leafSize_le_size.1
      omega

end BinCtx

-- Find a balanced degree-centroid `(ctx, C)` inside a zero-free well-formed `BinSetMultilinFormula`.
private def findDegCentroid {R : Type} {d : Nat} {w : WordSig d} (d_target : Nat) :
    BinSetMultilinFormula R w → BinCtx R w × BinSetMultilinFormula R w
  | .zero S => (.hole, .zero S)
  | .const c => (.hole, .const c)
  | .var i a => (.hole, .var i a)
  | .smul c f =>
      let res := findDegCentroid d_target f
      (.smul c res.1, res.2)
  | .add a b =>
      let res := findDegCentroid d_target a
      (.addL res.1 b, res.2)
  | .mul a b =>
      if 2 * d_target < 3 * a.blockSet.card then
        let res := findDegCentroid d_target a
        (.mulL res.1 b, res.2)
      else if 2 * d_target < 3 * b.blockSet.card then
        let res := findDegCentroid d_target b
        (.mulR a res.1, res.2)
      else if d_target ≤ 3 * a.blockSet.card then
        (.mulL .hole b, a)
      else
        (.mulR a .hole, b)

private theorem findDegCentroid_spec {R : Type} {d : Nat} {w : WordSig d} (d_target : Nat)
    (hd : 2 ≤ d_target) (F : BinSetMultilinFormula R w) (hWF : F.WellFormed)
    (hzf : binIsZeroFree F = true) (hbig : 2 * d_target < 3 * F.blockSet.card) :
    let res := findDegCentroid d_target F
    res.1.plug res.2 = F ∧
    res.2.WellFormed ∧
    binIsZeroFree res.2 = true ∧
    d_target ≤ 3 * res.2.blockSet.card ∧
    3 * res.2.blockSet.card ≤ 2 * d_target := by
  induction F with
  | zero S => simp [binIsZeroFree] at hzf
  | const c => simp [BinSetMultilinFormula.blockSet] at hbig
  | var i a => simp [BinSetMultilinFormula.blockSet] at hbig; omega
  | smul c f ih =>
      simp only [BinSetMultilinFormula.WellFormed, binIsZeroFree,
        BinSetMultilinFormula.blockSet] at hWF hzf hbig
      have h := ih hWF hzf hbig
      simpa [findDegCentroid, BinCtx.plug] using h
  | add a b iha _ =>
      simp only [BinSetMultilinFormula.WellFormed, binIsZeroFree, Bool.and_eq_true,
        BinSetMultilinFormula.blockSet] at hWF hzf hbig
      have h := iha hWF.1 hzf.1 hbig
      simpa [findDegCentroid, BinCtx.plug] using h
  | mul a b iha ihb =>
      simp only [BinSetMultilinFormula.WellFormed, binIsZeroFree, Bool.and_eq_true,
        BinSetMultilinFormula.blockSet] at hWF hzf hbig
      have hcard : (a.blockSet ∪ b.blockSet).card = a.blockSet.card + b.blockSet.card :=
        Finset.card_union_of_disjoint hWF.2.2.1
      rw [hcard] at hbig
      dsimp only [findDegCentroid]
      split_ifs with ha hb ha_lo
      · simpa [BinCtx.plug] using iha hWF.1 hzf.1 ha
      · simpa [BinCtx.plug] using ihb hWF.2.1 hzf.2 hb
      · dsimp only
        exact ⟨rfl, hWF.1, hzf.1, ha_lo, by omega⟩
      · dsimp only
        exact ⟨rfl, hWF.2.1, hzf.2, by omega, by omega⟩

-- Multiply a non-empty list of well-formed `BinSetMultilinFormula`s into one binary factor.
private def binMulList {R : Type} [One R] {d : Nat} {w : WordSig d} :
    List (BinSetMultilinFormula R w) → BinSetMultilinFormula R w
  | [] => .const 1
  | [x] => x
  | x :: xs => .mul x (binMulList xs)

private theorem binMulList_spec {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d} :
    ∀ (bs : List (BinSetMultilinFormula R w)),
      bs ≠ [] →
      (∀ b ∈ bs, b.WellFormed ∧ b.blockSet.Nonempty) →
      bs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) →
      (binMulList bs).WellFormed ∧
      (binMulList bs).blockSet = bs.foldr (fun b acc => b.blockSet ∪ acc) ∅ ∧
      (binMulList bs).eval = (bs.map BinSetMultilinFormula.eval).prod
  | [], hne, _, _ => absurd rfl hne
  | [b], _, hb, _ => by
      have h1 := hb b List.mem_cons_self
      simp [binMulList, h1.1]
  | b :: b' :: bs, _, hb, hpw => by
      have hpw' := List.pairwise_cons.mp hpw
      have hb1 := hb b List.mem_cons_self
      have ih := binMulList_spec (b' :: bs) (List.cons_ne_nil _ _)
        (fun x hx => hb x (List.mem_cons_of_mem b hx)) hpw'.2
      have hdisj : Disjoint b.blockSet (binMulList (b' :: bs)).blockSet := by
        rw [ih.2.1]
        have hfold : ∀ (ls : List (BinSetMultilinFormula R w)),
            (∀ x ∈ ls, Disjoint b.blockSet x.blockSet) →
            Disjoint b.blockSet (ls.foldr (fun x acc => x.blockSet ∪ acc) ∅) := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons y ys ihy =>
              simp only [List.foldr_cons]
              exact Finset.disjoint_union_right.mpr
                ⟨hls y List.mem_cons_self, ihy fun z hz => hls z (List.mem_cons_of_mem y hz)⟩
        exact hfold (b' :: bs) hpw'.1
      have hne_tail : (binMulList (b' :: bs)).blockSet.Nonempty := by
        rw [ih.2.1]
        simp only [List.foldr_cons]
        exact ((hb b' (List.mem_cons_of_mem b List.mem_cons_self)).2).mono
          Finset.subset_union_left
      simp only [binMulList, BinSetMultilinFormula.WellFormed, BinSetMultilinFormula.blockSet,
        BinSetMultilinFormula.eval, List.foldr_cons, List.map_cons, List.prod_cons]
      exact ⟨⟨hb1.1, ih.1, hdisj, hb1.2, hne_tail⟩, by rw [ih.2.1]; rfl, by rw [ih.2.2]; rfl⟩

/-- Structural invariant of a single multiplicative factor list `factors` in `Lemma 13`:
every factor is well-formed with nonempty `blockSet`, factors are pairwise disjoint partitioning `S`,
`ℓ := factors.length ≥ 1`, `S.card ≤ 3 ^ (ℓ - 1)`, `3 ^ (ℓ - 1) ≤ 2 ^ (ℓ - 1) * S.card`, and for
every `j < ℓ`, `S.card ≤ 3 ^ (j + 1) * factors[j].blockSet.card`. -/
def CentroidProductTerm {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (S : Finset (Fin d)) (factors : List (BinSetMultilinFormula R w)) : Prop :=
  (∀ g ∈ factors, g.WellFormed ∧ g.blockSet.Nonempty) ∧
  factors.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) ∧
  factors.foldr (fun g acc => g.blockSet ∪ acc) ∅ = S ∧
  factors ≠ [] ∧
  S.card ≤ 3 ^ (factors.length - 1) ∧
  3 ^ (factors.length - 1) ≤ 2 ^ (factors.length - 1) * S.card ∧
  ∀ (j : Nat) (hj : j < factors.length),
    S.card ≤ 3 ^ (j + 1) * factors[j].blockSet.card

-- Zero-free induction proving `Lemma 13`.
private theorem ks22_product_lemma_aux {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d} :
    ∀ (N : Nat) (F : BinSetMultilinFormula R w),
      F.leafSize ≤ N → F.WellFormed → binIsZeroFree F = true → 1 ≤ F.blockSet.card →
      ∃ summands : List (R × List (BinSetMultilinFormula R w)),
        summands.length ≤ F.leafSize ∧
        F.eval = (summands.map fun p => p.1 • (p.2.map BinSetMultilinFormula.eval).prod).sum ∧
        ∀ p ∈ summands, CentroidProductTerm F.blockSet p.2 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
      intro F hN hWF hzf hS1
      by_cases h1 : F.blockSet.card ≤ 1
      · have hcard1 : F.blockSet.card = 1 := by omega
        refine ⟨[(1, [F])], by simp [F.one_le_leafSize_le_size.1], ?_, ?_⟩
        · simp
        · intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          refine ⟨fun g hg => ?_, by simp, by simp, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
          · simp only [List.mem_singleton] at hg; subst hg
            exact ⟨hWF, Finset.card_pos.mp hS1⟩
          · simp [hcard1]
          · simp [hcard1]
          · intro j hj
            simp only [List.length_singleton] at hj
            have hj0 : j = 0 := by omega
            subst hj0
            simp [hcard1]
      · have hS2 : 2 ≤ F.blockSet.card := by omega
        have hbig : 2 * F.blockSet.card < 3 * F.blockSet.card := by omega
        set res := findDegCentroid F.blockSet.card F
        have hres := findDegCentroid_spec F.blockSet.card hS2 F hWF hzf hbig
        set ctx := res.1
        set C := res.2
        have hplug_eq : ctx.plug C = F := hres.1
        have hC_WF : C.WellFormed := hres.2.1
        have hC_zf : binIsZeroFree C = true := hres.2.2.1
        have hC_lo : F.blockSet.card ≤ 3 * C.blockSet.card := hres.2.2.2.1
        have hC_hi : 3 * C.blockSet.card ≤ 2 * F.blockSet.card := hres.2.2.2.2
        have hC_pos : 1 ≤ C.blockSet.card := by omega
        have hC_lt_card : C.blockSet.card < F.blockSet.card := by omega
        have hC_lt_leaf : C.leafSize < F.leafSize := by
          have := BinCtx.leafSize_strict_lt_of_blockSet_lt ctx C (hplug_eq ▸ hzf)
            (hplug_eq ▸ hC_lt_card)
          rwa [hplug_eq] at this
        have hinv := BinCtx.plug_invariants ctx C (hplug_eq ▸ hWF)
        rw [hplug_eq] at hinv
        have hsf_ne : ctx.sideFactors ≠ [] := by
          intro hnil
          have hcov := hinv.2.2.2.2.2.2.1
          rw [hnil, List.foldr_nil, Finset.union_empty] at hcov
          rw [← hcov] at hC_lt_card
          exact lt_irrefl _ hC_lt_card
        set P := binMulList ctx.sideFactors
        have hP := binMulList_spec ctx.sideFactors hsf_ne hinv.2.2.2.1 hinv.2.2.2.2.1
        have hdisj_PC : Disjoint P.blockSet C.blockSet := by
          rw [hP.2.1]
          exact hinv.2.2.2.2.2.1.symm
        have hcov_PC : P.blockSet ∪ C.blockSet = F.blockSet := by
          rw [hP.2.1, Finset.union_comm]
          exact hinv.2.2.2.2.2.2.1
        have hP_card_eq : P.blockSet.card + C.blockSet.card = F.blockSet.card := by
          rw [← Finset.card_union_of_disjoint hdisj_PC, hcov_PC]
        have hP_ne : P.blockSet.Nonempty := Finset.card_pos.mp (by omega)
        have hP_lo : F.blockSet.card ≤ 3 * P.blockSet.card := by omega
        obtain ⟨sumC, hsumC_len, hsumC_eval, hsumC_term⟩ :=
          ih C.leafSize (Nat.lt_of_lt_of_le hC_lt_leaf hN) C (le_rfl) hC_WF hC_zf hC_pos
        let termList := sumC.map fun p => (ctx.sideCoeff * p.1, P :: p.2)
        have htermList_eval :
            ctx.sideCoeff • ((ctx.sideFactors.map BinSetMultilinFormula.eval).prod * C.eval) =
              (termList.map fun p => p.1 • (p.2.map BinSetMultilinFormula.eval).prod).sum := by
          rw [← hP.2.2]
          dsimp only [termList]
          rw [hsumC_eval]
          clear hsumC_len hsumC_term hsumC_eval
          induction sumC with
          | nil => simp
          | cons q qs ihq =>
              simp only [List.map_cons, List.sum_cons, smul_add, mul_add] at ihq ⊢
              rw [← ihq, List.prod_cons, Algebra.mul_smul_comm, mul_smul]
        have htermList_spec : ∀ p ∈ termList, CentroidProductTerm F.blockSet p.2 := by
          intro p hp
          rw [List.mem_map] at hp
          rcases hp with ⟨q, hq, rfl⟩
          have hqt := hsumC_term q hq
          have hdisj_P_q : ∀ g ∈ q.2, Disjoint P.blockSet g.blockSet := by
            intro g hg
            have hsub_gen : ∀ (ls : List (BinSetMultilinFormula R w)) {g},
                g ∈ ls → g.blockSet ⊆ ls.foldr (fun x acc => x.blockSet ∪ acc) ∅ := by
              intro ls g hgls
              induction ls with
              | nil => nomatch hgls
              | cons x xs ihx =>
                  simp only [List.foldr_cons]
                  rcases List.mem_cons.mp hgls with rfl | hxs
                  · exact Finset.subset_union_left
                  · exact Finset.Subset.trans (ihx hxs) Finset.subset_union_right
            have hsub := hsub_gen q.2 hg
            rw [hqt.2.2.1] at hsub
            exact Disjoint.mono_right hsub hdisj_PC
          have hlen_eq : (P :: q.2).length - 1 = (q.2.length - 1) + 1 := by
            obtain ⟨g₀, tl, hq_eq⟩ := List.exists_cons_of_ne_nil hqt.2.2.2.1
            simp [hq_eq]
          refine ⟨?_, ?_, ?_, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact ⟨hP.1, hP_ne⟩
            · exact hqt.1 g hg'
          · exact List.pairwise_cons.mpr ⟨hdisj_P_q, hqt.2.1⟩
          · simp only [List.foldr_cons]
            rw [hqt.2.2.1, hcov_PC]
          · rw [hlen_eq, pow_succ']
            exact Nat.le_trans hC_lo (Nat.mul_le_mul_left 3 hqt.2.2.2.2.1)
          · rw [hlen_eq, pow_succ', pow_succ']
            have h1 : 3 * 3 ^ (q.2.length - 1) ≤ 3 * (2 ^ (q.2.length - 1) * C.blockSet.card) :=
              Nat.mul_le_mul_left 3 hqt.2.2.2.2.2.1
            have h2 : 3 * (2 ^ (q.2.length - 1) * C.blockSet.card) ≤
                2 * 2 ^ (q.2.length - 1) * F.blockSet.card := by
              have : 2 ^ (q.2.length - 1) * (3 * C.blockSet.card) ≤
                  2 ^ (q.2.length - 1) * (2 * F.blockSet.card) :=
                Nat.mul_le_mul_left _ hC_hi
              nlinarith
            exact le_trans h1 h2
          · intro j hj
            cases j with
            | zero =>
                simpa using hP_lo
            | succ j' =>
                simp only [List.getElem_cons_succ, List.length_cons] at hj ⊢
                have hq_j := hqt.2.2.2.2.2.2 j' (Nat.lt_of_succ_lt_succ hj)
                calc
                  F.blockSet.card ≤ 3 * C.blockSet.card := hC_lo
                  _ ≤ 3 * (3 ^ (j' + 1) * q.2[j'].blockSet.card) := Nat.mul_le_mul_left 3 hq_j
                  _ = 3 ^ (j' + 1 + 1) * q.2[j'].blockSet.card := by rw [pow_succ']; ring
        have hF1 := BinCtx.plug_pruneZero_drop ctx C (hplug_eq ▸ hWF) (hplug_eq ▸ hzf)
        have hpz := binPruneZero_spec (ctx.plug (.zero C.blockSet)) hinv.2.1
        set F₁ := binPruneZero (ctx.plug (.zero C.blockSet))
        rcases hF1 with ⟨S₁, hF1_zero⟩ | ⟨hF1_zf, hF1_leaf⟩
        · refine ⟨termList, ?_, ?_, htermList_spec⟩
          · simp only [termList, List.length_map]
            exact le_trans hsumC_len (Nat.le_of_lt hC_lt_leaf)
          · have hF1_ev0 : (ctx.plug (.zero C.blockSet)).eval = 0 := by
              rw [← hpz.2.2.1, hF1_zero]; rfl
            rw [hinv.2.2.2.2.2.2.2, hF1_ev0, zero_add, htermList_eval]
        · have hF1_block : F₁.blockSet = F.blockSet := hpz.2.1.trans hinv.2.2.1
          rw [hplug_eq] at hF1_leaf
          have hC_leaf_pos : 1 ≤ C.leafSize := C.one_le_leafSize_le_size.1
          have hF1_lt : F₁.leafSize < N := by omega
          have hF1_card : 1 ≤ F₁.blockSet.card := by rw [hF1_block]; exact hS1
          obtain ⟨sum1, hsum1_len, hsum1_eval, hsum1_term⟩ :=
            ih F₁.leafSize hF1_lt F₁ le_rfl hpz.1 hF1_zf hF1_card
          refine ⟨sum1 ++ termList, ?_, ?_, ?_⟩
          · simp only [List.length_append, termList, List.length_map]
            omega
          · rw [hinv.2.2.2.2.2.2.2, ← hpz.2.2.1, hsum1_eval, htermList_eval, List.map_append,
              List.sum_append]
          · intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · rw [← hF1_block]
              exact hsum1_term p hp1
            · exact htermList_spec p hp2

/-- **Saptharishi Centroid Product Lemma (`ks22_product_lemma`, `Lemma 13`):**
Every well-formed `BinSetMultilinFormula F` with `1 ≤ F.blockSet.card` decomposes as a sum of
at most `F.leafSize` scaled disjoint products satisfying `CentroidProductTerm F.blockSet`:
- `s ≤ F.leafSize`,
- `F.eval = ∑ (c_i • ∏ F_{i,j}.eval)`,
- geometric decay `|F.blockSet| ≤ 3 ^ (j + 1) * |F_{i,j}.blockSet|` and
  `(3 / 2) ^ (ℓ_i - 1) ≤ |F.blockSet| ≤ 3 ^ (ℓ_i - 1)`. -/
theorem ks22_product_lemma (R : Type) [CommSemiring R] {d : Nat} {w : WordSig d}
    (F : BinSetMultilinFormula R w) (hWF : F.WellFormed) (hS : 1 ≤ F.blockSet.card) :
    ∃ summands : List (R × List (BinSetMultilinFormula R w)),
      summands.length ≤ F.leafSize ∧
      F.eval = (summands.map fun p => p.1 • (p.2.map BinSetMultilinFormula.eval).prod).sum ∧
      ∀ p ∈ summands, CentroidProductTerm F.blockSet p.2 := by
  have hpz := binPruneZero_spec F hWF
  set F' := binPruneZero F
  rcases hpz.2.2.2.2 with ⟨S, h0⟩ | hzf
  · refine ⟨[], Nat.zero_le _, ?_, fun _ hm => by simp at hm⟩
    rw [← hpz.2.2.1, h0]
    simp [BinSetMultilinFormula.eval]
  · have hS' : 1 ≤ F'.blockSet.card := by rw [hpz.2.1]; exact hS
    obtain ⟨summands, hlen, heval, hterm⟩ :=
      ks22_product_lemma_aux F'.leafSize F' le_rfl hpz.1 hzf hS'
    refine ⟨summands, le_trans hlen hpz.2.2.2.1, hpz.2.2.1.symm.trans heval, fun p hp => ?_⟩
    rw [← hpz.2.1]
    exact hterm p hp

/-- General arithmetic formula centroid-balancing bridge via
`ArithmeticFormulaCentroidBalancingCore.balanceFormula`: any `{+, *}` `ArithFormula R n` admits an
equivalent balanced formula (`toMvPoly` & `evalRing` preserved) of leaf size `≤ 2 * F.leafSize ^ 2`,
circuit depth `≤ 3 * ceilLog2 F.leafSize`, and product-depth `≤ 2 * ceilLog2 F.leafSize`. -/
theorem ks22_arithFormula_centroid_bridge {R S : Type*} [CommSemiring R] [CommSemiring S]
    {n : Nat} (φ : R →+* S) (x : Fin n → S) (F : ArithFormula R n) :
    let B := balanceFormula F
    B.toMvPoly = F.toMvPoly ∧
    B.evalRing φ x = F.evalRing φ x ∧
    B.leafSize ≤ 2 * F.leafSize ^ 2 ∧
    B.depth ≤ 3 * ceilLog2 F.leafSize ∧
    B.prodDepth ≤ 2 * ceilLog2 F.leafSize :=
  ⟨balanceFormula_toMvPoly F, balanceFormula_evalRing φ x F,
    balanceFormula_leafSize_le F, balanceFormula_depth_le F, balanceFormula_prodDepth_le F⟩

/-! ## Section 4: Unbounded-Depth Set-Multilinear Formula Lower Bounds (`Theorem 12`) & Errata Counterexamples -/

/-- Structural coordinate-partition form of `CentroidProductTerm`, independent of formula ASTs. -/
def CentroidBlockChain {d : Nat} (S : Finset (Fin d)) (ps : List (Finset (Fin d))) : Prop :=
  (∀ A ∈ ps, A.Nonempty) ∧
  ps.Pairwise Disjoint ∧
  ps.foldr (· ∪ ·) ∅ = S ∧
  ps ≠ [] ∧
  S.card ≤ 3 ^ (ps.length - 1) ∧
  3 ^ (ps.length - 1) ≤ 2 ^ (ps.length - 1) * S.card ∧
  ∀ (j : Nat) (hj : j < ps.length), S.card ≤ 3 ^ (j + 1) * ps[j].card

-- Extract `CentroidBlockChain` from `CentroidProductTerm`.
private theorem centroidBlockChain_of_productTerm {R : Type} [CommSemiring R] {d : Nat}
    {w : WordSig d} {S : Finset (Fin d)} {factors : List (BinSetMultilinFormula R w)}
    (h : CentroidProductTerm S factors) :
    CentroidBlockChain S (factors.map BinSetMultilinFormula.blockSet) := by
  refine ⟨?_, ?_, ?_, by simp [h.2.2.2.1], by simpa using h.2.2.2.2.1,
    by simpa using h.2.2.2.2.2.1, fun j hj => ?_⟩
  · intro A hA
    rw [List.mem_map] at hA
    rcases hA with ⟨g, hg, rfl⟩
    exact (h.1 g hg).2
  · have hpw := h.2.1
    clear h
    induction factors with
    | nil => simp
    | cons x xs ih =>
        have hpw' := List.pairwise_cons.mp hpw
        simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun B hB => ?_, ih hpw'.2⟩
        rw [List.mem_map] at hB
        rcases hB with ⟨y, hy, rfl⟩
        exact hpw'.1 y hy
  · rw [List.foldr_map]
    exact h.2.2.1
  · simp only [List.length_map] at hj
    simpa [List.getElem_map] using h.2.2.2.2.2.2 j hj

-- Key exponential transfer `3^4 * 2^11 <= 3^11` scaled to `4 * l`.
private theorem three_pow_four_mul_two_pow_eleven_le (l : Nat) :
    3 ^ (4 * l) * 2 ^ (11 * l) ≤ 3 ^ (11 * l) := by
  have hbase : 3 ^ 4 * 2 ^ 11 ≤ 3 ^ 11 := by norm_num
  have hpow := Nat.pow_le_pow_left hbase l
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow
  exact hpow

-- First-quarter block lower bound `S.card ^ 5 * 2 ^ 11 ≤ 3 ^ 11 * A.card ^ 16` for `j < ℓ / 4`.
private theorem centroidBlockChain_first_quarter_card_lb {d : Nat} {S : Finset (Fin d)}
    {ps : List (Finset (Fin d))} (hc : CentroidBlockChain S ps) (hS : 1 ≤ S.card)
    {j : Nat} (hj_q : j < ps.length / 4) :
    S.card ^ 5 * 2 ^ 11 ≤ 3 ^ 11 * ps[j].card ^ 16 := by
  set l := ps.length
  have hl_pos : 1 ≤ l := Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr hc.2.2.2.1)
  have h4j : 16 * (j + 1) ≤ 4 * l := by omega
  have h3_16 : 3 ^ (16 * (j + 1)) ≤ 3 ^ (4 * l) := Nat.pow_le_pow_right (by omega) h4j
  have hpow11 := Nat.pow_le_pow_left hc.2.2.2.2.2.1 11
  rw [← pow_mul, mul_pow, ← pow_mul] at hpow11
  have hpow11' : 3 ^ (11 * (l - 1)) ≤ 2 ^ (11 * (l - 1)) * S.card ^ 11 := by
    simpa [mul_comm 11 (l - 1)] using hpow11
  have hsplit_l : 11 * l = 11 + 11 * (l - 1) := by omega
  have h3_4l : 3 ^ (4 * l) * 2 ^ 11 ≤ 3 ^ 11 * S.card ^ 11 := by
    have hmul : 3 ^ (4 * l) * 2 ^ 11 * 2 ^ (11 * (l - 1)) ≤
        3 ^ 11 * S.card ^ 11 * 2 ^ (11 * (l - 1)) := by
      calc
        3 ^ (4 * l) * 2 ^ 11 * 2 ^ (11 * (l - 1))
            = 3 ^ (4 * l) * (2 ^ 11 * 2 ^ (11 * (l - 1))) := Nat.mul_assoc _ _ _
        _ = 3 ^ (4 * l) * 2 ^ (11 * l) := by rw [← pow_add, ← hsplit_l]
        _ ≤ 3 ^ (11 * l) := three_pow_four_mul_two_pow_eleven_le l
        _ = 3 ^ 11 * 3 ^ (11 * (l - 1)) := by rw [hsplit_l, pow_add]
        _ ≤ 3 ^ 11 * (2 ^ (11 * (l - 1)) * S.card ^ 11) := Nat.mul_le_mul_left _ hpow11'
        _ = 3 ^ 11 * S.card ^ 11 * 2 ^ (11 * (l - 1)) := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega : 0 < 2))
  have hj_len : j < l := by omega
  have hj_lb := Nat.pow_le_pow_left (hc.2.2.2.2.2.2 j hj_len) 16
  rw [mul_pow, ← pow_mul] at hj_lb
  have hj_lb' : S.card ^ 16 ≤ 3 ^ (16 * (j + 1)) * ps[j].card ^ 16 := by
    simpa [mul_comm (j + 1) 16] using hj_lb
  have h16 : S.card ^ 16 * 2 ^ 11 ≤ 3 ^ 11 * S.card ^ 11 * ps[j].card ^ 16 := by
    calc
      S.card ^ 16 * 2 ^ 11
          ≤ 3 ^ (16 * (j + 1)) * ps[j].card ^ 16 * 2 ^ 11 := Nat.mul_le_mul_right _ hj_lb'
      _ = 3 ^ (16 * (j + 1)) * 2 ^ 11 * ps[j].card ^ 16 := by ac_rfl
      _ ≤ 3 ^ (4 * l) * 2 ^ 11 * ps[j].card ^ 16 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3_16)
      _ ≤ 3 ^ 11 * S.card ^ 11 * ps[j].card ^ 16 := Nat.mul_le_mul_right _ h3_4l
  have hS11_pos : 0 < S.card ^ 11 := Nat.pow_pos hS
  have hmul_S : (S.card ^ 5 * 2 ^ 11) * S.card ^ 11 ≤ (3 ^ 11 * ps[j].card ^ 16) * S.card ^ 11 := by
    calc
      (S.card ^ 5 * 2 ^ 11) * S.card ^ 11 = S.card ^ 5 * S.card ^ 11 * 2 ^ 11 := by ac_rfl
      _ = S.card ^ (5 + 11) * 2 ^ 11 := by rw [← pow_add]
      _ = S.card ^ 16 * 2 ^ 11 := rfl
      _ ≤ 3 ^ 11 * S.card ^ 11 * ps[j].card ^ 16 := h16
      _ = 3 ^ 11 * ps[j].card ^ 16 * S.card ^ 11 := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hmul_S hS11_pos

-- Sum of `natAbs (signSum σ A)` over a list `ps` equals `∑ j : Fin ps.length, ...`.
private theorem sum_natAbs_signSum_list {d : Nat} (σ : Fin d → Bool)
    (ps : List (Finset (Fin d))) :
    (ps.map fun A => (signSum σ A).natAbs).sum =
      ∑ j : Fin ps.length, (signSum σ ps[j]).natAbs := by
  induction ps with
  | nil => simp
  | cons A xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
      exact congrArg ((signSum σ A).natAbs + ·) ih

/-- **Repaired Unbounded-Depth Block Concentration `[KS22-E4]` (`ks22_claim15_first_quarter_concentration`):**
Replacing the false `3ℓ/4` threshold invariant (`[KS22-E4]`) with the first quarter `⌊ℓ/4⌋` and
`(Nat.log 2 S.card) / 100` weight threshold (`256 ≤ Nat.log 2 S.card`), any `CentroidBlockChain S ps`
obeys `signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ (Nat.log 2 S.card) / 100) ^ 60 *
  S.card ^ (Nat.log 2 S.card) ≤ 1`. -/
theorem ks22_claim15_first_quarter_concentration {d : Nat} (S : Finset (Fin d))
    (ps : List (Finset (Fin d))) (hc : CentroidBlockChain S ps)
    (hm : 256 ≤ Nat.log 2 S.card) :
    let m := Nat.log 2 S.card
    signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ m / 100) ^ 60 *
      (S.card : ℚ) ^ m ≤ 1 := by
  set m := Nat.log 2 S.card
  set l := ps.length
  set q := l / 4
  set t := m / 100
  set z := q - t
  have hS1 : 1 ≤ S.card := by
    by_contra h0
    have he : S.card = 0 := by omega
    simp [m, he] at hm
  have h2m_le_S : 2 ^ m ≤ S.card := Nat.pow_log_le_self 2 (by omega)
  have hl_pos : 1 ≤ l := Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr hc.2.2.2.1)
  have h3_lt_4 : 3 ^ (l - 1) < 2 ^ (2 * (l - 1)) := by
    by_cases hl1 : l = 1
    · have h2_le_S : 2 ≤ S.card :=
        Nat.le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ m)) h2m_le_S
      have hc_len := hc.2.2.2.2.1
      dsimp only [l] at hl1
      rw [hl1, Nat.sub_self, pow_zero] at hc_len
      omega
    · have hl2 : 1 ≤ l - 1 := by omega
      have hlt : 3 ^ (l - 1) < 4 ^ (l - 1) := Nat.pow_lt_pow_left (by omega) (by omega)
      rwa [show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul] at hlt
  have h2m_lt_2l : 2 ^ m < 2 ^ (2 * (l - 1)) := Nat.lt_of_le_of_lt (Nat.le_trans h2m_le_S hc.2.2.2.2.1) h3_lt_4
  have hm_lt_2l : m < 2 * (l - 1) := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2m_lt_2l
  have hq_lb : m + 4 ≤ 8 * q + 7 := by omega
  have ht_lt_q : t < q := by omega
  have hz1 : 1 ≤ z := by omega
  have hz_add : z + t = q := by omega
  let Bfn : Fin q → Finset (Fin d) := fun j => ps[j.1]
  let E : Finset (Fin q) → (Fin d → Bool) → Prop := fun J σ => ∀ j ∈ J, signSum σ (Bfn j) = 0
  let sJ : Finset (Finset (Fin q)) := Finset.powersetCard z Finset.univ
  have hcover : ∀ σ, (ps.map fun A => (signSum σ A).natAbs).sum ≤ t → ∃ J ∈ sJ, E J σ := by
    intro σ hle
    let nz : Finset (Fin q) := Finset.univ.filter fun j : Fin q => signSum σ (Bfn j) ≠ 0
    have hnz_le : nz.card ≤ t := by
      have hsum_q : (∑ j ∈ nz, 1) ≤ ∑ j : Fin q, (signSum σ (Bfn j)).natAbs := by
        have h1 : ∑ j ∈ nz, 1 ≤ ∑ j ∈ nz, (signSum σ (Bfn j)).natAbs := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hne := (Finset.mem_filter.mp hj).2
          omega
        exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _))
      have hql : q ≤ l := Nat.div_le_self l 4
      have hsplit : (ps.map fun A => (signSum σ A).natAbs).sum =
          ∑ j : Fin l, (signSum σ ps[j]).natAbs := sum_natAbs_signSum_list σ ps
      have hq_le_l : ∑ j : Fin q, (signSum σ (Bfn j)).natAbs ≤
          ∑ j : Fin l, (signSum σ ps[j]).natAbs := by
        have heq_f : ∑ j : Fin q, (signSum σ (Bfn j)).natAbs =
            ∑ j : Fin q, (fun i : Fin l => (signSum σ ps[i]).natAbs) (Fin.castLE hql j) := rfl
        rw [heq_f]
        have hinj : Function.Injective (Fin.castLE hql) := Fin.castLE_injective hql
        have himg := Finset.sum_image (f := fun i : Fin l => (signSum σ ps[i]).natAbs)
          (s := (Finset.univ : Finset (Fin q))) (g := Fin.castLE hql) (fun x _ y _ h => hinj h)
        rw [← himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum_q
      omega
    have hz_le_compl : z ≤ (nzᶜ).card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hz_le_compl
    refine ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ_card⟩, fun j hj => ?_⟩
    by_contra hne
    exact (Finset.mem_compl.mp (hJ_sub hj)) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  have hunion :
      signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ t) ≤
        ∑ J ∈ sJ, signProb d (E J) :=
    signProb_le_sum_finset sJ E _ hcover
  have hpw_get := List.pairwise_iff_getElem.mp hc.2.1
  have hJ_bound : ∀ J ∈ sJ,
      signProb d (E J) ^ 32 * (S.card : ℚ) ^ (5 * z) ≤ 1 := by
    intro J hJ
    have hJ_card : J.card = z := (Finset.mem_powersetCard.mp hJ).2
    have hdisj_J : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (Bfn j) (Bfn j') := by
      intro j _ j' _ hne
      rcases lt_trichotomy j.1 j'.1 with hlt | heq | hgt
      · exact hpw_get j.1 j'.1 (by omega) (by omega) hlt
      · exact False.elim (hne (Fin.ext heq))
      · exact (hpw_get j'.1 j.1 (by omega) (by omega) hgt).symm
    have hloc : ∀ j : Fin q, ∀ σ₁ σ₂,
        (∀ i ∈ Bfn j, σ₁ i = σ₂ i) →
        (signSum σ₁ (Bfn j) = 0 ↔ signSum σ₂ (Bfn j) = 0) := by
      intro j σ₁ σ₂ hag
      have hsum_eq : signSum σ₁ (Bfn j) = signSum σ₂ (Bfn j) := by
        unfold signSum
        exact Finset.sum_congr rfl fun i hi => by rw [hag i hi]
      rw [hsum_eq]
    have hprod : signProb d (E J) = ∏ j ∈ J, signProb d (fun σ => signSum σ (Bfn j) = 0) :=
      signProb_forall_disjoint_eq J Bfn hdisj_J _ hloc
    rw [hprod, ← Finset.prod_pow]
    have hper : ∀ j ∈ J,
        (signProb d (fun σ => signSum σ (Bfn j) = 0)) ^ 32 ≤ 1 / (S.card : ℚ) ^ 5 := by
      intro j _
      have hj_ne := hc.1 (Bfn j) (List.getElem_mem _)
      have hB_pos : 1 ≤ (Bfn j).card := Finset.card_pos.mpr hj_ne
      have hsq := signProb_signSum_sq_le (T := 2 * (Bfn j).card) (by omega) hB_pos (by omega)
      have hpow16 := pow_le_pow_left₀ (sq_nonneg _) hsq 16
      rw [← pow_mul, show 2 * 16 = 32 by norm_num] at hpow16
      have hcard_lb := centroidBlockChain_first_quarter_card_lb hc hS1 j.isLt
      have hnum : (4 / (3 * ((2 * (Bfn j).card : Nat) : ℚ))) ^ 16 ≤ 1 / (S.card : ℚ) ^ 5 := by
        rw [div_pow]
        have hden_pos : (0 : ℚ) < (3 * ((2 * (Bfn j).card : Nat) : ℚ)) ^ 16 := by positivity
        rw [div_le_div_iff₀ hden_pos (by positivity), one_mul]
        have hq_lb : (S.card : ℚ) ^ 5 * 2 ^ 11 ≤ 3 ^ 11 * ((Bfn j).card : ℚ) ^ 16 := by
          exact_mod_cast hcard_lb
        have hlhs : (4 : ℚ) ^ 16 * (S.card : ℚ) ^ 5 = 2 ^ 21 * ((S.card : ℚ) ^ 5 * 2 ^ 11) := by ring
        have hrhs : (3 * ((2 * (Bfn j).card : Nat) : ℚ)) ^ 16 =
            2 ^ 16 * 3 ^ 5 * (3 ^ 11 * ((Bfn j).card : ℚ) ^ 16) := by
          push_cast
          ring
        rw [hlhs, hrhs]
        nlinarith [show (0 : ℚ) ≤ 3 ^ 11 * ((Bfn j).card : ℚ) ^ 16 by positivity]
      exact hpow16.trans hnum
    have hprod_gen : ∀ (J' : Finset (Fin q)),
        (∀ j ∈ J', (signProb d (fun σ => signSum σ (Bfn j) = 0)) ^ 32 ≤ 1 / (S.card : ℚ) ^ 5) →
        ∏ j ∈ J', (signProb d (fun σ => signSum σ (Bfn j) = 0)) ^ 32 ≤
          ∏ _j ∈ J', (1 / (S.card : ℚ) ^ 5) := by
      intro J' hJ'
      induction J' using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hJ' a (Finset.mem_insert_self a s))
            (ih fun j hj => hJ' j (Finset.mem_insert_of_mem hj))
            (Finset.prod_nonneg fun _ _ => pow_nonneg (signProb_nonneg d _) _)
            (by positivity)
    have hprod_le := hprod_gen J hper
    rw [Finset.prod_const, hJ_card, div_pow, one_pow, ← pow_mul] at hprod_le
    exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hS1) _)).mp hprod_le
  have hsum_list : ∑ J ∈ sJ, signProb d (E J) = (sJ.toList.map fun J => signProb d (E J)).sum :=
    (Finset.sum_map_toList sJ (fun J => signProb d (E J))).symm
  have hmink := rat_sum_pow_le_of_mul_pow sJ.toList (fun J => signProb d (E J)) (fun _ => 1)
    ((S.card : ℚ) ^ (5 * z)) (by omega : 1 ≤ 32) (by positivity)
    (fun _ _ => signProb_nonneg d _) (fun _ _ => by norm_num)
    (fun J hJ => hJ_bound J (Finset.mem_toList.mp hJ))
  have hsJ_sum1 : (sJ.toList.map fun _ => (1 : ℚ)).sum = (sJ.card : ℚ) := by
    simp [Finset.length_toList]
  rw [← hsum_list, hsJ_sum1] at hmink
  have hsJ_le : (sJ.card : ℚ) ≤ (2 : ℚ) ^ q := by
    have hch : sJ.card = Nat.choose q z := by
      simp [sJ, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hch]
    exact_mod_cast choose_le_two_pow q z
  have hp32 :
      signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ t) ^ 32 *
          (S.card : ℚ) ^ (5 * z) ≤ (2 : ℚ) ^ (32 * q) := by
    have hp_pow : signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ t) ^ 32 ≤
        (∑ J ∈ sJ, signProb d (E J)) ^ 32 :=
      pow_le_pow_left₀ (signProb_nonneg d _) hunion 32
    calc
      signProb d _ ^ 32 * (S.card : ℚ) ^ (5 * z)
          ≤ (∑ J ∈ sJ, signProb d (E J)) ^ 32 * (S.card : ℚ) ^ (5 * z) :=
            mul_le_mul_of_nonneg_right hp_pow (by positivity)
      _ ≤ (sJ.card : ℚ) ^ 32 := hmink
      _ ≤ ((2 : ℚ) ^ q) ^ 32 := pow_le_pow_left₀ (by positivity) hsJ_le 32
      _ = (2 : ℚ) ^ (32 * q) := by rw [← pow_mul, mul_comm q 32]
  have hp480 :
      signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ t) ^ 480 *
          (S.card : ℚ) ^ (75 * z) ≤ (2 : ℚ) ^ (480 * q) := by
    have h15 := pow_le_pow_left₀ (by positivity) hp32 15
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h15
    simpa [show 32 * 15 = 480 by norm_num, show 5 * z * 15 = 75 * z by ring,
      show 32 * q * 15 = 480 * q by ring] using h15
  have h8m_le : 8 * m ≤ 75 * z := by
    have hm_8q : m ≤ 8 * q + 3 := by omega
    have h100t : 100 * t ≤ m := Nat.mul_div_le m 100
    omega
  have hexp_marg : 480 * q ≤ m * (75 * z - 8 * m) := by
    have hm_8q : (m : Int) ≤ 8 * (q : Int) + 3 := by exact_mod_cast (by omega : m ≤ 8 * q + 3)
    have h100t : 100 * (t : Int) ≤ (m : Int) := by exact_mod_cast Nat.mul_div_le m 100
    have hzt : (z : Int) + (t : Int) = (q : Int) := by exact_mod_cast hz_add
    have hm_z : (256 : Int) ≤ (m : Int) := by exact_mod_cast hm
    have hsub_z : ((75 * z - 8 * m : Nat) : Int) = 75 * (z : Int) - 8 * (m : Int) := by
      omega
    have hz_bound : (480 : Int) * (q : Int) ≤ (m : Int) * (75 * (z : Int) - 8 * (m : Int)) := by
      nlinarith
    exact_mod_cast hsub_z ▸ hz_bound
  have hpow_dom : (2 : ℚ) ^ (480 * q) ≤ (S.card : ℚ) ^ (75 * z - 8 * m) := by
    calc
      (2 : ℚ) ^ (480 * q) ≤ (2 : ℚ) ^ (m * (75 * z - 8 * m)) :=
          pow_le_pow_right₀ (by norm_num) hexp_marg
      _ = ((2 : ℚ) ^ m) ^ (75 * z - 8 * m) := by rw [pow_mul]
      _ ≤ (S.card : ℚ) ^ (75 * z - 8 * m) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2m_le_S) _
  have hS_split : (S.card : ℚ) ^ (75 * z) =
      (S.card : ℚ) ^ (8 * m) * (S.card : ℚ) ^ (75 * z - 8 * m) := by
    rw [← pow_add, Nat.add_sub_cancel' h8m_le]
  have h480_8 :
      (signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ t) ^ 60 *
        (S.card : ℚ) ^ m) ^ 8 ≤ 1 ^ 8 := by
    have hpos : (0 : ℚ) < (S.card : ℚ) ^ (75 * z - 8 * m) := by positivity
    have hmul :
        (signProb d (fun σ => (ps.map fun A => (signSum σ A).natAbs).sum ≤ t) ^ 60 *
          (S.card : ℚ) ^ m) ^ 8 * (S.card : ℚ) ^ (75 * z - 8 * m) ≤
        1 ^ 8 * (S.card : ℚ) ^ (75 * z - 8 * m) := by
      rw [one_pow, one_mul, mul_pow, ← pow_mul, ← pow_mul, show 60 * 8 = 480 by norm_num,
        show m * 8 = 8 * m by ring, mul_assoc, ← hS_split]
      exact hp480.trans hpow_dom
    exact le_of_mul_le_mul_right hmul hpos
  exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) h480_8

/-- **Kush–Saraf '22 Unbounded-Depth Relative-Rank Concentration (`ks22_unbounded_relRank_ub`, `Lemma 14`):**
For any well-formed `BinSetMultilinFormula F` over `constWord d k` with `256 ≤ Nat.log 2 |F.blockSet|`:
`signProb d (fun σ => (F.leafSize : ℚ) * (1 / 2) ^ (k * (m / 100 + 1)) < relrkAt F F.toFormula σ) ^ 60 *
  |F.blockSet| ^ m ≤ F.leafSize ^ 60`. -/
theorem ks22_unbounded_relRank_ub (F : Type) [Field F] {d k : Nat} (hk : 1 ≤ k)
    (G : BinSetMultilinFormula F (constWord d k)) (hWF : G.WellFormed)
    (hm : 256 ≤ Nat.log 2 G.blockSet.card) :
    let m := Nat.log 2 G.blockSet.card
    signProb d (fun σ =>
      (G.leafSize : ℚ) * (1 / 2 : ℚ) ^ (k * (m / 100 + 1)) < relrkAt F G.toFormula σ) ^ 60 *
      (G.blockSet.card : ℚ) ^ m ≤
    (G.leafSize : ℚ) ^ 60 := by
  set m := Nat.log 2 G.blockSet.card
  have hS1 : 1 ≤ G.blockSet.card := by
    by_contra h0
    have he : G.blockSet.card = 0 := by omega
    simp [m, he] at hm
  obtain ⟨summands, hlen, heval, hterm⟩ := ks22_product_lemma F G hWF hS1
  have hcov : ∀ σ,
      (G.leafSize : ℚ) * (1 / 2 : ℚ) ^ (k * (m / 100 + 1)) < relrkAt F G.toFormula σ →
      ∃ p ∈ summands, (p.2.map fun g => (signSum σ g.blockSet).natAbs).sum ≤ m / 100 := by
    intro σ hgt
    by_contra hno
    push Not at hno
    let h := constWord_to_wordOfSign_natAbs d k σ
    have hto := G.toFormula_spec hWF
    have hpoly : (G.toFormula.reword h).eval =
        (summands.map fun p =>
          p.1 • ((p.2.map fun g => (g.reword h).eval).prod)).sum := by
      rw [G.toFormula.reword_eval h, hto.2.1, heval]
      clear hlen hterm hgt hno heval hto
      induction summands with
      | nil => simp [rewordPoly]
      | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, rewordPoly, map_add, map_smul, map_list_prod,
            List.map_map, Function.comp_def] at ih ⊢
          congr 1
          congr 1
          congr 1
          exact List.map_congr_left fun g _ => (g.reword_eval h).symm
    have hsum_rel : relrkAt F G.toFormula σ ≤
        (summands.map fun p =>
          (1 / 2 : ℚ) ^ (k * (p.2.map fun g => (signSum σ g.blockSet).natAbs).sum)).sum := by
      unfold relrkAt
      rw [G.toFormula_blockSet]
      change evalImbalancedRelRank F (wordOfSign k σ) G.blockSet (G.toFormula.reword h).eval ≤ _
      rw [hpoly]
      refine (evalImbalancedRelRank_list_sum_le F (wordOfSign k σ) G.blockSet _).trans ?_
      rw [List.map_map]
      have hdisj_gen : ∀ (ls : List (BinSetMultilinFormula F (constWord d k))),
          ls.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) →
          (ls.map fun g => (g.reword h).toFormula).Pairwise
            (fun a b => Disjoint a.blockSet b.blockSet) := by
        intro ls hpw
        induction ls with
        | nil => simp
        | cons x xs ihxs =>
            have hpw' := List.pairwise_cons.mp hpw
            simp only [List.map_cons, List.pairwise_cons]
            refine ⟨fun y hy => ?_, ihxs hpw'.2⟩
            rw [List.mem_map] at hy
            rcases hy with ⟨z, hz, rfl⟩
            rw [BinSetMultilinFormula.toFormula_blockSet, BinSetMultilinFormula.toFormula_blockSet,
              (x.reword_metrics h).1, (z.reword_metrics h).1]
            exact hpw'.1 z hz
      have hfold_gen : ∀ (ls : List (BinSetMultilinFormula F (constWord d k))),
          (ls.map fun g => (g.reword h).toFormula).foldr (fun f acc => f.blockSet ∪ acc) ∅ =
            ls.foldr (fun g acc => g.blockSet ∪ acc) ∅ := by
        intro ls
        induction ls with
        | nil => simp
        | cons x xs ihxs =>
            simp only [List.map_cons, List.foldr_cons, BinSetMultilinFormula.toFormula_blockSet,
              (x.reword_metrics h).1, ihxs]
      have hwt_gen : ∀ (ls : List (BinSetMultilinFormula F (constWord d k))),
          ((ls.map fun g => (g.reword h).toFormula).map
              fun f => (signedWeight (wordOfSign k σ) f.blockSet).natAbs).sum =
            k * (ls.map fun g => (signSum σ g.blockSet).natAbs).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons x xs ihxs =>
            simp only [List.map_cons, List.sum_cons, BinSetMultilinFormula.toFormula_blockSet,
              (x.reword_metrics h).1, ihxs]
            rw [natAbs_signedWeight_wordOfSign]
            ring
      have hsum_gen :
          ∀ (ls : List (F × List (BinSetMultilinFormula F (constWord d k)))),
            (∀ p ∈ ls, CentroidProductTerm G.blockSet p.2) →
            (ls.map (fun p =>
                evalImbalancedRelRank F (wordOfSign k σ) G.blockSet
                  (p.1 • (p.2.map fun g => (g.reword h).eval).prod))).sum ≤
              (ls.map fun p =>
                (1 / 2 : ℚ) ^ (k * (p.2.map fun g => (signSum σ g.blockSet).natAbs).sum)).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons]
            have hpt := hls p List.mem_cons_self
            have hsm : evalImbalancedRelRank F (wordOfSign k σ) G.blockSet
                (p.1 • (p.2.map fun g => (g.reword h).eval).prod) ≤
                evalImbalancedRelRank F (wordOfSign k σ) G.blockSet
                  (p.2.map fun g => (g.reword h).eval).prod :=
              evalImbalancedRelRank_smul_le F (wordOfSign k σ) G.blockSet p.1 _
            let gs := p.2.map fun g => (g.reword h).toFormula
            have hgs_WF : ∀ x ∈ gs, x.WellFormed := by
              intro x hx
              rw [List.mem_map] at hx
              rcases hx with ⟨g, hg, rfl⟩
              exact ((g.reword h).toFormula_spec (g.reword_wellFormed h (hpt.1 g hg).1)).1
            have hgs_disj : gs.Pairwise (fun a b => Disjoint a.blockSet b.blockSet) :=
              hdisj_gen p.2 hpt.2.1
            have hgs_cov : gs.foldr (fun f acc => f.blockSet ∪ acc) ∅ = G.blockSet :=
              (hfold_gen p.2).trans hpt.2.2.1
            have hgs_eval : (gs.map SetMultilinFormula.eval).prod =
                (p.2.map fun g => (g.reword h).eval).prod := by
              rw [List.map_map]
              congr 1
              refine List.map_congr_left fun g hg =>
                ((g.reword h).toFormula_spec (g.reword_wellFormed h (hpt.1 g hg).1)).2.1
            have hrb := (relRank_list_prod_bounds F (wordOfSign_isNonzero hk σ) gs hgs_WF hgs_disj).2
            rw [hgs_cov, hgs_eval, hwt_gen p.2] at hrb
            exact add_le_add (hsm.trans hrb) (ih fun q hq => hls q (List.mem_cons_of_mem p hq))
      simpa [Function.comp_def] using hsum_gen summands hterm
    have hle_sum : (summands.map fun p =>
          (1 / 2 : ℚ) ^ (k * (p.2.map fun g => (signSum σ g.blockSet).natAbs).sum)).sum ≤
        (summands.length : ℚ) * (1 / 2 : ℚ) ^ (k * (m / 100 + 1)) := by
      have hle_gen :
          ∀ (ls : List (F × List (BinSetMultilinFormula F (constWord d k)))),
            (∀ p ∈ ls, m / 100 < (p.2.map fun g => (signSum σ g.blockSet).natAbs).sum) →
            (ls.map fun p =>
                (1 / 2 : ℚ) ^ (k * (p.2.map fun g => (signSum σ g.blockSet).natAbs).sum)).sum ≤
              (ls.length : ℚ) * (1 / 2 : ℚ) ^ (k * (m / 100 + 1)) := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have h1 : m / 100 + 1 ≤ (p.2.map fun g => (signSum σ g.blockSet).natAbs).sum :=
              hls p List.mem_cons_self
            have hp1 : (1 / 2 : ℚ) ^ (k * (p.2.map fun g => (signSum σ g.blockSet).natAbs).sum) ≤
                (1 / 2 : ℚ) ^ (k * (m / 100 + 1)) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left k h1)
            have hp2 := ih fun q hq => hls q (List.mem_cons_of_mem p hq)
            linarith
      exact hle_gen summands hno
    have hlen_le : (summands.length : ℚ) ≤ (G.leafSize : ℚ) := by exact_mod_cast hlen
    have hfinal : relrkAt F G.toFormula σ ≤ (G.leafSize : ℚ) * (1 / 2 : ℚ) ^ (k * (m / 100 + 1)) :=
      hsum_rel.trans (hle_sum.trans (mul_le_mul_of_nonneg_right hlen_le (by positivity)))
    exact not_lt_of_ge hfinal hgt
  have hprob_sum : signProb d (fun σ =>
      (G.leafSize : ℚ) * (1 / 2 : ℚ) ^ (k * (m / 100 + 1)) < relrkAt F G.toFormula σ) ≤
      (summands.map fun p => signProb d
        (fun σ => (p.2.map fun g => (signSum σ g.blockSet).natAbs).sum ≤ m / 100)).sum := by
    refine signProb_le_list_sum summands (fun p σ =>
      (p.2.map fun g => (signSum σ g.blockSet).natAbs).sum ≤ m / 100) _ hcov
  have hMink := rat_sum_pow_le_of_mul_pow summands
    (fun p => signProb d (fun σ => (p.2.map fun g => (signSum σ g.blockSet).natAbs).sum ≤ m / 100))
    (fun _ => 1) ((G.blockSet.card : ℚ) ^ m) (by omega : 1 ≤ 60) (by positivity)
    (fun _ _ => signProb_nonneg d _) (fun _ _ => by norm_num)
    (fun p hp => by
      have hbc := centroidBlockChain_of_productTerm (hterm p hp)
      have hc15 := ks22_claim15_first_quarter_concentration G.blockSet
        (p.2.map BinSetMultilinFormula.blockSet) hbc hm
      simpa [List.map_map, Function.comp_def] using hc15)
  have hsum1 : (summands.map fun _ => (1 : ℚ)).sum = (summands.length : ℚ) := by
    clear hlen heval hterm hcov hprob_sum hMink
    induction summands with
    | nil => simp
    | cons _ xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        ring
  rw [hsum1] at hMink
  have hlen_pow : (summands.length : ℚ) ^ 60 ≤ (G.leafSize : ℚ) ^ 60 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlen) 60
  calc
    signProb d _ ^ 60 * (G.blockSet.card : ℚ) ^ m
        ≤ (summands.map fun p => signProb d
            (fun σ => (p.2.map fun g => (signSum σ g.blockSet).natAbs).sum ≤ m / 100)).sum ^ 60 *
            (G.blockSet.card : ℚ) ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (signProb_nonneg d _) hprob_sum 60) (by positivity)
    _ ≤ (summands.length : ℚ) ^ 60 := hMink
    _ ≤ (G.leafSize : ℚ) ^ 60 := hlen_pow

-- Integer margin for `Theorem 12`: `2 * (m / 240) < m / 100 + 1` and `120 + 60 * (m / 240) < m`.
private theorem theorem12_exp_margins {m : Nat} (hm : 256 ≤ m) :
    2 * (m / 240) < m / 100 + 1 ∧ 120 + 60 * (m / 240) < m := by
  omega

/-- **Kush–Saraf '22 Unbounded-Depth Binary Set-Multilinear Formula Lower Bound (`Theorem 12`):**
Over every field `[Field F]`, for even degree `d = 2 * n'` with `256 ≤ Nat.log 2 (2 * n')` and
`2 * n' ≤ 4 ^ k`, any well-formed `BinSetMultilinFormula` computing `nwPolyGF2` satisfies
`(2 * n') ^ (Nat.log 2 (2 * n') / 240) < G.leafSize` (hence `< G.size`). -/
theorem ks22_nw_unbounded_binFormula_lb (F : Type) [Field F] {n' k : Nat}
    (hk : 1 ≤ k) (hd : 2 * n' ≤ 4 ^ k) (hm : 256 ≤ Nat.log 2 (2 * n'))
    (G : BinSetMultilinFormula F (constWord (2 * n') k))
    (hWF : G.WellFormed) (huni : G.blockSet = Finset.univ)
    (heval : G.eval = nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd) :
    (2 * n') ^ (Nat.log 2 (2 * n') / 240) < G.leafSize := by
  set m := Nat.log 2 (2 * n')
  have hm_card : 256 ≤ Nat.log 2 G.blockSet.card := by
    simpa [huni, Finset.card_univ, Fintype.card_fin] using hm
  have hn1 : 1 ≤ n' := by
    have h2n : 2 ≤ 2 * n' :=
      Nat.le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ m))
        (Nat.pow_log_le_self 2 (fun h0 => by simp [m, h0] at hm))
    omega
  by_contra hle
  have hsz_ub : G.leafSize ≤ (2 * n') ^ (m / 240) := by omega
  have hconc := ks22_unbounded_relRank_ub F hk G hWF hm_card
  rw [huni, Finset.card_univ, Fintype.card_fin] at hconc
  let Bad : (Fin (2 * n') → Bool) → Prop :=
    fun σ => (G.leafSize : ℚ) * (1 / 2 : ℚ) ^ (k * (m / 100 + 1)) < relrkAt F G.toFormula σ
  let Bal : (Fin (2 * n') → Bool) → Prop := fun σ => signSum σ Finset.univ = 0
  have hmarg := theorem12_exp_margins hm
  have hprob_lt : signProb (2 * n') Bad < signProb (2 * n') Bal := by
    have hbal_eq : signProb (2 * n') Bal =
        signProb (2 * n') (fun σ => (Finset.univ.filter fun i : Fin (2 * n') => σ i = true).card = n') :=
      signProb_congr signSum_zero_iff_balanced
    have hbal_ge : 1 / (2 * n' + 1 : ℚ) ≤ signProb (2 * n') Bal := by
      rw [hbal_eq]
      exact signProb_balanced_ge n'
    have hconc' : signProb (2 * n') Bad ^ 60 * (2 * n' : ℚ) ^ m ≤ (G.leafSize : ℚ) ^ 60 := by
      simpa [m, Bad] using hconc
    have hlt_pow : signProb (2 * n') Bad ^ 60 < (1 / (2 * n' + 1 : ℚ)) ^ 60 := by
      have hsq : 2 * n' + 1 < (2 * n') ^ 2 := two_mul_add_one_lt_sq hn1
      have hG60 : (G.leafSize : ℚ) ^ 60 * (2 * n' + 1 : ℚ) ^ 60 < (2 * n' : ℚ) ^ m := by
        have h1 : G.leafSize ^ 60 ≤ (2 * n') ^ (60 * (m / 240)) := by
          calc
            G.leafSize ^ 60 ≤ ((2 * n') ^ (m / 240)) ^ 60 := Nat.pow_le_pow_left hsz_ub 60
            _ = (2 * n') ^ (60 * (m / 240)) := by rw [← pow_mul, mul_comm (m / 240) 60]
        have h2 : (2 * n' + 1) ^ 60 < ((2 * n') ^ 2) ^ 60 := Nat.pow_lt_pow_left hsq (by omega)
        have h2' : ((2 * n') ^ 2) ^ 60 = (2 * n') ^ 120 := by rw [← pow_mul]
        have h3 : G.leafSize ^ 60 * (2 * n' + 1) ^ 60 <
            (2 * n') ^ (60 * (m / 240) + 120) := by
          rw [h2'] at h2
          calc
            G.leafSize ^ 60 * (2 * n' + 1) ^ 60
                < G.leafSize ^ 60 * (2 * n') ^ 120 :=
                  Nat.mul_lt_mul_of_pos_left h2 (Nat.pow_pos G.one_le_leafSize_le_size.1)
            _ ≤ (2 * n') ^ (60 * (m / 240)) * (2 * n') ^ 120 := Nat.mul_le_mul_right _ h1
            _ = (2 * n') ^ (60 * (m / 240) + 120) := by rw [← pow_add]
        have h4 : (2 * n') ^ (60 * (m / 240) + 120) ≤ (2 * n') ^ m :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast Nat.lt_of_lt_of_le h3 h4
      have hpos_dn : (0 : ℚ) < (2 * n' : ℚ) ^ m := by positivity
      have hpos_2n1 : (0 : ℚ) < (2 * n' + 1 : ℚ) ^ 60 := by positivity
      calc
        signProb (2 * n') Bad ^ 60
            ≤ (G.leafSize : ℚ) ^ 60 / (2 * n' : ℚ) ^ m := (le_div_iff₀ hpos_dn).mpr hconc'
        _ < 1 / (2 * n' + 1 : ℚ) ^ 60 := by
            rw [div_lt_div_iff₀ hpos_dn hpos_2n1, one_mul]
            exact hG60
        _ = (1 / (2 * n' + 1 : ℚ)) ^ 60 := by rw [div_pow, one_pow]
    have hbad_lt : signProb (2 * n') Bad < 1 / (2 * n' + 1 : ℚ) := by
      by_contra hge
      have hle' := pow_le_pow_left₀ (by positivity) (not_lt.mp hge) 60
      linarith
    exact lt_of_lt_of_le hbad_lt hbal_ge
  obtain ⟨σ, hnot_bad, hbal⟩ := exists_of_signProb_lt hprob_lt
  have hrel_ub : relrkAt F G.toFormula σ ≤ (G.leafSize : ℚ) * (1 / 2 : ℚ) ^ (k * (m / 100 + 1)) :=
    not_lt.mp hnot_bad
  have hpos_bal := posIndices_card_of_signSum_zero hk hbal
  have hto := G.toFormula_spec hWF
  have hrel_eq : relrkAt F G.toFormula σ = 1 := by
    unfold relrkAt
    rw [G.toFormula_blockSet, huni, G.toFormula.reword_eval, hto.2.1, heval]
    have hrew : rewordPoly (constWord_to_wordOfSign_natAbs (2 * n') k σ)
          (nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd) =
        nwPolyGF2 F hk (wordOfSign_natAbs k σ) hd :=
      rewordPoly_nwPoly (constWord_natAbs (2 * n') k) (wordOfSign_natAbs k σ) hd
        (gf2QuadNatEquiv k hk)
    rw [hrew]
    exact nwPolyGF2_evalImbalancedRelRank_eq_one F hk (wordOfSign_natAbs k σ) hd hpos_bal
  rw [hrel_eq] at hrel_ub
  have h2k_le : (2 : ℚ) ^ (k * (m / 100 + 1)) ≤ (G.leafSize : ℚ) := by
    rw [div_pow, one_pow, mul_one_div, one_le_div (by positivity)] at hrel_ub
    exact hrel_ub
  have hnat_lb : 2 ^ (k * (m / 100 + 1)) ≤ G.leafSize := by exact_mod_cast h2k_le
  have hnat_ub : G.leafSize ≤ 2 ^ (2 * k * (m / 240)) := by
    calc
      G.leafSize ≤ (2 * n') ^ (m / 240) := hsz_ub
      _ ≤ (4 ^ k) ^ (m / 240) := Nat.pow_le_pow_left hd _
      _ = 4 ^ (k * (m / 240)) := by rw [← pow_mul]
      _ = (2 ^ 2) ^ (k * (m / 240)) := by norm_num
      _ = 2 ^ (2 * k * (m / 240)) := by rw [← pow_mul]; ring_nf
  have hpow_contra : 2 ^ (k * (m / 100 + 1)) ≤ 2 ^ (2 * k * (m / 240)) :=
    Nat.le_trans hnat_lb hnat_ub
  have hexp_contra : k * (m / 100 + 1) ≤ 2 * k * (m / 240) := by
    by_contra hlt
    have h1 : 2 ^ (2 * k * (m / 240)) < 2 ^ (k * (m / 100 + 1)) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hlt_exp : 2 * k * (m / 240) < k * (m / 100 + 1) := by
    rw [show 2 * k * (m / 240) = k * (2 * (m / 240)) by ring]
    exact Nat.mul_lt_mul_of_pos_left hmarg.1 hk
  omega

/-- **Kush–Saraf '22 Unbounded-Depth N-ary `SetMultilinFormula` Lower Bound (`Theorem 12`):**
Via `SetMultilinFormula.binarize_spec` (`binarize.leafSize ≤ F₀.size`), any well-formed n-ary
`SetMultilinFormula` computing `nwPolyGF2` satisfies `(2 * n') ^ (Nat.log 2 (2 * n') / 240) < F₀.size`. -/
theorem ks22_nw_unbounded_setMultilin_formula_lb (F : Type) [Field F] {n' k : Nat}
    (hk : 1 ≤ k) (hd : 2 * n' ≤ 4 ^ k) (hm : 256 ≤ Nat.log 2 (2 * n'))
    (F₀ : SetMultilinFormula F (constWord (2 * n') k))
    (hWF : F₀.WellFormed) (huni : F₀.blockSet = Finset.univ)
    (heval : F₀.eval = nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd) :
    (2 * n') ^ (Nat.log 2 (2 * n') / 240) < F₀.size := by
  have hbin := F₀.binarize_spec hWF
  have hlb := ks22_nw_unbounded_binFormula_lb F hk hd hm F₀.binarize
    hbin.1 (hbin.2.1.trans huni) (hbin.2.2.1.trans heval)
  exact lt_of_lt_of_le hlb hbin.2.2.2.1

/-- Tree-DAG `SetMultilinAlgCircuit` corollary of `Theorem 12`: via `algUnfoldFormula_spec` and
`binarize_spec`, any `AlgIsTreeDAG` algebraic circuit computing `nwPolyGF2` satisfies
`(2 * n') ^ (Nat.log 2 (2 * n') / 240) < C.size`. -/
theorem ks22_nw_unbounded_treeDAG_circuit_lb (F : Type) [Field F] {n' k : Nat}
    (hk : 1 ≤ k) (hd : 2 * n' ≤ 4 ^ k) (hm : 256 ≤ Nat.log 2 (2 * n'))
    (C : SetMultilinAlgCircuit F (constWord (2 * n') k))
    (hWF : C.WellFormed) (hTree : AlgIsTreeDAG C)
    (huni : C.wireSet C.out = Finset.univ)
    (heval : C.eval = nwPolyGF2 F hk (constWord_natAbs (2 * n') k) hd) :
    (2 * n') ^ (Nat.log 2 (2 * n') / 240) < C.size := by
  have hunf := algUnfoldFormula_spec C hWF
  have hlb := ks22_nw_unbounded_setMultilin_formula_lb F hk hd hm (algUnfoldFormula C)
    hunf.1 (hunf.2.1.trans huni) (hunf.2.2.1.trans heval)
  exact lt_of_lt_of_le hlb (hunf.2.2.2.2.2 hTree)

/-! ### Verified Kernel Counterexamples to Literature Errata `[KS22-E1..E4]` -/

/-- **`[KS22-E1]` Odd-Degree NW Impossibility Counterexample (`d = 5`):**
For any nonzero word `w : WordSig 5`, `posIndices w univ` and `negIndices w univ` partition `Fin 5`,
so `(posIndices w univ).card ≠ (negIndices w univ).card` and zero balanced words exist (`d = 5`
cannot admit a square balanced NW matrix). -/
theorem ks22_erratum_e1_odd_degree_counterexample (w : WordSig 5) (hw : IsNonzeroWord w) :
    (posIndices w Finset.univ).card ≠ (negIndices w Finset.univ).card := by
  have hu := posIndices_union_negIndices (w := w) hw Finset.univ
  have hdisj := disjoint_posIndices_negIndices w Finset.univ
  have hcard := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- **`[KS22-E2]` `Δ = 1` Claim 7 & Stirling Failure Counterexample (`d = 1296`):**
At `Δ = 1, d = 1296, ℓ = 24, |S_j| = 36`, KS '22's original Claim 7 intermediate bound fails:
the exact binomial product `choose 24 12 * (choose 36 18 / 2^36)^12 * 1296^3` exceeds `165,625`,
and using `π < 355/113`, the Stirling intermediate `2^24 * (4 / (π * 36))^6 * 1296^3` exceeds
`71,479,315` (our pure-`ℚ` `CentralBinom` repair in `ks22_claim11_clubbed_weight_concentration`
replaces Stirling completely and holds unconditionally for all `Δ ≥ 1`). -/
theorem ks22_erratum_e2_delta1_counterexample :
    165625 * (2 ^ 36) ^ 12 < Nat.choose 24 12 * (Nat.choose 36 18) ^ 12 * 1296 ^ 3 ∧
    71479315 * (3195 ^ 6) < 2 ^ 24 * 113 ^ 6 * 1296 ^ 3 := by
  have hc24 : Nat.choose 24 12 = 2704156 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  have hc36 : Nat.choose 36 18 = 9075135300 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  rw [hc24, hc36]
  norm_num

/-- **`[KS22-E3]` Literal `3ℓ/4` Invariant Counterexample (`d = 531441 = 3^12`, `ℓ = 32`):**
KS '22's claim that `(1/3)^j d ≥ d^{1/4}` for `3ℓ/4 = 24` values of `j ∈ {1, ..., 32}` fails
at `d = 531441`: only `9` values of `j` (`j = 1, ..., 9`) satisfy `d ≥ 3^j * 27`, strictly
less than `24`. -/
theorem ks22_erratum_e3_literal_three_quarters_counterexample :
    ((List.range 32).countP fun j => decide (27 * 3 ^ (j + 1) ≤ 531441)) = 9 ∧
    9 < 3 * 32 / 4 := by
  decide

/-- **`[KS22-E4]` Residual `3ℓ/4` Invariant Counterexample (`d = 2^32`, `ℓ = 28`):**
Even under the repaired residual centroid chain (`R_{j+1} = R_j - |S_j|`, `R_j ≤ 3|S_j|`,
`3|S_j| ≤ 2 R_j`, `|S_{ℓ-1}| = 1`), picking heavy `⌊2 R_j / 3⌋` cuts first yields a valid chain
`S` of length `28` summing to `2^32` in which only `15 < 21 = 3 * 28 / 4` blocks have size
`≥ (2^32)^{1/4} = 256` (fixed unconditionally by the first-quarter `⌊ℓ/4⌋` invariant in
`ks22_claim15_first_quarter_concentration`). -/
theorem ks22_erratum_e4_residual_three_quarters_counterexample :
    let S : List Nat :=
      [2863311530, 954437177, 318145726, 106048575, 35349525, 11783175, 3927725, 1309242,
       436414, 145471, 48490, 16164, 5388, 1796, 598, 100, 67, 45, 30, 20, 13, 9, 6, 4, 2,
       2, 1, 1]
    S.length = 28 ∧
    S.sum = 2 ^ 32 ∧
    (∀ j (hj : j + 1 < S.length),
      let R := (S.drop j).sum
      R ≤ 3 * S[j] ∧ 3 * S[j] ≤ 2 * R) ∧
    (S.countP fun s => decide (256 ≤ s)) = 15 ∧
    15 < 3 * S.length / 4 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro j hj
  dsimp only
  have h3 : ∀ idx : Fin 27,
      let S' : List Nat :=
        [2863311530, 954437177, 318145726, 106048575, 35349525, 11783175, 3927725, 1309242,
         436414, 145471, 48490, 16164, 5388, 1796, 598, 100, 67, 45, 30, 20, 13, 9, 6, 4, 2,
         2, 1, 1]
      let R := (S'.drop idx.1).sum
      R ≤ 3 * S'[idx.1] ∧ 3 * S'[idx.1] ≤ 2 * R := by
    decide
  have hres := h3 ⟨j, by
    have hlen : ([2863311530, 954437177, 318145726, 106048575, 35349525, 11783175, 3927725,
        1309242, 436414, 145471, 48490, 16164, 5388, 1796, 598, 100, 67, 45, 30, 20, 13, 9, 6, 4,
        2, 2, 1, 1] : List Nat).length = 28 := rfl
    omega⟩
  simpa using hres

end PNP.KS22SetMultilinearFormulaLBTheorem

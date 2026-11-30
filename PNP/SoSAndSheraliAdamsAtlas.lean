/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SumOfSquaresCoreAndDuality
import PNP.AtseriasHakoniemiSizeDegree
import PNP.ExpanderSoSLowerBounds
import PNP.BinaryRatPolyWordCore
import PNP.SAAndSoSWordVerifiers
import PNP.SoSWordVerifier
import PNP.ODonnellSoSBitComplexity
import PNP.SheraliAdamsCore
import PNP.SheraliAdamsPHPLowerBound
import PNP.DAGResolutionWidthSize
import Mathlib.Tactic.Ring

/-!
# Sherali–Adams & Sum-of-Squares Size–Degree–Bit-Complexity Grand Atlas

This module is the capstone synthesis of our semi-algebraic proof-complexity atlas (`PNP` library),
uniting static Sherali–Adams (`SA`), Tree-Like `SA^*` (`TreeSAProof`), Sum-of-Squares (`SoS`),
DAG Resolution (`DAGRes`), and clocked `BinaryMachine` verifiers across seven results:

1. **Degree-`2` `O(n^3)` Linear-Axiom `SoS` Pigeonhole Refutation (`Section 1`):**
   - For the linear-axiom Pigeonhole system (`phpPigeonLinearAxiom n i := ∑_j X_{i,j} - 1 ≥ 0` and
     pairwise hole exclusion `phpHoleExclAxiom n i₁ i₂ j := -X_{i₁,j} X_{i₂,j} ≥ 0`), we construct
     an explicit degree-`2`, `O(n^3)`-size `SoS` witness (`linearPhp_deg2_sos_refutation`) certifying
     `-1 = ∑_j (1 - ∑_i X_{i,j})^2 + ∑_i (∑_j X_{i,j} - 1) - ∑_{j, i₁ ≠ i₂} X_{i₁,j} X_{i₂,j}`
     over `QMLPoly ((n + 1) * n)`, and show soundness for both the linear/quadratic axiom system and
     `phpCNF n`.
   - This mirrors `cslib-frontier`'s Lean 4 Sum-of-Squares formalization (`SumOfSquares/Basic.lean`,
     `SumOfSquares/Positivstellensatz.lean`, and `SumOfSquares/Pigeonhole.lean`, PR `#9425`
     `refutableInDegree_two_pigeonhole`), and contrasts sharply with CNF `SA` (`php_sherali_adams_exact_degree`
     requires degree `n`) and `TreeSAProof` (`php_tree_sa_exp_lower_bound` requires `2 ^ (n - 1)` size).

2. **Simulations & Separations: `DAGRes ≤_p SA ≤_p SoS` & `TreeSA ⊊_p SA` (`Section 2`):**
   - Explicit `O(n^4)`-size, degree-`n` `SAProof (phpCNF n)` (`php_sa_poly_size`) combined with the
     unconditional `2 ^ (n - 1)` `TreeSAProof` lower bound (`php_tree_sa_exp_lower_bound`) separates
     static Sherali–Adams from tree-like `SA^*` (`TreeSA ⊊_p SA`).
   - Combined with `sa_simulates_dagRes_size_and_width` (`DAGRes ≤_p SA`) and `sa_embeds_into_sos`
     (`SA ≤_p SoS` at fixed/bounded degree, and sparse-negative `sosVerifier_complete_of_saProof_negCount`),
     together with `gridTseitin_dag_resolution_lower_bound` (`2 ^ Ω(√N)` for `DAGRes`).

3. **Atserias–Hakoniemi (*SICOMP* 2021) Size–Degree Trade-offs & Expander `2^Ω(n)` Bounds (`Section 3`):**
   - General `2 ^ Ω(D^2 / (n + D))` `SoS` monomial-size and `2 ^ Ω((d - k)^2 / n)` `SA` size
     trade-offs (`sos_degree_to_monomial_size_lb_quad`, `sa_degree_to_saSize_lb`), instantiated with
     Grigoriev (2001) / Schoenebeck (2008) expander-parity lower bounds (`explicitExpander_sos_degree_lb`,
     `expander_sos_exp_monomial_size_lb`, `expander_sa_exp_size_lb`).

4. **Clocked Binary Verifiers, O'Donnell (*ITCS 2017*) Bit-Complexity, & `TR20-064` Obstruction (`Section 4`):**
   - Full `CookReckhowVerifier` soundness and completeness (`saVerifier`, `sosVerifier`).
   - O'Donnell (*ITCS 2017*, `doi:10.4230/LIPIcs.ITCS.2017.59`): degree-`2` `RealSoSRefutation` exists
     (`odonnell_has_deg2_sos_proof`), yet even `ε`-approximate refutations (`ε ≤ 1/2`) require `2^{2^Ω(n)}`
     coefficients (`odonnell_sos_doubly_exp_coeff_lb`) and `2^Ω(n)` canonical bit length
     (`odonnell_sos_exponential_bit_complexity`).
   - `ECCC TR20-064` Rev #1 `TreeRef` obstruction (`treeRef_low_degree_sa_obstruction`): `treeRefCNF F s`
     collapses to constant `SA` degree `≤ 6 ≤ Nat.log2 (max s 1) + 6` and polynomial binary length for
     every `F`, obstructing direct `TreeRef` automatability reductions; general `SA` and `SoS`
     automatability remain open.
-/

namespace PNP.SoSAndSheraliAdamsAtlas

open Classical
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.ExpanderSoSLowerBounds
open PNP.BinaryRatPolyWordCore
open PNP.SAAndSoSWordVerifiers
open PNP.SoSWordVerifier
open PNP.ODonnellSoSBitComplexity
open PNP.SheraliAdamsPHPLowerBound
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.SATCertificate hiding Word
open PNP.DAGResolutionWordCore
open PNP.TreeRefAndBlockDegreeLB
open PNP.ProofAutomatabilityCore
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.ABSRWGenerator (explicitExpanderMat)

/-! ## Section 1: `QMLPoly` Pointwise Equivalence & Degree-`2` `O(n^3)` Linear-Axiom `SoS` `PHP` Refutation -/

private theorem atlas_isMonoSorted_head_lt {n : Nat} :
    ∀ {a : Fin n} {xs : List (Fin n)}, IsMonoSorted (a :: xs) = true → ∀ c ∈ xs, a.val < c.val := by
  intro a xs
  induction xs generalizing a with
  | nil => intro _ _ hc; simp at hc
  | cons b rest ih =>
      intro hsort c hc
      have hp : decide (a.val < b.val) = true ∧ IsMonoSorted (b :: rest) = true := by
        simpa [IsMonoSorted] using hsort
      have hab : a.val < b.val := of_decide_eq_true hp.1
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hab
      · exact lt_trans hab (ih hp.2 c hc')

private theorem atlas_isMonoSorted_nodup {n : Nat} :
    ∀ {xs : List (Fin n)}, IsMonoSorted xs = true → xs.Nodup := by
  intro xs hsort
  induction xs with
  | nil => simp
  | cons a rest ih =>
      cases rest with
      | nil => simp
      | cons b rest' =>
          have hpair : decide (a.val < b.val) = true ∧ IsMonoSorted (b :: rest') = true := by
            simpa [IsMonoSorted] using hsort
          refine List.nodup_cons.mpr ⟨fun ha => ?_, ih hpair.2⟩
          exact Nat.lt_irrefl a.val (atlas_isMonoSorted_head_lt hsort a ha)

private theorem atlas_ratSum_split_at {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ {x : α}, x ∈ xs → ∀ (f : α → ℚ),
      ratSum xs f = f x + ratSum xs (fun y => if y = x then 0 else f y)
  | [], _, _, hx, _ => nomatch hx
  | y :: ys, hnd, x, hx, f => by
      obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hx with rfl | hx_ys
      · simp only [ratSum_cons, ↓reduceIte, zero_add]
        congr 1
        refine ratSum_congr fun z hz => ?_
        have hne : z ≠ x := fun e => hy_nin (e ▸ hz)
        simp [hne]
      · have hne : y ≠ x := fun e => hy_nin (e ▸ hx_ys)
        rw [ratSum_cons, ratSum_cons, atlas_ratSum_split_at ys hys_nd hx_ys f]
        simp only [hne, ↓reduceIte]
        ring

private theorem atlas_ratSum_const_zero_of_not_mem {n : Nat} (p : QMLPoly n) (m : Monomial n)
    (hm : m ∉ p.terms.map Prod.fst) : p.coeff m = 0 :=
  QMLPoly.coeff_eq_zero_of_not_mem p m fun mc hmc heq =>
    hm (heq ▸ List.mem_map.mpr ⟨mc, hmc, rfl⟩)

/-- **Möbius Pointwise Equivalence for Rational Multilinear Polynomials (`qmlPoly_equiv_of_forall_eval`):**
if two `QMLPoly n` polynomials agree on every Boolean assignment `a : Assignment n`, then their
multilinear coefficients coincide identically (`p.Equiv q`). -/
theorem qmlPoly_equiv_of_forall_eval {n : Nat} {p q : QMLPoly n}
    (h : ∀ a : Assignment n, p.evalQ a = q.evalQ a) : p.Equiv q := by
  let S : List (Monomial n) := uniqueMonos (p.terms.map Prod.fst ++ q.terms.map Prod.fst)
  have hnd : S.Nodup := nodup_uniqueMonos _
  have hpS : ∀ mc ∈ p.terms, mc.1 ∈ S := fun mc hmem =>
    (mem_uniqueMonos _ _).mpr (List.mem_append_left _ (List.mem_map.mpr ⟨mc, hmem, rfl⟩))
  have hqS : ∀ mc ∈ q.terms, mc.1 ∈ S := fun mc hmem =>
    (mem_uniqueMonos _ _).mpr (List.mem_append_right _ (List.mem_map.mpr ⟨mc, hmem, rfl⟩))
  have hstrong : ∀ k : Nat, ∀ m : Monomial n, m.vars.length ≤ k → p.coeff m = q.coeff m := by
    intro k
    induction k with
    | zero =>
        intro m hm0
        have hlen0 : m.vars.length = 0 := Nat.le_zero.mp hm0
        by_cases hmS : m ∈ S
        · let a₀ : Assignment n := fun _ => false
          have hev := h a₀
          rw [QMLPoly.evalQ, QMLPoly.ratSum_terms_eq_on_support p S hnd hpS
              (fun m' => monoEvalQ m' a₀),
            QMLPoly.evalQ, QMLPoly.ratSum_terms_eq_on_support q S hnd hqS
              (fun m' => monoEvalQ m' a₀)] at hev
          have hnil : m.vars = [] := List.eq_nil_of_length_eq_zero hlen0
          have hev_m : monoEvalQ m a₀ = 1 := by
            simp [monoEvalQ, Monomial.eval, hnil]
          have hother : ∀ m' ∈ S, m' ≠ m → monoEvalQ m' a₀ = 0 := by
            intro m' _ hne
            cases hvs : m'.vars with
            | nil =>
                exfalso
                exact hne (Monomial.ext_mem fun v => by simp [hnil, hvs])
            | cons v vs =>
                simp [monoEvalQ, Monomial.eval, hvs, a₀]
          have hsp := atlas_ratSum_split_at S hnd hmS (fun m' => p.coeff m' * monoEvalQ m' a₀)
          have hsq := atlas_ratSum_split_at S hnd hmS (fun m' => q.coeff m' * monoEvalQ m' a₀)
          rw [hsp, hsq] at hev
          have hp_rest : ratSum S (fun m' => if m' = m then 0 else
              p.coeff m' * monoEvalQ m' a₀) = 0 :=
            ratSum_zero_of_all fun m' hm' => by
              by_cases heq : m' = m
              · simp [heq]
              · simp [heq, hother m' hm' heq]
          have hq_rest : ratSum S (fun m' => if m' = m then 0 else
              q.coeff m' * monoEvalQ m' a₀) = 0 :=
            ratSum_zero_of_all fun m' hm' => by
              by_cases heq : m' = m
              · simp [heq]
              · simp [heq, hother m' hm' heq]
          rw [hp_rest, hq_rest, hev_m] at hev
          simpa using hev
        · have hnotp : m ∉ p.terms.map Prod.fst := fun hmem =>
            hmS ((mem_uniqueMonos _ _).mpr (List.mem_append_left _ hmem))
          have hnotq : m ∉ q.terms.map Prod.fst := fun hmem =>
            hmS ((mem_uniqueMonos _ _).mpr (List.mem_append_right _ hmem))
          rw [atlas_ratSum_const_zero_of_not_mem p m hnotp,
            atlas_ratSum_const_zero_of_not_mem q m hnotq]
    | succ k ih =>
        intro m hmk
        by_cases hmS : m ∈ S
        · let a_m : Assignment n := fun v => decide (v ∈ m.vars)
          have hev := h a_m
          rw [QMLPoly.evalQ, QMLPoly.ratSum_terms_eq_on_support p S hnd hpS
              (fun m' => monoEvalQ m' a_m),
            QMLPoly.evalQ, QMLPoly.ratSum_terms_eq_on_support q S hnd hqS
              (fun m' => monoEvalQ m' a_m)] at hev
          have hev_m : monoEvalQ m a_m = 1 := by
            have heval : m.eval a_m = true := by
              simp only [Monomial.eval, List.all_eq_true, a_m, decide_eq_true_eq]
              exact fun _ hv => hv
            simp [monoEvalQ, heval]
          have hrest_eq :
              ratSum S (fun m' => if m' = m then 0 else p.coeff m' * monoEvalQ m' a_m) =
              ratSum S (fun m' => if m' = m then 0 else q.coeff m' * monoEvalQ m' a_m) := by
            refine ratSum_congr fun m' _ => ?_
            by_cases heq : m' = m
            · simp [heq]
            · simp only [heq, ite_false]
              by_cases hev' : m'.eval a_m = true
              · have hsub : ∀ v ∈ m'.vars, v ∈ m.vars := by
                  simp only [Monomial.eval, List.all_eq_true, a_m, decide_eq_true_eq] at hev'
                  exact hev'
                have hlt : m'.vars.length < m.vars.length := by
                  by_contra hge
                  have hle : m.vars.length ≤ m'.vars.length := Nat.le_of_not_lt hge
                  have hfsub : m'.vars.toFinset ⊆ m.vars.toFinset := fun v hv =>
                    List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv))
                  have hcard : m.vars.toFinset.card ≤ m'.vars.toFinset.card := by
                    rw [List.toFinset_card_of_nodup (atlas_isMonoSorted_nodup m.sorted),
                      List.toFinset_card_of_nodup (atlas_isMonoSorted_nodup m'.sorted)]
                    exact hle
                  have hfeq : m'.vars.toFinset = m.vars.toFinset :=
                    Finset.eq_of_subset_of_card_le hfsub hcard
                  exact heq (Monomial.ext_mem fun v => by
                    rw [← List.mem_toFinset, ← List.mem_toFinset, hfeq])
                rw [ih m' (by omega)]
              · have hf : m'.eval a_m = false := Bool.eq_false_iff.mpr hev'
                simp [monoEvalQ, hf]
          have hsp := atlas_ratSum_split_at S hnd hmS (fun m' => p.coeff m' * monoEvalQ m' a_m)
          have hsq := atlas_ratSum_split_at S hnd hmS (fun m' => q.coeff m' * monoEvalQ m' a_m)
          rw [hsp, hsq, hrest_eq, hev_m] at hev
          linarith
        · have hnotp : m ∉ p.terms.map Prod.fst := fun hmem =>
            hmS ((mem_uniqueMonos _ _).mpr (List.mem_append_left _ hmem))
          have hnotq : m ∉ q.terms.map Prod.fst := fun hmem =>
            hmS ((mem_uniqueMonos _ _).mpr (List.mem_append_right _ hmem))
          rw [atlas_ratSum_const_zero_of_not_mem p m hnotp,
            atlas_ratSum_const_zero_of_not_mem q m hnotq]
  exact fun m => hstrong m.vars.length m (le_refl _)

/-- Boolean indicator as a rational `0` or `1` on assignment `a`. -/
def qmlBool {n : Nat} (a : Assignment n) (v : Fin n) : ℚ :=
  if a v then 1 else 0

@[simp] private theorem qmlPoly_evalQ_var {n : Nat} (v : Fin n) (a : Assignment n) :
    (QMLPoly.var v).evalQ a = qmlBool a v := by
  simp [QMLPoly.evalQ, QMLPoly.var, ratSum, monoEvalQ, Monomial.eval, Monomial.var, qmlBool]

@[simp] private theorem qmlPoly_evalQ_neg {n : Nat} (p : QMLPoly n) (a : Assignment n) :
    p.neg.evalQ a = -p.evalQ a := by
  simp [QMLPoly.neg]

@[simp] private theorem qmlPoly_evalQ_sub {n : Nat} (p q : QMLPoly n) (a : Assignment n) :
    (p.sub q).evalQ a = p.evalQ a - q.evalQ a := by
  simp [QMLPoly.sub, sub_eq_add_neg]

private theorem qmlPoly_maxDeg_var {n : Nat} (v : Fin n) : (QMLPoly.var v).maxDeg ≤ 1 := by
  rw [QMLPoly.maxDeg_le_iff]
  intro mc hmem _
  simp only [QMLPoly.var, List.mem_singleton] at hmem
  subst hmem
  exact le_rfl

private theorem qmlPoly_maxDeg_neg_le {n : Nat} (p : QMLPoly n) : p.neg.maxDeg ≤ p.maxDeg :=
  QMLPoly.maxDeg_scale_le (-1) p

private theorem qmlPoly_maxDeg_sub_le {n : Nat} (p q : QMLPoly n) :
    (p.sub q).maxDeg ≤ max p.maxDeg q.maxDeg :=
  le_trans (QMLPoly.maxDeg_add_le _ _) (max_le (le_max_left _ _)
    (le_trans (qmlPoly_maxDeg_neg_le q) (le_max_right _ _)))

private theorem qmlPoly_foldr_add_evalQ {α : Type} {n : Nat} (xs : List α) (f : α → QMLPoly n)
    (a : Assignment n) :
    (xs.foldr (fun x acc => (f x).add acc) (QMLPoly.zero n)).evalQ a =
      ratSum xs (fun x => (f x).evalQ a) := by
  induction xs with
  | nil => simp [ratSum_nil]
  | cons x xs ih => simp [List.foldr_cons, ratSum_cons, ih]

private theorem qmlPoly_foldr_add_maxDeg {α : Type} {n : Nat} (xs : List α) (f : α → QMLPoly n)
    (D : Nat) (hf : ∀ x ∈ xs, (f x).maxDeg ≤ D) :
    (xs.foldr (fun x acc => (f x).add acc) (QMLPoly.zero n)).maxDeg ≤ D := by
  induction xs with
  | nil =>
      have h0 : (QMLPoly.zero n).maxDeg = 0 := by simp [QMLPoly.maxDeg, QMLPoly.zero]
      rw [List.foldr_nil, h0]
      exact Nat.zero_le D
  | cons x xs ih =>
      rw [List.foldr_cons]
      refine le_trans (QMLPoly.maxDeg_add_le _ _) (max_le (hf x List.mem_cons_self) ?_)
      exact ih fun y hy => hf y (List.mem_cons_of_mem _ hy)

/-- Linear pigeon totality axiom `∑_j X_{i,j} - 1 ≥ 0` for pigeon `i` in `PHP_n^{n+1}`. -/
def phpPigeonLinearAxiom (n : Nat) (i : Fin (n + 1)) : QMLPoly ((n + 1) * n) :=
  ((List.finRange n).foldr (fun j acc => (QMLPoly.var (phpVar n i j)).add acc)
    (QMLPoly.zero ((n + 1) * n))).sub (QMLPoly.one ((n + 1) * n))

/-- Quadratic hole-exclusion axiom `- X_{i₁,j} * X_{i₂,j} ≥ 0` for pigeons `i₁ ≠ i₂` and
hole `j` in `PHP_n^{n+1}`. -/
def phpHoleExclAxiom (n : Nat) (i₁ i₂ : Fin (n + 1)) (j : Fin n) : QMLPoly ((n + 1) * n) :=
  ((QMLPoly.var (phpVar n i₁ j)).mul (QMLPoly.var (phpVar n i₂ j))).neg

/-- Hole capacity deviation polynomial `1 - ∑_i X_{i,j}` whose square gives `(1 - ∑_i X_{i,j})^2`
in the degree-`2` `SoS` refutation of linear-axiom `PHP_n^{n+1}`. -/
def phpHoleSquare (n : Nat) (j : Fin n) : QMLPoly ((n + 1) * n) :=
  (QMLPoly.one ((n + 1) * n)).sub
    ((List.finRange (n + 1)).foldr (fun i acc => (QMLPoly.var (phpVar n i j)).add acc)
      (QMLPoly.zero ((n + 1) * n)))

private def phpExclPairs (n : Nat) : List (Fin (n + 1) × Fin (n + 1) × Fin n) :=
  (List.finRange (n + 1)).flatMap fun i₁ =>
    ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁ ≠ i₂))).flatMap fun i₂ =>
      (List.finRange n).map fun j => (i₁, i₂, j)

private theorem mem_phpExclPairs {n : Nat} {t : Fin (n + 1) × Fin (n + 1) × Fin n} :
    t ∈ phpExclPairs n → t.1 ≠ t.2.1 := by
  intro ht
  rcases t with ⟨i₁, i₂, j⟩
  dsimp only [phpExclPairs] at ht
  rw [List.mem_flatMap] at ht
  obtain ⟨a, _, ha⟩ := ht
  rw [List.mem_flatMap] at ha
  obtain ⟨b, hb_f, hb⟩ := ha
  rw [List.mem_map] at hb
  obtain ⟨c, _, heq⟩ := hb
  cases heq
  exact of_decide_eq_true (List.mem_filter.mp hb_f).2

/-- Combined linear-axiom `SoS` certificate over `QMLPoly ((n + 1) * n)` for `PHP_n^{n+1}`:
`∑ sq^2 + ∑_i phpPigeonLinearAxiom n i + ∑_{(i₁,i₂,j)} phpHoleExclAxiom n i₁ i₂ j`. -/
def linearPhpSosComb (n : Nat) (sqPolys : List (QMLPoly ((n + 1) * n)))
    (linPigeons : List (Fin (n + 1))) (exclPairs : List (Fin (n + 1) × Fin (n + 1) × Fin n)) :
    QMLPoly ((n + 1) * n) :=
  ((sqPolys.foldr (fun q acc => (q.mul q).add acc) (QMLPoly.zero ((n + 1) * n))).add
    (linPigeons.foldr (fun i acc => (phpPigeonLinearAxiom n i).add acc)
      (QMLPoly.zero ((n + 1) * n)))).add
    (exclPairs.foldr (fun t acc => (phpHoleExclAxiom n t.1 t.2.1 t.2.2).add acc)
      (QMLPoly.zero ((n + 1) * n)))

/-- Degree-`2` Sum-of-Squares refutation certificate for the linear-axiom `PHP_n^{n+1}` system
(`cslib-frontier` `SumOfSquares/Pigeonhole.lean` PR `#9425` counterpart in `QMLPoly`), proving
`-1 = ∑_{j} (1 - ∑_{i} X_{i,j})^2 + ∑_{i} (∑_{j} X_{i,j} - 1) - ∑_{j, i₁ ≠ i₂} X_{i₁,j} X_{i₂,j}`. -/
structure LinearPHPSoSRefutation (n : Nat) where
  -- Square polynomials `q_k` contributing `q_k^2`.
  sqPolys : List (QMLPoly ((n + 1) * n))
  -- Pigeon indices contributing linear totality axioms `∑_j X_{i,j} - 1 ≥ 0`.
  linPigeons : List (Fin (n + 1))
  -- Distinct `(i₁, i₂, j)` triples contributing `- X_{i₁,j} X_{i₂,j} ≥ 0`.
  exclPairs : List (Fin (n + 1) × Fin (n + 1) × Fin n)
  -- Distinctness invariant `i₁ ≠ i₂` on every `exclPairs` entry.
  excl_distinct : ∀ t ∈ exclPairs, t.1 ≠ t.2.1
  -- Multilinear certificate identity equating the weighted sum to `-1`.
  refutes : (linearPhpSosComb n sqPolys linPigeons exclPairs).Equiv
    (QMLPoly.const ((n + 1) * n) (-1))

/-- Degree of a `LinearPHPSoSRefutation n`: maximum of `2 * q.maxDeg` and the axiom degrees. -/
def LinearPHPSoSRefutation.degree {n : Nat} (π : LinearPHPSoSRefutation n) : Nat :=
  max (π.sqPolys.foldl (fun d q => max d (2 * q.maxDeg)) 0)
    (max (π.linPigeons.foldl (fun d i => max d (phpPigeonLinearAxiom n i).maxDeg) 0)
      (π.exclPairs.foldl (fun d t => max d (phpHoleExclAxiom n t.1 t.2.1 t.2.2).maxDeg) 0))

/-- Total syntactic monomial count across a `LinearPHPSoSRefutation n`. -/
def LinearPHPSoSRefutation.termCount {n : Nat} (π : LinearPHPSoSRefutation n) : Nat :=
  (π.sqPolys.foldl (fun s q => s + q.terms.length) 0) +
    (π.linPigeons.foldl (fun s i => s + (phpPigeonLinearAxiom n i).terms.length) 0) +
    (π.exclPairs.foldl (fun s t => s + (phpHoleExclAxiom n t.1 t.2.1 t.2.2).terms.length) 0)

/-- Soundness of `LinearPHPSoSRefutation n`:
1. No assignment satisfies `0 ≤ phpPigeonLinearAxiom n i` for all `i` and
   `0 ≤ phpHoleExclAxiom n i₁ i₂ j` for all `i₁ ≠ i₂, j`.
2. In particular, `phpCNF n` is unsatisfiable (`(phpCNF n).Unsatisfiable`). -/
theorem LinearPHPSoSRefutation.sound {n : Nat} (π : LinearPHPSoSRefutation n) :
    (¬∃ a : Assignment ((n + 1) * n),
      (∀ i : Fin (n + 1), 0 ≤ (phpPigeonLinearAxiom n i).evalQ a) ∧
      (∀ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ → ∀ j : Fin n,
        0 ≤ (phpHoleExclAxiom n i₁ i₂ j).evalQ a)) ∧
    (phpCNF n).Unsatisfiable := by
  have hno : ¬∃ a : Assignment ((n + 1) * n),
      (∀ i : Fin (n + 1), 0 ≤ (phpPigeonLinearAxiom n i).evalQ a) ∧
      (∀ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ → ∀ j : Fin n,
        0 ≤ (phpHoleExclAxiom n i₁ i₂ j).evalQ a) := by
    rintro ⟨a, hlin, hexcl⟩
    have hcomb_nn : 0 ≤ (linearPhpSosComb n π.sqPolys π.linPigeons π.exclPairs).evalQ a := by
      dsimp only [linearPhpSosComb]
      simp only [QMLPoly.evalQ_add]
      have hsq : 0 ≤ (π.sqPolys.foldr (fun q acc => (q.mul q).add acc)
          (QMLPoly.zero ((n + 1) * n))).evalQ a := by
        rw [qmlPoly_foldr_add_evalQ]
        exact ratSum_nonneg fun q _ => by
          rw [QMLPoly.evalQ_mul]; exact mul_self_nonneg _
      have hl : 0 ≤ (π.linPigeons.foldr (fun i acc => (phpPigeonLinearAxiom n i).add acc)
          (QMLPoly.zero ((n + 1) * n))).evalQ a := by
        rw [qmlPoly_foldr_add_evalQ]
        exact ratSum_nonneg fun i _ => hlin i
      have he : 0 ≤ (π.exclPairs.foldr
          (fun t acc => (phpHoleExclAxiom n t.1 t.2.1 t.2.2).add acc)
          (QMLPoly.zero ((n + 1) * n))).evalQ a := by
        rw [qmlPoly_foldr_add_evalQ]
        exact ratSum_nonneg fun t ht => hexcl t.1 t.2.1 (π.excl_distinct t ht) t.2.2
      linarith
    have heq := QMLPoly.evalQ_eq_of_equiv π.refutes a
    rw [QMLPoly.evalQ_const] at heq
    linarith
  refine ⟨hno, fun a => ?_⟩
  by_contra hne
  have htrue : (phpCNF n).eval a = true := Bool.eq_true_of_not_eq_false hne
  have ha : ∀ c ∈ phpCNF n, c.eval a = true := (CNF.eval_eq_true_iff _ _).mp htrue
  apply hno
  refine ⟨a, fun i => ?_, fun i₁ i₂ hne' j => ?_⟩
  · have hsat : (phpTotalityClause n i).eval a = true :=
      ha _ (phpTotalityClause_mem_phpCNF n i)
    have hcl := (QMLPoly.evalQ_ofClause_nonneg (phpTotalityClause n i) a).mpr hsat
    have hev : (phpPigeonLinearAxiom n i).evalQ a =
        (QMLPoly.ofClause (phpTotalityClause n i)).evalQ a := by
      dsimp only [phpPigeonLinearAxiom, phpTotalityClause, QMLPoly.ofClause]
      rw [qmlPoly_evalQ_sub, qmlPoly_foldr_add_evalQ, QMLPoly.evalQ_one, QMLPoly.evalQ_ofMLPoly,
        clausePoly_eval_eq]
      push_cast
      rw [← ratSum_intCast, ratSum_map]
      congr 1
      refine ratSum_congr fun j _ => ?_
      simp [qmlPoly_evalQ_var, qmlBool, Lit.eval]
    linarith
  · have hsat : (if i₁.val < i₂.val then phpInjectivityClause n i₁ i₂ j
        else phpInjectivityClause n i₂ i₁ j).eval a = true := by
      rcases Nat.lt_or_gt_of_ne (fun h => hne' (Fin.ext h)) with hlt | hgt
      · simp only [hlt, ↓reduceIte]
        exact ha _ (phpInjectivityClause_mem_phpCNF hlt j)
      · have hnl : ¬(i₁.val < i₂.val) := Nat.not_lt.mpr (Nat.le_of_lt hgt)
        simp only [hnl, ↓reduceIte]
        exact ha _ (phpInjectivityClause_mem_phpCNF hgt j)
    have hboth : a (phpVar n i₁ j) = false ∨ a (phpVar n i₂ j) = false := by
      split_ifs at hsat
      · simp only [phpInjectivityClause, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
          Bool.or_eq_true, Lit.eval, beq_iff_eq] at hsat
        exact hsat
      · simp only [phpInjectivityClause, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
          Bool.or_eq_true, Lit.eval, beq_iff_eq] at hsat
        exact hsat.symm
    dsimp only [phpHoleExclAxiom]
    rw [qmlPoly_evalQ_neg, QMLPoly.evalQ_mul, qmlPoly_evalQ_var, qmlPoly_evalQ_var, qmlBool, qmlBool]
    rcases hboth with h1 | h1 <;> simp [h1]

private theorem foldl_max_le {α : Type} (xs : List α) (f : α → Nat) (B : Nat) :
    (∀ x ∈ xs, f x ≤ B) → ∀ init : Nat, init ≤ B → xs.foldl (fun d x => max d (f x)) init ≤ B := by
  intro hf
  induction xs with
  | nil => intro init hi; exact hi
  | cons x xs ih =>
      intro init hi
      simp only [List.foldl_cons]
      exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) _ (max_le hi (hf x List.mem_cons_self))

private theorem foldl_sum_le_mul {α : Type} (xs : List α) (f : α → Nat) (B : Nat) :
    (∀ x ∈ xs, f x ≤ B) → ∀ init : Nat, xs.foldl (fun s x => s + f x) init ≤ init + xs.length * B := by
  intro hf
  induction xs with
  | nil => intro init; simp
  | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
      have hx := hf x List.mem_cons_self
      have hxs := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (init + f x)
      omega

private theorem atlas_ratSum_const {α : Type} (xs : List α) (c : ℚ) :
    ratSum xs (fun _ => c) = (xs.length : ℚ) * c := by
  induction xs with
  | nil => simp [ratSum_nil]
  | cons x xs ih =>
      rw [ratSum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

private theorem atlas_ratSum_sub {α : Type} (xs : List α) (f g : α → ℚ) :
    ratSum xs (fun x => f x - g x) = ratSum xs f - ratSum xs g := by
  induction xs with
  | nil => simp [ratSum_nil]
  | cons x xs ih => rw [ratSum_cons, ratSum_cons, ratSum_cons, ih]; ring

private theorem atlas_foldr_add_terms_len {α : Type} {n : Nat} (xs : List α) (f : α → QMLPoly n) :
    (xs.foldr (fun x acc => (f x).add acc) (QMLPoly.zero n)).terms.length =
      xs.foldl (fun s x => s + (f x).terms.length) 0 := by
  have hmap : ∀ (ys : List α) (init : Nat),
      init + (ys.foldr (fun x acc => (f x).add acc) (QMLPoly.zero n)).terms.length =
        ys.foldl (fun s x => s + (f x).terms.length) init := by
    intro ys
    induction ys with
    | nil => intro init; simp [QMLPoly.zero]
    | cons y ys ih =>
        intro init
        simp only [List.foldr_cons, List.foldl_cons]
        have hlen : ((f y).add (ys.foldr (fun x acc => (f x).add acc) (QMLPoly.zero n))).terms.length =
            (f y).terms.length + (ys.foldr (fun x acc => (f x).add acc) (QMLPoly.zero n)).terms.length := by
          simp [QMLPoly.add]
        rw [hlen, ← Nat.add_assoc, ih (init + (f y).terms.length)]
  simpa using hmap xs 0

/-- **Degree-`2`, `O(n^3)` Linear-Axiom Sum-of-Squares Refutation of `PHP_n^{n+1}`
(`linearPhp_deg2_sos_refutation`):**
For every `n : Nat`, the linear/quadratic pigeonhole system (`phpPigeonLinearAxiom` and
`phpHoleExclAxiom`) admits an explicit `LinearPHPSoSRefutation n` of **degree `≤ 2`** and
**`≤ 8 * (n + 1) ^ 3`** polynomial terms (matching `cslib-frontier` `SumOfSquares/Pigeonhole.lean`
PR `#9425` `refutableInDegree_two_pigeonhole`). -/
theorem linearPhp_deg2_sos_refutation (n : Nat) :
    ∃ π : LinearPHPSoSRefutation n,
      π.degree ≤ 2 ∧ π.termCount ≤ 8 * (n + 1) ^ 3 := by
  let sqs := (List.finRange n).map (phpHoleSquare n)
  let lins := List.finRange (n + 1)
  let excls := phpExclPairs n
  have href : (linearPhpSosComb n sqs lins excls).Equiv (QMLPoly.const ((n + 1) * n) (-1)) := by
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    rw [QMLPoly.evalQ_const]
    dsimp only [linearPhpSosComb]
    simp only [QMLPoly.evalQ_add]
    rw [qmlPoly_foldr_add_evalQ, qmlPoly_foldr_add_evalQ, qmlPoly_foldr_add_evalQ]
    let x : Fin (n + 1) → Fin n → ℚ := fun i j => qmlBool a (phpVar n i j)
    let holeSum : Fin n → ℚ := fun j => ratSum (List.finRange (n + 1)) (fun i => x i j)
    have hsq_eval : ratSum sqs (fun q => (q.mul q).evalQ a) =
        ratSum (List.finRange n) (fun j => (1 - holeSum j) * (1 - holeSum j)) := by
      dsimp only [sqs]
      rw [ratSum_map]
      refine ratSum_congr fun j _ => ?_
      rw [QMLPoly.evalQ_mul]
      dsimp only [phpHoleSquare, holeSum, x]
      rw [qmlPoly_evalQ_sub, QMLPoly.evalQ_one, qmlPoly_foldr_add_evalQ]
      have hvar : ratSum (List.finRange (n + 1)) (fun i => (QMLPoly.var (phpVar n i j)).evalQ a) =
          ratSum (List.finRange (n + 1)) (fun i => qmlBool a (phpVar n i j)) :=
        ratSum_congr fun i _ => qmlPoly_evalQ_var _ a
      rw [hvar]
    have hlin_eval : ratSum lins (fun i => (phpPigeonLinearAxiom n i).evalQ a) =
        ratSum (List.finRange (n + 1)) (fun i => ratSum (List.finRange n) (fun j => x i j) - 1) := by
      dsimp only [lins]
      refine ratSum_congr fun i _ => ?_
      dsimp only [phpPigeonLinearAxiom, x]
      rw [qmlPoly_evalQ_sub, qmlPoly_foldr_add_evalQ, QMLPoly.evalQ_one]
      congr 1
      exact ratSum_congr fun j _ => qmlPoly_evalQ_var _ a
    have hexcl_eval : ratSum excls (fun t => (phpHoleExclAxiom n t.1 t.2.1 t.2.2).evalQ a) =
        ratSum (List.finRange n) (fun j => -(holeSum j * holeSum j) + holeSum j) := by
      dsimp only [excls, phpExclPairs]
      rw [ratSum_flatMap]
      have hinner1 : ratSum (List.finRange (n + 1)) (fun i₁ =>
          ratSum (((List.finRange (n + 1)).filter (fun i₂ => decide (i₁ ≠ i₂))).flatMap
            (fun i₂ => (List.finRange n).map fun j => (i₁, i₂, j)))
            (fun t => (phpHoleExclAxiom n t.1 t.2.1 t.2.2).evalQ a)) =
          ratSum (List.finRange (n + 1)) (fun i₁ =>
            ratSum (List.finRange (n + 1)) (fun i₂ =>
              ratSum (List.finRange n) (fun j =>
                if i₁ = i₂ then 0 else -(x i₁ j * x i₂ j)))) := by
        refine ratSum_congr fun i₁ _ => ?_
        rw [ratSum_flatMap]
        have hflt : ∀ xs : List (Fin (n + 1)),
            ratSum (xs.filter (fun i₂ => decide (i₁ ≠ i₂)))
              (fun i₂ => ratSum ((List.finRange n).map fun j => (i₁, i₂, j))
                (fun t => (phpHoleExclAxiom n t.1 t.2.1 t.2.2).evalQ a)) =
            ratSum xs (fun i₂ => ratSum (List.finRange n) (fun j =>
              if i₁ = i₂ then 0 else -(x i₁ j * x i₂ j))) := by
          intro xs
          induction xs with
          | nil => simp [ratSum_nil]
          | cons i₂ rest ih =>
              rw [List.filter_cons, ratSum_cons]
              by_cases hne : i₁ = i₂
              · have hdec : decide (i₁ ≠ i₂) = false := decide_eq_false (not_not.mpr hne)
                rw [hdec]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hz : ratSum (List.finRange n)
                    (fun j => if i₁ = i₂ then (0 : ℚ) else -(x i₁ j * x i₂ j)) = 0 :=
                  ratSum_zero_of_all fun _ _ => by simp [hne]
                rw [hz, zero_add, ih]
              · have hdec : decide (i₁ ≠ i₂) = true := decide_eq_true hne
                rw [hdec]
                simp only [↓reduceIte, ratSum_cons]
                rw [ratSum_map]
                congr 1
                refine ratSum_congr fun j _ => ?_
                simp [phpHoleExclAxiom, x, hne]
        exact hflt (List.finRange (n + 1))
      rw [hinner1, ratSum_congr fun i₁ _ => ratSum_comm _ _ _, ratSum_comm]
      refine ratSum_congr fun j _ => ?_
      have hidem : ∀ i : Fin (n + 1), x i j * x i j = x i j := by
        intro i
        dsimp only [x, qmlBool]
        cases a (phpVar n i j) <;> simp
      have hprod : holeSum j * holeSum j =
          ratSum (List.finRange (n + 1)) (fun i₁ =>
            ratSum (List.finRange (n + 1)) (fun i₂ => x i₁ j * x i₂ j)) := by
        dsimp only [holeSum]
        rw [← ratSum_mul_right]
        exact ratSum_congr fun i₁ _ => (ratSum_mul_left _ _ _).symm
      have hdiag : ratSum (List.finRange (n + 1)) (fun i₁ =>
          ratSum (List.finRange (n + 1)) (fun i₂ =>
            if i₁ = i₂ then x i₁ j * x i₂ j else 0)) = holeSum j := by
        dsimp only [holeSum]
        refine ratSum_congr fun i₁ _ => ?_
        rw [ratSum_single_nodup (List.nodup_finRange _) (List.mem_finRange i₁)
          (fun i₂ _ hne => by simp [Ne.symm hne])]
        simp [hidem i₁]
      have hdiff :
          ratSum (List.finRange (n + 1)) (fun i₁ =>
            ratSum (List.finRange (n + 1)) (fun i₂ =>
              if i₁ = i₂ then 0 else -(x i₁ j * x i₂ j))) -
          ratSum (List.finRange (n + 1)) (fun i₁ =>
            ratSum (List.finRange (n + 1)) (fun i₂ =>
              if i₁ = i₂ then x i₁ j * x i₂ j else 0)) =
          -(holeSum j * holeSum j) := by
        rw [← atlas_ratSum_sub, hprod]
        have hneg_list : ∀ {α : Type} (xs : List α) (f : α → ℚ),
            -ratSum xs f = ratSum xs (fun z => -f z) := by
          intro α xs f
          induction xs with
          | nil => simp [ratSum_nil]
          | cons z zs ih => rw [ratSum_cons, ratSum_cons, neg_add, ih]
        have hneg : -ratSum (List.finRange (n + 1)) (fun i₁ =>
              ratSum (List.finRange (n + 1)) (fun i₂ => x i₁ j * x i₂ j)) =
            ratSum (List.finRange (n + 1)) (fun i₁ =>
              ratSum (List.finRange (n + 1)) (fun i₂ => -(x i₁ j * x i₂ j))) := by
          rw [hneg_list]
          exact ratSum_congr fun i₁ _ => hneg_list _ _
        rw [hneg]
        refine ratSum_congr fun i₁ _ => ?_
        rw [← atlas_ratSum_sub]
        refine ratSum_congr fun i₂ _ => ?_
        by_cases heq : i₁ = i₂ <;> simp [heq]
      linarith [hdiff, hdiag]
    rw [hsq_eval, hlin_eval, hexcl_eval]
    have hsq_excl :
        ratSum (List.finRange n) (fun j => (1 - holeSum j) * (1 - holeSum j)) +
        ratSum (List.finRange n) (fun j => -(holeSum j * holeSum j) + holeSum j) =
          (n : ℚ) - ratSum (List.finRange n) holeSum := by
      have hr : (n : ℚ) - ratSum (List.finRange n) holeSum =
          ratSum (List.finRange n) (fun j => 1 - holeSum j) := by
        rw [atlas_ratSum_sub, atlas_ratSum_const, List.length_finRange]
        ring
      rw [← ratSum_add, hr]
      refine ratSum_congr fun j _ => by ring
    have hlin_sum :
        ratSum (List.finRange (n + 1)) (fun i => ratSum (List.finRange n) (fun j => x i j) - 1) =
          ratSum (List.finRange n) holeSum - ((n + 1 : Nat) : ℚ) := by
      rw [atlas_ratSum_sub, atlas_ratSum_const, List.length_finRange, mul_one, ratSum_comm]
    have hadd_assoc :
        ratSum (List.finRange n) (fun j => (1 - holeSum j) * (1 - holeSum j)) +
          ratSum (List.finRange (n + 1)) (fun i => ratSum (List.finRange n) (fun j => x i j) - 1) +
          ratSum (List.finRange n) (fun j => -(holeSum j * holeSum j) + holeSum j) =
        (ratSum (List.finRange n) (fun j => (1 - holeSum j) * (1 - holeSum j)) +
          ratSum (List.finRange n) (fun j => -(holeSum j * holeSum j) + holeSum j)) +
          ratSum (List.finRange (n + 1)) (fun i => ratSum (List.finRange n) (fun j => x i j) - 1) := by
      ring
    rw [hadd_assoc, hsq_excl, hlin_sum]
    push_cast
    ring
  let π : LinearPHPSoSRefutation n :=
    { sqPolys := sqs
      linPigeons := lins
      exclPairs := excls
      excl_distinct := fun _ ht => mem_phpExclPairs ht
      refutes := href }
  have hdeg_sq : ∀ q ∈ sqs, 2 * q.maxDeg ≤ 2 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
    have h1 : (phpHoleSquare n j).maxDeg ≤ 1 := by
      dsimp only [phpHoleSquare]
      refine le_trans (qmlPoly_maxDeg_sub_le _ _) (max_le (by simp) ?_)
      exact qmlPoly_foldr_add_maxDeg _ _ 1 fun i _ => qmlPoly_maxDeg_var _
    omega
  have hdeg_lin : ∀ i ∈ lins, (phpPigeonLinearAxiom n i).maxDeg ≤ 2 := by
    intro i _
    dsimp only [phpPigeonLinearAxiom]
    refine le_trans (qmlPoly_maxDeg_sub_le _ _) (max_le ?_ (by simp))
    exact qmlPoly_foldr_add_maxDeg _ _ 2 fun j _ => le_trans (qmlPoly_maxDeg_var _) (by omega)
  have hdeg_excl : ∀ t ∈ excls, (phpHoleExclAxiom n t.1 t.2.1 t.2.2).maxDeg ≤ 2 := by
    intro t _
    dsimp only [phpHoleExclAxiom]
    refine le_trans (qmlPoly_maxDeg_neg_le _) (le_trans (QMLPoly.maxDeg_mul_le _ _) ?_)
    have h1 := qmlPoly_maxDeg_var (phpVar n t.1 t.2.2)
    have h2 := qmlPoly_maxDeg_var (phpVar n t.2.1 t.2.2)
    omega
  have hdeg : π.degree ≤ 2 :=
    max_le (foldl_max_le sqs (fun q => 2 * q.maxDeg) 2 hdeg_sq 0 (Nat.zero_le 2))
      (max_le (foldl_max_le lins (fun i => (phpPigeonLinearAxiom n i).maxDeg) 2 hdeg_lin 0
          (Nat.zero_le 2))
        (foldl_max_le excls (fun t => (phpHoleExclAxiom n t.1 t.2.1 t.2.2).maxDeg) 2 hdeg_excl 0
          (Nat.zero_le 2)))
  have hsq_len : sqs.length = n := by simp [sqs]
  have hlins_len : lins.length = n + 1 := by simp [lins]
  have hexcls_len : excls.length ≤ (n + 1) * (n + 1) * n := by
    dsimp only [excls, phpExclPairs]
    rw [List.length_flatMap]
    have h1 : ∀ i₁ ∈ List.finRange (n + 1),
        (((List.finRange (n + 1)).filter (fun i₂ => decide (i₁ ≠ i₂))).flatMap
          (fun i₂ => (List.finRange n).map fun j => (i₁, i₂, j))).length ≤ (n + 1) * n := by
      intro i₁ _
      rw [List.length_flatMap]
      have hf : ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁ ≠ i₂))).length ≤ n + 1 := by
        simpa [List.length_finRange] using
          List.length_filter_le (fun i₂ => decide (i₁ ≠ i₂)) (List.finRange (n + 1))
      have hmap : ∀ (xs : List (Fin (n + 1))),
          (xs.map (fun i₂ => ((List.finRange n).map fun j => (i₁, i₂, j)).length)).sum =
            xs.length * n := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_map,
              List.length_finRange]
            simp only [List.length_map, List.length_finRange] at ih
            rw [ih]
            ring
      rw [hmap]
      exact Nat.mul_le_mul_right n hf
    have hsum : ∀ (xs : List (Fin (n + 1))) (g : Fin (n + 1) → Nat) (B : Nat),
        (∀ x ∈ xs, g x ≤ B) → (xs.map g).sum ≤ xs.length * B := by
      intro xs g B hg
      induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := hg x List.mem_cons_self
          have h2 := ih fun y hy => hg y (List.mem_cons_of_mem _ hy)
          omega
    have hr := hsum (List.finRange (n + 1)) _ ((n + 1) * n) h1
    simpa [List.length_finRange, Nat.mul_assoc] using hr
  have hsq_tlen : ∀ q ∈ sqs, q.terms.length ≤ n + 2 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
    dsimp only [phpHoleSquare, QMLPoly.sub, QMLPoly.add, QMLPoly.neg, QMLPoly.scale, QMLPoly.one]
    simp only [neg_eq_zero, one_ne_zero, ↓reduceIte, List.length_append, List.length_singleton,
      List.length_map]
    have hfl : ((List.finRange (n + 1)).foldr (fun i acc => (QMLPoly.var (phpVar n i j)).add acc)
        (QMLPoly.zero ((n + 1) * n))).terms.length =
        (List.finRange (n + 1)).foldl (fun s x => s + (QMLPoly.var (phpVar n x j)).terms.length) 0 :=
      atlas_foldr_add_terms_len (List.finRange (n + 1)) (fun i => QMLPoly.var (phpVar n i j))
    dsimp only [QMLPoly.add] at hfl
    have hfb := foldl_sum_le_mul (List.finRange (n + 1))
      (fun i => (QMLPoly.var (phpVar n i j)).terms.length) 1 (fun _ _ => by simp [QMLPoly.var]) 0
    simp only [List.length_finRange, Nat.mul_one, Nat.zero_add] at hfb
    omega
  have hlins_tlen : ∀ i ∈ lins, (phpPigeonLinearAxiom n i).terms.length ≤ n + 1 := by
    intro i _
    dsimp only [phpPigeonLinearAxiom, QMLPoly.sub, QMLPoly.add, QMLPoly.neg, QMLPoly.scale, QMLPoly.one]
    simp only [neg_eq_zero, one_ne_zero, ↓reduceIte, List.length_append, List.length_singleton,
      List.length_map]
    have hfl : ((List.finRange n).foldr (fun j acc => (QMLPoly.var (phpVar n i j)).add acc)
        (QMLPoly.zero ((n + 1) * n))).terms.length =
        (List.finRange n).foldl (fun s x => s + (QMLPoly.var (phpVar n i x)).terms.length) 0 :=
      atlas_foldr_add_terms_len (List.finRange n) (fun j => QMLPoly.var (phpVar n i j))
    dsimp only [QMLPoly.add] at hfl
    have hfb := foldl_sum_le_mul (List.finRange n)
      (fun j => (QMLPoly.var (phpVar n i j)).terms.length) 1 (fun _ _ => by simp [QMLPoly.var]) 0
    simp only [List.length_finRange, Nat.mul_one, Nat.zero_add] at hfb
    omega
  have hexcl_tlen : ∀ t ∈ excls, (phpHoleExclAxiom n t.1 t.2.1 t.2.2).terms.length ≤ 1 := by
    intro t _
    dsimp only [phpHoleExclAxiom, QMLPoly.neg, QMLPoly.scale, QMLPoly.mul, QMLPoly.var]
    simp
  have h1 := foldl_sum_le_mul sqs (fun q => q.terms.length) (n + 2) hsq_tlen 0
  have h2 := foldl_sum_le_mul lins (fun i => (phpPigeonLinearAxiom n i).terms.length) (n + 1)
    hlins_tlen 0
  have h3 := foldl_sum_le_mul excls (fun t => (phpHoleExclAxiom n t.1 t.2.1 t.2.2).terms.length)
    1 hexcl_tlen 0
  have htc : π.termCount ≤ 8 * (n + 1) ^ 3 := by
    dsimp only [LinearPHPSoSRefutation.termCount, π]
    rw [hsq_len] at h1
    rw [hlins_len] at h2
    have h3' : excls.foldl (fun s t => s + (phpHoleExclAxiom n t.1 t.2.1 t.2.2).terms.length) 0 ≤
        (n + 1) * (n + 1) * n := by omega
    nlinarith
  exact ⟨π, hdeg, htc⟩

/-! ## Section 2: `TreeSA ⊊_p SA` via Constructive `O(n^4)` `SAProof (phpCNF n)` & `DAGRes ≤_p SA ≤_p SoS` -/

private def phpHoleAtMostOneAx (n' : Nat) (j : Fin (n' + 1)) :
    ∀ m : Nat, m ≤ n' → List (SAAxiomTerm ((n' + 2) * (n' + 1)))
  | 0, _ =>
      [⟨1, JuntaTerm.one _, phpInjectivityClause (n' + 1) ⟨0, by omega⟩ ⟨1, by omega⟩ j⟩]
  | k + 1, hk =>
      let prev := phpHoleAtMostOneAx n' j k (by omega)
      let iNew : Fin (n' + 2) := ⟨k + 2, by omega⟩
      let litNeg : Lit ((n' + 2) * (n' + 1)) := ⟨phpVar (n' + 1) iNew j, false⟩
      let lifted : List (SAAxiomTerm ((n' + 2) * (n' + 1))) :=
        prev.map (fun t => { t with junta := ⟨litNeg :: t.junta.lits⟩ })
      let pairs : List (SAAxiomTerm ((n' + 2) * (n' + 1))) :=
        (List.finRange (k + 2)).map fun i =>
          let iFin : Fin (n' + 2) := ⟨i.val, by omega⟩
          ⟨1, ⟨[⟨phpVar (n' + 1) iFin j, true⟩]⟩, phpInjectivityClause (n' + 1) iFin iNew j⟩
      lifted ++ pairs

private theorem phpHoleAtMostOneAx_props (n' : Nat) (j : Fin (n' + 1)) :
    ∀ (m : Nat) (hm : m ≤ n'),
      let ts := phpHoleAtMostOneAx n' j m hm
      (∀ t ∈ ts, t.clause ∈ phpCNF (n' + 1) ∧ t.coeff = 1 ∧
        t.junta.lits.length ≤ m ∧ t.clause.length = 2) ∧
      ts.length ≤ (m + 1) ^ 2 ∧
      (∀ a : Assignment ((n' + 2) * (n' + 1)),
        intSum ts (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
          (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) =
          1 - intSum (List.finRange (m + 2)) (fun i =>
            boolInt (a (phpVar (n' + 1) ⟨i.val, by omega⟩ j)))) := by
  intro m
  induction m with
  | zero =>
      intro hm
      dsimp only [phpHoleAtMostOneAx]
      refine ⟨fun t ht => ?_, by simp, fun a => ?_⟩
      · rw [List.mem_singleton] at ht
        subst ht
        exact ⟨phpInjectivityClause_mem_phpCNF (by decide : (0 : Nat) < 1) j, rfl,
          by simp [JuntaTerm.one], by simp [phpInjectivityClause]⟩
      · have hlhs : intSum ([⟨1, JuntaTerm.one ((n' + 2) * (n' + 1)),
              phpInjectivityClause (n' + 1) ⟨0, by omega⟩ ⟨1, by omega⟩ j⟩] :
              List (SAAxiomTerm ((n' + 2) * (n' + 1))))
            (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
              (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) =
            boolInt (!(a (phpVar (n' + 1) ⟨0, by omega⟩ j))) +
              boolInt (!(a (phpVar (n' + 1) ⟨1, by omega⟩ j))) - 1 := by
          simp [intSum_cons, intSum_nil, JuntaTerm.evalBool, JuntaTerm.one, phpInjectivityClause,
            Lit.eval]
        have hrhs : intSum (List.finRange 2)
            (fun i => boolInt (a (phpVar (n' + 1) ⟨i.val, by omega⟩ j))) =
            boolInt (a (phpVar (n' + 1) ⟨0, by omega⟩ j)) +
              boolInt (a (phpVar (n' + 1) ⟨1, by omega⟩ j)) := by
          rw [List.finRange_succ_last, intSum_append, intSum_cons, intSum_nil, Int.add_zero,
            intSum_map]
          have hr1 : List.finRange 1 = [0] := rfl
          rw [hr1, intSum_cons, intSum_nil, Int.add_zero]
          rfl
        rw [hlhs, hrhs]
        have hz0 : (⟨0, by omega⟩ : Fin (n' + 2)) = 0 := rfl
        have hz1 : (⟨1, by omega⟩ : Fin (n' + 2)) = 1 :=
          Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
        rw [hz0, hz1]
        cases a (phpVar (n' + 1) 0 j) <;> cases a (phpVar (n' + 1) 1 j) <;> simp [boolInt]
  | succ k ih =>
      intro hk
      obtain ⟨ih_props, ih_len, ih_eval⟩ := ih (by omega)
      dsimp only [phpHoleAtMostOneAx]
      let prev := phpHoleAtMostOneAx n' j k (by omega)
      let iNew : Fin (n' + 2) := ⟨k + 2, by omega⟩
      let litNeg : Lit ((n' + 2) * (n' + 1)) := ⟨phpVar (n' + 1) iNew j, false⟩
      let lifted : List (SAAxiomTerm ((n' + 2) * (n' + 1))) :=
        prev.map (fun t => { t with junta := ⟨litNeg :: t.junta.lits⟩ })
      let pairs : List (SAAxiomTerm ((n' + 2) * (n' + 1))) :=
        (List.finRange (k + 2)).map fun i =>
          let iFin : Fin (n' + 2) := ⟨i.val, by omega⟩
          ⟨1, ⟨[⟨phpVar (n' + 1) iFin j, true⟩]⟩, phpInjectivityClause (n' + 1) iFin iNew j⟩
      refine ⟨fun t ht => ?_, ?_, fun a => ?_⟩
      · rcases List.mem_append.mp ht with hl | hp
        · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp hl
          obtain ⟨hc, hco, hjl, hcl⟩ := ih_props t₀ ht₀
          exact ⟨hc, hco, by simp only [List.length_cons]; omega, hcl⟩
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
          have hlt : (⟨i.val, by omega⟩ : Fin (n' + 2)).val < iNew.val := by
            dsimp only [iNew]; omega
          exact ⟨phpInjectivityClause_mem_phpCNF hlt j, rfl,
            by simp only [List.length_cons, List.length_nil]; omega,
            by simp [phpInjectivityClause]⟩
      · rw [List.length_append]
        have hl1 : lifted.length = prev.length := List.length_map ..
        have hl2 : pairs.length = k + 2 := by simp [pairs]
        rw [hl1, hl2]
        nlinarith
      · rw [intSum_append]
        have hlast :
            intSum (List.finRange (k + 3))
              (fun i => boolInt (a (phpVar (n' + 1) ⟨i.val, by omega⟩ j))) =
              intSum (List.finRange (k + 2))
                (fun i => boolInt (a (phpVar (n' + 1) ⟨i.val, by omega⟩ j))) +
              boolInt (a (phpVar (n' + 1) iNew j)) := by
          rw [List.finRange_succ_last, intSum_append, intSum_cons, intSum_nil, Int.add_zero,
            intSum_map]
          congr 1
        rw [hlast]
        by_cases ha : a (phpVar (n' + 1) iNew j) = true
        · have hl_zero :
              intSum lifted (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
                (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) = 0 := by
            dsimp only [lifted]
            rw [intSum_map]
            have hz : ∀ xs : List (SAAxiomTerm ((n' + 2) * (n' + 1))),
                intSum xs (fun t₀ =>
                  ({ t₀ with junta := ⟨litNeg :: t₀.junta.lits⟩ }.coeff : Int) *
                    (if (⟨litNeg :: t₀.junta.lits⟩ : JuntaTerm _).evalBool a then 1 else 0) *
                    (intSum t₀.clause (fun l => boolInt (l.eval a)) - 1)) = 0 := by
              intro xs
              induction xs with
              | nil => simp [intSum_nil]
              | cons t₀ ts ihz =>
                  have hjf : (⟨litNeg :: t₀.junta.lits⟩ : JuntaTerm _).evalBool a = false := by
                    simp [JuntaTerm.evalBool, List.all_cons, litNeg, Lit.eval, ha]
                  rw [intSum_cons, hjf]
                  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, Int.zero_add]
                  exact ihz
            exact hz prev
          have hp_sum :
              intSum pairs (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
                (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) =
                -intSum (List.finRange (k + 2)) (fun i =>
                  boolInt (a (phpVar (n' + 1) ⟨i.val, by omega⟩ j))) := by
            dsimp only [pairs]
            rw [intSum_map]
            clear ih_props ih_len ih_eval hl_zero hlast
            have hgen : ∀ xs : List (Fin (k + 2)),
                intSum xs (fun i =>
                  ((({ coeff := 1
                       junta := ⟨[⟨phpVar (n' + 1) ⟨i.val, by omega⟩ j, true⟩]⟩
                       clause := phpInjectivityClause (n' + 1) ⟨i.val, by omega⟩ iNew j } :
                      SAAxiomTerm ((n' + 2) * (n' + 1))).coeff : Int) *
                    if ({ coeff := 1
                          junta := ⟨[⟨phpVar (n' + 1) ⟨i.val, by omega⟩ j, true⟩]⟩
                          clause := phpInjectivityClause (n' + 1) ⟨i.val, by omega⟩ iNew j } :
                        SAAxiomTerm ((n' + 2) * (n' + 1))).junta.evalBool a then 1 else 0) *
                    (intSum (phpInjectivityClause (n' + 1) ⟨i.val, by omega⟩ iNew j)
                      (fun l => boolInt (l.eval a)) - 1)) =
                  -intSum xs (fun i => boolInt (a (phpVar (n' + 1) ⟨i.val, by omega⟩ j))) := by
              intro xs
              induction xs with
              | nil => simp [intSum_nil]
              | cons i is ihx =>
                  rw [intSum_cons, intSum_cons, ihx]
                  simp only [JuntaTerm.evalBool, List.all_cons, List.all_nil, Bool.and_true,
                    phpInjectivityClause, intSum_cons, intSum_nil, Lit.eval, ha]
                  cases a (phpVar (n' + 1) ⟨i.val, by omega⟩ j) <;>
                    (simp [boolInt]; try ring)
            exact hgen (List.finRange (k + 2))
          rw [hl_zero, Int.zero_add, hp_sum, ha, boolInt_true]
          ring
        · have haf : a (phpVar (n' + 1) iNew j) = false := Bool.eq_false_iff.mpr ha
          have hl_eq :
              intSum lifted (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
                (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) =
                1 - intSum (List.finRange (k + 2)) (fun i =>
                  boolInt (a (phpVar (n' + 1) ⟨i.val, by omega⟩ j))) := by
            rw [← ih_eval a]
            dsimp only [lifted, prev]
            rw [intSum_map]
            refine intSum_congr fun t₀ _ => ?_
            have hj_eq : (⟨litNeg :: t₀.junta.lits⟩ : JuntaTerm _).evalBool a =
                t₀.junta.evalBool a := by
              simp [JuntaTerm.evalBool, List.all_cons, litNeg, Lit.eval, haf]
            rw [hj_eq]
          have hp_zero :
              intSum pairs (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
                (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) = 0 := by
            dsimp only [pairs]
            rw [intSum_map]
            have hz : ∀ xs : List (Fin (k + 2)),
                (∀ x ∈ xs,
                  ((({ coeff := 1
                       junta := ⟨[⟨phpVar (n' + 1) ⟨x.val, by omega⟩ j, true⟩]⟩
                       clause := phpInjectivityClause (n' + 1) ⟨x.val, by omega⟩ iNew j } :
                      SAAxiomTerm ((n' + 2) * (n' + 1))).coeff : Int) *
                    if ({ coeff := 1
                          junta := ⟨[⟨phpVar (n' + 1) ⟨x.val, by omega⟩ j, true⟩]⟩
                          clause := phpInjectivityClause (n' + 1) ⟨x.val, by omega⟩ iNew j } :
                        SAAxiomTerm ((n' + 2) * (n' + 1))).junta.evalBool a then 1 else 0) *
                    (intSum (phpInjectivityClause (n' + 1) ⟨x.val, by omega⟩ iNew j)
                      (fun l => boolInt (l.eval a)) - 1) = 0) →
                intSum xs (fun x =>
                  ((({ coeff := 1
                       junta := ⟨[⟨phpVar (n' + 1) ⟨x.val, by omega⟩ j, true⟩]⟩
                       clause := phpInjectivityClause (n' + 1) ⟨x.val, by omega⟩ iNew j } :
                      SAAxiomTerm ((n' + 2) * (n' + 1))).coeff : Int) *
                    if ({ coeff := 1
                          junta := ⟨[⟨phpVar (n' + 1) ⟨x.val, by omega⟩ j, true⟩]⟩
                          clause := phpInjectivityClause (n' + 1) ⟨x.val, by omega⟩ iNew j } :
                        SAAxiomTerm ((n' + 2) * (n' + 1))).junta.evalBool a then 1 else 0) *
                    (intSum (phpInjectivityClause (n' + 1) ⟨x.val, by omega⟩ iNew j)
                      (fun l => boolInt (l.eval a)) - 1)) = 0 := by
              intro xs hxs
              induction xs with
              | nil => simp [intSum_nil]
              | cons y ys ihy =>
                  rw [intSum_cons, hxs y List.mem_cons_self, Int.zero_add]
                  exact ihy fun z hz => hxs z (List.mem_cons_of_mem _ hz)
            refine hz _ fun i _ => ?_
            simp only [JuntaTerm.evalBool, List.all_cons, List.all_nil, Bool.and_true,
              phpInjectivityClause, intSum_cons, intSum_nil, Lit.eval, haf]
            cases a (phpVar (n' + 1) ⟨i.val, by omega⟩ j) <;> simp [boolInt]
          rw [hl_eq, hp_zero, Int.add_zero, haf, boolInt_false]
          ring

private theorem atlas_intSum_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    intSum (xs.flatMap g) f = intSum xs (fun x => intSum (g x) f) := by
  induction xs with
  | nil => simp [intSum_nil]
  | cons x xs ih => rw [List.flatMap_cons, intSum_append, ih, intSum_cons]

private theorem foldl_ax_size_bound {N : Nat} (ts : List (SAAxiomTerm N)) (B : Nat)
    (h : ∀ t ∈ ts, (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1 ≤ B) :
    ts.foldl (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) 0 ≤
      ts.length * B := by
  have hnorm : ∀ (ys : List (SAAxiomTerm N)) (init : Nat),
      ys.foldl (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1)
        init =
      ys.foldl (fun s t => s + ((Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1))
        init := by
    intro ys
    induction ys with
    | nil => intro init; rfl
    | cons t ts' ih =>
        intro init
        simp only [List.foldl_cons]
        rw [show init + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1 =
          init + ((Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) by omega]
        exact ih _
  rw [hnorm]
  simpa using foldl_sum_le_mul ts
    (fun t => (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) B h 0

/-- **Polynomial-Size Degree-`n` Sherali–Adams Refutation of `phpCNF n` (`php_sa_poly_size`):**
For every `n : Nat`, `phpCNF n` admits an integer-coefficient (`denom = 1`) `SAProof (phpCNF n)`
of exact degree `n`, `termCount ≤ 2 * (n + 1) ^ 3`, and binary size `≤ 64 * (n + 1) ^ 4`. -/
theorem php_sa_poly_size (n : Nat) :
    ∃ π : SAProof (phpCNF n),
      π.degree = n ∧ π.denom = 1 ∧ π.termCount ≤ 2 * (n + 1) ^ 3 ∧
      π.size ≤ 64 * (n + 1) ^ 4 := by
  cases n with
  | zero =>
      let π₀ : SAProof (phpCNF 0) :=
        { denom := 1
          denom_pos := Nat.zero_lt_one
          axiomTerms := [⟨1, JuntaTerm.one 0, []⟩]
          juntaTerms := []
          clauses_valid := by
            have hmem : ([] : Clause 0) ∈ phpCNF 0 :=
              phpTotalityClause_mem_phpCNF 0 ⟨0, Nat.zero_lt_one⟩
            simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true hmem]
          refutes := by
            refine (MLPoly.equivBool_eq_true_iff _ _).mpr (mlPoly_equiv_of_forall_eval fun a => ?_)
            simp [MLPoly.eval_const, saCombPoly_eval_eq, intSum_cons, intSum_nil,
              JuntaTerm.evalBool, JuntaTerm.one] }
      have hdeg0 : π₀.degree = 0 :=
        Nat.eq_zero_of_le_zero (by simp [SAProof.degree, saCombDegree, π₀, JuntaTerm.deg_one,
          clauseAxDeg])
      refine ⟨π₀, hdeg0, rfl, by simp [SAProof.termCount, π₀], ?_⟩
      decide
  | succ n' =>
      let holeTerms := (List.finRange (n' + 1)).flatMap fun j => phpHoleAtMostOneAx n' j n' (le_refl n')
      let totTerms : List (SAAxiomTerm ((n' + 2) * (n' + 1))) :=
        (List.finRange (n' + 2)).map fun i =>
          ⟨1, JuntaTerm.one _, phpTotalityClause (n' + 1) i⟩
      have hhole_eval : ∀ j : Fin (n' + 1), ∀ a : Assignment ((n' + 2) * (n' + 1)),
          intSum (phpHoleAtMostOneAx n' j n' (le_refl n'))
            (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
              (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) =
            1 - intSum (List.finRange (n' + 2)) (fun i => boolInt (a (phpVar (n' + 1) i j))) := by
        intro j a
        have he := (phpHoleAtMostOneAx_props n' j n' (le_refl n')).2.2 a
        convert he using 2
      have hvalid : (holeTerms ++ totTerms).all (fun t => decide (t.clause ∈ phpCNF (n' + 1))) = true := by
        refine List.all_eq_true.mpr fun t ht => decide_eq_true ?_
        rcases List.mem_append.mp ht with hh | htot
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hh
          exact ((phpHoleAtMostOneAx_props n' j n' (le_refl n')).1 t hj).1
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
          exact phpTotalityClause_mem_phpCNF (n' + 1) i
      have hrefutes : (saCombPoly (holeTerms ++ totTerms) []).Equiv
          (MLPoly.const ((n' + 2) * (n' + 1)) (-1)) := by
        refine mlPoly_equiv_of_forall_eval fun a => ?_
        rw [MLPoly.eval_const, saCombPoly_eval_eq, intSum_nil, Int.add_zero, intSum_append,
          atlas_intSum_flatMap]
        have hholes :
            intSum (List.finRange (n' + 1)) (fun j =>
              intSum (phpHoleAtMostOneAx n' j n' (le_refl n'))
                (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
                  (intSum t.clause (fun l => boolInt (l.eval a)) - 1))) =
              ((n' + 1 : Nat) : Int) -
                intSum (List.finRange (n' + 1)) (fun j =>
                  intSum (List.finRange (n' + 2)) (fun i => boolInt (a (phpVar (n' + 1) i j)))) := by
          rw [intSum_congr fun j _ => hhole_eval j a, intSum_sub, intSum_const, List.length_finRange,
            Int.mul_one]
        have htots :
            intSum totTerms (fun t => (t.coeff : Int) * (if t.junta.evalBool a then 1 else 0) *
              (intSum t.clause (fun l => boolInt (l.eval a)) - 1)) =
              intSum (List.finRange (n' + 2)) (fun i =>
                intSum (List.finRange (n' + 1)) (fun j => boolInt (a (phpVar (n' + 1) i j)))) -
                ((n' + 2 : Nat) : Int) := by
          dsimp only [totTerms]
          rw [intSum_map]
          have hstep : ∀ i : Fin (n' + 2),
              ((({ coeff := 1, junta := JuntaTerm.one _, clause := phpTotalityClause (n' + 1) i } :
                  SAAxiomTerm ((n' + 2) * (n' + 1))).coeff : Int) *
                if (JuntaTerm.one ((n' + 2) * (n' + 1))).evalBool a then 1 else 0) *
                (intSum (phpTotalityClause (n' + 1) i) (fun l => boolInt (l.eval a)) - 1) =
                intSum (List.finRange (n' + 1)) (fun j => boolInt (a (phpVar (n' + 1) i j))) - 1 := by
            intro i
            simp only [JuntaTerm.evalBool, JuntaTerm.one, List.all_nil, ↓reduceIte,
              Nat.cast_one, Int.mul_one, Int.one_mul, phpTotalityClause, intSum_map]
            congr 1
            refine intSum_congr fun j _ => by simp [Lit.eval]
          rw [intSum_congr fun i _ => hstep i, intSum_sub, intSum_const, List.length_finRange,
            Int.mul_one]
        rw [hholes, htots, intSum_comm]
        push_cast
        ring
      let π : SAProof (phpCNF (n' + 1)) :=
        { denom := 1
          denom_pos := Nat.zero_lt_one
          axiomTerms := holeTerms ++ totTerms
          juntaTerms := []
          clauses_valid := hvalid
          refutes := (MLPoly.equivBool_eq_true_iff _ _).mpr hrefutes }
      have hax_prop : ∀ t ∈ π.axiomTerms,
          t.coeff = 1 ∧ t.junta.lits.length ≤ n' ∧ t.clause.length ≤ n' + 2 := by
        intro t ht
        rcases List.mem_append.mp ht with hh | htot
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hh
          obtain ⟨_, hco, hjl, hcl⟩ := (phpHoleAtMostOneAx_props n' j n' (le_refl n')).1 t hj
          exact ⟨hco, hjl, by omega⟩
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
          exact ⟨rfl, by simp [JuntaTerm.one], by simp [phpTotalityClause]⟩
      have hjdeg_le : ∀ J : JuntaTerm ((n' + 2) * (n' + 1)), J.deg ≤ J.lits.length := by
        intro J
        dsimp only [JuntaTerm.deg]
        induction J.lits with
        | nil => simp [dedupLits]
        | cons l ls ih =>
            dsimp only [dedupLits]
            split_ifs <;> simp <;> omega
      have hdeg_le : π.degree ≤ n' + 1 := by
        dsimp only [SAProof.degree, π]
        rw [saCombDegree_le_iff]
        refine ⟨fun t ht => ?_, fun _ hh => nomatch hh⟩
        have hp := hax_prop t ht
        have hd1 : t.junta.deg ≤ n' := le_trans (hjdeg_le t.junta) hp.2.1
        have hd2 : clauseAxDeg t.clause ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
        omega
      have hdeg_ge := php_sherali_adams_degree_lower_bound (n' + 1) π
      have htc : π.termCount ≤ 2 * (n' + 2) ^ 3 := by
        dsimp only [SAProof.termCount, π]
        rw [List.length_nil, Nat.add_zero, List.length_append]
        have h1 : holeTerms.length ≤ (n' + 1) * (n' + 1) ^ 2 := by
          dsimp only [holeTerms]
          rw [List.length_flatMap]
          have hper : ∀ j ∈ List.finRange (n' + 1),
              (phpHoleAtMostOneAx n' j n' (le_refl n')).length ≤ (n' + 1) ^ 2 := fun j _ =>
            (phpHoleAtMostOneAx_props n' j n' (le_refl n')).2.1
          have hmap : ∀ (xs : List (Fin (n' + 1))) (g : Fin (n' + 1) → Nat) (B : Nat),
              (∀ x ∈ xs, g x ≤ B) → (xs.map g).sum ≤ xs.length * B := by
            intro xs g B hg
            induction xs with
            | nil => simp
            | cons x xs ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                have := hg x List.mem_cons_self
                have := ih fun y hy => hg y (List.mem_cons_of_mem _ hy)
                omega
          simpa [List.length_finRange] using hmap (List.finRange (n' + 1)) _ ((n' + 1) ^ 2) hper
        have h2 : totTerms.length = n' + 2 := by simp [totTerms]
        nlinarith
      have hsz : π.size ≤ 64 * (n' + 2) ^ 4 := by
        dsimp only [SAProof.size]
        have hden : Nat.log2 π.denom + 1 = 1 := rfl
        have hju : π.juntaTerms.foldl
            (fun s h => s + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) 0 = 0 := rfl
        have hax : π.axiomTerms.foldl
            (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) 0 ≤
            π.axiomTerms.length * (2 * (n' + 2) + 2) := by
          refine foldl_ax_size_bound π.axiomTerms (2 * (n' + 2) + 2) fun t ht => ?_
          obtain ⟨hco, hjl, hcl⟩ := hax_prop t ht
          rw [hco]
          have hlog : Nat.log2 1 = 0 := rfl
          omega
        have hax_len : π.axiomTerms.length ≤ 2 * (n' + 2) ^ 3 := by
          simpa [SAProof.termCount, π] using htc
        have hax_mul : π.axiomTerms.length * (2 * (n' + 2) + 2) ≤
            (2 * (n' + 2) ^ 3) * (2 * (n' + 2) + 2) :=
          Nat.mul_le_mul_right _ hax_len
        have hax_bound : (2 * (n' + 2) ^ 3) * (2 * (n' + 2) + 2) ≤ 60 * (n' + 2) ^ 4 := by
          nlinarith
        rw [hden, hju]
        have hpow_ge : 1 ≤ (n' + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
        omega
      exact ⟨π, Nat.le_antisymm hdeg_le hdeg_ge, rfl, htc, hsz⟩

/-- **Strict Exponential Separation `TreeSA ⊊_p SA` on `phpCNF n` (`treesa_strictly_weaker_than_sa`):**
for every `n : Nat`, static `SA` refutes `phpCNF n` at degree `n` and polynomial size `≤ 64 * (n + 1)^4`,
whereas every `TreeSAProof (phpCNF n)` requires at least `2 ^ (n - 1)` leaves and total size. -/
theorem treesa_strictly_weaker_than_sa (n : Nat) :
    (∃ π : SAProof (phpCNF n),
      π.degree = n ∧ π.denom = 1 ∧ π.termCount ≤ 2 * (n + 1) ^ 3 ∧
      π.size ≤ 64 * (n + 1) ^ 4) ∧
    (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) ∧
    (∀ π : SAProof (phpCNF n), n ≤ π.degree) :=
  ⟨php_sa_poly_size n, php_tree_sa_exp_lower_bound n, php_sherali_adams_degree_lower_bound n⟩

/-- **Polynomial Simulation Chain `DAGRes ≤_p SA ≤_p SoS` (`dagRes_le_p_sa_le_p_sos`):**
1. Every `DAGResProof cnf` compiles to an explicit `SAProof cnf` (`dagResToSA π`) of `denom = 1`,
   `degree ≤ π.width + 1`, `termCount ≤ (4 * n + 3) * π.size`, and `O(n · S^2)` bit-size.
2. Every `SAProof cnf` embeds into `SoSProof cnf` (`saToSoS π`) with `degree ≤ 2 * π.degree` and
   `monomialSize, termCount ≤ 2 ^ π.degree * π.termCount` (polynomial at bounded degree, and avoiding
   `2 ^ degree` blowup under sparse negative-literal counts in compiled `sosVerifier` certificates).
3. Unconditional `2 ^ Ω(√N)` exponential lower bound for `DAGRes` on `gridTseitinCNF m hm`
   (`gridTseitin_dag_resolution_lower_bound`). -/
theorem dagRes_le_p_sa_le_p_sos :
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
      (dagResToSA π).denom = 1 ∧
      (dagResToSA π).degree ≤ π.width + 1 ∧
      (dagResToSA π).termCount ≤ (4 * n + 3) * π.size ∧
      (dagResToSA π).size ≤
        1 + (4 * n + 3) * π.size * (2 * π.size + 2 * n + maxRawClauseLen cnf + 3)) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : SAProof cnf),
      (saToSoS π).degree ≤ 2 * π.degree ∧
      (saToSoS π).monomialSize ≤ 2 ^ π.degree * π.termCount ∧
      (saToSoS π).termCount ≤ 2 ^ π.degree * π.termCount) ∧
    (∀ (m : Nat) (hm : 2 ≤ m) (π : DAGResProof (gridTseitinCNF m hm)),
      2 ^ (m ^ 2 / 4096) ≤ π.size) :=
  ⟨fun π => sa_simulates_dagRes_size_and_width π,
   fun π =>
     let h := sa_embeds_into_sos π
     ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩,
   fun m hm π => gridTseitin_dag_resolution_lower_bound m hm π⟩

/-! ## Section 3: Synthesis of Trade-offs, Expander Bounds, Verifiers, Bit-Complexity & `TreeRef` -/

/-- **Atserias–Hakoniemi (*SICOMP* 2021) Trade-offs & Expander `2^Ω(n)` Lower Bounds Summary:**
1. General `SoS` size–degree trade-off (`sos_degree_to_monomial_size_lb_quad`).
2. General `SA` size–degree trade-off (`sa_degree_to_saSize_lb`).
3. Unconditional `Ω(n)` degree and `2^Ω(n)` `SoS` monomial-size and `SA` size lower bounds on
   explicit expander-parity systems (`explicitExpander_sos_degree_lb`,
   `expander_sos_exp_monomial_size_lb`, `expander_sa_exp_size_lb`). -/
theorem ah_tradeoffs_and_expander_bounds :
    (∀ {n D : Nat} {cnf : CNF n}, 0 < n → 4 ≤ D →
      SoSPseudoExpectation D cnf → ∀ π : SoSProof cnf,
        2 ^ (((D - 2) / 4) ^ 2 / (2 * (n + D))) ≤ π.monomialSize) ∧
    (∀ {n d k : Nat} {cnf : CNF n}, 0 < n →
      SAPseudoExpectation d cnf → k + 1 ≤ d → ∀ π : SAProof cnf,
        2 ^ ((d - k - 1) / ((2 * n + k) / (k + 1))) ≤ π.size) ∧
    (∀ (n : Nat) (_hn : 2416 ≤ n) (b : Fin (2 * n) → Bool)
      (π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b)),
        n / 604 - 18 < π.degree ∨ n < 12080) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) :=
  ⟨fun hn hD E π => sos_degree_to_monomial_size_lb_quad hn hD E π,
   fun hn E hk π => sa_degree_to_saSize_lb hn E hk π,
   explicitExpander_sos_degree_lb,
   expander_sos_exp_monomial_size_lb,
   expander_sa_exp_size_lb⟩

/-- **Clocked `BinaryMachine` Verifiers, O'Donnell (*ITCS 2017*) Bit-Complexity, & `TR20-064`
`TreeRef` Obstruction Summary:**
1. Soundness and polynomial completeness of clocked `saVerifier` and `sosVerifier`.
2. O'Donnell (*ITCS 2017*) degree-`2` `RealSoSRefutation` existence vs. doubly-exponential
   `2^{2^Ω(n)}` coefficients (`ε ≤ 1/2`) and exponential `2^Ω(n)` canonical bit-complexity.
3. `ECCC TR20-064` Rev #1 `TreeRef` low-degree collapse (`treeRef_low_degree_sa_obstruction`),
   showing why general `SA` and `SoS` automatability remain open. -/
theorem verifiers_odonnell_and_treeref_obstruction :
    ((∀ {n : Nat} {cnf : CNF n} {pf : BWord},
      saVerifier.accepts (encodeFormula cnf.toFormula) pf = true →
      ∃ π : SAProof cnf, π.termCount ≤ pf.length) ∧
     (∀ {n D : Nat} (cnf : CNF n) (π : SAProof cnf), π.degree ≤ D →
      ∃ pf : BWord,
        pf.length ≤ 32768 * (D + 1) ^ 2 * 2 ^ D * (π.size + (encodeCNFW cnf).length + n + 2) ^ 3 ∧
        saVerifier.accepts (encodeFormula cnf.toFormula) pf = true)) ∧
    ((∀ {n : Nat} {cnf : CNF n} {pf : BWord},
      sosVerifier.accepts (encodeFormula cnf.toFormula) pf = true →
      ∃ π : SoSProof cnf, π.monomialSize ≤ pf.length ∧ π.termCount ≤ pf.length) ∧
     (∀ {n R : Nat} (cnf : CNF n) (π : SoSProof cnf), sosCoeffBitBound π ≤ R →
      ∃ pf : BWord,
        pf.length ≤ 2048 * (π.termCount + π.sqTerms.length + π.axTerms.length + 1) *
          ((n + 1) ^ 2 + R + (encodeCNFW cnf).length + 4) ∧
        sosVerifier.accepts (encodeFormula cnf.toFormula) pf = true)) ∧
    ((∀ n : Nat, ∃ P : RealSoSRefutation n,
      P.certConst = -1 ∧ P.degree ≤ 2 ∧ P.sqBall = [] ∧ P.sqBoth = []) ∧
     (∀ (n : Nat) (P : RealSoSRefutation n) {ε : ℚ},
      ε ≤ 1 / 2 → P.certConst ≤ -(1 - ε) →
      ((2 ^ (2 ^ n - 1) : Nat) : ℚ) ≤ polyL1Norm (sumSq P.sqTarget + sumSq P.sqBoth) ∧
      ((2 ^ (2 ^ n - 1) : Nat) : ℚ) ≤ ((P.sqTarget ++ P.sqBoth).map (fun s => polyL1Norm s ^ 2)).sum ∧
      (1 ≤ n → ((2 ^ (2 ^ (n - 1) - 1) : Nat) : ℚ) ≤ ((P.sqTarget ++ P.sqBoth).map polyL1Norm).sum)) ∧
     (∀ {n : Nat}, 1 ≤ n → ∀ (P : RealSoSRefutation n) {ε : ℚ},
      ε ≤ 1 / 2 → P.certConst ≤ -(1 - ε) →
      ∀ (enc : List (List (BinaryRatTerm n))),
        enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth →
        2 ^ (n - 1) ≤ 2 * binaryPolyListBitLen enc + 1)) ∧
    (∃ C_sz C_ver : Nat,
      ∀ {n : Nat} (F : CNF n) (s : Nat), max s 1 < 2 ^ n →
        ∃ π : SAProof (treeRefCNF F s),
          π.degree ≤ Nat.log2 (max s 1) + 6 ∧
          π.degree ≤ 6 ∧
          π.size ≤ C_sz * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 ∧
          (∃ pfSA : BWord,
            pfSA.length ≤ C_ver *
              ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 +
                (encodeCNFW (treeRefCNF F s)).length +
                treeRefLiftedVars n F.length (max s 1) + 2) ^ 3 ∧
            saVerifier.accepts (encodeFormula (treeRefCNF F s).toFormula) pfSA = true) ∧
          (∃ pfSoS : BWord,
            pfSoS.length ≤ C_ver *
              ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 +
                (encodeCNFW (treeRefCNF F s)).length +
                treeRefLiftedVars n F.length (max s 1) + 2) ^ 3 ∧
            sosVerifier.accepts (encodeFormula (treeRefCNF F s).toFormula) pfSoS = true)) :=
  ⟨⟨fun h => saVerifier_accepts_cnf_sound h, fun cnf π hD => saVerifier_complete_cnf cnf π hD⟩,
   ⟨fun h => sosVerifier_accepts_cnf_sound h, fun cnf π hR => sosVerifier_complete_cnf cnf π hR⟩,
   ⟨odonnell_has_deg2_sos_proof,
    fun n P {_} hε hcert => odonnell_sos_doubly_exp_coeff_lb n P hε hcert,
    fun {_} hn P {_} hε hcert enc henc =>
      odonnell_sos_exponential_bit_complexity hn P hε hcert enc henc⟩,
   treeRef_low_degree_sa_obstruction⟩

/-! ## Section 4: Grand Semi-Algebraic Size–Degree–Bit-Complexity Atlas -/

/-- **Grand Semi-Algebraic Size–Degree–Bit-Complexity Atlas
(`sos_sherali_adams_tradeoff_and_bit_complexity_atlas`):**
Master theorem uniting all semi-algebraic, polyhedral, and word-verifier results across our 8
new/supporting modules (`SumOfSquaresCoreAndDuality`, `AtseriasHakoniemiSizeDegree`,
`ExpanderSoSLowerBounds`, `BinaryRatPolyWordCore`, `SAAndSoSWordVerifiers`, `SoSWordVerifier`,
`ODonnellSoSBitComplexity`, `SoSAndSheraliAdamsAtlas`) together with `SheraliAdamsCore`,
`SheraliAdamsPHPLowerBound`, and `DAGResolutionWidthSize`:
1. **Degree-`2` `O(n^3)` Linear-Axiom `SoS` `PHP` vs. Degree-`n` CNF `SA` (`cslib-frontier #9425`):**
   `linearPhp_deg2_sos_refutation` refutes linear-axiom `PHP_n^{n+1}` at degree `≤ 2` and
   `≤ 8 * (n + 1)^3` terms (with `LinearPHPSoSRefutation.sound`), while `php_sherali_adams_exact_degree`
   proves CNF `SAProof (phpCNF n)` requires degree `≥ n`.
2. **Simulations & Separations (`DAGRes ≤_p SA ≤_p SoS`, `TreeSA ⊊_p SA`):**
   `treesa_strictly_weaker_than_sa` separates `TreeSA` (`≥ 2 ^ (n - 1)` size on `phpCNF n`) from static
   `SA` (`≤ 64 * (n + 1)^4` size), while `dagRes_le_p_sa_le_p_sos` gives `DAGRes ≤_p SA ≤_p SoS`
   and the `2 ^ Ω(√N)` `gridTseitin` `DAGRes` lower bound.
3. **Atserias–Hakoniemi (*SICOMP* 2021) Trade-offs & Expander `2^Ω(n)` Lower Bounds:**
   `ah_tradeoffs_and_expander_bounds` gives the general size–degree trade-offs and unconditional
   `2^Ω(n)` `SA`/`SoS` lower bounds on `explicitExpanderMat`.
4. **Clocked Binary Verifiers (`saVerifier`, `sosVerifier`), O'Donnell (*ITCS 2017*) Bit-Complexity,
   & `ECCC TR20-064` `TreeRef` Obstruction:**
   `verifiers_odonnell_and_treeref_obstruction` unites clocked verifier soundness/completeness,
   the `2^{2^Ω(n)}` coefficient and `2^Ω(n)` bit-length barrier for degree-`2` `SoS`, and the
   constant-degree (`≤ 6 ≤ Nat.log2 (max s 1) + 6`) `TreeRef` collapse (leaving general `SA` and
   `SoS` automatability openly documented). -/
theorem sos_sherali_adams_tradeoff_and_bit_complexity_atlas :
    (∀ n : Nat,
      (∃ π : LinearPHPSoSRefutation n,
        π.degree ≤ 2 ∧ π.termCount ≤ 8 * (n + 1) ^ 3 ∧ (phpCNF n).Unsatisfiable) ∧
      (∀ π : SAProof (phpCNF n), n ≤ π.degree) ∧
      (∃ π : SAProof (phpCNF n),
        π.degree = n ∧ π.denom = 1 ∧ π.termCount ≤ 2 * (n + 1) ^ 3 ∧
        π.size ≤ 64 * (n + 1) ^ 4) ∧
      (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size)) ∧
    ((∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
      (dagResToSA π).denom = 1 ∧
      (dagResToSA π).degree ≤ π.width + 1 ∧
      (dagResToSA π).termCount ≤ (4 * n + 3) * π.size ∧
      (dagResToSA π).size ≤
        1 + (4 * n + 3) * π.size * (2 * π.size + 2 * n + maxRawClauseLen cnf + 3)) ∧
     (∀ {n : Nat} {cnf : CNF n} (π : SAProof cnf),
      (saToSoS π).degree ≤ 2 * π.degree ∧
      (saToSoS π).monomialSize ≤ 2 ^ π.degree * π.termCount ∧
      (saToSoS π).termCount ≤ 2 ^ π.degree * π.termCount) ∧
     (∀ (m : Nat) (hm : 2 ≤ m) (π : DAGResProof (gridTseitinCNF m hm)),
      2 ^ (m ^ 2 / 4096) ≤ π.size)) ∧
    ((∀ {n D : Nat} {cnf : CNF n}, 0 < n → 4 ≤ D →
      SoSPseudoExpectation D cnf → ∀ π : SoSProof cnf,
        2 ^ (((D - 2) / 4) ^ 2 / (2 * (n + D))) ≤ π.monomialSize) ∧
     (∀ {n d k : Nat} {cnf : CNF n}, 0 < n →
      SAPseudoExpectation d cnf → k + 1 ≤ d → ∀ π : SAProof cnf,
        2 ^ ((d - k - 1) / ((2 * n + k) / (k + 1))) ≤ π.size) ∧
     (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      (∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size))) ∧
    (((∀ {n : Nat} {cnf : CNF n} {pf : BWord},
      saVerifier.accepts (encodeFormula cnf.toFormula) pf = true →
      ∃ π : SAProof cnf, π.termCount ≤ pf.length) ∧
      (∀ {n : Nat} {cnf : CNF n} {pf : BWord},
      sosVerifier.accepts (encodeFormula cnf.toFormula) pf = true →
      ∃ π : SoSProof cnf, π.monomialSize ≤ pf.length ∧ π.termCount ≤ pf.length)) ∧
     ((∀ n : Nat, ∃ P : RealSoSRefutation n,
      P.certConst = -1 ∧ P.degree ≤ 2 ∧ P.sqBall = [] ∧ P.sqBoth = []) ∧
      (∀ {n : Nat}, 1 ≤ n → ∀ (P : RealSoSRefutation n) {ε : ℚ},
      ε ≤ 1 / 2 → P.certConst ≤ -(1 - ε) →
      ∀ (enc : List (List (BinaryRatTerm n))),
        enc.map decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth →
        2 ^ (n - 1) ≤ 2 * binaryPolyListBitLen enc + 1)) ∧
     (∃ C_sz C_ver : Nat,
      ∀ {n : Nat} (F : CNF n) (s : Nat), max s 1 < 2 ^ n →
        ∃ π : SAProof (treeRefCNF F s),
          π.degree ≤ Nat.log2 (max s 1) + 6 ∧
          π.degree ≤ 6 ∧
          π.size ≤ C_sz * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 ∧
          (∃ pfSA : BWord,
            pfSA.length ≤ C_ver *
              ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 +
                (encodeCNFW (treeRefCNF F s)).length +
                treeRefLiftedVars n F.length (max s 1) + 2) ^ 3 ∧
            saVerifier.accepts (encodeFormula (treeRefCNF F s).toFormula) pfSA = true) ∧
          (∃ pfSoS : BWord,
            pfSoS.length ≤ C_ver *
              ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 +
                (encodeCNFW (treeRefCNF F s)).length +
                treeRefLiftedVars n F.length (max s 1) + 2) ^ 3 ∧
            sosVerifier.accepts (encodeFormula (treeRefCNF F s).toFormula) pfSoS = true))) := by
  refine ⟨fun n => ?_, dagRes_le_p_sa_le_p_sos, ?_, ?_⟩
  · obtain ⟨π_lin, hdeg_lin, htc_lin⟩ := linearPhp_deg2_sos_refutation n
    obtain ⟨hsa, htree, hlb⟩ := treesa_strictly_weaker_than_sa n
    exact ⟨⟨π_lin, hdeg_lin, htc_lin, π_lin.sound.2⟩, hlb, hsa, htree⟩
  · obtain ⟨hsos, hsa, _, hexp_sos, hexp_sa⟩ := ah_tradeoffs_and_expander_bounds
    obtain ⟨C₁, hC₁, hsos_lb⟩ := hexp_sos
    obtain ⟨C₂, hC₂, hsa_lb⟩ := hexp_sa
    refine ⟨hsos, hsa, max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun n hn b hunsat => ?_⟩
    have hn1 : C₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : C₂ ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨huns, h1⟩ := hsos_lb n hn1 b hunsat
    obtain ⟨_, h2⟩ := hsa_lb n hn2 b hunsat
    refine ⟨huns, fun π => ?_, fun π => ?_⟩
    · have hdiv : n / max C₁ C₂ ≤ n / C₁ := Nat.div_le_div_left (le_max_left C₁ C₂) hC₁
      have hpow : 2 ^ (n / max C₁ C₂) ≤ 2 ^ (n / C₁) :=
        Nat.pow_le_pow_right (by omega : 1 ≤ 2) hdiv
      exact ⟨le_trans hpow (h1 π).1, le_trans hpow (h1 π).2⟩
    · have hdiv : n / max C₁ C₂ ≤ n / C₂ := Nat.div_le_div_left (le_max_right C₁ C₂) hC₂
      have hpow : 2 ^ (n / max C₁ C₂) ≤ 2 ^ (n / C₂) :=
        Nat.pow_le_pow_right (by omega : 1 ≤ 2) hdiv
      exact ⟨le_trans hpow (h2 π).1, le_trans hpow (h2 π).2⟩
  · obtain ⟨⟨hsa_s, _⟩, ⟨hsos_s, _⟩, ⟨hod_deg2, _, hod_bit⟩, htr⟩ :=
      verifiers_odonnell_and_treeref_obstruction
    exact ⟨⟨hsa_s, hsos_s⟩, ⟨hod_deg2, fun {n} hn P {ε} hε hcert enc henc =>
      hod_bit hn P hε hcert enc henc⟩, htr⟩

end PNP.SoSAndSheraliAdamsAtlas

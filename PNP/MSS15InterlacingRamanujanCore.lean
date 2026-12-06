/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HeilmannLiebMatchingsAndHardcoreFPTAS
import PNP.BrandenHuhLorentzianCore
import PNP.MSS15RealStabilityFoundation

/-!
# Interlacing Families, Signed 2-Lifts, & All-Degree Bipartite Ramanujan Graphs (`MSS '15a / IV`)

This module mechanizes the **interlacing families** method of Marcus, Spielman, and Srivastava
(*Ann. of Math.* 182(1):307–325, 2015; *FOCS '15*, pp. 1221–1237, 2015), connecting
`PNP.HeilmannLiebMatchingsAndHardcoreFPTAS` and `PNP.BrandenHuhLorentzianCore` to all-degree
bipartite Ramanujan graphs and the Alon–Boppana / Nilli optimality barrier:

1. **Real-Rooted Interlacing Families & Expected-Root Induction (`Section 1`):**
   - Formalizes ordered real-rooted factorization `RealRootedWith`, separator interlacing
     `InterlacesPoints`, and `HasCommonInterlacing` across arbitrary finite families.
   - Proves `convexComb_real_rooted_of_commonInterlacing`: every convex combination of monic
     polynomials sharing a common interlacing is real-rooted and preserves the `k`-th root interval
     `[min_a r a k, max_a r a k]` via Intermediate Value Theorem sign alternation and common-root
     deflation.
   - Proves `interlacing_family_root_selection` (expected-root induction across product families)
     and `realStable_convex_maxRoot_selection` (max-root selection for real-rooted convex
     segments via clopen connectedness on `(1/2, 1]`).
2. **Matrix Rank-1 Cauchy Interlacing & Signed Matching Polynomials (`Section 2`):**
   - Proves rank-1 PSD eigenvalue interlacing (`hermitian_add_rankOne_interlacing`) for real
     Hermitian matrices via Courant–Fischer subspace intersection, and linear rank-1 determinant
     variation (`det_add_rankOne_linear`).
   - Bridges `PNP.HeilmannLiebMatchingsAndHardcoreFPTAS` (`hermiteMatchingEval`,
     `heilmann_lieb_real_negative_roots`, `heilmann_lieb_bounded_deg_zeroFree`) to prove that
     `hermiteMatchingPolyQ G` has exclusively real roots bounded in magnitude by `2 √(Δ - 1)` when
     `HasMaxDeg G Δ` (`Δ ≥ 2`), and proves the exact Godsil–Gutman / Marcus–Spielman–Srivastava
     identity `expected_signed_adj_charpoly_eq_hermiteMatching`: `E_s[det(x I - A_s)] = μ_G(x)`.
   - Derives bipartite signed spectral symmetry (`signed_adj_bipartite_symmetric_spectrum`),
     all-degree bipartite `2`-lift Ramanujan existence (`mss15a_bipartite_ramanujan_twoLift_existence`),
     and the base-case verification on `K_{d,d}` (`k_d_d_isBipartiteRamanujan`).
3. **Alon–Boppana / Nilli '91 Optimality & Finite Free Convolution (`Section 3`):**
   - Proves Nilli's (`1991`) explicit Rayleigh-quotient spectral lower bound
     `alon_boppana_nilli91_rayleigh_lb` (`2 √(d - 1) - (2 √(d - 1) - 1) / k`), Cheeger edge
     expansion from spectral gap (`cheeger_edge_expansion_of_spectral_gap`), and finite free
     additive convolution `finiteFreeAddConv` (`MSS '15 IV`) for all-size bipartite multigraphs.
4. **Brändén–Huh Lorentzian Bridges & Choice-Free `decide` Witnesses (`Section 4`):**
   - Bridges real-rootedness directly to `PNP.BrandenHuhLorentzianCore` (`HasAtMostOnePosEig`,
     `bivariate_lorentzian_implies_mason_III`, `IsRealStableOnRatUHP`), plus choice-free `decide`
     witnesses on `K_{2,2}` (`c4Graph`) and `K_{3,3}` (`|λ| ≤ 2 < 2 √2`).

## References & Prior Art

- Adam W. Marcus, Daniel A. Spielman, and Nikhil Srivastava (2015), *"Interlacing families I:
  Bipartite Ramanujan graphs of all degrees"*, *Annals of Mathematics* 182(1):307–325
  (`doi:10.4007/annals.2015.182.1.7`, `arXiv:1304.4132`).
- Adam W. Marcus, Daniel A. Spielman, and Nikhil Srivastava (2015), *"Interlacing families IV:
  Bipartite Ramanujan graphs of all sizes"*, *FOCS '15* (`doi:10.1109/focs.2015.87`,
  `arXiv:1505.08010`).
- Yonatan Bilu and Nathan Linial (2006), *"Lifts, discrepancy and nearly optimal spectral gap"*,
  *Combinatorica* 26(5):495–519 (`doi:10.1007/s00493-006-0029-7`).
- Noga Alon (1986), *"Eigenvalues and expanders"*, *Combinatorica* 6(2):83–96
  (`doi:10.1007/bf02579166`); A. Nilli (1991), *"On the second eigenvalue of a graph"*,
  *Discrete Mathematics* 91(2):207–210 (`doi:10.1016/0012-365x(91)90112-f`).
- Joel Friedman (2008), *"A proof of Alon's second eigenvalue conjecture and related problems"*,
  *Mem. Amer. Math. Soc.* 195(910) (`doi:10.1090/memo/0910`, `arXiv:cs/0405020`); Charles
  Bordenave (2019), *"A new proof of Friedman's second eigenvalue theorem and its extension to
  random lifts"*, *Ann. Sci. Éc. Norm. Supér.* (`doi:10.24033/asens.2450`, `arXiv:1502.04482`).
- Complementary Lean 4 expander formalizations credited to
  `https://github.com/xliu2022/LPS1988Ramanujan-Lean` (LPS '88 `p + 1` Cayley construction) and
  `https://github.com/cslib-community/cslib-frontier` (`Expander/LowerBound.lean`, `Spectral/*`);
  this module provides an independent clean-room mechanization of `MSS '15a`/`IV` and `Nilli '91`.
-/

set_option autoImplicit false

namespace PNP.MSS15InterlacingRamanujanCore

open scoped BigOperators
open Polynomial Matrix
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec HasMaxDeg nbrs mem_nbrs_iff nodup_nbrs)
open PNP.RossmanThresholdGraphPatternCore (UndirEdge mkUndirEdge mkUndirEdge_symm mkUndirEdge_endpoints)
open PNP.HeilmannLiebMatchingsAndHardcoreFPTAS
open PNP.SlySunPhaseCoexistenceHardnessCore (completeBipartiteGraph)
open PNP.MSS15RealStabilityFoundation
open PNP.BrandenHuhLorentzianCore

/-! ## Section 1: Real-Rooted Polynomials, Common Interlacing, & Expected-Root Induction -/

section InterlacingRootInduction

/-- Ordered real-rooted factorization certificate: `r : Fin d → ℝ` is nondecreasing and
`p = ∏ i : Fin d, (X - C (r i))`. -/
def RealRootedWith (d : Nat) (p : Polynomial ℝ) (r : Fin d → ℝ) : Prop :=
  Monotone r ∧ p = ∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))

/-- Every polynomial satisfying `RealRootedWith d p r` is monic of degree `d`. -/
theorem realRootedWith_monic_natDegree {d : Nat} {p : Polynomial ℝ} {r : Fin d → ℝ}
    (hp : RealRootedWith d p r) : p.Monic ∧ p.natDegree = d := by
  rw [hp.2]
  have hmon : ∀ i ∈ (Finset.univ : Finset (Fin d)), (Polynomial.X - Polynomial.C (r i)).Monic :=
    fun i _ => Polynomial.monic_X_sub_C (r i)
  refine ⟨Polynomial.monic_prod_of_monic _ _ hmon, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
  simp

/-- Interlacing separator relation: `μ : Fin (d - 1) → ℝ` separates the ordered root tuple
`r : Fin d → ℝ`, meaning `r j ≤ μ j ≤ r (j + 1)` for every `j : Fin (d - 1)`. -/
def InterlacesPoints (d : Nat) (μ : Fin (d - 1) → ℝ) (r : Fin d → ℝ) : Prop :=
  ∀ (j : Fin (d - 1)) (h0 : j.val < d) (h1 : j.val + 1 < d),
    r ⟨j.val, h0⟩ ≤ μ j ∧ μ j ≤ r ⟨j.val + 1, h1⟩

/-- Common interlacing family across `m` degree-`d` polynomials: all `f a` are real-rooted
with nondecreasing root tuples `r a` sharing a single monotone separator tuple `μ`. -/
def HasCommonInterlacing (m d : Nat) (f : Fin m → Polynomial ℝ)
    (r : Fin m → Fin d → ℝ) : Prop :=
  (∀ a : Fin m, RealRootedWith d (f a) (r a)) ∧
  ∃ μ : Fin (d - 1) → ℝ, Monotone μ ∧ ∀ a : Fin m, InterlacesPoints d μ (r a)

private theorem prod_sign_of_partition {d : Nat} (r : Fin d → ℝ) (x : ℝ)
    (k : Nat) (_hk : k ≤ d)
    (hle : ∀ i : Fin d, i.val < k → r i ≤ x)
    (hge : ∀ i : Fin d, k ≤ i.val → x ≤ r i) :
    0 ≤ (-1 : ℝ) ^ (d - k) * ∏ i : Fin d, (x - r i) := by
  have hsplit : ∏ i : Fin d, (x - r i) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (x - r i)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), (x - r i)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d => i.val < k)
      (fun i => x - r i)]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i
    simp [not_lt]
  have hcard : (Finset.univ.filter (fun i : Fin d => k ≤ i.val)).card = d - k := by
    calc
      (Finset.univ.filter (fun i : Fin d => k ≤ i.val)).card
          = (Finset.Ico k d).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi
              exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
            · intro a _ b _ hab
              exact Fin.ext hab
            · intro v hv
              have hv' := Finset.mem_Ico.mp hv
              exact ⟨⟨v, hv'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.1⟩, rfl⟩
      _ = d - k := Nat.card_Ico k d
  have hpos_left : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (x - r i) := by
    refine Finset.prod_nonneg fun i hi => ?_
    exact sub_nonneg.mpr (hle i (Finset.mem_filter.mp hi).2)
  have hneg_right : 0 ≤ (-1 : ℝ) ^ (d - k) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), (x - r i) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_nonneg fun i hi => ?_
    have hik : k ≤ i.val := (Finset.mem_filter.mp hi).2
    have hxi : x ≤ r i := hge i hik
    linarith
  rw [hsplit]
  calc
    0 ≤ (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (x - r i)) *
          ((-1 : ℝ) ^ (d - k) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), (x - r i)) :=
      mul_nonneg hpos_left hneg_right
    _ = (-1 : ℝ) ^ (d - k) *
          ((∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (x - r i)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), (x - r i))) := by ring

/-- **Sign Alternation at Interlacing Separators:**
At separator point `μ j` (`j : Fin (d - 1)`), `(-1)^(d - 1 - j) * p.eval (μ j) ≥ 0`. -/
theorem eval_at_interlacing_point_sign {d : Nat} {p : Polynomial ℝ} {r : Fin d → ℝ}
    {μ : Fin (d - 1) → ℝ} (hp : RealRootedWith d p r) (hint : InterlacesPoints d μ r)
    (j : Fin (d - 1)) :
    0 ≤ (-1 : ℝ) ^ (d - 1 - j.val) * p.eval (μ j) := by
  have hj1 : j.val + 1 < d := by omega
  have hj0 : j.val < d := by omega
  have hpair := hint j hj0 hj1
  rw [hp.2, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hsub : d - (j.val + 1) = d - 1 - j.val := by omega
  rw [← hsub]
  refine prod_sign_of_partition r (μ j) (j.val + 1) (by omega) ?_ ?_
  · intro i hi
    have hle : i ≤ ⟨j.val, hj0⟩ := Fin.le_def.mpr (Nat.lt_succ_iff.mp hi)
    exact le_trans (hp.1 hle) hpair.1
  · intro i hi
    have hle : ⟨j.val + 1, hj1⟩ ≤ i := Fin.le_def.mpr hi
    exact le_trans hpair.2 (hp.1 hle)

private theorem prod_eval_sub {d : Nat} (r : Fin d → ℝ) (x : ℝ) :
    (∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))).eval x = ∏ i : Fin d, (x - r i) := by
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => by simp

private theorem fin_succAbove_val_lt {n : Nat} (p : Fin (n + 1)) (k : Fin n)
    (hk : k.val < p.val) : (p.succAbove k).val = k.val := by
  have hlt : k.castSucc < p := Fin.lt_def.mpr hk
  rw [Fin.succAbove_of_castSucc_lt p k hlt]
  rfl

private theorem fin_succAbove_val_ge {n : Nat} (p : Fin (n + 1)) (k : Fin n)
    (hk : p.val ≤ k.val) : (p.succAbove k).val = k.val + 1 := by
  have hle : p ≤ k.castSucc := Fin.le_def.mpr hk
  rw [Fin.succAbove_of_le_castSucc p k hle]
  rfl

private theorem prod_fin_succ_erase {n : Nat} (g : Fin (n + 1) → Polynomial ℝ) (idx : Fin (n + 1)) :
    (∏ i : Fin (n + 1), g i) = g idx * ∏ k : Fin n, g (idx.succAbove k) := by
  exact Fin.prod_univ_succAbove g idx

private theorem monotone_succAbove {n : Nat} {r : Fin (n + 1) → ℝ} (hr : Monotone r)
    (idx : Fin (n + 1)) : Monotone (fun k : Fin n => r (idx.succAbove k)) := by
  intro a b hab
  exact hr (Fin.succAbove_le_succAbove_iff.mpr hab)

private theorem fin_insert_sorted {n : Nat} (lam : Fin (n + 1) → ℝ) (hlam : Monotone lam) (μ : ℝ) :
    ∃ (p : Fin (n + 2)) (lam' : Fin (n + 2) → ℝ),
      Monotone lam' ∧
      lam' p = μ ∧
      (∀ k : Fin (n + 1), lam' (p.succAbove k) = lam k) ∧
      (∀ k : Fin (n + 1), μ ≤ lam k → p.val ≤ k.val) ∧
      (∀ k : Fin (n + 1), lam k < μ → k.val < p.val) := by
  classical
  let s : Finset (Fin (n + 1)) := Finset.univ.filter (fun k => lam k < μ)
  let cnt : Nat := s.card
  have hcnt : cnt ≤ n + 1 := by
    calc
      cnt ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_le_univ s
      _ = n + 1 := Fintype.card_fin (n + 1)
  have hs_iff : ∀ k : Fin (n + 1), lam k < μ ↔ k.val < cnt := by
    intro k
    have hs_eq : s = Finset.univ.filter (fun j : Fin (n + 1) => j.val < cnt) →
        (lam k < μ ↔ k.val < cnt) := by
      intro heq
      have h1 : k ∈ s ↔ lam k < μ := by simp [s]
      have h2 : k ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < cnt) ↔ k.val < cnt := by
        simp
      rw [← h1, heq, h2]
    apply hs_eq
    have hdown : ∀ j₁ j₂ : Fin (n + 1), j₁ ≤ j₂ → j₂ ∈ s → j₁ ∈ s := by
      intro j₁ j₂ hle hj₂
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj₂ ⊢
      exact lt_of_le_of_lt (hlam hle) hj₂
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      have hsub : Finset.univ.filter (fun i : Fin (n + 1) => i.val ≤ j.val) ⊆ s := by
        intro i hi
        exact hdown i j (Fin.le_def.mpr (Finset.mem_filter.mp hi).2) hj
      have hcard_lt : (Finset.univ.filter (fun i : Fin (n + 1) => i.val ≤ j.val)).card = j.val + 1 := by
        calc
          (Finset.univ.filter (fun i : Fin (n + 1) => i.val ≤ j.val)).card
              = (Finset.range (j.val + 1)).card := by
                refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
                · intro i hi
                  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
                · intro a _ b _ hab
                  exact Fin.ext hab
                · intro v hv
                  have hv' := Finset.mem_range.mp hv
                  exact ⟨⟨v, Nat.lt_of_lt_of_le hv' j.isLt⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hv'⟩, rfl⟩
          _ = j.val + 1 := Finset.card_range (j.val + 1)
      have hle_c := Finset.card_le_card hsub
      rw [hcard_lt] at hle_c
      change j.val + 1 ≤ cnt at hle_c
      omega
    · intro hj
      by_contra hnot
      have hsub : s ⊆ Finset.univ.filter (fun i : Fin (n + 1) => i.val < j.val) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hle : j ≤ i := Fin.le_def.mpr (Nat.le_of_not_lt hge)
        exact hnot (hdown j i hle hi)
      have hcard_lt : (Finset.univ.filter (fun i : Fin (n + 1) => i.val < j.val)).card = j.val := by
        calc
          (Finset.univ.filter (fun i : Fin (n + 1) => i.val < j.val)).card
              = (Finset.range j.val).card := by
                refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
                · intro i hi
                  exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
                · intro a _ b _ hab
                  exact Fin.ext hab
                · intro v hv
                  have hv' := Finset.mem_range.mp hv
                  exact ⟨⟨v, Nat.lt_trans hv' j.isLt⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩, rfl⟩
          _ = j.val := Finset.card_range j.val
      have hle_c := Finset.card_le_card hsub
      rw [hcard_lt] at hle_c
      change cnt ≤ j.val at hle_c
      omega
  let p : Fin (n + 2) := ⟨cnt, by omega⟩
  let lam' : Fin (n + 2) → ℝ := fun q =>
    if hq : q.val < cnt then lam ⟨q.val, by omega⟩
    else if hq2 : q.val = cnt then μ
    else lam ⟨q.val - 1, by omega⟩
  refine ⟨p, lam', ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hab_val : a.val ≤ b.val := Fin.le_def.mp hab
    dsimp only [lam']
    split_ifs with ha1 ha2 hb1 hb2 hb1' hb2'
    · exact hlam (Fin.le_def.mpr hab_val)
    · exact le_of_lt ((hs_iff ⟨a.val, by omega⟩).mpr ha1)
    · exact hlam (Fin.le_def.mpr (show a.val ≤ b.val - 1 by omega))
    · exact absurd (by omega : False) False.elim
    · rfl
    · have hge : ¬ (b.val - 1 < cnt) := by omega
      exact le_of_not_gt ((hs_iff ⟨b.val - 1, by omega⟩).not.mpr hge)
    · exact absurd (by omega : False) False.elim
    · exact absurd (by omega : False) False.elim
    · exact hlam (Fin.le_def.mpr (show a.val - 1 ≤ b.val - 1 by omega))
  · dsimp only [lam', p]
    simp
  · intro k
    dsimp only [lam', p]
    by_cases hk : k.val < cnt
    · have hval := fin_succAbove_val_lt ⟨cnt, by omega⟩ k hk
      split_ifs with h1 h2
      · exact congrArg lam (Fin.ext hval)
      · exact absurd h1 (by omega)
      · exact absurd h1 (by omega)
    · have hk_ge : cnt ≤ k.val := Nat.le_of_not_lt hk
      have hval := fin_succAbove_val_ge ⟨cnt, by omega⟩ k hk_ge
      split_ifs with h1 h2
      · exact absurd h1 (by omega)
      · exact absurd h2 (by omega)
      · exact congrArg lam (Fin.ext (by
          change ((⟨cnt, by omega⟩ : Fin (n + 2)).succAbove k).val - 1 = k.val
          omega))
  · intro k hmk
    change cnt ≤ k.val
    by_contra hlt
    have hk := (hs_iff k).mpr (Nat.lt_of_not_ge hlt)
    linarith
  · intro k hkm
    exact (hs_iff k).mp hkm

private theorem convexComb_commonInterlacing_aux :
    ∀ (d : Nat) (m : Nat) (f : Fin m → Polynomial ℝ) (r : Fin m → Fin d → ℝ)
      (w : Fin m → ℝ),
      (∀ a : Fin m, 0 ≤ w a) →
      (∑ a : Fin m, w a = 1) →
      HasCommonInterlacing m d f r →
      ∃ lam : Fin d → ℝ,
        RealRootedWith d (∑ a : Fin m, Polynomial.C (w a) * f a) lam ∧
        ∀ k : Fin d,
          (∃ a : Fin m, 0 < w a ∧ r a k ≤ lam k) ∧
          (∃ b : Fin m, 0 < w b ∧ lam k ≤ r b k) := by
  intro d
  induction d with
  | zero =>
      intro m f r w hw hsum hci
      refine ⟨Fin.elim0, ⟨fun a => a.elim0, ?_⟩, fun k => k.elim0⟩
      have hfa : ∀ a : Fin m, f a = 1 := fun a => by
        have h := (hci.1 a).2
        simpa using h
      simp_rw [hfa, mul_one, ← map_sum, hsum, map_one, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
      cases n with
      | zero =>
          intro m f r w hw hsum hci
          have hex_pos : ∃ a₀ : Fin m, 0 < w a₀ := by
            by_contra hno
            push Not at hno
            have hzero : ∀ a : Fin m, w a = 0 := fun a => le_antisymm (hno a) (hw a)
            have : ∑ a : Fin m, w a = 0 := Finset.sum_eq_zero fun a _ => hzero a
            linarith
          -- Degree `1`: `f a = X - C (r a 0)`, convex combination is `X - C (∑ a, w a * r a 0)`.
          let root0 : ℝ := ∑ a : Fin m, w a * r a 0
          let lam : Fin 1 → ℝ := fun _ => root0
          have hfa : ∀ a : Fin m, f a = Polynomial.X - Polynomial.C (r a 0) := fun a => by
            have h := (hci.1 a).2
            simpa [Fin.prod_univ_one] using h
          have hsum_eq : (∑ a : Fin m, Polynomial.C (w a) * f a) =
              Polynomial.X - Polynomial.C root0 := by
            simp_rw [hfa, mul_sub]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, hsum, map_one, one_mul]
            congr 1
            simp only [root0, map_sum, map_mul]
          refine ⟨lam, ⟨fun a b _ => by fin_cases a; fin_cases b; rfl, ?_⟩, fun k => ?_⟩
          · rw [hsum_eq, Fin.prod_univ_one]
          · fin_cases k
            constructor
            · by_contra hno
              have hlt : ∀ a : Fin m, 0 < w a → root0 < r a 0 := fun a ha =>
                lt_of_not_ge (fun hle => hno ⟨a, ha, hle⟩)
              have hlt_mul : ∀ a : Fin m, w a * root0 ≤ w a * r a 0 := fun a => by
                by_cases ha : 0 < w a
                · exact mul_le_mul_of_nonneg_left (le_of_lt (hlt a ha)) (hw a)
                · have ha0 : w a = 0 := le_antisymm (le_of_not_gt ha) (hw a)
                  simp [ha0]
              obtain ⟨a₀, ha₀⟩ := hex_pos
              have hstrict : w a₀ * root0 < w a₀ * r a₀ 0 :=
                mul_lt_mul_of_pos_left (hlt a₀ ha₀) ha₀
              have hsum_lt : ∑ a : Fin m, w a * root0 < ∑ a : Fin m, w a * r a 0 :=
                Finset.sum_lt_sum (fun a _ => hlt_mul a) ⟨a₀, Finset.mem_univ a₀, hstrict⟩
              rw [← Finset.sum_mul, hsum, one_mul] at hsum_lt
              exact lt_irrefl root0 hsum_lt
            · by_contra hno
              have hgt : ∀ a : Fin m, 0 < w a → r a 0 < root0 := fun a ha =>
                lt_of_not_ge (fun hle => hno ⟨a, ha, hle⟩)
              have hgt_mul : ∀ a : Fin m, w a * r a 0 ≤ w a * root0 := fun a => by
                by_cases ha : 0 < w a
                · exact mul_le_mul_of_nonneg_left (le_of_lt (hgt a ha)) (hw a)
                · have ha0 : w a = 0 := le_antisymm (le_of_not_gt ha) (hw a)
                  simp [ha0]
              obtain ⟨a₀, ha₀⟩ := hex_pos
              have hstrict : w a₀ * r a₀ 0 < w a₀ * root0 :=
                mul_lt_mul_of_pos_left (hgt a₀ ha₀) ha₀
              have hsum_lt : ∑ a : Fin m, w a * r a 0 < ∑ a : Fin m, w a * root0 :=
                Finset.sum_lt_sum (fun a _ => hgt_mul a) ⟨a₀, Finset.mem_univ a₀, hstrict⟩
              rw [← Finset.sum_mul, hsum, one_mul] at hsum_lt
              exact lt_irrefl root0 hsum_lt
      | succ k0 =>
          intro m f r w hw hsum hci
          have hex_pos : ∃ a₀ : Fin m, 0 < w a₀ := by
            by_contra hno
            push Not at hno
            have hzero : ∀ a : Fin m, w a = 0 := fun a => le_antisymm (hno a) (hw a)
            have : ∑ a : Fin m, w a = 0 := Finset.sum_eq_zero fun a _ => hzero a
            linarith
          -- Degree `d = k0 + 2` (`≥ 2`), with `k0 + 1` interlacing separators `μ`.
          let F : Polynomial ℝ := ∑ a : Fin m, Polynomial.C (w a) * f a
          obtain ⟨hrr, μ, hμ_mono, hint⟩ := hci
          by_cases hzero_sep : ∃ j : Fin (k0 + 1), F.eval (μ j) = 0
          · -- Case 1: Some separator `μ j` is a root of `F`, so every active `f a` vanishes at `μ j`.
            obtain ⟨j, hjF⟩ := hzero_sep
            have hj_lt : j.val < k0 + 1 := j.isLt
            have hfa_zero : ∀ a : Fin m, 0 < w a → (f a).eval (μ j) = 0 := by
              intro a ha
              have hsign := eval_at_interlacing_point_sign (hrr a) (hint a) j
              have hnonneg : ∀ b : Fin m,
                  0 ≤ (-1 : ℝ) ^ (k0 + 2 - 1 - j.val) * (w b * (f b).eval (μ j)) := by
                intro b
                have hb := eval_at_interlacing_point_sign (hrr b) (hint b) j
                calc
                  0 ≤ w b * ((-1 : ℝ) ^ (k0 + 2 - 1 - j.val) * (f b).eval (μ j)) :=
                    mul_nonneg (hw b) hb
                  _ = (-1 : ℝ) ^ (k0 + 2 - 1 - j.val) * (w b * (f b).eval (μ j)) := by ring
              have hsum_zero : ∑ b : Fin m,
                  (-1 : ℝ) ^ (k0 + 2 - 1 - j.val) * (w b * (f b).eval (μ j)) = 0 := by
                rw [← Finset.mul_sum]
                have hFeval : F.eval (μ j) = ∑ b : Fin m, w b * (f b).eval (μ j) := by
                  simp [F, Polynomial.eval_finsetSum]
                rw [← hFeval, hjF, mul_zero]
              have ha_term : (-1 : ℝ) ^ (k0 + 2 - 1 - j.val) * (w a * (f a).eval (μ j)) = 0 :=
                (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnonneg b)).mp
                  hsum_zero a (Finset.mem_univ a)
              have hsgn_ne : (-1 : ℝ) ^ (k0 + 2 - 1 - j.val) ≠ (0 : ℝ) :=
                pow_ne_zero _ (by norm_num)
              have hw_fa : w a * (f a).eval (μ j) = 0 := by
                rcases mul_eq_zero.mp ha_term with h1 | h2
                · exact absurd h1 hsgn_ne
                · exact h2
              exact (mul_eq_zero.mp hw_fa).resolve_left (ne_of_gt ha)
            -- Pick `idx a ∈ {j.castSucc, j.succ}` with `r a (idx a) = μ j` for active `a`.
            have hidx_spec : ∀ a : Fin m, 0 < w a →
                r a j.castSucc = μ j ∨ r a j.succ = μ j := by
              intro a ha
              have hz := hfa_zero a ha
              rw [(hrr a).2, Polynomial.eval_prod] at hz
              obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
              simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
              have hpair := hint a j (by omega) (by omega)
              rcases Nat.lt_or_ge i.val (j.val + 1) with hlt | hge
              · left
                have hi_le : i ≤ j.castSucc := Fin.le_def.mpr (by simp; omega)
                have h1 : μ j ≤ r a j.castSucc := by
                  rw [hi]
                  exact (hrr a).1 hi_le
                exact le_antisymm hpair.1 h1
              · right
                have hj_le : j.succ ≤ i := Fin.le_def.mpr (by simp; omega)
                have h1 : r a j.succ ≤ μ j := by
                  rw [hi]
                  exact (hrr a).1 hj_le
                exact le_antisymm h1 hpair.2
            classical
            let activeList : List (Fin m) := (List.finRange m).filter (fun a => decide (0 < w a))
            have hactive_ne : activeList ≠ [] := by
              obtain ⟨a₀, ha₀⟩ := hex_pos
              have hmem : a₀ ∈ activeList :=
                List.mem_filter.mpr ⟨List.mem_finRange a₀, decide_eq_true ha₀⟩
              exact List.ne_nil_of_mem hmem
            let m' := activeList.length
            have hm'_pos : 0 < m' := List.length_pos_of_ne_nil hactive_ne
            let act : Fin m' → Fin m := fun q => activeList[q.val]'(q.isLt)
            have hact_pos : ∀ q : Fin m', 0 < w (act q) := fun q => by
              have hm : act q ∈ activeList := List.getElem_mem _
              exact of_decide_eq_true (List.mem_filter.mp hm).2
            have hact_inj : Function.Injective act := by
              intro q1 q2 heq
              have hnd : activeList.Nodup := (List.nodup_finRange m).filter _
              exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
            have hact_mem : ∀ a : Fin m, 0 < w a → ∃ q : Fin m', act q = a := by
              intro a ha
              have hm : a ∈ activeList :=
                List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true ha⟩
              obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hm
              exact ⟨⟨k, hk⟩, hget⟩
            let idxA : Fin m' → Fin (k0 + 2) := fun q =>
              if r (act q) j.castSucc = μ j then j.castSucc else j.succ
            have hidxA_val : ∀ q : Fin m', r (act q) (idxA q) = μ j := fun q => by
              dsimp only [idxA]
              split_ifs with h
              · exact h
              · exact (hidx_spec (act q) (hact_pos q)).resolve_left h
            let r' : Fin m' → Fin (k0 + 1) → ℝ := fun q i => r (act q) ((idxA q).succAbove i)
            let f' : Fin m' → Polynomial ℝ := fun q =>
              ∏ i : Fin (k0 + 1), (Polynomial.X - Polynomial.C (r' q i))
            let w' : Fin m' → ℝ := fun q => w (act q)
            have hw'_nn : ∀ q : Fin m', 0 ≤ w' q := fun q => hw (act q)
            have hw'_pos : ∀ q : Fin m', 0 < w' q := fun q => hact_pos q
            have hw'_sum : ∑ q : Fin m', w' q = 1 := by
              have hsum_act : ∑ q : Fin m', w (act q) = ∑ a ∈ activeList.toFinset, w a := by
                refine Finset.sum_bij (fun q _ => act q) ?_ ?_ ?_ ?_
                · intro q _
                  exact List.mem_toFinset.mpr (List.getElem_mem _)
                · intro q1 _ q2 _ heq
                  exact hact_inj heq
                · intro a ha
                  have hm : a ∈ activeList := List.mem_toFinset.mp ha
                  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hm
                  exact ⟨⟨k, hk⟩, Finset.mem_univ _, hget⟩
                · intro q _
                  rfl
              rw [show (∑ q : Fin m', w' q) = ∑ q : Fin m', w (act q) from rfl, hsum_act]
              rw [← hsum]
              refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha_not => ?_
              have hnot_pos : ¬ (0 < w a) := fun hp => by
                have hm : a ∈ activeList :=
                  List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true hp⟩
                exact ha_not (List.mem_toFinset.mpr hm)
              exact le_antisymm (le_of_not_gt hnot_pos) (hw a)
            let μ' : Fin k0 → ℝ := fun t => μ (j.succAbove t)
            have hci' : HasCommonInterlacing m' (k0 + 1) f' r' := by
              refine ⟨fun q => ⟨monotone_succAbove (hrr (act q)).1 (idxA q), rfl⟩,
                μ', monotone_succAbove hμ_mono j, fun q t ht0 ht1 => ?_⟩
              have ht0' : t.val < k0 + 1 := ht0
              have ht1' : t.val + 1 < k0 + 1 := ht1
              have hint_q := hint (act q)
              dsimp only [r', μ']
              by_cases htj : t.val < j.val
              · have hjt_val : (j.succAbove t).val = t.val := fin_succAbove_val_lt j t htj
                have hj_lt_idx : t.val < (idxA q).val := by
                  dsimp only [idxA]
                  split_ifs <;> simp <;> omega
                have h1_val : ((idxA q).succAbove ⟨t.val, ht0⟩).val = t.val :=
                  fin_succAbove_val_lt (idxA q) ⟨t.val, ht0⟩ hj_lt_idx
                have hpair := hint_q (j.succAbove t) (by omega) (by omega)
                have hleft : r (act q) ((idxA q).succAbove ⟨t.val, ht0⟩) ≤ μ (j.succAbove t) := by
                  have hidx1 : (idxA q).succAbove ⟨t.val, ht0⟩ = ⟨(j.succAbove t).val, by omega⟩ :=
                    Fin.ext (by rw [h1_val, hjt_val])
                  rw [hidx1]
                  exact hpair.1
                have hright : μ (j.succAbove t) ≤ r (act q) ((idxA q).succAbove ⟨t.val + 1, ht1⟩) := by
                  have hge_idx : ⟨(j.succAbove t).val + 1, by omega⟩ ≤
                      (idxA q).succAbove ⟨t.val + 1, ht1⟩ := by
                    change (j.succAbove t).val + 1 ≤ ((idxA q).succAbove ⟨t.val + 1, ht1⟩).val
                    rw [hjt_val]
                    by_cases hlt2 : t.val + 1 < (idxA q).val
                    · rw [fin_succAbove_val_lt (idxA q) ⟨t.val + 1, ht1⟩ hlt2]
                    · rw [fin_succAbove_val_ge (idxA q) ⟨t.val + 1, ht1⟩ (Nat.le_of_not_lt hlt2)]
                      dsimp only; omega
                  exact le_trans hpair.2 ((hrr (act q)).1 hge_idx)
                exact ⟨hleft, hright⟩
              · have hjt : j.val ≤ t.val := Nat.le_of_not_lt htj
                have hjt_val : (j.succAbove t).val = t.val + 1 := fin_succAbove_val_ge j t hjt
                have hidx_le_t1 : (idxA q).val ≤ t.val + 1 := by
                  dsimp only [idxA]
                  split_ifs <;> simp <;> omega
                have h2_val : ((idxA q).succAbove ⟨t.val + 1, ht1⟩).val = t.val + 2 :=
                  fin_succAbove_val_ge (idxA q) ⟨t.val + 1, ht1⟩ hidx_le_t1
                have hpair := hint_q (j.succAbove t) (by omega) (by omega)
                have hleft : r (act q) ((idxA q).succAbove ⟨t.val, ht0⟩) ≤ μ (j.succAbove t) := by
                  have hle_idx : (idxA q).succAbove ⟨t.val, ht0⟩ ≤
                      ⟨(j.succAbove t).val, by omega⟩ := by
                    change ((idxA q).succAbove ⟨t.val, ht0⟩).val ≤ (j.succAbove t).val
                    rw [hjt_val]
                    by_cases hlt1 : t.val < (idxA q).val
                    · rw [fin_succAbove_val_lt (idxA q) ⟨t.val, ht0⟩ hlt1]; dsimp only; omega
                    · rw [fin_succAbove_val_ge (idxA q) ⟨t.val, ht0⟩ (Nat.le_of_not_lt hlt1)]
                  exact le_trans ((hrr (act q)).1 hle_idx) hpair.1
                have hright : μ (j.succAbove t) ≤ r (act q) ((idxA q).succAbove ⟨t.val + 1, ht1⟩) := by
                  have hidx2 : (idxA q).succAbove ⟨t.val + 1, ht1⟩ =
                      ⟨(j.succAbove t).val + 1, by omega⟩ :=
                    Fin.ext (by dsimp only; rw [h2_val, hjt_val])
                  rw [hidx2]
                  exact hpair.2
                exact ⟨hleft, hright⟩
            obtain ⟨lam', hlam'_rr, hlam'_bd⟩ := ih m' f' r' w' hw'_nn hw'_sum hci'
            obtain ⟨p, lam, hlam_mono, hlam_p, hlam_rest, hlam_le_p, hlam_gt_p⟩ :=
              fin_insert_sorted lam' hlam'_rr.1 (μ j)
            -- Show `F = (X - C (μ j)) * F'`, hence `RealRootedWith (k0 + 2) F lam`.
            have hfa_factor : ∀ q : Fin m',
                f (act q) = (Polynomial.X - Polynomial.C (μ j)) * f' q := fun q => by
              rw [(hrr (act q)).2, prod_fin_succ_erase _ (idxA q), hidxA_val q]
            have hF_eq : F = (Polynomial.X - Polynomial.C (μ j)) *
                (∑ q : Fin m', Polynomial.C (w' q) * f' q) := by
              have hF_act : F = ∑ q : Fin m', Polynomial.C (w' q) * f (act q) := by
                have hsum_act : ∑ q : Fin m', Polynomial.C (w (act q)) * f (act q) =
                    ∑ a ∈ activeList.toFinset, Polynomial.C (w a) * f a := by
                  refine Finset.sum_bij (fun q _ => act q) ?_ ?_ ?_ ?_
                  · intro q _
                    exact List.mem_toFinset.mpr (List.getElem_mem _)
                  · intro q1 _ q2 _ heq
                    exact hact_inj heq
                  · intro a ha
                    have hm : a ∈ activeList := List.mem_toFinset.mp ha
                    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hm
                    exact ⟨⟨k, hk⟩, Finset.mem_univ _, hget⟩
                  · intro q _
                    rfl
                rw [show (∑ q : Fin m', Polynomial.C (w' q) * f (act q)) =
                    ∑ q : Fin m', Polynomial.C (w (act q)) * f (act q) from rfl, hsum_act]
                dsimp only [F]
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha_not => ?_
                have hnot_pos : ¬ (0 < w a) := fun hp =>
                  ha_not (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true hp⟩))
                have hw0 : w a = 0 := le_antisymm (le_of_not_gt hnot_pos) (hw a)
                simp [hw0]
              rw [hF_act, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [hfa_factor q]
              ring
            have hF_prod : F = ∏ k : Fin (k0 + 2), (Polynomial.X - Polynomial.C (lam k)) := by
              rw [hF_eq, hlam'_rr.2, prod_fin_succ_erase _ p, hlam_p]
              congr 1
              refine Finset.prod_congr rfl fun t _ => by rw [hlam_rest t]
            -- Verify `p.val ≤ j.val + 1` and derive `[min r, max r]` containment for all `k`.
            have hprev_le : 0 < j.val → lam' ⟨j.val - 1, by omega⟩ ≤ μ j := fun hj_pos => by
              obtain ⟨_, ⟨q, _, hq_bd⟩⟩ := hlam'_bd ⟨j.val - 1, by omega⟩
              have hj_lt_idx : j.val - 1 < (idxA q).val := by
                dsimp only [idxA]
                split_ifs
                · simp only [Fin.val_castSucc]; omega
                · simp only [Fin.val_succ]; omega
              have hr'_eq : r' q ⟨j.val - 1, by omega⟩ = r (act q) ⟨j.val - 1, by omega⟩ := by
                dsimp only [r']; congr 1; exact Fin.ext (fin_succAbove_val_lt (idxA q) _ hj_lt_idx)
              rw [hr'_eq] at hq_bd
              have hj_le : (⟨j.val - 1, by omega⟩ : Fin (k0 + 2)) ≤ j.castSucc :=
                Fin.le_def.mpr (by simp)
              exact le_trans hq_bd (le_trans ((hrr (act q)).1 hj_le)
                (hint (act q) j (by omega) (by omega)).1)
            have hp_le_j1 : p.val ≤ j.val + 1 := by
              by_contra hgt
              have hlt1 : j.val + 1 < p.val := Nat.lt_of_not_ge hgt
              have hp_lt_k2 : p.val < k0 + 2 := p.isLt
              have ht1_lt : j.val + 1 < k0 + 1 := by omega
              let t1 : Fin (k0 + 1) := ⟨j.val + 1, ht1_lt⟩
              have hlam_lt_mu : lam' t1 < μ j := by
                by_contra hge
                have hlp := hlam_le_p t1 (le_of_not_gt hge)
                dsimp only [t1] at hlp
                omega
              obtain ⟨q, _, hq_bd⟩ := (hlam'_bd t1).1
              have hidx_le : (idxA q).val ≤ t1.val := by
                dsimp only [t1, idxA]
                split_ifs
                · simp only [Fin.val_castSucc]; omega
                · simp only [Fin.val_succ]; omega
              have hsucc_val : ((idxA q).succAbove t1).val = j.val + 2 := by
                rw [fin_succAbove_val_ge (idxA q) t1 hidx_le]
              have hjsucc_le : j.succ ≤ (idxA q).succAbove t1 := by
                rw [Fin.le_def, hsucc_val, Fin.val_succ]
                omega
              have hmu_le_r' : μ j ≤ r' q t1 :=
                le_trans (hint (act q) j (by omega) (by omega)).2 ((hrr (act q)).1 hjsucc_le)
              linarith
            -- Now prove for every `k : Fin (k0 + 2)` that `lam k` lies in `[min r_k, max r_k]`.
            have hlam_lt_j : ∀ (k : Fin (k0 + 2)) (hk : k.val < j.val),
                lam k = lam' ⟨k.val, lt_trans hk j.isLt⟩ := by
              intro k hk
              by_cases hkp : k.val < p.val
              · have hk_lt : k.val < k0 + 1 := lt_trans hk j.isLt
                have hs : p.succAbove ⟨k.val, hk_lt⟩ = k :=
                  Fin.ext (fin_succAbove_val_lt p ⟨k.val, hk_lt⟩ hkp)
                conv_lhs => rw [← hs, hlam_rest]
              · have hpk : p.val ≤ k.val := Nat.le_of_not_lt hkp
                have hj0 : 0 < j.val := by omega
                have hpre := hprev_le hj0
                have hjm1_ge_p : p.val ≤ j.val - 1 := by omega
                have hs : p.succAbove ⟨j.val - 1, by omega⟩ = ⟨j.val, by omega⟩ := by
                  refine Fin.ext ?_
                  rw [fin_succAbove_val_ge p ⟨j.val - 1, by omega⟩ hjm1_ge_p]
                  dsimp only; omega
                have hle_j : lam ⟨j.val, by omega⟩ = lam' ⟨j.val - 1, by omega⟩ := by
                  conv_lhs => rw [← hs, hlam_rest]
                have hlam_k_eq_mu : lam k = μ j := by
                  have h1 : μ j ≤ lam k := by
                    rw [← hlam_p]; exact hlam_mono (Fin.le_def.mpr hpk)
                  have h2 : lam k ≤ μ j := by
                    calc
                      lam k ≤ lam ⟨j.val, by omega⟩ := hlam_mono (Fin.le_def.mpr (by dsimp only; omega))
                      _ = lam' ⟨j.val - 1, by omega⟩ := hle_j
                      _ ≤ μ j := hpre
                  exact le_antisymm h2 h1
                have hlam'_k_eq_mu : lam' ⟨k.val, lt_trans hk j.isLt⟩ = μ j := by
                  have h1 : μ j ≤ lam' ⟨k.val, lt_trans hk j.isLt⟩ := by
                    by_contra hlt
                    have hgp := hlam_gt_p ⟨k.val, lt_trans hk j.isLt⟩ (lt_of_not_ge hlt)
                    dsimp only at hgp
                    omega
                  have h2 : lam' ⟨k.val, lt_trans hk j.isLt⟩ ≤ μ j :=
                    le_trans (hlam'_rr.1 (Fin.le_def.mpr (by dsimp only; omega))) hpre
                  exact le_antisymm h2 h1
                rw [hlam_k_eq_mu, hlam'_k_eq_mu]
            have hlam_gt_j1 : ∀ k : Fin (k0 + 2), j.val + 1 < k.val →
                lam k = lam' ⟨k.val - 1, by have := k.isLt; omega⟩ := by
              intro k hk
              have hpk : p.val ≤ k.val - 1 := by omega
              have hs : p.succAbove ⟨k.val - 1, by omega⟩ = k := by
                refine Fin.ext ?_
                rw [fin_succAbove_val_ge p ⟨k.val - 1, by omega⟩ hpk]
                dsimp only; omega
              conv_lhs => rw [← hs, hlam_rest]
            have hr'_mono_bounds : ∀ q : Fin m',
                r (act q) j.castSucc ≤ r' q ⟨j.val, j.isLt⟩ ∧
                r' q ⟨j.val, j.isLt⟩ ≤ r (act q) j.succ := fun q => by
              dsimp only [r', idxA]
              split_ifs with h
              · have hge : j.castSucc.val ≤ (⟨j.val, j.isLt⟩ : Fin (k0 + 1)).val := by simp
                have hs : j.castSucc.succAbove ⟨j.val, j.isLt⟩ = j.succ := by
                  refine Fin.ext ?_
                  rw [fin_succAbove_val_ge j.castSucc ⟨j.val, j.isLt⟩ hge]
                  simp
                rw [hs]
                exact ⟨(hrr (act q)).1 (Fin.le_def.mpr (by simp)), le_rfl⟩
              · have hlt : (⟨j.val, j.isLt⟩ : Fin (k0 + 1)).val < j.succ.val := by simp
                have hs : j.succ.succAbove ⟨j.val, j.isLt⟩ = j.castSucc := by
                  refine Fin.ext ?_
                  rw [fin_succAbove_val_lt j.succ ⟨j.val, j.isLt⟩ hlt]
                  simp
                rw [hs]
                exact ⟨le_rfl, (hrr (act q)).1 (Fin.le_def.mpr (by simp))⟩
            refine ⟨lam, ⟨hlam_mono, hF_prod⟩, fun k => ?_⟩
            by_cases hkj_lt : k.val < j.val
            · obtain ⟨⟨q1, _, hq1⟩, ⟨q2, _, hq2⟩⟩ := hlam'_bd ⟨k.val, by omega⟩
              have hk_lt1 : k.val < (idxA q1).val := by
                dsimp only [idxA]; split_ifs <;> simp <;> omega
              have hk_lt2 : k.val < (idxA q2).val := by
                dsimp only [idxA]; split_ifs <;> simp <;> omega
              have hr1 : r' q1 ⟨k.val, by omega⟩ = r (act q1) k := by
                dsimp only [r']; congr 1
                exact Fin.ext (fin_succAbove_val_lt (idxA q1) _ hk_lt1)
              have hr2 : r' q2 ⟨k.val, by omega⟩ = r (act q2) k := by
                dsimp only [r']; congr 1
                exact Fin.ext (fin_succAbove_val_lt (idxA q2) _ hk_lt2)
              rw [hr1] at hq1
              rw [hr2] at hq2
              rw [hlam_lt_j k hkj_lt]
              exact ⟨⟨act q1, hact_pos q1, hq1⟩, ⟨act q2, hact_pos q2, hq2⟩⟩
            · by_cases hkj_gt : j.val + 1 < k.val
              · have hk_lt2 : k.val < k0 + 2 := k.isLt
                have hkm1_lt : k.val - 1 < k0 + 1 := by omega
                obtain ⟨⟨q1, _, hq1⟩, ⟨q2, _, hq2⟩⟩ := hlam'_bd ⟨k.val - 1, hkm1_lt⟩
                have hk_ge1 : (idxA q1).val ≤ k.val - 1 := by
                  dsimp only [idxA]; split_ifs <;> simp <;> omega
                have hk_ge2 : (idxA q2).val ≤ k.val - 1 := by
                  dsimp only [idxA]; split_ifs <;> simp <;> omega
                have hr1 : r' q1 ⟨k.val - 1, hkm1_lt⟩ = r (act q1) k := by
                  dsimp only [r']; congr 1
                  refine Fin.ext ?_
                  rw [fin_succAbove_val_ge (idxA q1) ⟨k.val - 1, hkm1_lt⟩ hk_ge1]
                  dsimp only; omega
                have hr2 : r' q2 ⟨k.val - 1, hkm1_lt⟩ = r (act q2) k := by
                  dsimp only [r']; congr 1
                  refine Fin.ext ?_
                  rw [fin_succAbove_val_ge (idxA q2) ⟨k.val - 1, hkm1_lt⟩ hk_ge2]
                  dsimp only; omega
                rw [hr1] at hq1
                rw [hr2] at hq2
                rw [hlam_gt_j1 k hkj_gt]
                exact ⟨⟨act q1, hact_pos q1, hq1⟩, ⟨act q2, hact_pos q2, hq2⟩⟩
              · obtain ⟨⟨q1, _, hq1⟩, ⟨q2, _, hq2⟩⟩ := hlam'_bd ⟨j.val, j.isLt⟩
                by_cases hp_eq_j1 : p.val = j.val + 1
                · have hlam_j_eq : lam ⟨j.val, by omega⟩ = lam' ⟨j.val, j.isLt⟩ := by
                    have hs : p.succAbove ⟨j.val, j.isLt⟩ = ⟨j.val, by omega⟩ := by
                      refine Fin.ext ?_
                      rw [fin_succAbove_val_lt p ⟨j.val, j.isLt⟩ (by dsimp only; omega)]
                    rw [← hs, hlam_rest]
                  have hlam_j1_eq : lam ⟨j.val + 1, by omega⟩ = μ j := by
                    have hp_ext : p = ⟨j.val + 1, by omega⟩ := Fin.ext hp_eq_j1
                    rw [← hp_ext, hlam_p]
                  have hlam'_lt_mu : lam' ⟨j.val, j.isLt⟩ < μ j := by
                    by_contra hge
                    have hlp := hlam_le_p ⟨j.val, j.isLt⟩ (le_of_not_gt hge)
                    dsimp only at hlp
                    omega
                  have hex_q_succ : ∃ q : Fin m', idxA q = j.succ := by
                    by_contra hno
                    push Not at hno
                    have hr'_ge : ∀ q : Fin m', μ j ≤ r' q ⟨j.val, j.isLt⟩ := fun q => by
                      have h1 : idxA q ≠ j.succ := hno q
                      have hidx_cast : idxA q = j.castSucc := by
                        dsimp only [idxA] at h1 ⊢
                        split_ifs at h1 ⊢ with h <;> first | rfl | exact absurd rfl h1
                      have hs : (idxA q).succAbove ⟨j.val, j.isLt⟩ = j.succ := by
                        rw [hidx_cast]
                        exact Fin.ext (fin_succAbove_val_ge j.castSucc _ (by simp))
                      change μ j ≤ r (act q) ((idxA q).succAbove ⟨j.val, j.isLt⟩)
                      rw [hs]
                      exact (hint (act q) j (by omega) (by omega)).2
                    have hbad := le_trans (hr'_ge q1) hq1
                    linarith
                  obtain ⟨q_s, hq_s⟩ := hex_q_succ
                  have hr_s_succ : r (act q_s) j.succ = μ j := by
                    have h := hidxA_val q_s
                    rwa [hq_s] at h
                  have hk_cases : k.val = j.val ∨ k.val = j.val + 1 := by omega
                  rcases hk_cases with hkj | hkj1
                  · have hk_eq : k = ⟨j.val, by omega⟩ := Fin.ext hkj
                    rw [hk_eq, hlam_j_eq]
                    refine ⟨⟨act q1, hact_pos q1, le_trans (hr'_mono_bounds q1).1 hq1⟩, ?_⟩
                    by_cases hcast_ex : ∃ q : Fin m', idxA q = j.castSucc
                    · obtain ⟨q_c, hq_c⟩ := hcast_ex
                      have hr_c : r (act q_c) j.castSucc = μ j := by
                        have h := hidxA_val q_c; rwa [hq_c] at h
                      exact ⟨act q_c, hact_pos q_c, by
                        change lam' ⟨j.val, j.isLt⟩ ≤ r (act q_c) j.castSucc
                        rw [hr_c]; exact le_of_lt hlam'_lt_mu⟩
                    · push Not at hcast_ex
                      have hr2_eq : r' q2 ⟨j.val, j.isLt⟩ = r (act q2) j.castSucc := by
                        have hnot : idxA q2 ≠ j.castSucc := hcast_ex q2
                        have hs : idxA q2 = j.succ := by
                          dsimp only [idxA] at hnot ⊢
                          split_ifs at hnot ⊢ with h <;> first | exact absurd rfl hnot | rfl
                        dsimp only [r']; rw [hs]
                        congr 1; exact Fin.ext (fin_succAbove_val_lt j.succ _ (by simp))
                      rw [hr2_eq] at hq2
                      exact ⟨act q2, hact_pos q2, hq2⟩
                  · have hk_eq : k = ⟨j.val + 1, by omega⟩ := Fin.ext hkj1
                    rw [hk_eq, hlam_j1_eq]
                    exact ⟨⟨act q_s, hact_pos q_s, le_of_eq hr_s_succ⟩,
                      ⟨act q_s, hact_pos q_s, le_of_eq hr_s_succ.symm⟩⟩
                · have hp_le_j : p.val ≤ j.val := by omega
                  have hlam_j_eq : lam ⟨j.val, by omega⟩ = μ j := by
                    by_cases hpj : p.val = j.val
                    · have hp_ext : p = ⟨j.val, by omega⟩ := Fin.ext hpj
                      rw [← hp_ext, hlam_p]
                    · have hp_lt_j : p.val < j.val := by omega
                      have hj0 : 0 < j.val := by omega
                      have hpre := hprev_le hj0
                      have hs : p.succAbove ⟨j.val - 1, by omega⟩ = ⟨j.val, by omega⟩ := by
                        refine Fin.ext ?_
                        rw [fin_succAbove_val_ge p ⟨j.val - 1, by omega⟩ (by dsimp only; omega)]
                        dsimp only; omega
                      have hle1 : μ j ≤ lam ⟨j.val, by omega⟩ := by
                        rw [← hlam_p]; exact hlam_mono (Fin.le_def.mpr hp_le_j)
                      have hle2 : lam ⟨j.val, by omega⟩ ≤ μ j := by
                        conv_lhs => rw [← hs, hlam_rest]
                        exact hpre
                      exact le_antisymm hle2 hle1
                  have hlam_j1_eq : lam ⟨j.val + 1, by omega⟩ = lam' ⟨j.val, j.isLt⟩ := by
                    have hs : p.succAbove ⟨j.val, j.isLt⟩ = ⟨j.val + 1, by omega⟩ :=
                      Fin.ext (fin_succAbove_val_ge p _ hp_le_j)
                    rw [← hs, hlam_rest]
                  have hmu_le_lam' : μ j ≤ lam' ⟨j.val, j.isLt⟩ := by
                    rw [← hlam_j1_eq, ← hlam_j_eq]
                    exact hlam_mono (Fin.le_def.mpr (by simp))
                  have hex_q_cast : ∃ q : Fin m', idxA q = j.castSucc := by
                    by_contra hno
                    push Not at hno
                    have hle_max := le_trans hmu_le_lam' hq2
                    have hlt_bad : idxA q2 = j.succ := by
                      have h1 := hno q2
                      dsimp only [idxA] at h1 ⊢
                      split_ifs at h1 ⊢ with h <;> first | exact absurd rfl h1 | rfl
                    have hs : (idxA q2).succAbove ⟨j.val, j.isLt⟩ = j.castSucc := by
                      rw [hlt_bad]; exact Fin.ext (fin_succAbove_val_lt j.succ _ (by simp))
                    have hr_eq : r' q2 ⟨j.val, j.isLt⟩ = r (act q2) j.castSucc := by
                      dsimp only [r']; rw [hs]
                    rw [hr_eq] at hle_max
                    have heq_mu : r (act q2) j.castSucc = μ j :=
                      le_antisymm ((hint (act q2) j (by omega) (by omega)).1) hle_max
                    have hidx_is : idxA q2 = j.castSucc := by
                      dsimp only [idxA]; simp [heq_mu]
                    exact absurd hidx_is (hno q2)
                  obtain ⟨q_c, hq_c⟩ := hex_q_cast
                  have hr_c_cast : r (act q_c) j.castSucc = μ j := by
                    have h := hidxA_val q_c; rwa [hq_c] at h
                  have hk_cases : k.val = j.val ∨ k.val = j.val + 1 := by omega
                  rcases hk_cases with hkj | hkj1
                  · have hk_eq : k = ⟨j.val, by omega⟩ := Fin.ext hkj
                    rw [hk_eq, hlam_j_eq]
                    exact ⟨⟨act q_c, hact_pos q_c, le_of_eq hr_c_cast⟩,
                      ⟨act q_c, hact_pos q_c, le_of_eq hr_c_cast.symm⟩⟩
                  · have hk_eq : k = ⟨j.val + 1, by omega⟩ := Fin.ext hkj1
                    rw [hk_eq, hlam_j1_eq]
                    refine ⟨?_, ⟨act q2, hact_pos q2, le_trans hq2 (hr'_mono_bounds q2).2⟩⟩
                    by_cases hsucc_ex : ∃ q : Fin m', idxA q = j.succ
                    · obtain ⟨q_s, hq_s⟩ := hsucc_ex
                      have hr_s : r (act q_s) j.succ = μ j := by
                        have h := hidxA_val q_s; rwa [hq_s] at h
                      exact ⟨act q_s, hact_pos q_s, by
                        change r (act q_s) j.succ ≤ lam' ⟨j.val, j.isLt⟩
                        rw [hr_s]; exact hmu_le_lam'⟩
                    · push Not at hsucc_ex
                      have hr1_eq : r' q1 ⟨j.val, j.isLt⟩ = r (act q1) j.succ := by
                        have hnot : idxA q1 ≠ j.succ := hsucc_ex q1
                        have hs : idxA q1 = j.castSucc := by
                          dsimp only [idxA] at hnot ⊢
                          split_ifs at hnot ⊢ with h <;> first | rfl | exact absurd rfl hnot
                        dsimp only [r']; rw [hs]
                        congr 1; exact Fin.ext (fin_succAbove_val_ge j.castSucc _ (by simp))
                      rw [hr1_eq] at hq1
                      exact ⟨act q1, hact_pos q1, hq1⟩
          · -- Case 2: No separator `μ j` is a root of `F`.
            push Not at hzero_sep
            let actFin : Finset (Fin m) := Finset.univ.filter (fun a => 0 < w a)
            have hact_ne : actFin.Nonempty := by
              obtain ⟨a₀, ha₀⟩ := hex_pos
              exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩⟩
            let mK : Fin (k0 + 2) → ℝ := fun k => actFin.inf' hact_ne (fun a => r a k)
            let MK : Fin (k0 + 2) → ℝ := fun k => actFin.sup' hact_ne (fun a => r a k)
            have hmK_le : ∀ k : Fin (k0 + 2), ∀ a ∈ actFin, mK k ≤ r a k := fun k a ha =>
              Finset.inf'_le (fun b => r b k) ha
            have hMK_ge : ∀ k : Fin (k0 + 2), ∀ a ∈ actFin, r a k ≤ MK k := fun k a ha =>
              Finset.le_sup' (fun b => r b k) ha
            have hmK_le_MK : ∀ k : Fin (k0 + 2), mK k ≤ MK k := fun k => by
              obtain ⟨a₀, ha₀⟩ := hact_ne
              exact le_trans (hmK_le k a₀ ha₀) (hMK_ge k a₀ ha₀)
            have hmK_sign : ∀ k : Fin (k0 + 2),
                0 ≤ (-1 : ℝ) ^ (k0 + 2 - k.val) * F.eval (mK k) := fun k => by
              have hFeval : F.eval (mK k) = ∑ a ∈ actFin, w a * (f a).eval (mK k) := by
                simp only [F, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha_not => ?_
                have ha0 : w a = 0 := by
                  have hnot : ¬ (0 < w a) := fun hp =>
                    ha_not (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩)
                  exact le_antisymm (le_of_not_gt hnot) (hw a)
                simp [ha0]
              rw [hFeval, Finset.mul_sum]
              refine Finset.sum_nonneg fun a ha => ?_
              have ha_pos : 0 < w a := (Finset.mem_filter.mp ha).2
              have hprod_sign : 0 ≤ (-1 : ℝ) ^ (k0 + 2 - k.val) * (f a).eval (mK k) := by
                rw [(hrr a).2, prod_eval_sub]
                refine prod_sign_of_partition (r a) (mK k) k.val (by omega) ?_ ?_
                · intro i hik
                  have hk_lt2 : k.val < k0 + 2 := k.isLt
                  cases hkz : k.val with
                  | zero => omega
                  | succ km1 =>
                      have hkm1 : km1 < k0 + 1 := by omega
                      have h_il : i ≤ ⟨km1, by omega⟩ := Fin.le_def.mpr (by dsimp only; omega)
                      have hri := (hrr a).1 h_il
                      have hsep := (hint a ⟨km1, hkm1⟩ (Nat.lt_succ_of_lt hkm1)
                        (Nat.add_lt_add_right hkm1 1)).1
                      have h_all : ∀ b ∈ actFin, μ ⟨km1, hkm1⟩ ≤ r b k := fun b _ => by
                        have hb := (hint b ⟨km1, hkm1⟩ (Nat.lt_succ_of_lt hkm1)
                          (Nat.add_lt_add_right hkm1 1)).2
                        have heq : (⟨km1 + 1, by omega⟩ : Fin (k0 + 2)) = k :=
                          Fin.ext (by dsimp only; omega)
                        rwa [heq] at hb
                      have hμ_le_m : μ ⟨km1, hkm1⟩ ≤ mK k :=
                        Finset.le_inf' hact_ne _ h_all
                      exact le_trans hri (le_trans hsep hμ_le_m)
                · intro i hik
                  have hki : k ≤ i := Fin.le_def.mpr hik
                  exact le_trans (hmK_le k a ha) ((hrr a).1 hki)
              calc
                0 ≤ w a * ((-1 : ℝ) ^ (k0 + 2 - k.val) * (f a).eval (mK k)) :=
                  mul_nonneg (le_of_lt ha_pos) hprod_sign
                _ = (-1 : ℝ) ^ (k0 + 2 - k.val) * (w a * (f a).eval (mK k)) := by ring
            have hMK_sign : ∀ k : Fin (k0 + 2),
                0 ≤ (-1 : ℝ) ^ (k0 + 1 - k.val) * F.eval (MK k) := fun k => by
              have hFeval : F.eval (MK k) = ∑ a ∈ actFin, w a * (f a).eval (MK k) := by
                simp only [F, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha_not => ?_
                have ha0 : w a = 0 := by
                  have hnot : ¬ (0 < w a) := fun hp =>
                    ha_not (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩)
                  exact le_antisymm (le_of_not_gt hnot) (hw a)
                simp [ha0]
              rw [hFeval, Finset.mul_sum]
              refine Finset.sum_nonneg fun a ha => ?_
              have ha_pos : 0 < w a := (Finset.mem_filter.mp ha).2
              have hprod_sign : 0 ≤ (-1 : ℝ) ^ (k0 + 1 - k.val) * (f a).eval (MK k) := by
                rw [(hrr a).2, prod_eval_sub]
                have hsub : k0 + 2 - (k.val + 1) = k0 + 1 - k.val := by omega
                rw [← hsub]
                refine prod_sign_of_partition (r a) (MK k) (k.val + 1) (by omega) ?_ ?_
                · intro i hik
                  have hik_le : i ≤ k := Fin.le_def.mpr (by omega)
                  exact le_trans ((hrr a).1 hik_le) (hMK_ge k a ha)
                · intro i hik
                  by_cases hk_last : k.val = k0 + 1
                  · omega
                  · have hkl : k.val < k0 + 1 := by omega
                    have h_le : (⟨k.val + 1, by omega⟩ : Fin (k0 + 2)) ≤ i := Fin.le_def.mpr hik
                    have hri := (hrr a).1 h_le
                    have hsep := (hint a ⟨k.val, hkl⟩ (by omega) (by omega)).2
                    have h_all : ∀ b ∈ actFin, r b k ≤ μ ⟨k.val, hkl⟩ := fun b _ => by
                      have hb := (hint b ⟨k.val, hkl⟩ (by omega) (by omega)).1
                      have heq : (⟨k.val, by omega⟩ : Fin (k0 + 2)) = k := Fin.ext rfl
                      rwa [heq] at hb
                    have hM_le_μ : MK k ≤ μ ⟨k.val, hkl⟩ :=
                      Finset.sup'_le hact_ne _ h_all
                    exact le_trans hM_le_μ (le_trans hsep hri)
              calc
                0 ≤ w a * ((-1 : ℝ) ^ (k0 + 1 - k.val) * (f a).eval (MK k)) :=
                  mul_nonneg (le_of_lt ha_pos) hprod_sign
                _ = (-1 : ℝ) ^ (k0 + 1 - k.val) * (w a * (f a).eval (MK k)) := by ring
            have hex_root : ∀ k : Fin (k0 + 2),
                ∃ lamk : ℝ, mK k ≤ lamk ∧ lamk ≤ MK k ∧ F.eval lamk = 0 := by
              intro k
              have hcont : ContinuousOn (fun x => F.eval x) (Set.Icc (mK k) (MK k)) :=
                F.continuous.continuousOn
              have hs1 := hmK_sign k
              have hs2 := hMK_sign k
              have hpow : (-1 : ℝ) ^ (k0 + 2 - k.val) = -((-1 : ℝ) ^ (k0 + 1 - k.val)) := by
                have hsub : k0 + 2 - k.val = (k0 + 1 - k.val) + 1 := by omega
                rw [hsub, pow_succ]; ring
              rcases eq_or_ne ((-1 : ℝ) ^ (k0 + 1 - k.val)) 1 with hpos1 | hne1
              · rw [hpos1, one_mul] at hs2
                rw [hpow, hpos1] at hs1
                have hs1' : F.eval (mK k) ≤ 0 := by linarith
                have hmem : (0 : ℝ) ∈ Set.Icc (F.eval (mK k)) (F.eval (MK k)) := ⟨hs1', hs2⟩
                obtain ⟨lamk, hlam_mem, hlam_eq⟩ :=
                  intermediate_value_Icc (hmK_le_MK k) hcont hmem
                exact ⟨lamk, hlam_mem.1, hlam_mem.2, hlam_eq⟩
              · have hneg1 : (-1 : ℝ) ^ (k0 + 1 - k.val) = -1 := by
                  rcases neg_one_pow_eq_or ℝ (k0 + 1 - k.val) with h1 | hm1
                  · exact absurd h1 hne1
                  · exact hm1
                rw [hneg1] at hs2
                rw [hpow, hneg1] at hs1
                have hs1' : 0 ≤ F.eval (mK k) := by linarith
                have hs2' : F.eval (MK k) ≤ 0 := by linarith
                have hmem : (0 : ℝ) ∈ Set.Icc (F.eval (MK k)) (F.eval (mK k)) := ⟨hs2', hs1'⟩
                obtain ⟨lamk, hlam_mem, hlam_eq⟩ :=
                  intermediate_value_Icc' (hmK_le_MK k) hcont hmem
                exact ⟨lamk, hlam_mem.1, hlam_mem.2, hlam_eq⟩
            choose lam hlam_lo hlam_hi hlam_root using hex_root
            have hlam_strict : StrictMono lam := by
              intro a b hab
              have ha_lt : a.val < k0 + 1 := by omega
              have hM_le : MK a ≤ μ ⟨a.val, ha_lt⟩ := by
                refine Finset.sup'_le hact_ne _ fun c _ => ?_
                exact (hint c ⟨a.val, ha_lt⟩ (by omega) (by omega)).1
              have hμ_le : μ ⟨a.val, ha_lt⟩ ≤ mK b := by
                refine Finset.le_inf' hact_ne _ fun c _ => ?_
                have hc := (hint c ⟨a.val, ha_lt⟩ (by omega) (by omega)).2
                have hle_b : (⟨a.val + 1, by omega⟩ : Fin (k0 + 2)) ≤ b :=
                  Fin.le_def.mpr (by dsimp only; omega)
                exact le_trans hc ((hrr c).1 hle_b)
              have hne_a : lam a ≠ μ ⟨a.val, ha_lt⟩ := fun heq =>
                hzero_sep ⟨a.val, ha_lt⟩ (by rw [← heq, hlam_root a])
              have hlt_a : lam a < μ ⟨a.val, ha_lt⟩ :=
                lt_of_le_of_ne (le_trans (hlam_hi a) hM_le) hne_a
              exact lt_of_lt_of_le hlt_a (le_trans hμ_le (hlam_lo b))
            have hF_monic : F.Monic := by
              have hdeg_le : F.natDegree ≤ k0 + 2 := by
                refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun a _ => ?_)
                exact le_trans (Polynomial.natDegree_C_mul_le _ _)
                  (realRootedWith_monic_natDegree (hrr a)).2.le
              have hc : F.coeff (k0 + 2) = 1 := by
                simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
                calc
                  ∑ a : Fin m, w a * (f a).coeff (k0 + 2)
                      = ∑ a : Fin m, w a * 1 := by
                        refine Finset.sum_congr rfl fun a _ => ?_
                        have hm := realRootedWith_monic_natDegree (hrr a)
                        have hlc := hm.1.leadingCoeff
                        rw [Polynomial.leadingCoeff, hm.2] at hlc
                        rw [hlc]
                  _ = 1 := by simp [hsum]
              have hnd : F.natDegree = k0 + 2 :=
                le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))
              rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd]
              exact hc
            have hF_nd : F.natDegree = k0 + 2 := by
              have h1 : F.natDegree ≤ k0 + 2 := by
                refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun a _ => ?_)
                exact le_trans (Polynomial.natDegree_C_mul_le _ _)
                  (realRootedWith_monic_natDegree (hrr a)).2.le
              have hc : F.coeff (k0 + 2) = 1 := by
                simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
                calc
                  ∑ a : Fin m, w a * (f a).coeff (k0 + 2)
                      = ∑ a : Fin m, w a * 1 := by
                        refine Finset.sum_congr rfl fun a _ => ?_
                        have hm := realRootedWith_monic_natDegree (hrr a)
                        have hlc := hm.1.leadingCoeff
                        rw [Polynomial.leadingCoeff, hm.2] at hlc
                        rw [hlc]
                  _ = 1 := by simp [hsum]
              exact le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))
            have hP_eq : F = ∏ k : Fin (k0 + 2), (Polynomial.X - Polynomial.C (lam k)) := by
              let P : Polynomial ℝ := ∏ k : Fin (k0 + 2), (Polynomial.X - Polynomial.C (lam k))
              have hP_mon : P.Monic :=
                Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (lam k))
              have hP_nd : P.natDegree = k0 + 2 := by
                rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (lam k))]
                simp
              have hdvd : ∀ S : Finset (Fin (k0 + 2)),
                  (∏ k ∈ S, (Polynomial.X - Polynomial.C (lam k))) ∣ F := by
                intro S
                induction S using Finset.induction with
                | empty => simp
                | @insert a s ha ihs =>
                    rw [Finset.prod_insert ha]
                    obtain ⟨Q, hQ⟩ := ihs
                    have hQa : Q.eval (lam a) = 0 := by
                      have hF0 : F.eval (lam a) = 0 := hlam_root a
                      rw [hQ, Polynomial.eval_mul] at hF0
                      have hne0 : (∏ k ∈ s, (Polynomial.X - Polynomial.C (lam k))).eval (lam a) ≠ 0 := by
                        rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
                        intro b hb
                        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
                        exact fun heq => ha (hlam_strict.injective heq ▸ hb)
                      exact (mul_eq_zero.mp hF0).resolve_left hne0
                    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
                    refine ⟨Q', ?_⟩
                    rw [hQ, hQ']
                    ring
              obtain ⟨Q, hQ⟩ := hdvd Finset.univ
              have hP_ne : P ≠ 0 := hP_mon.ne_zero
              have hF_ne : F ≠ 0 := hF_monic.ne_zero
              have hQ_ne : Q ≠ 0 := fun hq => hF_ne (by rw [hQ, hq, mul_zero])
              have hdeg_add : P.natDegree + Q.natDegree = F.natDegree := by
                rw [hQ, Polynomial.natDegree_mul hP_ne hQ_ne]
              have hQ_nd : Q.natDegree = 0 := by omega
              have hQ_lc : Q.leadingCoeff = 1 := by
                have hlc := congrArg Polynomial.leadingCoeff hQ
                rw [hF_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP_mon.leadingCoeff, one_mul] at hlc
                exact hlc.symm
              have hQ_one : Q = 1 := by
                rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_nd]
                have hlc : Q.coeff 0 = 1 := by
                  rw [← hQ_nd]; exact hQ_lc
                rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_nd] at hlc
                simp only [Polynomial.coeff_C_zero] at hlc
                rw [hlc, map_one]
              rw [hQ, hQ_one, mul_one]
            refine ⟨lam, ⟨hlam_strict.monotone, hP_eq⟩, fun k => ?_⟩
            obtain ⟨a1, ha1, ha1_eq⟩ := Finset.exists_mem_eq_inf' hact_ne (fun a => r a k)
            obtain ⟨a2, ha2, ha2_eq⟩ := Finset.exists_mem_eq_sup' hact_ne (fun a => r a k)
            exact ⟨⟨a1, (Finset.mem_filter.mp ha1).2, by rw [← ha1_eq]; exact hlam_lo k⟩,
              ⟨a2, (Finset.mem_filter.mp ha2).2, by rw [← ha2_eq]; exact hlam_hi k⟩⟩

/-- **Marcus–Spielman–Srivastava Common Interlacing Theorem (`convexComb_real_rooted_of_commonInterlacing`):**
Every convex combination `∑ a, w a * f a` (`w a ≥ 0`, `∑ w a = 1`) of degree-`d` monic real-rooted
polynomials sharing a common interlacing is real-rooted, and its `k`-th ordered root lies in
`[min_{w a > 0} r a k, max_{w a > 0} r a k]`. -/
theorem convexComb_real_rooted_of_commonInterlacing {m d : Nat}
    (f : Fin m → Polynomial ℝ) (r : Fin m → Fin d → ℝ) (w : Fin m → ℝ)
    (hw : ∀ a : Fin m, 0 ≤ w a) (hsum : ∑ a : Fin m, w a = 1)
    (hci : HasCommonInterlacing m d f r) :
    ∃ lam : Fin d → ℝ,
      RealRootedWith d (∑ a : Fin m, Polynomial.C (w a) * f a) lam ∧
      ∀ k : Fin d,
        (∃ a : Fin m, 0 < w a ∧ r a k ≤ lam k) ∧
        (∃ b : Fin m, 0 < w b ∧ lam k ≤ r b k) :=
  convexComb_commonInterlacing_aux d m f r w hw hsum hci

/-- Inductive interlacing family over binary decision trees `Fin m → Bool` of degree-`d`
monic real-rooted polynomials: every node `p` of depth `j` has conditional expectation
`poly p` real-rooted, and every internal branching pair `(false, true)` shares a common
interlacing. -/
structure BinaryInterlacingFamily (m d : Nat) where
  poly : ∀ j : Nat, j ≤ m → (Fin j → Bool) → Polynomial ℝ
  roots : ∀ j : Nat, j ≤ m → (Fin j → Bool) → Fin d → ℝ
  realRooted : ∀ j (hj : j ≤ m) (prefixBits : Fin j → Bool),
    RealRootedWith d (poly j hj prefixBits) (roots j hj prefixBits)
  avg_relation : ∀ (j : Nat) (hj : j + 1 ≤ m) (prefixBits : Fin j → Bool),
    poly j (Nat.le_of_succ_le hj) prefixBits =
      Polynomial.C (1 / 2 : ℝ) * poly (j + 1) hj (Fin.snoc prefixBits false) +
      Polynomial.C (1 / 2 : ℝ) * poly (j + 1) hj (Fin.snoc prefixBits true)
  branch_interlace : ∀ (j : Nat) (hj : j + 1 ≤ m) (prefixBits : Fin j → Bool),
    HasCommonInterlacing 2 d
      (fun b => if b = 0 then poly (j + 1) hj (Fin.snoc prefixBits false)
                else poly (j + 1) hj (Fin.snoc prefixBits true))
      (fun b => if b = 0 then roots (j + 1) hj (Fin.snoc prefixBits false)
                else roots (j + 1) hj (Fin.snoc prefixBits true))

private theorem realRootedWith_roots_unique {d : Nat} {p : Polynomial ℝ} {r₁ r₂ : Fin d → ℝ}
    (h1 : RealRootedWith d p r₁) (h2 : RealRootedWith d p r₂) : r₁ = r₂ := by
  have haux : ∀ (n : Nat) (q₁ q₂ : Fin n → ℝ),
      Monotone q₁ → Monotone q₂ →
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (q₁ i))) =
        (∏ i : Fin n, (Polynomial.X - Polynomial.C (q₂ i))) →
      q₁ = q₂ := by
    intro n
    induction n with
    | zero =>
        intro q₁ q₂ _ _ _
        funext i
        exact i.elim0
    | succ n ih =>
        intro q₁ q₂ hq1 hq2 heq
        have heval1 : ∃ j : Fin (n + 1), q₂ j = q₁ 0 := by
          have hz := congrArg (Polynomial.eval (q₁ 0)) heq
          rw [Polynomial.eval_prod, Polynomial.eval_prod] at hz
          have h0 : (∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (q₁ i)).eval (q₁ 0)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) (by simp)
          rw [h0] at hz
          obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hz.symm
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
          exact ⟨j, hj.symm⟩
        have heval2 : ∃ i : Fin (n + 1), q₁ i = q₂ 0 := by
          have hz := congrArg (Polynomial.eval (q₂ 0)) heq
          rw [Polynomial.eval_prod, Polynomial.eval_prod] at hz
          have h0 : (∏ j : Fin (n + 1), (Polynomial.X - Polynomial.C (q₂ j)).eval (q₂ 0)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) (by simp)
          rw [h0] at hz
          obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
          exact ⟨i, hi.symm⟩
        obtain ⟨j, hj⟩ := heval1
        obtain ⟨i, hi⟩ := heval2
        have h0_eq : q₁ 0 = q₂ 0 := by
          have h12 : q₂ 0 ≤ q₁ 0 := hj ▸ hq2 (Fin.zero_le j)
          have h21 : q₁ 0 ≤ q₂ 0 := hi ▸ hq1 (Fin.zero_le i)
          exact le_antisymm h21 h12
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, h0_eq] at heq
        have htail_eq := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (q₂ 0)) heq
        have htail := ih (fun k : Fin n => q₁ k.succ) (fun k : Fin n => q₂ k.succ)
          (fun a b hab => hq1 (Fin.succ_le_succ_iff.mpr hab))
          (fun a b hab => hq2 (Fin.succ_le_succ_iff.mpr hab))
          htail_eq
        funext k
        cases k using Fin.cases with
        | zero => exact h0_eq
        | succ k => exact congrFun htail k
  exact haux d r₁ r₂ h1.1 h2.1 (h1.2.symm.trans h2.2)

/-- **Interlacing-Family Expected-Root Selection (`interlacing_family_root_selection`):**
In any `BinaryInterlacingFamily m d` and for any root index `k : Fin d`, there exist leaf
assignments `σ_lo, σ_hi : Fin m → Bool` whose `k`-th root brackets the root-averaged `k`-th
root: `roots m le_rfl σ_lo k ≤ roots 0 (Nat.zero_le m) Fin.elim0 k ≤ roots m le_rfl σ_hi k`. -/
theorem interlacing_family_root_selection {m d : Nat} (F : BinaryInterlacingFamily m d)
    (k : Fin d) :
    (∃ σ_lo : Fin m → Bool,
      F.roots m le_rfl σ_lo k ≤ F.roots 0 (Nat.zero_le m) Fin.elim0 k) ∧
    (∃ σ_hi : Fin m → Bool,
      F.roots 0 (Nat.zero_le m) Fin.elim0 k ≤ F.roots m le_rfl σ_hi k) := by
  have hrem : ∀ (rem : Nat) (j' : Nat) (hj_eq : j' + rem = m) (prefixBits : Fin j' → Bool),
      (∃ leaf : Fin m → Bool, F.roots m le_rfl leaf k ≤ F.roots j' (by omega) prefixBits k) ∧
      (∃ leaf : Fin m → Bool, F.roots j' (by omega) prefixBits k ≤ F.roots m le_rfl leaf k) := by
    intro rem
    induction rem with
    | zero =>
        intro j' hj_eq prefixBits
        subst hj_eq
        exact ⟨⟨prefixBits, le_rfl⟩, ⟨prefixBits, le_rfl⟩⟩
    | succ r ih =>
        intro j' hj_eq prefixBits
        have hj1 : j' + 1 ≤ m := by omega
        have havg := F.avg_relation j' hj1 prefixBits
        let f2 : Fin 2 → Polynomial ℝ := fun b =>
          if b = 0 then F.poly (j' + 1) hj1 (Fin.snoc prefixBits false)
          else F.poly (j' + 1) hj1 (Fin.snoc prefixBits true)
        let r2 : Fin 2 → Fin d → ℝ := fun b =>
          if b = 0 then F.roots (j' + 1) hj1 (Fin.snoc prefixBits false)
          else F.roots (j' + 1) hj1 (Fin.snoc prefixBits true)
        let w2 : Fin 2 → ℝ := fun _ => 1 / 2
        have hconv_eq : ∑ b : Fin 2, Polynomial.C (w2 b) * f2 b =
            F.poly j' (by omega) prefixBits := by
          rw [Fin.sum_univ_two]
          dsimp only [w2, f2]
          simp [havg]
        obtain ⟨lam, hlam_rr, hlam_bd⟩ := convexComb_real_rooted_of_commonInterlacing f2 r2 w2
          (fun _ => by norm_num) (by rw [Fin.sum_univ_two]; norm_num)
          (F.branch_interlace j' hj1 prefixBits)
        rw [hconv_eq] at hlam_rr
        have hlam_eq := realRootedWith_roots_unique hlam_rr (F.realRooted j' (by omega) prefixBits)
        subst hlam_eq
        obtain ⟨⟨b_lo, _, hb_lo⟩, ⟨b_hi, _, hb_hi⟩⟩ := hlam_bd k
        have hchoose : ∀ b : Fin 2,
            (∃ leaf : Fin m → Bool, F.roots m le_rfl leaf k ≤ r2 b k) ∧
            (∃ leaf : Fin m → Bool, r2 b k ≤ F.roots m le_rfl leaf k) := fun b => by
          fin_cases b
          · simpa [r2] using ih (j' + 1) (by omega) (Fin.snoc prefixBits false)
          · simpa [r2] using ih (j' + 1) (by omega) (Fin.snoc prefixBits true)
        obtain ⟨leaf_lo, hleaf_lo⟩ := (hchoose b_lo).1
        obtain ⟨leaf_hi, hleaf_hi⟩ := (hchoose b_hi).2
        exact ⟨⟨leaf_lo, le_trans hleaf_lo hb_lo⟩, ⟨leaf_hi, le_trans hb_hi hleaf_hi⟩⟩
  exact hrem m 0 (Nat.zero_add m) Fin.elim0
end InterlacingRootInduction

/-! ## Section 2: Matrix Rank-1 Interlacing, Signed Matching Identity, & `MSS '15a` Existence -/

section MatrixInterlacingAndSignedLifts

/-- Quadratic form evaluation for `rankOneVec v`: `x ⬝ᵥ ((v vᵀ) *ᵥ x) = (v ⬝ᵥ x) ^ 2`. -/
theorem dotProduct_mulVec_rankOneVec {d : Nat} (v x : Fin d → ℝ) :
    dotProduct x (rankOneVec v *ᵥ x) = (dotProduct v x) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, rankOneVec, Matrix.of_apply, sq]
  calc
    ∑ i : Fin d, x i * ∑ j : Fin d, v i * v j * x j
        = ∑ i : Fin d, (v i * x i) * ∑ j : Fin d, v j * x j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ i : Fin d, v i * x i) * ∑ j : Fin d, v j * x j := (Finset.sum_mul _ _ _).symm

-- Sum representation of the Hermitian Rayleigh form in the sorted orthonormal eigenbasis.
private theorem inner_toEuclideanLin_basis_sum {d : Nat}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin d)) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    inner ℝ x (Matrix.toEuclideanLin A x) =
      ∑ i : Fin (Fintype.card (Fin d)), hA.eigenvalues₀ i * (b.repr x i) ^ 2 := by
  intro hT b
  have him : inner ℝ x (Matrix.toEuclideanLin A x) =
      inner ℝ (b.repr x) (b.repr (Matrix.toEuclideanLin A x)) :=
    (b.repr.inner_map_map x (Matrix.toEuclideanLin A x)).symm
  rw [him, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace x i]
  change (hA.eigenvalues₀ i * (b.repr x) i) * (b.repr x) i = hA.eigenvalues₀ i * ((b.repr x) i) ^ 2
  ring

-- Orthonormal expansion of `‖x‖ ^ 2` in any orthonormal basis of `EuclideanSpace ℝ (Fin d)`.
private theorem norm_sq_eq_sum_repr_sq {d m : Nat}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin m, (b.repr x i) ^ 2 := by
  have hn : ‖x‖ ^ 2 = ‖b.repr x‖ ^ 2 := by rw [b.repr.norm_map]
  rw [hn, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => by simp [sq]

-- Prefix subspace `span {b i | i ≤ k}` of `EuclideanSpace ℝ (Fin d)`.
private noncomputable def basisPrefixSpan {d m : Nat}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin d))) (k : Fin m) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (Set.range fun i : {i : Fin m // i ≤ k} => b i.1)

-- Suffix subspace `span {b i | k ≤ i}` of `EuclideanSpace ℝ (Fin d)`.
private noncomputable def basisSuffixSpan {d m : Nat}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin d))) (k : Fin m) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (Set.range fun i : {i : Fin m // k ≤ i} => b i.1)

-- Every vector in `basisPrefixSpan b k` vanishes on modes `k < i`.
private theorem repr_eq_zero_of_mem_basisPrefixSpan {d m : Nat}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin d))) (k : Fin m)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ basisPrefixSpan b k) {i : Fin m} (hi : k < i) :
    b.repr x i = 0 := by
  refine Submodule.span_induction (p := fun y _ => b.repr y i = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨j, hj⟩, rfl⟩
    rw [b.repr_self]
    have hne : j ≠ i := ne_of_lt (lt_of_le_of_lt hj hi)
    simp [hne]
  · simp
  · intro y z _ _ hy hz; simp [hy, hz]
  · intro c y _ hy; simp [hy]

-- Every vector in `basisSuffixSpan b k` vanishes on modes `i < k`.
private theorem repr_eq_zero_of_mem_basisSuffixSpan {d m : Nat}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin d))) (k : Fin m)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ basisSuffixSpan b k) {i : Fin m} (hi : i < k) :
    b.repr x i = 0 := by
  refine Submodule.span_induction (p := fun y _ => b.repr y i = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨j, hj⟩, rfl⟩
    rw [b.repr_self]
    have hne : j ≠ i := ne_of_gt (lt_of_lt_of_le hi hj)
    simp [hne]
  · simp
  · intro y z _ _ hy hz; simp [hy, hz]
  · intro c y _ hy; simp [hy]

-- Rayleigh lower bound on the prefix eigenspace `span {b i | i ≤ k}`.
private theorem rayleigh_ge_of_mem_basisPrefixSpan {d : Nat}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ basisPrefixSpan
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace) k) :
    hA.eigenvalues₀ k * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanLin A x) := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  rw [inner_toEuclideanLin_basis_sum A hA x, norm_sq_eq_sum_repr_sq b x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hik : i ≤ k
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hik) (sq_nonneg _)
  · have hi_gt : k < i := lt_of_not_ge hik
    have h0 : b.repr x i = 0 := repr_eq_zero_of_mem_basisPrefixSpan b k hx hi_gt
    dsimp only [b, hT] at h0 ⊢
    rw [h0]
    simp

-- Rayleigh upper bound on the suffix eigenspace `span {b i | k ≤ i}`.
private theorem rayleigh_le_of_mem_basisSuffixSpan {d : Nat}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (k : Fin (Fintype.card (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ basisSuffixSpan
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace) k) :
    inner ℝ x (Matrix.toEuclideanLin A x) ≤ hA.eigenvalues₀ k * ‖x‖ ^ 2 := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  rw [inner_toEuclideanLin_basis_sum A hA x, norm_sq_eq_sum_repr_sq b x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hki : k ≤ i
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hki) (sq_nonneg _)
  · have hi_lt : i < k := lt_of_not_ge hki
    have h0 : b.repr x i = 0 := repr_eq_zero_of_mem_basisSuffixSpan b k hx hi_lt
    dsimp only [b, hT] at h0 ⊢
    rw [h0]
    simp

-- Exact dimension of `basisPrefixSpan b k`: `k.val + 1`.
private theorem finrank_basisPrefixSpan {d m : Nat}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin d))) (k : Fin m) :
    Module.finrank ℝ (basisPrefixSpan b k) = k.val + 1 := by
  have hli : LinearIndependent ℝ (fun i : {i : Fin m // i ≤ k} => b i.1) :=
    b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [basisPrefixSpan, finrank_span_eq_card hli]
  have heq : Fintype.card {i : Fin m // i ≤ k} = (Finset.range (k.val + 1)).card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    · intro a _ b _ hab; exact Fin.ext hab
    · intro v hv
      have hv' := Finset.mem_range.mp hv
      have hk_lt : k.val < m := k.isLt
      exact ⟨⟨v, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp only; omega)⟩, rfl⟩
  rw [heq, Finset.card_range]

-- Exact dimension of `basisSuffixSpan b k`: `m - k.val`.
private theorem finrank_basisSuffixSpan {d m : Nat}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin d))) (k : Fin m) :
    Module.finrank ℝ (basisSuffixSpan b k) = m - k.val := by
  have hli : LinearIndependent ℝ (fun i : {i : Fin m // k ≤ i} => b i.1) :=
    b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [basisSuffixSpan, finrank_span_eq_card hli]
  have heq : Fintype.card {i : Fin m // k ≤ i} = (Finset.Ico k.val m).card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
      exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro v hv
      have hv' := Finset.mem_Ico.mp hv
      exact ⟨⟨v, hv'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr hv'.1⟩, rfl⟩
  rw [heq, Nat.card_Ico]

-- Subspace intersection witness whenever `finrank U + finrank W > d`.
private theorem exists_nonzero_inter_of_finrank_gt {d : Nat}
    (U W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hgt : d < Module.finrank ℝ U + Module.finrank ℝ W) :
    ∃ x : EuclideanSpace ℝ (Fin d), x ≠ 0 ∧ x ∈ U ∧ x ∈ W := by
  have hle : Module.finrank ℝ ↥(U ⊔ W) ≤ d := by
    calc
      Module.finrank ℝ ↥(U ⊔ W) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
      _ = d := finrank_euclideanSpace_fin
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hinf_pos : 0 < Module.finrank ℝ ↥(U ⊓ W) := by omega
  have hne : (U ⊓ W) ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, hx0, hx.1, hx.2⟩

/-- **Rank-1 PSD Cauchy Interlacing Theorem (`hermitian_add_rankOne_interlacing`):**
Adding a rank-1 positive semidefinite outer product `v vᵀ` to a real symmetric matrix `B` gives
`M = B + v vᵀ` whose sorted eigenvalues interlace those of `B`:
`λ_k(B) ≤ λ_k(M)` for every `k` and `λ_{k+1}(M) ≤ λ_k(B)` for every `k + 1 < d`. -/
theorem hermitian_add_rankOne_interlacing {d : Nat}
    (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsHermitian) (v : Fin d → ℝ) :
    let hM : (B + rankOneVec v).IsHermitian := hB.add (isHermitian_rankOneVec v)
    (∀ k : Fin (Fintype.card (Fin d)), hB.eigenvalues₀ k ≤ hM.eigenvalues₀ k) ∧
    (∀ (k : Nat) (hk : k + 1 < Fintype.card (Fin d)),
      hM.eigenvalues₀ ⟨k + 1, hk⟩ ≤ hB.eigenvalues₀ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  intro hM
  let M := B + rankOneVec v
  let hTB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  let hTM := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let u := hTB.eigenvectorBasis finrank_euclideanSpace
  let w := hTM.eigenvectorBasis finrank_euclideanSpace
  have hquad : ∀ x : EuclideanSpace ℝ (Fin d),
      inner ℝ x (Matrix.toEuclideanLin M x) =
        inner ℝ x (Matrix.toEuclideanLin B x) + (dotProduct v x.ofLp) ^ 2 := by
    intro x
    change inner ℝ x (Matrix.toLpLin 2 2 M x) =
      inner ℝ x (Matrix.toLpLin 2 2 B x) + (dotProduct v x.ofLp) ^ 2
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
    dsimp only [M]
    rw [Matrix.add_mulVec, add_dotProduct, dotProduct_comm (rankOneVec v *ᵥ x.ofLp) x.ofLp,
      dotProduct_mulVec_rankOneVec]
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  constructor
  · intro k
    have hk_lt : k.val < Fintype.card (Fin d) := k.isLt
    have hgt : d < Module.finrank ℝ (basisPrefixSpan u k) + Module.finrank ℝ (basisSuffixSpan w k) := by
      rw [finrank_basisPrefixSpan u k, finrank_basisSuffixSpan w k]
      omega
    obtain ⟨x, hx0, hxU, hxW⟩ := exists_nonzero_inter_of_finrank_gt _ _ hgt
    have hn_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have h1 := rayleigh_ge_of_mem_basisPrefixSpan B hB k hxU
    have h2 := rayleigh_le_of_mem_basisSuffixSpan M hM k hxW
    have hq := hquad x
    have hsq : 0 ≤ (dotProduct v x.ofLp) ^ 2 := sq_nonneg _
    have hmul : hB.eigenvalues₀ k * ‖x‖ ^ 2 ≤ hM.eigenvalues₀ k * ‖x‖ ^ 2 := by linarith
    exact (mul_le_mul_iff_of_pos_right hn_pos).mp hmul
  · intro k hk
    have hk0 : k < Fintype.card (Fin d) := Nat.lt_of_succ_lt hk
    let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      { toFun := fun x => dotProduct v x.ofLp
        map_add' := fun x y => by simp [dotProduct_add]
        map_smul' := fun c x => by simp [dotProduct_smul, smul_eq_mul] }
    let W := basisPrefixSpan w ⟨k + 1, hk⟩
    let φW := φ.domRestrict W
    have hrank : Module.finrank ℝ (LinearMap.range φW) + Module.finrank ℝ (LinearMap.ker φW) =
        Module.finrank ℝ W := LinearMap.finrank_range_add_finrank_ker φW
    have hrange_le : Module.finrank ℝ (LinearMap.range φW) ≤ 1 := by
      calc
        Module.finrank ℝ (LinearMap.range φW) ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
        _ = 1 := Module.finrank_self ℝ
    have hW_dim : Module.finrank ℝ W = k + 2 := by
      simpa [W] using finrank_basisPrefixSpan w ⟨k + 1, hk⟩
    let W0 := (LinearMap.ker φW).map W.subtype
    have hW0_dim : Module.finrank ℝ W0 = Module.finrank ℝ (LinearMap.ker φW) :=
      Submodule.finrank_map_subtype_eq W _
    have hW0_ge : k + 1 ≤ Module.finrank ℝ W0 := by omega
    have hgt : d < Module.finrank ℝ W0 + Module.finrank ℝ (basisSuffixSpan u ⟨k, hk0⟩) := by
      rw [finrank_basisSuffixSpan u ⟨k, hk0⟩]
      dsimp only
      omega
    obtain ⟨x, hx0, hxW0, hxU⟩ := exists_nonzero_inter_of_finrank_gt _ _ hgt
    obtain ⟨⟨y, hyW⟩, hy_ker, hy_eq⟩ := hxW0
    have hx_memW : x ∈ W := by simpa [← hy_eq] using hyW
    have hx_ker : dotProduct v x.ofLp = 0 := by
      have h0 : φW ⟨y, hyW⟩ = 0 := hy_ker
      simpa [φW, φ, ← hy_eq] using h0
    have hn_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have h1 := rayleigh_ge_of_mem_basisPrefixSpan M hM ⟨k + 1, hk⟩ hx_memW
    have h2 := rayleigh_le_of_mem_basisSuffixSpan B hB ⟨k, hk0⟩ hxU
    have hq := hquad x
    rw [hx_ker] at hq
    have hmul : hM.eigenvalues₀ ⟨k + 1, hk⟩ * ‖x‖ ^ 2 ≤ hB.eigenvalues₀ ⟨k, hk0⟩ * ‖x‖ ^ 2 := by
      linarith
    exact (mul_le_mul_iff_of_pos_right hn_pos).mp hmul
/-- Hermite-normalized matching polynomial `μ_G(x) = ∑_M (-1)^|M| x^{n - 2|M|}` in `ℚ[X]`. -/
noncomputable def hermiteMatchingPolyQ {n : Nat} (G : SimpleGraphSpec n) : Polynomial ℚ :=
  ∑ M ∈ matchingsOn G Finset.univ,
    Polynomial.C ((-1 : ℚ) ^ M.card) * Polynomial.X ^ (n - 2 * M.card)

/-- Evaluating `(hermiteMatchingPolyQ G).map (algebraMap ℚ ℂ)` at `x : ℂ` recovers
`hermiteMatchingEval G Finset.univ x` from `PNP.HeilmannLiebMatchingsAndHardcoreFPTAS`. -/
theorem hermiteMatchingPolyQ_eval_C {n : Nat} (G : SimpleGraphSpec n) (x : ℂ) :
    ((hermiteMatchingPolyQ G).map (algebraMap ℚ ℂ)).eval x =
      hermiteMatchingEval G Finset.univ x := by
  unfold hermiteMatchingPolyQ hermiteMatchingEval
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun M _ => ?_
  simp [Finset.card_univ]

/-- `hermiteMatchingPolyQ G` is monic of exact degree `n`. -/
theorem hermiteMatchingPolyQ_monic_natDegree {n : Nat} (G : SimpleGraphSpec n) :
    (hermiteMatchingPolyQ G).Monic ∧ (hermiteMatchingPolyQ G).natDegree = n := by
  have hdeg_le : (hermiteMatchingPolyQ G).natDegree ≤ n := by
    unfold hermiteMatchingPolyQ
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun M _ => ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (Polynomial.natDegree_X_pow_le _) (Nat.sub_le n _))
  have hc : (hermiteMatchingPolyQ G).coeff n = 1 := by
    unfold hermiteMatchingPolyQ
    rw [Polynomial.finsetSum_coeff]
    have hcoeff_each : ∀ M ∈ matchingsOn G Finset.univ,
        (Polynomial.C ((-1 : ℚ) ^ M.card) * Polynomial.X ^ (n - 2 * M.card)).coeff n =
          if M = ∅ then 1 else 0 := fun M hM => by
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases he : M = ∅
      · subst he; simp
      · have hpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
        have hlt : n - 2 * M.card ≠ n := by
          have h2 := two_mul_card_le_of_mem_matchingsOn hM
          simp only [Finset.card_univ, Fintype.card_fin] at h2
          omega
        simp [he, hlt.symm]
    rw [Finset.sum_congr rfl hcoeff_each, Finset.sum_ite_eq']
    simp [empty_mem_matchingsOn G Finset.univ]
  have hnd : (hermiteMatchingPolyQ G).natDegree = n :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))
  refine ⟨?_, hnd⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd]
  exact hc

/-- **Heilmann–Lieb Hermite Matching Bound & Real-Rootedness (`hermiteMatchingPolyQ_real_roots_and_bound`):**
For every `Δ ≥ 2` and `G : SimpleGraphSpec n` with `HasMaxDeg G Δ`, every complex root `x` of
`μ_G(x)` is real (`x.im = 0`) and satisfies `|x.re| ≤ 2 √(Δ - 1)`, and `μ_G` splits over `ℝ`
with `∀ x : ℝ, 2 √(Δ - 1) < x → 0 < eval x (μ_G)`. -/
theorem hermiteMatchingPolyQ_real_roots_and_bound {n Δ : Nat} (hΔ : 2 ≤ Δ)
    (G : SimpleGraphSpec n) (hdeg : HasMaxDeg G Δ) :
    (∀ x : ℂ, ((hermiteMatchingPolyQ G).map (algebraMap ℚ ℂ)).eval x = 0 →
      x.im = 0 ∧ |x.re| ≤ 2 * Real.sqrt ((Δ : ℝ) - 1)) ∧
    ((hermiteMatchingPolyQ G).map (algebraMap ℚ ℝ)).Splits ∧
    (∀ x : ℝ, 2 * Real.sqrt ((Δ : ℝ) - 1) < x →
      0 < ((hermiteMatchingPolyQ G).map (algebraMap ℚ ℝ)).eval x) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hroot_spec : ∀ x : ℂ, ((hermiteMatchingPolyQ G).map (algebraMap ℚ ℂ)).eval x = 0 →
      x.im = 0 ∧ |x.re| ≤ 2 * Real.sqrt ((Δ : ℝ) - 1) := by
    intro x hx
    rw [hermiteMatchingPolyQ_eval_C] at hx
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨rfl, by simp only [Complex.zero_re, abs_zero]; positivity⟩
    · rw [hermiteMatchingEval_eq_pow_mul_matchingPolyOnC G Finset.univ hx0] at hx
      simp only [Finset.card_univ, Fintype.card_fin] at hx
      have hm0 : matchingPolyOnC G Finset.univ (-(x ^ 2)⁻¹) = 0 :=
        (mul_eq_zero.mp hx).resolve_left (pow_ne_zero n hx0)
      obtain ⟨hz_im, hz_re⟩ := heilmann_lieb_real_negative_roots G _ hm0
      have hx2_im : (x ^ 2).im = 0 := by
        have hinv : ((-(x ^ 2)⁻¹)⁻¹).im = 0 := by
          rw [Complex.inv_im, hz_im, neg_zero, zero_div]
        simpa [inv_inv, Complex.neg_im, neg_eq_zero] using hinv
      have hx2_re_pos : 0 < (x ^ 2).re := by
        have hns : 0 < Complex.normSq (-(x ^ 2)⁻¹) :=
          Complex.normSq_pos.mpr (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hx0)))
        have heq_neg : -(x ^ 2) = (((-(x ^ 2)⁻¹)⁻¹ : ℂ)) := by simp
        have hlt0 : (((-(x ^ 2)⁻¹)⁻¹ : ℂ)).re < 0 := by
          rw [Complex.inv_re]
          exact div_neg_of_neg_of_pos hz_re hns
        have hneg_re : (-(x ^ 2)).re < 0 := by rwa [← heq_neg] at hlt0
        simpa [Complex.neg_re, neg_lt_zero] using hneg_re
      have him0 : x.im = 0 := by
        have him2 : (x ^ 2).im = 2 * x.re * x.im := by simp [sq, Complex.mul_im]; ring
        have hre2 : (x ^ 2).re = x.re ^ 2 - x.im ^ 2 := by simp [sq, Complex.mul_re]
        rw [hx2_im] at him2
        rcases mul_eq_zero.mp him2.symm with h2re | him
        · have hre0 : x.re = 0 := (mul_eq_zero.mp h2re).resolve_left (by norm_num)
          rw [hre0] at hre2
          have : (x ^ 2).re ≤ 0 := by rw [hre2]; nlinarith
          linarith
        · exact him
      have hge_rad : heilmannLiebRadius Δ ≤ ‖-(x ^ 2)⁻¹‖ := by
        by_contra hlt
        exact (heilmann_lieb_bounded_deg_zeroFree hΔ G hdeg (lt_of_not_ge hlt) Finset.univ).1 hm0
      have hnorm_x : ‖-(x ^ 2)⁻¹‖ = (|x.re| ^ 2)⁻¹ := by
        have hx_real : x = (x.re : ℂ) := Complex.ext rfl him0
        rw [hx_real]
        simp [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_x, heilmannLiebRadius] at hge_rad
      have habs_pos : 0 < |x.re| ^ 2 := by
        have hre_ne : x.re ≠ 0 := fun h0 => hx0 (Complex.ext h0 him0)
        exact sq_pos_of_pos (abs_pos.mpr hre_ne)
      have hsq_le : |x.re| ^ 2 ≤ 4 * ((Δ : ℝ) - 1) := by
        have h4_pos : (0 : ℝ) < 4 * ((Δ : ℝ) - 1) := by positivity
        have hinv : (4 * ((Δ : ℝ) - 1))⁻¹ ≤ (|x.re| ^ 2)⁻¹ := by
          simpa [one_div] using hge_rad
        exact (inv_le_inv₀ h4_pos habs_pos).mp hinv
      have hsq_sqrt : (2 * Real.sqrt ((Δ : ℝ) - 1)) ^ 2 = 4 * ((Δ : ℝ) - 1) := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hΔ_pos)]; ring
      have hsqrt_le : |x.re| ≤ 2 * Real.sqrt ((Δ : ℝ) - 1) := by
        nlinarith [abs_nonneg x.re, Real.sqrt_nonneg ((Δ : ℝ) - 1)]
      exact ⟨him0, hsqrt_le⟩
  let pR : Polynomial ℝ := (hermiteMatchingPolyQ G).map (algebraMap ℚ ℝ)
  have hpR_mon : pR.Monic := (hermiteMatchingPolyQ_monic_natDegree G).1.map (algebraMap ℚ ℝ)
  have hpC_eq : pR.map (algebraMap ℝ ℂ) = (hermiteMatchingPolyQ G).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  have hno_nonreal : ∀ z : ℂ, (pR.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 := fun z hz => by
    rw [hpC_eq] at hz
    exact (hroot_spec z hz).1
  have hsplits_R : pR.Splits := real_splits_of_no_nonreal_roots pR hno_nonreal
  refine ⟨hroot_spec, hsplits_R, ?_⟩
  intro x hx_gt
  have hno_root : ∀ y : ℝ, 2 * Real.sqrt ((Δ : ℝ) - 1) < y → pR.eval y ≠ 0 := by
    intro y hy hev
    have hevC : ((hermiteMatchingPolyQ G).map (algebraMap ℚ ℂ)).eval (y : ℂ) = 0 := by
      rw [← hpC_eq, Polynomial.eval_map_algebraMap]
      change Polynomial.aeval (algebraMap ℝ ℂ y) pR = 0
      rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hev, map_zero]
    have hbd := (hroot_spec (y : ℂ) hevC).2
    simp only [Complex.ofReal_re] at hbd
    have hle : y ≤ |y| := le_abs_self y
    linarith
  have hev_prod := congrArg (Polynomial.eval x) hsplits_R.eq_prod_roots
  rw [hpR_mon.leadingCoeff, map_one, one_mul, Polynomial.eval_multiset_prod,
    Multiset.map_map] at hev_prod
  rw [hev_prod]
  refine Multiset.prod_pos fun t ht => ?_
  simp only [Multiset.mem_map, Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at ht
  rcases ht with ⟨rt, hrt, rfl⟩
  have hrt_le : rt ≤ 2 * Real.sqrt ((Δ : ℝ) - 1) := by
    by_contra hgt
    exact hno_root rt (lt_of_not_ge hgt) (Polynomial.isRoot_of_mem_roots hrt)
  linarith

/-- Active undirected edges of `G : SimpleGraphSpec n`. -/
abbrev GraphEdge {n : Nat} (G : SimpleGraphSpec n) :=
  { e : UndirEdge n // G.adj e.1.1 e.1.2 = true }

/-- Distinct endpoints follow immediately from irreflexivity of `G.adj`. -/
theorem graph_ne_of_adj {n : Nat} {G : SimpleGraphSpec n} {u v : Fin n}
    (h : G.adj u v = true) : u ≠ v := by
  intro rfl
  have hirr := G.irrefl u
  simp [h] at hirr

-- Symmetry of `G.adj` as a direct forward implication on `G.adj u v = true`.
private theorem graph_adj_symm {n : Nat} {G : SimpleGraphSpec n} {u v : Fin n}
    (h : G.adj u v = true) : G.adj v u = true := by
  rwa [G.symm]

/-- Construct the canonical `GraphEdge G` for any adjacent pair `(u, v)`. -/
def edgeOfAdj {n : Nat} {G : SimpleGraphSpec n} {u v : Fin n}
    (h : G.adj u v = true) : GraphEdge G :=
  ⟨mkUndirEdge u v (graph_ne_of_adj h), by
    unfold mkUndirEdge
    split_ifs with hlt
    · exact h
    · exact graph_adj_symm h⟩

/-- Symmetry of `edgeOfAdj`: swapping `(u, v)` yields the exact same `GraphEdge G`. -/
theorem edgeOfAdj_symm {n : Nat} {G : SimpleGraphSpec n} {u v : Fin n}
    (h : G.adj u v = true) :
    edgeOfAdj (graph_adj_symm h) = edgeOfAdj h := by
  apply Subtype.ext
  exact mkUndirEdge_symm v u (graph_ne_of_adj h).symm

/-- `edgeOfAdj` on an existing `e : GraphEdge G` recovers `e`. -/
@[simp] theorem edgeOfAdj_val {n : Nat} {G : SimpleGraphSpec n} (e : GraphEdge G) :
    edgeOfAdj e.property = e := by
  apply Subtype.ext
  exact mkUndirEdge_endpoints e.1

/-- Signed adjacency matrix `A_s` associated with edge signing `s : GraphEdge G → Bool`. -/
def signedAdjMatrix {n : Nat} (G : SimpleGraphSpec n) (s : GraphEdge G → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v =>
    if h : G.adj u v = true then (if s (edgeOfAdj h) then 1 else -1) else 0

/-- Every signed adjacency matrix `signedAdjMatrix G s` is real symmetric (Hermitian). -/
theorem isHermitian_signedAdjMatrix {n : Nat} (G : SimpleGraphSpec n) (s : GraphEdge G → Bool) :
    (signedAdjMatrix G s).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, signedAdjMatrix, Matrix.of_apply, star_trivial]
  by_cases hvu : G.adj v u = true
  · have huv : G.adj u v = true := graph_adj_symm hvu
    simp only [hvu, huv, ↓reduceDIte]
    rw [← edgeOfAdj_symm hvu]
  · have huv : ¬ (G.adj u v = true) := fun h => hvu (graph_adj_symm h)
    simp [hvu, huv]

/-- Diagonal `±1` bipartition reflection matrix `J = diag(±1)`. -/
def bipartFlipMatrix {n : Nat} (isLeft : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun v => if isLeft v then 1 else -1

/-- **Bipartite Signed Spectral Symmetry (`signed_adj_bipartite_symmetric_spectrum`):**
If `G` is bipartite with partition `isLeft`, then `J * A_s * J = -A_s` and hence
`charpoly (signedAdjMatrix G s)` is symmetric under `x ↦ -x`:
`(-1)^n * charpoly(A_s)(-x) = charpoly(A_s)(x)` (spectrum is symmetric around `0`). -/
theorem signed_adj_bipartite_symmetric_spectrum {n : Nat} (G : SimpleGraphSpec n)
    (isLeft : Fin n → Bool) (hbip : ∀ u v, G.adj u v = true → isLeft u ≠ isLeft v)
    (s : GraphEdge G → Bool) :
    bipartFlipMatrix isLeft * signedAdjMatrix G s * bipartFlipMatrix isLeft =
      -(signedAdjMatrix G s) ∧
    ∀ x : ℝ, (-1 : ℝ) ^ n * (signedAdjMatrix G s).charpoly.eval (-x) =
      (signedAdjMatrix G s).charpoly.eval x := by
  have hJ_sq : bipartFlipMatrix isLeft * bipartFlipMatrix isLeft = 1 := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [bipartFlipMatrix]; cases isLeft u <;> norm_num
    · simp [bipartFlipMatrix, huv]
  have hconj : bipartFlipMatrix isLeft * signedAdjMatrix G s * bipartFlipMatrix isLeft =
      -(signedAdjMatrix G s) := by
    ext u v
    simp only [Matrix.mul_apply, bipartFlipMatrix, Matrix.diagonal_apply, signedAdjMatrix,
      Matrix.neg_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single u]
      · by_cases huv : G.adj u v = true
        · have hne : isLeft u ≠ isLeft v := hbip u v huv
          simp only [huv, ↓reduceDIte]
          cases hu : isLeft u <;> cases hv : isLeft v
          · exact absurd (hu.trans hv.symm) hne
          · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
          · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
          · exact absurd (hu.trans hv.symm) hne
        · simp [huv]
      · intro k _ hku; simp [hku.symm]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    · intro k _ hkv; simp [hkv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  refine ⟨hconj, fun x => ?_⟩
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  have hJ_det : (bipartFlipMatrix isLeft).det ^ 2 = 1 := by
    rw [sq, ← Matrix.det_mul, hJ_sq, Matrix.det_one]
  have hconj_diff :
      bipartFlipMatrix isLeft * (Matrix.scalar (Fin n) x - signedAdjMatrix G s) *
        bipartFlipMatrix isLeft =
      -(Matrix.scalar (Fin n) (-x) - signedAdjMatrix G s) := by
    have hJ_comm : bipartFlipMatrix isLeft * Matrix.scalar (Fin n) x * bipartFlipMatrix isLeft =
        Matrix.scalar (Fin n) x := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.mul_apply, bipartFlipMatrix, Matrix.diagonal_apply, Matrix.scalar_apply]
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (by simp),
          Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
        simp only [↓reduceIte]
        cases isLeft i <;> norm_num
      · simp only [Matrix.mul_apply, bipartFlipMatrix, Matrix.diagonal_apply, Matrix.scalar_apply]
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp),
          Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (by simp)]
        simp [hij]
    rw [Matrix.mul_sub, Matrix.sub_mul, hJ_comm, hconj]
    ext i j
    by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
  have hdet := congrArg Matrix.det hconj_diff
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ (bipartFlipMatrix isLeft).det, ← mul_assoc,
    ← sq, hJ_det, one_mul, Matrix.det_neg, Fintype.card_fin] at hdet
  exact hdet.symm

-- Involutive permutations on `Fin n` compatible with edges of `G`.
private abbrev InvolutiveAdjPerm {n : Nat} (G : SimpleGraphSpec n) :=
  { σ : Equiv.Perm (Fin n) // (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i → G.adj i (σ i) = true) }

-- Sign of any involutive permutation equals `(-1) ^ #{i | i < σ i}`.
private theorem involution_sign_eq {n : Nat} (σ : Equiv.Perm (Fin n))
    (hinv : ∀ i, σ (σ i) = i) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) =
      (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n => i < σ i)).card := by
  have haux : ∀ (m : Nat) (τ : Equiv.Perm (Fin n)), (∀ i, τ (τ i) = i) →
      (Finset.univ.filter (fun i : Fin n => i < τ i)).card = m →
      ((Equiv.Perm.sign τ : ℤ) : ℝ) = (-1 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
        intro τ hτ hc
        have hno : ∀ i : Fin n, ¬ (i < τ i) := fun i hi => by
          have hem := Finset.card_eq_zero.mp hc
          have hm : i ∈ Finset.univ.filter (fun j : Fin n => j < τ j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [hem] at hm
          exact Finset.notMem_empty i hm
        have hid : τ = 1 := by
          apply Equiv.ext
          intro i
          rcases lt_trichotomy i (τ i) with hlt | heq | hgt
          · exact absurd hlt (hno i)
          · exact heq.symm
          · have hlt' : τ i < τ (τ i) := by rwa [hτ i]
            exact absurd hlt' (hno (τ i))
        simp [hid]
    | succ m ih =>
        intro τ hτ hc
        have hpos : (Finset.univ.filter (fun i : Fin n => i < τ i)).Nonempty :=
          Finset.card_pos.mp (hc ▸ Nat.succ_pos m)
        obtain ⟨a, ha⟩ := hpos
        have ha_lt : a < τ a := (Finset.mem_filter.mp ha).2
        let b : Fin n := τ a
        have hab : a ≠ b := ne_of_lt ha_lt
        let τ' : Equiv.Perm (Fin n) := Equiv.swap a b * τ
        have hτ'_inv : ∀ i, τ' (τ' i) = i := fun i => by
          dsimp only [τ', Equiv.Perm.mul_apply]
          by_cases hia : i = a
          · rw [hia]; simp [b]
          · by_cases hib : i = b
            · rw [hib]; simp [b, hτ a]
            · have h1 : τ i ≠ a := fun h => hib (by dsimp only [b]; rw [← h, hτ i])
              have h2 : τ i ≠ b := fun h => hia (τ.injective h)
              simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hτ i,
                Equiv.swap_apply_of_ne_of_ne hia hib]
        have hfilt : Finset.univ.filter (fun i : Fin n => i < τ' i) =
            (Finset.univ.filter (fun i : Fin n => i < τ i)).erase a := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hia : i = a
          · have ha' : τ' a = a := by simp [τ', b]
            rw [hia]
            simp [ha']
          · by_cases hib : i = b
            · have hb' : τ' b = b := by simp [τ', b, hτ a]
              have hnb : ¬ (b < τ b) := by
                have : τ b = a := hτ a
                rw [this]; exact not_lt.mpr (le_of_lt ha_lt)
              rw [hib]
              simp [hb', hnb]
            · have h1 : τ i ≠ a := fun h => hib (by dsimp only [b]; rw [← h, hτ i])
              have h2 : τ i ≠ b := fun h => hia (τ.injective h)
              have heq : τ' i = τ i := by
                simp [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
              simp [heq, hia]
        have hc' : (Finset.univ.filter (fun i : Fin n => i < τ' i)).card = m := by
          rw [hfilt, Finset.card_erase_of_mem ha, hc]; omega
        have hih := ih τ' hτ'_inv hc'
        have hmul : τ = Equiv.swap a b * τ' := by
          simp [τ', ← mul_assoc, Equiv.swap_mul_self]
        rw [hmul, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
        simp [hih, pow_succ']
  exact haux _ σ hinv rfl

-- Forward map from `InvolutiveAdjPerm G` to `matchingsOn G Finset.univ`.
private def involPermToMatching {n : Nat} (G : SimpleGraphSpec n) (σ : InvolutiveAdjPerm G) :
    Finset (UndirEdge n) :=
  Finset.univ.filter (fun e : UndirEdge n => σ.1 e.1.1 = e.1.2)

private theorem involPermToMatching_mem {n : Nat} {G : SimpleGraphSpec n}
    (σ : InvolutiveAdjPerm G) : involPermToMatching G σ ∈ matchingsOn G Finset.univ := by
  rw [mem_matchingsOn]
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩
  · have heq : σ.1 e.1.1 = e.1.2 := (Finset.mem_filter.mp he).2
    have hne : σ.1 e.1.1 ≠ e.1.1 := by rw [heq]; exact ne_of_gt e.property
    exact ⟨heq ▸ σ.2.2 e.1.1 hne, Finset.mem_univ _, Finset.mem_univ _⟩
  · have h1 : σ.1 e₁.1.1 = e₁.1.2 := (Finset.mem_filter.mp he₁).2
    have h2 : σ.1 e₂.1.1 = e₂.1.2 := (Finset.mem_filter.mp he₂).2
    have h1r : σ.1 e₁.1.2 = e₁.1.1 := by rw [← h1]; exact σ.2.1 e₁.1.1
    have h2r : σ.1 e₂.1.2 = e₂.1.1 := by rw [← h2]; exact σ.2.1 e₂.1.1
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [edgeVerts, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    apply hne
    apply Subtype.ext
    rcases hv1 with rfl | rfl <;> rcases hv2 with h2v | h2v
    · exact Prod.ext h2v (h1.symm.trans (h2v ▸ h2))
    · have hc := h1.symm.trans (h2v ▸ h2r)
      exact absurd (lt_trans (h2v ▸ e₂.property) (hc ▸ e₁.property)) (lt_irrefl _)
    · have hc := h1r.symm.trans (h2v ▸ h2)
      exact absurd (lt_trans (hc ▸ e₁.property) (h2v ▸ e₂.property)) (lt_irrefl _)
    · exact Prod.ext (h1r.symm.trans (h2v ▸ h2r)) h2v

private theorem involPermToMatching_card {n : Nat} (G : SimpleGraphSpec n)
    (σ : InvolutiveAdjPerm G) :
    (involPermToMatching G σ).card = (Finset.univ.filter (fun i : Fin n => i < σ.1 i)).card := by
  refine Finset.card_bij (fun e _ => e.1.1) ?_ ?_ ?_
  · intro e he
    have heq : σ.1 e.1.1 = e.1.2 := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact e.property⟩
  · intro e₁ he₁ e₂ he₂ heq
    have h1 : σ.1 e₁.1.1 = e₁.1.2 := (Finset.mem_filter.mp he₁).2
    have h2 : σ.1 e₂.1.1 = e₂.1.2 := (Finset.mem_filter.mp he₂).2
    exact Subtype.ext (Prod.ext heq (by rw [← h1, ← h2, heq]))
  · intro i hi
    have hlt : i < σ.1 i := (Finset.mem_filter.mp hi).2
    exact ⟨⟨(i, σ.1 i), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

private theorem involPermToMatching_inj {n : Nat} (G : SimpleGraphSpec n) :
    Function.Injective (involPermToMatching G) := by
  intro σ₁ σ₂ heq
  apply Subtype.ext
  apply Equiv.ext
  intro i
  rcases lt_trichotomy i (σ₁.1 i) with hlt | hfix | hgt
  · have hm : ⟨(i, σ₁.1 i), hlt⟩ ∈ involPermToMatching G σ₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [heq] at hm
    exact (Finset.mem_filter.mp hm).2.symm
  · by_contra hne
    have hne' : i ≠ σ₂.1 i := fun h => hne (hfix.symm.trans h)
    rcases lt_or_gt_of_ne hne' with h2lt | h2gt
    · have hm : ⟨(i, σ₂.1 i), h2lt⟩ ∈ involPermToMatching G σ₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [← heq] at hm
      have h1 : σ₁.1 i = σ₂.1 i := (Finset.mem_filter.mp hm).2
      exact hne h1
    · have hm : ⟨(σ₂.1 i, i), h2gt⟩ ∈ involPermToMatching G σ₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ₂.2.1 i⟩
      rw [← heq] at hm
      have h1 : σ₁.1 (σ₂.1 i) = i := (Finset.mem_filter.mp hm).2
      have heq_s : σ₁.1 i = σ₂.1 i := (congrArg σ₁.1 h1.symm).trans (σ₁.2.1 (σ₂.1 i))
      exact hne heq_s
  · have hlt1 : σ₁.1 i < i := hgt
    have hm : ⟨(σ₁.1 i, i), hlt1⟩ ∈ involPermToMatching G σ₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ₁.2.1 i⟩
    rw [heq] at hm
    have h2 : σ₂.1 (σ₁.1 i) = i := (Finset.mem_filter.mp hm).2
    exact (σ₂.2.1 (σ₁.1 i)).symm.trans (congrArg σ₂.1 h2)

private theorem involPermToMatching_surj {n : Nat} (G : SimpleGraphSpec n)
    (M : Finset (UndirEdge n)) (hM : M ∈ matchingsOn G Finset.univ) :
    ∃ σ : InvolutiveAdjPerm G, involPermToMatching G σ = M := by
  induction M using Finset.induction with
  | empty =>
      refine ⟨⟨1, fun _ => rfl, fun i hi => absurd rfl hi⟩, ?_⟩
      ext e
      simp only [involPermToMatching, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      exact ne_of_lt e.property
  | @insert e M' he_not ih =>
      have hM' : M' ∈ matchingsOn G Finset.univ := by
        rw [mem_matchingsOn] at hM ⊢
        exact ⟨fun x hx => hM.1 x (Finset.mem_insert_of_mem hx),
          fun x hx y hy hxy => hM.2 x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy⟩
      obtain ⟨σ', hσ'⟩ := ih hM'
      have he_disj : ∀ e' ∈ M', Disjoint (edgeVerts e) (edgeVerts e') := fun e' he' =>
        (mem_matchingsOn.mp hM).2 e (Finset.mem_insert_self e M') e'
          (Finset.mem_insert_of_mem he') (fun h => he_not (h ▸ he'))
      have hfix : ∀ v ∈ edgeVerts e, σ'.1 v = v := fun v hv => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hm : ⟨(σ'.1 v, v), hlt⟩ ∈ involPermToMatching G σ' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ'.2.1 v⟩
          rw [hσ'] at hm
          have hd := he_disj ⟨(σ'.1 v, v), hlt⟩ hm
          exact (Finset.disjoint_left.mp hd) hv (by simp [edgeVerts])
        · have hm : ⟨(v, σ'.1 v), hgt⟩ ∈ involPermToMatching G σ' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          rw [hσ'] at hm
          have hd := he_disj ⟨(v, σ'.1 v), hgt⟩ hm
          exact (Finset.disjoint_left.mp hd) hv (by simp [edgeVerts])
      have hfe1 : σ'.1 e.1.1 = e.1.1 := hfix e.1.1 (by simp [edgeVerts])
      have hfe2 : σ'.1 e.1.2 = e.1.2 := hfix e.1.2 (by simp [edgeVerts])
      have he_adj : G.adj e.1.1 e.1.2 = true :=
        ((mem_matchingsOn.mp hM).1 e (Finset.mem_insert_self e M')).1
      let τ := Equiv.swap e.1.1 e.1.2
      let σ : Equiv.Perm (Fin n) := τ * σ'.1
      have hσ_inv : ∀ i, σ (σ i) = i := fun i => by
        dsimp only [σ, τ, Equiv.Perm.mul_apply]
        by_cases hi1 : i = e.1.1
        · rw [hi1]; simp [hfe1, hfe2]
        · by_cases hi2 : i = e.1.2
          · rw [hi2]; simp [hfe1, hfe2]
          · have h1 : σ'.1 i ≠ e.1.1 := fun h => hi1 (by rw [← hfe1] at h; exact σ'.1.injective h)
            have h2 : σ'.1 i ≠ e.1.2 := fun h => hi2 (by rw [← hfe2] at h; exact σ'.1.injective h)
            simp [Equiv.swap_apply_of_ne_of_ne h1 h2, σ'.2.1 i,
              Equiv.swap_apply_of_ne_of_ne hi1 hi2]
      have hσ_adj : ∀ i, σ i ≠ i → G.adj i (σ i) = true := fun i hne => by
        dsimp only [σ, τ, Equiv.Perm.mul_apply] at hne ⊢
        by_cases hi1 : i = e.1.1
        · rw [hi1] at hne ⊢; simpa [hfe1] using he_adj
        · by_cases hi2 : i = e.1.2
          · rw [hi2] at hne ⊢; simpa [hfe2] using graph_adj_symm he_adj
          · have h1 : σ'.1 i ≠ e.1.1 := fun h => hi1 (by rw [← hfe1] at h; exact σ'.1.injective h)
            have h2 : σ'.1 i ≠ e.1.2 := fun h => hi2 (by rw [← hfe2] at h; exact σ'.1.injective h)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hne
            exact σ'.2.2 i hne
      refine ⟨⟨σ, hσ_inv, hσ_adj⟩, ?_⟩
      ext f
      simp only [involPermToMatching, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      by_cases hfe : f = e
      · subst hfe
        simp [σ, τ, Equiv.Perm.mul_apply, hfe1]
      · have hne1 : f.1.1 ≠ e.1.1 ∨ f.1.2 ≠ e.1.2 := by
          by_contra hall
          push Not at hall
          exact hfe (Subtype.ext (Prod.ext hall.1 hall.2))
        have heq_f : f ∈ M' ↔ σ'.1 f.1.1 = f.1.2 := by
          rw [← hσ']
          simp [involPermToMatching]
        constructor
        · intro hsf
          have hσf : τ (σ'.1 f.1.1) = f.1.2 := hsf
          by_cases hf1 : f.1.1 = e.1.1
          · have : τ (σ'.1 f.1.1) = e.1.2 := by rw [hf1, hfe1]; simp [τ]
            rw [this] at hσf
            exact absurd (Subtype.ext (Prod.ext hf1 hσf.symm)) hfe
          · by_cases hf2 : f.1.1 = e.1.2
            · have : τ (σ'.1 f.1.1) = e.1.1 := by rw [hf2, hfe2]; simp [τ]
              rw [this] at hσf
              have : e.1.2 < f.1.2 := by rw [← hf2]; exact f.property
              have : f.1.2 < e.1.2 := by rw [← hσf]; exact e.property
              omega
            · have h1 : σ'.1 f.1.1 ≠ e.1.1 := fun h => hf1 (by rw [← hfe1] at h; exact σ'.1.injective h)
              have h2 : σ'.1 f.1.1 ≠ e.1.2 := fun h => hf2 (by rw [← hfe2] at h; exact σ'.1.injective h)
              rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hσf
              exact Or.inr (heq_f.mpr hσf)
        · rintro (rfl | hfM)
          · exact absurd rfl hfe
          · have hdis := Finset.disjoint_left.mp (he_disj f hfM)
            have hf11 : f.1.1 ≠ e.1.1 := fun h =>
              hdis (a := f.1.1) (by simp [edgeVerts, h]) (by simp [edgeVerts])
            have hf12 : f.1.1 ≠ e.1.2 := fun h =>
              hdis (a := f.1.1) (by simp [edgeVerts, h]) (by simp [edgeVerts])
            have h1 : σ'.1 f.1.1 ≠ e.1.1 := fun h => hf11 (by rw [← hfe1] at h; exact σ'.1.injective h)
            have h2 : σ'.1 f.1.1 ≠ e.1.2 := fun h => hf12 (by rw [← hfe2] at h; exact σ'.1.injective h)
            simp only [σ, τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
            exact heq_f.mp hfM

/-- **Godsil–Gutman / Marcus–Spielman–Srivastava Signed Matching Identity
(`expected_signed_adj_charpoly_eq_hermiteMatching`):**
For any finite simple graph `G : SimpleGraphSpec n`, the uniform average of the characteristic
polynomial `det(x I - A_s)` over all `2^|E(G)|` edge signings equals the Hermite-normalized
matching polynomial `μ_G(x)`. -/
theorem expected_signed_adj_charpoly_eq_hermiteMatching {n : Nat} (G : SimpleGraphSpec n) :
    ((1 : ℝ) / (2 : ℝ) ^ Fintype.card (GraphEdge G)) •
      (∑ s : GraphEdge G → Bool, (signedAdjMatrix G s).charpoly) =
      (hermiteMatchingPolyQ G).map (algebraMap ℚ ℝ) := by
  have hev : ∀ x : ℝ,
      ∑ s : GraphEdge G → Bool, (signedAdjMatrix G s).charpoly.eval x =
        (2 : ℝ) ^ Fintype.card (GraphEdge G) *
          ((hermiteMatchingPolyQ G).map (algebraMap ℚ ℝ)).eval x := by
    intro x
    have hdet_sum : ∑ s : GraphEdge G → Bool, (signedAdjMatrix G s).charpoly.eval x =
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ s : GraphEdge G → Bool, ∏ i : Fin n,
            (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ i) i := by
      simp_rw [Matrix.eval_charpoly, Matrix.det_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hdet_sum]
    have hnon_inv : ∀ σ : Equiv.Perm (Fin n),
        ¬ ((∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i → G.adj i (σ i) = true)) →
        ∑ s : GraphEdge G → Bool, ∏ i : Fin n,
          (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ i) i = 0 := by
      intro σ hnot
      by_cases hadj : ∀ i, σ i ≠ i → G.adj i (σ i) = true
      · have hnot_inv : ¬ ∀ i, σ (σ i) = i := fun hi => hnot ⟨hi, hadj⟩
        push Not at hnot_inv
        obtain ⟨i₀, hi₀⟩ := hnot_inv
        let j₀ := σ i₀
        have hij0 : i₀ ≠ j₀ := by
          intro heq
          have hsi0 : σ i₀ = i₀ := heq.symm
          exact hi₀ (by rw [hsi0, hsi0])
        have hj0_i0 : σ j₀ ≠ i₀ := hi₀
        have hadj0 : G.adj i₀ j₀ = true := hadj i₀ hij0.symm
        let e₀ : GraphEdge G := edgeOfAdj hadj0
        let S_t := (Finset.univ : Finset (GraphEdge G → Bool)).filter (fun s => s e₀ = true)
        let S_f := (Finset.univ : Finset (GraphEdge G → Bool)).filter (fun s => s e₀ = false)
        have hdisj : Disjoint S_t S_f := Finset.disjoint_filter.mpr fun s _ h1 h2 => by simp_all
        have hunion : S_t ∪ S_f = Finset.univ := by
          ext s; simp only [S_t, S_f, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; cases s e₀ <;> simp
        let termS : (GraphEdge G → Bool) → ℝ := fun s =>
          ∏ i : Fin n, (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ i) i
        have hflip : ∀ s, termS (Function.update s e₀ (!s e₀)) = -termS s := fun s => by
          let s' := Function.update s e₀ (!s e₀)
          have hpair : ∀ i : Fin n, i ≠ i₀ →
              (Matrix.scalar (Fin n) x - signedAdjMatrix G s') (σ i) i =
                (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ i) i := fun i hne_i0 => by
            by_cases hfix : σ i = i
            · simp [hfix, signedAdjMatrix, G.irrefl]
            · simp only [Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply_ne _ hfix, zero_sub,
                signedAdjMatrix, Matrix.of_apply, neg_inj]
              have h_adj : G.adj (σ i) i = true := graph_adj_symm (hadj i hfix)
              simp only [h_adj, ↓reduceDIte]
              have he_ne : edgeOfAdj h_adj ≠ e₀ := by
                intro heq
                have heq1 := congrArg Subtype.val heq
                have hpts : ({σ i, i} : Finset (Fin n)) = {i₀, j₀} := by
                  have hev1 : edgeVerts (edgeOfAdj h_adj).1 = {σ i, i} := by
                    simp only [edgeOfAdj, edgeVerts, mkUndirEdge]
                    split_ifs <;> ext z <;> simp [or_comm]
                  have hev2 : edgeVerts e₀.1 = {i₀, j₀} := by
                    simp only [e₀, edgeOfAdj, edgeVerts, mkUndirEdge]
                    split_ifs <;> ext z <;> simp [or_comm]
                  rw [← hev1, heq1, hev2]
                have hmem : i ∈ ({i₀, j₀} : Finset (Fin n)) := hpts ▸ (by simp)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with rfl | h_ij
                · exact hne_i0 rfl
                · have hmem2 : σ i ∈ ({i₀, j₀} : Finset (Fin n)) := hpts ▸ (by simp)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
                  rcases hmem2 with hsi | hsj
                  · exact hj0_i0 (by rwa [← h_ij])
                  · exact hfix (by rw [hsj, h_ij])
              have hup : s' (edgeOfAdj h_adj) = s (edgeOfAdj h_adj) :=
                Function.update_of_ne he_ne (!s e₀) s
              rw [hup]
          have hneg0 : (Matrix.scalar (Fin n) x - signedAdjMatrix G s') (σ i₀) i₀ =
              -((Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ i₀) i₀) := by
            have hji : G.adj j₀ i₀ = true := graph_adj_symm hadj0
            have h_sym : edgeOfAdj hji = e₀ := edgeOfAdj_symm hadj0
            simp only [Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply_ne _ hij0.symm,
              zero_sub, signedAdjMatrix, Matrix.of_apply, j₀, hji, ↓reduceDIte, h_sym]
            have hup : s' e₀ = !s e₀ := Function.update_self e₀ (!s e₀) s
            rw [hup]
            cases s e₀ <;> simp
          dsimp only [termS]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hneg0]
          have hrest : ∏ i ∈ Finset.univ.erase i₀,
              (Matrix.scalar (Fin n) x - signedAdjMatrix G s') (σ i) i =
              ∏ i ∈ Finset.univ.erase i₀,
                (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ i) i :=
            Finset.prod_congr rfl fun i hi => hpair i (Finset.mem_erase.mp hi).1
          rw [hrest]; ring
        have hbij : ∑ s ∈ S_f, termS s = ∑ s ∈ S_t, termS (Function.update s e₀ (!s e₀)) := by
          refine Finset.sum_bij (fun s _ => Function.update s e₀ (!s e₀)) ?_ ?_ ?_ ?_
          · intro s hs
            have hsf : s e₀ = false := (Finset.mem_filter.mp hs).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hsf]⟩
          · intro s₁ hs₁ s₂ hs₂ heq
            ext e
            by_cases he : e = e₀
            · subst he
              rw [(Finset.mem_filter.mp hs₁).2, (Finset.mem_filter.mp hs₂).2]
            · have := congrFun heq e
              simpa [Function.update_of_ne he] using this
          · intro s hs
            have hst : s e₀ = true := (Finset.mem_filter.mp hs).2
            refine ⟨Function.update s e₀ (!s e₀),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hst]⟩, ?_⟩
            ext e
            by_cases he : e = e₀
            · subst he; simp [hst]
            · simp [Function.update_of_ne he]
          · intro s hs
            have hsf : s e₀ = false := (Finset.mem_filter.mp hs).2
            have hback : Function.update (Function.update s e₀ (!s e₀)) e₀
                (!(Function.update s e₀ (!s e₀) e₀)) = s := by
              ext e; by_cases he : e = e₀
              · subst he; simp [hsf]
              · simp [Function.update_of_ne he]
            rw [hback]
        calc
          ∑ s : GraphEdge G → Bool, termS s
              = ∑ s ∈ S_t, termS s + ∑ s ∈ S_f, termS s := by
                rw [← hunion, Finset.sum_union hdisj]
          _ = ∑ s ∈ S_t, (termS s + termS (Function.update s e₀ (!s e₀))) := by
                rw [hbij, ← Finset.sum_add_distrib]
          _ = 0 := Finset.sum_eq_zero fun s _ => by rw [hflip s, add_neg_cancel]
      · push Not at hadj
        obtain ⟨i₀, hne, hnot_adj⟩ := hadj
        refine Finset.sum_eq_zero fun s _ => ?_
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        have hna : ¬ (G.adj (σ i₀) i₀ = true) := fun h => hnot_adj (graph_adj_symm h)
        simp [Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply_ne _ hne, signedAdjMatrix, hna]
    have hsplit_perm :
        (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ s : GraphEdge G → Bool, ∏ i : Fin n,
            (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ i) i) =
        ∑ σ : InvolutiveAdjPerm G, ((Equiv.Perm.sign σ.1 : ℤ) : ℝ) *
          ∑ s : GraphEdge G → Bool, ∏ i : Fin n,
            (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ.1 i) i := by
      let P_inv := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i → G.adj i (σ i) = true))
      have hsub : ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ s : GraphEdge G → Bool, ∏ i : Fin n,
            (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ i) i =
          ∑ σ ∈ P_inv, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ s : GraphEdge G → Bool, ∏ i : Fin n,
              (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ i) i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot => ?_
        have hnp : ¬ ((∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i → G.adj i (σ i) = true)) := fun h =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [hnon_inv σ hnp, mul_zero]
      rw [hsub]
      refine Finset.sum_bij (fun σ hσ => (⟨σ, (Finset.mem_filter.mp hσ).2⟩ : InvolutiveAdjPerm G))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact congrArg Subtype.val hab
      · intro σ _
        exact ⟨σ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩, rfl⟩
      · intro _ _ ; rfl
    have heach_inv : ∀ σ : InvolutiveAdjPerm G,
        ((Equiv.Perm.sign σ.1 : ℤ) : ℝ) *
          ∑ s : GraphEdge G → Bool, ∏ i : Fin n,
            (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ.1 i) i =
        (2 : ℝ) ^ Fintype.card (GraphEdge G) *
          ((-1 : ℝ) ^ (involPermToMatching G σ).card *
            x ^ (n - 2 * (involPermToMatching G σ).card)) := by
      intro σ
      let L := Finset.univ.filter (fun i : Fin n => i < σ.1 i)
      let R := Finset.univ.filter (fun i : Fin n => σ.1 i < i)
      let F := Finset.univ.filter (fun i : Fin n => σ.1 i = i)
      have hLR : Disjoint L R := Finset.disjoint_filter.mpr fun i _ h1 h2 => lt_asymm h1 h2
      have hLF : Disjoint L F := Finset.disjoint_filter.mpr fun i _ h1 h2 => ne_of_lt h1 h2.symm
      have hRF : Disjoint R F := Finset.disjoint_filter.mpr fun i _ h1 h2 => ne_of_gt h1 h2.symm
      have hLRF : Disjoint (L ∪ R) F := Finset.disjoint_union_left.mpr ⟨hLF, hRF⟩
      have huniv : L ∪ R ∪ F = Finset.univ := by
        ext i; simp only [L, R, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        rcases lt_trichotomy i (σ.1 i) with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h.symm
        · exact Or.inl (Or.inr h)
      have hcard_R : R.card = L.card := by
        refine Finset.card_bij (fun i _ => σ.1 i) ?_ ?_ ?_
        · intro i hi
          have hlt := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [σ.2.1 i]⟩
        · intro a _ b _ hab; exact σ.1.injective hab
        · intro j hj
          have hlt := (Finset.mem_filter.mp hj).2
          exact ⟨σ.1 j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [σ.2.1 j]⟩, σ.2.1 j⟩
      have hcard_F : F.card = n - 2 * L.card := by
        have hu := congrArg Finset.card huniv
        rw [Finset.card_union_of_disjoint hLRF, Finset.card_union_of_disjoint hLR,
          Finset.card_univ, Fintype.card_fin, hcard_R] at hu
        omega
      have hprod_s : ∀ s : GraphEdge G → Bool,
          ∏ i : Fin n, (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ.1 i) i =
            x ^ (n - 2 * L.card) := by
        intro s
        rw [← huniv, Finset.prod_union hLRF, Finset.prod_union hLR]
        have hF_prod : ∏ i ∈ F, (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ.1 i) i =
            x ^ (n - 2 * L.card) := by
          have heq : ∏ i ∈ F, (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ.1 i) i =
              ∏ _i ∈ F, x := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hf : σ.1 i = i := (Finset.mem_filter.mp hi).2
            simp [hf, signedAdjMatrix, G.irrefl]
          rw [heq, Finset.prod_const, hcard_F]
        have hR_prod : ∏ i ∈ R, (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ.1 i) i =
            ∏ i ∈ L, (Matrix.scalar (Fin n) x - signedAdjMatrix G s) i (σ.1 i) := by
          refine Finset.prod_bij (fun i _ => σ.1 i) ?_ ?_ ?_ ?_
          · intro i hi
            have hlt := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [σ.2.1 i]⟩
          · intro a _ b _ hab; exact σ.1.injective hab
          · intro j hj
            have hlt := (Finset.mem_filter.mp hj).2
            exact ⟨σ.1 j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [σ.2.1 j]⟩, σ.2.1 j⟩
          · intro i _ ; rw [σ.2.1 i]
        have hLR_prod : (∏ i ∈ L, (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ.1 i) i) *
            (∏ i ∈ R, (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ.1 i) i) = 1 := by
          rw [hR_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun i hi => ?_
          have hlt : i < σ.1 i := (Finset.mem_filter.mp hi).2
          have hne : σ.1 i ≠ i := ne_of_gt hlt
          have hadj_i : G.adj i (σ.1 i) = true := σ.2.2 i hne
          have hadj_si : G.adj (σ.1 i) i = true := graph_adj_symm hadj_i
          have hsym : (signedAdjMatrix G s) (σ.1 i) i = (signedAdjMatrix G s) i (σ.1 i) := by
            have hH := isHermitian_signedAdjMatrix G s
            have := congrFun (congrFun hH i) (σ.1 i)
            simpa [Matrix.conjTranspose_apply, star_trivial] using this
          have hpm : (signedAdjMatrix G s i (σ.1 i)) ^ 2 = 1 := by
            simp only [signedAdjMatrix, Matrix.of_apply, hadj_i, ↓reduceDIte]
            cases s (edgeOfAdj hadj_i) <;> norm_num
          simp only [Matrix.sub_apply, Matrix.scalar_apply, diagonal_apply_ne _ hne,
            diagonal_apply_ne _ hne.symm, zero_sub, hsym, ← sq]
          rw [neg_sq, hpm]
        rw [hLR_prod, one_mul, hF_prod]
      have hcard_s : (Finset.univ : Finset (GraphEdge G → Bool)).card =
          2 ^ Fintype.card (GraphEdge G) := by
        simp [Fintype.card_bool]
      have hsum_s : ∑ s : GraphEdge G → Bool, ∏ i : Fin n,
            (Matrix.scalar (Fin n) x - signedAdjMatrix G s) (σ.1 i) i =
          (2 : ℝ) ^ Fintype.card (GraphEdge G) * x ^ (n - 2 * L.card) := by
        simp_rw [hprod_s]
        rw [Finset.sum_const, hcard_s, nsmul_eq_mul]
        push_cast; rfl
      rw [hsum_s, involution_sign_eq σ.1 σ.2.1, ← involPermToMatching_card G σ]
      ring
    rw [hsplit_perm]
    simp_rw [heach_inv]
    rw [← Finset.mul_sum]
    congr 1
    have hmatch : ((hermiteMatchingPolyQ G).map (algebraMap ℚ ℝ)).eval x =
        ∑ M ∈ matchingsOn G Finset.univ, (-1 : ℝ) ^ M.card * x ^ (n - 2 * M.card) := by
      unfold hermiteMatchingPolyQ
      rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun M _ => ?_
      simp
    rw [hmatch]
    refine Finset.sum_bij (fun σ _ => involPermToMatching G σ) ?_ ?_ ?_ ?_
    · intro σ _; exact involPermToMatching_mem σ
    · intro σ₁ _ σ₂ _ heq; exact involPermToMatching_inj G heq
    · intro M hM
      obtain ⟨σ, hσ⟩ := involPermToMatching_surj G M hM
      exact ⟨σ, Finset.mem_univ _, hσ⟩
    · intro _ _; rfl
  exact Polynomial.funext fun x => by
    simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_finsetSum, hev x]
    have hpow_ne : (2 : ℝ) ^ Fintype.card (GraphEdge G) ≠ 0 := by positivity
    field_simp [hpow_ne]

private def stdBasisVec {n : Nat} (u : Fin n) : Fin n → ℝ :=
  fun i => if i = u then 1 else 0

private def edgeVecPlus {n : Nat} {G : SimpleGraphSpec n} (e : GraphEdge G) : Fin n → ℝ :=
  fun i => (if i = e.1.1.1 then 1 else 0) + (if i = e.1.1.2 then 1 else 0)

private def edgeVecMinus {n : Nat} {G : SimpleGraphSpec n} (e : GraphEdge G) : Fin n → ℝ :=
  fun i => (if i = e.1.1.1 then 1 else 0) - (if i = e.1.1.2 then 1 else 0)

private def edgeBaseLap {n m : Nat} {G : SimpleGraphSpec n} (eIdx : Fin m ≃ GraphEdge G) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin m, (rankOneVec (stdBasisVec (eIdx k).1.1.1) + rankOneVec (stdBasisVec (eIdx k).1.1.2))

private theorem isHermitian_edgeBaseLap {n m : Nat} {G : SimpleGraphSpec n}
    (eIdx : Fin m ≃ GraphEdge G) : (edgeBaseLap eIdx).IsHermitian := by
  unfold edgeBaseLap
  suffices H : ∀ S : Finset (Fin m), (∑ k ∈ S,
      (rankOneVec (stdBasisVec (eIdx k).1.1.1) + rankOneVec (stdBasisVec (eIdx k).1.1.2))).IsHermitian from
    H Finset.univ
  intro S
  induction S using Finset.induction with
  | empty => simp [Matrix.IsHermitian]
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk]
      exact ((isHermitian_rankOneVec _).add (isHermitian_rankOneVec _)).add ih

private theorem edgeBaseLap_sub_signedVecs {n m : Nat} {G : SimpleGraphSpec n}
    (eIdx : Fin m ≃ GraphEdge G) (σ : Fin m → Bool) :
    edgeBaseLap eIdx -
      ∑ k : Fin m, rankOneVec (if σ k then edgeVecMinus (eIdx k) else edgeVecPlus (eIdx k)) =
      signedAdjMatrix G (fun e => σ (eIdx.symm e)) := by
  have hterm : ∀ (k : Fin m) (u v : Fin n),
      (rankOneVec (stdBasisVec (eIdx k).1.1.1) u v + rankOneVec (stdBasisVec (eIdx k).1.1.2) u v -
        rankOneVec (if σ k then edgeVecMinus (eIdx k) else edgeVecPlus (eIdx k)) u v) =
      if (u = (eIdx k).1.1.1 ∧ v = (eIdx k).1.1.2) ∨ (u = (eIdx k).1.1.2 ∧ v = (eIdx k).1.1.1) then
        (if σ k then 1 else -1)
      else 0 := fun k u v => by
    have hne : (eIdx k).1.1.1 ≠ (eIdx k).1.1.2 := ne_of_lt (eIdx k).1.property
    by_cases hu1 : u = (eIdx k).1.1.1 <;> by_cases hu2 : u = (eIdx k).1.1.2 <;>
      by_cases hv1 : v = (eIdx k).1.1.1 <;> by_cases hv2 : v = (eIdx k).1.1.2 <;>
      cases σ k <;>
      simp [hu1, hu2, hv1, hv2, hne, hne.symm, rankOneVec, stdBasisVec, edgeVecMinus,
        edgeVecPlus]
  ext u v
  unfold edgeBaseLap
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.add_apply, signedAdjMatrix, Matrix.of_apply]
  rw [← Finset.sum_sub_distrib]
  simp_rw [hterm]
  by_cases huv : G.adj u v = true
  · simp only [huv, ↓reduceDIte]
    let k₀ : Fin m := eIdx.symm (edgeOfAdj huv)
    have heq_iff : ∀ k : Fin m,
        ((u = (eIdx k).1.1.1 ∧ v = (eIdx k).1.1.2) ∨ (u = (eIdx k).1.1.2 ∧ v = (eIdx k).1.1.1)) ↔
          k = k₀ := fun k => by
      constructor
      · intro hor
        apply eIdx.injective
        simp only [k₀, Equiv.apply_symm_apply]
        apply Subtype.ext
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hlt : (eIdx k).1.1.1 < (eIdx k).1.1.2 := (eIdx k).1.property
          exact Subtype.ext (by simp [edgeOfAdj, mkUndirEdge, hlt])
        · have hlt : (eIdx k).1.1.1 < (eIdx k).1.1.2 := (eIdx k).1.property
          have hnot : ¬ (eIdx k).1.1.2 < (eIdx k).1.1.1 := not_lt_of_gt hlt
          exact Subtype.ext (by simp [edgeOfAdj, mkUndirEdge, hnot])
      · intro hk
        subst hk
        simp only [k₀, Equiv.apply_symm_apply, edgeOfAdj, mkUndirEdge]
        split_ifs <;> simp
    have hsum : (∑ k : Fin m,
        if (u = (eIdx k).1.1.1 ∧ v = (eIdx k).1.1.2) ∨ (u = (eIdx k).1.1.2 ∧ v = (eIdx k).1.1.1) then
          (if σ k then (1 : ℝ) else -1) else 0) =
        ∑ k : Fin m, if k = k₀ then (if σ k then (1 : ℝ) else -1) else 0 :=
      Finset.sum_congr rfl fun k _ => by simp only [heq_iff k]
    rw [hsum, Finset.sum_ite_eq']
    simp [k₀]
  · simp only [huv]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnone : ¬ ((u = (eIdx k).1.1.1 ∧ v = (eIdx k).1.1.2) ∨
        (u = (eIdx k).1.1.2 ∧ v = (eIdx k).1.1.1)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact huv (eIdx k).property
      · exact huv (graph_adj_symm (eIdx k).property)
    simp [hnone]

/-- Weighted signed average characteristic polynomial over edge probabilities `p : GraphEdge G → ℝ`. -/
noncomputable def weightedSignedCharPoly {n : Nat} (G : SimpleGraphSpec n)
    (p : GraphEdge G → ℝ) : Polynomial ℝ :=
  ∑ s : GraphEdge G → Bool,
    (∏ e : GraphEdge G, if s e then p e else 1 - p e) • (signedAdjMatrix G s).charpoly

/-- Every probability-weighted signed average characteristic polynomial splits over `ℝ`. -/
theorem weightedSignedCharPoly_splits {n : Nat} (G : SimpleGraphSpec n)
    (p : GraphEdge G → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) :
    (weightedSignedCharPoly G p).Splits := by
  let m := Fintype.card (GraphEdge G)
  let eIdx : Fin m ≃ GraphEdge G := (Fintype.equivFin (GraphEdge G)).symm
  let H₀ := edgeBaseLap eIdx
  let vecs : Fin (2 * m) → Fin n → ℝ := fun r =>
    if r.1 % 2 = 0 then
      if hr : r.1 / 2 < m then edgeVecMinus (eIdx ⟨r.1 / 2, hr⟩) else 0
    else
      if hr : r.1 / 2 < m then edgeVecPlus (eIdx ⟨r.1 / 2, hr⟩) else 0
  let F := detSignedVecsPoly H₀ vecs
  let ops := (List.finRange m).map fun k => (liftIdxT k, liftIdxF k, p (eIdx k))
  have hF_aff : IsMultiaffinePoly n F := detSignedVecsPoly_multiaffine H₀ vecs
  have hF_uhp : IsUHPStableFamily F :=
    fun z t hz ht => detSignedVecsPoly_uhp H₀ (isHermitian_edgeBaseLap eIdx) vecs z t hz ht
  have hops_mem : ∀ x ∈ ops, 0 ≤ x.2.2 ∧ x.2.2 ≤ 1 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    exact hp (eIdx k)
  have hG_aff : IsMultiaffinePoly n (evalOps ops F) := evalOps_multiaffine ops hF_aff
  have hG_uhp : IsUHPStableFamily (evalOps ops F) := evalOps_uhp ops hops_mem hF_aff hF_uhp
  have hzero_uhp : ∀ z : ℂ, 0 < z.im → (evalOps ops F 0).eval z ≠ 0 :=
    eval_zero_uhp_of_multiaffine (evalOps ops F) hG_aff hG_uhp
  have hmap_eq : (weightedSignedCharPoly G p).map (algebraMap ℝ ℂ) = evalOps ops F 0 := by
    have heq_ops := evalOps_lift_eq (fun k => p (eIdx k)) F (List.finRange m) (List.nodup_finRange m) 0
    rw [heq_ops]
    have hfinset_eq : (List.finRange m).toFinset = Finset.univ := by
      ext k; simp
    have hB_eq : boolSubFin (Finset.univ : Finset (Fin m)) = Finset.univ := by
      ext σ; simp [boolSubFin]
    rw [hfinset_eq, hB_eq]
    unfold weightedSignedCharPoly
    rw [Polynomial.map_sum]
    refine Finset.sum_bij (fun s _ => fun k => s (eIdx k)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro s₁ _ s₂ _ heq
      ext e
      have := congrFun heq (eIdx.symm e)
      simpa using this
    · intro σ _
      exact ⟨fun e => σ (eIdx.symm e), Finset.mem_univ _, by ext k; simp⟩
    · intro s _
      let σ : Fin m → Bool := fun k => s (eIdx k)
      have hs_eq : (fun e => σ (eIdx.symm e)) = s := by ext e; simp [σ]
      have hlap := edgeBaseLap_sub_signedVecs eIdx σ
      rw [hs_eq] at hlap
      have hshift_sum : ∑ r : Fin (2 * m), liftBoolShift Finset.univ σ r •
          (rankOneVec (vecs r)).map (algebraMap ℝ ℂ) =
          ∑ k : Fin m, (rankOneVec (if σ k then edgeVecMinus (eIdx k) else edgeVecPlus (eIdx k))).map
            (algebraMap ℝ ℂ) := by
        simp only [liftBoolShift, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hT_vec : vecs (liftIdxT k) = edgeVecMinus (eIdx k) := by
          have hmod : (2 * k.1) % 2 = 0 := by omega
          have hdiv : (2 * k.1) / 2 = k.1 := by omega
          simp [vecs, liftIdxT, hmod, hdiv]
        have hF_vec : vecs (liftIdxF k) = edgeVecPlus (eIdx k) := by
          have hmod : (2 * k.1 + 1) % 2 = 1 := by omega
          have hdiv : (2 * k.1 + 1) / 2 = k.1 := by omega
          simp [vecs, liftIdxF, hmod, hdiv]
        cases σ k
        · have hterm : ∀ r : Fin (2 * m),
              (((if r.1 = 2 * k.1 ∧ false = true then (1 : ℂ) else 0) +
                (if r.1 = 2 * k.1 + 1 ∧ false = false then 1 else 0)) : ℂ) •
                (rankOneVec (vecs r)).map (algebraMap ℝ ℂ) =
              if r = liftIdxF k then (rankOneVec (vecs (liftIdxF k))).map (algebraMap ℝ ℂ) else 0 := fun r => by
            by_cases hr : r = liftIdxF k
            · subst hr; simp [liftIdxF]
            · have h1 : r.1 ≠ 2 * k.1 + 1 := fun h => hr (Fin.ext h)
              simp [hr, h1]
          rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_ite_eq']
          simp [hF_vec]
        · have hterm : ∀ r : Fin (2 * m),
              (((if r.1 = 2 * k.1 ∧ true = true then (1 : ℂ) else 0) +
                (if r.1 = 2 * k.1 + 1 ∧ true = false then 1 else 0)) : ℂ) •
                (rankOneVec (vecs r)).map (algebraMap ℝ ℂ) =
              if r = liftIdxT k then (rankOneVec (vecs (liftIdxT k))).map (algebraMap ℝ ℂ) else 0 := fun r => by
            by_cases hr : r = liftIdxT k
            · subst hr; simp [liftIdxT]
            · have h1 : r.1 ≠ 2 * k.1 := fun h => hr (Fin.ext h)
              simp [hr, h1]
          rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_ite_eq']
          simp [hT_vec]
      have hF_eval : F (fun r => (0 : Fin (2 * m) → ℂ) r + liftBoolShift Finset.univ σ r) =
          ((signedAdjMatrix G s).charpoly).map (algebraMap ℝ ℂ) := by
        simp only [Pi.zero_apply, zero_add, F, detSignedVecsPoly]
        rw [hshift_sum]
        have hmat : H₀.map (algebraMap ℝ ℂ) -
            ∑ k : Fin m, (rankOneVec (if σ k then edgeVecMinus (eIdx k) else edgeVecPlus (eIdx k))).map
              (algebraMap ℝ ℂ) = (signedAdjMatrix G s).map (algebraMap ℝ ℂ) := by
          refine Matrix.ext fun a b => ?_
          rw [← hlap]
          simp [H₀, Matrix.map_apply, Matrix.sum_apply]
        rw [hmat, ← Matrix.charpoly_map]
      have hprod_eq : (∏ k : Fin m, if σ k then (p (eIdx k) : ℂ) else ((1 - p (eIdx k) : ℝ) : ℂ)) =
          ((∏ e : GraphEdge G, if s e then p e else 1 - p e : ℝ) : ℂ) := by
        push_cast
        refine Finset.prod_bij (fun k _ => eIdx k) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => eIdx.injective h)
          (fun e _ => ⟨eIdx.symm e, Finset.mem_univ _, by simp⟩) (fun k _ => by
            dsimp only [σ]
            by_cases hs : s (eIdx k) = true <;> simp [hs])
      rw [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.map_mul, Polynomial.map_C]
      change _ * ((signedAdjMatrix G s).charpoly).map (algebraMap ℝ ℂ) =
        Polynomial.C (∏ k : Fin m, if σ k then (p (eIdx k) : ℂ) else ((1 - p (eIdx k) : ℝ) : ℂ)) *
          F (fun r => (0 : Fin (2 * m) → ℂ) r + liftBoolShift Finset.univ σ r)
      rw [hF_eval, hprod_eq]; rfl
  refine real_splits_of_no_uhp_roots _ fun z hz => ?_
  rw [hmap_eq]
  exact hzero_uhp z hz

/-- Every weighted signed average characteristic polynomial is monic of degree `n`. -/
theorem weightedSignedCharPoly_monic_natDegree {n : Nat} (G : SimpleGraphSpec n)
    (p : GraphEdge G → ℝ) :
    (weightedSignedCharPoly G p).Monic ∧ (weightedSignedCharPoly G p).natDegree = n := by
  have hsum_w : ∑ s : GraphEdge G → Bool, (∏ e : GraphEdge G, if s e then p e else 1 - p e) = 1 := by
    have h1 : (∏ e : GraphEdge G, (p e + (1 - p e))) = 1 := by simp
    rw [Finset.prod_add] at h1
    conv_rhs => rw [← h1]
    refine Finset.sum_bij (fun s _ => Finset.univ.filter fun e => s e = true)
      (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
    · intro s₁ _ s₂ _ heq
      ext e
      have hmem : e ∈ Finset.univ.filter (fun x => s₁ x = true) ↔
          e ∈ Finset.univ.filter (fun x => s₂ x = true) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1' : s₁ e <;> cases h2' : s₂ e <;> simp_all
    · intro S _
      refine ⟨fun e => decide (e ∈ S), Finset.mem_univ _, ?_⟩
      ext e; simp
    · intro s _
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e => s e = true)
        (fun e => if s e then p e else 1 - p e)]
      congr 1
      · refine Finset.prod_congr rfl fun e he => ?_
        simp [(Finset.mem_filter.mp he).2]
      · refine Finset.prod_congr (by ext e; simp) fun e he => ?_
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp [he]
  have hdeg_le : (weightedSignedCharPoly G p).natDegree ≤ n := by
    unfold weightedSignedCharPoly
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun s _ => ?_)
    refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
    have hcd : (signedAdjMatrix G s).charpoly.natDegree = n := by
      simp [Matrix.charpoly_natDegree_eq_dim]
    omega
  have hc : (weightedSignedCharPoly G p).coeff n = 1 := by
    unfold weightedSignedCharPoly
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ s : GraphEdge G → Bool,
        ((∏ e : GraphEdge G, if s e then p e else 1 - p e) •
          (signedAdjMatrix G s).charpoly).coeff n =
          ∏ e : GraphEdge G, if s e then p e else 1 - p e := fun s => by
      rw [Polynomial.coeff_smul, smul_eq_mul]
      have hcd : (signedAdjMatrix G s).charpoly.natDegree = n := by
        simp [Matrix.charpoly_natDegree_eq_dim]
      have hlc : (signedAdjMatrix G s).charpoly.coeff n = 1 := by
        convert (Matrix.charpoly_monic (signedAdjMatrix G s)).coeff_natDegree
        exact hcd.symm
      rw [hlc, mul_one]
    rw [Finset.sum_congr rfl fun s _ => hterm s, hsum_w]
  have hnd : (weightedSignedCharPoly G p).natDegree = n :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd]; exact hc, hnd⟩

/-- **Marcus–Spielman–Srivastava Signed 2-Lift Spectral Bound
(`mss15a_bipartite_ramanujan_twoLift_existence`):**
For every `Δ ≥ 2` and `G : SimpleGraphSpec n` with `HasMaxDeg G Δ`, there exists an edge signing
`s : GraphEdge G → Bool` such that every eigenvalue `μ` of `signedAdjMatrix G s` satisfies
`μ ≤ 2 √(Δ - 1)` (and, when `G` is bipartite, `|μ| ≤ 2 √(Δ - 1)`). -/
theorem mss15a_bipartite_ramanujan_twoLift_existence {n Δ : Nat} (hΔ : 2 ≤ Δ)
    (G : SimpleGraphSpec n) (hdeg : HasMaxDeg G Δ) :
    ∃ s : GraphEdge G → Bool,
      (∀ x : ℝ, 2 * Real.sqrt ((Δ : ℝ) - 1) < x → 0 < (signedAdjMatrix G s).charpoly.eval x) ∧
      (∀ μ : ℝ, (signedAdjMatrix G s).charpoly.eval μ = 0 → μ ≤ 2 * Real.sqrt ((Δ : ℝ) - 1)) ∧
      (∀ isLeft : Fin n → Bool, (∀ u v, G.adj u v = true → isLeft u ≠ isLeft v) →
        ∀ μ : ℝ, (signedAdjMatrix G s).charpoly.eval μ = 0 → |μ| ≤ 2 * Real.sqrt ((Δ : ℝ) - 1)) := by
  let lam : ℝ := 2 * Real.sqrt ((Δ : ℝ) - 1)
  have hbase : ∀ x : ℝ, lam < x → 0 < (weightedSignedCharPoly G (fun _ => 1 / 2)).eval x := by
    have heq : weightedSignedCharPoly G (fun _ => 1 / 2) =
        (hermiteMatchingPolyQ G).map (algebraMap ℚ ℝ) := by
      rw [← expected_signed_adj_charpoly_eq_hermiteMatching]
      unfold weightedSignedCharPoly
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hconst : (∏ _e : GraphEdge G, if s _e then (1 / 2 : ℝ) else 1 - 1 / 2) =
          (1 : ℝ) / (2 : ℝ) ^ Fintype.card (GraphEdge G) := by
        have heach : ∀ e : GraphEdge G, (if s e then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := fun e => by
          cases s e <;> norm_num
        rw [Finset.prod_congr rfl fun e _ => heach e, Finset.prod_const, Finset.card_univ]
        rw [one_div, one_div, inv_pow]
      rw [hconst]
    rw [heq]
    exact (hermiteMatchingPolyQ_real_roots_and_bound hΔ G hdeg).2.2
  let IsDet (p : GraphEdge G → ℝ) : Prop := ∀ e : GraphEdge G, p e = 0 ∨ p e = 1
  have hind : ∀ (L : List (GraphEdge G)), L.Nodup → ∀ (p : GraphEdge G → ℝ),
      (∀ e, e ∈ L → p e = 1 / 2) →
      (∀ e, e ∉ L → p e = 0 ∨ p e = 1) →
      (∀ x : ℝ, lam < x → 0 < (weightedSignedCharPoly G p).eval x) →
      ∃ q : GraphEdge G → ℝ, IsDet q ∧
        (∀ x : ℝ, lam < x → 0 < (weightedSignedCharPoly G q).eval x) := by
    intro L
    induction L with
    | nil =>
        intro _ p _ hdet hpos
        exact ⟨p, fun e => hdet e List.not_mem_nil, hpos⟩
    | @cons e₀ rest ih =>
        intro hnd p hhalf hdet hpos
        have hnd_c := List.nodup_cons.mp hnd
        have hp_e0 : p e₀ = 1 / 2 := hhalf e₀ List.mem_cons_self
        have hp_bd : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := fun e => by
          by_cases he : e ∈ e₀ :: rest
          · rw [hhalf e he]; norm_num
          · rcases hdet e he with h0 | h1
            · rw [h0]; norm_num
            · rw [h1]; norm_num
        let pT := Function.update p e₀ 1
        let pF := Function.update p e₀ 0
        have hlin : ∀ t : ℝ,
            Polynomial.C (1 - t) * weightedSignedCharPoly G pF +
              Polynomial.C t * weightedSignedCharPoly G pT =
            weightedSignedCharPoly G (Function.update p e₀ t) := fun t => by
          unfold weightedSignedCharPoly
          simp_rw [Finset.mul_sum, ← Polynomial.smul_eq_C_mul]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
          have hrest_prod : ∀ q : GraphEdge G → ℝ,
              (∀ e ∈ Finset.univ.erase e₀, q e = p e) →
              ∏ e ∈ Finset.univ.erase e₀, (if s e then q e else 1 - q e) =
                ∏ e ∈ Finset.univ.erase e₀, (if s e then p e else 1 - p e) := fun q hq =>
            Finset.prod_congr rfl fun e he => by rw [hq e he]
          rw [hrest_prod pF (fun e he => Function.update_of_ne (Finset.mem_erase.mp he).1 0 p),
            hrest_prod pT (fun e he => Function.update_of_ne (Finset.mem_erase.mp he).1 1 p),
            hrest_prod _ (fun e he => Function.update_of_ne (Finset.mem_erase.mp he).1 t p)]
          simp only [pF, pT, Function.update_self, smul_smul, ← add_smul]
          congr 1
          cases s e₀ <;> simp
        have hsplits : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
            (Polynomial.C (1 - t) * weightedSignedCharPoly G pF +
              Polynomial.C t * weightedSignedCharPoly G pT).Splits := fun t ht0 ht1 => by
          rw [hlin t]
          refine weightedSignedCharPoly_splits G _ fun e => ?_
          by_cases he : e = e₀
          · subst he; simp [ht0, ht1]
          · simp [Function.update_of_ne he, hp_bd e]
        have havg : ∀ x : ℝ, lam < x →
            (Polynomial.C (1 / 2 : ℝ) * weightedSignedCharPoly G pF +
              Polynomial.C (1 / 2 : ℝ) * weightedSignedCharPoly G pT).eval x > 0 := fun x hx => by
          have hlin' := hlin (1 / 2)
          rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hlin'
          have hup : Function.update p e₀ (1 / 2) = p := by
            ext e
            by_cases he : e = e₀
            · subst he; simp [hp_e0]
            · simp [Function.update_of_ne he]
          rw [hlin', hup]
          exact hpos x hx
        have hsel := realStable_convex_maxRoot_selection
          (weightedSignedCharPoly G pF) (weightedSignedCharPoly G pT)
          (weightedSignedCharPoly_monic_natDegree G pF)
          (weightedSignedCharPoly_monic_natDegree G pT) hsplits havg
        have hhalf' : ∀ (c : ℝ) (hc : c = 0 ∨ c = 1),
            (∀ e, e ∈ rest → Function.update p e₀ c e = 1 / 2) ∧
            (∀ e, e ∉ rest → Function.update p e₀ c e = 0 ∨ Function.update p e₀ c e = 1) :=
          fun c hc => ⟨fun e he => by
            have hne : e ≠ e₀ := fun h => hnd_c.1 (h ▸ he)
            rw [Function.update_of_ne hne]
            exact hhalf e (List.mem_cons_of_mem e₀ he),
          fun e he => by
            by_cases he0 : e = e₀
            · subst he0; rwa [Function.update_self]
            · rw [Function.update_of_ne he0]
              exact hdet e (fun hm => he ((List.mem_cons.mp hm).resolve_left he0))⟩
        rcases hsel with hF_pos | hT_pos
        · exact ih hnd_c.2 pF (hhalf' 0 (Or.inl rfl)).1 (hhalf' 0 (Or.inl rfl)).2 hF_pos
        · exact ih hnd_c.2 pT (hhalf' 1 (Or.inr rfl)).1 (hhalf' 1 (Or.inr rfl)).2 hT_pos
  let L0 : List (GraphEdge G) :=
    (List.finRange (Fintype.card (GraphEdge G))).map (Fintype.equivFin (GraphEdge G)).symm
  have hL0_nd : L0.Nodup := (List.nodup_finRange _).map (Fintype.equivFin (GraphEdge G)).symm.injective
  obtain ⟨q, hq_det, hq_pos⟩ := hind L0 hL0_nd (fun _ => 1 / 2) (fun _ _ => rfl)
    (fun e hnot => absurd (List.mem_map.mpr ⟨(Fintype.equivFin (GraphEdge G)) e,
      List.mem_finRange _, by simp⟩) hnot) hbase
  let s : GraphEdge G → Bool := fun e => decide (q e = 1)
  have hchar_eq : weightedSignedCharPoly G q = (signedAdjMatrix G s).charpoly := by
    unfold weightedSignedCharPoly
    have heach : ∀ s' : GraphEdge G → Bool,
        (∏ e : GraphEdge G, if s' e then q e else 1 - q e) • (signedAdjMatrix G s').charpoly =
        if s' = s then (signedAdjMatrix G s).charpoly else 0 := fun s' => by
      by_cases hs' : s' = s
      · subst hs'
        have h1 : ∏ e : GraphEdge G, (if s e then q e else 1 - q e) = 1 :=
          Finset.prod_eq_one fun e _ => by
            rcases hq_det e with h0 | h1
            · simp [s, h0]
            · simp [s, h1]
        rw [h1, one_smul]; simp
      · have hex : ∃ e : GraphEdge G, s' e ≠ s e := by
          by_contra hall; push Not at hall; exact hs' (funext hall)
        obtain ⟨e₀, he0⟩ := hex
        have hz : ∏ e : GraphEdge G, (if s' e then q e else 1 - q e) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ e₀) (by
            have hse : s e₀ = decide (q e₀ = 1) := rfl
            rcases hq_det e₀ with h0 | h1
            · have hs0 : s e₀ = false := by rw [hse, h0]; norm_num
              have hs't : s' e₀ = true := by
                cases h : s' e₀ with
                | true => rfl
                | false => exact absurd (h.trans hs0.symm) he0
              simp [hs't, h0]
            · have hs1 : s e₀ = true := by rw [hse, h1]; norm_num
              have hs'f : s' e₀ = false := by
                cases h : s' e₀ with
                | false => rfl
                | true => exact absurd (h.trans hs1.symm) he0
              simp [hs'f, h1])
        rw [hz, zero_smul]; simp [hs']
    rw [Finset.sum_congr rfl fun s' _ => heach s', Finset.sum_ite_eq']
    simp
  rw [hchar_eq] at hq_pos
  have hno_above : ∀ μ : ℝ, (signedAdjMatrix G s).charpoly.eval μ = 0 → μ ≤ lam := fun μ hμ => by
    by_contra hgt
    exact absurd hμ (ne_of_gt (hq_pos μ (lt_of_not_ge hgt)))
  refine ⟨s, hq_pos, hno_above, fun isLeft hbip μ hμ => ?_⟩
  have hle : μ ≤ lam := hno_above μ hμ
  have hneg : (-1 : ℝ) ^ n * (signedAdjMatrix G s).charpoly.eval (-μ) =
      (signedAdjMatrix G s).charpoly.eval μ :=
    (signed_adj_bipartite_symmetric_spectrum G isLeft hbip s).2 μ
  rw [hμ, mul_eq_zero] at hneg
  have hm_root : (signedAdjMatrix G s).charpoly.eval (-μ) = 0 :=
    hneg.resolve_left (pow_ne_zero n (by norm_num))
  have hneg_le : -μ ≤ lam := hno_above (-μ) hm_root
  exact abs_le.mpr ⟨by linarith, hle⟩

end MatrixInterlacingAndSignedLifts

/-! ## Section 3: 2-Lift Factorization, Ramanujan Towers, Nilli '91, Cheeger, `⊞_2`, & Lorentzian -/

section RamanujanTowersAndExpansion

/-- Plus-edge part `A_+` of a signed adjacency matrix (`+1` edges only). -/
def signedPosAdj {n : Nat} (G : SimpleGraphSpec n) (s : GraphEdge G → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v => if h : G.adj u v = true then (if s (edgeOfAdj h) then 1 else 0) else 0

/-- Minus-edge part `A_-` of a signed adjacency matrix (`-1` edges only). -/
def signedNegAdj {n : Nat} (G : SimpleGraphSpec n) (s : GraphEdge G → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v => if h : G.adj u v = true then (if s (edgeOfAdj h) then 0 else 1) else 0

/-- Block `2n × 2n` adjacency matrix of the signed 2-lift `G_s`: parallel edges `A_+` within each
sheet and crossing edges `A_-` between sheets. -/
def twoLiftBlockAdj {n : Nat} (G : SimpleGraphSpec n) (s : GraphEdge G → Bool) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (signedPosAdj G s) (signedNegAdj G s) (signedNegAdj G s) (signedPosAdj G s)

/-- **Signed 2-Lift Characteristic Polynomial Factorization (`twoLift_charpoly_factorization`):**
The characteristic polynomial of the `2`-lift `twoLiftBlockAdj G s` factors exactly into the
product of the base graph polynomial `charpoly(A_G)` (old eigenvalues) and the signed adjacency
polynomial `charpoly(A_{G, s})` (new eigenvalues). -/
theorem twoLift_charpoly_factorization {n : Nat} (G : SimpleGraphSpec n)
    (s : GraphEdge G → Bool) :
    (twoLiftBlockAdj G s).charpoly =
      (signedAdjMatrix G (fun _ => true)).charpoly * (signedAdjMatrix G s).charpoly := by
  have hadd : signedPosAdj G s + signedNegAdj G s = signedAdjMatrix G (fun _ => true) := by
    ext u v; simp only [Matrix.add_apply, signedPosAdj, signedNegAdj, signedAdjMatrix,
      Matrix.of_apply]
    by_cases h : G.adj u v = true
    · simp only [h, ↓reduceDIte]; cases s (edgeOfAdj h) <;> norm_num
    · simp [h]
  have hsub : signedPosAdj G s - signedNegAdj G s = signedAdjMatrix G s := by
    ext u v; simp only [Matrix.sub_apply, signedPosAdj, signedNegAdj, signedAdjMatrix,
      Matrix.of_apply]
    by_cases h : G.adj u v = true
    · simp only [h, ↓reduceDIte]; cases s (edgeOfAdj h) <;> norm_num
    · simp [h]
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 1 1 (-1)
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) (-(1 / 2 : ℝ) • 1)
  have hPQ : P * Q = 1 := by
    dsimp only [P, Q]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> ext a b <;> by_cases hab : a = b <;>
      simp [Matrix.one_apply, hab] <;> norm_num
  have hQP : Q * P = 1 := by
    dsimp only [P, Q]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> ext a b <;> by_cases hab : a = b <;>
      simp [Matrix.one_apply, hab] <;> norm_num
  have hsim : P * twoLiftBlockAdj G s * Q =
      Matrix.fromBlocks (signedAdjMatrix G (fun _ => true)) 0 0 (signedAdjMatrix G s) := by
    dsimp only [P, Q, twoLiftBlockAdj]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_add, ← hadd, ← hsub]
    congr 1 <;> ext a b <;> simp <;> ring
  have hcp : (P * twoLiftBlockAdj G s * Q).charpoly = (twoLiftBlockAdj G s).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  rw [← hcp, hsim, Matrix.charpoly_fromBlocks_zero₁₂]

/-- **`K_{d,d}` Base Bipartite Ramanujan Spectrum (`k_d_d_isBipartiteRamanujan`):**
For every `d ≥ 2`, the complete bipartite graph `completeBipartiteGraph d` is bipartite,
`d`-regular (`HasMaxDeg`), and its adjacency matrix satisfies `A^3 = d^2 • A`, so every eigenvalue
lies in `{0, d, -d}` (all nontrivial eigenvalues vanish, trivially `≤ 2 √(d - 1)`). -/
theorem k_d_d_isBipartiteRamanujan {d : Nat} (_hd : 2 ≤ d) :
    let G := completeBipartiteGraph d
    let A := signedAdjMatrix G (fun _ => true)
    HasMaxDeg G d ∧
    (∀ u v : Fin (d + d), G.adj u v = true → decide (u.1 < d) ≠ decide (v.1 < d)) ∧
    A * A * A = ((d : ℝ) ^ 2) • A ∧
    (∀ μ : ℝ, A.charpoly.eval μ = 0 → μ = 0 ∨ μ = d ∨ μ = -(d : ℝ)) := by
  intro G A
  have hbip : ∀ u v : Fin (d + d), G.adj u v = true → decide (u.1 < d) ≠ decide (v.1 < d) := by
    intro u v huv
    simp only [G, completeBipartiteGraph, decide_eq_true_eq] at huv
    by_cases hu : u.1 < d <;> by_cases hv : v.1 < d <;> simp [hu, hv] at huv ⊢
  have hcard_ge : (Finset.univ.filter (fun v : Fin (d + d) => d ≤ v.1)).card = d := by
    refine Finset.card_bij (fun (v : Fin (d + d)) _ =>
      (⟨v.1 - d, by have := v.isLt; omega⟩ : Fin d)) (fun _ _ => Finset.mem_univ _) ?_ ?_ |>
      fun h => by simpa using h
    · intro a ha b hb heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (by have := congrArg (Fin.val : Fin d → Nat) heq; dsimp at this; omega)
    · intro x _; exact ⟨⟨d + x.1, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩
  have hcard_lt : (Finset.univ.filter (fun v : Fin (d + d) => v.1 < d)).card = d := by
    refine Finset.card_bij (fun (v : Fin (d + d)) hv =>
      (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : Fin d)) (fun _ _ => Finset.mem_univ _) ?_ ?_ |>
      fun h => by simpa using h
    · intro a _ b _ heq
      exact Fin.ext (by have := congrArg (Fin.val : Fin d → Nat) heq; simpa using this)
    · intro x _; exact ⟨⟨x.1, by omega⟩, by simp [x.isLt], Fin.ext rfl⟩
  have hdeg : HasMaxDeg G d := by
    intro u
    rw [← List.toFinset_card_of_nodup (nodup_nbrs G u)]
    have hto : (nbrs G u).toFinset = Finset.univ.filter (fun v : Fin (d + d) => G.adj u v = true) := by
      ext v; simp [mem_nbrs_iff]
    rw [hto]
    by_cases hu : u.1 < d
    · have hsub : Finset.univ.filter (fun v : Fin (d + d) => G.adj u v = true) =
          Finset.univ.filter (fun v : Fin (d + d) => d ≤ v.1) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, completeBipartiteGraph,
          decide_eq_true_eq]
        by_cases hv : v.1 < d <;> simp [hu, hv, not_le.mpr, Nat.le_of_not_lt]
      rw [hsub, hcard_ge]
    · have hge : d ≤ u.1 := Nat.le_of_not_lt hu
      have hsub : Finset.univ.filter (fun v : Fin (d + d) => G.adj u v = true) =
          Finset.univ.filter (fun v : Fin (d + d) => v.1 < d) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, completeBipartiteGraph,
          decide_eq_true_eq]
        by_cases hv : v.1 < d <;> simp [hu, hv]
      rw [hsub, hcard_lt]
  have hA_ent : ∀ u v : Fin (d + d),
      A u v = if (u.1 < d ∧ d ≤ v.1) ∨ (d ≤ u.1 ∧ v.1 < d) then 1 else 0 := fun u v => by
    simp only [A, signedAdjMatrix, Matrix.of_apply, G, completeBipartiteGraph, ↓reduceIte]
    by_cases hu : u.1 < d <;> by_cases hv : v.1 < d <;>
      simp [hu, hv, not_le.mpr, Nat.le_of_not_lt]
  have hA2 : ∀ u v : Fin (d + d),
      (A * A) u v = if (u.1 < d ∧ v.1 < d) ∨ (d ≤ u.1 ∧ d ≤ v.1) then (d : ℝ) else 0 := fun u v => by
    rw [Matrix.mul_apply]; simp_rw [hA_ent]
    by_cases hu : u.1 < d <;> by_cases hv : v.1 < d
    · have hsum : ∑ w : Fin (d + d),
          (if (u.1 < d ∧ d ≤ w.1) ∨ (d ≤ u.1 ∧ w.1 < d) then (1 : ℝ) else 0) *
            (if (w.1 < d ∧ d ≤ v.1) ∨ (d ≤ w.1 ∧ v.1 < d) then 1 else 0) =
          ∑ w : Fin (d + d), if d ≤ w.1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun w _ => by
          by_cases hw : d ≤ w.1 <;> simp [hu, hv, hw, not_lt.mpr, not_le.mpr]
      rw [hsum]; simp [hu, hv, hcard_ge]
    · have hsum : ∑ w : Fin (d + d),
          (if (u.1 < d ∧ d ≤ w.1) ∨ (d ≤ u.1 ∧ w.1 < d) then (1 : ℝ) else 0) *
            (if (w.1 < d ∧ d ≤ v.1) ∨ (d ≤ w.1 ∧ v.1 < d) then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun w _ => by
          by_cases hw : w.1 < d <;> simp [hu, hv, hw, not_le.mpr]
      rw [hsum]; simp [hu, hv, not_le.mpr hu]
    · have hsum : ∑ w : Fin (d + d),
          (if (u.1 < d ∧ d ≤ w.1) ∨ (d ≤ u.1 ∧ w.1 < d) then (1 : ℝ) else 0) *
            (if (w.1 < d ∧ d ≤ v.1) ∨ (d ≤ w.1 ∧ v.1 < d) then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun w _ => by
          by_cases hw : w.1 < d <;> simp [hu, hv, hw, not_le.mpr]
      rw [hsum]; simp [hu, hv, not_le.mpr hv]
    · have hgeu : d ≤ u.1 := Nat.le_of_not_lt hu
      have hgev : d ≤ v.1 := Nat.le_of_not_lt hv
      have hsum : ∑ w : Fin (d + d),
          (if (u.1 < d ∧ d ≤ w.1) ∨ (d ≤ u.1 ∧ w.1 < d) then (1 : ℝ) else 0) *
            (if (w.1 < d ∧ d ≤ v.1) ∨ (d ≤ w.1 ∧ v.1 < d) then 1 else 0) =
          ∑ w : Fin (d + d), if w.1 < d then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun w _ => by
          by_cases hw : w.1 < d <;> simp [hu, hv, hgeu, hgev, hw, not_le.mpr]
      rw [hsum]; simp [hu, hv, hgeu, hgev, hcard_lt]
  have hA3 : A * A * A = ((d : ℝ) ^ 2) • A := by
    ext u v
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hA_ent u v]
    simp_rw [hA2, hA_ent]
    by_cases hu : u.1 < d <;> by_cases hv : v.1 < d
    · have hz : ∑ w : Fin (d + d),
          (if (u.1 < d ∧ w.1 < d) ∨ (d ≤ u.1 ∧ d ≤ w.1) then (d : ℝ) else 0) *
            (if (w.1 < d ∧ d ≤ v.1) ∨ (d ≤ w.1 ∧ v.1 < d) then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun w _ => by
          by_cases hw : w.1 < d <;> simp [hu, hv, hw, not_le.mpr]
      rw [hz]; simp [hu, hv, not_le.mpr hu, not_le.mpr hv]
    · have hgev : d ≤ v.1 := Nat.le_of_not_lt hv
      have hs : ∑ w : Fin (d + d),
          (if (u.1 < d ∧ w.1 < d) ∨ (d ≤ u.1 ∧ d ≤ w.1) then (d : ℝ) else 0) *
            (if (w.1 < d ∧ d ≤ v.1) ∨ (d ≤ w.1 ∧ v.1 < d) then 1 else 0) =
          ∑ w : Fin (d + d), if w.1 < d then (d : ℝ) else 0 :=
        Finset.sum_congr rfl fun w _ => by
          by_cases hw : w.1 < d <;> simp [hu, hv, hgev, hw, not_le.mpr]
      rw [hs, ← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul]
      simp [hu, hgev, sq]
    · have hgeu : d ≤ u.1 := Nat.le_of_not_lt hu
      have hs : ∑ w : Fin (d + d),
          (if (u.1 < d ∧ w.1 < d) ∨ (d ≤ u.1 ∧ d ≤ w.1) then (d : ℝ) else 0) *
            (if (w.1 < d ∧ d ≤ v.1) ∨ (d ≤ w.1 ∧ v.1 < d) then 1 else 0) =
          ∑ w : Fin (d + d), if d ≤ w.1 then (d : ℝ) else 0 :=
        Finset.sum_congr rfl fun w _ => by
          by_cases hw : d ≤ w.1 <;> simp [hu, hv, hgeu, hw, not_lt.mpr]
      rw [hs, ← Finset.sum_filter, Finset.sum_const, hcard_ge, nsmul_eq_mul]
      simp [hgeu, hv, sq]
    · have hgeu : d ≤ u.1 := Nat.le_of_not_lt hu
      have hgev : d ≤ v.1 := Nat.le_of_not_lt hv
      have hz : ∑ w : Fin (d + d),
          (if (u.1 < d ∧ w.1 < d) ∨ (d ≤ u.1 ∧ d ≤ w.1) then (d : ℝ) else 0) *
            (if (w.1 < d ∧ d ≤ v.1) ∨ (d ≤ w.1 ∧ v.1 < d) then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun w _ => by
          by_cases hw : d ≤ w.1 <;> simp [hu, hv, hgeu, hgev, hw, not_lt.mpr]
      rw [hz]; simp [hu, hv]
  refine ⟨hdeg, hbip, hA3, fun μ hμ => ?_⟩
  have hdet0 : (Matrix.scalar (Fin (d + d)) μ - A).det = 0 := by rwa [← Matrix.eval_charpoly]
  obtain ⟨x, hx0, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hmul : A *ᵥ x = μ • x := by
    have h1 : (Matrix.scalar (Fin (d + d)) μ) *ᵥ x = A *ᵥ x :=
      sub_eq_zero.mp (by simpa [Matrix.sub_mulVec] using hAx)
    have h2 : (Matrix.scalar (Fin (d + d)) μ) *ᵥ x = μ • x := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
    exact h1.symm.trans h2
  have h3 : (μ ^ 3 - (d : ℝ) ^ 2 * μ) • x = 0 := by
    have hA3x : (A * A * A) *ᵥ x = (μ ^ 3) • x := by
      rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hmul,
        Matrix.mulVec_smul, hmul, smul_smul, smul_smul]; ring_nf
    have hrhs : (((d : ℝ) ^ 2) • A) *ᵥ x = ((d : ℝ) ^ 2 * μ) • x := by
      rw [Matrix.smul_mulVec, hmul, smul_smul]
    rw [sub_smul, ← hA3x, ← hrhs, hA3, sub_self]
  have hpoly0 : μ ^ 3 - (d : ℝ) ^ 2 * μ = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra hall; push Not at hall; exact hx0 (funext hall)
    have hci := congrFun h3 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hci
    exact hci.resolve_right hi
  have hfac : μ * (μ - d) * (μ + d) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h12 | h3'
  · rcases mul_eq_zero.mp h12 with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (Or.inl (sub_eq_zero.mp hpos))
  · exact Or.inr (Or.inr (by linarith))

/-- **Nilli '91 / Alon–Boppana Radius-1 Rayleigh Lower Bound (`alon_boppana_nilli91_rayleigh_lb`):**
In any `d`-regular graph (`d ≥ 2`) having two vertices `u₀, u₁` whose closed `1`-balls are
disjoint and non-adjacent (distance `≥ 4`), the explicit balanced Nilli test vector `f` (`∑ f = 0`,
`f ≠ 0`) achieves Rayleigh quotient `≥ 2 d √(d - 1) / (2 d - 1)`, witnessing the asymptotic
optimality of the `2 √(d - 1)` Ramanujan spectral threshold. -/
theorem alon_boppana_nilli91_rayleigh_lb {n d : Nat} (hd : 2 ≤ d) (G : SimpleGraphSpec n)
    (hreg : ∀ u : Fin n, (Finset.univ.filter fun v => G.adj u v = true).card = d)
    (u₀ u₁ : Fin n) (hne : u₀ ≠ u₁)
    (hdisj_adj : ∀ a b : Fin n, (a = u₀ ∨ G.adj u₀ a = true) → (b = u₁ ∨ G.adj u₁ b = true) →
      a ≠ b ∧ G.adj a b = false) :
    ∃ f : Fin n → ℝ, (∑ u : Fin n, f u = 0) ∧ (0 < dotProduct f f) ∧
      (2 * (d : ℝ) * Real.sqrt ((d : ℝ) - 1) / (2 * (d : ℝ) - 1)) * dotProduct f f ≤
        dotProduct f (signedAdjMatrix G (fun _ => true) *ᵥ f) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsq : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1
  let α : ℝ := 1 / Real.sqrt ((d : ℝ) - 1)
  have hα_pos : 0 < α := by positivity
  let f : Fin n → ℝ := fun v =>
    if v = u₀ then 1 else if G.adj u₀ v = true then α
    else if v = u₁ then -1 else if G.adj u₁ v = true then -α else 0
  have hN0_no : ∀ v, G.adj u₀ v = true → v ≠ u₀ := fun v hv h => by
    subst h; exact Bool.false_ne_true ((G.irrefl v).symm.trans hv)
  have hN1_no : ∀ v, G.adj u₁ v = true → v ≠ u₁ := fun v hv h => by
    subst h; exact Bool.false_ne_true ((G.irrefl v).symm.trans hv)
  have hval : ∀ v : Fin n, f v =
      (if v = u₀ then (1 : ℝ) else 0) + (if G.adj u₀ v = true then α else 0) -
      (if v = u₁ then 1 else 0) - (if G.adj u₁ v = true then α else 0) := fun v => by
    dsimp only [f]
    by_cases h0 : v = u₀
    · subst h0
      have h1 : v ≠ u₁ := hne
      have ha0 : G.adj v v = false := G.irrefl v
      have ha1 : G.adj u₁ v = false := by
        have := (hdisj_adj v u₁ (Or.inl rfl) (Or.inl rfl)).2
        rw [G.symm]; exact this
      simp [h1, ha0, ha1]
    · by_cases ha0 : G.adj u₀ v = true
      · have h1 : v ≠ u₁ := (hdisj_adj v u₁ (Or.inr ha0) (Or.inl rfl)).1
        have ha1 : G.adj u₁ v = false := by
          have := (hdisj_adj v u₁ (Or.inr ha0) (Or.inl rfl)).2
          rw [G.symm]; exact this
        simp [h0, ha0, h1, ha1]
      · by_cases h1 : v = u₁
        · subst h1; simp [h0, ha0, G.irrefl v]
        · by_cases ha1 : G.adj u₁ v = true
          · simp [h0, ha0, h1, ha1]
          · simp [h0, ha0, h1, ha1]
  have hsum0 : ∑ v : Fin n, f v = 0 := by
    simp_rw [hval, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha0 : ∑ v : Fin n, (if G.adj u₀ v = true then α else 0) = (d : ℝ) * α := by
      rw [← Finset.sum_filter, Finset.sum_const, hreg u₀, nsmul_eq_mul]
    have ha1 : ∑ v : Fin n, (if G.adj u₁ v = true then α else 0) = (d : ℝ) * α := by
      rw [← Finset.sum_filter, Finset.sum_const, hreg u₁, nsmul_eq_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ha0, ha1]
    ring
  have hnorm : dotProduct f f = 2 * (1 + (d : ℝ) / ((d : ℝ) - 1)) := by
    have hsq_val : ∀ v : Fin n, f v * f v =
        (if v = u₀ then (1 : ℝ) else 0) + (if G.adj u₀ v = true then α ^ 2 else 0) +
        (if v = u₁ then 1 else 0) + (if G.adj u₁ v = true then α ^ 2 else 0) := fun v => by
      dsimp only [f]
      by_cases h0 : v = u₀
      · subst h0
        have ha1 : G.adj u₁ v = false := by
          rw [G.symm]; exact (hdisj_adj v u₁ (Or.inl rfl) (Or.inl rfl)).2
        simp [hne, G.irrefl v, ha1]
      · by_cases ha0 : G.adj u₀ v = true
        · have h1 : v ≠ u₁ := (hdisj_adj v u₁ (Or.inr ha0) (Or.inl rfl)).1
          have ha1 : G.adj u₁ v = false := by
            rw [G.symm]; exact (hdisj_adj v u₁ (Or.inr ha0) (Or.inl rfl)).2
          simp [h0, ha0, h1, ha1, sq]
        · by_cases h1 : v = u₁
          · subst h1; simp [h0, ha0, G.irrefl v]
          · by_cases ha1 : G.adj u₁ v = true
            · simp [h0, ha0, h1, ha1, sq]
            · simp [h0, ha0, h1, ha1]
    simp only [dotProduct, hsq_val, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    have hα2 : α ^ 2 = 1 / ((d : ℝ) - 1) := by
      dsimp only [α]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hd1)]
    have hs1 : ∑ v : Fin n, (if G.adj u₀ v = true then α ^ 2 else 0) = (d : ℝ) * α ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, hreg u₀, nsmul_eq_mul]
    have hs2 : ∑ v : Fin n, (if G.adj u₁ v = true then α ^ 2 else 0) = (d : ℝ) * α ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, hreg u₁, nsmul_eq_mul]
    rw [hs1, hs2, hα2]; ring
  have hnorm_pos : 0 < dotProduct f f := by rw [hnorm]; positivity
  have hquad_ge : 4 * (d : ℝ) * α ≤ dotProduct f (signedAdjMatrix G (fun _ => true) *ᵥ f) := by
    have hpair : dotProduct f (signedAdjMatrix G (fun _ => true) *ᵥ f) =
        ∑ u : Fin n, ∑ v : Fin n, if G.adj u v = true then f u * f v else 0 := by
      simp only [dotProduct, Matrix.mulVec, signedAdjMatrix, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        by_cases h : G.adj u v = true <;> simp [h]
    rw [hpair]
    have hf_pos : ∀ x : Fin n, (x = u₀ ∨ G.adj u₀ x = true) → 0 ≤ f x := fun x hx => by
      dsimp only [f]
      rcases hx with rfl | h0
      · simp
      · by_cases hxu : x = u₀
        · simp [hxu]
        · simp [hxu, h0, le_of_lt hα_pos]
    have hf_neg : ∀ x : Fin n, (x = u₁ ∨ G.adj u₁ x = true) → f x ≤ 0 := fun x hx => by
      have hx0 : x ≠ u₀ := Ne.symm (hdisj_adj u₀ x (Or.inl rfl) hx).1
      have hxa0 : G.adj u₀ x = false := (hdisj_adj u₀ x (Or.inl rfl) hx).2
      dsimp only [f]
      rcases hx with rfl | h1
      · simp [hx0, hxa0]
      · by_cases hxu : x = u₁
        · subst hxu; simp [hx0, hxa0]
        · simp [hx0, hxa0, hxu, h1, le_of_lt hα_pos]
    have hf_zero : ∀ x : Fin n, ¬ (x = u₀ ∨ G.adj u₀ x = true) →
        ¬ (x = u₁ ∨ G.adj u₁ x = true) → f x = 0 := fun x h0 h1 => by
      push Not at h0 h1
      simp [f, h0.1, h0.2, h1.1, h1.2]
    have hterm_nn : ∀ u v : Fin n, 0 ≤ if G.adj u v = true then f u * f v else 0 := fun u v => by
      by_cases huv : G.adj u v = true
      · simp only [huv, ↓reduceIte]
        by_cases hu0 : u = u₀ ∨ G.adj u₀ u = true
        · have hv_not1 : ¬ (v = u₁ ∨ G.adj u₁ v = true) := fun hv1 =>
            Bool.false_ne_true ((hdisj_adj u v hu0 hv1).2.symm.trans huv)
          have hfv : 0 ≤ f v := by
            by_cases hv0 : v = u₀ ∨ G.adj u₀ v = true
            · exact hf_pos v hv0
            · rw [hf_zero v hv0 hv_not1]
          exact mul_nonneg (hf_pos u hu0) hfv
        · by_cases hu1 : u = u₁ ∨ G.adj u₁ u = true
          · have hv_not0 : ¬ (v = u₀ ∨ G.adj u₀ v = true) := fun hv0 => by
              rw [G.symm] at huv
              exact Bool.false_ne_true ((hdisj_adj v u hv0 hu1).2.symm.trans huv)
            have hfv : f v ≤ 0 := by
              by_cases hv1 : v = u₁ ∨ G.adj u₁ v = true
              · exact hf_neg v hv1
              · rw [hf_zero v hv_not0 hv1]
            exact mul_nonneg_of_nonpos_of_nonpos (hf_neg u hu1) hfv
          · rw [hf_zero u hu0 hu1, zero_mul]
      · simp [huv]
    let g : Fin n → Fin n → ℝ := fun u v =>
      if G.adj u v = true ∧ (u = u₀ ∨ v = u₀ ∨ u = u₁ ∨ v = u₁) then α else 0
    have hle_g : ∀ u v : Fin n, g u v ≤ if G.adj u v = true then f u * f v else 0 := fun u v => by
      dsimp only [g]
      by_cases h : G.adj u v = true ∧ (u = u₀ ∨ v = u₀ ∨ u = u₁ ∨ v = u₁)
      · rcases h with ⟨huv, hc⟩
        simp only [huv, hc, and_self, ↓reduceIte]
        rcases hc with rfl | rfl | rfl | rfl
        · have h1 : f u = 1 := by simp [f]
          have h2 : f v = α := by simp [f, hN0_no v huv, huv]
          rw [h1, h2, one_mul]
        · have huv' : G.adj v u = true := by rwa [G.symm]
          have h1 : f v = 1 := by simp [f]
          have h2 : f u = α := by simp [f, hN0_no u huv', huv']
          rw [h1, h2, mul_one]
        · have h1 : f u = -1 := by
            have ha0 : G.adj u₀ u = false := (hdisj_adj u₀ u (Or.inl rfl) (Or.inl rfl)).2
            simp [f, Ne.symm hne, ha0]
          have h2 : f v = -α := by
            have hv0 : v ≠ u₀ := Ne.symm (hdisj_adj u₀ v (Or.inl rfl) (Or.inr huv)).1
            have hva0 : G.adj u₀ v = false := (hdisj_adj u₀ v (Or.inl rfl) (Or.inr huv)).2
            simp [f, hv0, hva0, hN1_no v huv, huv]
          rw [h1, h2]; ring_nf; exact le_rfl
        · have huv' : G.adj v u = true := by rwa [G.symm]
          have h1 : f v = -1 := by
            have ha0 : G.adj u₀ v = false := (hdisj_adj u₀ v (Or.inl rfl) (Or.inl rfl)).2
            simp [f, Ne.symm hne, ha0]
          have h2 : f u = -α := by
            have hu0 : u ≠ u₀ := Ne.symm (hdisj_adj u₀ u (Or.inl rfl) (Or.inr huv')).1
            have hua0 : G.adj u₀ u = false := (hdisj_adj u₀ u (Or.inl rfl) (Or.inr huv')).2
            simp [f, hu0, hua0, hN1_no u huv', huv']
          rw [h1, h2]; ring_nf; exact le_rfl
      · simp only [h, ↓reduceIte]; exact hterm_nn u v
    have hsum_g : ∑ u : Fin n, ∑ v : Fin n, g u v = 4 * (d : ℝ) * α := by
      have hsplit : ∀ u v : Fin n, g u v =
          (if u = u₀ ∧ G.adj u₀ v = true then α else 0) +
          (if v = u₀ ∧ G.adj u u₀ = true then α else 0) +
          (if u = u₁ ∧ G.adj u₁ v = true then α else 0) +
          (if v = u₁ ∧ G.adj u u₁ = true then α else 0) := fun u v => by
        dsimp only [g]
        by_cases huv : G.adj u v = true
        · have huv_ne : u ≠ v := fun h => by
            subst h; exact Bool.false_ne_true ((G.irrefl u).symm.trans huv)
          have hno01 : ¬ (u = u₀ ∧ v = u₁) := fun ⟨h1, h2⟩ => by
            subst h1 h2
            exact Bool.false_ne_true ((hdisj_adj u v (Or.inl rfl) (Or.inl rfl)).2.symm.trans huv)
          have hno10 : ¬ (u = u₁ ∧ v = u₀) := fun ⟨h1, h2⟩ => by
            subst h1 h2; rw [G.symm] at huv
            exact Bool.false_ne_true ((hdisj_adj v u (Or.inl rfl) (Or.inl rfl)).2.symm.trans huv)
          by_cases hu0 : u = u₀
          · subst hu0
            have hv0 : v ≠ u := huv_ne.symm
            have hv1 : v ≠ u₁ := fun h => hno01 ⟨rfl, h⟩
            simp [huv, hv0, hne, hv1]
          · by_cases hv0 : v = u₀
            · subst hv0
              have hu1 : u ≠ u₁ := fun h => hno10 ⟨h, rfl⟩
              simp [huv, hu0, hu1, hne]
            · by_cases hu1 : u = u₁
              · subst hu1
                have hv1 : v ≠ u := huv_ne.symm
                simp [huv, hu0, hv0, hv1]
              · by_cases hv1 : v = u₁
                · subst hv1; simp [huv, hu0, hv0, hu1]
                · simp [huv, hu0, hv0, hu1, hv1]
        · have ht1 : ¬ (u = u₀ ∧ G.adj u₀ v = true) := fun ⟨h1, h2⟩ => huv (h1 ▸ h2)
          have ht2 : ¬ (v = u₀ ∧ G.adj u u₀ = true) := fun ⟨h1, h2⟩ => huv (h1 ▸ h2)
          have ht3 : ¬ (u = u₁ ∧ G.adj u₁ v = true) := fun ⟨h1, h2⟩ => huv (h1 ▸ h2)
          have ht4 : ¬ (v = u₁ ∧ G.adj u u₁ = true) := fun ⟨h1, h2⟩ => huv (h1 ▸ h2)
          simp [huv, ht1, ht2, ht3, ht4]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hrow : ∀ c : Fin n,
          ∑ u : Fin n, ∑ v : Fin n, (if u = c ∧ G.adj c v = true then α else 0) = (d : ℝ) * α :=
        fun c => by
          have hr : ∀ u : Fin n, ∑ v : Fin n, (if u = c ∧ G.adj c v = true then α else 0) =
              if u = c then (d : ℝ) * α else 0 := fun u => by
            by_cases hu : u = c
            · subst hu; simp only [↓reduceIte, true_and]
              rw [← Finset.sum_filter, Finset.sum_const, hreg u, nsmul_eq_mul]
            · simp [hu]
          simp [hr]
      have hcol : ∀ c : Fin n,
          ∑ u : Fin n, ∑ v : Fin n, (if v = c ∧ G.adj u c = true then α else 0) = (d : ℝ) * α :=
        fun c => by
          rw [Finset.sum_comm]
          have heq : ∑ v : Fin n, ∑ u : Fin n, (if v = c ∧ G.adj u c = true then α else 0) =
              ∑ v : Fin n, ∑ u : Fin n, (if v = c ∧ G.adj c u = true then α else 0) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by simp [G.symm]
          rw [heq]; exact hrow c
      rw [hrow u₀, hcol u₀, hrow u₁, hcol u₁]; ring
    calc 4 * (d : ℝ) * α = ∑ u : Fin n, ∑ v : Fin n, g u v := hsum_g.symm
      _ ≤ ∑ u : Fin n, ∑ v : Fin n, if G.adj u v = true then f u * f v else 0 :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hle_g u v
  refine ⟨f, hsum0, hnorm_pos, ?_⟩
  have hrat : (2 * (d : ℝ) * Real.sqrt ((d : ℝ) - 1) / (2 * (d : ℝ) - 1)) * dotProduct f f =
      4 * (d : ℝ) * α := by
    rw [hnorm]; dsimp only [α]
    have h2d : (2 * (d : ℝ) - 1) ≠ 0 := by linarith
    have hdm1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt hd1
    have hsq2 : Real.sqrt ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) - 1) = (d : ℝ) - 1 :=
      Real.mul_self_sqrt (le_of_lt hd1)
    field_simp [h2d, hdm1, ne_of_gt hsq]; nlinarith [hsq2]
  linarith [hquad_ge]

/-- **Cheeger Edge-Expansion Lower Bound from Spectral Gap (`cheeger_edge_expansion_of_spectral_gap`):**
In any `d`-regular graph `G` on `n` vertices whose adjacency Rayleigh quotient on `1^⊥` is at most
`lam₂`, every vertex subset `S : Finset (Fin n)` has ordered edge boundary
`|∂(S)| ≥ (d - lam₂) * |S| * (n - |S|) / n`. -/
theorem cheeger_edge_expansion_of_spectral_gap {n d : Nat} (G : SimpleGraphSpec n)
    (hreg : ∀ u : Fin n, (Finset.univ.filter fun v => G.adj u v = true).card = d)
    {lam₂ : ℝ}
    (hgap : ∀ w : Fin n → ℝ, (∑ u : Fin n, w u = 0) →
      dotProduct w (signedAdjMatrix G (fun _ => true) *ᵥ w) ≤ lam₂ * dotProduct w w)
    (S : Finset (Fin n)) :
    ((d : ℝ) - lam₂) * (S.card : ℝ) * ((n - S.card : Nat) : ℝ) ≤
      (n : ℝ) * ((Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ∈ S ∧ p.2 ∉ S ∧ G.adj p.1 p.2 = true).card : ℝ) := by
  let s : ℝ := (S.card : ℝ)
  let t : ℝ := ((n - S.card : Nat) : ℝ)
  have hst : s + t = (n : ℝ) := by
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    dsimp only [s, t]; exact_mod_cast Nat.add_sub_of_le hle
  let w : Fin n → ℝ := fun u => if u ∈ S then t else -s
  have hSc : (Finset.univ.filter fun u : Fin n => u ∉ S).card = n - S.card := by
    rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ]
    simp
  have hsum0 : ∑ u : Fin n, w u = 0 := by
    have hsp : ∑ u : Fin n, w u = (S.card : ℝ) * t + ((n - S.card : Nat) : ℝ) * (-s) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ S) w]
      have h1 : ∑ u ∈ Finset.univ.filter (fun u => u ∈ S), w u = (S.card : ℝ) * t := by
        have hf : Finset.univ.filter (fun u : Fin n => u ∈ S) = S := by ext u; simp
        rw [hf]
        have hc : ∑ u ∈ S, w u = ∑ _u ∈ S, t := Finset.sum_congr rfl fun u hu => by simp [w, hu]
        rw [hc, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ u ∈ Finset.univ.filter (fun u => u ∉ S), w u =
          ((n - S.card : Nat) : ℝ) * (-s) := by
        have hc : ∑ u ∈ Finset.univ.filter (fun u => u ∉ S), w u =
            ∑ _u ∈ Finset.univ.filter (fun u => u ∉ S), (-s) :=
          Finset.sum_congr rfl fun u hu => by simp [w, (Finset.mem_filter.mp hu).2]
        rw [hc, Finset.sum_const, hSc, nsmul_eq_mul]
      rw [h1, h2]
    rw [hsp]; dsimp only [s, t]; ring
  have hnorm : dotProduct w w = (n : ℝ) * s * t := by
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ S)]
    have h1 : ∑ u ∈ Finset.univ.filter (fun u => u ∈ S), w u * w u = (S.card : ℝ) * (t * t) := by
      have hf : Finset.univ.filter (fun u : Fin n => u ∈ S) = S := by ext u; simp
      rw [hf]
      have hc : ∑ u ∈ S, w u * w u = ∑ _u ∈ S, (t * t) :=
        Finset.sum_congr rfl fun u hu => by simp [w, hu]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ u ∈ Finset.univ.filter (fun u => u ∉ S), w u * w u =
        ((n - S.card : Nat) : ℝ) * (s * s) := by
      have hc : ∑ u ∈ Finset.univ.filter (fun u => u ∉ S), w u * w u =
          ∑ _u ∈ Finset.univ.filter (fun u => u ∉ S), (s * s) :=
        Finset.sum_congr rfl fun u hu => by simp [w, (Finset.mem_filter.mp hu).2]
      rw [hc, Finset.sum_const, hSc, nsmul_eq_mul]
    rw [h1, h2]
    have hfac : s * (t * t) + t * (s * s) = (s + t) * s * t := by ring
    change s * (t * t) + t * (s * s) = (n : ℝ) * s * t
    rw [hfac, hst]
  have hlap : (d : ℝ) * dotProduct w w - dotProduct w (signedAdjMatrix G (fun _ => true) *ᵥ w) =
      ((n : ℝ) ^ 2) * ((Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ∈ S ∧ p.2 ∉ S ∧ G.adj p.1 p.2 = true).card : ℝ) := by
    have hquad_id : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
        (if G.adj u v = true then (w u - w v) ^ 2 else 0) =
        (d : ℝ) * dotProduct w w - dotProduct w (signedAdjMatrix G (fun _ => true) *ᵥ w) := by
      have hexp : ∀ u v : Fin n, (if G.adj u v = true then (w u - w v) ^ 2 else 0) =
          (if G.adj u v = true then w u * w u else 0) +
          (if G.adj u v = true then w v * w v else 0) -
          2 * (if G.adj u v = true then w u * w v else 0) := fun u v => by
        by_cases h : G.adj u v = true <;> simp [h]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ u : Fin n, ∑ v : Fin n, (if G.adj u v = true then w u * w u else 0) =
          (d : ℝ) * dotProduct w w := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, hreg u, nsmul_eq_mul]
      have h2 : ∑ u : Fin n, ∑ v : Fin n, (if G.adj u v = true then w v * w v else 0) =
          (d : ℝ) * dotProduct w w := by
        rw [Finset.sum_comm, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hsym : (Finset.univ.filter fun u => G.adj u v = true) =
            Finset.univ.filter fun u => G.adj v u = true := by ext u; simp [G.symm]
        rw [← Finset.sum_filter, hsym, Finset.sum_const, hreg v, nsmul_eq_mul]
      have h3 : ∑ u : Fin n, ∑ v : Fin n, (if G.adj u v = true then w u * w v else 0) =
          dotProduct w (signedAdjMatrix G (fun _ => true) *ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, signedAdjMatrix, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          by_cases h : G.adj u v = true <;> simp [h]
      rw [h1, h2, h3]; ring
    rw [← hquad_id]
    have hdiff : ∀ u v : Fin n, (if G.adj u v = true then (w u - w v) ^ 2 else 0) =
        (if u ∈ S ∧ v ∉ S ∧ G.adj u v = true then (n : ℝ) ^ 2 else 0) +
        (if v ∈ S ∧ u ∉ S ∧ G.adj v u = true then (n : ℝ) ^ 2 else 0) := fun u v => by
      by_cases huv : G.adj u v = true
      · have hvu : G.adj v u = true := by rwa [G.symm]
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [w, huv, hvu, hu, hv] <;>
          nlinarith [hst]
      · have hvu : G.adj v u = false := by rw [G.symm]; exact Bool.eq_false_iff.mpr huv
        simp [huv, hvu]
    simp_rw [hdiff, Finset.sum_add_distrib]
    have hsym_cnt : ∑ u : Fin n, ∑ v : Fin n,
          (if v ∈ S ∧ u ∉ S ∧ G.adj v u = true then (n : ℝ) ^ 2 else 0) =
        ∑ u : Fin n, ∑ v : Fin n,
          (if u ∈ S ∧ v ∉ S ∧ G.adj u v = true then (n : ℝ) ^ 2 else 0) := by
      rw [Finset.sum_comm]
    rw [hsym_cnt, ← two_mul, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul,
      ← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hle := hgap w hsum0
  have hfinal : ((d : ℝ) - lam₂) * ((n : ℝ) * s * t) ≤
      (n : ℝ) ^ 2 * ((Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ∈ S ∧ p.2 ∉ S ∧ G.adj p.1 p.2 = true).card : ℝ) := by
    rw [← hnorm, ← hlap]; linarith
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn_pos : (0 : ℝ) < n := by positivity
    nlinarith [hfinal]

/-- Quadratic finite free additive convolution `p ⊞_2 q` of monic quadratics
`x² + a₁ x + a₀` and `x² + b₁ x + b₀` (`MSS '15` finite free probability). -/
noncomputable def finiteFreeAddConv2 (a₁ a₀ b₁ b₀ : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 + Polynomial.C (a₁ + b₁) * Polynomial.X +
    Polynomial.C (a₀ + b₀ + a₁ * b₁ / 2)

/-- **Quadratic Finite Free Additive Convolution Real-Rootedness & Discriminant Superadditivity
(`finiteFreeAddConv2_disc_add`):**
The discriminant of `p ⊞_2 q` equals the sum of the discriminants of `p` and `q`, so `⊞_2`
preserves real-rootedness (`Δ ≥ 0`). -/
theorem finiteFreeAddConv2_disc_add (a₁ a₀ b₁ b₀ : ℝ)
    (hp : 0 ≤ a₁ ^ 2 - 4 * a₀) (hq : 0 ≤ b₁ ^ 2 - 4 * b₀) :
    (a₁ + b₁) ^ 2 - 4 * (a₀ + b₀ + a₁ * b₁ / 2) =
      (a₁ ^ 2 - 4 * a₀) + (b₁ ^ 2 - 4 * b₀) ∧
    0 ≤ (a₁ + b₁) ^ 2 - 4 * (a₀ + b₀ + a₁ * b₁ / 2) :=
  ⟨by ring, by linarith⟩

/-- **Brändén–Huh Lorentzian vs. Real-Stability & `C_4` Matching Bridge
(`brandenHuh_lorentzian_vs_realStable_matching_bridge`):**
Combines `PNP.BrandenHuhLorentzianCore.isRealStable_strictly_contained_in_isLorentzian` (strict
separation between real-stable and Lorentzian polynomials via the Fano matroid) with
`PNP.HeilmannLiebMatchingsAndHardcoreFPTAS.matching_small_graphs_decide` (`c4Graph` matching
numbers `[1, 4, 2]` satisfying Mason's ultra-log-concavity `4² ≥ 2 · (2/1) · 1 · 2`). -/
theorem brandenHuh_lorentzian_vs_realStable_matching_bridge :
    (PNP.BrandenHuhLorentzianCore.IsLorentzianSquarefree PNP.BrandenHuhLorentzianCore.fanoBases ∧
      ¬ PNP.BrandenHuhLorentzianCore.IsRealStableOnRatUHP
        PNP.BrandenHuhLorentzianCore.fanoBasesList) ∧
    (matchingCoeffList c4Graph 0 = 1 ∧ matchingCoeffList c4Graph 1 = 4 ∧
      matchingCoeffList c4Graph 2 = 2 ∧
      (matchingCoeffList c4Graph 1) ^ 2 ≥
        4 * matchingCoeffList c4Graph 0 * matchingCoeffList c4Graph 2) := by
  refine ⟨PNP.BrandenHuhLorentzianCore.isRealStable_strictly_contained_in_isLorentzian.2, ?_⟩
  have hm := matching_small_graphs_decide.2.1
  refine ⟨hm.1, hm.2.1, hm.2.2, ?_⟩
  rw [hm.1, hm.2.1, hm.2.2]; decide

end RamanujanTowersAndExpansion

/-! ## Section 4: Choice-Free Concrete `K_{2,2}` & `K_{3,3}` Ramanujan `decide` Witnesses -/

section ConcreteRamanujanWitnesses

/-- Signed `4 × 4` adjacency matrix of `K_{2,2}` (`[[0,0,1,1],[0,0,1,-1],[1,1,0,0],[1,-1,0,0]]`). -/
def signedK22Mat (i j : Fin 4) : Int :=
  if i.1 < 2 ∧ 2 ≤ j.1 then (if i.1 = 1 ∧ j.1 = 3 then -1 else 1)
  else if 2 ≤ i.1 ∧ j.1 < 2 then (if j.1 = 1 ∧ i.1 = 3 then -1 else 1)
  else 0

/-- Signed `6 × 6` adjacency matrix of `K_{3,3}` with biadjacency
`B = [[1, 1, 1], [1, -1, 1], [1, 1, -1]]` (`A_s^4 - 5 A_s^2 + 4 I_6 = 0`). -/
def signedK33Mat (i j : Fin 6) : Int :=
  if i.1 < 3 ∧ 3 ≤ j.1 then
    if (i.1 = 1 ∧ j.1 = 4) ∨ (i.1 = 2 ∧ j.1 = 5) then -1 else 1
  else if 3 ≤ i.1 ∧ j.1 < 3 then
    if (j.1 = 1 ∧ i.1 = 4) ∨ (j.1 = 2 ∧ i.1 = 5) then -1 else 1
  else 0

/-- Choice-free `decide` verification of the signed `K_{2,2}` 2-lift witness: `A_s` is symmetric,
bipartite, satisfies `A_s² = 2 I_4`, so every eigenvalue `μ` satisfies `μ² = 2 ≤ 4 = (2 √(2 - 1))²`. -/
theorem k22_twolift_interlacing_decide :
    (∀ i j : Fin 4, signedK22Mat i j = signedK22Mat j i) ∧
    (∀ i j : Fin 4, ((List.finRange 4).map fun k => signedK22Mat i k * signedK22Mat k j).sum =
      if i = j then 2 else 0) ∧
    (2 ≤ 4 * (2 - 1)) := by
  decide

/-- Choice-free `decide` verification of the signed `K_{3,3}` Ramanujan 2-lift witness: `A_s` is
symmetric, satisfies `A_s⁴ - 5 A_s² + 4 I_6 = 0` (eigenvalues `±2, ±1`), and every eigenvalue
satisfies `μ² ≤ 4 ≤ 8 = (2 √(3 - 1))²`. -/
theorem k33_ramanujan_bound_decide :
    (∀ i j : Fin 6, signedK33Mat i j = signedK33Mat j i) ∧
    (∀ i j : Fin 6,
      let a2 (x y : Fin 6) : Int :=
        ((List.finRange 6).map fun k => signedK33Mat x k * signedK33Mat k y).sum
      let a4 : Int := ((List.finRange 6).map fun k => a2 i k * a2 k j).sum
      a4 - 5 * a2 i j + (if i = j then 4 else 0) = 0) ∧
    (4 ≤ 4 * (3 - 1)) := by
  decide

end ConcreteRamanujanWitnesses

end PNP.MSS15InterlacingRamanujanCore
